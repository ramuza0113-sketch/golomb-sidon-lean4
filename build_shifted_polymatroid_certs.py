import json
import os
import time
from collections import deque
import numpy as np
from scipy.optimize import linprog

# Existing baseline Lean lower bounds in Leaps in Bounds (exact ceiling of unshifted Polymatroid LP)
BASELINE_LEAN_LB = {
    2: 1, 3: 3, 4: 6, 5: 11, 6: 17, 7: 24, 8: 32, 9: 43, 10: 54,
    11: 67, 12: 82, 13: 98, 14: 116, 15: 136, 16: 157, 17: 180, 18: 204, 19: 230, 20: 258,
    21: 287, 22: 319, 23: 351, 24: 386, 25: 422, 26: 460, 27: 500, 28: 542, 29: 585, 30: 630,
}


def make_phi_list(m_max, excluded_set):
    out = [0]
    s = 0
    x = 1
    while len(out) <= m_max:
        if x not in excluded_set:
            s += x
            out.append(s)
        x += 1
    return out


def pairs_to_downward_rows(n, pair_indices, pairs):
    """Convert a downward-closed subset of pair indices into row-intervals [(i, hi), ...].
    Wait: arbitrary LP cut sets Pf = {smallest k free pairs} are NOT always row-contiguous if some
    middle gap is huge and outer gaps are tiny! Let's check whether every Pf is row-contiguous OR
    if we decompose ANY pair set P into minimal contiguous row-intervals [(i, lo_j, hi_j), ...]
    with 0 <= i < lo_j <= hi_j < n (at most n-1 intervals when downward-closed, or small list of
    (i, lo, hi) intervals in general!)."""
    by_row = {}
    for idx in pair_indices:
        i, j = pairs[int(idx)]
        by_row.setdefault(i, []).append(j)
    intervals = []
    for i in sorted(by_row):
        js = sorted(by_row[i])
        lo = js[0]
        hi = js[0]
        for j in js[1:]:
            if j == hi + 1:
                hi = j
            else:
                intervals.append([i, lo, hi])
                lo = j
                hi = j
        intervals.append([i, lo, hi])
    return intervals


def verify_exact_integer_dual_leaf(n, target_L, d, fg, ex, M_int, poly_sets, sub_cuts, cert_sub_lbs):
    """Zero-float exact Python integer verification of a dual refutation leaf."""
    if M_int <= 0:
        return False
    m_vars = n - 1
    used_vals = set(ex)
    fixed_pair_val = {}
    for i in range(n):
        for j in range(i + 1, n):
            if all(r in fg for r in range(i, j)):
                val = sum(fg[r] for r in range(i, j))
                if val in used_vals:
                    return False
                used_vals.add(val)
                fixed_pair_val[(i, j)] = val
    max_free = n * (n - 1) // 2 - len(fixed_pair_val)
    phi = make_phi_list(max_free, used_vals)

    col_cov = [0] * m_vars
    rhs_int = 0

    for w_int, intervals in poly_sets:
        if w_int <= 0:
            continue
        # Verify disjointness & bounds of intervals = [[i, lo, hi], ...]
        prev_i = -1
        prev_hi = -1
        total_sz = 0
        fixed_cnt = 0
        fixed_sum = 0
        for i, lo, hi in intervals:
            if not (0 <= i < lo <= hi < n):
                return False
            if i < prev_i or (i == prev_i and lo <= prev_hi):
                return False
            prev_i = i
            prev_hi = hi
            total_sz += (hi - lo + 1)
            for j in range(lo, hi + 1):
                if (i, j) in fixed_pair_val:
                    fixed_cnt += 1
                    fixed_sum += fixed_pair_val[(i, j)]
            # Gap k is covered by j in [max(lo, k+1) .. hi] iff i <= k < hi
            for k in range(i, hi):
                j_start = lo if lo > k + 1 else k + 1
                if j_start <= hi:
                    col_cov[k] += w_int * (hi - j_start + 1)
        free_sz = total_sz - fixed_cnt
        rhs_int += w_int * (fixed_sum + phi[free_sz])

    for w_int, i_start, w_len, lb_v in sub_cuts:
        if w_int <= 0:
            continue
        s_marks = w_len + 1
        if not (2 <= s_marks < n and 0 <= i_start and i_start + w_len <= m_vars):
            return False
        if lb_v > cert_sub_lbs.get(s_marks, 0):
            return False
        for k in range(i_start, i_start + w_len):
            col_cov[k] += w_int
        rhs_int += w_int * lb_v

    # Check column cap on unfixed gaps and compute total lower bound scaled by M_int
    total_lhs_bound = rhs_int
    for k in range(m_vars):
        if k in fg:
            total_lhs_bound += (M_int - col_cov[k]) * fg[k]
        else:
            if col_cov[k] > M_int:
                return False
            total_lhs_bound += (M_int - col_cov[k]) * d

    return total_lhs_bound > M_int * (target_L - 1)


def integerize_dual(n, target_L, pairs, d, fg, ex, dP, dw, dsub, cert_sub_lbs):
    """Convert floating-point dual weights into an exact verified integer certificate."""
    m_vars = n - 1
    M = len(pairs)
    used_vals = set(ex)
    fpm = np.zeros(M, dtype=bool)
    for idx, (i, j) in enumerate(pairs):
        if all(r in fg for r in range(i, j)):
            val = sum(fg[r] for r in range(i, j))
            if val in used_vals:
                return None  # Conflict leaf!
            used_vals.add(val)
            fpm[idx] = True

    for scale in (10000, 100000, 10000000):
        poly_sets = []
        col_cov = [0] * m_vars
        for P, w in zip(dP, dw):
            w_int = int(round(float(w) * scale))
            if w_int <= 0:
                continue
            Pf = P[~fpm[P]]
            if len(Pf) == 0:
                continue
            intervals = pairs_to_downward_rows(n, Pf, pairs)
            poly_sets.append([w_int, intervals])
            for i, lo, hi in intervals:
                for k in range(i, hi):
                    j_start = lo if lo > k + 1 else k + 1
                    if j_start <= hi:
                        col_cov[k] += w_int * (hi - j_start + 1)
        sub_cuts = []
        for (i_start, w_len, lb_v), w in dsub:
            w_int = int(round(float(w) * scale))
            if w_int <= 0:
                continue
            sub_cuts.append([w_int, int(i_start), int(w_len), int(lb_v)])
            for k in range(i_start, i_start + w_len):
                col_cov[k] += w_int

        free_rs = [r for r in range(m_vars) if r not in fg]
        M_int = max([col_cov[r] for r in free_rs], default=1)
        if M_int <= 0:
            M_int = 1
        if verify_exact_integer_dual_leaf(n, target_L, d, fg, ex, M_int, poly_sets, sub_cuts, cert_sub_lbs):
            return {"M": M_int, "poly": poly_sets, "sub": sub_cuts}
    return None


def solve_lp_dual(n, pairs, A_pair, seed_P, fg, min_fg, ex, sub_rows, A_ub_sub, b_ub_sub, max_rounds=130, thr=1e18):
    m_vars = n - 1
    M = len(pairs)
    used_vals = set(ex)
    fpm = np.zeros(M, dtype=bool)
    for idx, (i, j) in enumerate(pairs):
        if all(r in fg for r in range(i, j)):
            val = sum(fg[r] for r in range(i, j))
            if val in used_vals:
                return 1e9, [], [], [], True
            used_vals.add(val)
            fpm[idx] = True
    free_indices = np.where(~fpm)[0]
    if len(free_indices) == 0:
        return float(sum(fg.values())), [], [], [], False
    phi = np.array(make_phi_list(len(free_indices), used_vals), dtype=np.float64)
    P_list, A_ub_poly, b_ub_poly = [], [], []
    seen = set()
    for P in seed_P:
        Pf = P[~fpm[P]]
        if len(Pf):
            key = Pf.tobytes()
            if key not in seen:
                seen.add(key)
                P_list.append(Pf)
                A_ub_poly.append(-A_pair[Pf].sum(axis=0))
                b_ub_poly.append(-phi[len(Pf)])
    lb = [float(min_fg)] * m_vars
    ub = [None] * m_vars
    for r, v in fg.items():
        lb[r] = float(v)
        ub[r] = float(v)
    req_vec = phi[1:len(free_indices) + 1]
    A_free = A_pair[free_indices]
    n_sub = len(sub_rows)
    res = None
    for _ in range(max_rounds):
        A_all = np.array(A_ub_sub + A_ub_poly) if (A_ub_sub or A_ub_poly) else np.zeros((0, m_vars))
        b_all = np.array(b_ub_sub + b_ub_poly) if (b_ub_sub or b_ub_poly) else np.zeros(0)
        res = linprog(np.ones(m_vars), A_ub=A_all, b_ub=b_all, bounds=list(zip(lb, ub)), method="highs")
        if not res.success:
            return 1e9, [], [], [], False
        if res.fun > thr + 2e-3:
            break
        x_free = A_free @ res.x
        order = np.argsort(x_free)
        viol = req_vec - np.cumsum(x_free[order])
        if np.max(viol) <= 1e-6:
            break
        for k_idx in np.argsort(-viol)[:10]:
            if viol[k_idx] <= 1e-6:
                break
            Pf = free_indices[order[:k_idx + 1]].astype(np.int32)
            P_list.append(Pf)
            A_ub_poly.append(-A_pair[Pf].sum(axis=0))
            b_ub_poly.append(-req_vec[k_idx])
    d = -res.ineqlin.marginals if (n_sub + len(P_list)) > 0 else np.zeros(0)
    act_sub = [(sub_rows[i], float(d[i])) for i in range(min(n_sub, len(d))) if d[i] > 1e-7]
    act_P = [P_list[i] for i in range(min(len(P_list), max(0, len(d) - n_sub))) if d[n_sub + i] > 1e-7]
    act_w = [float(d[n_sub + i]) for i in range(min(len(P_list), max(0, len(d) - n_sub))) if d[n_sub + i] > 1e-7]
    return float(res.fun), act_P, act_w, act_sub, False


def build_verified_tree(n, target_L, cert_sub_lbs, max_nodes=9000):
    t0 = time.time()
    m_vars = n - 1
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    A_pair = np.zeros((len(pairs), m_vars))
    for idx, (i, j) in enumerate(pairs):
        A_pair[idx, i:j] = 1.0
    init_P = [np.array([idx for idx, (i, j) in enumerate(pairs) if j - i <= w], dtype=np.int32) for w in range(1, n)]

    sub_rows, A_ub_sub, b_ub_sub = [], [], []
    for s in sorted(cert_sub_lbs):
        if 3 <= s < n:
            lb_v = cert_sub_lbs[s]
            w = s - 1
            for i in range(n - w):
                row = np.zeros(m_vars)
                row[i:i + w] = -1.0
                A_ub_sub.append(row)
                b_ub_sub.append(-float(lb_v))
                sub_rows.append((i, w, lb_v))

    thr = target_L - 1
    rfun, hot_P, hot_w, hot_sub, _ = solve_lp_dual(
        n, pairs, A_pair, init_P, {}, 1, (), sub_rows, A_ub_sub, b_ub_sub, max_rounds=220, thr=thr
    )

    nodes_dict = {}
    next_id = [0]

    def alloc_id():
        nid = next_id[0]
        next_id[0] += 1
        return nid

    root_id = alloc_id()
    q = deque([(root_id, 1, {}, (), True, hot_P, hot_w, hot_sub)])
    lps = 0

    while q and next_id[0] <= max_nodes:
        nid, d, fg, ex, sym, dP, dw, dsub = q.popleft()

        # Check conflict first!
        used = set(ex)
        conflict = False
        for i in range(n):
            for j in range(i + 1, n):
                if all(r in fg for r in range(i, j)):
                    val = sum(fg[r] for r in range(i, j))
                    if val in used:
                        conflict = True
                        break
                    used.add(val)
            if conflict:
                break
        if conflict:
            nodes_dict[nid] = {"kind": "conflict"}
            continue

        # Check fast inherited integer dual!
        leaf = integerize_dual(n, target_L, pairs, d, fg, ex, dP, dw, dsub, cert_sub_lbs)
        if leaf is not None:
            nodes_dict[nid] = {"kind": "dual", **leaf}
            continue

        # Solve warm-started LP
        lps += 1
        val, act_P, act_w, act_sub, is_conf = solve_lp_dual(
            n, pairs, A_pair, list(dP) + list(hot_P), fg, d, ex, sub_rows, A_ub_sub, b_ub_sub, max_rounds=130, thr=thr
        )
        if is_conf:
            nodes_dict[nid] = {"kind": "conflict"}
            continue
        if val > thr + 1e-4:
            leaf = integerize_dual(n, target_L, pairs, d, fg, ex, act_P, act_w, act_sub, cert_sub_lbs)
            if leaf is not None:
                nodes_dict[nid] = {"kind": "dual", **leaf}
                continue
            # Run extra rounds to tighten margin if needed
            val2, act_P2, act_w2, act_sub2, _ = solve_lp_dual(
                n, pairs, A_pair, list(act_P) + list(hot_P), fg, d, ex, sub_rows, A_ub_sub, b_ub_sub, max_rounds=220, thr=1e18
            )
            leaf = integerize_dual(n, target_L, pairs, d, fg, ex, act_P2, act_w2, act_sub2, cert_sub_lbs)
            if leaf is not None:
                nodes_dict[nid] = {"kind": "dual", **leaf}
                continue

        # Check if d is already realized by a fixed non-adjacent pair (j - i >= 2)
        realized = [
            (i, j) for i in range(n) for j in range(i + 2, n)
            if all(r in fg for r in range(i, j)) and sum(fg[r] for r in range(i, j)) == d
        ]
        if len(realized) >= 1:
            # Note: len >= 2 or d in ex was already caught by conflict check above!
            cid = alloc_id()
            nodes_dict[nid] = {"kind": "advance", "pair": list(realized[0]), "child": cid}
            q.append((cid, d + 1, fg, ex, sym, act_P, act_w, act_sub))
            continue

        # Branch on d: child_ex (d not in differences) + children (g_r = d)
        ex_cid = alloc_id()
        q.append((ex_cid, d + 1, fg, ex + (d,), sym, act_P, act_w, act_sub))
        branch_children = []
        for r in range(m_vars):
            if r in fg:
                continue
            rev_r = m_vars - 1 - r
            if sym and r > rev_r:
                continue
            new_sym = sym and (r == rev_r)
            cid = alloc_id()
            nfg = dict(fg)
            nfg[r] = d
            branch_children.append([r, cid])
            q.append((cid, d + 1, nfg, ex, new_sym, act_P, act_w, act_sub))
        nodes_dict[nid] = {
            "kind": "branch",
            "sym": sym,
            "ex_child": ex_cid,
            "gap_children": branch_children,
        }

    if len(q) > 0:
        return None, next_id[0], len(q), lps, time.time() - t0

    # Linearize tree bottom-up/nested and independently re-verify 100% of leaves!
    def check_rec(nid, d, fg, ex, sym):
        nd = nodes_dict[nid]
        # Verify sym invariant: if sym is True, fg must be invariant under r <-> m_vars - 1 - r!
        if sym:
            for r, v in fg.items():
                assert fg.get(m_vars - 1 - r) == v, f"Symmetry broken at node {nid}: {fg}"
        kind = nd["kind"]
        if kind == "conflict":
            used_s = set(ex)
            ok = False
            for i in range(n):
                for j in range(i + 1, n):
                    if all(r in fg for r in range(i, j)):
                        val = sum(fg[r] for r in range(i, j))
                        if val in used_s:
                            ok = True
                            break
                        used_s.add(val)
                if ok:
                    break
            assert ok, f"Invalid conflict leaf {nid}"
            return 1
        elif kind == "dual":
            ok = verify_exact_integer_dual_leaf(
                n, target_L, d, fg, ex, nd["M"], nd["poly"], nd["sub"], cert_sub_lbs
            )
            assert ok, f"Invalid dual leaf {nid}"
            return 1
        elif kind == "advance":
            i, j = nd["pair"]
            assert j - i >= 2 and all(r in fg for r in range(i, j)) and sum(fg[r] for r in range(i, j)) == d
            return 1 + check_rec(nd["child"], d + 1, fg, ex, sym)
        elif kind == "branch":
            cnt = 1 + check_rec(nd["ex_child"], d + 1, fg, ex + (d,), sym)
            expected_rs = [
                r for r in range(m_vars)
                if r not in fg and (not sym or r <= m_vars - 1 - r)
            ]
            actual_rs = [r for r, _ in nd["gap_children"]]
            assert actual_rs == expected_rs, f"Missing branch r at {nid}: {actual_rs} vs {expected_rs}"
            for r, cid in nd["gap_children"]:
                nfg = dict(fg)
                nfg[r] = d
                cnt += check_rec(cid, d + 1, nfg, ex, sym and (r == m_vars - 1 - r))
            return cnt
        else:
            raise ValueError(kind)

    verified_cnt = check_rec(root_id, 1, {}, (), True)
    cert = {
        "n": n,
        "target_lower_bound": target_L,
        "node_count": verified_cnt,
        "lp_count": lps,
        "root_id": root_id,
        "subruler_bounds_used": {str(k): v for k, v in sorted(cert_sub_lbs.items()) if 3 <= k < n},
        "nodes": {str(k): v for k, v in nodes_dict.items()},
    }
    return cert, verified_cnt, 0, lps, time.time() - t0


def main():
    out_dir = r"c:\Users\hashi\AI B\golomb_sidon_2026\certificates"
    os.makedirs(out_dir, exist_ok=True)
    cert_sub_lbs = dict(BASELINE_LEAN_LB)

    targets = [
        (7, 25), (8, 34), (9, 44), (10, 55),
        (11, 68), (12, 83), (13, 99), (14, 117),
        (18, 205), (19, 231), (20, 259), (21, 288),
        (23, 352), (25, 423), (26, 461), (27, 501),
        (29, 586), (30, 631),
    ]

    summary = []
    for n, tgt in targets:
        cert, nodes, rem, lps, dt = build_verified_tree(n, tgt, cert_sub_lbs, max_nodes=8500)
        if cert is not None:
            cert_sub_lbs[n] = max(cert_sub_lbs.get(n, 0), tgt)
            fn = os.path.join(out_dir, f"golomb_n{n}_lb{tgt}.json")
            with open(fn, "w", encoding="utf-8") as f:
                json.dump(cert, f, separators=(",", ":"))
            sz_kb = os.path.getsize(fn) / 1024.0
            print(f"[CERTIFIED & VERIFIED] G({n:2d}) >= {tgt:3d} | nodes={nodes:4d} lps={lps:4d} size={sz_kb:6.1f}kB [{dt:.2f}s]", flush=True)
            summary.append({"n": n, "bound": tgt, "nodes": nodes, "lps": lps, "kb": round(sz_kb, 1), "sec": round(dt, 2)})
        else:
            print(f"[OPEN={rem}] G({n:2d}) >= {tgt:3d} | nodes={nodes:4d} lps={lps:4d} [{dt:.2f}s]", flush=True)

    with open(os.path.join(out_dir, "summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print("DONE! Total certified constants:", len(summary), flush=True)


if __name__ == "__main__":
    main()
