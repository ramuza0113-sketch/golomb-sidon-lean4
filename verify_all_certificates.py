#!/usr/bin/env python3
"""
Independent Zero-Float Certificate Verifier (Python Standard Library Only).

Verifies with 100% exact integer and rational arithmetic (`fractions.Fraction`, zero floats,
zero external packages):
1. Both 64-bit dyadic (`D = 2^20`) strong WT-triple witnesses (`wt_explicit_k30.json` and
   `wt_asymptotic.json`), checking simplex normalization, window normalization, interior table
   plateau, exact rational `alpha` and `beta` norms, all `2*N + 1` piecewise-linear convolution
   grid knots, strict rational `2*sqrt(alpha*beta)` bounds, and rational `k_0` thresholds.
2. All 15 Shifted-Rank Small-Difference Polymatroid branch-and-cut proof trees (`G(7) = 25`,
   `G(8) = 34`, `G(9) = 44`, `G(10) = 55`, and `n in {11, 12, 13, 14, 18, 19, 21, 23, 25, 26, 27}`),
   checking conflict witnesses, reflection symmetry invariants, exhaustive small-difference
   branching, inductive subruler bounds, and exact integer dual inequalities `M * (L - 1) < RHS`.
"""

from fractions import Fraction
import glob
import json
import os
import sys

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(ROOT_DIR, "certificates")

BASELINE_LEAN_LB = {
    2: 1, 3: 3, 4: 6, 5: 11, 6: 17, 7: 24, 8: 32, 9: 43, 10: 54,
    11: 67, 12: 82, 13: 98, 14: 116, 15: 136, 16: 157, 17: 180, 18: 204, 19: 230, 20: 258,
    21: 287, 22: 319, 23: 351, 24: 386, 25: 422, 26: 460, 27: 500, 28: 542, 29: 585, 30: 630,
}

KNOWN_UPPER_BOUNDS = {
    7: 25, 8: 34, 9: 44, 10: 55, 11: 72, 12: 85, 13: 106, 14: 127,
    18: 216, 19: 246, 21: 333, 23: 372, 25: 480, 26: 492, 27: 553,
}


def verify_dyadic_wt(path, b_num, b_den, k_int, sqrt_k_num, sqrt_k_den):
    with open(path, encoding="utf-8") as f:
        d = json.load(f)
    ups = int(d["upsilon"])
    N = int(d["N"])
    K = int(d["K"])
    D = int(d["D"])
    p_num = [int(x) for x in d["p_num"]]
    W = [[int(x) for x in row] for row in d["W_int"]]
    H = [[int(x) for x in row] for row in d["H_int"]]
    a_num, a_den = int(d["alpha_num"]), int(d["alpha_den"])
    bt_num, bt_den = int(d["beta_num"]), int(d["beta_den"])

    assert ups > 0 and N > 0 and K > 0 and D == (1 << int(d["D_pow"]))
    assert len(p_num) == K and len(W) == K and len(H) == K
    assert all(x >= 0 for x in p_num) and sum(p_num) == D

    for i in range(K):
        assert len(W[i]) == N and all(x >= 0 for x in W[i]) and sum(W[i]) == D
        assert len(H[i]) == 3 * N and all(x >= 0 for x in H[i])
        assert all(H[i][r] == D for r in range(N, 2 * N))

    delta = Fraction(ups, N)
    beta_exact = sum(
        Fraction(p_num[i], D) * sum(Fraction(W[i][m], D) ** 2 / delta for m in range(N))
        for i in range(K)
    )
    alpha_exact = sum(
        Fraction(p_num[i], D) * sum(Fraction(H[i][r], D) ** 2 * delta for r in range(3 * N))
        for i in range(K)
    ) - 2 * ups

    assert beta_exact == Fraction(bt_num, bt_den)
    assert alpha_exact == Fraction(a_num, a_den)

    D3 = D * D * D
    min_slack = None
    for q in range(2 * N + 1):
        conv_q = sum(p_num[i] * sum(W[i][m] * H[i][q + m] for m in range(N)) for i in range(K))
        assert conv_q >= D3, f"Knot q={q} failed: {conv_q} < {D3}"
        sl = conv_q - D3
        if min_slack is None or sl < min_slack:
            min_slack = sl

    # Exact rational bound 4 * alpha * beta < (b_num / b_den)^2
    prod4 = 4 * alpha_exact * beta_exact
    assert prod4 < Fraction(b_num, b_den) ** 2

    # Exact rational threshold 4 * (1 + ups * sqrt(beta / alpha))^2 < k_int
    assert sqrt_k_num * sqrt_k_num <= k_int * sqrt_k_den * sqrt_k_den
    assert sqrt_k_num > 2 * sqrt_k_den
    assert Fraction(4 * ups * ups, 1) * (beta_exact / alpha_exact) < (Fraction(sqrt_k_num, sqrt_k_den) - 2) ** 2

    return {
        "name": os.path.basename(path),
        "upsilon": ups,
        "N": N,
        "K": K,
        "D": D,
        "alpha_num": a_num,
        "alpha_den": a_den,
        "beta_num": bt_num,
        "beta_den": bt_den,
        "certified_2sqrt_ab_upper_num": b_num,
        "certified_2sqrt_ab_upper_den": b_den,
        "certified_k_threshold": k_int,
        "min_knot_slack_int": min_slack,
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


def verify_golomb_tree(path, cert_sub_lbs):
    with open(path, encoding="utf-8") as f:
        cert = json.load(f)
    n = int(cert["n"])
    target_L = int(cert["target_lower_bound"])
    nodes = cert["nodes"]
    root_id = str(cert["root_id"])
    m_vars = n - 1

    leaf_counts = {"conflict": 0, "dual": 0, "advance": 0, "branch": 0}

    def check_node(nid, d, fg, ex):
        nd = nodes[str(nid)]
        kind = nd["kind"]
        leaf_counts[kind] += 1

        if kind == "conflict":
            used = set(ex)
            found = False
            for i in range(n):
                for j in range(i + 1, n):
                    if all(r in fg for r in range(i, j)):
                        v = sum(fg[r] for r in range(i, j))
                        if v in used:
                            found = True
                            break
                        used.add(v)
                if found:
                    break
            assert found, f"Conflict leaf {nid} has no collision!"
            return 1

        if kind == "dual":
            M_int = int(nd["M"])
            assert M_int > 0
            used = set(ex)
            fixed_pairs = set()
            for i in range(n):
                for j in range(i + 1, n):
                    if all(r in fg for r in range(i, j)):
                        v = sum(fg[r] for r in range(i, j))
                        assert v not in used
                        used.add(v)
                        fixed_pairs.add((i, j))
            max_free = n * (n - 1) // 2 - len(fixed_pairs)
            phi = make_phi_list(max_free, used)
            col_cov = [0] * m_vars
            rhs_int = 0
            for w_int, ivs in nd["poly"]:
                w_int = int(w_int)
                assert w_int > 0
                prev_i, prev_hi = -1, -1
                sz = 0
                for i, lo, hi in ivs:
                    assert 0 <= i < lo <= hi < n
                    assert i > prev_i or (i == prev_i and lo > prev_hi)
                    prev_i, prev_hi = i, hi
                    for j in range(lo, hi + 1):
                        assert (i, j) not in fixed_pairs, f"Pair {(i, j)} is fixed in free-pair interval!"
                    sz += (hi - lo + 1)
                    for k in range(i, hi):
                        js = lo if lo > k + 1 else k + 1
                        if js <= hi:
                            col_cov[k] += w_int * (hi - js + 1)
                rhs_int += w_int * phi[sz]

            for w_int, ist, wl, lbv in nd["sub"]:
                w_int, ist, wl, lbv = int(w_int), int(ist), int(wl), int(lbv)
                assert w_int > 0
                s_marks = wl + 1
                assert 2 <= s_marks < n and 0 <= ist and ist + wl <= m_vars
                assert lbv <= cert_sub_lbs[s_marks]
                for k in range(ist, ist + wl):
                    col_cov[k] += w_int
                rhs_int += w_int * lbv

            slack = 0
            for k in range(m_vars):
                if k in fg:
                    slack += (M_int - col_cov[k]) * fg[k]
                else:
                    assert col_cov[k] <= M_int
                    slack += (M_int - col_cov[k]) * d

            assert rhs_int + slack > M_int * (target_L - 1)
            return 1

        if kind == "advance":
            i, j = nd["pair"]
            assert j - i >= 2 and all(r in fg for r in range(i, j)) and sum(fg[r] for r in range(i, j)) == d
            return 1 + check_node(nd["child"], d + 1, fg, ex)

        if kind == "branch":
            use_sym = bool(nd["sym"])
            if use_sym:
                for r, v in fg.items():
                    assert fg.get(m_vars - 1 - r) == v
            # Check no fixed pair equals d
            for i in range(n):
                for j in range(i + 1, n):
                    if all(r in fg for r in range(i, j)):
                        assert sum(fg[r] for r in range(i, j)) != d
            cnt = 1 + check_node(nd["ex_child"], d + 1, fg, ex + (d,))
            expected_rs = [r for r in range(m_vars) if r not in fg and (not use_sym or r <= m_vars - 1 - r)]
            actual_rs = [int(r) for r, _ in nd["gap_children"]]
            assert actual_rs == expected_rs
            for r, cid in nd["gap_children"]:
                nfg = dict(fg)
                nfg[int(r)] = d
                cnt += check_node(cid, d + 1, nfg, ex)
            return cnt

        raise ValueError(kind)

    total = check_node(root_id, 1, {}, ())
    assert total == int(cert["node_count"])
    return {
        "n": n,
        "previous_lean_lower_bound": BASELINE_LEAN_LB[n],
        "certified_lower_bound": target_L,
        "known_upper_bound": KNOWN_UPPER_BOUNDS[n],
        "exact_closed": (target_L == KNOWN_UPPER_BOUNDS[n]),
        "improvement": target_L - BASELINE_LEAN_LB[n],
        "node_count": total,
        "lp_count": int(cert["lp_count"]),
        "dual_leaves": leaf_counts["dual"],
        "conflict_leaves": leaf_counts["conflict"],
        "branch_nodes": leaf_counts["branch"],
        "advance_nodes": leaf_counts["advance"],
    }


def main():
    wt_exp = verify_dyadic_wt(
        os.path.join(CERT_DIR, "wt_explicit_k30.json"),
        b_num=1889721, b_den=1000000, k_int=30, sqrt_k_num=5477, sqrt_k_den=1000,
    )
    wt_asym = verify_dyadic_wt(
        os.path.join(CERT_DIR, "wt_asymptotic.json"),
        b_num=94289, b_den=50000, k_int=475, sqrt_k_num=21794, sqrt_k_den=1000,
    )
    print(f"[OK] Verified dyadic WT-triple explicit (k>=30): 2*sqrt(ab) < {wt_exp['certified_2sqrt_ab_upper_num']}/{wt_exp['certified_2sqrt_ab_upper_den']}")
    print(f"[OK] Verified dyadic WT-triple asymptotic (k>=475): 2*sqrt(ab) < {wt_asym['certified_2sqrt_ab_upper_num']}/{wt_asym['certified_2sqrt_ab_upper_den']}")

    paths = sorted(
        glob.glob(os.path.join(CERT_DIR, "golomb_n*_lb*.json")),
        key=lambda p: int(os.path.basename(p).split("_")[1][1:]),
    )
    cert_sub_lbs = dict(BASELINE_LEAN_LB)
    golomb_records = []
    for p in paths:
        rec = verify_golomb_tree(p, cert_sub_lbs)
        cert_sub_lbs[rec["n"]] = max(cert_sub_lbs[rec["n"]], rec["certified_lower_bound"])
        golomb_records.append(rec)
        tag = "EXACT" if rec["exact_closed"] else f"+{rec['improvement']}"
        print(f"[OK] Verified G({rec['n']:2d}) >= {rec['certified_lower_bound']:3d} (was {rec['previous_lean_lower_bound']:3d}, {tag:5s}, nodes={rec['node_count']:4d})")

    master = {
        "domain": "golomb_rulers_and_sidon_sets",
        "wt_triples": {
            "explicit_k30": wt_exp,
            "asymptotic_k475": wt_asym,
        },
        "finite_golomb_lower_bounds": golomb_records,
        "total_finite_golomb_improvements": len(golomb_records),
        "exact_closures_count": sum(1 for r in golomb_records if r["exact_closed"]),
    }
    master_path = os.path.join(ROOT_DIR, "verified_records_master.json")
    with open(master_path, "w", encoding="utf-8") as f:
        json.dump(master, f, indent=2)
    print(f"\nALL CERTIFICATES VERIFIED WITH ZERO FLOATS! Master JSON written to {master_path}")


if __name__ == "__main__":
    main()
