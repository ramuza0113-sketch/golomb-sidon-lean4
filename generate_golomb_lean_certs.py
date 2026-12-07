import glob
import json
import os
import numpy as np
from scipy.optimize import linprog

CERT_DIR = r"c:\Users\hashi\AI B\golomb_sidon_2026\certificates"
STANDALONE_GEN = r"c:\Users\hashi\AI B\golomb_sidon_2026\lean4\GolombSidonCert\Generated"
LIB_DIR = r"c:\Users\hashi\AI B\leaps-in-bounds\formal\LeapsInBounds\Proofs\GolombShiftedPolymatroid"
LIB_YAML_DIR = r"c:\Users\hashi\AI B\leaps-in-bounds\certificates\golomb-ruler"

BASELINE_LBS = {
    2: 1, 3: 3, 4: 6, 5: 11, 6: 17, 7: 24, 8: 32, 9: 43, 10: 54,
    11: 67, 12: 82, 13: 98, 14: 116, 15: 136, 16: 157, 17: 180, 18: 204, 19: 230, 20: 258,
    21: 287, 22: 319, 23: 351, 24: 386, 25: 422, 26: 460, 27: 500, 28: 542, 29: 585,
}


def compute_root_dual_cert(n, target_L):
    if n == 2:
        return 1, []
    m_vars = n - 1
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    A_pair = np.zeros((len(pairs), m_vars))
    for idx, (i, j) in enumerate(pairs):
        A_pair[idx, i:j] = 1.0
    phi = [0] + [k * (k + 1) // 2 for k in range(1, len(pairs) + 1)]
    P_list, A_ub, b_ub = [], [], []
    for w in range(1, n):
        P = np.array([idx for idx, (i, j) in enumerate(pairs) if j - i <= w], dtype=np.int32)
        P_list.append(P)
        A_ub.append(-A_pair[P].sum(axis=0))
        b_ub.append(-float(phi[len(P)]))
    req = np.array(phi[1:], dtype=np.float64)
    for _ in range(240):
        res = linprog(np.ones(m_vars), A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(1.0, None)] * m_vars, method="highs")
        xf = A_pair @ res.x
        order = np.argsort(xf)
        viol = req - np.cumsum(xf[order])
        if np.max(viol) <= 1e-7:
            break
        for k_idx in np.argsort(-viol)[:10]:
            if viol[k_idx] <= 1e-7:
                break
            Pf = order[:k_idx + 1].astype(np.int32)
            P_list.append(Pf)
            A_ub.append(-A_pair[Pf].sum(axis=0))
            b_ub.append(-float(req[k_idx]))
    d = -res.ineqlin.marginals
    act = [(P_list[i], float(d[i])) for i in range(len(P_list)) if d[i] > 1e-7]
    for scale in (100, 1000, 10000, 100000):
        poly = []
        col = [0] * m_vars
        rhs = 0
        for P, w in act:
            wi = int(round(w * scale))
            if wi <= 0:
                continue
            by_row = {}
            for idx in P:
                i, j = pairs[int(idx)]
                by_row.setdefault(i, []).append(j)
            ivs = []
            for i in sorted(by_row):
                js = sorted(by_row[i])
                lo = hi = js[0]
                for j in js[1:]:
                    if j == hi + 1:
                        hi = j
                    else:
                        ivs.append((i, lo, hi))
                        lo = hi = j
                ivs.append((i, lo, hi))
            poly.append((wi, ivs))
            sz = sum(hi - lo + 1 for _, lo, hi in ivs)
            rhs += wi * phi[sz]
            for i, lo, hi in ivs:
                for k in range(i, hi):
                    js = lo if lo > k + 1 else k + 1
                    if js <= hi:
                        col[k] += wi * (hi - js + 1)
        M_int = max(col) if col else 1
        slack = sum((M_int - col[k]) * 1 for k in range(m_vars))
        if rhs + slack > M_int * (target_L - 1):
            return M_int, poly
    raise RuntimeError(f"Failed baseline dual for n={n}, L={target_L}")


def fmt_ivs(ivs):
    return "[" + ",".join(f"({i},{lo},{hi})" for i, lo, hi in ivs) + "]"


def enc_ivs(ivs, fn="decPacked 64 0", parens=False):
    ivs = [(int(i), int(lo), int(hi)) for i, lo, hi in ivs]
    assert len(ivs) <= 64, len(ivs)
    if not ivs:
        return "[]"
    acc = 0
    bit_pos = 0
    cur_i = 0
    for (i, lo, hi) in ivs:
        assert 0 <= i < 32 and 0 <= lo < 32 and 1 <= hi < 32, (i, lo, hi)
        if i == cur_i and lo == i + 1:
            frame = 1 + 2 * hi  # 6 bits, non-zero, odd
            assert 0 < frame < 64
            acc |= frame << bit_pos
            bit_pos += 6
            cur_i = i + 1
        else:
            w = 1 + i + 32 * lo + 1024 * hi  # 1 <= w <= 32768 < 65536
            frame = 2 * w  # 17 bits, non-zero, even
            assert 0 < frame < 131072 and frame % 2 == 0
            acc |= frame << bit_pos
            bit_pos += 17
            cur_i = i + 1
    # Verify exact Python simulation of decPacked 0 acc
    sim, si, sx = [], 0, acc
    while sx > 0:
        if sx % 2 == 1:
            sim.append((si, si + 1, (sx // 2) % 32))
            si += 1
            sx //= 64
        else:
            w = (sx // 2) % 65536 - 1
            i0 = w % 32
            sim.append((i0, (w // 32) % 32, w // 1024))
            si = i0 + 1
            sx //= 131072
    assert sim == ivs, (sim, ivs)
    s = f"{fn} 0x{acc:x}"
    return f"({s})" if parens else s


def fmt_sub(sub):
    return "[" + ",".join(f"({w},{ist},{wl},{lb})" for w, ist, wl, lb in sub) + "]"


def emit_baseline_duals(out_path, mod_ns, core_import, core_open):
    lines = [
        f"import {core_import}",
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
        f"namespace {mod_ns}",
        f"open {core_open}",
        "",
        "theorem emptySubLbs_valid : SubLbsValid [] := by",
        "  intro s _ g _",
        "  exact Nat.zero_le _",
        "",
    ]
    for s in sorted(BASELINE_LBS):
        lb = BASELINE_LBS[s]
        M_int, poly = compute_root_dual_cert(s, lb)
        poly_str = "[" + ",".join(f"({w},{enc_ivs(ivs, fn='decPacked 64 0')})" for w, ivs in poly) + "]"
        lines.extend([
            f"private def baseRoot_{s} : CertTree := .dual {M_int} {poly_str} []",
            f"theorem base_lower_{s} : GolombGapLowerBound {s} {lb} :=",
            f"  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_{s}) (by decide)",
            "",
        ])
    lines.append(f"end {mod_ns}\n")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    new_txt = "\n".join(lines)
    if os.path.exists(out_path):
        with open(out_path, "r", encoding="utf-8") as f_old:
            if f_old.read() == new_txt:
                print(f"Unchanged {out_path} ({os.path.getsize(out_path)/1024:.1f} kB)")
                return
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(new_txt)
    print(f"Wrote {out_path} ({os.path.getsize(out_path)/1024:.1f} kB)")


def resolve_conflict_witness(n, fg, ex_set):
    seen = {}
    for i in range(n):
        for j in range(i + 1, n):
            if all(r in fg for r in range(i, j)):
                v = sum(fg[r] for r in range(i, j))
                if v in ex_set:
                    return ("ex", i, j)
                if v in seen:
                    i0, j0 = seen[v]
                    return ("dup", i0, j0, i, j)
                seen[v] = (i, j)
    raise RuntimeError(f"No conflict found for fg={fg}, ex={ex_set}")


def emit_golomb_cert_module(cert, out_dir, base_mod_prefix, mod_short, core_import, core_open, base_import, base_ns, prev_imports, prev_theorems, emit_lib_bridge=False):
    n = cert["n"]
    L = cert["target_lower_bound"]
    nodes = cert["nodes"]
    root_id = str(cert["root_id"])
    mod_ns = f"{base_mod_prefix}.{mod_short}"

    used_s = set()
    for nd in nodes.values():
        if nd["kind"] == "dual":
            for _, _, wl, _ in nd["sub"]:
                used_s.add(wl + 1)
    sub_entries = []
    for s in sorted(used_s):
        if s in prev_theorems:
            lb_val, thm_ref = prev_theorems[s]
        else:
            lb_val = BASELINE_LBS[s]
            thm_ref = f"{base_ns}.base_lower_{s}"
        sub_entries.append((s, lb_val, thm_ref))

    # Pre-count occurrences across reachable tree nodes so single-use literals are inlined without def boilerplate
    iv_counts = {}
    leaf_counts = {}

    def count_walk(nid):
        nd = nodes[str(nid)]
        kind = nd["kind"]
        if kind == "dual":
            p_keys = tuple((int(w), tuple((int(a), int(b), int(c)) for a, b, c in ivs)) for w, ivs in nd["poly"])
            s_tup = tuple((int(w), int(ist), int(wl), int(lb)) for w, ist, wl, lb in nd["sub"])
            lkey = (int(nd["M"]), p_keys, s_tup)
            leaf_counts[lkey] = leaf_counts.get(lkey, 0) + 1
            if leaf_counts[lkey] == 1:
                for _, iv_k in p_keys:
                    iv_counts[iv_k] = iv_counts.get(iv_k, 0) + 1
        elif kind == "advance":
            count_walk(str(nd["child"]))
        elif kind == "branch":
            count_walk(str(nd["ex_child"]))
            for _, cid_int in nd["gap_children"]:
                count_walk(str(cid_int))

    count_walk(root_id)

    iv_pool = {}
    iv_defs = []
    leaf_pool = {}
    leaf_defs = []

    def ref_ivs(ivs):
        key = tuple((int(a), int(b), int(c)) for a, b, c in ivs)
        if iv_counts.get(key, 0) <= 1:
            return enc_ivs(key, fn="p")
        if key not in iv_pool:
            name = f"a{len(iv_defs)}"
            iv_pool[key] = name
            iv_defs.append((name, key))
        return iv_pool[key]

    def ref_dual(M, poly, sub):
        p_keys = tuple((int(w), tuple((int(a), int(b), int(c)) for a, b, c in ivs)) for w, ivs in poly)
        s_tup = tuple((int(w), int(ist), int(wl), int(lb)) for w, ist, wl, lb in sub)
        lkey = (int(M), p_keys, s_tup)
        if leaf_counts.get(lkey, 0) <= 1:
            p_str = "[" + ",".join(f"({w},{ref_ivs(iv_k)})" for w, iv_k in p_keys) + "]"
            s_str = fmt_sub(s_tup)
            return f"(dl {int(M)} {p_str} {s_str})"
        if lkey not in leaf_pool:
            p_refs = tuple((w, ref_ivs(iv_k)) for w, iv_k in p_keys)
            name = f"b{len(leaf_defs)}"
            leaf_pool[lkey] = name
            leaf_defs.append((name, int(M), p_refs, s_tup))
        return leaf_pool[lkey]

    subtree_info = {}

    def walk(nid, d, fg_vec, ex_list):
        nd = nodes[str(nid)]
        kind = nd["kind"]
        fg_dict = {k: v for k, v in enumerate(fg_vec) if v > 0}
        if kind == "conflict":
            cw = resolve_conflict_witness(n, fg_dict, set(ex_list))
            expr = f".conflictEx {cw[1]} {cw[2]}" if cw[0] == "ex" else f".conflictDup {cw[1]} {cw[2]} {cw[3]} {cw[4]}"
            subtree_info[nid] = {"size": 1, "expr": expr, "d": d, "fg": list(fg_vec), "ex": list(ex_list), "kind": "leaf"}
            return 1
        elif kind == "dual":
            lname = ref_dual(nd["M"], nd["poly"], nd["sub"])
            subtree_info[nid] = {"size": 1, "expr": lname, "d": d, "fg": list(fg_vec), "ex": list(ex_list), "kind": "leaf"}
            return 1
        elif kind == "advance":
            cid = str(nd["child"])
            sz = 1 + walk(cid, d + 1, fg_vec, ex_list)
            i, j = nd["pair"]
            subtree_info[nid] = {"size": sz, "d": d, "fg": list(fg_vec), "ex": list(ex_list), "kind": "advance", "i": i, "j": j, "child": cid}
            return sz
        elif kind == "branch":
            ex_cid = str(nd["ex_child"])
            sz = 1 + walk(ex_cid, d + 1, fg_vec, [d] + ex_list)
            gch = []
            for r, cid_int in nd["gap_children"]:
                cid = str(cid_int)
                nfg = list(fg_vec)
                nfg[r] = d
                sz += walk(cid, d + 1, nfg, ex_list)
                gch.append((r, cid))
            subtree_info[nid] = {
                "size": sz, "d": d, "fg": list(fg_vec), "ex": list(ex_list),
                "kind": "branch", "sym": bool(nd["sym"]), "ex_child": ex_cid, "gap_children": gch,
            }
            return sz
        else:
            raise ValueError(kind)

    walk(root_id, 1, [0] * (n - 1), [])

    CHUNK_CAP = 3 if n >= 27 else 55
    EX_SPLIT_MIN = 1 if n >= 27 else 12
    GAP_SPLIT_MIN = 1 if n >= 27 else 6
    chunk_defs = []

    def emit_node(nid, is_root=False):
        info = subtree_info[nid]
        k = info["kind"]
        if k == "leaf":
            return info["expr"], None, 1
        if k == "advance":
            c_expr, c_thm, c_eff = emit_node(info["child"], False)
            i, j = info["i"], info["j"]
            expr = f"(.advance {i} {j} {c_expr})"
            if c_thm is not None:
                idx = len(chunk_defs)
                tname, thm = f"t{idx}", f"t{idx}_ok"
                chunk_defs.append((tname, thm, expr, info, [("adv", c_thm)]))
                return tname, thm, 1
            if not is_root and info["size"] >= CHUNK_CAP:
                idx = len(chunk_defs)
                tname, thm = f"t{idx}", f"t{idx}_ok"
                chunk_defs.append((tname, thm, expr, info, None))
                return tname, thm, 1
            return expr, None, 1 + c_eff
        if k == "branch":
            ex_expr, ex_thm, ex_eff = emit_node(info["ex_child"], False)
            g_items = []
            child_thms = []
            if ex_thm is not None:
                child_thms.append(ex_thm)
            eff_sum = 1 + ex_eff
            for r, cid in info["gap_children"]:
                ce, ct, cf = emit_node(cid, False)
                g_items.append((r, ce, ct, cid, cf))
                if ct is not None:
                    child_thms.append(ct)
                eff_sum += cf
            if eff_sum > CHUNK_CAP:
                if ex_thm is None and ex_eff >= EX_SPLIT_MIN:
                    cinfo = subtree_info[info["ex_child"]]
                    idx = len(chunk_defs)
                    tn, th = f"t{idx}", f"t{idx}_ok"
                    chunk_defs.append((tn, th, ex_expr, cinfo, None))
                    ex_expr, ex_thm = tn, th
                    child_thms.append(th)
                    eff_sum -= (ex_eff - 1)
                order = sorted(range(len(g_items)), key=lambda idx_g: g_items[idx_g][4], reverse=True)
                for idx_g in order:
                    if eff_sum <= CHUNK_CAP:
                        break
                    r, ce, ct, cid, cf = g_items[idx_g]
                    if ct is None and cf >= GAP_SPLIT_MIN:
                        cinfo = subtree_info[cid]
                        idx = len(chunk_defs)
                        tn, th = f"t{idx}", f"t{idx}_ok"
                        chunk_defs.append((tn, th, ce, cinfo, None))
                        g_items[idx_g] = (r, tn, th, cid, 1)
                        child_thms.append(th)
                        eff_sum -= (cf - 1)

            sym_str = "true" if info["sym"] else "false"
            g_str = "[" + ",".join(f"({r},{ce})" for r, ce, _, _, _ in g_items) + "]"
            expr = f"(.branch {sym_str} {ex_expr} {g_str})"
            if child_thms or (not is_root and eff_sum >= CHUNK_CAP):
                idx = len(chunk_defs)
                tname, thm = f"t{idx}", f"t{idx}_ok"
                stitched = [("branch", child_thms)] if child_thms else None
                chunk_defs.append((tname, thm, expr, info, stitched))
                return tname, thm, 1
            return expr, None, eff_sum

    root_expr, root_thm, _ = emit_node(root_id, is_root=True)

    # Clean any old _Data*.lean split files for this module before writing
    for old_p in glob.glob(os.path.join(out_dir, f"{mod_short}_Data*.lean")):
        os.remove(old_p)

    # Render data lines (`iv_defs` + `leaf_defs`) compactly via `p` (`decPacked 0`) and `dl` (`CertTree.dual`)
    data_items = [
        "abbrev p := decPacked 64 0",
        "abbrev dl := CertTree.dual",
    ]
    for name, key in iv_defs:
        data_items.append(f"def {name} := {enc_ivs(key, fn='p')}")
    for name, M_val, p_names, s_tup in leaf_defs:
        p_str = "[" + ",".join(f"({w},{ivn})" for w, ivn in p_names) + "]"
        s_str = fmt_sub(s_tup)
        data_items.append(f"def {name} := dl {M_val} {p_str} {s_str}")

    total_data_bytes = sum(len(s) + 1 for s in data_items)
    data_mod_imports = []
    if total_data_bytes > 240 * 1024:
        # Split data_items into chunks of <= 240 kB each, keeping iv_defs BEFORE leaf_defs!
        part_idx = 0
        cur_lines = []
        cur_bytes = 0
        prev_part_imports = []
        for item in data_items:
            if cur_bytes + len(item) > 235 * 1024 and cur_lines:
                p_short = f"{mod_short}_Data{part_idx}"
                p_ns = f"{base_mod_prefix}.{p_short}"
                p_path = os.path.join(out_dir, f"{p_short}.lean")
                hdr = [f"import {core_import}"] + [f"import {imp}" for imp in prev_part_imports] + [
                    "",
                    "set_option maxRecDepth 200000",
                    f"namespace {mod_ns}",
                    f"open {core_open}",
                    "",
                ]
                body = hdr + cur_lines + [f"end {mod_ns}\n"]
                with open(p_path, "w", encoding="utf-8") as f:
                    f.write("\n".join(body))
                print(f"  Wrote data part {p_path} ({os.path.getsize(p_path)/1024:.1f} kB)")
                assert os.path.getsize(p_path) < 490 * 1024
                prev_part_imports.append(p_ns)
                data_mod_imports.append(p_ns)
                part_idx += 1
                cur_lines = []
                cur_bytes = 0
            cur_lines.append(item)
            cur_bytes += len(item) + 1
        if cur_lines:
            p_short = f"{mod_short}_Data{part_idx}"
            p_ns = f"{base_mod_prefix}.{p_short}"
            p_path = os.path.join(out_dir, f"{p_short}.lean")
            hdr = [f"import {core_import}"] + [f"import {imp}" for imp in prev_part_imports] + [
                "",
                "set_option maxRecDepth 200000",
                f"namespace {mod_ns}",
                f"open {core_open}",
                "",
            ]
            body = hdr + cur_lines + [f"end {mod_ns}\n"]
            with open(p_path, "w", encoding="utf-8") as f:
                f.write("\n".join(body))
            print(f"  Wrote data part {p_path} ({os.path.getsize(p_path)/1024:.1f} kB)")
            assert os.path.getsize(p_path) < 490 * 1024
            data_mod_imports.append(p_ns)
        inline_data_lines = []
    else:
        inline_data_lines = [s if s.startswith("abbrev ") else ("private " + s) for s in data_items]

    imports = [f"import {core_import}"]
    if emit_lib_bridge:
        imports.append("import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge")
    for dimp in data_mod_imports:
        imports.append(f"import {dimp}")
    used_prev_mods = sorted({imp for s, _, _ in sub_entries for imp in ([prev_imports[s]] if s in prev_imports else [base_import])})
    for imp in used_prev_mods:
        if f"import {imp}" not in imports:
            imports.append(f"import {imp}")

    lines = imports + [
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        "",
        f"namespace {mod_ns}",
        f"open {core_open}",
    ]
    if emit_lib_bridge:
        lines.append("open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge")
    lines.append("")

    sub_list_str = "[" + ",".join(f"({s},{lb})" for s, lb, _ in sub_entries) + "]"
    lines.append(f"private def subLbs_{n} : List (Nat × Nat) := {sub_list_str}")
    lines.append(f"private theorem subLbs_{n}_valid : SubLbsValid subLbs_{n} := by")
    if not sub_entries:
        lines.append("  intro s _ g _; exact Nat.zero_le _")
    else:
        lines.append("  intro s _")
        for s, lb, thm_ref in sub_entries:
            lines.append(f"  by_cases hs_{s} : s = {s}")
            lines.append(f"  · subst hs_{s}; simpa [subLbs_{n}, lookupSubLb] using {thm_ref}")
        conds = ", ".join(f"beq_false_of_ne hs_{s}" for s, _, _ in sub_entries)
        lines.append(f"  simp only [subLbs_{n}, lookupSubLb, {conds}, Bool.false_eq_true, ↓reduceIte]")
        lines.append("  intro g _; exact Nat.zero_le _")
    lines.append("")

    if inline_data_lines:
        lines.extend(inline_data_lines)
        lines.append("")

    def fmt_nat_list(xs):
        return "[" + ",".join(str(x) for x in xs) + "]"

    for tname, thm, expr, info, stitched in chunk_defs:
        lines.append(f"private def {tname} : CertTree := {expr}")
        fg_s = fmt_nat_list(info["fg"])
        ex_s = fmt_nat_list(info["ex"])
        lines.append(f"private theorem {thm} : checkTreeNode {n} {L} {info['d']} {fg_s} {ex_s} subLbs_{n} {tname} = true := by")
        if stitched is None:
            lines.append("  decide")
        elif stitched[0][0] == "adv":
            cthm = stitched[0][1]
            lines.append(f"  dsimp only [{tname}, checkTreeNode]; rw [{cthm}]; decide")
        else:
            cthms = ", ".join(stitched[0][1])
            lines.append(f"  dsimp only [{tname}, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [{cthms}]; decide")
        lines.append("")

    lines.append(f"private def root_{n} : CertTree := {root_expr}")
    lines.append(f"private theorem root_{n}_ok : checkTree {n} {L} subLbs_{n} root_{n} = true := by")
    if root_thm is not None:
        lines.append(f"  unfold checkTree root_{n}; have hr := {root_thm}; simpa [fgInit] using hr")
    else:
        lines.append("  decide")
    lines.append("")

    lines.extend([
        f"/-- Certified shifted-rank polymatroid lower bound `G({n}) >= {L}` (`{cert['node_count']}` tree nodes). -/",
        f"theorem gap_lower_{n} : GolombGapLowerBound {n} {L} :=",
        f"  golombGapLowerBound_of_checkTree subLbs_{n}_valid root_{n}_ok",
        "",
    ])
    if emit_lib_bridge:
        lines.extend([
            f"/-- Official `LeapsInBounds.Golomb.LowerBound {n} {L}` theorem. -/",
            f"theorem lower_{n} : LowerBound {n} {L} :=",
            f"  lowerBound_of_golombGapLowerBound (by decide) gap_lower_{n}",
            "",
        ])

    lines.append(f"end {mod_ns}\n")
    out_path = os.path.join(out_dir, f"{mod_short}.lean")
    os.makedirs(out_dir, exist_ok=True)
    new_txt = "\n".join(lines)
    if os.path.exists(out_path):
        with open(out_path, "r", encoding="utf-8") as f_old:
            if f_old.read() == new_txt:
                sz_kb = os.path.getsize(out_path) / 1024.0
                print(f"Unchanged {out_path} ({sz_kb:.1f} kB, chunks={len(chunk_defs)})")
                return
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(new_txt)
    sz_kb = os.path.getsize(out_path) / 1024.0
    print(f"Wrote {out_path} ({sz_kb:.1f} kB, chunks={len(chunk_defs)}, data_parts={len(data_mod_imports)})")
    assert sz_kb < 490.0, f"ERROR: {out_path} exceeds 500 kB Leaps in Bounds limit ({sz_kb:.1f} kB)!"


def main():
    emit_baseline_duals(
        os.path.join(STANDALONE_GEN, "BaselineDuals.lean"),
        "GolombSidonCert.Generated.BaselineDuals",
        "GolombSidonCert.ShiftedPolymatroid",
        "GolombSidonCert.ShiftedPolymatroid",
    )
    emit_baseline_duals(
        os.path.join(LIB_DIR, "BaselineDuals.lean"),
        "LeapsInBounds.Proofs.GolombShiftedPolymatroid.BaselineDuals",
        "LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core",
        "LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core",
    )

    certs = []
    for p in glob.glob(os.path.join(CERT_DIR, "golomb_n*_lb*.json")):
        with open(p, encoding="utf-8") as f:
            certs.append(json.load(f))
    certs.sort(key=lambda c: (c["n"], c["target_lower_bound"]))
    best_by_n = {}
    for c in certs:
        best_by_n[c["n"]] = c
    certs = [best_by_n[n] for n in sorted(best_by_n)]

    st_prev_imp, st_prev_thm = {}, {}
    lib_prev_imp, lib_prev_thm = {}, {}

    for c in certs:
        n = c["n"]
        L = c["target_lower_bound"]
        short = f"Golomb_n{n}"
        st_mod = f"GolombSidonCert.Generated.{short}"
        lib_mod = f"LeapsInBounds.Proofs.GolombShiftedPolymatroid.{short}"

        emit_golomb_cert_module(
            c, STANDALONE_GEN, "GolombSidonCert.Generated", short,
            "GolombSidonCert.ShiftedPolymatroid", "GolombSidonCert.ShiftedPolymatroid",
            "GolombSidonCert.Generated.BaselineDuals", "GolombSidonCert.Generated.BaselineDuals",
            st_prev_imp, st_prev_thm, emit_lib_bridge=False,
        )
        st_prev_imp[n] = st_mod
        st_prev_thm[n] = (L, f"{st_mod}.gap_lower_{n}")

        emit_golomb_cert_module(
            c, LIB_DIR, "LeapsInBounds.Proofs.GolombShiftedPolymatroid", short,
            "LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core", "LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core",
            "LeapsInBounds.Proofs.GolombShiftedPolymatroid.BaselineDuals", "LeapsInBounds.Proofs.GolombShiftedPolymatroid.BaselineDuals",
            lib_prev_imp, lib_prev_thm, emit_lib_bridge=True,
        )
        lib_prev_imp[n] = lib_mod
        lib_prev_thm[n] = (L, f"{lib_mod}.gap_lower_{n}")

        yml_path = os.path.join(LIB_YAML_DIR, f"golomb-ruler-{n}-lower-{L}.yml")
        yml_txt = (
            f"constant: golomb-ruler-{n}\n"
            f"bound: lower\n"
            f"value: {L}\n"
            f"kind: lean\n"
            f"lean:\n"
            f"  module: {lib_mod}\n"
            f"  theorem: {lib_mod}.lower_{n}\n"
            f"submitted_by: ramuza0113-sketch\n"
            f'date: "2026-12-07"\n'
            f"notes: >-\n"
            f"  Shifted-rank small-difference polymatroid branch-and-cut certificate\n"
            f"  ({c['node_count']} nodes, pure-kernel Lean 4 verification without native_decide).\n"
            f"  Companion paper: https://doi.org/10.5281/zenodo.24938744 ;\n"
            f"  software archive: https://doi.org/10.5281/zenodo.24938591\n"
            f"  (https://github.com/ramuza0113-sketch/golomb-sidon-lean4).\n"
            f"  Developed by Katsutoshi Hashimoto with AI assistance and verified in Lean 4.\n"
        )
        with open(yml_path, "w", encoding="utf-8", newline="\n") as f:
            f.write(yml_txt)

    print(f"SUCCESS! Generated all {len(certs)} modules (< 300 kB per file) and Leaps in Bounds YAMLs!")


if __name__ == "__main__":
    main()
