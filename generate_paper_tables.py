#!/usr/bin/env python3
"""
Auto-generate LaTeX table snippets directly from `verified_records_master.json`
to guarantee zero hand-typed numerical transcription in `paper/main.tex`.
"""

from fractions import Fraction
import json
import math
import os

ROOT = os.path.dirname(os.path.abspath(__file__))


def fmt_num(n: int) -> str:
    return f"{n:,d}".replace(",", "{,}")


def main():
    with open(os.path.join(ROOT, "verified_records_master.json"), encoding="utf-8") as f:
        master = json.load(f)

    wt_exp = master["wt_triples"]["explicit_k30"]
    wt_asym = master["wt_triples"]["asymptotic_k475"]

    out = []
    out.append("% === AUTO-GENERATED TABLE 1: DYADIC STRONG WT-TRIPLES ===")
    for label, rec in [("Explicit ($k \\ge 30$)", wt_exp), ("Asymptotic ($k \\ge 475$)", wt_asym)]:
        a = Fraction(rec["alpha_num"], rec["alpha_den"])
        b = Fraction(rec["beta_num"], rec["beta_den"])
        two_sqrt = 2.0 * math.sqrt(float(a * b))
        sqrt_ab = 0.5 * two_sqrt
        k0 = 4.0 * (1.0 + rec["upsilon"] * math.sqrt(float(b / a))) ** 2
        b_up = Fraction(rec["certified_2sqrt_ab_upper_num"], rec["certified_2sqrt_ab_upper_den"])
        out.append(
            f"% {label}: ups={rec['upsilon']}, N={rec['N']}, K={rec['K']}, D=2^20={rec['D']}\n"
            f"% alpha = {rec['alpha_num']} / {rec['alpha_den']} ({float(a):.8f})\n"
            f"% beta  = {rec['beta_num']} / {rec['beta_den']} ({float(b):.8f})\n"
            f"% 2*sqrt(alpha*beta) = {two_sqrt:.8f} < {rec['certified_2sqrt_ab_upper_num']}/{rec['certified_2sqrt_ab_upper_den']} = {float(b_up):.7f}\n"
            f"% sqrt(alpha*beta)   = {sqrt_ab:.8f}, k_0 = {k0:.5f} < {rec['certified_k_threshold']}"
        )

    out.append("\n% === AUTO-GENERATED TABLE 2: FINITE GOLOMB RULER CERTIFICATES ===")
    for rec in master["finite_golomb_lower_bounds"]:
        n = rec["n"]
        prev_l = fmt_num(rec["previous_lean_lower_bound"])
        new_l = fmt_num(rec["certified_lower_bound"])
        ub = fmt_num(rec["known_upper_bound"])
        nodes = fmt_num(rec["node_count"])
        lps = fmt_num(rec["lp_count"])
        status = "Exact ($G(" + str(n) + ") = " + new_l + "$)" if rec["exact_closed"] else f"$+{rec['improvement']}$ lower bound"
        out.append(
            f"$G({n})$ & ${prev_l}$ & $\\mathbf{{{new_l}}}$ & ${ub}$ & ${nodes}$ & ${lps}$ & {status} \\\\"
        )

    preview_path = os.path.join(ROOT, "generated_tables_preview.txt")
    with open(preview_path, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()
