import json
import os
import shutil

SRC_DIR = r"C:\Users\katsu\.gemini\antigravity\brain\74a0b053-e57a-4ed2-bd0e-efd8715e01e6\scratch\golomb_wt_certs"
CERT_DIR = r"c:\Users\hashi\AI B\golomb_sidon_2026\certificates"
GEN_DIR = r"c:\Users\hashi\AI B\golomb_sidon_2026\lean4\GolombSidonCert\Generated"


def fmt_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_matrix(mat):
    rows = ["  " + fmt_list(r) for r in mat]
    return "[\n" + ",\n".join(rows) + "\n]"


def emit_wt_module(mod_name, json_path, prefix, b_num, b_den, k_int, sqrt_k_num, sqrt_k_den, chunks):
    with open(json_path, encoding="utf-8") as f:
        d = json.load(f)
    ups = d["upsilon"]
    N = d["N"]
    K = d["K"]
    D = d["D"]
    p_num = d["p_num"]
    W = d["W_int"]
    H = d["H_int"]
    a_num = d["alpha_num"]
    a_den = d["alpha_den"]
    bt_num = d["beta_num"]
    bt_den = d["beta_den"]

    # Sanity-check threshold k0 < k_int in exact integer arithmetic:
    # sqrt_k_num^2 <= k_int * sqrt_k_den^2  AND  sqrt_k_num > 2 * sqrt_k_den
    # AND  4 * ups^2 * bt_num * a_den * sqrt_k_den^2 < (sqrt_k_num - 2 * sqrt_k_den)^2 * a_num * bt_den
    assert sqrt_k_num * sqrt_k_num <= k_int * sqrt_k_den * sqrt_k_den
    assert sqrt_k_num > 2 * sqrt_k_den
    lhs_k0 = 4 * ups * ups * bt_num * a_den * sqrt_k_den * sqrt_k_den
    rhs_k0 = (sqrt_k_num - 2 * sqrt_k_den) ** 2 * a_num * bt_den
    assert lhs_k0 < rhs_k0, (lhs_k0, rhs_k0)

    # Sanity-check 4 * a_num * bt_num * b_den^2 < b_num^2 * a_den * bt_den
    assert 4 * a_num * bt_num * b_den * b_den < b_num * b_num * a_den * bt_den

    lines = [
        "import GolombSidonCert.SidonWTTheory",
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
        f"namespace GolombSidonCert.Generated.{mod_name}",
        "open GolombSidonCert.SidonWTTheory",
        "",
        f"def {prefix}_ups : Nat := {ups}",
        f"def {prefix}_N : Nat := {N}",
        f"def {prefix}_K : Nat := {K}",
        f"def {prefix}_D : Nat := {D}",
        f"def {prefix}_alphaNum : Nat := {a_num}",
        f"def {prefix}_alphaDen : Nat := {a_den}",
        f"def {prefix}_betaNum : Nat := {bt_num}",
        f"def {prefix}_betaDen : Nat := {bt_den}",
        f"def {prefix}_bNum : Nat := {b_num}",
        f"def {prefix}_bDen : Nat := {b_den}",
        f"def {prefix}_p : List Nat := {fmt_list(p_num)}",
        f"def {prefix}_W : List (List Nat) := {fmt_matrix(W)}",
        f"def {prefix}_H : List (List Nat) := {fmt_matrix(H)}",
        "",
        f"theorem {prefix}_header_valid :",
        f"    checkDyadicStrongWTHeader {prefix}_ups {prefix}_N {prefix}_K {prefix}_D",
        f"      {prefix}_p {prefix}_W {prefix}_H",
        f"      {prefix}_alphaNum {prefix}_alphaDen {prefix}_betaNum {prefix}_betaDen = true := by",
        "  decide",
        "",
    ]

    total_knots = 2 * N + 1
    assert sum(chunks) == total_knots
    offset = 0
    for idx, c_len in enumerate(chunks):
        h_expr = f"{prefix}_H" if offset == 0 else f"(dropAllRows {offset} {prefix}_H)"
        lines.extend([
            f"theorem {prefix}_knots_chunk_{idx} :",
            f"    checkKnotsRange ({prefix}_D * {prefix}_D * {prefix}_D) {prefix}_p {prefix}_W {c_len} {h_expr} = true := by",
            "  decide",
            "",
        ])
        offset += c_len

    # Stitch chunks using checkKnotsRange_append
    lines.extend([
        f"theorem {prefix}_all_knots_valid :",
        f"    checkKnotsRange ({prefix}_D * {prefix}_D * {prefix}_D) {prefix}_p {prefix}_W (2 * {prefix}_N + 1) {prefix}_H = true := by",
    ])
    if len(chunks) == 1:
        lines.append(f"  exact {prefix}_knots_chunk_0")
    else:
        acc = chunks[0]
        lines.append(f"  have h0 := {prefix}_knots_chunk_0")
        for idx in range(1, len(chunks)):
            c_len = chunks[idx]
            lines.append(
                f"  have h{idx} : checkKnotsRange ({prefix}_D * {prefix}_D * {prefix}_D) {prefix}_p {prefix}_W {acc + c_len} {prefix}_H = true :="
            )
            lines.append(
                f"    checkKnotsRange_append ({prefix}_D * {prefix}_D * {prefix}_D) {prefix}_p {prefix}_W {prefix}_H {acc} {c_len} h{idx - 1} {prefix}_knots_chunk_{idx}"
            )
            acc += c_len
        lines.append(f"  exact h{len(chunks) - 1}")
    lines.append("")

    lines.extend([
        f"theorem {prefix}_product_strict_bound :",
        f"    Nat.blt (4 * {prefix}_alphaNum * {prefix}_betaNum * {prefix}_bDen * {prefix}_bDen)",
        f"            ({prefix}_bNum * {prefix}_bNum * {prefix}_alphaDen * {prefix}_betaDen) = true := by",
        "  decide",
        "",
        f"/-- Pure-kernel certification that `({ups}, alpha, beta)` is a strong WT-triple with",
        f"`2 * sqrt(alpha * beta) < {b_num} / {b_den}` (`= {b_num / b_den:.7f}`). -/",
        f"theorem {prefix}_strong_wt_certified :",
        f"    checkDyadicStrongWT {prefix}_ups {prefix}_N {prefix}_K {prefix}_D",
        f"      {prefix}_p {prefix}_W {prefix}_H",
        f"      {prefix}_alphaNum {prefix}_alphaDen {prefix}_betaNum {prefix}_betaDen",
        f"      {prefix}_bNum {prefix}_bDen = true := by",
        "  unfold checkDyadicStrongWT",
        f"  rw [{prefix}_header_valid, {prefix}_all_knots_valid, {prefix}_product_strict_bound]",
        "  rfl",
        "",
        f"/-- Pure-kernel certification that the applicability threshold `k0 = 4 * (1 + ups * sqrt(beta / alpha))^2`",
        f"is strictly less than `{k_int}` (`({sqrt_k_num}/{sqrt_k_den})^2 <= {k_int}`). -/",
        f"theorem {prefix}_threshold_lt_{k_int} :",
        f"    ({sqrt_k_num} * {sqrt_k_num} ≤ {k_int} * {sqrt_k_den} * {sqrt_k_den}) ∧",
        f"    (2 * {sqrt_k_den} < {sqrt_k_num}) ∧",
        f"    (4 * {prefix}_ups * {prefix}_ups * {prefix}_betaNum * {prefix}_alphaDen * {sqrt_k_den} * {sqrt_k_den}",
        f"      < ({sqrt_k_num} - 2 * {sqrt_k_den}) * ({sqrt_k_num} - 2 * {sqrt_k_den}) * {prefix}_alphaNum * {prefix}_betaDen) := by",
        "  decide",
        "",
        f"end GolombSidonCert.Generated.{mod_name}",
        "",
    ])

    os.makedirs(GEN_DIR, exist_ok=True)
    out_lean = os.path.join(GEN_DIR, f"{mod_name}.lean")
    with open(out_lean, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))
    print(f"Wrote {out_lean} ({os.path.getsize(out_lean) / 1024.0:.1f} kB)")


def main():
    os.makedirs(CERT_DIR, exist_ok=True)
    for fn in ("wt_explicit_k30.json", "wt_asymptotic.json"):
        shutil.copy2(os.path.join(SRC_DIR, fn), os.path.join(CERT_DIR, fn))

    # 1. Explicit all-k witness: 2*sqrt(ab) = 1.889720868... < 1889721 / 1000000, k0 = 29.124 < 30
    emit_wt_module(
        "WTExplicitK30",
        os.path.join(CERT_DIR, "wt_explicit_k30.json"),
        "wtExplicitK30",
        b_num=1889721,
        b_den=1000000,
        k_int=30,
        sqrt_k_num=5477,
        sqrt_k_den=1000,
        chunks=[97, 96],
    )

    # 2. Asymptotic world-record witness: 2*sqrt(ab) = 1.8857796388... < 188578 / 100000 (= 94289 / 50000), k0 = 474.2855 < 475
    emit_wt_module(
        "WTAsymptotic",
        os.path.join(CERT_DIR, "wt_asymptotic.json"),
        "wtAsymptotic",
        b_num=94289,
        b_den=50000,
        k_int=475,
        sqrt_k_num=21794,
        sqrt_k_den=1000,
        chunks=[120, 120, 120, 120, 121],
    )


if __name__ == "__main__":
    main()
