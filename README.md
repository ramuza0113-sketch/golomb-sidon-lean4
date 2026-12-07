# Formal Verification of Sidon Set WT-Triples and Shifted-Rank Polymatroid Bounds for Golomb Rulers (`Lean 4`)

Companion formal verification package, exact 64-bit dyadic ($D = 2^{20}$) strong WT-triple certificates, shifted-rank small-difference polymatroid proof trees, and zero-float standard-library Python verifier for the paper:

> **Katsutoshi Hashimoto**, *"On the Uniform Distribution, Diameter, and Shifted-Rank Polymatroid Bounds for Sidon Sets and Golomb Rulers"* (December 2026).
> - **Preprint (Zenodo DOI)**: [`10.5281/zenodo.24938744`](https://doi.org/10.5281/zenodo.24938744)
> - **Software & Formal Proofs Archive (Zenodo DOI)**: [`10.5281/zenodo.24938591`](https://doi.org/10.5281/zenodo.24938591)
> - **GitHub Repository**: [`ramuza0113-sketch/golomb-sidon-lean4`](https://github.com/ramuza0113-sketch/golomb-sidon-lean4)

---

## Main Mathematical & Formal Results

1. **Unconditional Resolution of Conjecture 4.1 of Carter, O'Bryant, and Tao (`arXiv:2610.36207`)**:
   - **Theorem 1.1 (Sharp Uniform Distribution)**: Replaces split two-table testing with a single two-level step table $T = c_2 t_{\sigma_{\mathrm{full}}} + (c_1 - c_2) t_{\sigma_1}$, removing the extra $\sqrt{2}$ factor ($\sqrt{8\alpha\beta} \mapsto 2\sqrt{\alpha\beta}$) across all $1 \le \ell \le k$ and $b \in \mathbb{R}$.
   - **Theorem 1.2 & Corollary 1.3 (Sharp Maximum Adjacent Gap)**: Excises an empty gap subinterval from the deterministic plateau of a single table, proving $\max_{1 \le i < k}(a_{i+1}-a_i) < (2\sqrt{\beta(\alpha+\upsilon)} - b)k^{3/2}/\gamma + 2$ for arbitrary (non-strong) WT-triples and repairing/generalizing Cilleruelo's 2010 Sidon gap bound to all $\gamma \ge 1$.
2. **Asymmetric Two-Sided NNLS Duality & Certified 64-Bit Dyadic Strong WT-Triples (`D = 2^20 = 1,048,576`)**:
   - **`WTExplicitK30` ($\upsilon = 3, N = 96, K = 6$)**: Certifies $2\sqrt{\alpha\beta} = 1.88972086\dots < 1889721/1000000 = 1.889721$ with threshold $k_0 = 29.1241\dots < 30$, giving an all-$k$ explicit Sidon bound $\mathrm{diam}(\mathcal{A}) > k^2 - 1.889721\, k^{3/2}$ and $|\mathcal{A}| \le N^{1/2} + 0.9448605\, N^{1/4} + 0.471$ **with zero reliance on external distributed exhaustive searches for $k \le 28$** (covered for $2 \le k \le 29$ directly by `BaselineDuals.lean`).
   - **`WTAsymptotic` ($\upsilon = 10, N = 300, K = 6$)**: Certifies $2\sqrt{\alpha\beta} = 1.88577963\dots < 94289/50000 = 1.88578$ ($\sqrt{\alpha\beta} < 0.94289$) for all $k \ge 475$, piercing below the heuristic $1.886$ estimate of Carter, O'Bryant, and Tao (Conjecture 5.2) and improving Hou and Zhao (`arXiv:2607.01169`).
3. **Shifted-Rank Small-Difference Polymatroid Hierarchy for Finite Golomb Rulers $G(n)$**:
   - Proves that all prior formal `Lean 4` bounds ($7 \le n \le 30$) sit at the exact integer ceiling of the unshifted order-statistic polymatroid LP, and certifies **15 improved pure-kernel `Lean 4` lower bounds**, including **4 exact closures**:
     - Exact values: $G(7) = 25$, $G(8) = 34$, $G(9) = 44$, $G(10) = 55$.
     - Improved formal lower bounds: $G(11) \ge 68$, $G(12) \ge 83$, $G(13) \ge 99$, $G(14) \ge 117$, $G(18) \ge 205$, $G(19) \ge 231$, $G(21) \ge 288$, $G(23) \ge 352$, $G(25) \ge 423$, $G(26) \ge 461$, $G(27) \ge 501$.

---

## Repository Structure

- `lean4/`: Standalone zero-dependency `Lean 4` package (`leanprover/lean4:v4.36.0`, zero external dependencies, `0 sorry`, `0 native_decide`, standard axioms only).
  - `GolombSidonCert/SidonWTTheory.lean`: Polynomial identities, discriminant factorization, division-free gap lemma, affine grid-endpoint reduction, and 64-bit dyadic strong WT-triple checker.
  - `GolombSidonCert/ShiftedPolymatroid.lean`: Soundness proof of the shifted-rank small-difference polymatroid tree checker (`scanUnblocked_le_sum`, reflection symmetry, inductive subruler inheritance, `golombGapLowerBound_of_checkTree`).
  - `GolombSidonCert/Generated/`: Certified dyadic strong WT-triple modules (`WTExplicitK30.lean`, `WTAsymptotic.lean`), baseline unshifted duals (`BaselineDuals.lean` for $2 \le n \le 29$), and all 15 finite Golomb ruler trees (`Golomb_n7.lean` through `Golomb_n27.lean`).
  - `scripts/verify_axioms.lean`: Prints `#print axioms` across all 59 exported theorems.
- `certificates/`: Raw JSON certificates for both dyadic strong WT-triples and all 15 finite Golomb ruler proof trees.
- `verify_all_certificates.py`: Standalone zero-float Python verifier (uses only Python standard library `fractions.Fraction` and exact `int`, with zero floating-point arithmetic) generating `verified_records_master.json`.
- `generate_paper_tables.py`: Automatically generates the LaTeX tables from `verified_records_master.json`.
- `paper/`: Pure 7-bit ASCII LaTeX manuscript (`main.tex`).

---

## Quick Verification

### 1. Standalone Zero-Float Python Verifier (~2 seconds)
```bash
python3 verify_all_certificates.py
```

### 2. Pure-Kernel `Lean 4` Verification (`leanprover/lean4:v4.36.0`)
```bash
cd lean4
lake build
lake env lean scripts/verify_axioms.lean
```

---

## License

Released under the [MIT License](LICENSE).
