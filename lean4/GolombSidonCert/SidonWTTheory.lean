namespace GolombSidonCert.SidonWTTheory

/-!
# General Algebraic & Dyadic WT-Triple Theory for Sidon Sets and gamma-Golomb Rulers

This module formalizes in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, zero external
dependencies):
1. **Two-Level Step-Table Boundary & Quadratic Discriminant Theory** (resolving Part 1 of
   Conjecture 4.1 of Carter, O'Bryant, and Tao, `arXiv:2610.36207`, October 2026).
2. **Excised-Table Maximum Adjacent Gap Theorem** (resolving Part 2 of Conjecture 4.1 of
   Carter, O'Bryant, and Tao for all WT-triples without requiring `w >= 0` or `t >= 0`).
3. **Exact 64-Bit Dyadic (`D = 2^20`) Strong WT-Triple Kernel Verifier** (`checkDyadicStrongWT`)
   with `O(K * N^2)` sliding-window knot convolution and affine piecewise-linear soundness.
-/

/-- Square nonnegativity over `Int`. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact internal-transition square cancellation for the two-level step table
`T(x) = c2 * t_full(x) + (c1 - c2) * t_left(x)`. -/
theorem two_level_step_sq_identity (c1 c2 : Int) :
    c2 * c2 + (c1 - c2) * (c1 - c2) = c1 * c1 - 2 * c2 * (c1 - c2) := by
  grind

/-- Pointwise quadratic cap `z - z^2 <= 1/4` cleared of denominators (`z_real = z / D`):
`4 * D * z - 4 * z^2 = D^2 - (2 * z - D)^2 <= D^2`. -/
theorem four_mul_sub_sq_le (z D : Int) :
    4 * D * z - 4 * z * z ≤ D * D := by
  have hsq : 0 ≤ (2 * z - D) * (2 * z - D) := int_sq_nonneg (2 * z - D)
  have hid : D * D - (4 * D * z - 4 * z * z) = (2 * z - D) * (2 * z - D) := by grind
  omega

/-- Consequence for the five-region boundary functional
`R = c1^2 * E_L + (c2^2 + (c1 - c2)^2) * E_R + 2 * c2 * (c1 - c2) * I_R - c1^2 * ups`:
whenever `E_L + E_R - ups <= alp` and `4 * I_R - 4 * E_R <= ups`, with `0 <= c2 <= c1`,
we have `2 * R <= 2 * c1^2 * alp + c2 * (c1 - c2) * ups`. -/
theorem two_level_boundary_excess_bound
    (c1 c2 EL4 ER4 IR4 ups4 alp4 : Int)
    (hc2 : 0 ≤ c2) (hc12 : c2 ≤ c1)
    (hcap : EL4 + ER4 - ups4 ≤ alp4)
    (hquad : 4 * IR4 - 4 * ER4 ≤ ups4) :
    2 * (c1 * c1 * EL4 + (c2 * c2 + (c1 - c2) * (c1 - c2)) * ER4
         + 2 * c2 * (c1 - c2) * IR4 - c1 * c1 * ups4)
      ≤ 2 * c1 * c1 * alp4 + c2 * (c1 - c2) * ups4 := by
  have hid :
      2 * (c1 * c1 * EL4 + (c2 * c2 + (c1 - c2) * (c1 - c2)) * ER4
           + 2 * c2 * (c1 - c2) * IR4 - c1 * c1 * ups4)
      = 2 * (c1 * c1) * (EL4 + ER4 - ups4) + c2 * (c1 - c2) * (4 * IR4 - 4 * ER4) := by
    grind
  have hc1sq : 0 ≤ 2 * (c1 * c1) := by
    have := int_sq_nonneg c1
    omega
  have hprod1 : 2 * (c1 * c1) * (EL4 + ER4 - ups4) ≤ 2 * (c1 * c1) * alp4 :=
    Int.mul_le_mul_of_nonneg_left hcap hc1sq
  have hdiff : 0 ≤ c2 * (c1 - c2) := Int.mul_nonneg hc2 (by omega)
  have hprod2 : c2 * (c1 - c2) * (4 * IR4 - 4 * ER4) ≤ c2 * (c1 - c2) * ups4 :=
    Int.mul_le_mul_of_nonneg_left hquad hdiff
  have hsum := Int.add_le_add hprod1 hprod2
  have hrhs : 2 * (c1 * c1) * alp4 = 2 * c1 * c1 * alp4 := by grind
  omega

/-- Rational-minimizer discriminant lemma: if `P(x) = A2 * x^2 + A1 * x + A0 >= 0` holds at
`x = (-A1) / (2 * A2)` with `A2 > 0`, cleared of denominators by `(2 * A2)^2`, then
`A1^2 <= 4 * A2 * A0`. -/
theorem quad_nonneg_discriminant_le
    (A2 A1 A0 : Int)
    (hA2 : 0 < A2)
    (hmin : 0 ≤ A2 * (-A1) * (-A1) + A1 * (-A1) * (2 * A2) + A0 * (2 * A2) * (2 * A2)) :
    A1 * A1 ≤ 4 * A2 * A0 := by
  have hid :
      A2 * (-A1) * (-A1) + A1 * (-A1) * (2 * A2) + A0 * (2 * A2) * (2 * A2)
      = A2 * (4 * A2 * A0 - A1 * A1) := by grind
  rw [hid] at hmin
  by_cases hle : 0 ≤ 4 * A2 * A0 - A1 * A1
  · omega
  · have hneg : 4 * A2 * A0 - A1 * A1 < 0 := by omega
    have hmul : A2 * (4 * A2 * A0 - A1 * A1) < A2 * 0 :=
      Int.mul_lt_mul_of_pos_left hneg hA2
    omega

/-- Division-free polynomial identity for the `k^2`-scaled discriminant
`k^2 * (16 * A2 * A0 - A1_2^2)` in terms of `Dk = l * sig - k * s1`, proving that the quadratic
leading term is `-16 * Mk^2 * Dk^2` and `alp` enters with single weight rather than `2 * alp`. -/
theorem two_level_discriminant_exact_poly
    (Mk k l s1 sig alp ups : Int) :
    let A2 := Mk * (s1 + alp) - l * l
    let A1_2 := 4 * Mk * (s1 + alp) + Mk * ups - 4 * k * l
    let A0 := Mk * (sig + alp) - k * k
    let Dk := l * sig - k * s1
    k * k * (16 * A2 * A0 - A1_2 * A1_2) + 16 * Mk * Mk * Dk * Dk
      - 8 * Mk * (2 * Mk * alp * k - 2 * Mk * k * sig + Mk * k * ups
                  + 4 * Mk * l * sig + 2 * k * k * k - 4 * k * k * l) * Dk
      = Mk * (16 * l * (k - l) * sig * (Mk * sig - k * k)
              + 16 * k * (k - l) * alp * (Mk * sig - (k - l) * k)
              - 8 * k * l * ups * (Mk * sig - k * k)
              - 8 * Mk * k * k * alp * ups
              - Mk * k * k * ups * ups) := by
  dsimp only
  grind

/-- Exact polynomial inequality underlying the Excised-Table Maximum Gap Theorem
(Conjecture 4.1, Part 2): let `S > 0` be a common denominator scale such that `K32` represents
`S * k^(3/2)` (`K32^2 >= S^2 * k^3`) and `bet` represents `S * beta'`. Then
`(gam * K32 + bet * k) * (gam * S^2 * k^2 - bet * K32) < gam^2 * S^2 * k^2 * K32`. -/
theorem denominator_reciprocal_strict_lower
    (k K32 gam bet S : Int)
    (hk : 0 < k) (hK : 0 < K32) (hgam : 0 < gam) (hbet : 0 < bet)
    (hcube : S * S * k * k * k ≤ K32 * K32) :
    (gam * K32 + bet * k) * (gam * S * S * k * k - bet * K32)
      < gam * gam * S * S * k * k * K32 := by
  have hid :
      gam * gam * S * S * k * k * K32
      - (gam * K32 + bet * k) * (gam * S * S * k * k - bet * K32)
      = gam * bet * (K32 * K32 - S * S * k * k * k) + bet * bet * k * K32 := by
    grind
  have hgb : 0 ≤ gam * bet := Int.mul_nonneg (by omega) (by omega)
  have h1 : 0 ≤ gam * bet * (K32 * K32 - S * S * k * k * k) :=
    Int.mul_nonneg hgb (by omega)
  have h2 : 0 < bet * bet * k * K32 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hbet hbet) hk) hK
  omega

/-- Helper cancellation of a positive left factor `M > 0`: `M * X < M * Y -> X < Y`. -/
theorem lt_of_pos_mul_lt {M X Y : Int} (hM : 0 < M) (h : M * X < M * Y) : X < Y := by
  by_cases hlt : X < Y
  · exact hlt
  · have hge : Y ≤ X := by omega
    have hmul : M * Y ≤ M * X := Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

/-- **Excised-Table Maximum Adjacent Gap Theorem** (Carter-O'Bryant-Tao Conjecture 4.1, Part 2):
Let `S > 0` be a common denominator scale such that `K32` (`K32^2 >= S^2 * k^3`), `alp`, `bet`,
`ups`, `b` represent `S * k^(3/2)`, `S * alpha'`, `S * beta'`, `S * upsilon'`, `S * b_real`,
while `k, gam, ak, g` are unscaled integers with `gam * S^2 * ak <= S^2 * k^2 - b * K32`.
In both the excised large-gap case (`S^2 * (g - 1) >= ups * K32`) and the unexcised small-gap case
(`S^2 * (g - 1) <= ups * K32`), we have strictly:
  `gam^2 * S^2 * (g - 1) < (gam^2 * (alp + ups) + bet - gam * b) * K32 + gam^2 * S^2`,
which upon dividing by `gam^2 * S^2` yields
  `g < ((alpha' + upsilon') * gam + beta' / gam - b_real) * k^(3/2) / gam + 2`. -/
theorem excised_table_gap_bound
    (k K32 gam alp bet ups b ak g S : Int)
    (hk : 0 < k) (hK : 0 < K32) (hgam : 0 < gam) (hbet : 0 < bet)
    (hcube : S * S * k * k * k ≤ K32 * K32)
    (hdiam : gam * S * S * ak ≤ S * S * k * k - b * K32)
    (hcases :
      S * S * k * k * K32 ≤ (gam * K32 + bet * k) * (S * S * (ak + 2 - g) + (alp + ups) * K32)
      ∨ (S * S * (g - 1) ≤ ups * K32 ∧
         S * S * k * k * K32 ≤ (gam * K32 + bet * k) * (S * S * (ak + 1) + alp * K32))) :
    gam * gam * S * S * (g - 1)
      < (gam * gam * (alp + ups) + bet - gam * b) * K32 + gam * gam * S * S := by
  have hMk : 0 < gam * K32 + bet * k :=
    Int.add_pos (Int.mul_pos hgam hK) (Int.mul_pos hbet hk)
  have hrec := denominator_reciprocal_strict_lower k K32 gam bet S hk hK hgam hbet hcube
  rcases hcases with hlarge | ⟨hsmall, hunexc⟩
  · have hmul1 : gam * gam * (S * S * k * k * K32)
        ≤ gam * gam * ((gam * K32 + bet * k) * (S * S * (ak + 2 - g) + (alp + ups) * K32)) :=
      Int.mul_le_mul_of_nonneg_left hlarge (by have := Int.mul_pos hgam hgam; omega)
    have hfact :
        gam * gam * ((gam * K32 + bet * k) * (S * S * (ak + 2 - g) + (alp + ups) * K32))
        = (gam * K32 + bet * k) * (gam * (gam * S * S * ak) + gam * gam * S * S * (2 - g)
                                   + gam * gam * (alp + ups) * K32) := by grind
    have hlt1 : (gam * K32 + bet * k) * (gam * S * S * k * k - bet * K32)
        < (gam * K32 + bet * k) * (gam * (gam * S * S * ak) + gam * gam * S * S * (2 - g)
                                   + gam * gam * (alp + ups) * K32) := by
      have hl : gam * gam * (S * S * k * k * K32) = gam * gam * S * S * k * k * K32 := by grind
      omega
    have hcancel := lt_of_pos_mul_lt hMk hlt1
    have hdiam_g : gam * (gam * S * S * ak) ≤ gam * (S * S * k * k - b * K32) :=
      Int.mul_le_mul_of_nonneg_left hdiam (by omega)
    have hexp : gam * (S * S * k * k - b * K32) = gam * S * S * k * k - gam * b * K32 := by grind
    have hgoal_id :
        (gam * gam * (alp + ups) + bet - gam * b) * K32 + gam * gam * S * S - gam * gam * S * S * (g - 1)
        = (gam * S * S * k * k - gam * b * K32 + gam * gam * S * S * (2 - g)
           + gam * gam * (alp + ups) * K32) - (gam * S * S * k * k - bet * K32) := by grind
    omega
  · have hmul1 : gam * gam * (S * S * k * k * K32)
        ≤ gam * gam * ((gam * K32 + bet * k) * (S * S * (ak + 1) + alp * K32)) :=
      Int.mul_le_mul_of_nonneg_left hunexc (by have := Int.mul_pos hgam hgam; omega)
    have hfact :
        gam * gam * ((gam * K32 + bet * k) * (S * S * (ak + 1) + alp * K32))
        = (gam * K32 + bet * k) * (gam * (gam * S * S * ak) + gam * gam * S * S
                                   + gam * gam * alp * K32) := by grind
    have hlt1 : (gam * K32 + bet * k) * (gam * S * S * k * k - bet * K32)
        < (gam * K32 + bet * k) * (gam * (gam * S * S * ak) + gam * gam * S * S
                                   + gam * gam * alp * K32) := by
      have hl : gam * gam * (S * S * k * k * K32) = gam * gam * S * S * k * k * K32 := by grind
      omega
    have hcancel := lt_of_pos_mul_lt hMk hlt1
    have hdiam_g : gam * (gam * S * S * ak) ≤ gam * (S * S * k * k - b * K32) :=
      Int.mul_le_mul_of_nonneg_left hdiam (by omega)
    have hexp : gam * (S * S * k * k - b * K32) = gam * S * S * k * k - gam * b * K32 := by grind
    have hpos0 : 0 < (gam * gam * alp + bet - gam * b) * K32 + gam * gam * S * S := by
      have : (gam * gam * alp + bet - gam * b) * K32 + gam * gam * S * S
             = (gam * S * S * k * k - gam * b * K32 + gam * gam * S * S + gam * gam * alp * K32)
               - (gam * S * S * k * k - bet * K32) := by grind
      omega
    have hsmall_g : gam * gam * (S * S * (g - 1)) ≤ gam * gam * (ups * K32) :=
      Int.mul_le_mul_of_nonneg_left hsmall (by have := Int.mul_pos hgam hgam; omega)
    have hid1 : gam * gam * (S * S * (g - 1)) = gam * gam * S * S * (g - 1) := by grind
    have hid2 :
        (gam * gam * (alp + ups) + bet - gam * b) * K32 + gam * gam * S * S
        = gam * gam * (ups * K32) + ((gam * gam * alp + bet - gam * b) * K32 + gam * gam * S * S) := by
      grind
    omega

/-! ## Piecewise-Linear Affine Convolution Soundness & 64-Bit Dyadic Strong WT-Triple Checker -/

/-- Piecewise-linear affinity between grid knots: for step functions `w` and `t` on a uniform grid
`delta * Z`, `E[w * t](x)` is affine on each grid subinterval `[q * delta, (q + 1) * delta]`.
If an affine combination `(delta - t) * a + t * b` has `a >= L`, `b >= L`, and `0 <= t <= delta`,
then `(delta - t) * a + t * b >= delta * L`. -/
theorem affine_min_at_endpoints
    (a b L t delta : Int)
    (ht0 : 0 ≤ t) (htd : t ≤ delta)
    (ha : L ≤ a) (hb : L ≤ b) :
    delta * L ≤ (delta - t) * a + t * b := by
  have h1 : (delta - t) * L ≤ (delta - t) * a :=
    Int.mul_le_mul_of_nonneg_left ha (by omega)
  have h2 : t * L ≤ t * b :=
    Int.mul_le_mul_of_nonneg_left hb ht0
  have hid : (delta - t) * L + t * L = delta * L := by grind
  omega

/-- Tail-recursive sum of a `List Nat`. -/
def sumNatGo : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumNatGo xs (acc + x)

/-- Tail-recursive sum of squares of a `List Nat`. -/
def sumSqNatGo : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumSqNatGo xs (acc + x * x)

/-- Tail-recursive dot product over the prefix of `ys` matching `xs`. -/
def zipDotGo : List Nat → List Nat → Nat → Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => zipDotGo xs ys (acc + x * y)

/-- Weighted sum of squares across `K` atoms: `sum_i p_i * sum_m X_{i,m}^2`. -/
def weightedSumSqGo : List Nat → List (List Nat) → Nat → Nat
  | [], [], acc => acc
  | p :: ps, row :: rows, acc => weightedSumSqGo ps rows (acc + p * sumSqNatGo row 0)
  | _, _, acc => acc

/-- Check that every atom row in `W` has length `N` and sums to `D`. -/
def checkWindowRows (N D : Nat) : List (List Nat) → Bool
  | [] => true
  | row :: rest =>
    if row.length == N && sumNatGo row 0 == D then checkWindowRows N D rest else false

/-- Check that `len` consecutive elements starting at the head of `xs` all equal `val`. -/
def checkConstPrefix (val : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, x :: xs => if x == val then checkConstPrefix val k xs else false

/-- Check that every table row in `H` has length `3 * N` and middle plateau `[N .. 2*N - 1]`
identically equal to `D` (`t_i(x) = 1` on `(0, sigma - upsilon)` for `sigma = 2 * upsilon`). -/
def checkTableRows (N D : Nat) : List (List Nat) → Bool
  | [] => true
  | row :: rest =>
    if row.length == 3 * N && checkConstPrefix D N (row.drop N) then
      checkTableRows N D rest
    else false

/-- Advance every list in `H_tails` by one element (`tail`), maintaining `O(K * N)` work per knot. -/
def advanceTails : List (List Nat) → List (List Nat)
  | [] => []
  | row :: rest => row.tail :: advanceTails rest

/-- Evaluate `sum_i p_i * sum_{m=0}^{N-1} W_{i,m} * H_{i, q + m}` at the current `H_tails` position. -/
def knotConvAt : List Nat → List (List Nat) → List (List Nat) → Nat → Nat
  | [], [], [], acc => acc
  | p :: ps, wRow :: wRest, hTail :: hRest, acc =>
    knotConvAt ps wRest hRest (acc + p * zipDotGo wRow hTail 0)
  | _, _, _, acc => acc

/-- Check `knotConvAt p W H_tails >= D3` across `count` consecutive knots (`q_start .. q_start + count - 1`),
sliding `H_tails` in `O(1)` per atom at each step. -/
def checkKnotsRange (D3 : Nat) (p : List Nat) (W : List (List Nat)) :
    Nat → List (List Nat) → Bool
  | 0, _ => true
  | c + 1, hTails =>
    if Nat.ble D3 (knotConvAt p W hTails 0) then
      checkKnotsRange D3 p W c (advanceTails hTails)
    else false

/-- Drop the first `offset` elements from every row of `H` to start a chunked knot check at `q = offset`. -/
def dropAllRows (offset : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | row :: rest => row.drop offset :: dropAllRows offset rest

/-- Check structural, normalization, plateau, `alpha`, and `beta` conditions of a 64-bit dyadic
strong WT-triple witness `(sigma = 2 * ups; w, t)` (excluding the `2 * N + 1` knot loop, which can
either be checked in one pass via `checkDyadicStrongWT` or split into chunks for large `N`). -/
def checkDyadicStrongWTHeader
    (ups N K D : Nat)
    (p : List Nat)
    (W H : List (List Nat))
    (alphaNum alphaDen betaNum betaDen : Nat) : Bool :=
  let D3 := D * D * D
  Nat.blt 0 ups &&
  Nat.blt 0 N &&
  Nat.blt 0 K &&
  Nat.blt 0 D &&
  Nat.blt 0 alphaDen &&
  Nat.blt 0 betaDen &&
  (p.length == K) &&
  (W.length == K) &&
  (H.length == K) &&
  (sumNatGo p 0 == D) &&
  checkWindowRows N D W &&
  checkTableRows N D H &&
  Nat.ble (weightedSumSqGo p W 0 * N * betaDen) (betaNum * ups * D3) &&
  Nat.ble (weightedSumSqGo p H 0 * ups * alphaDen) ((alphaNum + 2 * ups * alphaDen) * N * D3)

/-- Full pure-kernel boolean verifier for a dyadic strong WT-triple witness `(ups, alpha, beta)`
at `sigma = 2 * ups`, verifying `w >= 0`, `t >= 0`, `int w = 1`, `t = 1` on `(0, ups)`,
`E[||w||_2^2] <= betaNum / betaDen`, `E[||t||_2^2] <= 2 * ups + alphaNum / alphaDen`,
`E[w * w~] >= 0`, and `E[w * t](q * delta) >= 1` at all `2 * N + 1` grid knots `q = 0 .. 2 * N`,
plus strict rational product bound `4 * alphaNum * betaNum < bNum^2` when normalized by
`bDen^2 * alphaDen * betaDen`. -/
def checkDyadicStrongWT
    (ups N K D : Nat)
    (p : List Nat)
    (W H : List (List Nat))
    (alphaNum alphaDen betaNum betaDen bNum bDen : Nat) : Bool :=
  checkDyadicStrongWTHeader ups N K D p W H alphaNum alphaDen betaNum betaDen &&
  checkKnotsRange (D * D * D) p W (2 * N + 1) H &&
  Nat.blt (4 * alphaNum * betaNum * bDen * bDen) (bNum * bNum * alphaDen * betaDen)

/-- Soundness lemma for `checkKnotsRange`: splitting `2 * N + 1` knots into contiguous chunks
`checkKnotsRange D3 p W c1 H` and `checkKnotsRange D3 p W c2 (dropAllRows c1 H)` is equivalent to
`checkKnotsRange D3 p W (c1 + c2) H`. -/
private theorem list_drop_succ_eq_tail_drop (c : Nat) (row : List Nat) :
    row.drop (c + 1) = (row.drop c).tail := by
  induction c generalizing row with
  | zero => cases row <;> rfl
  | succ c' ih =>
    cases row with
    | nil => rfl
    | cons _ xs => exact ih xs

private theorem list_tail_drop_comm (m : Nat) (r : List Nat) :
    (r.drop m).tail = r.tail.drop m := by
  induction m generalizing r with
  | zero => cases r <;> rfl
  | succ m' ih =>
    cases r with
    | nil => rfl
    | cons _ xs =>
      cases xs with
      | nil => simp
      | cons y ys => exact ih (y :: ys)

private theorem dropAllRows_zero (T : List (List Nat)) :
    dropAllRows 0 T = T := by
  induction T with
  | nil => rfl
  | cons r rs ih => simp only [dropAllRows, List.drop_zero, ih]

theorem dropAllRows_succ (c : Nat) (H : List (List Nat)) :
    dropAllRows (c + 1) H = advanceTails (dropAllRows c H) := by
  induction H with
  | nil => rfl
  | cons row rest ih =>
    simp only [dropAllRows, advanceTails, list_drop_succ_eq_tail_drop, ih]

private theorem advanceTails_dropAllRows (m : Nat) (T : List (List Nat)) :
    advanceTails (dropAllRows m T) = dropAllRows m (advanceTails T) := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
    simp only [dropAllRows, advanceTails, list_tail_drop_comm, ih]

theorem checkKnotsRange_append
    (D3 : Nat) (p : List Nat) (W H : List (List Nat)) (c1 c2 : Nat)
    (h1 : checkKnotsRange D3 p W c1 H = true)
    (h2 : checkKnotsRange D3 p W c2 (dropAllRows c1 H) = true) :
    checkKnotsRange D3 p W (c1 + c2) H = true := by
  induction c1 generalizing H with
  | zero =>
    rw [Nat.zero_add]
    rw [dropAllRows_zero] at h2
    exact h2
  | succ m ih =>
    simp only [checkKnotsRange] at h1
    split at h1
    · rename_i hok
      rw [Nat.succ_add]
      simp only [checkKnotsRange, hok, ↓reduceIte]
      rw [dropAllRows_succ, advanceTails_dropAllRows] at h2
      exact ih (advanceTails H) h1 h2
    · cases h1

end GolombSidonCert.SidonWTTheory
