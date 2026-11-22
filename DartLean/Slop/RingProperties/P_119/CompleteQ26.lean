module

public import DartLean.Slop.RingProperties.P_119.PowerSeriesTransfer
public import DartLean.Slop.PowerSeries.OhmIntegral
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

/-! # ADR Question 2.6 for complete local domains (infinite residue field)

Let `A` be an integrally closed local domain with fraction field `L`, complete and separated along
a filtration `K` with `𝔪ⁿ ≤ K n` (`IsLocalFiltComplete A K`). Let `B ⊆ L` be an `A`-subalgebra
with `c B ⊆ A` for some `c ≠ 0`, and let `ŵ ∈ L⟦X⟧` be integral over `A⟦X⟧` (for the algebra
structure induced by `PowerSeries.map`) with all coefficients in `B`. Assume (I2): for `u ∈ A*`
(almost integral) and `x ∈ A`, `xᵏ u ∈ A` implies `x u ∈ A` (this follows from (P_1),
`HasColonP1.mul_mem_of_pow_mul_mem`).

**Main result** (`maximalIdeal_mul_coeff_mem_of_infinite`): if the residue field is infinite, then
`t · coeff j ŵ ∈ A` for every `t ∈ 𝔪` and every `j`. Together with Ohm's criterion
(`DartLean.Slop.PowerSeries.OhmIntegral`) this gives `PowerSeriesMaxIdealCoeffCondition`
(`powerSeriesMaxIdealCoeffCondition_of_infinite`).

Proof (positive answer to Question 2.6 of D. F. Anderson,
D. E. Dobbs, M. Roitman, "When is a power series ring n-root closed?", J. Pure Appl. Algebra 114
(1997) 111–131, for such `A`). Write `u_i = coeff i ŵ`, `φ_a` for the transfer map at `a ∈ 𝔪`.

1. `W(a) := φ_a(ŵ)` is integral over `A` (`isIntegral_transfer`), hence in `A`.
2. `Σ_{i<N} u_i aⁱ = W(a) - aᴺ φ_a(G_N)` with `G_N` the `N`-th tail of `ŵ`
   (`transfer_eq_sum_add_pow_mul`); `φ_a(G_N)` is almost integral with `c φ_a(G_N) ∈ A`.
3. For `a = ε_l t` with `ε_0, …, ε_N` having pairwise unit differences (no hypothesis on the
   residue field here), the Vandermonde matrix `(ε_lⁱ)` is invertible over `A`; solving gives
   `u_j tʲ = a_N + t^{N+1} Σ_l r_l φ_{ε_l t}(G_{N+1})` with `a_N, r_l ∈ A`
   (`exists_decomposition_transfer`), hence `u_j tʲ = a_N + t^{N+1} y_N` with `y_N ∈ A*` and
   `c y_N ∈ A` (`exists_decomposition`). An infinite residue field supplies the points
   (`exists_isUnit_sub_of_infinite`).
4. `mem_range_of_forall_eq_add_pow_mul` then gives `u_j tʲ ∈ A`, and (I2) gives
   `t u_j ∈ A`.

Steps 1–3 and 4 are stated for a general filtration `(I, K)`, general points and a general `z`,
for reuse in the finite-residue-field case (over a finite free extension, descending through a
coordinate). Infrastructure for `MP_14 P_119`. -/

namespace DartLean

open PowerSeries IsLocalRing

/-! ### Tails of power series -/

/-- A power series is its truncation plus `Xᴺ` times its `N`-th tail. -/
theorem powerSeries_eq_sum_add_X_pow_mul_tail {R : Type*} [CommRing R] (F : R⟦X⟧) (N : ℕ) :
    F = ∑ i ∈ Finset.range N, C (coeff i F) * X ^ i +
      X ^ N * PowerSeries.mk fun i ↦ coeff (i + N) F := by
  ext n
  rw [map_add, map_sum, coeff_X_pow_mul']
  simp only [coeff_C_mul_X_pow, coeff_mk]
  by_cases h : n < N
  · simp [h, show ¬ N ≤ n by omega]
  · simp [h, show N ≤ n by omega, Nat.sub_add_cancel (show N ≤ n by omega)]

/-! ### Vandermonde systems -/

section Vandermonde

variable {A : Type*} [CommRing A] {L : Type*} [CommRing L] [Algebra A L]

/-- Solving a linear system over `L` whose matrix is defined and invertible over `A`. -/
theorem eq_sum_of_sum_eq_of_isUnit_det {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (hM : IsUnit M.det) {x b : Fin n → L}
    (h : ∀ l, ∑ i, algebraMap A L (M l i) * x i = b l) (j : Fin n) :
    x j = ∑ l, algebraMap A L (M⁻¹ j l) * b l := by
  have hb : (M.map (algebraMap A L)).mulVec x = b := funext fun l ↦ by
    simp [Matrix.mulVec, dotProduct, h]
  have hx : x = (M⁻¹.map (algebraMap A L)).mulVec b := by
    rw [← hb, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [hx]
  simp [Matrix.mulVec, dotProduct]

/-- Points with pairwise unit differences give a Vandermonde matrix with unit determinant. -/
theorem isUnit_det_vandermonde_of_isUnit_sub {n : ℕ} {ε : Fin n → A}
    (hε : ∀ l l', l ≠ l' → IsUnit (ε l - ε l')) : IsUnit (Matrix.vandermonde ε).det := by
  rw [Matrix.det_vandermonde, IsUnit.prod_univ_iff]
  intro i
  rw [IsUnit.prod_iff]
  intro j hj
  exact hε j i (Finset.mem_Ioi.mp hj).ne'

/-- Over a local ring with infinite residue field there are `n` points with pairwise unit
differences (lift pairwise distinct residues). -/
theorem exists_isUnit_sub_of_infinite [IsLocalRing A] [Infinite (ResidueField A)] (n : ℕ) :
    ∃ ε : Fin n → A, ∀ l l', l ≠ l' → IsUnit (ε l - ε l') := by
  let e : Fin n ↪ ResidueField A := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let ε : Fin n → A := fun i ↦ Function.surjInv (residue_surjective (R := A)) (e i)
  have hε : ∀ i, residue A (ε i) = e i := fun i ↦ Function.surjInv_eq _ _
  refine ⟨ε, fun l l' hll' ↦ (residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [map_sub, hε, hε, sub_ne_zero]
  exact e.injective.ne hll'

end Vandermonde

/-! ### The transfer map on `A⟦X⟧` and on integral series -/

section Transfer

variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L] [FaithfulSMul A L]

namespace IsFiltComplete

variable {I : Ideal A} {K : ℕ → Ideal A} (hK : IsFiltComplete I K) {a : A}
  (ha : ∀ n, a ^ n ∈ K n) {B : Subalgebra A L} {c : A} (hc0 : c ≠ 0)
  (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range)

/-- On the image of `A⟦X⟧`, the transfer map is `evalK` followed by `A → L`. -/
theorem transfer_map_algebraMap (f : A⟦X⟧) :
    hK.transfer ha hc0 hc (PowerSeries.map (algebraMap A B) f) =
      algebraMap A L (hK.evalK ha f) := by
  have hc' := algebraMap_ne_zero_of_faithfulSMul (L := L) hc0
  refine mul_left_cancel₀ hc' ?_
  rw [algebraMap_mul_transfer]
  have : transferSeries hc (PowerSeries.map (algebraMap A B) f) = C c * f := by
    rw [transferSeries_eq_iff]
    intro n
    rw [coeff_C_mul, coeff_map, map_mul]
    rfl
  rw [this, map_mul, evalK_C, map_mul]

/-- The transfer map, composed with `A⟦X⟧ → B⟦X⟧`, is `evalK` followed by `A → L`. -/
theorem transfer_comp_map_algebraMap :
    (hK.transfer ha hc0 hc).comp (PowerSeries.map (algebraMap A B)) =
      (algebraMap A L).comp (hK.evalK ha) :=
  RingHom.ext fun f ↦ hK.transfer_map_algebraMap ha hc0 hc f

/-- **Step 1.** If `ŵ ∈ B⟦X⟧ ⊆ L⟦X⟧` is integral over `A⟦X⟧`, then its transfer is integral
over `A`. -/
theorem isIntegral_transfer {w : PowerSeries B}
    (hw : IsIntegral A⟦X⟧ (PowerSeries.map B.val.toRingHom w : L⟦X⟧)) :
    IsIntegral A (hK.transfer ha hc0 hc w) := by
  obtain ⟨p, hp, hpw⟩ := hw
  have hcomp : (PowerSeries.map B.val.toRingHom).comp (PowerSeries.map (algebraMap A B)) =
      algebraMap A⟦X⟧ L⟦X⟧ := by
    rw [← PowerSeries.map_comp]
    ext f n
    simp [PowerSeries.algebraMap_apply'']
  have h0 : p.eval₂ (PowerSeries.map (algebraMap A B)) w = 0 := by
    apply PowerSeries.map_injective B.val.toRingHom Subtype.val_injective
    rw [map_zero]
    rw [Polynomial.hom_eval₂, hcomp, hpw]
  refine ⟨p.map (hK.evalK ha), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← hK.transfer_comp_map_algebraMap ha hc0 hc, ← Polynomial.hom_eval₂, h0,
    map_zero]

/-- **Step 2 (tail identity).** `φ_a(F) = Σ_{i<N} (coeff i F) aⁱ + aᴺ φ_a(G_N)`, `G_N` the `N`-th
tail of `F`. -/
theorem transfer_eq_sum_add_pow_mul (F : PowerSeries B) (N : ℕ) :
    hK.transfer ha hc0 hc F =
      ∑ i ∈ Finset.range N, ((coeff i F : B) : L) * algebraMap A L a ^ i +
        algebraMap A L a ^ N *
          hK.transfer ha hc0 hc (PowerSeries.mk fun i ↦ coeff (i + N) F) := by
  conv_lhs => rw [powerSeries_eq_sum_add_X_pow_mul_tail F N]
  simp only [map_add, map_sum, map_mul, map_pow, transfer_C, transfer_X]

/-- The values of the transfer map are almost integral (with denominator `c`). -/
theorem isAlmostIntegral_transfer (F : PowerSeries B) :
    IsAlmostIntegral A (hK.transfer ha hc0 hc F) := by
  refine ⟨c, ?_, fun n ↦ ?_⟩
  · have := (FaithfulSMul.algebraMap_injective A L).noZeroDivisors _ (map_zero _) (map_mul _)
    exact mem_nonZeroDivisors_of_ne_zero hc0
  · rw [Algebra.smul_def, ← map_pow]
    exact hK.algebraMap_mul_transfer_mem_range ha hc0 hc _

end IsFiltComplete

end Transfer

/-! ### The `(I2)` absorption lemma -/

section Absorption

variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L] [FaithfulSMul A L]

/-- Let `A` be complete along `K`, `t ∈ A` with `tⁿ ∈ K n`, `c ≠ 0`, and assume (I2).
If `z ∈ L` admits, for every `N ≥ N₀`, a decomposition `z = a_N + t^{N+1} y_N` with `a_N ∈ A`,
`y_N` almost integral and `c y_N ∈ A`, then `z ∈ A`. -/
theorem mem_range_of_forall_eq_add_pow_mul {I : Ideal A} {K : ℕ → Ideal A}
    (hK : IsFiltComplete I K)
    (hI2 : ∀ (x : A) (u : L), IsAlmostIntegral A u → ∀ k : ℕ,
      algebraMap A L x ^ k * u ∈ (algebraMap A L).range →
        algebraMap A L x * u ∈ (algebraMap A L).range)
    {t : A} (ht : ∀ n, t ^ n ∈ K n) {c : A} (hc0 : c ≠ 0) {z : L} (N₀ : ℕ)
    (h : ∀ N, N₀ ≤ N → ∃ a : A, ∃ y : L,
      z = algebraMap A L a + algebraMap A L t ^ (N + 1) * y ∧ IsAlmostIntegral A y ∧
        algebraMap A L c * y ∈ (algebraMap A L).range) :
    z ∈ (algebraMap A L).range := by
  have hinj := FaithfulSMul.algebraMap_injective A L
  have h' : ∀ n, ∃ a : A, ∃ y : L,
      z = algebraMap A L a + algebraMap A L t ^ (n + N₀ + 1) * y ∧ IsAlmostIntegral A y ∧
        algebraMap A L c * y ∈ (algebraMap A L).range := fun n ↦ h (n + N₀) (by omega)
  choose a y hz hy hcy using h'
  have hstep : ∀ n, a (n + 1) - a n ∈ K n := by
    intro n
    set e := y n - algebraMap A L t * y (n + 1)
    have he : IsAlmostIntegral A e :=
      (completeIntegralClosure A L).sub_mem (hy n)
        ((completeIntegralClosure A L).mul_mem
          ((completeIntegralClosure A L).algebraMap_mem t) (hy (n + 1)))
    have hdiff : algebraMap A L (a (n + 1) - a n) = algebraMap A L t ^ (n + N₀ + 1) * e := by
      rw [map_sub]
      linear_combination hz n - hz (n + 1)
    obtain ⟨b, hb⟩ := hI2 t e he (n + N₀ + 1) (RingHom.mem_range.mpr ⟨_, hdiff⟩)
    have hab : a (n + 1) - a n = t ^ (n + N₀) * b := hinj (by
      rw [hdiff, map_mul, map_pow, hb]
      ring)
    rw [hab]
    exact hK.antitone (by omega : n ≤ n + N₀) (Ideal.mul_mem_right _ _ (ht _))
  obtain ⟨α, hα⟩ := hK.complete a hstep
  obtain ⟨γ, hγ⟩ : algebraMap A L c * z ∈ (algebraMap A L).range := by
    rw [hz 0, mul_add, mul_left_comm]
    exact add_mem (RingHom.mem_range.mpr ⟨c * a 0, map_mul _ _ _⟩)
      (mul_mem (pow_mem (RingHom.mem_range_self _ t) _) (hcy 0))
  have hs : ∀ n, γ - c * α ∈ K n := by
    intro n
    obtain ⟨δ, hδ⟩ := hcy n
    have : γ - c * α = t ^ (n + N₀ + 1) * δ - c * (α - a n) := hinj (by
      simp only [map_sub, map_mul, map_pow, hγ, hδ]
      rw [hz n]
      ring)
    rw [this]
    exact sub_mem (Ideal.mul_mem_right _ _ (hK.antitone (by omega : n ≤ n + N₀ + 1) (ht _)))
      (Ideal.mul_mem_left _ _ (hα n))
  have hγα := hK.eq_of_forall_sub_mem hs
  refine ⟨α, mul_left_cancel₀ (algebraMap_ne_zero_of_faithfulSMul (L := L) hc0) ?_⟩
  rw [← map_mul, ← hγα, hγ]

end Absorption

/-! ### The Vandermonde decomposition and the infinite residue field case -/

section InfiniteResidueField

variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L] [IsFractionRing A L]
  [IsIntegrallyClosed A]

/-- **Step 3 (Vandermonde decomposition), explicit form.** Let `ŵ ∈ B⟦X⟧` be integral over
`A⟦X⟧`, `t ∈ I` and `ε_0, …, ε_N ∈ A` with pairwise unit differences. Then for `j ≤ N`,
`(coeff j ŵ) tʲ = a + t^{N+1} Σ_l r_l φ_{ε_l t}(G)` with `a, r_l ∈ A`, where `G` is the
`(N+1)`-st tail of `ŵ` and `φ_{ε_l t}` the transfer map at `ε_l t`. -/
theorem IsFiltComplete.exists_decomposition_transfer {I : Ideal A} {K : ℕ → Ideal A}
    (hK : IsFiltComplete I K) {B : Subalgebra A L} {c : A} (hc0 : c ≠ 0)
    (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range) {w : PowerSeries B}
    (hw : IsIntegral A⟦X⟧ (PowerSeries.map B.val.toRingHom w : L⟦X⟧)) {t : A} (ht : t ∈ I)
    {N : ℕ} (ε : Fin (N + 1) → A) (hε : ∀ l l', l ≠ l' → IsUnit (ε l - ε l'))
    (j : Fin (N + 1)) :
    ∃ a : A, ∃ r : Fin (N + 1) → A,
      ((coeff j w : B) : L) * algebraMap A L t ^ (j : ℕ) =
        algebraMap A L a + algebraMap A L t ^ (N + 1) *
          ∑ l, algebraMap A L (r l) *
            hK.transfer (hK.pow_mem (I.mul_mem_left (ε l) ht)) hc0 hc
              (PowerSeries.mk fun i ↦ coeff (i + (N + 1)) w) := by
  have ha : ∀ l, ∀ n, (ε l * t) ^ n ∈ K n := fun l ↦ hK.pow_mem (I.mul_mem_left _ ht)
  have hW : ∀ l, ∃ wl : A, algebraMap A L wl = hK.transfer (ha l) hc0 hc w := fun l ↦
    IsIntegrallyClosed.isIntegral_iff.mp (hK.isIntegral_transfer (ha l) hc0 hc hw)
  choose W hW using hW
  have hsys : ∀ l, ∑ i, algebraMap A L (Matrix.vandermonde ε l i) *
      (((coeff i w : B) : L) * algebraMap A L t ^ (i : ℕ)) =
      algebraMap A L (W l) - algebraMap A L t ^ (N + 1) * (algebraMap A L (ε l) ^ (N + 1) *
        hK.transfer (ha l) hc0 hc (PowerSeries.mk fun i ↦ coeff (i + (N + 1)) w)) := by
    intro l
    rw [hW, hK.transfer_eq_sum_add_pow_mul (ha l) hc0 hc w (N + 1),
      ← Fin.sum_univ_eq_sum_range
        (fun i ↦ ((coeff i w : B) : L) * algebraMap A L (ε l * t) ^ i)]
    simp only [Matrix.vandermonde_apply, map_pow, map_mul, mul_pow]
    rw [add_sub_assoc, show ∀ y : L, algebraMap A L (ε l) ^ (N + 1) * algebraMap A L t ^ (N + 1) *
      y - algebraMap A L t ^ (N + 1) * (algebraMap A L (ε l) ^ (N + 1) * y) = 0 from
      fun y ↦ by ring, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hxj := eq_sum_of_sum_eq_of_isUnit_det _ (isUnit_det_vandermonde_of_isUnit_sub hε) hsys j
  refine ⟨∑ l, (Matrix.vandermonde ε)⁻¹ j l * W l,
    fun l ↦ -((Matrix.vandermonde ε)⁻¹ j l * ε l ^ (N + 1)), ?_⟩
  rw [hxj, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [map_mul, map_neg, map_pow]; ring

/-- **Step 3 (Vandermonde decomposition).** In the situation of
`IsFiltComplete.exists_decomposition_transfer`, `(coeff j ŵ) tʲ = a + t^{N+1} y` with `a ∈ A`,
`y` almost integral and `c y ∈ A`. -/
theorem IsFiltComplete.exists_decomposition {I : Ideal A} {K : ℕ → Ideal A}
    (hK : IsFiltComplete I K) {B : Subalgebra A L} {c : A} (hc0 : c ≠ 0)
    (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range) {w : PowerSeries B}
    (hw : IsIntegral A⟦X⟧ (PowerSeries.map B.val.toRingHom w : L⟦X⟧)) {t : A} (ht : t ∈ I)
    {N : ℕ} (ε : Fin (N + 1) → A) (hε : ∀ l l', l ≠ l' → IsUnit (ε l - ε l'))
    (j : Fin (N + 1)) :
    ∃ a : A, ∃ y : L,
      ((coeff j w : B) : L) * algebraMap A L t ^ (j : ℕ) =
        algebraMap A L a + algebraMap A L t ^ (N + 1) * y ∧ IsAlmostIntegral A y ∧
        algebraMap A L c * y ∈ (algebraMap A L).range := by
  obtain ⟨a, r, h⟩ := hK.exists_decomposition_transfer hc0 hc hw ht ε hε j
  refine ⟨a, _, h, ?_, ?_⟩
  · exact (completeIntegralClosure A L).sum_mem fun l _ ↦
      (completeIntegralClosure A L).mul_mem ((completeIntegralClosure A L).algebraMap_mem _)
        (hK.isAlmostIntegral_transfer _ hc0 hc _)
  · rw [Finset.mul_sum]
    refine sum_mem fun l _ ↦ ?_
    rw [mul_left_comm]
    exact mul_mem (RingHom.mem_range_self _ _) (hK.algebraMap_mul_transfer_mem_range _ hc0 hc _)

variable [IsDomain A] [IsLocalRing A]

/-- **Infinite residue field.** Let `A` be an integrally closed local domain, complete
along `K` (`IsLocalFiltComplete A K`), with fraction field `L` and infinite residue field, and
satisfying (I2). Let `B ⊆ L` be an `A`-subalgebra with `c B ⊆ A`, `c ≠ 0`, and let `ŵ ∈ L⟦X⟧` be
integral over `A⟦X⟧` (via `PowerSeries.map`) with coefficients in `B`. Then `t · coeff j ŵ ∈ A`
for every `t ∈ 𝔪` and every `j`. -/
theorem maximalIdeal_mul_coeff_mem_of_infinite [Infinite (ResidueField A)] {K : ℕ → Ideal A}
    (hK : IsLocalFiltComplete A K)
    (hI2 : ∀ (x : A) (u : L), IsAlmostIntegral A u → ∀ k : ℕ,
      algebraMap A L x ^ k * u ∈ (algebraMap A L).range →
        algebraMap A L x * u ∈ (algebraMap A L).range)
    {B : Subalgebra A L} {c : A} (hc0 : c ≠ 0)
    (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range) {w : L⟦X⟧}
    (hwB : ∀ j, coeff j w ∈ B) (hw : IsIntegral A⟦X⟧ w) :
    ∀ t ∈ maximalIdeal A, ∀ j, algebraMap A L t * coeff j w ∈ (algebraMap A L).range := by
  intro t ht j
  set wB : PowerSeries B := PowerSeries.mk fun i ↦ ⟨coeff i w, hwB i⟩
  have hmap : (PowerSeries.map B.val.toRingHom wB : L⟦X⟧) = w := by
    ext n
    simp [wB]
  have hcoeff : ∀ i, ((coeff i wB : B) : L) = coeff i w := fun i ↦ by simp [wB]
  have hu : IsAlmostIntegral A (coeff j w) :=
    ⟨c, mem_nonZeroDivisors_of_ne_zero hc0, fun n ↦ by
      rw [Algebra.smul_def]
      exact hc _ (pow_mem (hwB j) n)⟩
  refine hI2 t _ hu j ?_
  rw [mul_comm]
  refine mem_range_of_forall_eq_add_pow_mul hK hI2 (hK.pow_mem ht) hc0 j fun N hN ↦ ?_
  obtain ⟨ε, hε⟩ := exists_isUnit_sub_of_infinite (A := A) (N + 1)
  have := hK.exists_decomposition hc0 hc (hmap ▸ hw) ht ε hε ⟨j, by omega⟩
  simpa only [hcoeff] using this

/-- **Assembled with ADR Theorem 3.3 and (I2) from (P_1).** An integrally closed local
domain with (P_1), complete along `K`, with infinite residue field, satisfies
`PowerSeriesMaxIdealCoeffCondition`. -/
theorem powerSeriesMaxIdealCoeffCondition_of_infinite [Infinite (ResidueField A)]
    (hP : HasColonP1 A L) {K : ℕ → Ideal A} (hK : IsLocalFiltComplete A K) :
    PowerSeriesMaxIdealCoeffCondition A L := by
  intro w hw g hg hgw t ht j
  have hg0 : g ≠ 0 := fun h ↦ hg (by rw [h, map_zero])
  obtain ⟨c, hc0, hc⟩ := exists_mul_mem_of_mem_adjoin_coeff hw hg0 hgw
  exact maximalIdeal_mul_coeff_mem_of_infinite hK
    (fun _ _ hu _ hk ↦ hP.mul_mem_of_pow_mul_mem hu hk) hc0 hc
    (fun n ↦ Algebra.subset_adjoin ⟨n, rfl⟩) hw t ht j

end InfiniteResidueField

end DartLean
