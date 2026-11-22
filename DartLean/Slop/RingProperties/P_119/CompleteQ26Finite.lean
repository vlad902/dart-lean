module

public import DartLean.Slop.RingProperties.P_119.CompleteQ26
public import DartLean.Slop.RingProperties.P_119.ResidueFieldEnlargement
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly

@[expose] public section

/-! # ADR Question 2.6 for finite residue fields; `R̂⟦X⟧` is normal when `R̂` is

Let `A` be an integrally closed local domain with fraction field `K`, complete along a filtration
(`IsLocalFiltComplete A Kf`), with **finite** residue field. Let `ŵ ∈ K⟦X⟧` be integral over
`A⟦X⟧` with coefficients in an `A`-subalgebra `B` with `c B ⊆ A`, `c ≠ 0`.

**Finite case** (`maximalIdeal_mul_coeff_mem_of_finite`): `t · coeff j ŵ ∈ A` for all
`t ∈ 𝔪` and all `j`. Proof. Fix `N` and pass to the unramified
extension `A' = A[θ]` of `ResidueFieldEnlargement`, which has `N + 1` points `ε_l` with pairwise
unit differences, is complete, local and integrally closed, with fraction field `L ⊇ K`.

1. Over `A'`, with `B' = (A' : c)_L` (`colonPowSubalgebra`) and `ŵ` mapped to `L⟦X⟧`, the
   Vandermonde decomposition (`IsFiltComplete.exists_decomposition_transfer`) gives
   `(coeff j ŵ) tʲ = a' + t^{N+1} Σ_l r_l φ'_{ε_l t}(G')` in `L`.
2. **Coordinate descent** (`ResidueFieldEnlargement.π₀K_mul_transfer`): for an `A`-linear
   `π : A' → A`, `π(evalK'_{ε t}(P)) = evalK_t(Σ Pᵢ π(εⁱ) Xⁱ)` for `P ∈ A⟦X⟧`
   (`IsFiltComplete.linearMap_evalK_map`), so the `θ⁰`-coordinate of `r φ'_{ε t}(G')` is
   `φ_t(Σ π₀(r εⁱ) Gᵢ Xⁱ)`, a value of the transfer map over `A`.
3. Taking `θ⁰`-coordinates, `(coeff j ŵ) tʲ = π₀(a') + t^{N+1} y` with `y` in the range of `φ_t`,
   hence almost integral with `c y ∈ A` (`ResidueFieldEnlargement.exists_decomposition`).
4. `mem_range_of_forall_eq_add_pow_mul` and (I2) conclude as in the infinite case.

Combined with the infinite case (`powerSeriesMaxIdealCoeffCondition_of_infinite`) this gives
`powerSeriesMaxIdealCoeffCondition_of_isLocalFiltComplete` unconditionally, hence
`isIntegrallyClosed_powerSeries_of_isLocalFiltComplete'` (complete normal local domain ⟹ `A⟦X⟧`
integrally closed) and `isNormalRing_powerSeries_adicCompletion`. This positively answers
Question 2.6 of D. F. Anderson, D. E. Dobbs, M. Roitman, "When is a power series ring n-root
closed?", J. Pure Appl. Algebra 114 (1997) 111–131, for complete local domains.
Infrastructure for `MP_14 P_119`. -/

namespace DartLean

open PowerSeries IsLocalRing

section Descent

variable {A : Type*} [CommRing A] {A' : Type*} [CommRing A'] [Algebra A A']

/-- An `A`-linear map `A' → A` sends `J A'` into `J`. -/
theorem map_mem_of_mem_map_algebraMap (π : A' →ₗ[A] A) {J : Ideal A} {x : A'}
    (hx : x ∈ J.map (algebraMap A A')) : π x ∈ J := by
  have hx' : x ∈ (J • ⊤ : Submodule A A') := by rw [Ideal.smul_top_eq_map]; exact hx
  have hle : (J • ⊤ : Submodule A A') ≤ Submodule.comap π J :=
    Submodule.smul_le.mpr fun r hr y _ ↦ by
      simp only [Submodule.mem_comap, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
  exact hle hx'

/-- **Descent of evaluation.** Let `A` be complete along `K` and `A'` an `A`-algebra complete
along `K A'`. For an `A`-linear `π : A' → A`, `ε ∈ A'` and `t ∈ A`,
`π (evalK_{ε t} P) = evalK_t (Σ Pᵢ π(εⁱ) Xⁱ)` for `P ∈ A⟦X⟧`. -/
theorem IsFiltComplete.linearMap_evalK_map {I : Ideal A} {K : ℕ → Ideal A}
    (hK : IsFiltComplete I K) {I' : Ideal A'}
    (hK' : IsFiltComplete I' fun n ↦ (K n).map (algebraMap A A')) (π : A' →ₗ[A] A) {t : A}
    (ht : ∀ n, t ^ n ∈ K n) {ε : A'}
    (hεt : ∀ n, (ε * algebraMap A A' t) ^ n ∈ (K n).map (algebraMap A A')) (P : A⟦X⟧) :
    π (hK'.evalK hεt (PowerSeries.map (algebraMap A A') P)) =
      hK.evalK ht (PowerSeries.mk fun i ↦ coeff i P * π (ε ^ i)) := by
  refine hK.eq_evalK_of_sub_sum_mem ht fun n ↦ ?_
  have h := map_mem_of_mem_map_algebraMap π
    (hK'.evalK_sub_sum_mem hεt (PowerSeries.map (algebraMap A A') P) n)
  convert h using 1
  simp only [map_sub, map_sum, coeff_map, coeff_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show algebraMap A A' (coeff i P) * (ε * algebraMap A A' t) ^ i =
    (coeff i P * t ^ i) • ε ^ i by rw [Algebra.smul_def, map_mul, map_pow]; ring, map_smul,
    smul_eq_mul]
  ring

end Descent

/-! ### The coordinate descent through an unramified extension -/

namespace ResidueFieldEnlargement

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] {n : ℕ}
  (D : ResidueFieldEnlargement A n)

/-- The two routes `A → A' → L'` and `A → K → L'` agree. -/
theorem algebraMap_algebraMap_A' (a : A) :
    algebraMap (D.A' K) (D.L K) (algebraMap A (D.A' K) a) =
      algebraMap K (D.L K) (algebraMap A K a) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {Kf : ℕ → Ideal A} (hK : IsLocalFiltComplete A Kf) {B : Subalgebra A K} {c : A}
  (hc0 : c ≠ 0) (hc : ∀ x ∈ B, algebraMap A K c * x ∈ (algebraMap A K).range)
  {B' : Subalgebra (D.A' K) (D.L K)} (hc0' : algebraMap A (D.A' K) c ≠ 0)
  (hc' : ∀ x ∈ B', algebraMap (D.A' K) (D.L K) (algebraMap A (D.A' K) c) * x ∈
    (algebraMap (D.A' K) (D.L K)).range)

/-- The lift `c G' ∈ A'⟦X⟧` of a series `G'` coming from `G ∈ B⟦X⟧` is the image of the lift
`c G ∈ A⟦X⟧`. -/
theorem transferSeries_eq_map {G : PowerSeries B} {G' : PowerSeries B'}
    (hG : ∀ i, ((coeff i G' : B') : D.L K) = algebraMap K (D.L K) ((coeff i G : B) : K)) :
    transferSeries hc' G' = PowerSeries.map (algebraMap A (D.A' K)) (transferSeries hc G) := by
  rw [transferSeries_eq_iff]
  intro i
  rw [coeff_map, algebraMap_algebraMap_A', algebraMap_coeff_transferSeries, map_mul, hG,
    algebraMap_algebraMap_A']

/-- **Coordinate descent.** For `G' ∈ B'⟦X⟧` coming from `G ∈ B⟦X⟧`, `r, ε ∈ A'` and `t ∈ A`,
the `θ⁰`-coordinate of `r · φ'_{ε t}(G')` is `φ_t(Σ π₀(r εⁱ) Gᵢ Xⁱ)`, where `φ'`, `φ` are the
transfer maps over `A'` and `A`. -/
theorem π₀K_mul_transfer {G : PowerSeries B} {G' : PowerSeries B'}
    (hG : ∀ i, ((coeff i G' : B') : D.L K) = algebraMap K (D.L K) ((coeff i G : B) : K)) {t : A}
    (ht : ∀ m, t ^ m ∈ Kf m) (r ε : D.A' K)
    (ha : ∀ m, (ε * algebraMap A (D.A' K) t) ^ m ∈ (Kf m).map (algebraMap A (D.A' K))) :
    D.π₀K K (algebraMap (D.A' K) (D.L K) r *
        (D.isLocalFiltComplete K hK).transfer ha hc0' hc' G') =
      hK.transfer ht hc0 hc
        (PowerSeries.mk fun i ↦ algebraMap A B (D.π₀ K (r * ε ^ i)) * coeff i G) := by
  have hπ : ∀ z : D.A' K, D.π₀K K (algebraMap (D.A' K) (D.L K) z) = algebraMap A K (D.π₀ K z) :=
    D.π₀K_coe K
  have hH : transferSeries hc
      (PowerSeries.mk fun i ↦ algebraMap A B (D.π₀ K (r * ε ^ i)) * coeff i G) =
      PowerSeries.mk fun i ↦ coeff i (transferSeries hc G) * D.π₀ K (r * ε ^ i) := by
    rw [transferSeries_eq_iff]
    intro i
    simp only [coeff_mk, map_mul, algebraMap_coeff_transferSeries, MulMemClass.coe_mul,
      Subalgebra.coe_algebraMap]
    ring
  rw [IsFiltComplete.transfer_apply, IsFiltComplete.transfer_apply,
    D.transferSeries_eq_map hc hc' hG, algebraMap_algebraMap_A', mul_div_assoc', ← map_mul,
    div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, hπ,
    show D.π₀ K (r * _) = ((D.π₀ K).comp (LinearMap.mulLeft A r)) _ from rfl,
    hK.linearMap_evalK_map (D.isLocalFiltComplete K hK) _ ht ha, hH, div_eq_inv_mul]
  rfl

include hK hc0 hc in
/-- **Step 3, over `A'` and descended to `A`.** Let `ŵ ∈ K⟦X⟧` be integral over `A⟦X⟧` with
coefficients in `B`, `c B ⊆ A`, `t ∈ 𝔪`. Over the unramified extension `A'` (with `N + 1` points
with unit differences) the Vandermonde decomposition of `exists_decomposition_transfer` holds;
taking `θ⁰`-coordinates (`π₀K_mul_transfer`) gives `(coeff j ŵ) tʲ = a + t^{N+1} y` with `a ∈ A`,
`y` almost integral and `c y ∈ A`. -/
theorem exists_decomposition [Finite (ResidueField A)] {N : ℕ}
    (D : ResidueFieldEnlargement A (N + 1)) {w : K⟦X⟧} (hwB : ∀ j, coeff j w ∈ B)
    (hw : IsIntegral A⟦X⟧ w) {t : A} (ht : t ∈ maximalIdeal A) (j : Fin (N + 1)) :
    ∃ a : A, ∃ y : K, coeff j w * algebraMap A K t ^ (j : ℕ) =
        algebraMap A K a + algebraMap A K t ^ (N + 1) * y ∧ IsAlmostIntegral A y ∧
        algebraMap A K c * y ∈ (algebraMap A K).range := by
  have hc0' : algebraMap A (D.A' K) c ≠ 0 := by
    intro h
    have := D.algebraMap_algebraMap_A' (K := K) c
    rw [h, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap K (D.L K)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A K)] at this
    exact hc0 this
  let B' : Subalgebra (D.A' K) (D.L K) := colonPowSubalgebra (D.L K) (algebraMap A (D.A' K) c)
  have hc' : ∀ x ∈ B', algebraMap (D.A' K) (D.L K) (algebraMap A (D.A' K) c) * x ∈
      (algebraMap (D.A' K) (D.L K)).range := fun x hx ↦ by
    simpa [Algebra.smul_def] using hx 1
  have hB' : ∀ i, algebraMap K (D.L K) (coeff i w) ∈ B' := fun i k ↦ by
    obtain ⟨a, ha⟩ := hc _ (pow_mem (hwB i) k)
    refine ⟨algebraMap A (D.A' K) a, ?_⟩
    rw [algebraMap_algebraMap_A', ha, Algebra.smul_def, algebraMap_algebraMap_A', map_mul,
      map_pow]
  let w' : PowerSeries B' := PowerSeries.mk fun i ↦ ⟨_, hB' i⟩
  have hw' : IsIntegral (D.A' K)⟦X⟧ (PowerSeries.map B'.val.toRingHom w' : (D.L K)⟦X⟧) := by
    have : (PowerSeries.map B'.val.toRingHom w' : (D.L K)⟦X⟧) =
        PowerSeries.map (algebraMap K (D.L K)) w := by
      ext i
      simp [w']
    rw [this]
    refine hw.map_of_comp_eq (PowerSeries.map (algebraMap A (D.A' K))) _ ?_
    refine RingHom.ext fun f ↦ ?_
    ext i
    simp only [RingHom.comp_apply, PowerSeries.algebraMap_apply'', coeff_map]
    exact D.algebraMap_algebraMap_A' _
  have ht' : algebraMap A (D.A' K) t ∈ maximalIdeal (D.A' K) :=
    D.maximalIdeal_eq K ▸ Ideal.mem_map_of_mem _ ht
  obtain ⟨a', r, h⟩ := (D.isLocalFiltComplete K hK).exists_decomposition_transfer hc0' hc' hw' ht'
    (D.ε K) (fun l l' hl ↦ D.isUnit_ε_sub K hl) j
  let G : PowerSeries B := PowerSeries.mk fun i ↦ ⟨coeff (i + (N + 1)) w, hwB _⟩
  have hG : ∀ i, ((coeff i (PowerSeries.mk fun i ↦ coeff (i + (N + 1)) w') : B') : D.L K) =
      algebraMap K (D.L K) ((coeff i G : B) : K) := fun i ↦ by
    simp [w', G]
  let H : PowerSeries B := ∑ l, PowerSeries.mk fun i ↦
    algebraMap A B (D.π₀ K (r l * D.ε K l ^ i)) * coeff i G
  refine ⟨D.π₀ K a', hK.transfer (hK.pow_mem ht) hc0 hc H, ?_,
    hK.isAlmostIntegral_transfer _ hc0 hc H, hK.algebraMap_mul_transfer_mem_range _ hc0 hc H⟩
  have hπ : ∀ z : D.A' K, D.π₀K K (algebraMap (D.A' K) (D.L K) z) = algebraMap A K (D.π₀ K z) :=
    D.π₀K_coe K
  have hL : ((coeff j w' : B') : D.L K) *
      algebraMap (D.A' K) (D.L K) (algebraMap A (D.A' K) t) ^ (j : ℕ) =
      algebraMap K (D.L K) (coeff j w * algebraMap A K t ^ (j : ℕ)) := by
    rw [algebraMap_algebraMap_A', map_mul, map_pow]
    simp [w']
  have hR : ∀ S : D.L K, algebraMap (D.A' K) (D.L K) (algebraMap A (D.A' K) t) ^ (N + 1) * S =
      (algebraMap A K t ^ (N + 1)) • S := fun S ↦ by
    rw [Algebra.smul_def, map_pow, algebraMap_algebraMap_A']
  rw [hL, hR] at h
  have h2 := congrArg (D.π₀K K) h
  rw [π₀K_algebraMap, map_add, hπ, map_smul, map_sum, smul_eq_mul] at h2
  rw [h2, map_sum]
  congr 2
  exact Finset.sum_congr rfl fun l _ ↦
    D.π₀K_mul_transfer hK hc0 hc hc0' hc' hG (hK.pow_mem ht) _ _ _

end ResidueFieldEnlargement

/-! ### The finite residue field case, and the unconditional result -/

section FiniteResidueField

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]

/-- **Finite residue field.** Let `A` be an integrally closed local domain, complete
along `Kf` (`IsLocalFiltComplete A Kf`), with fraction field `K` and finite residue field, and
satisfying (I2). Let `B ⊆ K` be an `A`-subalgebra with `c B ⊆ A`, `c ≠ 0`, and let `ŵ ∈ K⟦X⟧` be
integral over `A⟦X⟧` (via `PowerSeries.map`) with coefficients in `B`. Then `t · coeff j ŵ ∈ A`
for every `t ∈ 𝔪` and every `j`. -/
theorem maximalIdeal_mul_coeff_mem_of_finite {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] [Finite (ResidueField A)] {Kf : ℕ → Ideal A}
    (hK : IsLocalFiltComplete A Kf)
    (hI2 : ∀ (x : A) (u : K), IsAlmostIntegral A u → ∀ k : ℕ,
      algebraMap A K x ^ k * u ∈ (algebraMap A K).range →
        algebraMap A K x * u ∈ (algebraMap A K).range)
    {B : Subalgebra A K} {c : A} (hc0 : c ≠ 0)
    (hc : ∀ x ∈ B, algebraMap A K c * x ∈ (algebraMap A K).range) {w : K⟦X⟧}
    (hwB : ∀ j, coeff j w ∈ B) (hw : IsIntegral A⟦X⟧ w) :
    ∀ t ∈ maximalIdeal A, ∀ j, algebraMap A K t * coeff j w ∈ (algebraMap A K).range := by
  intro t ht j
  have hu : IsAlmostIntegral A (coeff j w) :=
    ⟨c, mem_nonZeroDivisors_of_ne_zero hc0, fun n ↦ by
      rw [Algebra.smul_def]
      exact hc _ (pow_mem (hwB j) n)⟩
  refine hI2 t _ hu j ?_
  rw [mul_comm]
  refine mem_range_of_forall_eq_add_pow_mul hK hI2 (hK.pow_mem ht) hc0 j fun N hN ↦ ?_
  obtain ⟨D⟩ := ResidueFieldEnlargement.nonempty A (N + 1)
  exact D.exists_decomposition hK hc0 hc hwB hw ht ⟨j, by omega⟩

/-- **Assembled with ADR Theorem 3.3 and `p1_of_isLocalFiltComplete`** (finite residue field): a
complete integrally closed local domain with finite residue field satisfies
`PowerSeriesMaxIdealCoeffCondition`. -/
theorem powerSeriesMaxIdealCoeffCondition_of_finite {K : Type*} [Field K] [Algebra A K]
    [IsFractionRing A K] [Finite (ResidueField A)] {Kf : ℕ → Ideal A}
    (hK : IsLocalFiltComplete A Kf) : PowerSeriesMaxIdealCoeffCondition A K := by
  intro w hw g hg hgw t ht j
  have hP : HasColonP1 A K := fun _ _ hb hab ↦ p1_of_isLocalFiltComplete hK hb hab
  have hg0 : g ≠ 0 := fun h ↦ hg (by rw [h, map_zero])
  obtain ⟨c, hc0, hc⟩ := exists_mul_mem_of_mem_adjoin_coeff hw hg0 hgw
  exact maximalIdeal_mul_coeff_mem_of_finite hK
    (fun _ _ hu _ hk ↦ hP.mul_mem_of_pow_mul_mem hu hk) hc0 hc
    (fun n ↦ Algebra.subset_adjoin ⟨n, rfl⟩) hw t ht j

/-- **ADR Question 2.6 for complete local domains**: a complete integrally closed
local domain satisfies `PowerSeriesMaxIdealCoeffCondition`, whatever its residue field. -/
theorem powerSeriesMaxIdealCoeffCondition_of_isLocalFiltComplete {Kf : ℕ → Ideal A}
    (hK : IsLocalFiltComplete A Kf) : PowerSeriesMaxIdealCoeffCondition A (FractionRing A) := by
  rcases finite_or_infinite (ResidueField A) with _ | _
  · exact powerSeriesMaxIdealCoeffCondition_of_finite hK
  · exact powerSeriesMaxIdealCoeffCondition_of_infinite
      (fun _ _ hb hab ↦ p1_of_isLocalFiltComplete hK hb hab) hK

/-- **`A⟦X⟧` is integrally closed** for every integrally closed local domain `A` complete along a
filtration (`IsLocalFiltComplete A Kf`); in particular for every complete normal local domain. -/
theorem isIntegrallyClosed_powerSeries_of_isLocalFiltComplete' {Kf : ℕ → Ideal A}
    (hK : IsLocalFiltComplete A Kf) : IsIntegrallyClosed A⟦X⟧ :=
  isIntegrallyClosed_powerSeries_of_isLocalFiltComplete hK
    (powerSeriesMaxIdealCoeffCondition_of_isLocalFiltComplete hK)

end FiniteResidueField

/-- **Normal completion ⟹ `R̂⟦X⟧` normal.** For a local ring `R` whose completion
`R̂ = AdicCompletion 𝔪 R` is normal, `R̂⟦X⟧` is normal. With `MP_14_P_119_iff` this is
`MP_14 P_119`.

Proof chain: `R̂` is a normal local ring, hence an integrally closed domain, complete along the
kernels of `R̂ → R ⧸ 𝔪ⁿ` (`isFiltComplete_adicCompletion_maximalIdeal`).
* `p1_of_isLocalFiltComplete` (new): a complete integrally closed local domain
  satisfies (P_1) of D. F. Anderson, D. E. Dobbs, M. Roitman, "When is a power series ring
  n-root closed?", J. Pure Appl. Algebra 114 (1997) 111–131.
* `powerSeriesMaxIdealCoeffCondition_of_isLocalFiltComplete` (new): ADR's
  Question 2.6 has a positive answer for complete local domains, i.e. the coefficient condition
  `PowerSeriesMaxIdealCoeffCondition` holds (infinite residue field directly, finite residue field
  via an unramified extension and coordinate descent).
* ADR Theorem 3.3 (`exists_mul_mem_of_mem_adjoin_coeff`, a constant denominator for the
  coefficients) and J. Ohm, "Some counterexamples related to integral closure in `D[[x]]`",
  Trans. Amer. Math. Soc. 122 (1966) 321–333, Theorem 3.2
  (`isIntegrallyClosed_powerSeries_of_maxIdealCoeffCondition`) give `R̂⟦X⟧` integrally closed,
  hence normal. -/
theorem isNormalRing_powerSeries_adicCompletion (R : Type*) [CommRing R] [IsLocalRing R]
    (hnorm : IsNormalRing (AdicCompletion (maximalIdeal R) R)) :
    IsNormalRing (AdicCompletion (maximalIdeal R) R)⟦X⟧ :=
  isNormalRing_powerSeries_adicCompletion_of_coeffCondition
    (fun _ _ _ _ _ _ hK ↦ powerSeriesMaxIdealCoeffCondition_of_isLocalFiltComplete hK) R hnorm

end DartLean
