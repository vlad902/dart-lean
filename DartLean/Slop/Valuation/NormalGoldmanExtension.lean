module

public import DartLean.Slop.Valuation.NormalGoldmanColon
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

/-! # The extensions `R[X]/(f) ⊆ K[X]/(f)` used in the finite-residue-field case of
`NormalGoldman.valuationRing_of_hasFiniteUniformDimension`

For a monic `f ∈ R[X]` put `T' = R[X]/(f)` and `K' = K[X]/(f)` (`K = Frac R`).  Both are free with
basis `1, θ, …, θ^{d-1}`, and `ι : T' → K'` is coordinatewise the inclusion `R ⊆ K`
(`NormalGoldman.repr_ι`).  Everything about `T' ⊆ K'` is read off coordinates:
membership in `ι(T')` (`mem_range_ι_iff`), the colon condition of `exists_eq_one_sub_mul_mul_of_colon`
(`colon_ext`), and the Goldman property (`exists_pow_mul_mem_range_ι`).
-/

namespace DartLean

namespace NormalGoldman

open Polynomial

universe u

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]

/-- The colon condition holds over an integrally closed domain: `x L_{s+1} ⊆ L_s` makes `x`
integral (`L_{s+1}` is a nonzero finitely generated `R`-submodule of `K`). -/
theorem colon_of_isIntegrallyClosed [IsFractionRing R K] [IsIntegrallyClosed R] (z : K) (s : ℕ) : Colon R z s := by
  intro x hx
  have hint : IsIntegral R x := by
    refine isIntegral_of_smul_mem_submodule (Lt R z (s + 1)) ?_ ?_ x ?_
    · intro h
      have h1 : (1 : K) ∈ Lt R z (s + 1) := by
        simpa using pow_mem_Lt (T := R) z (i := 0) (m := s + 1) (by omega)
      rw [h, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · exact Submodule.fg_span (Set.finite_range _)
    · intro n hn
      induction hn using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Lt_mono z (Nat.le_succ s) (hx i (by omega))
      | zero => simp
      | add y y' _ _ hy hy' => rw [smul_add]; exact add_mem hy hy'
      | smul c y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨r, hr⟩

variable (K) in
/-- `ι : R[X]/(f) → K[X]/(f)`. -/
noncomputable def ι (f : R[X]) : AdjoinRoot f →+* AdjoinRoot (f.map (algebraMap R K)) :=
  AdjoinRoot.map (algebraMap R K) f (f.map (algebraMap R K)) dvd_rfl

variable {f : R[X]} (hf : f.Monic)

/-- The basis `θⁱ` of `R[X]/(f)`. -/
noncomputable def bR : Module.Basis (Fin f.natDegree) R (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hf))

variable (K) in
/-- The basis `θⁱ` of `K[X]/(f)`. -/
noncomputable def bK : Module.Basis (Fin f.natDegree) K (AdjoinRoot (f.map (algebraMap R K))) :=
  (AdjoinRoot.powerBasis' (hf.map (algebraMap R K))).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hf.natDegree_map]))

theorem bR_apply (k : Fin f.natDegree) : bR hf k = AdjoinRoot.root f ^ (k : ℕ) := by
  simp [bR]

theorem bK_apply (k : Fin f.natDegree) :
    bK K hf k = AdjoinRoot.root (f.map (algebraMap R K)) ^ (k : ℕ) := by
  simp [bK]

theorem ι_root : ι K f (AdjoinRoot.root f) = AdjoinRoot.root (f.map (algebraMap R K)) :=
  AdjoinRoot.map_root _ _ _ _

theorem ι_algebraMap (r : R) :
    ι K f (algebraMap R (AdjoinRoot f) r) =
      algebraMap K (AdjoinRoot (f.map (algebraMap R K))) (algebraMap R K r) :=
  AdjoinRoot.map_of _ _ _ _ r

theorem ι_smul (r : R) (x : AdjoinRoot f) :
    ι K f (r • x) = algebraMap R K r • ι K f x := by
  rw [Algebra.smul_def, map_mul, ι_algebraMap, ← Algebra.smul_def]

theorem ι_bR (k : Fin f.natDegree) : ι K f (bR hf k) = bK K hf k := by
  rw [bR_apply, bK_apply, map_pow, ι_root]

theorem ι_eq_sum (x : AdjoinRoot f) :
    ι K f x = ∑ k, algebraMap R K ((bR hf).repr x k) • bK K hf k := by
  conv_lhs => rw [← (bR hf).sum_repr x]
  simp only [map_sum, ι_smul, ι_bR]

/-- `ι` is coordinatewise `R ⊆ K`. -/
theorem repr_ι (x : AdjoinRoot f) (k : Fin f.natDegree) :
    (bK K hf).repr (ι K f x) k = algebraMap R K ((bR hf).repr x k) := by
  rw [ι_eq_sum hf, ← (bK K hf).equivFun_symm_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

theorem ι_sum_smul (r : Fin f.natDegree → R) :
    ι K f (∑ k, r k • bR hf k) = ∑ k, algebraMap R K (r k) • bK K hf k := by
  simp only [map_sum, ι_smul, ι_bR]

/-- `y ∈ ι(T')` iff all its coordinates lie in `R`. -/
theorem mem_range_ι_iff (y : AdjoinRoot (f.map (algebraMap R K))) :
    y ∈ Set.range (ι K f) ↔ ∀ k, (bK K hf).repr y k ∈ Set.range (algebraMap R K) := by
  constructor
  · rintro ⟨x, rfl⟩ k
    exact ⟨_, (repr_ι hf x k).symm⟩
  · intro h
    choose r hr using h
    refine ⟨∑ k, r k • bR hf k, ?_⟩
    rw [ι_sum_smul]
    conv_rhs => rw [← (bK K hf).sum_repr y]
    simp only [hr]

theorem repr_mul_algebraMap (y : AdjoinRoot (f.map (algebraMap R K))) (w : K)
    (k : Fin f.natDegree) :
    (bK K hf).repr (y * algebraMap K _ w) k = (bK K hf).repr y k * w := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem repr_one (hd : 0 < f.natDegree) (k : Fin f.natDegree) :
    (bK K hf).repr 1 k = if (k : ℕ) = 0 then 1 else 0 := by
  have h1 : (1 : AdjoinRoot (f.map (algebraMap R K))) = bK K hf ⟨0, hd⟩ := by
    rw [bK_apply]; simp
  rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hk : (k : ℕ) = 0
  · rw [ite_eq_left (Fin.ext hk.symm), ite_eq_left hk]
  · rw [ite_eq_right (fun h => hk (by rw [← h])), ite_eq_right hk]

/-- The algebra structure `T' → K'` given by `ι`. -/
@[instance_reducible]
noncomputable def algExt (f : R[X]) : Algebra (AdjoinRoot f) (AdjoinRoot (f.map (algebraMap R K))) :=
  (ι K f).toAlgebra

attribute [local instance] algExt

theorem algebraMap_ext_eq :
    algebraMap (AdjoinRoot f) (AdjoinRoot (f.map (algebraMap R K))) = ι K f := rfl

include hf in
theorem ι_injective [IsFractionRing R K] : Function.Injective (ι K f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (bR hf).ext_elem fun k => ?_
  have := repr_ι (K := K) hf x k
  rw [hx, map_zero, Finsupp.zero_apply, eq_comm] at this
  simpa using (IsFractionRing.injective R K) (this.trans (map_zero _).symm)

include hf in
/-- **The colon condition over `T'`**, from the one over `R`, coordinatewise. -/
theorem colon_ext [IsFractionRing R K] [IsIntegrallyClosed R] (z : K) (s : ℕ) :
    Colon (AdjoinRoot f) (algebraMap K (AdjoinRoot (f.map (algebraMap R K))) z) s := by
  intro x hx
  rw [algebraMap_ext_eq, mem_range_ι_iff hf]
  intro k
  refine colon_of_isIntegrallyClosed z s _ fun l hl => ?_
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hx l hl)
  have hrepr := congrArg (fun y => (bK K hf).repr y k) hc
  rw [← map_pow, repr_mul_algebraMap] at hrepr
  rw [← hrepr, map_sum, Finsupp.finsetSum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def, algebraMap_ext_eq, ← map_pow, repr_mul_algebraMap, repr_ι,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (pow_mem_Lt z i.isLt)

include hf in
/-- `ι(λ) z ≠ 1` when `z⁻¹ ∉ R`. -/
theorem ι_mul_ne_one (hd : 0 < f.natDegree) {z : K}
    (hz : z⁻¹ ∉ Set.range (algebraMap R K)) (μ : AdjoinRoot f) :
    ι K f μ * algebraMap K _ z ≠ 1 := by
  intro h
  have h0 := congrArg (fun y => (bK K hf).repr y ⟨0, hd⟩) h
  rw [repr_mul_algebraMap, repr_ι, repr_one hf hd, ite_eq_left rfl] at h0
  have hz0 : z ≠ 0 := by rintro rfl; simp at h0
  exact hz ⟨_, (eq_inv_of_mul_eq_one_left h0)⟩

include hf in
/-- `1 / (1 - λ z) ∉ T'` for a unit `λ` when `z, z⁻¹ ∉ R`. -/
theorem not_mem_range_inv [IsLocalRing R] (hd : 0 < f.natDegree) {z : K}
    (hz : z ∉ Set.range (algebraMap R K)) (hz' : z⁻¹ ∉ Set.range (algebraMap R K))
    {μ : AdjoinRoot f} (hμ : IsUnit μ) (p : AdjoinRoot f)
    (hp : ι K f p * (1 - ι K f μ * algebraMap K _ z) = 1) : False := by
  set q := μ * p with hq
  have heq : ∀ k : Fin f.natDegree, algebraMap R K ((bR hf).repr p k) -
      z * algebraMap R K ((bR hf).repr q k) = if (k : ℕ) = 0 then 1 else 0 := by
    intro k
    have h2 : ι K f p - ι K f q * algebraMap K _ z = 1 := by
      rw [hq, map_mul]; linear_combination hp
    have := congrArg (fun y => (bK K hf).repr y k) h2
    simp only [map_sub, Finsupp.sub_apply] at this
    rw [repr_mul_algebraMap, repr_ι, repr_ι, repr_one hf hd] at this
    rw [← this]; ring
  have hz0 : z ≠ 0 := by rintro rfl; exact hz ⟨0, by simp⟩
  by_cases hu : ∃ k, IsUnit ((bR hf).repr q k)
  · obtain ⟨k, v, hv⟩ := hu
    have hk := heq k
    have hvK : algebraMap R K ↑v * algebraMap R K ↑v⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    split_ifs at hk with hk0
    · apply hz
      refine ⟨((bR hf).repr p k - 1) * ↑v⁻¹, ?_⟩
      rw [map_mul, map_sub, map_one]
      rw [← hv] at hk
      linear_combination (algebraMap R K ↑v⁻¹) * hk + z * hvK
    · apply hz
      refine ⟨(bR hf).repr p k * ↑v⁻¹, ?_⟩
      rw [map_mul]
      rw [← hv] at hk
      linear_combination (algebraMap R K ↑v⁻¹) * hk + z * hvK
  · push Not at hu
    have hqm : ∀ k, (bR hf).repr q k ∈ IsLocalRing.maximalIdeal R := fun k =>
      (IsLocalRing.mem_maximalIdeal _).mpr (hu k)
    obtain ⟨w, hw⟩ := hμ
    have hpq : p = ↑w⁻¹ * q := by rw [hq, ← hw, ← mul_assoc]; simp
    have hpm : ∀ j, (bR hf).repr p j ∈ IsLocalRing.maximalIdeal R := by
      intro j
      rw [hpq, ← (bR hf).sum_repr q, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
      refine Ideal.sum_mem _ fun k _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (hqm k)
    have hp0 := hpm ⟨0, hd⟩
    have hunit : IsUnit ((bR hf).repr p ⟨0, hd⟩ - 1) := by
      have := (IsLocalRing.mem_maximalIdeal _).mp hp0
      by_contra hc
      have h1 : (bR hf).repr p ⟨0, hd⟩ - ((bR hf).repr p ⟨0, hd⟩ - 1) ∈
          IsLocalRing.maximalIdeal R :=
        sub_mem hp0 ((IsLocalRing.mem_maximalIdeal _).mpr hc)
      simp at h1
    obtain ⟨v, hv⟩ := hunit
    have hk := heq ⟨0, hd⟩
    rw [ite_eq_left rfl] at hk
    apply hz'
    refine ⟨(bR hf).repr q ⟨0, hd⟩ * ↑v⁻¹, ?_⟩
    have hvK : algebraMap R K ↑v * algebraMap R K ↑v⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hvv : algebraMap R K ↑v = algebraMap R K ((bR hf).repr p ⟨0, hd⟩) - 1 := by
      rw [hv, map_sub, map_one]
    rw [map_mul]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (-(algebraMap R K ↑v⁻¹)) * hk - (algebraMap R K ↑v⁻¹) * hvv + hvK

include hf in
/-- **Goldman for `K'`**: every element of `K'` times a power of `a` lies in `ι(T')`. -/
theorem exists_pow_mul_mem_range_ι (a : R)
    (hK : ∀ x : K, ∃ n : ℕ, ∃ r : R, algebraMap R K r = algebraMap R K a ^ n * x)
    (y : AdjoinRoot (f.map (algebraMap R K))) :
    ∃ N : ℕ, algebraMap K _ (algebraMap R K a) ^ N * y ∈ Set.range (ι K f) := by
  choose n r hr using fun k => hK ((bK K hf).repr y k)
  refine ⟨∑ k, n k, (mem_range_ι_iff hf _).mpr fun k => ?_⟩
  have hle : n k ≤ ∑ k, n k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨a ^ (∑ k, n k - n k) * r k, ?_⟩
  rw [← map_pow, mul_comm (algebraMap K _ _) y, repr_mul_algebraMap, map_mul, map_pow, hr,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm]

/-- Coordinates modulo `a`: `T' → (R ⧸ aR)ᵈ`. -/
noncomputable def coordMod (a : R) :
    AdjoinRoot f →ₗ[R] (Fin f.natDegree → R ⧸ Ideal.span {a}) :=
  LinearMap.pi fun k => (Ideal.span {a}).mkQ ∘ₗ (bR hf).coord k

theorem coordMod_surjective (a : R) : Function.Surjective (coordMod hf a) := by
  intro g
  choose r hr using fun k => Ideal.Quotient.mk_surjective (g k)
  refine ⟨∑ k, r k • bR hf k, funext fun k => ?_⟩
  simp only [coordMod, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
    Module.Basis.coord_apply, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (by intro b _ hb; simp [hb]) (by simp)]
  rw [← hr k, Algebra.smul_def, ite_eq_left rfl]
  change _ * Ideal.Quotient.mk _ 1 = _
  rw [map_one, mul_one]; rfl

theorem ker_coordMod (a : R) :
    LinearMap.ker (coordMod hf a) =
      (Ideal.span {algebraMap R (AdjoinRoot f) a}).restrictScalars R := by
  ext t
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
  constructor
  · intro h
    have hk : ∀ k, ∃ c, c * a = (bR hf).repr t k := by
      intro k
      have := congrFun h k
      simp only [coordMod, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
        Module.Basis.coord_apply, Pi.zero_apply, Submodule.mkQ_apply] at this
      exact Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp this)
    choose c hc using hk
    refine ⟨∑ k, c k • bR hf k, ?_⟩
    conv_rhs => rw [← (bR hf).sum_repr t]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hc, smul_mul_assoc, mul_smul, Algebra.smul_def a (bR hf k), mul_comm]
  · rintro ⟨c, rfl⟩
    funext k
    simp only [coordMod, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Module.Basis.coord_apply, Pi.zero_apply, Submodule.mkQ_apply]
    rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)

/-- `T' ⧸ aT' ≅ (R ⧸ aR)ᵈ` as `R`-modules. -/
noncomputable def quotEquivPi (a : R) :
    (AdjoinRoot f ⧸ (Ideal.span {algebraMap R (AdjoinRoot f) a}).restrictScalars R) ≃ₗ[R]
      (Fin f.natDegree → R ⧸ Ideal.span {a}) :=
  (Submodule.quotEquivOfEq _ _ (ker_coordMod hf a).symm).trans
    ((coordMod hf a).quotKerEquivOfSurjective (coordMod_surjective hf a))

end NormalGoldman

end DartLean
