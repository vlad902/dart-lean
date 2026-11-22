module

public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.Regular.Vaserstein
public import DartLean.RingProperties.P_42.Def

public import DartLean.RingProperties.P_41.Def
public import Mathlib.GroupTheory.GroupAction.Ring

@[expose] public section

universe u

namespace DartLean

/-! # `T_100652` — right quasi-continuous ∧ Dedekind finite ⟹ stably finite

**Citation** (`T_100652/CITE.yaml`, local `PUB.yaml`): S. H. Mohamed, B. J. Müller,
*Continuous and Discrete Modules*, LMS Lecture Note Series 147, CUP (1990), Lemma 2.28 (2):
a quasi-continuous module is directly finite iff its injective hull is (also G. F. Birkenmeier,
J. K. Park, S. T. Rizvi, *Extensions of Rings and Modules*, Birkhäuser (2013),
Lemma 2.2.10 (ii)).  The passage "directly finite injective hull ⟹ stably finite" is a
standard argument.

**Proof** (left-handed, `T_100652_left`).  Let `E` be the injective hull of `_R R`.
1. `E` is directly finite (Mohamed–Müller 2.28 (2), `QuasiContIC.modDF_hull`), hence has
   internal cancellation (Mohamed–Müller 1.28, `QuasiContIC.icMod_of_injective`).
2. For an injective `F`, an endomorphism with essential kernel lies in `J(End F)`
   (`mem_jacobson_of_isEssential_ker`: `1 + h` is injective, and its range is an injective,
   hence complemented, essential submodule).
3. `S = End E` has `S ⧸ J(S)` unit-regular (`isUnitRegular_quotient`): for `f ∈ S`, close
   `ker f` to a summand `A`, `E = A ⊕ B`; `f|_B` is an isomorphism onto an injective summand
   `B'`, `E = C ⊕ B'`, and internal cancellation gives `A ≅ C`.  Gluing gives an automorphism
   `U` with `U = f` on `B`, and `f - f U⁻¹ f` kills the essential `ker f ⊕ B`.
4. So `S` has stable range 1 (lifting mod `J`) and is stably finite (Vaserstein); hence
   `End(Eⁿ) ≅ Mₙ(S)` is Dedekind finite.
5. If `A B = 1` in `Mₙ(R)`, extend `v ↦ v A`, `v ↦ v B` on `Rⁿ` to `Ã`, `B̃` on `Eⁿ`.  `B̃ Ã - 1`
   kills the essential `Rⁿ`, so `B̃ Ã` is a unit; Dedekind finiteness of `End(Eⁿ)` makes `B̃`
   injective, so `v ↦ v B` is injective on `Rⁿ`, and `(v B A - v) B = 0` gives `B A = 1`.
-/

namespace QCStablyFinite

open QuasiContIC

section Injective

variable {R : Type u} [Ring R] {F : Type u} [AddCommGroup F] [Module R F]

/-- **Step 2.** On an injective module, `1 + h` is a unit when `ker h` is essential. -/
theorem isUnit_one_add_of_isEssential_ker (hF : Module.Injective R F) {h : Module.End R F}
    (hh : IsEssential (LinearMap.ker h)) : IsUnit (1 + h) := by
  rw [Module.End.isUnit_iff]
  have hinj : Function.Injective ⇑(1 + h : Module.End R F) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    apply hh _ hne
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    have hx1' : h x = 0 := hx1
    have hx2' : (1 + h) x = 0 := hx2
    rw [LinearMap.add_apply, one_apply_eq_self, hx1', add_zero] at hx2'
    exact (Submodule.mem_bot R).mpr hx2'
  refine ⟨hinj, ?_⟩
  have hrinj : Module.Injective R (LinearMap.range (1 + h)) :=
    injective_of_linearEquiv (LinearEquiv.ofInjective _ hinj) hF
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hrinj
  have hle : LinearMap.ker h ≤ LinearMap.range (1 + h) := fun y hy =>
    ⟨y, by rw [LinearMap.add_apply, one_apply_eq_self, LinearMap.mem_ker.mp hy, add_zero]⟩
  rw [← LinearMap.range_eq_top]
  exact eq_top_of_isCompl_of_isEssential hC (hh.mono hle)

/-- An endomorphism of an injective module with essential kernel is in the Jacobson radical. -/
theorem mem_jacobson_of_isEssential_ker (hF : Module.Injective R F) {g : Module.End R F}
    (hg : IsEssential (LinearMap.ker g)) : g ∈ Ring.jacobson (Module.End R F) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro r
  exact isUnit_one_add_of_isEssential_ker hF (hg.mono (LinearMap.ker_le_ker_comp g r))

/-- **Step 3.** For a directly finite injective module, `End F ⧸ J` is unit-regular. -/
theorem isUnitRegular_quotient (hF : Module.Injective R F) (hDF : ModDF R F) :
    IsUnitRegular (Module.End R F ⧸ Ring.jacobson (Module.End R F)) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  set K := LinearMap.ker f with hK
  obtain ⟨A, hKA, -, ⟨B, hAB⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hF K
  have hBinj : Module.Injective R B := injective_of_isCompl hF hAB.symm
  have hfB : Function.Injective (f ∘ₗ B.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro b hb
    have hbK : (b : F) ∈ K := hb
    have : (b : F) ∈ A ⊓ B := ⟨hKA.le hbK, b.property⟩
    rw [hAB.inf_eq_bot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot R).mpr (Subtype.ext this)
  let B' := LinearMap.range (f ∘ₗ B.subtype)
  let φ : B ≃ₗ[R] B' := LinearEquiv.ofInjective _ hfB
  obtain ⟨C, hB'C⟩ := exists_isCompl_of_injective (injective_of_linearEquiv φ hBinj)
  obtain ⟨θ⟩ := icMod_of_injective hF hDF B A B' C hAB.symm hB'C ⟨φ⟩
  let U : F ≃ₗ[R] F := (Submodule.prodEquivOfIsCompl A B hAB).symm.trans
    ((θ.prodCongr φ).trans (Submodule.prodEquivOfIsCompl C B' hB'C.symm))
  have hUB : ∀ b ∈ B, U b = f b := by
    intro b hb
    have h1 : (Submodule.prodEquivOfIsCompl A B hAB).symm b = (0, ⟨b, hb⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right A B hAB ⟨b, hb⟩
    simp only [U, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, map_zero,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
    rfl
  set v : Module.End R F := U.symm.toLinearMap with hv
  have hvu : IsUnit v := (Module.End.isUnit_iff _).mpr U.symm.bijective
  refine ⟨(hvu.map (Ideal.Quotient.mk (Ring.jacobson (Module.End R F)))).unit, ?_⟩
  rw [IsUnit.unit_spec, ← map_mul, ← map_mul, Ideal.Quotient.eq]
  apply mem_jacobson_of_isEssential_ker hF
  have hess : IsEssential (K ⊔ B) := by
    have hBB : IsEssentialIn B B := ⟨le_rfl, fun K' hK' hK0 => by rwa [inf_eq_right.mpr hK']⟩
    have h := hKA.sup_disjoint hBB hAB.disjoint
    rw [hAB.sup_eq_top] at h
    exact fun K' hK' => h.2 K' le_top hK'
  refine hess.mono (sup_le (fun k hk => ?_) (fun b hb => ?_))
  · have hk' : f k = 0 := hk
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hk',
      map_zero, map_zero, sub_zero]
  · have hvb : v (f b) = b := by
      rw [← hUB b hb, hv, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hvb,
      sub_self]

/-- **Step 4.** The endomorphism ring of a directly finite injective module is stably finite. -/
theorem isStablyFiniteRing_end (hF : Module.Injective R F) (hDF : ModDF R F) :
    IsStablyFiniteRing (Module.End R F) :=
  Vaserstein.isStablyFiniteRing_of_isStableRange1 (isStableRange1_of_quotient_jacobson
    (isStableRange1_of_isUnitRegular (isUnitRegular_quotient hF hDF)))

end Injective

variable {R : Type u} [Ring R]

/-- Finite products of essential submodules are essential (pointwise form). -/
theorem isEssential_range_pi {E : Type u} [AddCommGroup E] [Module R E] (n : ℕ)
    (ι : R →ₗ[R] E) (hess : IsEssential (LinearMap.range ι)) :
    IsEssential (LinearMap.range (LinearMap.pi fun i : Fin n => ι ∘ₗ LinearMap.proj i)) := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ w : Fin n → E, w ≠ 0 →
      ∃ r : R, r • w ≠ 0 ∧ ∀ i ∈ s, (r • w) i ∈ LinearMap.range ι := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro w hw; exact ⟨1, by rwa [one_smul], fun i hi => absurd hi (by simp)⟩
    | insert a s ha ih =>
      intro w hw
      obtain ⟨r, hr0, hr⟩ := ih w hw
      by_cases hra : (r • w) a ∈ LinearMap.range ι
      · exact ⟨r, hr0, fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hra
          · exact hr i hi⟩
      · have hne : (r • w) a ≠ 0 := fun h0 => hra (h0 ▸ Submodule.zero_mem _)
        obtain ⟨t, ht0, htm⟩ :=
          exists_smul_mem_of_isEssentialIn (⟨le_top, fun K _ hK => hess K hK⟩ :
            IsEssentialIn (LinearMap.range ι) ⊤) Submodule.mem_top hne
        refine ⟨t * r, fun h0 => ht0 ?_, fun i hi => ?_⟩
        · have := congrFun h0 a
          simpa [mul_smul] using this
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · simpa [mul_smul] using htm
          · have := Submodule.smul_mem _ t (hr i hi)
            simpa [mul_smul] using this
  refine isEssential_of_forall_exists_smul fun w hw => ?_
  obtain ⟨r, hr0, hr⟩ := key Finset.univ w hw
  refine ⟨r, hr0, ?_⟩
  choose v hv using fun i => hr i (Finset.mem_univ i)
  exact ⟨v, funext fun i => by simpa using hv i⟩

/-- Right multiplication `v ↦ v ᵥ* X` on row vectors, a left `R`-linear map. -/
def rowMul {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v := Matrix.vecMul v X
  map_add' v w := Matrix.add_vecMul X v w
  map_smul' r v := Matrix.smul_vecMul r v X

/-- **T_100652, left-handed core.** -/
theorem isStablyFiniteRing (h : P_109.left R) (hdf : IsDedekindFiniteMonoid R) :
    IsStablyFiniteRing R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have hE := hhull.injective_module
  have hDF : ModDF R E := modDF_hull (isQC_of_P_109 h) (modDF_of_isDedekindFiniteMonoid hdf) ι
    hhull.injective_map hE hhull.essential_range
  have hS := isStablyFiniteRing_end hE hDF
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  have hFinj : Module.Injective R (Fin n → E) := Module.Injective.pi R (fun _ : Fin n => E)
  let ιn : (Fin n → R) →ₗ[R] (Fin n → E) := LinearMap.pi fun i => ι ∘ₗ LinearMap.proj i
  have hιn : Function.Injective ιn := fun v w hvw => funext fun i =>
    hhull.injective_map (congrFun hvw i)
  have hess := isEssential_range_pi n ι hhull.essential_range
  obtain ⟨At, hAt⟩ := hFinj.out ιn hιn (ιn ∘ₗ rowMul A)
  obtain ⟨Bt, hBt⟩ := hFinj.out ιn hιn (ιn ∘ₗ rowMul B)
  have hBA : ∀ v, (Bt * At) (ιn v) = ιn v := by
    intro v
    rw [mul_apply_eq_comp, hAt, LinearMap.comp_apply, hBt, LinearMap.comp_apply]
    congr 1
    change Matrix.vecMul (Matrix.vecMul v A) B = v
    rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
  have hunit : IsUnit (Bt * At) := by
    have := isUnit_one_add_of_isEssential_ker hFinj (h := Bt * At - 1) (hess.mono ?_)
    · simpa using this
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hBA, one_apply_eq_self, sub_self]
  have hDFT : IsDedekindFiniteMonoid (Module.End R (Fin n → E)) :=
    (MulEquivClass.isDedekindFiniteMonoid_iff (endVecRingEquivMatrixEnd (Fin n) R E)).mpr
      inferInstance
  obtain ⟨w, hw⟩ := hunit
  have h1 : ((↑w⁻¹ : Module.End R (Fin n → E)) * Bt) * At = 1 := by
    rw [mul_assoc, ← hw, Units.inv_mul]
  have h2 : At * ((↑w⁻¹ : Module.End R (Fin n → E)) * Bt) = 1 := hDFT.mul_eq_one_symm h1
  have hBtinj : Function.Injective Bt := by
    intro x y hxy
    have hx := congrArg (fun T : Module.End R (Fin n → E) => T x) h2
    have hy := congrArg (fun T : Module.End R (Fin n → E) => T y) h2
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hx hy
    rw [← hx, ← hy, hxy]
  have hρB : ∀ v : Fin n → R, Matrix.vecMul v B = 0 → v = 0 := by
    intro v hv
    apply hιn
    apply hBtinj
    rw [hBt, map_zero, map_zero, LinearMap.comp_apply]
    change ιn (Matrix.vecMul v B) = 0
    rw [hv, map_zero]
  have key : ∀ v : Fin n → R, Matrix.vecMul v (B * A) = v := by
    intro v
    have : Matrix.vecMul (Matrix.vecMul v (B * A) - v) B = 0 := by
      rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, mul_assoc, hAB, mul_one, sub_self]
    exact sub_eq_zero.mp (hρB _ this)
  ext i j
  have := congrFun (key (Pi.single i 1)) j
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

end QCStablyFinite

variable {R : Type u} [Ring R]

/-- **T_100652, left-handed version** (`2:109 ∧ 0:41 ⟹ 0:42`). -/
theorem T_100652_left : P_109.left R ∧ P_41 R → P_42 R :=
  fun ⟨h, hdf⟩ => QCStablyFinite.isStablyFiniteRing h hdf

/-- **T_100652** (matching `T_100652/LOG.yaml`, side codes `3:109 ∧ 0:41 ⟹ 0:42`):
*right quasi-continuous ∧ Dedekind finite ⟹ stably finite.* -/
@[dart_ring_theorem]
theorem T_100652 : P_109.right R ∧ P_41 R → P_42 R := fun ⟨h, hdf⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_42).mpr
    (T_100652_left (R := Rᵐᵒᵖ) ⟨h, (SymmetricRingProperty.symmetric_iff R P_41).mp hdf⟩)

end DartLean
