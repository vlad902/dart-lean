module

public import DartLean.Slop.CSContinuous.QuasiContinuousIC

@[expose] public section

universe u

/-! # Endomorphisms of a doubled submodule of a left quasi-continuous ring

Let `R` be a left quasi-continuous ring (`QuasiContIC.IsQC R R`, e.g. from `P_109`) and let
`U, V` be disjoint left ideals with `U ≅ V`. Then every `R`-linear map `g : U ⊕ V → R` whose
image lies in `U ⊕ V` is right multiplication by an element of `R`
(`exists_mul_eq_of_equiv`). In particular, if `P₀, P₁, …` is an independent sequence of
pairwise isomorphic left ideals, every endomorphism of `X = ⨁ Pₙ` is right multiplication by an
element of `R` (`exists_mul_eq_of_iSupIndep`).

**Proof.** A left-linear map `h : R → R` is right multiplication by `h 1`.

1. If `A` is a summand and `A ∩ B = 0`, (C1)+(C3) give a complement `T ⊇ B` of `A`; the
   projection onto `A` along `T` is right multiplication by an element `e` with `x e = x` on `A`
   and `x e = 0` on `B` (`exists_mul_proj`).
2. If `A, B` are disjoint summands, every map from `U ≤ A` into `B` extends to `A → B`
   (Mohamed–Müller 2.10, `QuasiContIC.relInj_of_isSummand`); composing with a projection onto
   `A` gives a map `R → R`, i.e. the map is right multiplication (`exists_mul_eq_of_le`).
3. Let `A ⊇ U`, `B ⊇ V` be closures given by (C1); they are disjoint. Let `σ : U ≃ V` and
   `f : U → A ⊕ B`. Split `f = f_A + f_B` using the element `e` of step 1. Then `f_B`, `σ` and
   `f_A ∘ σ⁻¹ : V → A` are realised by `z₁, z₃, z₂` (step 2), and `f` is realised by
   `z₃ z₂ + z₁` (`exists_mul_eq_half`).
4. Doing the same for `V` (with `σ⁻¹`) and gluing with the projection elements of step 1 gives
   the claim.
-/

namespace DartLean.QCShiftExtend

open QuasiContIC

variable {R : Type u} [Ring R]

/-- A left-linear map `R → R` is right multiplication by its value at `1`. -/
theorem mul_apply_one (h : R →ₗ[R] R) (x : R) : x * h 1 = h x := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- Projection elements: for a summand `A` disjoint from `B` there is `e` acting as the identity
on `A` and as zero on `B` by right multiplication. -/
theorem exists_mul_proj (hQC : IsQC R R) {A B : Ideal R} (hA : IsSummand A)
    (hAB : Disjoint A B) : ∃ e : R, (∀ x ∈ A, x * e = x) ∧ ∀ x ∈ B, x * e = 0 := by
  obtain ⟨T, hBT, hTA⟩ := exists_isCompl_of_disjoint hQC hA hAB
  let p : R →ₗ[R] R := A.subtype ∘ₗ A.projectionOnto T hTA.symm
  refine ⟨p 1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [mul_apply_one]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hTA.symm ⟨x, hx⟩)
  · rw [mul_apply_one]
    change ((A.projectionOnto T hTA.symm x : A) : R) = 0
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hTA.symm).mpr (hBT hx)]
    rfl

/-- Maps from a submodule of a summand `A` into a summand `B` disjoint from `A` are right
multiplications. -/
theorem exists_mul_eq_of_le (hQC : IsQC R R) {A B U : Ideal R} (hA : IsSummand A)
    (hB : IsSummand B) (hAB : Disjoint A B) (hU : U ≤ A) (f : U →ₗ[R] R)
    (hf : ∀ u, f u ∈ B) : ∃ z : R, ∀ u : U, (u : R) * z = f u := by
  obtain ⟨g, hg⟩ := relInj_of_isSummand hQC hB hAB U hU (LinearMap.codRestrict B f hf)
  obtain ⟨T, hAT⟩ := hA
  let h : R →ₗ[R] R := B.subtype ∘ₗ g ∘ₗ A.projectionOnto T hAT
  refine ⟨h 1, fun u => ?_⟩
  rw [mul_apply_one]
  have hp : A.projectionOnto T hAT (u : R) = Submodule.inclusion hU u :=
    Submodule.projectionOnto_apply_left hAT (Submodule.inclusion hU u)
  change ((g (A.projectionOnto T hAT (u : R)) : B) : R) = f u
  rw [hp, hg]
  rfl

/-- Maps from `U ≤ A` into `A ⊔ B` are right multiplications, when `U` is isomorphic to a
submodule `V ≤ B`. -/
theorem exists_mul_eq_half (hQC : IsQC R R) {A B U V : Ideal R} (hA : IsSummand A)
    (hB : IsSummand B) (hAB : Disjoint A B) (hU : U ≤ A) (hV : V ≤ B) (σ : U ≃ₗ[R] V)
    (f : U →ₗ[R] R) (hf : ∀ u, f u ∈ A ⊔ B) : ∃ z : R, ∀ u : U, (u : R) * z = f u := by
  obtain ⟨e, he1, he0⟩ := exists_mul_proj hQC hA hAB
  have hsplit : ∀ y ∈ A ⊔ B, y * e ∈ A ∧ y - y * e ∈ B := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_mul, he1 a ha, he0 b hb, add_zero, add_sub_cancel_left]
    exact ⟨ha, hb⟩
  let fA : U →ₗ[R] R := LinearMap.toSpanSingleton R R e ∘ₗ f
  have hfA : ∀ u, fA u = f u * e := fun u => rfl
  obtain ⟨z₁, hz₁⟩ := exists_mul_eq_of_le hQC hA hB hAB hU (f - fA)
    (fun u => by rw [LinearMap.sub_apply, hfA]; exact (hsplit _ (hf u)).2)
  obtain ⟨z₃, hz₃⟩ := exists_mul_eq_of_le hQC hA hB hAB hU (V.subtype ∘ₗ σ.toLinearMap)
    (fun u => hV (σ u).property)
  obtain ⟨z₂, hz₂⟩ := exists_mul_eq_of_le hQC hB hA hAB.symm hV (fA ∘ₗ σ.symm.toLinearMap)
    (fun v => by rw [LinearMap.comp_apply, hfA]; exact (hsplit _ (hf _)).1)
  refine ⟨z₃ * z₂ + z₁, fun u => ?_⟩
  have h3 := hz₃ u
  have h2 := hz₂ (σ u)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Submodule.subtype_apply] at h3 h2
  rw [mul_add, ← mul_assoc, h3, h2, hz₁ u, LinearMap.sub_apply, add_sub_cancel]

/-- In a left quasi-continuous ring, if `U, V` are disjoint isomorphic left ideals,
every `R`-linear map `U ⊔ V → R` with image in `U ⊔ V` is right multiplication by an element. -/
theorem exists_mul_eq_of_equiv (hQC : IsQC R R) {U V : Ideal R} (hUV : Disjoint U V)
    (σ : U ≃ₗ[R] V) (g : ↥(U ⊔ V) →ₗ[R] R) (hg : ∀ x, g x ∈ U ⊔ V) :
    ∃ z : R, ∀ x : ↥(U ⊔ V), (x : R) * z = g x := by
  obtain ⟨A, hA, hUA⟩ := hQC.c1 U
  obtain ⟨B, hB, hVB⟩ := hQC.c1 V
  have hAB : Disjoint A B := disjoint_of_isEssentialIn hUA hVB hUV
  have hle : U ⊔ V ≤ A ⊔ B := sup_le_sup hUA.le hVB.le
  obtain ⟨zu, hzu⟩ := exists_mul_eq_half hQC hA hB hAB hUA.le hVB.le σ
    (g ∘ₗ Submodule.inclusion le_sup_left) (fun u => hle (hg _))
  obtain ⟨zv, hzv⟩ := exists_mul_eq_half hQC hB hA hAB.symm hVB.le hUA.le σ.symm
    (g ∘ₗ Submodule.inclusion le_sup_right) (fun v => by rw [sup_comm]; exact hle (hg _))
  obtain ⟨eA, hA1, hA0⟩ := exists_mul_proj hQC hA hAB
  obtain ⟨eB, hB1, hB0⟩ := exists_mul_proj hQC hB hAB.symm
  refine ⟨eA * zu + eB * zv, fun x => ?_⟩
  obtain ⟨u, hu, v, hv, hx⟩ := Submodule.mem_sup.mp x.property
  have hxu : (x : R) * eA = u := by
    rw [← hx, add_mul, hA1 u (hUA.le hu), hA0 v (hVB.le hv), add_zero]
  have hxv : (x : R) * eB = v := by
    rw [← hx, add_mul, hB1 v (hVB.le hv), hB0 u (hUA.le hu), zero_add]
  have h1 := hzu ⟨u, hu⟩
  have h2 := hzv ⟨v, hv⟩
  simp only [LinearMap.comp_apply] at h1 h2
  have hxs : x = Submodule.inclusion le_sup_left ⟨u, hu⟩ +
      Submodule.inclusion le_sup_right ⟨v, hv⟩ := Subtype.ext hx.symm
  rw [mul_add, ← mul_assoc, ← mul_assoc, hxu, hxv, h1, h2, ← map_add, ← hxs]

/-- In a left quasi-continuous ring, if `P₀, P₁, …` are independent left ideals all isomorphic to
a fixed module `Q`, every endomorphism of `X = ⨆ Pₙ` is right multiplication by an element of
`R`. -/
theorem exists_mul_eq_of_iSupIndep (hQC : IsQC R R) {P : ℕ → Ideal R} (hP : iSupIndep P)
    {Q : Type*} [AddCommGroup Q] [Module R Q] (θ : ∀ n, Q ≃ₗ[R] P n)
    (g : ↥(⨆ n, P n) →ₗ[R] ↥(⨆ n, P n)) :
    ∃ z : R, ∀ x : ↥(⨆ n, P n), (x : R) * z = (g x : R) := by
  set Xe := ⨆ k, P (2 * k)
  set Xo := ⨆ k, P (2 * k + 1)
  have hie : iSupIndep (fun k => P (2 * k)) :=
    hP.comp (f := fun k => 2 * k) (fun a b h => by simpa using h)
  have hio : iSupIndep (fun k => P (2 * k + 1)) :=
    hP.comp (f := fun k => 2 * k + 1) (fun a b h => by simpa using h)
  have hdisj : Disjoint Xe Xo := by
    have h := hP.disjoint_biSup_biSup (s := Set.range (fun k => 2 * k))
      (t := Set.range (fun k => 2 * k + 1)) (by
        rw [Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
        simp only at hb
        omega)
    refine h.mono (iSup_le fun k => ?_) (iSup_le fun k => ?_)
    · exact le_biSup (fun i => P i) (Set.mem_range_self (f := fun k => 2 * k) k)
    · exact le_biSup (fun i => P i) (Set.mem_range_self (f := fun k => 2 * k + 1) k)
  have hX : (⨆ n, P n) = Xe ⊔ Xo := by
    refine le_antisymm (iSup_le fun n => ?_)
      (sup_le (iSup_le fun k => le_iSup P _) (iSup_le fun k => le_iSup P _))
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact le_sup_of_le_left (le_iSup (fun k => P (2 * k)) k)
    · exact le_sup_of_le_right (le_iSup (fun k => P (2 * k + 1)) k)
  obtain ⟨σ⟩ := nonempty_equiv_iSup hie hio (fun k => (θ (2 * k)).symm.trans (θ (2 * k + 1)))
  let e : ↥(Xe ⊔ Xo) ≃ₗ[R] ↥(⨆ n, P n) := LinearEquiv.ofEq _ _ hX.symm
  obtain ⟨z, hz⟩ := exists_mul_eq_of_equiv hQC hdisj σ
    ((⨆ n, P n).subtype ∘ₗ g ∘ₗ e.toLinearMap) (fun x => by
      exact hX.le (g (e x)).property)
  refine ⟨z, fun x => ?_⟩
  have h := hz (e.symm x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h
  exact h

end DartLean.QCShiftExtend
