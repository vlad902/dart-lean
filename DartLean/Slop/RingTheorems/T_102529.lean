module

public import DartLean.Slop.CSContinuous.QCShiftExtend
public import DartLean.Slop.Endomorphism.EndSkewNotMax
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.RingTheorems.T_100621.VRingSocleDuality
public import DartLean.Slop.RingTheorems.T_102528
public import DartLean.Slop.Socle.MarkovMaxPI

@[expose] public section

universe u

/-! # `T_102529`: semiprime, left quasi-continuous, left max rings are right simple-injective

**Proof.** This is the project's own argument; no published source is known. By
`T_102528.core_of_not_shift` it suffices to rule out an independent sequence of left ideals
`Pₙ ≅ R e`, with `R e` a minimal left ideal (`θₙ : R e ≅ Pₙ`).

1. Quasi-continuity puts `X = ⨆ Pₙ` essentially inside a summand `R p`. Every `R`-linear map
   `X → X` is right multiplication by an element of `R` (`QCShiftExtend.exists_mul_eq_of_iSupIndep`).
2. Let `Δ = e R e` (a division ring) and `W = e · R p`, a `Δ`-vector space. Every `m ∈ W` lies in
   `X`: `R m` is `0` or a minimal left ideal inside `R p`, so it meets `X`. Hence `uₙ = θₙ(e)` is a
   `Δ`-basis of `W`.
3. Restriction `f ↦ f|_W` is a ring map `End_R(R p) → End_Δ(W)`. It is onto: given `Θ`, the map
   `θₙ(r e) ↦ r Θ(uₙ)` on `X` is right multiplication by some `z`, and `m ↦ m z p` restricts to `Θ`.
4. If `R` is left max, so is the corner `p R p ≅ End_R(R p)ᵐᵒᵖ` (`MP_7_P_148`), hence
   `End_R(R p)` is right max, hence so is its image `End_Δ(W) ≅ End_Δ(Δ^(ℕ))`. That ring is not
   right max (`EndSkewNotMax.not_P_148_right_end_finsupp`).
-/

namespace DartLean

namespace T_102529

open IdealHomExtension T_102528

variable {R : Type u} [Ring R]

/-- A finite sum of elements of independent left ideals vanishes only termwise. -/
theorem eq_zero_of_sum_eq_zero {P : ℕ → Ideal R} (hP : iSupIndep P) (s : Finset ℕ)
    (x : ℕ → R) (hx : ∀ i ∈ s, x i ∈ P i) (h0 : ∑ i ∈ s, x i = 0) : ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h0
    have hs : ∑ i ∈ s, x i ∈ ⨆ i ∈ (s : Set ℕ), P i := by
      simpa only [Finset.mem_coe] using
        Submodule.sum_mem_biSup fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa : x a ∈ P a := hx a (Finset.mem_insert_self a s)
    have hxa0 : x a = 0 := by
      have hmem : x a ∈ ⨆ i ∈ (s : Set ℕ), P i := by
        rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hs
      simpa using (hP.disjoint_biSup (y := (s : Set ℕ)) (by simpa using ha)).le_bot ⟨hxa, hmem⟩
    rw [hxa0, zero_add] at h0
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hxa0
    · exact ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) h0 i hi

/-- **The shift is impossible in a left quasi-continuous, left max ring.** -/
theorem false_of_shift (h109 : P_109.left R) (h148 : P_148.left R) {e : R}
    (he : IsIdempotentElem e) (hat : IsAtom (Ideal.span {e})) {P : ℕ → Ideal R}
    (hP : iSupIndep P) (θ : ∀ n, Ideal.span {e} ≃ₗ[R] P n) : False := by
  classical
  have hQC := QuasiContIC.isQC_of_P_109 h109
  set X : Ideal R := ⨆ n, P n with hX
  have hPX : ∀ n, P n ≤ X := fun n => le_iSup P n
  obtain ⟨B, hB, hXB⟩ := hQC.c1 X
  obtain ⟨p, hp, rfl⟩ := (P7.isCompl_iff_eq_span B).mp hB
  have hXp : X ≤ Ideal.span {p} := hXB.le
  have hpfix : ∀ y ∈ Ideal.span {p}, y * p = y := fun y hy =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp hy
  let M := ↥(Ideal.span {p})
  have he0 : e ≠ 0 := fun h => hat.1 (by rw [h, Ideal.span_singleton_eq_bot])
  have := FiniteLocalRing.corner_nontrivial he he0
  let _ : DivisionRing he.Corner :=
    DivisionRing.ofIsUnitOrEqZero (VRingDual.isUnit_or_eq_zero he hat)
  let W := ↥(Corner.sub he M)
  have heM : e ∈ Ideal.span {e} := Ideal.mem_span_singleton_self e
  -- step 2: `W ⊆ X`
  have hWX : ∀ m : R, m ∈ Ideal.span {p} → e * m = m → m ∈ X := by
    intro m hm hem
    by_cases hm0 : m = 0
    · rw [hm0]; exact zero_mem X
    have hL : Ideal.span {m} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have hLat : IsAtom (Ideal.span {m}) := by
      rw [← hem] at hL ⊢
      exact isAtom_span_mul hat hL
    have hLp : Ideal.span {m} ≤ Ideal.span {p} := (Ideal.span_singleton_le_iff_mem _).mpr hm
    have hne : X ⊓ Ideal.span {m} ≠ ⊥ := hXB.2 _ hLp hL
    rcases hLat.le_iff.mp (inf_le_right : X ⊓ Ideal.span {m} ≤ _) with h | h
    · exact absurd h hne
    · exact (h ▸ inf_le_left : Ideal.span {m} ≤ X) (Ideal.mem_span_singleton_self m)
  have hWX' : ∀ w : W, ((w : M) : R) ∈ X := fun w =>
    hWX _ (w : M).property (congrArg Subtype.val w.property)
  -- the basis vectors `uₙ = θₙ(e)`
  have hθe : ∀ n (r : R), ((θ n ⟨r * e, Ideal.mul_mem_left _ r heM⟩ : P n) : R) =
      r * (θ n ⟨e, heM⟩ : R) := by
    intro n r
    have : (⟨r * e, Ideal.mul_mem_left _ r heM⟩ : Ideal.span {e}) = r • ⟨e, heM⟩ := rfl
    rw [this, map_smul]; rfl
  have huM : ∀ n, ((θ n ⟨e, heM⟩ : P n) : R) ∈ Ideal.span {p} := fun n =>
    hXp (hPX n (θ n ⟨e, heM⟩).property)
  let u : ℕ → W := fun n => ⟨⟨_, huM n⟩, by
    apply Subtype.ext
    change e * ((θ n ⟨e, heM⟩ : P n) : R) = _
    rw [← hθe, show (⟨e * e, _⟩ : Ideal.span {e}) = ⟨e, heM⟩ from Subtype.ext he.eq]⟩
  have hu : ∀ n, (((u n : W) : M) : R) = (θ n ⟨e, heM⟩ : R) := fun _ => rfl
  have hsmul : ∀ (δ : he.Corner) (w : W), (((δ • w : W) : M) : R) = δ.val * ((w : M) : R) :=
    fun _ _ => rfl
  have hδe : ∀ δ : he.Corner, δ.val * e = δ.val := fun δ =>
    ((Subsemigroup.mem_corner_iff he).1 δ.property).2
  have hδmem : ∀ δ : he.Corner, δ.val ∈ Ideal.span {e} := fun δ => by
    rw [← hδe δ]; exact Ideal.mul_mem_left _ _ heM
  have hδu : ∀ (δ : he.Corner) n, (((δ • u n : W) : M) : R) = (θ n ⟨δ.val, hδmem δ⟩ : R) := by
    intro δ n
    rw [hsmul, hu, ← hθe n δ.val]
    congr 2
    exact Subtype.ext (hδe δ)
  -- linear independence
  have hli : LinearIndependent he.Corner u := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hc' : ∑ j ∈ s, (((c j • u j : W) : M) : R) = 0 := by
      have h := congrArg ((Ideal.span {p}).subtype.toAddMonoidHom.comp
        (Corner.sub he M).subtype) hc
      simpa [map_sum] using h
    have h0 := eq_zero_of_sum_eq_zero hP s _ (fun j _ => by rw [hδu]; exact Subtype.prop _)
      hc' i hi
    rw [hδu] at h0
    have h1 : θ i ⟨(c i).val, hδmem (c i)⟩ = θ i 0 := by
      rw [map_zero]; exact Subtype.ext h0
    have h2 : ((⟨(c i).val, hδmem (c i)⟩ : Ideal.span {e}) : R) = ((0 : Ideal.span {e}) : R) :=
      congrArg Subtype.val ((θ i).injective h1)
    exact Subtype.ext h2
  -- spanning
  have hspan : ⊤ ≤ Submodule.span he.Corner (Set.range u) := by
    rintro w -
    have key : ∀ x ∈ X, ∃ w' : W, w' ∈ Submodule.span he.Corner (Set.range u) ∧
        ((w' : M) : R) = e * x := by
      intro x hx
      refine Submodule.iSup_induction P (motive := fun x => ∃ w' : W,
        w' ∈ Submodule.span he.Corner (Set.range u) ∧ ((w' : M) : R) = e * x) hx ?_ ?_ ?_
      · intro n x hx
        obtain ⟨y, hy⟩ := (θ n).surjective ⟨x, hx⟩
        rw [show x = (θ n y : R) from (congrArg Subtype.val hy).symm]
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.property
        let δ : he.Corner := ⟨e * r * e, (Subsemigroup.mem_corner_iff he).2
          ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩⟩
        refine ⟨δ • u n, Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
        have h2 : e * ((θ n y : P n) : R) = ((θ n (e • y) : P n) : R) := by
          rw [map_smul]; rfl
        rw [hδu, h2]
        congr 2
        apply Subtype.ext
        change e * r * e = e * (y : R)
        rw [← hr, mul_assoc]
      · exact ⟨0, zero_mem _, by simp⟩
      · rintro x y ⟨w₁, h₁, hw₁⟩ ⟨w₂, h₂, hw₂⟩
        exact ⟨w₁ + w₂, add_mem h₁ h₂, by
          change ((w₁ : M) : R) + ((w₂ : M) : R) = _
          rw [hw₁, hw₂, mul_add]⟩
    obtain ⟨w', hw', heq⟩ := key _ (hWX' w)
    have hew : e * ((w : M) : R) = ((w : M) : R) := congrArg Subtype.val w.property
    rw [hew] at heq
    have : w' = w := Subtype.ext (Subtype.ext heq)
    exact this ▸ hw'
  let b : Module.Basis ℕ he.Corner W := Module.Basis.mk hli hspan
  -- step 3: the restriction map is onto
  let Φ : Module.End R M →+* Module.End he.Corner W :=
    { toFun := Corner.subMap he
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hΦ : Function.Surjective Φ := by
    intro Θ
    have hΘX : ∀ n, (((Θ (u n) : W) : M) : R) ∈ X := fun n => hWX' _
    let gn : ∀ n, P n →ₗ[R] X := fun n =>
      { toFun := fun x => ⟨(((θ n).symm x : Ideal.span {e}) : R) * (((Θ (u n) : W) : M) : R),
          Ideal.mul_mem_left _ _ (hΘX n)⟩
        map_add' := fun x y => Subtype.ext (by
          change (((θ n).symm (x + y) : Ideal.span {e}) : R) * _ =
            (((θ n).symm x : Ideal.span {e}) : R) * _ + (((θ n).symm y : Ideal.span {e}) : R) * _
          rw [map_add, Submodule.coe_add, add_mul])
        map_smul' := fun r x => Subtype.ext (by
          change (((θ n).symm (r • x) : Ideal.span {e}) : R) * _ =
            r * ((((θ n).symm x : Ideal.span {e}) : R) * _)
          rw [map_smul, Submodule.coe_smul, smul_eq_mul, mul_assoc]) }
    let e1 : (Π₀ n, P n) ≃ₗ[R] X :=
      (LinearEquiv.ofInjective _ hP.dfinsupp_lsum_injective).trans
        (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum P).symm)
    have he1 : ∀ n (x : P n), (e1 (DFinsupp.single n x) : R) = x := by
      intro n x; simp [e1]
    let g : X →ₗ[R] X := (DFinsupp.lsum ℕ gn).comp e1.symm.toLinearMap
    obtain ⟨z, hz⟩ := QCShiftExtend.exists_mul_eq_of_iSupIndep hQC hP θ g
    let f : Module.End R M :=
      { toFun := fun m => ⟨(m : R) * z * p, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self p)⟩
        map_add' := fun x y => Subtype.ext (by
          change ((x : R) + (y : R)) * z * p = (x : R) * z * p + (y : R) * z * p
          rw [add_mul, add_mul])
        map_smul' := fun r x => Subtype.ext (by
          change (r * (x : R)) * z * p = r * ((x : R) * z * p)
          simp only [mul_assoc]) }
    refine ⟨f, b.ext fun n => ?_⟩
    rw [Module.Basis.mk_apply]
    apply Subtype.ext; apply Subtype.ext
    change (((u n : W) : M) : R) * z * p = (((Θ (u n) : W) : M) : R)
    have hxn : (((u n : W) : M) : R) ∈ X := hWX' (u n)
    have hg : (g ⟨_, hxn⟩ : R) = (((Θ (u n) : W) : M) : R) := by
      have hsym : e1.symm ⟨_, hxn⟩ = DFinsupp.single n (θ n ⟨e, heM⟩) := by
        rw [LinearEquiv.symm_apply_eq]
        exact Subtype.ext (he1 n _).symm
      change ((DFinsupp.lsum ℕ gn) (e1.symm ⟨_, hxn⟩) : R) = _
      rw [hsym, DFinsupp.lsum_single]
      change (((θ n).symm (θ n ⟨e, heM⟩) : Ideal.span {e}) : R) * _ = _
      rw [LinearEquiv.symm_apply_apply]
      exact congrArg Subtype.val (Corner.sub_smul_self he (Θ (u n)))
    rw [hz ⟨_, hxn⟩, hg]
    exact hpfix _ (Θ (u n) : M).property
  -- step 4: transfer left max
  have hc : P_148.left hp.Corner := MP_7_P_148 hp h148
  have hE : P_148.right (Module.End R M) := P_148.well_defined (Corner.equivEndOp hp) hc
  have hW : P_148.right (Module.End he.Corner W) :=
    MarkovMaxPI.P_148_right_of_surjective Φ hΦ hE
  have hF : P_148.right (Module.End he.Corner (ℕ →₀ he.Corner)) :=
    P_148.well_defined (RingEquiv.op (LinearEquiv.conjRingEquiv b.repr)) hW
  exact EndSkewNotMax.not_P_148_right_end_finsupp he.Corner hF

end T_102529

variable {R : Type u} [Ring R]

/-- **T_102529**: a semiprime, left quasi-continuous, left max ring is right simple-injective. -/
@[dart_ring_theorem]
theorem T_102529 : P_11 R ∧ P_109.left R ∧ P_148.left R → P_107.right R :=
  fun ⟨h11, h109, h148⟩ => T_102528.core_of_not_shift h11 fun _ he hat _ hP _ θ =>
    T_102529.false_of_shift h109 h148 he hat hP θ

/-- Mirror of `T_102529`: semiprime, right quasi-continuous, right max ⟹ left simple-injective. -/
theorem T_102529_right : P_11 R ∧ P_109.right R ∧ P_148.right R → P_107.left R :=
  fun ⟨h11, h109, h148⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_102529 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h109, h148⟩)

end DartLean
