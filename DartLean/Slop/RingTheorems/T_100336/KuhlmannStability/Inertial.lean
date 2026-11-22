module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Residual
public import Mathlib.GroupTheory.IndexNormal
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Extensions
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar

@[expose] public section

/-!
# Inertially generated fields

* `IsRankOneComplete.of_ringEquiv` — transport of completeness along field isomorphisms.
* `IsInertiallyGenerated.of_isUnramifiedOver` — a finite unramified extension of an inertially
  generated field is inertially generated (same generator `x`; étale composition).
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Transport

variable {F₁ F₂ : Type*} [Field F₁] [Field F₂]

/-- Transport of `RankOneData` along a field isomorphism matching the valuation subrings. -/
theorem RankOneData.of_ringEquiv {O₁ : ValuationSubring F₁} {O₂ : ValuationSubring F₂} {ϖ : F₁}
    (D : RankOneData O₁ ϖ) (e : F₁ ≃+* F₂) (he : ∀ z, e z ∈ O₂ ↔ z ∈ O₁) :
    RankOneData O₂ (e ϖ) := by
  have he' : ∀ w, w ∈ O₂ ↔ e.symm w ∈ O₁ := fun w => by rw [← he, e.apply_symm_apply]
  refine ⟨(map_ne_zero e).2 D.ne_zero, (he _).2 D.mem, fun h => D.inv_notMem ?_, ?_, ?_, ?_⟩
  · rw [← he, map_inv₀]; exact h
  · have := D.dim
    let e₀ : O₁ ≃+* O₂ :=
      { toFun := fun z => ⟨e z, (he z).2 z.property⟩
        invFun := fun w => ⟨e.symm w, (he' w).1 w.property⟩
        left_inv := fun z => Subtype.ext (e.symm_apply_apply z)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply w)
        map_mul' := fun a b => Subtype.ext (map_mul e _ _)
        map_add' := fun a b => Subtype.ext (map_add e _ _) }
    rw [Ring.krullDimLE_iff, ← ringKrullDim_eq_of_ringEquiv e₀, ← Ring.krullDimLE_iff]
    exact this
  · intro r hr hn
    have : e.symm r = 0 := D.hausdorff _ ((he' r).1 hr) fun n => by
      obtain ⟨s, hs, hs'⟩ := hn n
      exact ⟨e.symm s, (he' s).1 hs, by rw [hs', map_mul, map_pow, e.symm_apply_apply]⟩
    simpa using congrArg e this
  · intro f hf hc
    obtain ⟨l, hl, hl'⟩ := D.precomplete (fun n => e.symm (f n)) (fun n => (he' _).1 (hf n))
      fun m n hmn => by
        obtain ⟨s, hs, hs'⟩ := hc m n hmn
        exact ⟨e.symm s, (he' s).1 hs, by rw [← map_sub, hs', map_mul, map_pow,
          e.symm_apply_apply]⟩
    refine ⟨e l, (he l).2 hl, fun n => ?_⟩
    obtain ⟨s, hs, hs'⟩ := hl' n
    refine ⟨e s, (he s).2 hs, ?_⟩
    have := congrArg e hs'
    rwa [map_sub, map_mul, map_pow, e.apply_symm_apply] at this

/-- Transport of `IsRankOneComplete` along a field isomorphism matching the valuation subrings. -/
theorem IsRankOneComplete.of_ringEquiv {O₁ : ValuationSubring F₁} {O₂ : ValuationSubring F₂}
    (h : IsRankOneComplete O₁) (e : F₁ ≃+* F₂) (he : ∀ z, e z ∈ O₂ ↔ z ∈ O₁) :
    IsRankOneComplete O₂ := by
  obtain ⟨ϖ, D⟩ := exists_rankOneData h
  exact (D.of_ringEquiv e he).isRankOneComplete

end Transport

section Unramified

variable {K X : Type u} [Field K] [Field X] [Algebra K X] {O : ValuationSubring X}

/-- **Unramified extensions of inertially generated fields are inertially generated** (same
generator `x`, `N₀` transported; integral closures compose and étale is transitive). -/
theorem IsInertiallyGenerated.of_isUnramifiedOver [IsAlgClosed K]
    (hX : IsInertiallyGenerated K X O) (T : Type u) [Field T] [Algebra X T] [Algebra K T]
    [IsScalarTower K X T] [FiniteDimensional X T] (hT : IsUnramifiedOver O T)
    (W : ValuationSubring T) (hW : W.comap (algebraMap X T) = O) :
    IsInertiallyGenerated K T W := by
  classical
  refine ⟨hX.gauss.of_isUnramifiedOver T hT W hW, ?_⟩
  obtain ⟨x, N₀, hxN₀, hx, hdense, hc, hfin, hunr⟩ := hX.gen
  have hdiv := hX.gauss.hasDivisibleValueGroup
  set φ := IsScalarTower.toAlgHom K X T
  set N₀' := N₀.map φ
  let e : N₀ ≃ₐ[K] N₀' := N₀.equivMap φ
  have he : ∀ z : N₀, ((e z : N₀') : T) = algebraMap X T z := fun z => rfl
  set R := O.comap (algebraMap N₀ X)
  set R' := W.comap (algebraMap N₀' T)
  have heR : ∀ z : N₀, e z ∈ R' ↔ z ∈ R := by
    intro z
    change ((e z : N₀') : T) ∈ W ↔ (z : X) ∈ O
    rw [he, ← hW]; rfl
  refine ⟨φ x, N₀', ⟨x, hxN₀, rfl⟩, hx.of_comap hW, ?_, hc.of_ringEquiv e.toRingEquiv heR, ?_, ?_⟩
  · -- density
    rintro _ ⟨z₀, hz₀, rfl⟩ ε hε
    obtain ⟨c, hc0, h1, h2⟩ := exists_eq_mul_unit_of_divisible O hdiv T W hW ε hε
    obtain ⟨w₀, hw₀, hw₀'⟩ := hdense z₀ hz₀ c hc0
    have hmem : φ w₀ ∈ IntermediateField.adjoin K {φ x} := by
      have : φ w₀ ∈ (IntermediateField.adjoin K {x}).map φ := ⟨w₀, hw₀, rfl⟩
      rwa [IntermediateField.adjoin_map, Set.image_singleton] at this
    refine ⟨φ w₀, hmem, ?_⟩
    have hc0' : algebraMap X T c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have : (φ z₀ - φ w₀) / ε = algebraMap X T ((z₀ - w₀) / c) * (algebraMap X T c / ε) := by
      rw [map_div₀, map_sub]
      change (algebraMap X T z₀ - algebraMap X T w₀) / ε = _
      field_simp
    change (φ z₀ - φ w₀) / ε ∈ W
    rw [this]
    exact W.mul_mem _ _ ((algebraMap_mem_iff W hW).2 hw₀') h2
  · -- finiteness
    let : Algebra N₀ N₀' := e.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower N₀ N₀' T := IsScalarTower.of_algebraMap_eq fun z => rfl
    have : FiniteDimensional N₀ T := Module.Finite.trans X T
    exact Module.Finite.of_restrictScalars_finite N₀ N₀' T
  · -- unramifiedness: compose the étale algebras
    obtain ⟨ϖ, DR⟩ := exists_rankOneData hc
    let : Algebra R X := ((algebraMap N₀ X).comp (algebraMap R N₀)).toAlgebra
    have : IsScalarTower R N₀ X := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨hfinX, hetX⟩ := hunr
    let : Algebra O T := ((algebraMap X T).comp (algebraMap O X)).toAlgebra
    have : IsScalarTower O X T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨hfinT, hetT⟩ := hT
    -- `O` is the integral closure of `R` in `X`
    have hOiff : ∀ z : X, z ∈ O ↔ IsIntegral R z := fun z => DR.mem_iff_isIntegral R O rfl
    let : Algebra R O := (((algebraMap N₀ X).comp (algebraMap R N₀)).codRestrict O.toSubring
      fun r => r.property).toAlgebra
    have : IsScalarTower R O X := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let e₁ : integralClosure R X ≃ₐ[R] O :=
      { toFun := fun z => ⟨z, (hOiff z).2 z.property⟩
        invFun := fun w => ⟨w, (hOiff w).1 w.property⟩
        left_inv := fun z => rfl
        right_inv := fun w => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have : Algebra.Etale R O := Algebra.Etale.of_equiv e₁
    have : Module.Finite R O := Module.Finite.equiv e₁.toLinearEquiv
    have : Algebra.IsIntegral R O := isIntegral_of_mem_iff O hOiff
    -- the integral closure `S₂` of `O` in `T`
    set S₂ := integralClosure O T
    let : Algebra R S₂ := ((algebraMap O S₂).comp (algebraMap R O)).toAlgebra
    have : IsScalarTower R O S₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.Etale R S₂ := Algebra.Etale.comp R O S₂
    have : Module.Finite R S₂ := Module.Finite.trans O S₂
    -- `R ≅ R'`
    let e₀ : R ≃+* R' :=
      { toFun := fun r => ⟨e r, (heR r).2 r.property⟩
        invFun := fun r' => ⟨e.symm r', (heR _).1 (by rw [e.apply_symm_apply]; exact r'.property)⟩
        left_inv := fun r => Subtype.ext (e.symm_apply_apply r)
        right_inv := fun r' => Subtype.ext (e.apply_symm_apply r')
        map_mul' := fun a b => Subtype.ext (map_mul e _ _)
        map_add' := fun a b => Subtype.ext (map_add e _ _) }
    let : Algebra R R' := e₀.toRingHom.toAlgebra
    let : Algebra R' T := ((algebraMap N₀' T).comp (algebraMap R' N₀')).toAlgebra
    let : Algebra R T := ((algebraMap X T).comp (algebraMap R X)).toAlgebra
    have : IsScalarTower R R' T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower R O T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hR'int : Algebra.IsIntegral R R' := ⟨fun r' => by
      obtain ⟨r, rfl⟩ := e₀.surjective r'
      exact isIntegral_algebraMap⟩
    have hint : ∀ t : T, IsIntegral O t ↔ IsIntegral R' t := by
      intro t
      constructor
      · intro h
        exact (isIntegral_trans (R := R) (A := O) t h).tower_top
      · intro h
        exact (isIntegral_trans (R := R) (A := R') t h).tower_top
    set A' := integralClosure R' T
    let : Algebra R A' := ((algebraMap R' A').comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let e₂ : S₂ ≃ₐ[R] A' :=
      { toFun := fun z => ⟨z, (hint z).1 z.property⟩
        invFun := fun w => ⟨w, (hint w).2 w.property⟩
        left_inv := fun z => rfl
        right_inv := fun w => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have : Algebra.Etale R A' := Algebra.Etale.of_equiv e₂
    have : Module.Finite R A' := Module.Finite.equiv e₂.toLinearEquiv
    let e₃ : R ≃ₐ[R] R' := AlgEquiv.ofRingEquiv (f := e₀) fun _ => rfl
    have : Algebra.Etale R R' := Algebra.Etale.of_equiv e₃
    exact ⟨Module.Finite.of_restrictScalars_finite R R' A',
      Algebra.Etale.of_restrictScalars R R' A'⟩

end Unramified

section Helpers

/-- In a finite `p`-group, a proper subgroup lies in a normal subgroup of index `p`. -/
theorem IsPGroup.exists_normal_index_eq {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ H₁ : Subgroup G, H ≤ H₁ ∧ H₁.Normal ∧ H₁.index = p := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (hG.to_subgroup H)
  have hidx : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.1 h)
  have hmn : m < n := by
    have h1 := H.card_mul_index
    rw [hm, hn] at h1
    by_contra hle
    push Not at hle
    have hidx0 : H.index ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; exact (pow_pos hp.out.pos n).ne' h1.symm
    have : p ^ n ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hle
    have h2 : p ^ m * H.index ≥ p ^ m * 2 := Nat.mul_le_mul_left _ (by omega)
    have : p ^ m * 2 > p ^ m := by have := pow_pos hp.out.pos m; omega
    omega
  obtain ⟨H₁, hcard, hle, -⟩ := Sylow.exists_subgroup_card_pow_prime_le_le hp.out (n := n - 1)
    (H := H) (L := ⊤) (by rw [hm]; exact pow_dvd_pow p (by omega))
    (by rw [Subgroup.card_top, hn]; exact pow_dvd_pow p (Nat.sub_le n 1)) le_top
  have hidx₁ : H₁.index = p := by
    have h1 := H₁.card_mul_index
    rw [hcard, hn] at h1
    have : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [this] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h1
  refine ⟨H₁, hle, Subgroup.normal_of_index_eq_minFac_card ?_, hidx₁⟩
  rw [hidx₁, hn, Nat.Prime.pow_minFac hp.out (by omega)]

variable {X E : Type*} [Field X] [Field E] [Algebra X E] {O : ValuationSubring X}

/-- The residue characteristic is unchanged in extensions. -/
theorem charP_residueField_of_comap {W : ValuationSubring E} (hW : W.comap (algebraMap X E) = O)
    (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField O) p] : CharP (ResidueField W) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : residue O (p : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  rw [residue_eq_zero_iff, O.valuation_lt_one_iff] at h0
  have : residue W (p : W) = 0 := by
    rw [residue_eq_zero_iff, W.valuation_lt_one_iff]
    have e : ((p : W) : E) = algebraMap X E (p : X) := by simp
    rw [e, ← comap_valuation_lt_one_iff, hW]
    simpa using h0
  rwa [map_natCast] at this

/-- A field with residue characteristic `p` has characteristic `p` or `0`. -/
theorem charP_or_charZero_of_residueField (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField O) p] :
    CharP X p ∨ CharZero X := by
  rcases CharP.char_is_prime_or_zero X (ringChar X) with hq | hq
  · left
    have : CharP X (ringChar X) := ringChar.charP X
    have h' : ((ringChar X : ℕ) : O) = 0 := Subtype.ext (by simp)
    have hq0 : ((ringChar X : ℕ) : ResidueField O) = 0 := by
      rw [← map_natCast (residue O), h', map_zero]
    rw [CharP.cast_eq_zero_iff (ResidueField O) p] at hq0
    have := (Nat.prime_dvd_prime_iff_eq hp.out hq).1 hq0
    rw [this]
    exact ringChar.charP X
  · right
    have := ringChar.charP X
    rw [hq] at this
    exact (CharP.charP_zero_iff_charZero X).1 this

end Helpers

section DegreeP

variable {K X : Type u} [Field K] [Field X] [Algebra K X] {O : ValuationSubring X}

/-- **Galois extensions of degree `p = char κ` of inertially generated fields are defectless**
(`isDefectless_of_isGalois_of_charP` in characteristic `p`, `isDefectless_of_isGalois_of_charZero`
in
characteristic `0`). -/
theorem IsInertiallyGenerated.isDefectless_of_isGalois [IsAlgClosed K]
    (hX : IsInertiallyGenerated K X O) (p : ℕ) [hp : Fact p.Prime]
    (hpO : ringExpChar (ResidueField O) = p) (E : Type u) [Field E] [Algebra X E] [IsGalois X E]
    (hE : Module.finrank X E = p) : IsDefectless O E := by
  have : ExpChar (ResidueField O) p := ringExpChar.of_eq hpO
  have : CharP (ResidueField O) p := (expChar_prime_iff (ResidueField O) hp.out).1 this
  rcases charP_or_charZero_of_residueField (O := O) p with h | h
  · exact isDefectless_of_isGalois_of_charP K O p hX E hE
  · exact isDefectless_of_isGalois_of_charZero K O p hX E hE

end DegreeP

section Immediate

variable {K X : Type u} [Field K] [Field X] [Algebra K X] {O : ValuationSubring X}

/-- Separable finite extensions embed into a finite Galois extension. -/
theorem exists_isGalois_algHom (E : Type u) [Field E] [Algebra X E] [FiniteDimensional X E]
    [Algebra.IsSeparable X E] :
    ∃ M : IntermediateField X (AlgebraicClosure E), FiniteDimensional X M ∧ IsGalois X M ∧
      Nonempty (E →ₐ[X] M) := by
  set Ω := AlgebraicClosure E
  have : IsAlgClosure X Ω := ⟨AlgebraicClosure.isAlgClosed E, Algebra.IsAlgebraic.trans X E Ω⟩
  have : Normal X Ω := IsAlgClosure.normal X Ω
  set M := IntermediateField.normalClosure X E Ω
  have hsep : Algebra.IsSeparable X M := by
    rw [show M = ⨆ f : E →ₐ[X] Ω, f.fieldRange from normalClosure_def X E Ω]
    have : ∀ f : E →ₐ[X] Ω, Algebra.IsSeparable X f.fieldRange := by
      intro f
      refine ⟨fun y => ?_⟩
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.property
      have h1 : minpoly X y = minpoly X (y : Ω) :=
        (minpoly.algHom_eq f.fieldRange.val Subtype.val_injective y).symm
      have h2 : minpoly X (f x) = minpoly X x := minpoly.algHom_eq f f.injective x
      change (minpoly X y).Separable
      rw [h1, ← hx, h2]
      exact Algebra.IsSeparable.isSeparable X x
    infer_instance
  refine ⟨M, normalClosure.is_finiteDimensional X E Ω, isGalois_iff.2 ⟨hsep, inferInstance⟩, ⟨?_⟩⟩
  exact
    { toFun := fun x => ⟨algebraMap E Ω x,
        AlgHom.fieldRange_le_normalClosure (IsScalarTower.toAlgHom X E Ω) ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (IsScalarTower.algebraMap_apply X E Ω r).symm }

/-- **Kuhlmann 2010, proof of Lemma 5.5 (first part).**  An inertially generated field has no
proper immediate finite extension.  (Reduce to a minimal extension `E/X`; if it is purely
inseparable of degree `p` it is defectless by `isDefectless_of_isPurelyInseparable_of_charP`; if it
is separable, let `T` be the inertia
field of its Galois hull `M`: `E·T/T` is immediate (`exists_sub_lt_one_of_mem_sup`), so a
degree-`p` Galois subextension `T₁/T` of `E·T/T` would be immediate, while it is defectless by
the degree-`p` normal forms — contradicting `finrank_eq_one_of_residually_trivial`.) -/
theorem IsInertiallyGenerated.finrank_eq_one_of_immediate [IsAlgClosed K]
    (hX : IsInertiallyGenerated K X O) (E : Type u) [Field E] [Algebra X E] [FiniteDimensional X E]
    (W : ValuationSubring E) (hW : W.comap (algebraMap X E) = O)
    (himm : ∀ w ∈ W, ∃ a ∈ O, W.valuation (w - algebraMap X E a) < 1) :
    Module.finrank X E = 1 := by
  classical
  have hO := hX.gauss.complete
  have hdiv := hX.gauss.hasDivisibleValueGroup
  suffices h : ∀ n : ℕ, ∀ (E : Type u) [Field E] [Algebra X E] [FiniteDimensional X E]
      (W : ValuationSubring E), W.comap (algebraMap X E) = O →
      (∀ w ∈ W, ∃ a ∈ O, W.valuation (w - algebraMap X E a) < 1) →
      Module.finrank X E = n → Module.finrank X E = 1 from h _ E W hW himm rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ W hW himm hn
  by_contra hne
  have hR : ¬ IsDefectless O E := fun hdef =>
    hne (finrank_eq_one_of_residually_trivial hO hdiv W hW hdef himm)
  -- `E/X` has no proper intermediate fields
  have hmin : ∀ F : IntermediateField X E, F = ⊥ ∨ F = ⊤ := by
    intro F
    by_contra hF
    push Not at hF
    obtain ⟨hFb, hFt⟩ := hF
    have hlt : Module.finrank X F < n := by
      rw [← hn, ← Module.finrank_mul_finrank X F E]
      have h1 : Module.finrank F E ≠ 1 := fun h =>
        hFt (IntermediateField.finrank_eq_one_iff_eq_top.1 h)
      have h2 : 0 < Module.finrank F E := Module.finrank_pos
      have h3 : 0 < Module.finrank X F := Module.finrank_pos
      exact lt_mul_of_one_lt_right h3 (by omega)
    refine hFb (IntermediateField.finrank_eq_one_iff.1 (ih _ hlt F (W.comap (algebraMap F E)) hW
      (fun w hw => ?_) rfl))
    obtain ⟨a, haO, ha⟩ := himm (w : E) hw
    refine ⟨a, haO, ?_⟩
    rw [comap_valuation_lt_one_iff]
    simpa using ha
  by_cases hsep : Algebra.IsSeparable X E
  · -- separable case: the inertia field of the Galois hull
    obtain ⟨M, hMfin, hMgal, ⟨ι⟩⟩ := exists_isGalois_algHom (X := X) E
    have := hMfin
    have := hMgal
    set Ω := AlgebraicClosure E
    let : Algebra K Ω := ((algebraMap X Ω).comp (algebraMap K X)).toAlgebra
    have : IsScalarTower K X Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨WM, hWM, -, -⟩ := exists_unique_extension O hO M
    obtain ⟨W₀, -, -, huniq⟩ := exists_unique_extension O hO E
    have hWι : WM.comap (ι : E →+* M) = W := by
      rw [huniq W hW]
      refine huniq _ ?_
      change WM.comap ((ι : E →+* M).comp (algebraMap X E)) = O
      rw [show (ι : E →+* M).comp (algebraMap X E) = algebraMap X M from
        RingHom.ext fun r => ι.commutes r]
      exact hWM
    set E'' := ι.fieldRange
    have hE''imm : ∀ w ∈ WM, w ∈ E'' → ∃ a ∈ O, WM.valuation (w - algebraMap X M a) < 1 := by
      intro w hw hwE
      obtain ⟨e, rfl⟩ := AlgHom.mem_fieldRange.1 hwE
      have he : e ∈ W := by rw [← hWι]; exact hw
      obtain ⟨a, haO, ha⟩ := himm e he
      refine ⟨a, haO, ?_⟩
      rw [← hWι, comap_valuation_lt_one_iff] at ha
      simpa [map_sub] using ha
    -- the inertia field
    obtain ⟨T, hTunr, hTp⟩ := exists_inertiaField O hO hdiv M
    set WT := WM.comap (algebraMap T M)
    have hWT : WT.comap (algebraMap X T) = O := hWM
    have hTig : IsInertiallyGenerated K T WT := hX.of_isUnramifiedOver T hTunr WT hWT
    have hTdef : IsDefectless O T := hTunr.1
    by_cases hET : E'' ≤ T
    · apply hR
      refine isDefectless_of_algHom O (E' := T) ?_ hTdef
      exact
        { toFun := fun x => ⟨ι x, hET (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)⟩
          map_one' := Subtype.ext (map_one ι)
          map_mul' := fun _ _ => Subtype.ext (map_mul ι _ _)
          map_zero' := Subtype.ext (map_zero ι)
          map_add' := fun _ _ => Subtype.ext (map_add ι _ _)
          commutes' := fun r => Subtype.ext (ι.commutes r) }
    set L := E'' ⊔ T
    set L' := IntermediateField.extendScalars (le_sup_right : T ≤ L)
    have hL'ne : L' ≠ ⊥ := by
      intro h
      apply hET
      intro z hz
      have hzL : z ∈ L' := (IntermediateField.mem_extendScalars _).2 (le_sup_left (b := T) hz)
      rw [h, IntermediateField.mem_bot] at hzL
      obtain ⟨t, ht⟩ := hzL
      rw [← ht]; exact t.property
    set H := L'.fixingSubgroup
    have hH : H ≠ ⊤ := by
      intro h
      apply hL'ne
      rw [← IsGalois.fixedField_fixingSubgroup L', show L'.fixingSubgroup = ⊤ from h,
        IsGalois.fixedField_top]
    set p := ringExpChar (ResidueField O)
    have hexp : ExpChar (ResidueField O) p := ringExpChar.of_eq rfl
    have hpp : p.Prime := by
      rcases expChar_is_prime_or_one (ResidueField O) p with h | h
      · exact h
      · exfalso
        apply hH
        rw [eq_top_iff]
        intro g _
        obtain ⟨k, hk⟩ := hTp g
        rw [h, one_pow, pow_one] at hk
        rw [hk]; exact H.one_mem
    have : Fact p.Prime := ⟨hpp⟩
    have : CharP (ResidueField O) p := (expChar_prime_iff _ hpp).1 hexp
    obtain ⟨H₁, hHH₁, hH₁n, hH₁i⟩ := IsPGroup.exists_normal_index_eq hTp H hH
    set T₁ := IntermediateField.fixedField H₁
    have hT₁L : T₁ ≤ L' := by
      rw [← IsGalois.fixedField_fixingSubgroup L']
      exact IntermediateField.fixedField_le hHH₁
    have hfinT₁ : Module.finrank T T₁ = p := by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index,
        IntermediateField.fixingSubgroup_fixedField, hH₁i]
    have : IsGalois T T₁ := IsGalois.of_fixedField_normal_subgroup H₁
    set WT₁ := WM.comap (algebraMap T₁ M)
    have hWT₁ : WT₁.comap (algebraMap T T₁) = WT := rfl
    have hpT : ringExpChar (ResidueField WT) = p := by
      have : CharP (ResidueField WT) p := charP_residueField_of_comap hWT p
      exact ringExpChar.eq _ p
    have hT₁def := hTig.isDefectless_of_isGalois p hpT T₁ hfinT₁
    have htriv : ∀ w ∈ WT₁, ∃ a ∈ WT, WT₁.valuation (w - algebraMap T T₁ a) < 1 := by
      intro w hw
      have hwL : (w : M) ∈ L := (IntermediateField.mem_extendScalars _).1 (hT₁L w.property)
      obtain ⟨a, haW, haT, ha⟩ :=
        exists_sub_lt_one_of_mem_sup hO hdiv WM hWM E'' T hTdef hE''imm (w : M) hw hwL
      refine ⟨⟨a, haT⟩, haW, ?_⟩
      rw [comap_valuation_lt_one_iff]
      simpa using ha
    have := finrank_eq_one_of_residually_trivial hTig.gauss.complete
      hTig.gauss.hasDivisibleValueGroup WT₁ hWT₁ hT₁def htriv
    rw [hfinT₁] at this
    exact hpp.one_lt.ne' this
  · -- purely inseparable case
    have hpi : IsPurelyInseparable X E := by
      rcases hmin (separableClosure X E) with h | h
      · exact separableClosure.eq_bot_iff.1 h
      · exact absurd ((separableClosure.eq_top_iff X E).1 h) hsep
    set p := ringExpChar X
    have hexp : ExpChar X p := ringExpChar.of_eq rfl
    have hp1 : p ≠ 1 := by
      intro h1
      rw [h1] at hexp
      have : CharZero X := (expChar_one_iff X).1 hexp
      exact hsep Algebra.IsAlgebraic.isSeparable_of_perfectField
    have hpp : p.Prime := (expChar_is_prime_or_one X p).resolve_right hp1
    have : Fact p.Prime := ⟨hpp⟩
    have : CharP X p := (expChar_prime_iff X hpp).1 hexp
    have : CharP E p := charP_of_injective_algebraMap (algebraMap X E).injective p
    obtain ⟨z, hz⟩ : ∃ z : E, z ∉ Set.range (algebraMap X E) := by
      by_contra h
      push Not at h
      apply hne
      have : (⊥ : IntermediateField X E) = ⊤ := eq_top_iff.2 fun z _ => by
        obtain ⟨c, hc⟩ := h z
        rw [← hc]; exact IntermediateField.algebraMap_mem _ c
      exact IntermediateField.bot_eq_top_iff_finrank_eq_one.1 this
    have hex : ∃ k, z ^ p ^ k ∈ Set.range (algebraMap X E) := by
      obtain ⟨k, hk⟩ := IsPurelyInseparable.pow_mem X p z
      exact ⟨k, hk⟩
    have hk₀ := Nat.find_spec hex
    have hk₀0 : Nat.find hex ≠ 0 := by
      intro h; rw [h, pow_zero, pow_one] at hk₀; exact hz hk₀
    set β := z ^ p ^ (Nat.find hex - 1) with hβdef
    have hβ : β ∉ Set.range (algebraMap X E) := Nat.find_min hex (by omega)
    obtain ⟨b, hb⟩ : ∃ b, algebraMap X E b = β ^ p := by
      have : β ^ p = z ^ p ^ Nat.find hex := by
        rw [hβdef, ← pow_mul, ← pow_succ]; congr 2; omega
      rw [this]; exact hk₀
    have hβnp : ∀ c : X, c ^ p ≠ b := by
      intro c hc
      apply hβ
      refine ⟨c, ?_⟩
      have : (β - algebraMap X E c) ^ p = 0 := by
        rw [sub_pow_char, ← hb, ← map_pow, hc, sub_self]
      exact (sub_eq_zero.1 (pow_eq_zero_iff hpp.ne_zero |>.1 this)).symm
    have hβroot : aeval β (Polynomial.X ^ p - Polynomial.C b) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [hb, sub_self]
    have hβint : IsIntegral X β := ⟨_, monic_X_pow_sub_C _ hpp.ne_zero, by
      rw [← aeval_def]; exact hβroot⟩
    have hgen : IntermediateField.adjoin X {β} = ⊤ := by
      rcases hmin (IntermediateField.adjoin X {β}) with h | h
      · exfalso
        rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
        exact hβ h
      · exact h
    have hfin : Module.finrank X E = p := by
      rw [← IntermediateField.finrank_top', ← hgen, IntermediateField.adjoin.finrank hβint,
        ← minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hpp hβnp) hβroot
          (monic_X_pow_sub_C _ hpp.ne_zero), natDegree_X_pow_sub_C]
    exact hR (isDefectless_of_isPurelyInseparable_of_charP K O p hX E hfin)

end Immediate

end DartLean
