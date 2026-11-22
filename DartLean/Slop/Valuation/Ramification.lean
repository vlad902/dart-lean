module

public import DartLean.Slop.Valuation.RankOneComplete
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.LocalRing.Etale
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

@[expose] public section

/-!
# Ramification over a complete rank-one field with divisible value group

Monogenic unramified extensions (helpers), then the inertia field `exists_inertiaField` and the
invariance of defectlessness under unramified base change `isDefectless_iff_sup`.
References: O. Endler, *Valuation Theory*, Universitext, Springer (1972), §19–20; F.-V. Kuhlmann,
*Valuation Theory* (book draft), ch. 7.
-/

/-!
## Auxiliary lemmas (monogenic unramified extensions)

Generic facts used below.  `R` is a valuation subring of a field `K`,
`L/K` finite, `y ∈ L` integral over `R` whose minimal polynomial over `R` has separable reduction
modulo `𝔪_R`.

* `Ramification.isReduced_residue_tensor_adjoin` — `κ ⊗_R R[y]` is reduced.
* `Ramification.integralClosure_eq_adjoin` — if moreover `L = K(y)`, then the integral closure of
  `R` in `L` is `R[y]` (reduced-fibre criterion `integralClosure_le_of_isReduced`).
* `Ramification.etale_adjoin` — if `R[y]` is local, it is (standard) étale over `R`.
-/

universe u

namespace DartLean

namespace Ramification

open IsLocalRing Polynomial TensorProduct

section Generic

variable {K : Type u} [Field K] (R : ValuationSubring K) {L : Type u} [Field L] [Algebra K L]
  [Algebra R L] [IsScalarTower R K L]

/-- The generator `y` of `R[y]`, as an element of `R[y]`. -/
abbrev genAdjoin (y : L) : Algebra.adjoin R {y} := ⟨y, Algebra.subset_adjoin rfl⟩

omit [Algebra K L] [IsScalarTower R K L] in
theorem adjoin_genAdjoin_eq_top (y : L) : Algebra.adjoin R {genAdjoin R y} = ⊤ := by
  have : ({genAdjoin R y} : Set (Algebra.adjoin R {y})) = Subtype.val ⁻¹' {y} := by
    ext x; simp [Subtype.ext_iff]
  rw [this]; exact Algebra.adjoin_adjoin_coe_preimage

omit [Algebra K L] [IsScalarTower R K L] in
theorem minpoly_genAdjoin (y : L) : minpoly R (genAdjoin R y) = minpoly R y :=
  (minpoly.algHom_eq (Algebra.adjoin R {y}).val Subtype.val_injective _).symm

omit [Algebra K L] [IsScalarTower R K L] in
/-- **Reduced fibre of `R[y]`.** -/
theorem isReduced_residue_tensor_adjoin {y : L} (hy : IsIntegral R y)
    (hsep : ((minpoly R y).map (residue R)).Separable) :
    IsReduced (ResidueField R ⊗[R] Algebra.adjoin R {y}) := by
  classical
  set S := Algebra.adjoin R {y}
  set yS : S := genAdjoin R y
  set z : ResidueField R ⊗[R] S := 1 ⊗ₜ yS
  have hinc : ∀ f : R[X], (1 : ResidueField R) ⊗ₜ[R] aeval yS f =
      aeval z (f.map (residue R)) := by
    intro f
    rw [← ResidueField.algebraMap_eq, aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := R)
      (A := ResidueField R) (B := S)) yS f).symm
  have hgen : ∀ w : ResidueField R ⊗[R] S, ∃ r : (ResidueField R)[X], w = aeval z r := by
    intro w
    obtain ⟨s, rfl⟩ := exists_eq_one_tmul w
    have hs : s ∈ Algebra.adjoin R {yS} := by rw [adjoin_genAdjoin_eq_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨f, rfl⟩ := hs
    exact ⟨f.map (residue R), hinc f⟩
  have hroot : aeval z ((minpoly R y).map (residue R)) = 0 := by
    rw [← hinc, ← minpoly_genAdjoin, minpoly.aeval, TensorProduct.tmul_zero]
  have hmon : ((minpoly R y).map (residue R)).Monic := (minpoly.monic hy).map _
  have hzint : IsIntegral (ResidueField R) z := ⟨_, hmon, hroot⟩
  have hdvd : minpoly (ResidueField R) z ∣ (minpoly R y).map (residue R) :=
    minpoly.dvd _ _ hroot
  have hsq : Squarefree (minpoly (ResidueField R) z) := (hsep.of_dvd hdvd).squarefree
  refine ⟨fun w ⟨n, hn⟩ => ?_⟩
  obtain ⟨r, rfl⟩ := hgen w
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [pow_zero] at hn
    rw [← mul_one (aeval z r), hn, mul_zero]
  · rw [← map_pow] at hn
    have h1 : minpoly (ResidueField R) z ∣ r ^ n := minpoly.dvd _ _ hn
    rw [hsq.dvd_pow_iff_dvd hn0.ne'] at h1
    exact (minpoly.dvd_iff.1 h1)

theorem isTorsionFree_of_tower : Module.IsTorsionFree R L := by
  rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)

/-- `R[y]` is presented by the minimal polynomial of `y`. -/
noncomputable def isAdjoinRootMonic {y : L} (hy : IsIntegral R y) :
    IsAdjoinRootMonic (Algebra.adjoin R {y}) (minpoly R (genAdjoin R y)) :=
  have := isTorsionFree_of_tower (K := K) R (L := L)
  IsAdjoinRootMonic.mkOfAdjoinEqTop
    ((isIntegral_algHom_iff (Algebra.adjoin R {y}).val Subtype.val_injective).1 hy)
    (adjoin_genAdjoin_eq_top R y)

theorem free_adjoin {y : L} (hy : IsIntegral R y) :
    Module.Free R (Algebra.adjoin R {y}) :=
  Module.Free.of_basis (isAdjoinRootMonic R hy).basis

theorem finite_adjoin {y : L} (hy : IsIntegral R y) :
    Module.Finite R (Algebra.adjoin R {y}) :=
  Module.Finite.of_basis (isAdjoinRootMonic R hy).basis

theorem isAdjoinRootMonic_root {y : L} (hy : IsIntegral R y) :
    (isAdjoinRootMonic R hy).root = genAdjoin R y := by
  have := isTorsionFree_of_tower (K := K) R (L := L)
  exact IsAdjoinRoot.mkOfAdjoinEqTop_root
    ((isIntegral_algHom_iff (Algebra.adjoin R {y}).val (x := genAdjoin R y)
      Subtype.val_injective).1 hy)
    (adjoin_genAdjoin_eq_top R y)

/-- **`R[y]` is standard étale** when it is local and `y` has separable reduced minimal
polynomial (`f'(y)` is then a unit). -/
theorem etale_adjoin {y : L} (hy : IsIntegral R y)
    (hsep : ((minpoly R y).map (residue R)).Separable) [IsLocalRing (Algebra.adjoin R {y})] :
    Algebra.Etale R (Algebra.adjoin R {y}) := by
  classical
  have hr := isAdjoinRootMonic_root (K := K) R hy
  set S := Algebra.adjoin R {y}
  set yS : S := genAdjoin R y
  have := isTorsionFree_of_tower (K := K) R (L := L)
  have := finite_adjoin R hy
  let h := isAdjoinRootMonic R hy
  let p := minpoly R yS
  have hyS : IsIntegral R yS :=
    (isIntegral_algHom_iff (Algebra.adjoin R {y}).val Subtype.val_injective).1 hy
  have hp : p = minpoly R y := minpoly_genAdjoin R y
  have hroot : aeval (residue S yS) (p.map (residue R)) = 0 := by
    rw [← map_aeval_eq_aeval_map (ψ := residue S) (φ := residue R) rfl, minpoly.aeval, map_zero]
  have hunit : IsUnit (aeval yS (derivative p)) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_aeval_eq_aeval_map (ψ := residue S) (φ := residue R) rfl, ← derivative_map]
    exact (hp ▸ hsep).aeval_derivative_ne_zero hroot
  let P : StandardEtalePair R := ⟨p, minpoly.monic hyS, derivative p, ⟨1, 0, 1, by ring⟩⟩
  have hP : P.HasMap yS := ⟨minpoly.aeval R yS, hunit⟩
  have hX : aeval P.X p = 0 := P.hasMap_X.1
  let ψ : S →ₐ[R] P.Ring := h.liftHom P.X hX
  have hψ : ψ yS = P.X := by
    calc ψ yS = ψ h.root := by rw [hr]
      _ = P.X := h.liftHom_root hX
  have hright : ∀ s : S, P.lift yS hP (ψ s) = s := by
    intro s
    have hs : s ∈ Algebra.adjoin R {yS} := by rw [adjoin_genAdjoin_eq_top]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
    obtain ⟨g, rfl⟩ := hs
    change P.lift yS hP (ψ (aeval yS g)) = aeval yS g
    rw [← aeval_algHom_apply, hψ, ← aeval_algHom_apply, P.lift_X]
  have hleft : ∀ r : P.Ring, ψ (P.lift yS hP r) = r := by
    have : ψ.comp (P.lift yS hP) = AlgHom.id R P.Ring :=
      P.hom_ext (by simp only [AlgHom.comp_apply, P.lift_X, hψ, AlgHom.id_apply])
    intro r; exact congrArg (fun φ => φ r) this
  have : Algebra.IsStandardEtale R S :=
    ⟨⟨{ P := P, x := yS, hasMap := hP,
        lift_bijective := ⟨fun a b hab => by rw [← hleft a, hab, hleft b],
          fun s => ⟨ψ s, hright s⟩⟩ }⟩⟩
  infer_instance

variable [FiniteDimensional K L]

/-- **`R[y]` is the integral closure** when `L = K(y)` and `y` has separable reduced minimal
polynomial (reduced-fibre criterion `integralClosure_le_of_isReduced`). -/
theorem integralClosure_eq_adjoin {y : L} (hy : IsIntegral R y)
    (hsep : ((minpoly R y).map (residue R)).Separable)
    (hgen : IntermediateField.adjoin K {y} = ⊤) :
    integralClosure R L = Algebra.adjoin R {y} := by
  have := free_adjoin R hy
  have := finite_adjoin R hy
  have hrank : Module.finrank R (Algebra.adjoin R {y}) = Module.finrank K L := by
    rw [(isAdjoinRootMonic R hy).finrank, minpoly_genAdjoin]
    have hyK : IsIntegral K y := hy.tower_top
    rw [← IntermediateField.finrank_top', ← hgen, IntermediateField.adjoin.finrank hyK,
      minpoly.isIntegrallyClosed_eq_field_fractions' K hy, (minpoly.monic hy).natDegree_map]
  have hle := integralClosure_le_of_isReduced (O := R) (K := K) (Algebra.adjoin R {y}) hrank
    (isReduced_residue_tensor_adjoin R hy hsep)
  refine le_antisymm (fun x hx => hle hx) ?_
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hy)

theorem finite_integralClosure_of_separable {y : L} (hy : IsIntegral R y)
    (hsep : ((minpoly R y).map (residue R)).Separable)
    (hgen : IntermediateField.adjoin K {y} = ⊤) :
    Module.Finite R (integralClosure R L) := by
  rw [integralClosure_eq_adjoin R hy hsep hgen]
  exact finite_adjoin R hy

end Generic

section Complete

variable {N : Type u} [Field N] {O : ValuationSubring N} {ϖ : N}

/-- An element of an `R`-subalgebra of a field whose inverse is in the subalgebra is a unit. -/
theorem isUnit_of_inv_mem {R L : Type*} [CommRing R] [Field L] [Algebra R L] {S : Subalgebra R L}
    (a : S) (ha : (a : L) ≠ 0) (hinv : (a : L)⁻¹ ∈ S) : IsUnit a :=
  ⟨⟨a, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha), Subtype.ext (inv_mul_cancel₀ ha)⟩, rfl⟩

/-- Over a rank-one complete `O`, the integral closure in a finite extension is local (it is the
unique extension valuation ring). -/
theorem isLocalRing_integralClosure (D : RankOneData O ϖ) {L : Type u} [Field L] [Algebra N L]
    [FiniteDimensional N L] [Algebra O L] [IsScalarTower O N L] :
    IsLocalRing (integralClosure O L) := by
  obtain ⟨W, hW⟩ := D.exists_valuationSubring_comap_eq (E := L)
  have hmem : ∀ x : L, x ∈ W ↔ IsIntegral O x := fun x => D.mem_iff_isIntegral O W hW
  have key : ∀ a : integralClosure O L, ∀ ha : (a : L) ∈ W, IsUnit (⟨a, ha⟩ : W) → IsUnit a := by
    intro a ha hu
    refine isUnit_of_inv_mem a (fun h0 => hu.ne_zero (Subtype.ext h0)) ?_
    exact (hmem _).1 (inv_mem_of_isUnit W hu)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have ha : (a : L) ∈ W := (hmem _).2 a.property
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨a, ha⟩ : W) with h | h
  · exact Or.inl (key a ha h)
  · refine Or.inr (key (1 - a) (sub_mem W.one_mem ha) ?_)
    convert h using 1

/-- **Unramified extensions are monogenic** (Hensel–Nakayama, via Mathlib's
`IsLocalRing.exists_adjoin_eq_top`): if `T/N` is unramified then `T = N(y)` with `y` integral and
the reduction of its minimal polynomial over `O` separable. -/
theorem exists_gen_of_isUnramifiedOver (D : RankOneData O ϖ) {Ω : Type u} [Field Ω]
    [Algebra N Ω] [Algebra O Ω] [IsScalarTower O N Ω] (T : IntermediateField N Ω)
    [FiniteDimensional N T] (hT : IsUnramifiedOver O T) :
    ∃ y : Ω, IsIntegral O y ∧ ((minpoly O y).map (residue O)).Separable ∧
      IntermediateField.adjoin N {y} = T := by
  classical
  let : Algebra O T := ((algebraMap N T).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hfin, het⟩ := hT
  set S := integralClosure O T
  have : IsLocalRing S := isLocalRing_integralClosure D
  have : FaithfulSMul O S := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
    Subtype.val_injective ((algebraMap N T).injective (congrArg (fun x : S => (x : T)) h))
  obtain ⟨β, hβ⟩ := IsLocalRing.exists_adjoin_eq_top (R := O) (S := S)
  have hmin := IsLocalRing.minpoly_map_residue hβ
  have hsepβ : ((minpoly O β).map (residue O)).Separable := by
    rw [hmin]; exact Algebra.IsSeparable.isSeparable (ResidueField O) (residue S β)
  let f : S →ₐ[O] Ω := ((T.val.restrictScalars O)).comp S.val
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hmy : minpoly O (f β) = minpoly O β := minpoly.algHom_eq f hf β
  have hint : IsIntegral O (f β) := (isIntegral_algHom_iff f hf).2
    (Algebra.IsIntegral.isIntegral β)
  refine ⟨f β, hint, hmy ▸ hsepβ, ?_⟩
  have hle : IntermediateField.adjoin N {f β} ≤ T :=
    IntermediateField.adjoin_simple_le_iff.2 (β : T).property
  refine IntermediateField.eq_of_le_of_finrank_eq hle ?_
  have : Module.Flat O S := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free O S := Module.free_of_flat_of_isLocalRing
  rw [IntermediateField.adjoin.finrank hint.tower_top,
    minpoly.isIntegrallyClosed_eq_field_fractions' N hint, (minpoly.monic hint).natDegree_map, hmy,
    ← (IsAdjoinRootMonic.mkOfAdjoinEqTop' hβ).finrank,
    (free_integralClosure_of_finite (O := O) (K := N) (L := T)).2]

/-- `isDefectless_iff_sup`, forward direction. -/
theorem isDefectless_sup_of_isUnramifiedOver (hO : IsRankOneComplete O) (Ω : Type u) [Field Ω]
    [Algebra N Ω] (E T : IntermediateField N Ω) [FiniteDimensional N E] [FiniteDimensional N T]
    (hT : IsUnramifiedOver O T) (hE : IsDefectless O E) : IsDefectless O ↥(E ⊔ T) := by
  classical
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  let : Algebra O Ω := ((algebraMap N Ω).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hyint, hsep, hTy⟩ := exists_gen_of_isUnramifiedOver D T hT
  set F := E ⊔ T
  let : Algebra E F := (IntermediateField.inclusion (le_sup_left : E ≤ F)).toAlgebra
  have : IsScalarTower N E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E F := Module.Finite.of_restrictScalars_finite N E F
  obtain ⟨W, hW⟩ := D.exists_valuationSubring_comap_eq (E := E)
  refine isDefectless_of_tower O hO E F W hW hE ?_
  let : Algebra W F := ((algebraMap E F).comp (algebraMap W E)).toAlgebra
  have : IsScalarTower W E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra O W := (((algebraMap N E).comp (algebraMap O N)).codRestrict W.toSubring
    (fun r => (algebraMap_mem_iff W hW).2 r.property)).toAlgebra
  let : Algebra O F := ((algebraMap N F).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O W F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O W E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hWiff : ∀ x : E, x ∈ W ↔ IsIntegral O x := fun x => D.mem_iff_isIntegral O W hW
  have : Algebra.IsIntegral O W := isIntegral_of_mem_iff W hWiff
  have : Module.IsTorsionFree O W := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a b hab
    exact Subtype.val_injective ((algebraMap N E).injective (congrArg Subtype.val hab))
  have hyF : y ∈ F := le_sup_right (a := E) (hTy ▸ IntermediateField.mem_adjoin_simple_self N y)
  let yF : F := ⟨y, hyF⟩
  have hFv : Function.Injective (F.val.restrictScalars O) := Subtype.val_injective
  have hyO : IsIntegral O yF := (isIntegral_algHom_iff _ hFv).1 hyint
  have hminO : minpoly O yF = minpoly O y := (minpoly.algHom_eq _ hFv yF).symm
  have hyW : IsIntegral W yF := hyO.tower_top
  have : Module.IsTorsionFree W F := isTorsionFree_of_tower (K := E) W
  have hdvd : minpoly W yF ∣ (minpoly O yF).map (algebraMap O W) :=
    minpoly.isIntegrallyClosed_dvd hyW (by rw [aeval_map_algebraMap, minpoly.aeval])
  have hsepW : ((minpoly W yF).map (residue W)).Separable := by
    refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd (residue W) hdvd)
    rw [Polynomial.map_map, show (residue W).comp (algebraMap O W) =
      (ResidueField.map (algebraMap O W)).comp (residue O) from
        RingHom.ext fun r => (ResidueField.map_residue _ r).symm, ← Polynomial.map_map, hminO]
    exact hsep.map
  have hgen : IntermediateField.adjoin E {yF} = ⊤ := by
    set A := IntermediateField.adjoin E {yF}
    let M : IntermediateField N Ω := (A.restrictScalars N).map F.val
    have hEM : E ≤ M := fun e he =>
      (IntermediateField.mem_map _).2 ⟨⟨e, le_sup_left (a := E) he⟩, A.algebraMap_mem ⟨e, he⟩, rfl⟩
    have hTM : T ≤ M := by
      rw [← hTy, IntermediateField.adjoin_simple_le_iff]
      exact (IntermediateField.mem_map _).2 ⟨yF, IntermediateField.mem_adjoin_simple_self E yF, rfl⟩
    rw [eq_top_iff]
    rintro z -
    obtain ⟨a, ha, haz⟩ := (IntermediateField.mem_map _).1 (sup_le hEM hTM z.property)
    have : a = z := Subtype.ext haz
    exact this ▸ ha
  exact finite_integralClosure_of_separable W hyW hsepW hgen

end Complete

section Inertia

/-- A prime `ℓ` vanishing in a field `k` is its exponential characteristic. -/
theorem eq_ringExpChar_of_natCast_eq_zero {k : Type*} [Field k] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h0 : (ℓ : k) = 0) : ℓ = ringExpChar k := by
  have hd := ringChar.dvd h0
  have hc : ringChar k = ℓ := ((Nat.Prime.eq_one_or_self_of_dvd hℓ _ hd).resolve_left
    (CharP.ringChar_ne_one))
  have : CharP k ℓ := hc ▸ ringChar.charP k
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : ExpChar k ℓ := ExpChar.prime hℓ
  exact (ringExpChar.eq k ℓ).symm

/-- A finite group in which every element `σ ≠ 1` with `σ ^ ℓ = 1` (`ℓ` prime) forces `ℓ = q`
is a `q`-group. -/
theorem isPGroup_of_forall_prime {G : Type*} [Group G] [Finite G] (q : ℕ)
    (h : ∀ σ : G, ∀ ℓ : ℕ, ℓ.Prime → σ ≠ 1 → σ ^ ℓ = 1 → ℓ = q) : IsPGroup q G := by
  intro g
  have hpos : 0 < orderOf g := orderOf_pos g
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ orderOf g → d = q := by
    intro d hd hdvd
    refine h (g ^ (orderOf g / d)) d hd ?_ ?_
    · intro h1
      have := orderOf_pow_of_dvd (x := g) (Nat.div_pos (Nat.le_of_dvd hpos hdvd) hd.pos).ne'
        (Nat.div_dvd_of_dvd hdvd)
      rw [h1, orderOf_one, Nat.div_div_self hdvd hpos.ne'] at this
      exact hd.one_lt.ne this
    · rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  refine ⟨(orderOf g).primeFactorsList.length, ?_⟩
  rw [← Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne' huniq, pow_orderOf_eq_one]

variable {N : Type u} [Field N] {O : ValuationSubring N} {E : Type u} [Field E] [Algebra N E]
  (W : ValuationSubring E) [Algebra O W]
  (hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r) [IsLocalHom (algebraMap O W)]

include hOW in
/-- **Fundamental inequality, residue form.** Lifts of `κ(O)`-independent residues are
`N`-independent. -/
theorem linearIndependent_of_residue {ι : Type*} (w : ι → W)
    (hli : LinearIndependent (ResidueField O) (fun i => residue W (w i))) :
    LinearIndependent N (fun i => (w i : E)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hcj, h, hh⟩ := exists_max_coeff O N s c hne
  have hsumW : ∑ i ∈ s, algebraMap O W (h i) * w i = 0 := by
    apply Subtype.val_injective
    have : algebraMap N E (c j) * ((∑ i ∈ s, algebraMap O W (h i) * w i : W) : E) = 0 := by
      rw [← hsum]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hOW, Algebra.smul_def, ← hh i hi, map_mul,
        show algebraMap (↥O) N (h i) = (h i : N) from rfl]
      ring
    simpa [hcj] using this
  have hres : ∑ i ∈ s, (residue O (h i)) • residue W (w i) = 0 := by
    have := congrArg (residue W) hsumW
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ResidueField.algebraMap_residue, map_mul]
  have h1 := linearIndependent_iff'.1 hli s _ hres j hj
  have hj1 : h j = 1 := by
    have := hh j hj
    apply Subtype.val_injective
    have h2 : (h j : N) * c j = c j := this
    simpa using mul_right_cancel₀ hcj (h2.trans (one_mul _).symm)
  rw [hj1, map_one] at h1
  exact one_ne_zero h1

include hOW in
/-- **`κ(W)/κ(O)` is finite** (degree `≤ [E : N]`). -/
theorem finite_residueField [FiniteDimensional N E] :
    Module.Finite (ResidueField O) (ResidueField W) := by
  classical
  rw [← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (rank_le (n := Module.finrank N E) fun s hs => ?_)
    (Cardinal.natCast_lt_aleph0)
  choose w hw using fun x : s => residue_surjective (x : ResidueField W)
  have hli : LinearIndependent (ResidueField O) (fun i => residue W (w i)) := by
    convert hs using 1; funext i; exact hw i
  simpa using (linearIndependent_of_residue W hOW w hli).fintype_card_le_finrank

variable (T : IntermediateField N E) (hσW : ∀ σ : E ≃ₐ[T] E, ∀ x ∈ W, σ x ∈ W)

omit [Algebra O W] [IsLocalHom (algebraMap O W)] in
theorem algEquiv_algebraMap (σ : E ≃ₐ[T] E) (c : N) : σ (algebraMap N E c) = algebraMap N E c := by
  rw [IsScalarTower.algebraMap_apply N T E, σ.commutes]

include hOW in
/-- **Elements of `Gal(E/T)` act trivially on `κ(W)`** when `T` contains a lift `y` of a generator
of the separable closure of `κ(O)` in `κ(W)` (`κ(W)` is purely inseparable over it). -/
theorem residue_algEquiv_apply [FiniteDimensional N E] (yW : W) (hyT : (yW : E) ∈ T)
    (hgen : ∀ z ∈ separableClosure (ResidueField O) (ResidueField W),
      ∃ P : (ResidueField O)[X], z = aeval (residue W yW) P)
    (σ : E ≃ₐ[T] E) (x : W) : residue W ⟨σ (x : E), hσW σ _ x.property⟩ = residue W x := by
  classical
  have := finite_residueField W hOW
  let σW : W →ₐ[O] W :=
    { toFun := fun x => ⟨σ (x : E), hσW σ _ x.property⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ (a : E) b)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ (a : E) b)
      commutes' := fun r => Subtype.ext (by
        change σ ((algebraMap O W r : W) : E) = _
        rw [hOW, algEquiv_algebraMap]) }
  have hσW_apply : ∀ x : W, σW x = ⟨σ (x : E), hσW σ _ x.property⟩ := fun _ => rfl
  have hmax : ∀ m : W, m ∈ maximalIdeal W → σW m ∈ maximalIdeal W := by
    intro m hm
    by_contra hne
    have hu : IsUnit (σW m) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hne
    have hm0 : (m : E) ≠ 0 := by
      intro h0
      apply hu.ne_zero
      rw [hσW_apply]; exact Subtype.ext (by simp [h0])
    have hinv : (m : E)⁻¹ ∈ W := by
      have h1 := hσW σ.symm _ (inv_mem_of_isUnit W hu)
      rwa [hσW_apply, map_inv₀, AlgEquiv.symm_apply_apply] at h1
    exact (IsLocalRing.mem_maximalIdeal _).1 hm
      ⟨⟨m, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hm0), Subtype.ext (inv_mul_cancel₀ hm0)⟩, rfl⟩
  set q := ringExpChar (ResidueField O)
  have : ExpChar (ResidueField O) q := ringExpChar.expChar _
  have : ExpChar (ResidueField W) q :=
    expChar_of_injective_algebraMap (algebraMap (ResidueField O) (ResidueField W)).injective q
  set Ks := separableClosure (ResidueField O) (ResidueField W)
  have : ExpChar Ks q :=
    expChar_of_injective_algebraMap (algebraMap (ResidueField O) Ks).injective q
  have : IsPurelyInseparable Ks (ResidueField W) := separableClosure.isPurelyInseparable _ _
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem Ks q (residue W x)
  obtain ⟨Pb, hPb⟩ := hgen (z : ResidueField W) z.property
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective (residue O) residue_surjective Pb
  have hPres : residue W (aeval yW P) = aeval (residue W yW) (P.map (residue O)) :=
    map_aeval_eq_aeval_map (ψ := residue W) (φ := residue O) rfl P yW
  have hz' : residue W x ^ q ^ n = residue W (aeval yW P) := by
    rw [hPres, ← hPb]; exact hz.symm
  have hm : x ^ q ^ n - aeval yW P ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff, map_sub, map_pow, hz', sub_self]
  have hσm := hmax _ hm
  have hσy : σW yW = yW := Subtype.ext (show σ (yW : E) = yW from σ.commutes ⟨_, hyT⟩)
  rw [map_sub, map_pow, ← aeval_algHom_apply, hσy, ← residue_eq_zero_iff, map_sub, sub_eq_zero,
    map_pow, ← hz'] at hσm
  rw [hσW_apply] at hσm
  exact iterateFrobenius_inj (ResidueField W) q n (by simpa [iterateFrobenius_def] using hσm)

/-- **The trace argument.**  If `σ ∈ Gal(E/T)` is nontrivial with `σ ^ ℓ = 1` and every element
of `Gal(E/T)` acts trivially on `κ(W)`, then `ℓ = 0` in `κ(O)`: for `b = a - σ a ≠ 0` one has
`Σ_{i<ℓ} σⁱ b = 0`; writing `b = c u` (`c ∈ N`, `u ∈ Wˣ`, divisible value group) and reducing gives
`ℓ ū = 0`. -/
theorem natCast_eq_zero_of_pow_eq_one (hdiv : HasDivisibleValueGroup O) [FiniteDimensional N E]
    (hW : W.comap (algebraMap N E) = O)
    (hres : ∀ τ : E ≃ₐ[T] E, ∀ x : W, residue W ⟨τ (x : E), hσW τ _ x.property⟩ = residue W x)
    (σ : E ≃ₐ[T] E) (hσ : σ ≠ 1) {ℓ : ℕ} (hℓ : σ ^ ℓ = 1) : (ℓ : ResidueField O) = 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h
    push Not at h
    exact hσ (AlgEquiv.ext h)
  set b := a - σ a with hbdef
  have hb : b ≠ 0 := sub_ne_zero.2 ha.symm
  have hsum : ∑ i ∈ Finset.range ℓ, (σ ^ i) b = 0 := by
    have : ∀ i, (σ ^ i) b = (σ ^ i) a - (σ ^ (i + 1)) a := by
      intro i; rw [hbdef, map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_range_sub' (fun i => (σ ^ i) a),
      pow_zero, hℓ, AlgEquiv.one_apply, sub_self]
  obtain ⟨c, hc, hbc, hcb⟩ := exists_eq_mul_unit_of_divisible O hdiv E W hW b hb
  have hc' : algebraMap N E c ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hc
  set U : W := ⟨b / algebraMap N E c, hbc⟩
  have hU : IsUnit U := isUnit_iff_exists_inv.2 ⟨⟨_, hcb⟩, Subtype.ext (by
    change b / algebraMap N E c * (algebraMap N E c / b) = 1
    field_simp)⟩
  have hsumU : ∑ i ∈ Finset.range ℓ,
      (⟨(σ ^ i) (U : E), hσW _ _ U.property⟩ : W) = 0 := by
    apply Subtype.val_injective
    simp only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    change ∑ i ∈ Finset.range ℓ, (σ ^ i) (b / algebraMap N E c) = 0
    simp_rw [map_div₀, algEquiv_algebraMap]
    rw [← Finset.sum_div, hsum, zero_div]
  have h1 := congrArg (residue W) hsumU
  rw [map_sum, map_zero] at h1
  simp_rw [hres] at h1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : (ℓ : ResidueField W) = 0 :=
    (mul_eq_zero.1 h1).resolve_right ((residue_ne_zero_iff_isUnit U).2 hU)
  apply (algebraMap (ResidueField O) (ResidueField W)).injective
  rw [map_natCast, map_zero, h2]

end Inertia

section Main

variable {N : Type u} [Field N] (O : ValuationSubring N)

/-- **proof.** See `exists_inertiaField`. -/
theorem exists_inertiaField_aux (hO : IsRankOneComplete O) (hdiv : HasDivisibleValueGroup O)
    (E : Type u) [Field E] [Algebra N E] [FiniteDimensional N E] :
    ∃ T : IntermediateField N E, IsUnramifiedOver O T ∧
      IsPGroup (ringExpChar (ResidueField O)) (E ≃ₐ[T] E) := by
  classical
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  let : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨W, hW⟩ := D.exists_valuationSubring_comap_eq (E := E)
  have hWiff : ∀ x : E, x ∈ W ↔ IsIntegral O x := fun x => D.mem_iff_isIntegral O W hW
  let : Algebra O W := (((algebraMap N E).comp (algebraMap O N)).codRestrict W.toSubring
    (fun r => (algebraMap_mem_iff W hW).2 r.property)).toAlgebra
  have : IsScalarTower O W E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r := fun _ => rfl
  have : Algebra.IsIntegral O W := isIntegral_of_mem_iff W hWiff
  have : FaithfulSMul O W := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
    Subtype.val_injective ((algebraMap N E).injective (congrArg Subtype.val h))
  have : HenselianLocalRing W :=
    henselianLocalRing_of_isRankOneComplete W (D.isRankOneComplete_of_comap W hW)
  have := finite_residueField W hOW
  -- a primitive element `ȳ` of the separable closure of `κ(O)` in `κ(W)`
  set Ks := separableClosure (ResidueField O) (ResidueField W)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ResidueField O) Ks
  set yb : ResidueField W := (α : ResidueField W)
  have hsepα : (minpoly (ResidueField O) yb).Separable := by
    rw [← IntermediateField.minpoly_eq α]
    exact Algebra.IsSeparable.isSeparable (ResidueField O) α
  have hgen : ∀ z ∈ Ks, ∃ P : (ResidueField O)[X], z = aeval yb P := by
    intro z hz
    have hz' : (⟨z, hz⟩ : Ks) ∈ IntermediateField.adjoin (ResidueField O) {α} := by
      rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨P, hP⟩ := hz'
    refine ⟨P, ?_⟩
    rw [show z = Ks.val ⟨z, hz⟩ from rfl, ← hP]
    exact (aeval_algHom_apply Ks.val α P).symm
  -- Hensel lift `y` of `ȳ`
  have hybint : IsIntegral (ResidueField O) yb := Algebra.IsIntegral.isIntegral yb
  obtain ⟨g₀, hg₀map, -, hg₀mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective (residue O) residue_surjective
      (minpoly (ResidueField O) yb))) (minpoly.monic hybint)
  have hres_poly : ∀ (f : O[X]) (w : W),
      residue W (aeval w f) = aeval (residue W w) (f.map (residue O)) := fun f w =>
    map_aeval_eq_aeval_map (ψ := residue W) (φ := residue O) rfl f w
  obtain ⟨a₀, ha₀⟩ := residue_surjective yb
  obtain ⟨yW, hroot, hyW⟩ := HenselianLocalRing.is_henselian (g₀.map (algebraMap O W))
    (hg₀mon.map _) a₀ (by
      rw [eval_map_algebraMap, ← residue_eq_zero_iff, hres_poly, hg₀map, ha₀, minpoly.aeval])
    (by
      rw [derivative_map, eval_map_algebraMap]
      apply (residue_ne_zero_iff_isUnit _).1
      rw [hres_poly, ← derivative_map, hg₀map, ha₀]
      exact hsepα.aeval_derivative_ne_zero (minpoly.aeval _ _))
  have hyb : residue W yW = yb := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hyW
  set y : E := (yW : E)
  have hg₀y : aeval y g₀ = 0 := by
    rw [show y = IsScalarTower.toAlgHom O W E yW from rfl, aeval_algHom_apply,
      ← eval_map_algebraMap, hroot.eq_zero, map_zero]
  have hyint : IsIntegral O y := ⟨g₀, hg₀mon, by rwa [← aeval_def]⟩
  have : Module.IsTorsionFree O E := isTorsionFree_of_tower (K := N) O
  have hsepy : ((minpoly O y).map (residue O)).Separable := by
    refine Polynomial.Separable.of_dvd ?_
      (Polynomial.map_dvd (residue O) (minpoly.isIntegrallyClosed_dvd hyint hg₀y))
    rwa [hg₀map]
  -- the inertia field `T = N(y)`
  set T := IntermediateField.adjoin N {y}
  let : Algebra O T := ((algebraMap N T).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set yT := IntermediateField.AdjoinSimple.gen N y
  have hTv : Function.Injective ((T.val).restrictScalars O) := Subtype.val_injective
  have hyTint : IsIntegral O yT := (isIntegral_algHom_iff _ hTv).1 hyint
  have hminT : minpoly O yT = minpoly O y := (minpoly.algHom_eq _ hTv yT).symm
  have hsepT : ((minpoly O yT).map (residue O)).Separable := hminT ▸ hsepy
  have heq := integralClosure_eq_adjoin O hyTint hsepT
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top y)
  have hloc : IsLocalRing (integralClosure O T) := isLocalRing_integralClosure D
  have hunr : IsUnramifiedOver O T := by
    change Module.Finite O (integralClosure O T) ∧ Algebra.Etale O (integralClosure O T)
    rw [heq] at hloc ⊢
    have := hloc
    exact ⟨finite_adjoin (K := N) O hyTint, etale_adjoin (K := N) O hyTint hsepT⟩
  -- `Gal(E/T)` is a `p`-group
  have : FiniteDimensional T E := Module.Finite.of_restrictScalars_finite N T E
  have hσW : ∀ σ : E ≃ₐ[T] E, ∀ x ∈ W, σ x ∈ W := by
    intro σ x hx
    rw [hWiff] at hx ⊢
    exact hx.map (((σ : E →ₐ[T] E).restrictScalars N).restrictScalars O)
  have hyT : (yW : E) ∈ T := IntermediateField.mem_adjoin_simple_self N y
  have hres : ∀ τ : E ≃ₐ[T] E, ∀ x : W, residue W ⟨τ (x : E), hσW τ _ x.property⟩ = residue W x :=
    fun τ x => residue_algEquiv_apply (W := W) (hOW := hOW) (T := T) (hσW := hσW) yW hyT
      (fun z hz => hyb ▸ hgen z hz) τ x
  refine ⟨T, hunr, isPGroup_of_forall_prime _ fun σ ℓ hℓ hσ hσℓ => ?_⟩
  exact eq_ringExpChar_of_natCast_eq_zero hℓ
    (natCast_eq_zero_of_pow_eq_one (W := W) (T := T) (hσW := hσW) hdiv hW hres σ hσ
      hσℓ)

end Main

end Ramification

/-!
## Ramification theory over a complete rank-one field with divisible value group

References: Endler, *Valuation Theory* §19–20 (inertia and ramification groups), Kuhlmann's book
draft ch. 7; Kuhlmann 2010 §2.3.

`O ⊆ N` complete of rank one with divisible value group (so `e = 1` throughout, and the inertia
group equals the ramification group).  Exported:

* `exists_inertiaField` — for finite Galois `E/N` there is `T ⊆ E` unramified over `N` with
  `Gal(E/T)` a `p`-group, `p` the characteristic exponent of the residue field.  (`T` = Hensel
  lifts of the separable closure of `κ(N)` in `κ(E)`; for `σ ∈ Gal(E/T)` of prime order `ℓ ≠ p`,
  `E/E^σ` would be immediate of degree `ℓ`, contradicted by the trace argument
  `0 = Tr(b) = ℓc + Σ σⁱ(b - c)`.)
* `isDefectless_iff_sup` — **defect is invariant under unramified base change**: inside a common
  field `Ω`, for `T/N` unramified and `E/N` finite, `E/N` is defectless iff `E·T/N` is.
-/

open IsLocalRing

variable {N : Type u} [Field N] (O : ValuationSubring N)

/-- **Inertia field** (Endler §19–20, Kuhlmann's book draft ch. 7).  `T = N(y)` for a Hensel lift
`y` of a
primitive element `ȳ` of the separable closure of `κ(O)` in `κ(E)`; `O[y]` is standard étale and,
by the reduced-fibre criterion, the integral closure of `O` in `T`.  `Gal(E/T)` acts trivially on
`κ(E)` (purely inseparable over `κ(O)(ȳ)`), so an element `σ ≠ 1` with `σ^ℓ = 1` gives, for
`b = a - σa = c·u` (`e = 1`), `0 = Σ σⁱ u ≡ ℓ u`, i.e. `ℓ = p`.  (The Galois hypothesis is not
needed.) -/
theorem exists_inertiaField (hO : IsRankOneComplete O) (hdiv : HasDivisibleValueGroup O)
    (E : Type u) [Field E] [Algebra N E] [FiniteDimensional N E] [IsGalois N E] :
    ∃ T : IntermediateField N E, IsUnramifiedOver O T ∧
      IsPGroup (ringExpChar (ResidueField O)) (E ≃ₐ[T] E) :=
  Ramification.exists_inertiaField_aux O hO hdiv E

/-- **Unramified base change does not change the defect.**  (Let `E_u` be the maximal
unramified subextension of `E/N`; `κ(E)/κ(E_u)` is purely inseparable, so a separable irreducible
residue polynomial generating `T·E_u/E_u` stays irreducible over `κ(E)`; degrees and residue
degrees of `E/E_u` and `E·T/E_u·T` agree.)  Proof used here: `T = N(y)` with `y` integral whose
minimal polynomial has separable reduction (Mathlib `IsLocalRing.exists_adjoin_eq_top`); over the
extension `W` of `O` to `E`, `W[y]` has reduced special fibre, so it is the integral closure of `W`
in `E·T = E(y)` (`integralClosure_le_of_isReduced`); conclude by towers (`isDefectless_of_tower`),
resp.
subextensions (`isDefectless_of_le`). -/
theorem isDefectless_iff_sup (hO : IsRankOneComplete O) (hdiv : HasDivisibleValueGroup O)
    (Ω : Type u) [Field Ω] [Algebra N Ω] (E T : IntermediateField N Ω) [FiniteDimensional N E]
    [FiniteDimensional N T] (hT : IsUnramifiedOver O T) :
    IsDefectless O E ↔ IsDefectless O ↥(E ⊔ T) := by
  -- the divisibility hypothesis is not needed for this direction of the theory
  have _ := hdiv
  refine ⟨Ramification.isDefectless_sup_of_isUnramifiedOver hO Ω E T hT, fun h => ?_⟩
  let : Algebra E ↥(E ⊔ T) := (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ T)).toAlgebra
  have : IsScalarTower N E ↥(E ⊔ T) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isDefectless_of_le O E ↥(E ⊔ T) h

end DartLean
