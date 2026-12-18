module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.Socle.IsotypicBlocks

@[expose] public section

universe u

/-! # `T_102528`: semiprime, left quasi-continuous, Dedekind finite rings are right simple-injective

**Proof.** This is the project's own argument; no published source is known. Let `f : T → R` be a
right `R`-linear map on a right ideal `T` whose image `S` is a minimal right ideal.

1. Brauer's lemma (on the right) gives `S = e R` with `e² = e ≠ 0`. Semiprimeness makes `R e` a
   minimal left ideal (`SimpleInjectiveRules.isAtom_of_isAtom_op`). So every `R e r` is either `0`
   or a minimal left ideal isomorphic to `R e`.
2. Put `J = ∑ᵣ R e r`, the two-sided ideal `R e R`. As a left ideal it is a sum of minimal left
   ideals, so it is the direct sum of an independent set `s` of minimal left ideals. By the
   isotypic lemma every one of them is isomorphic to `R e`.
3. If `s` is infinite, it contains an independent sequence `P₀ ≅ P₁ ≅ ⋯` of nonzero left ideals.
   A Dedekind finite, left quasi-continuous ring has no such sequence
   (`QuasiContIC.eq_bot_of_shift`, after Mohamed–Müller 1.27/2.28). This is the only place where
   quasi-continuity and Dedekind finiteness are used.
4. So `s` is finite and `J = R g` for an idempotent `g` (`exists_isIdempotentElem_biSup`). `J` is
   two-sided, so `g` is central because `R` is semiprime (`central_of_twosided_span`).
5. `J` lies in the left socle, hence in the right socle. `S ⊆ J = g R` gives `f t = f t g = f (t g)`.
   The map `x ↦ x g` takes `R` into the semisimple right module `soc(R_R)`, where the restriction
   of `f` to `T ∩ soc(R_R)` extends (`extends_of_central`).

Cross-sidedness only enters through step 1.
-/

namespace DartLean

namespace T_102528

open MulOpposite IdealHomExtension

variable {R : Type u} [Ring R]

/-- The left ideal `∑ᵣ R e r`, i.e. the two-sided ideal `R e R`. -/
def J (e : R) : Ideal R := ⨆ r : R, Ideal.span {e * r}

theorem span_le_J (e r : R) : Ideal.span {e * r} ≤ J e :=
  le_iSup (fun r => Ideal.span {e * r}) r

/-- `J e` is closed under right multiplication. -/
theorem mul_mem_J {e x : R} (hx : x ∈ J e) (r : R) : x * r ∈ J e := by
  refine Submodule.iSup_induction (fun r => Ideal.span {e * r}) (motive := fun x => x * r ∈ J e) hx
    ?_ ?_ ?_
  · intro i x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact span_le_J e (i * r) (Ideal.mem_span_singleton'.mpr ⟨b, by simp only [mul_assoc]⟩)
  · simp
  · intro x y hx hy
    rw [add_mul]
    exact add_mem hx hy

theorem span_mul_eq_map (e r : R) :
    Ideal.span {e * r} = Submodule.map (LinearMap.toSpanSingleton R R r) (Ideal.span {e}) := by
  change Submodule.span R {e * r} = Submodule.map _ (Submodule.span R {e})
  rw [Submodule.map_span, Set.image_singleton]
  rfl

theorem isAtom_span_mul {e : R} (hat : IsAtom (Ideal.span {e})) {r : R}
    (h : Ideal.span {e * r} ≠ ⊥) : IsAtom (Ideal.span {e * r}) := by
  rw [span_mul_eq_map] at h ⊢
  exact IsAtom.map_of_ne_bot hat _ h

/-- A minimal left ideal `R e r` is isomorphic to `R e` (via `x ↦ x r`). -/
theorem nonempty_equiv_span_mul {e : R} (hat : IsAtom (Ideal.span {e})) {r : R}
    (h : IsAtom (Ideal.span {e * r})) :
    Nonempty (Ideal.span {e * r} ≃ₗ[R] Ideal.span {e}) := by
  have : IsSimpleModule R (Ideal.span {e}) := isSimpleModule_iff_isAtom.mpr hat
  have : IsSimpleModule R (Ideal.span {e * r}) := isSimpleModule_iff_isAtom.mpr h
  let φ : Ideal.span {e} →ₗ[R] Ideal.span {e * r} :=
    ((LinearMap.toSpanSingleton R R r).comp (Ideal.span {e}).subtype).codRestrict _ fun x => by
      rw [span_mul_eq_map]
      exact Submodule.mem_map_of_mem x.property
  rcases LinearMap.bijective_or_eq_zero φ with hb | h0
  · exact ⟨(LinearEquiv.ofBijective φ hb).symm⟩
  · exfalso
    have h1 := congrArg (fun g => ((g ⟨e, Ideal.mem_span_singleton_self e⟩ :
      Ideal.span {e * r}) : R)) h0
    have her : e * r = 0 := by simpa [φ] using h1
    exact h.1 (Ideal.span_singleton_eq_bot.mpr her)

/-- Every minimal left ideal inside `J e` is isomorphic to `R e`. -/
theorem nonempty_equiv_of_le_J {e : R} (hat : IsAtom (Ideal.span {e})) {m : Ideal R}
    (hm : IsAtom m) (hmJ : m ≤ J e) : Nonempty (m ≃ₗ[R] Ideal.span {e}) := by
  let s : Set (Ideal R) := {p | IsAtom p ∧ ∃ r, p = Ideal.span {e * r}}
  have : ∀ p : s, IsSimpleModule R (p : Ideal R) := fun p =>
    isSimpleModule_iff_isAtom.mpr p.property.1
  have : IsSimpleModule R m := isSimpleModule_iff_isAtom.mpr hm
  have hJ : J e ≤ sSup s := iSup_le fun r => by
    by_cases h : Ideal.span {e * r} = ⊥
    · rw [h]; exact bot_le
    · exact le_sSup ⟨isAtom_span_mul hat h, r, rfl⟩
  obtain ⟨S, ⟨hS, r, rfl⟩, ⟨φ⟩⟩ := m.linearEquiv_of_le_sSup s (hmJ.trans hJ)
  obtain ⟨ψ⟩ := nonempty_equiv_span_mul hat hS
  exact ⟨φ.trans ψ⟩

theorem sSup_atoms_le_J {e : R} (hat : IsAtom (Ideal.span {e})) :
    sSup {a ≤ J e | IsAtom a} = J e := by
  refine le_antisymm (sSup_le fun a ha => ha.1) (iSup_le fun r => ?_)
  by_cases h : Ideal.span {e * r} = ⊥
  · rw [h]; exact bot_le
  · exact le_sSup ⟨span_le_J e r, isAtom_span_mul hat h⟩

/-- **Central idempotent criterion.** If `g` is central, `x ↦ x g` maps `A` into the left socle, and
`f` has image fixed by `· * g`, then `f` extends. -/
theorem extends_of_central {A : Type*} [Ring A] {T : Ideal A} (f : T →ₗ[A] A) {g : A}
    (hcen : ∀ r : A, g * r = r * g) (hsoc : ∀ r : A, r * g ∈ Ring.socle A)
    (hf : ∀ t, f t * g = f t) : Extends f := by
  let S : Ideal A := Ring.socle A
  let L : Submodule A S := Submodule.comap S.subtype T
  let ι : L →ₗ[A] T := LinearMap.codRestrict T (S.subtype ∘ₗ L.subtype) (fun x => x.property)
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property (R := A) (M := S) L.subtype
    L.injective_subtype (f ∘ₗ ι)
  let μ : A →ₗ[A] S := LinearMap.codRestrict S (LinearMap.toSpanSingleton A A g) hsoc
  refine ⟨h ∘ₗ μ, fun x hx => ?_⟩
  have hxg : x * g ∈ T := by rw [← hcen]; exact T.mul_mem_left g hx
  have hmemL : μ x ∈ L := hxg
  have h1 : h (μ x) = f ⟨x * g, hxg⟩ := by
    have := congrArg (fun φ => φ ⟨μ x, hmemL⟩) hh
    refine this.trans (congrArg f (Subtype.ext ?_))
    rfl
  have h2 : f ⟨x * g, hxg⟩ = g * f ⟨x, hx⟩ := by
    have hx' : (⟨x * g, hxg⟩ : T) = g • ⟨x, hx⟩ := Subtype.ext (by simp [hcen x])
    rw [hx', f.map_smul, smul_eq_mul]
  rw [LinearMap.comp_apply, h1, h2, hcen, hf]

/-- **Reduction to the shift.** A semiprime ring is right simple-injective as soon as no minimal
left ideal `R e` has an independent sequence of copies `P n ≅ R e`. Shared by `T_102528` and
`T_102529`, which rule the sequence out in different ways. -/
theorem core_of_not_shift (h11 : P_11 R)
    (hshift : ∀ e : R, IsIdempotentElem e → IsAtom (Ideal.span {e}) → ∀ P : ℕ → Ideal R,
      iSupIndep P → (∀ n, IsAtom (P n)) → (∀ n, Ideal.span {e} ≃ₗ[R] P n) → False) :
    P_107.toPred Rᵐᵒᵖ := by
  classical
  intro T f hs
  have h11A : P_11 Rᵐᵒᵖ := P_11.symmetric h11
  obtain ⟨ε, hε, -, hrange⟩ :=
    exists_isIdempotentElem_of_isAtom h11A (isSimpleModule_iff_isAtom.mp hs)
  obtain ⟨e, rfl⟩ : ∃ e : R, op e = ε := ⟨ε.unop, op_unop ε⟩
  have he : IsIdempotentElem e := op_injective (by rw [op_mul]; exact hε.eq)
  have hat : IsAtom (Ideal.span {e}) :=
    SimpleInjectiveRules.isAtom_of_isAtom_op h11 he (hrange ▸ isSimpleModule_iff_isAtom.mp hs)
  obtain ⟨s, hind, hsup, hatoms⟩ := exists_sSupIndep_of_sSup_atoms (J e) (sSup_atoms_le_J hat)
  by_cases hfin : s.Finite
  · -- `J e = R g` with `g` a central idempotent
    obtain ⟨g, hg, hgJ⟩ := exists_isIdempotentElem_biSup h11 hfin.toFinset
      (fun p hp => hatoms (hfin.mem_toFinset.mp hp))
    have hJg : J e = Ideal.span {g} := by
      rw [← hgJ, ← hsup, sSup_eq_iSup]
      simp only [Set.Finite.mem_toFinset]
    have : (Ideal.span {g} : Ideal R).IsTwoSided :=
      ⟨fun {x} r hx => by rw [← hJg] at hx ⊢; exact mul_mem_J hx r⟩
    have hcomm : ∀ r : R, g * r = r * g := fun r =>
      ((Semigroup.mem_center_iff.mp (central_of_twosided_span h11 hg)) r).symm
    have hJsoc : J e ≤ Ring.socle R := by
      rw [← hsup, socle_eq_sSup_atoms]
      exact sSup_le_sSup fun a ha => hatoms ha
    refine extends_of_central f (g := op g) (fun r => ?_) (fun r => ?_) (fun t => ?_)
    · obtain ⟨x, rfl⟩ : ∃ x, op x = r := ⟨r.unop, op_unop r⟩
      rw [← op_mul, ← op_mul, hcomm]
    · obtain ⟨x, rfl⟩ : ∃ x, op x = r := ⟨r.unop, op_unop r⟩
      rw [← op_mul]
      exact SimpleInjectiveRules.op_mem_socle_op h11
        (hJsoc (mul_mem_J (hJg ▸ Ideal.mem_span_singleton_self g) x))
    · have hft : f t ∈ Ideal.span {op e} := hrange ▸ LinearMap.mem_range_self f t
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hft
      obtain ⟨y, rfl⟩ : ∃ y, op y = a := ⟨a.unop, op_unop a⟩
      rw [← ha, ← op_mul, ← op_mul, hcomm,
        (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hJg ▸ span_le_J e y
          (Ideal.mem_span_singleton_self (e * y)))]
  · -- an infinite independent family of copies of `R e`
    exfalso
    have hinf : s.Infinite := hfin
    let φ := hinf.natEmbedding
    let P : ℕ → Ideal R := fun n => (φ n : Ideal R)
    have hP : iSupIndep P := ((sSupIndep_iff s).mp hind).comp φ.injective
    have hPat : ∀ n, IsAtom (P n) := fun n => hatoms (φ n).property
    have hPJ : ∀ n, P n ≤ J e := fun n => hsup ▸ le_sSup (φ n).property
    have hiso : ∀ n, Nonempty (P n ≃ₗ[R] Ideal.span {e}) := fun n =>
      nonempty_equiv_of_le_J hat (hPat n) (hPJ n)
    exact hshift e he hat P hP hPat fun n => (hiso n).some.symm

/-- The core of `T_102528`, with conclusion unfolded to `Rᵐᵒᵖ`: the shift is ruled out by
quasi-continuity and Dedekind finiteness. -/
theorem core (h11 : P_11 R) (h109 : P_109.left R) (h41 : P_41 R) : P_107.toPred Rᵐᵒᵖ :=
  core_of_not_shift h11 fun _ _ _ _P hP hPat θ => (hPat 0).1 <|
    QuasiContIC.eq_bot_of_shift (QuasiContIC.isQC_of_P_109 h109)
      (QuasiContIC.modDF_of_isDedekindFiniteMonoid h41) hP
      (fun n => (θ n).symm.trans (θ (n + 1)))

end T_102528

variable {R : Type u} [Ring R]

/-- **T_102528**: a semiprime, left quasi-continuous, Dedekind finite ring is right
simple-injective. -/
@[dart_ring_theorem]
theorem T_102528 : P_11 R ∧ P_109.left R ∧ P_41 R → P_107.right R := fun ⟨h11, h109, h41⟩ =>
  T_102528.core h11 h109 h41

/-- Mirror of `T_102528`: semiprime, right quasi-continuous, Dedekind finite ⟹ left
simple-injective. -/
theorem T_102528_right : P_11 R ∧ P_109.right R ∧ P_41 R → P_107.left R :=
  fun ⟨h11, h109, h41⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_102528 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h109, P_41.symmetric h41⟩)

end DartLean
