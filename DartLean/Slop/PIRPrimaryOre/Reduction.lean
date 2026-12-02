module

public import DartLean.Slop.PIRPrimaryOre.Basic
public import DartLean.Slop.Divisibility.PIRGoldieDecomposition
public import DartLean.Slop.Products.PiOre
public import DartLean.Slop.RingProperties.P_162.Meta

@[expose] public section

/-! # Reduction of left PIR ∧ finite right uniform dimension ⟹ right Ore to primary left PIRs

Step 1 (A. V. Jategaonkar, *Left Principal Ideal Rings*,
LNM 123 (1970), II.4.1, Johnson's first theorem): a nontrivial left principal ideal ring is a
finite product of left PIRs `B`, each carrying a nilpotent two-sided `W` with `B ⧸ W` prime
(`exists_ringEquiv_pi_primary`).  The construction is the one of
`PIRGoldieDecomposition.exists_ringEquiv_pi` without its right-PIR half: the largest nilpotent
ideal `N` splits as `⋂ P i` (`PIRSemiprimeSplit.exists_prime_split`), `⋂ P iˢ = 0`, and the
noncommutative Chinese remainder theorem gives `R ≅ ∏ R ⧸ P iˢ`.  The index type is
`ULift (Fin m)`, so that it lives in the universe of `R`.

Transfer across `e : R ≃+* ∏ B i`:
* `P_85_right_of_ringEquiv_pi`: finite right uniform dimension passes to every factor (the right
  `R`-module `B i` is `f R` for the central idempotent `f = e⁻¹(single i 1)`, embedded in `R_R`
  by `hasFiniteUniformDimension_of_embedding`);
* `P_94_right_of_ringEquiv_pi`: right Ore passes from the factors to `R` (`PiOre.piOreSet` on
  `∏ (B i)ᵐᵒᵖ ≅ Rᵐᵒᵖ`).
-/

namespace DartLean.PIRPrimaryOre

universe u

open _root_.Ideal MulOpposite

variable {R : Type u} [Ring R]

/-- **Finite right uniform dimension passes to the factors of a product decomposition.** -/
theorem P_85_right_of_ringEquiv_pi {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]
    (e : R ≃+* ∀ i, B i) (h : P_85.right R) (i : ι) : P_85.right (B i) := by
  classical
  let π : R →+* B i := (Pi.evalRingHom B i).comp e.toRingHom
  let f : R := e.symm (Pi.single i 1)
  have key : ∀ x : R, f * x = 0 ↔ π x = 0 := by
    intro x
    rw [← e.injective.eq_iff, map_mul, map_zero, e.apply_symm_apply]
    constructor
    · intro hx
      simpa [π] using congrFun hx i
    · intro hx
      funext j
      by_cases hj : j = i
      · subst hj
        simpa [π] using hx
      · simp [Pi.single_eq_of_ne hj]
  refine hasFiniteUniformDimension_of_embedding (M := Rᵐᵒᵖ) (RingHom.op π)
    (LinearMap.mulRight Rᵐᵒᵖ (op f)) (fun a => ?_) (fun b => ?_) h
  · simp only [LinearMap.mulRight_apply, RingHom.op_apply_apply, op_eq_zero_iff]
    rw [← key]
    constructor
    · intro ha
      simpa using congrArg unop ha
    · intro ha
      apply unop_injective
      simpa using ha
  · refine ⟨op (e.symm (Pi.single i b.unop)), ?_⟩
    simp [π]

/-- **Right Ore passes from the factors of a product decomposition to the ring.** -/
theorem P_94_right_of_ringEquiv_pi {ι : Type u} {B : ι → Type u} [∀ i, Ring (B i)]
    (e : R ≃+* ∀ i, B i) (h : ∀ i, P_94.right (B i)) : P_94.right R := by
  have h' : P_94.left (∀ i, (B i)ᵐᵒᵖ) := ⟨PiOre.piOreSet _ fun i => Classical.choice (h i)⟩
  exact P_94.well_defined ((RingEquiv.op e).trans (piMulOppositeRingEquiv B)).symm h'

/-- **Johnson's first theorem** (Jategaonkar LNM 123, II.4.1), in the form used here: a nontrivial
left PIR is a finite product of rings `R ⧸ T i`, each with a nilpotent two-sided ideal `W` such
that `(R ⧸ T i) ⧸ W` is prime. -/
theorem exists_ringEquiv_pi_primary [IsPrincipalIdealRing R] [Nontrivial R] :
    ∃ (ι : Type u) (_ : Finite ι) (T : ι → Ideal R) (_ : ∀ i, (T i).IsTwoSided),
      Nonempty (R ≃+* ∀ i, R ⧸ T i) ∧
      ∀ i, ∃ (W : Ideal (R ⧸ T i)) (_ : W.IsTwoSided) (t : ℕ), W ^ t = ⊥ ∧
        ∀ x y : R ⧸ T i, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W := by
  obtain ⟨N, hN2, ⟨k, hk⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := R)
  have hNtop : N ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ N ^ k := by
      rw [h, Ideal.top_pow]
      exact Submodule.mem_top
    rw [hk, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨m, P, hP2, hNP, -, hPprime, hcom, hinf⟩ :=
    PIRSemiprimeSplit.exists_prime_split N hNtop hsemi
  let P' : ULift.{u} (Fin m) → Ideal R := fun i => P i.down
  have hP'2 : ∀ i, (P' i).IsTwoSided := fun i => hP2 i.down
  have hcom' : ∀ i j, i ≠ j → P' i ⊔ P' j = ⊤ := fun i j hij =>
    hcom i.down j.down fun h => hij (ULift.ext h)
  obtain ⟨s, hs⟩ := NCAdicCompletion.PrincipalReduction.exists_iInf_pow_eq_bot N hk P'
    (fun i => hNP i.down) hcom' (by rw [← hinf]; exact le_iInf fun j => iInf_le_of_le ⟨j⟩ le_rfl)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply (top_ne_bot : (⊤ : Ideal R) ≠ ⊥)
    rw [← hs]
    simp only [Submodule.pow_zero, Ideal.one_eq_top, iInf_top]
  refine ⟨ULift (Fin m), inferInstance, fun i => P' i ^ s, fun i => inferInstance,
    ⟨PIRGoldieDecomposition.ringEquivPiOfPairwiseSup _
      (fun i j hij => pow_sup_pow_eq_top (hcom' i j hij)) hs⟩, fun j => ?_⟩
  -- the factor `R ⧸ P jˢ`
  set T : Ideal R := P' j ^ s with hTdef
  have hTP : T ≤ P' j := Ideal.pow_le_self hs0
  set π := Ideal.Quotient.mk T
  set W : Ideal (R ⧸ T) := (P' j).map π
  have hmemW : ∀ z : R, π z ∈ W ↔ z ∈ P' j := by
    intro z
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
    obtain ⟨p, hp, hpz⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h
    have hpz' : p - z ∈ T := Ideal.Quotient.eq.mp hpz
    have := sub_mem hp (hTP hpz')
    rwa [sub_sub_cancel] at this
  have hWs : W ^ s = ⊥ := by
    refine le_bot_iff.mp ((PIRSimpleInjective.map_pow_le_of_surjective π
      Ideal.Quotient.mk_surjective (P' j) s).trans ?_)
    rw [Ideal.map_quotient_self]
  refine ⟨W, inferInstance, s, hWs, fun x y h => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [hmemW, hmemW]
  exact hPprime j.down x y fun r => (hmemW _).mp (by simpa only [map_mul] using h (π r))

end DartLean.PIRPrimaryOre
