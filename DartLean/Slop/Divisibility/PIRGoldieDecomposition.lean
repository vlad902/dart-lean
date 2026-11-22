module

public import DartLean.Slop.Injectivity.PIRSimpleInjective

@[expose] public section

/-! # Goldie's Theorem C: a two-sided principal ideal ring is a product of prime and Artinian rings

A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13 (1962) 213–221, Theorem C
and its Corollary: a ring whose left and right ideals are all principal is a finite direct
product of rings, each of which is a two-sided principal ideal ring that is either **prime** or
**Artinian** (`exists_ringEquiv_pi`).

The proof follows the route already used in `PIRSimpleInjective`, with the product decomposition
actually built.  Let `N` be the largest nilpotent ideal (`PIRJohnson.exists_largest_nilpotent`),
split `N = ⋂ P i` into pairwise comaximal primes (`PIRSemiprimeSplit.exists_prime_split`), and
choose `s` with `⋂ P iˢ = 0` (`NCAdicCompletion.PrincipalReduction.exists_iInf_pow_eq_bot`).
The noncommutative Chinese remainder theorem (`ringEquivPiOfPairwiseSup`) gives
`R ≅ ∏ R ⧸ P iˢ`.  In the factor `B = R ⧸ P iˢ` the image `W` of `P i` is nilpotent with `B ⧸ W`
prime; if `W = 0`, `B` is prime, otherwise `B` is Artinian by Goldie's Lemma 3.5
(`PIRSimpleInjective.isArtinianRing_of_nilpotent_prime`).

## Main results

* `quotientInfToPiQuotient_surjective` — CRT surjectivity for pairwise comaximal two-sided ideals
  of a noncommutative ring (Mathlib has it only for commutative rings).
* `ringEquivPiOfPairwiseSup` — `R ≃+* ∏ R ⧸ I i` when moreover `⋂ I i = 0`.
* `isPrincipalIdealRing_op_quotient` — right principal ideal rings pass to quotients.
* `exists_ringEquiv_pi` — Goldie's Theorem C.
-/

namespace DartLean

namespace PIRGoldieDecomposition

universe u

open _root_.Ideal

variable {R : Type u} [Ring R]

/-! ### The noncommutative Chinese remainder theorem -/

/-- **CRT surjectivity** for finitely many pairwise comaximal two-sided ideals of a
noncommutative ring. -/
theorem quotientInfToPiQuotient_surjective {ι : Type*} [Finite ι] (I : ι → Ideal R)
    [∀ i, (I i).IsTwoSided] (hI : ∀ i j, i ≠ j → I i ⊔ I j = ⊤) :
    Function.Surjective (Ideal.quotientInfToPiQuotient I) := by
  classical
  have := Fintype.ofFinite ι
  intro g
  choose f hf using fun i ↦ Ideal.Quotient.mk_surjective (g i)
  have key : ∀ i, ∃ e : R, Ideal.Quotient.mk (I i) e = 1 ∧
      ∀ j, j ≠ i → Ideal.Quotient.mk (I j) e = 0 := by
    intro i
    have hsup : I i ⊔ ⨅ j ∈ Finset.univ.erase i, I j = ⊤ :=
      Ideal.sup_iInf_eq_top fun j hj ↦ hI i j (Ne.symm (Finset.ne_of_mem_erase hj))
    obtain ⟨a, ha, e, he, hae⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ _)
    refine ⟨e, ?_, fun j hj ↦ ?_⟩
    · rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (I i)), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, ← hae, sub_add_cancel_right]
      exact neg_mem ha
    · rw [Ideal.Quotient.eq_zero_iff_mem]
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp he j)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  choose e he using key
  refine ⟨Ideal.Quotient.mk _ (∑ i, f i * e i), funext fun i ↦ ?_⟩
  rw [Ideal.quotientInfToPiQuotient_mk', map_sum, Fintype.sum_eq_single i]
  · rw [map_mul, (he i).1, mul_one, hf]
  · intro j hj
    rw [map_mul, (he j).2 i (Ne.symm hj), mul_zero]

/-- The **noncommutative Chinese remainder theorem**: finitely many pairwise comaximal two-sided
ideals with zero intersection give `R ≃+* ∏ R ⧸ I i`. -/
noncomputable def ringEquivPiOfPairwiseSup {ι : Type*} [Finite ι] (I : ι → Ideal R)
    [∀ i, (I i).IsTwoSided] (hI : ∀ i j, i ≠ j → I i ⊔ I j = ⊤) (hinf : (⨅ i, I i) = ⊥) :
    R ≃+* ∀ i, R ⧸ I i :=
  (RingEquiv.quotientBot R).symm.trans ((Ideal.quotEquivOfEq hinf.symm).trans
    (RingEquiv.ofBijective _
      ⟨Ideal.quotientInfToPiQuotient_inj I, quotientInfToPiQuotient_surjective I hI⟩))

/-- A right principal ideal ring passes to quotients by two-sided ideals. -/
theorem isPrincipalIdealRing_op_quotient [IsPrincipalIdealRing Rᵐᵒᵖ] (T : Ideal R)
    [T.IsTwoSided] : IsPrincipalIdealRing (R ⧸ T)ᵐᵒᵖ :=
  IsPrincipalIdealRing.of_surjective (RingHom.op (Ideal.Quotient.mk T)) fun z => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective (by simpa using hx)⟩

/-! ### Goldie's Theorem C -/

/-- **Goldie's Theorem C** (A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. 13
(1962), Theorem C and its Corollary): a nontrivial ring whose left and right ideals are all
principal is isomorphic to a finite product of rings `R ⧸ T i`, each a two-sided principal ideal
ring which is prime or Artinian. -/
theorem exists_ringEquiv_pi [Nontrivial R] [IsPrincipalIdealRing R] [IsPrincipalIdealRing Rᵐᵒᵖ] :
    ∃ (m : ℕ) (T : Fin m → Ideal R) (_ : ∀ i, (T i).IsTwoSided),
      Nonempty (R ≃+* ∀ i, R ⧸ T i) ∧
      ∀ i, (∀ a b : R ⧸ T i, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) ∨ IsArtinianRing (R ⧸ T i) := by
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
  have := hP2
  obtain ⟨s, hs⟩ :=
    NCAdicCompletion.PrincipalReduction.exists_iInf_pow_eq_bot N hk P hNP hcom hinf.le
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply (top_ne_bot : (⊤ : Ideal R) ≠ ⊥)
    rw [← hs]
    simp only [Submodule.pow_zero, Ideal.one_eq_top, iInf_top]
  refine ⟨m, fun i => P i ^ s, fun i => inferInstance,
    ⟨ringEquivPiOfPairwiseSup _ (fun i j hij => pow_sup_pow_eq_top (hcom i j hij)) hs⟩,
    fun j => ?_⟩
  -- the factor `R ⧸ P jˢ`
  set T : Ideal R := P j ^ s with hTdef
  have hTP : T ≤ P j := Ideal.pow_le_self hs0
  set π := Ideal.Quotient.mk T
  have : IsPrincipalIdealRing (R ⧸ T) :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have : IsPrincipalIdealRing (R ⧸ T)ᵐᵒᵖ := isPrincipalIdealRing_op_quotient T
  set W : Ideal (R ⧸ T) := (P j).map π
  have hmemW : ∀ z : R, π z ∈ W ↔ z ∈ P j := by
    intro z
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
    obtain ⟨p, hp, hpz⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h
    have hpz' : p - z ∈ T := Ideal.Quotient.eq.mp hpz
    have := sub_mem hp (hTP hpz')
    rwa [sub_sub_cancel] at this
  have hWs : W ^ s = ⊥ := by
    refine le_bot_iff.mp ((PIRSimpleInjective.map_pow_le_of_surjective π
      Ideal.Quotient.mk_surjective (P j) s).trans ?_)
    rw [Ideal.map_quotient_self]
  have hprimeW : ∀ x y : R ⧸ T, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W := by
    intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hmemW, hmemW]
    exact hPprime j x y fun r => (hmemW _).mp (by simpa only [map_mul] using h (π r))
  by_cases hW : W = ⊥
  · left
    simpa only [hW, Submodule.mem_bot] using hprimeW
  · right
    exact PIRSimpleInjective.isArtinianRing_of_nilpotent_prime inferInstance W hWs hprimeW hW

end PIRGoldieDecomposition

end DartLean
