module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

/-! # Transcendence degree of quotients by primes

For a field `k` and a `k`-algebra `D`:

* `TrdegQuotient.trdeg_quotient_add_one_le`: if `D` is a domain and `P ≠ ⊥` is prime, then
  `trdeg k (D ⧸ P) + 1 ≤ trdeg k D`. No Noetherian or finiteness hypothesis is needed: lift a
  transcendence basis of `D ⧸ P` to `D` and add a nonzero element of `P`, which is transcendental
  over the lifted family because the lifted subalgebra meets `P` only in `0`.
* `TrdegQuotient.trdeg_quotient_le_of_le`: `P ≤ P'` gives `trdeg (D ⧸ P') ≤ trdeg (D ⧸ P)`.
* `TrdegQuotient.trdeg_eq_of_isAlgebraic`: an algebraic extension of domains `A ⊆ B` does not
  change the transcendence degree over `k`.
-/

namespace DartLean.TrdegQuotient

open Algebra Cardinal

variable {k : Type*} [Field k]

/-- **The transcendence degree drops across a nonzero prime.** For a `k`-domain `D` and a nonzero
prime `P`, `trdeg k (D ⧸ P) + 1 ≤ trdeg k D`. -/
theorem trdeg_quotient_add_one_le {D : Type*} [CommRing D] [IsDomain D] [Algebra k D]
    (P : Ideal D) [P.IsPrime] (hP : P ≠ ⊥) :
    trdeg k (D ⧸ P) + 1 ≤ trdeg k D := by
  have : FaithfulSMul k (D ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (D ⧸ P)
  choose x hx using fun i : s => Ideal.Quotient.mk_surjective (I := P) (i : D ⧸ P)
  have hxs : (Ideal.Quotient.mkₐ k P) ∘ x = ((↑) : s → D ⧸ P) := funext hx
  have hind : AlgebraicIndependent k x := by
    apply AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k P)
    rw [hxs]
    exact hs.1
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have htr : Transcendental (adjoin k (Set.range x)) p := by
    intro halg
    apply Ideal.under_ne_bot_of_algebraic_mem hp0 hpP halg
    rw [eq_bot_iff]
    rintro ⟨a, ha⟩ haP
    rw [Ideal.mem_bot]
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨f, rfl⟩ := ha
    have h1 : (Ideal.Quotient.mkₐ k P) (MvPolynomial.aeval x f) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact haP
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h1
    have hfun : (fun i => (Ideal.Quotient.mkₐ k P) (x i)) = ((↑) : s → D ⧸ P) := hxs
    rw [hfun] at h1
    have h2 : f = 0 := hs.1 (by rw [h1, map_zero])
    subst h2
    rfl
  have hopt := (AlgebraicIndependent.option_iff (x := x) (a := p)).2 ⟨hind, htr⟩
  have hle := hopt.cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at hle
  exact hle

/-- A larger ideal has a quotient of smaller transcendence degree. -/
theorem trdeg_quotient_le_of_le {A : Type*} [CommRing A] [Algebra k A] {I J : Ideal A}
    (h : I ≤ J) : trdeg k (A ⧸ J) ≤ trdeg k (A ⧸ I) :=
  trdeg_le_of_surjective (Ideal.Quotient.factorₐ k h) (Ideal.Quotient.factor_surjective h)

/-- **Strict drop along a strict inclusion of primes**, in any `k`-algebra:
`P < P'` gives `trdeg (A ⧸ P') + 1 ≤ trdeg (A ⧸ P)`. -/
theorem trdeg_quotient_add_one_le_of_lt {A : Type*} [CommRing A] [Algebra k A]
    {P P' : Ideal A} [P.IsPrime] [P'.IsPrime] (h : P < P') :
    trdeg k (A ⧸ P') + 1 ≤ trdeg k (A ⧸ P) := by
  set J := P'.map (Ideal.Quotient.mkₐ k P)
  have hJ : J.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact h.le)
  have hJ0 : J ≠ ⊥ := by
    obtain ⟨a, haP', haP⟩ := IsConcreteLE.exists_of_lt h
    intro hJ0
    apply haP
    have : Ideal.Quotient.mk P a ∈ J := Ideal.mem_map_of_mem _ haP'
    rw [hJ0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have := trdeg_quotient_add_one_le (k := k) J hJ0
  rwa [AlgEquiv.trdeg_eq (DoubleQuot.quotQuotEquivQuotOfLEₐ k h.le)] at this

/-- Strictly increasing primes have strictly decreasing finite transcendence degree. -/
theorem trdeg_quotient_lt_of_lt {A : Type*} [CommRing A] [Algebra k A]
    {P P' : Ideal A} [P.IsPrime] [P'.IsPrime] (h : P < P') (hfin : trdeg k (A ⧸ P) < ℵ₀) :
    trdeg k (A ⧸ P') < trdeg k (A ⧸ P) := by
  have h1 := trdeg_quotient_add_one_le_of_lt (k := k) h
  have hfin' : trdeg k (A ⧸ P') < ℵ₀ := (trdeg_quotient_le_of_le h.le).trans_lt hfin
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin'
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hm, hn] at h1 ⊢
  exact_mod_cast (show m + 1 ≤ n by exact_mod_cast h1)

/-- **Algebraic extensions keep the transcendence degree.** If `B` is an algebraic extension of
`A` (with `A → B` injective, `B` a domain), then `trdeg k A = trdeg k B`. -/
theorem trdeg_eq_of_isAlgebraic (A B : Type*) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B]
    [Algebra.IsAlgebraic A B] :
    Cardinal.lift.{u_3} (trdeg k A) = Cardinal.lift.{u_2} (trdeg k B) := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  have h := lift_trdeg_add_eq k A B
  rw [trdeg_eq_zero (R := A) (A := B), Cardinal.lift_zero, add_zero] at h
  exact h

end DartLean.TrdegQuotient
