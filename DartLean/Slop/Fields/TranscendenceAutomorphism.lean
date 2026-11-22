module

public import Mathlib.FieldTheory.IsAlgClosed.Classification

@[expose] public section

/-!
# Automorphisms of an algebraically closed field moving one transcendental to another

If `K` is an algebraically closed field over `k` and `a b : K` are both transcendental over `k`,
then there is a `k`-algebra automorphism of `K` carrying `a` to `b`: extend `{a}` and `{b}` to
transcendence bases of `K/k`, match the two bases by a bijection sending `a ↦ b` (any bijection
composed with a transposition), and extend the resulting isomorphism of the generated subalgebras
to the algebraic closures, which are `K` on both sides.

This is the standard step used by Shores–Wiegand (*Rings whose finitely generated modules are
direct sums of cyclics*, J. Algebra **32** (1974), Theorem 4.3, p. 165) to produce independent
maximal valuation rings inside a maximally complete field.
-/

noncomputable section

namespace DartLean

open Set Algebra Cardinal

/-- Over an algebraically closed field `k`, an algebraic element of a `k`-algebra domain lies in
the image of `k`. -/
theorem exists_algebraMap_eq_of_isAlgebraic {k K : Type*} [Field k] [IsAlgClosed k] [Ring K]
    [IsDomain K] [Algebra k K] {z : K} (hz : IsAlgebraic k z) :
    ∃ c : k, algebraMap k K c = z := by
  have hi : IsIntegral k z := hz.isIntegral
  refine ⟨-(minpoly k z).coeff 0, ?_⟩
  have hq : (minpoly k z).leadingCoeff = 1 := minpoly.monic hi
  have h : (minpoly k z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  have h0 : Polynomial.aeval z (minpoly k z) = 0 := minpoly.aeval k z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at h0
  rw [map_neg]
  exact h0.symm

/-- Over an algebraically closed field `k`, anything outside the image of `k` in a `k`-algebra
domain is transcendental. -/
theorem transcendental_of_forall_ne {k K : Type*} [Field k] [IsAlgClosed k] [Ring K] [IsDomain K]
    [Algebra k K] {z : K} (hz : ∀ c : k, algebraMap k K c ≠ z) : Transcendental k z := by
  intro h
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgebraic h
  exact hz c hc

/-- **Two transcendentals over `k` in an algebraically closed field are conjugate.**
There is a ring automorphism of `K` fixing `k` pointwise and carrying `a` to `b`. -/
theorem exists_ringEquiv_of_transcendental {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {a b : K} (ha : Transcendental k a) (hb : Transcendental k b) :
    ∃ φ : K ≃+* K, φ a = b ∧ ∀ c : k, φ (algebraMap k K c) = algebraMap k K c := by
  have hA : AlgebraicIndepOn k id ({a} : Set K) :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun i : ({a} : Set K) => id (i : K))
      (⟨a, rfl⟩ : ({a} : Set K))).mpr ha
  have hB : AlgebraicIndepOn k id ({b} : Set K) :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun i : ({b} : Set K) => id (i : K))
      (⟨b, rfl⟩ : ({b} : Set K))).mpr hb
  obtain ⟨s, hsa, hs⟩ := exists_isTranscendenceBasis_superset hA
  obtain ⟨t, htb, ht⟩ := exists_isTranscendenceBasis_superset hB
  have has : a ∈ s := hsa rfl
  have hbt : b ∈ t := htb rfl
  obtain ⟨e0⟩ := Cardinal.eq.mp (hs.cardinalMk_eq ht)
  let : DecidableEq {x // x ∈ t} := Classical.decEq _
  set A : s := ⟨a, has⟩ with hAdef
  set B : t := ⟨b, hbt⟩ with hBdef
  set e : s ≃ t := e0.trans (Equiv.swap (e0 A) B) with hedef
  have heA : e A = B := by simp [hedef]
  let : IsAlgClosure (Algebra.adjoin k (range ((↑) : s → K))) K :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure (Algebra.adjoin k (range ((↑) : t → K))) K :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  set E : Algebra.adjoin k (range ((↑) : s → K)) ≃ₐ[k]
      Algebra.adjoin k (range ((↑) : t → K)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv k e).trans ht.1.aevalEquiv) with hEdef
  refine ⟨IsAlgClosure.equivOfEquiv K K E.toRingEquiv, ?_, ?_⟩
  · have key := IsAlgClosure.equivOfEquiv_algebraMap (R := Algebra.adjoin k (range ((↑) : t → K)))
      (S := Algebra.adjoin k (range ((↑) : s → K))) K K E.toRingEquiv
      (hs.1.aevalEquiv (MvPolynomial.X A))
    rw [hs.1.algebraMap_aevalEquiv] at key
    simp only [MvPolynomial.aeval_X] at key
    rw [key]
    have : E (hs.1.aevalEquiv (MvPolynomial.X A)) = ht.1.aevalEquiv (MvPolynomial.X B) := by
      simp [hEdef, heA]
    rw [show ((E.toRingEquiv (hs.1.aevalEquiv (MvPolynomial.X A)) :
        Algebra.adjoin k (range ((↑) : t → K)))) = ht.1.aevalEquiv (MvPolynomial.X B) from this,
      ht.1.algebraMap_aevalEquiv]
    simp [hBdef]
  · intro c
    have h1 : algebraMap k K c
        = algebraMap (Algebra.adjoin k (range ((↑) : s → K))) K (algebraMap k _ c) :=
      (IsScalarTower.algebraMap_apply k _ K c)
    rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
    have h2 : E.toRingEquiv (algebraMap k (Algebra.adjoin k (range ((↑) : s → K))) c)
        = algebraMap k (Algebra.adjoin k (range ((↑) : t → K))) c := E.commutes c
    rw [h2, ← IsScalarTower.algebraMap_apply]
    exact h1

end DartLean
