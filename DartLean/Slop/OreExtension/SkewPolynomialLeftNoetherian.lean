module

public import DartLean.Slop.OreExtension.SkewPolynomialPrimitive

@[expose] public section

/-! # A Hilbert basis theorem for `R[Y; α]` when `c ∈ R·α(c)`

Let `R` be left Noetherian and `α` an endomorphism with `c ∈ R α(c)` for every `c ∈ R` (e.g. `α(c)`
associated to `c` in a commutative domain).  Then `R[Y; α]` is left Noetherian
(`isNoetherianRing_of_mem_span_phi`).

For a left ideal `I` let `L_k(I) = {coeff f k : f ∈ I, deg f ≤ k}`, a left ideal of `R`.
`Y·f` shows `α(L_k) ⊆ L_{k+1}`, hence `L_k ⊆ R α(L_k) ⊆ L_{k+1}`; the chain stops at some `N`.
The degree-`≤ N` part of `I` is a submodule of `R^{N+1}`, so finitely generated over `R`, and it
generates `I`: an element of degree `n > N` with top coefficient `c ∈ L_n = L_N` is reduced by
`e Yⁿ⁻ᴺ g`, where `g ∈ I` has degree `≤ N` and `N`-th coefficient `c`, and `c = e αⁿ⁻ᴺ(c)`.

This is the (LN) argument for Bergman's ring `RING_000073`. -/

namespace DartLean

namespace SkewLeftNoetherian

open _root_.SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

theorem exists_eq_mul_iterate (h : ∀ c : R, ∃ u, c = u * (φ : R →+* R) c) (m : ℕ) (c : R) :
    ∃ e, c = e * (⇑(φ : R →+* R))^[m] c := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨u, hu⟩ := h ((⇑(φ : R →+* R))^[m] c)
    refine ⟨e * u, ?_⟩
    rw [Function.iterate_succ_apply', mul_assoc, ← hu, ← he]

/-- The `k`-th coefficients of the degree-`≤ k` elements of `I`. -/
noncomputable def L (I : Ideal (SkewPolynomial R)) (k : ℕ) : Ideal R where
  carrier := {c | ∃ f ∈ I, DartLean.SkewPolynomial.natDegree f ≤ k ∧ coeff f k = c}
  add_mem' := by
    rintro _ _ ⟨f, hf, hfd, rfl⟩ ⟨g, hg, hgd, rfl⟩
    exact ⟨f + g, I.add_mem hf hg,
      (DartLean.SkewPolynomial.natDegree_add_le f g).trans (max_le hfd hgd), coeff_add f g k⟩
  zero_mem' := ⟨0, I.zero_mem, by simp [DartLean.SkewPolynomial.natDegree], by simp⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, hfd, rfl⟩
    refine ⟨C c * f, I.mul_mem_left _ hf, ?_, DartLean.SkewPolynomial.coeff_C_mul c f k⟩
    rw [← monomial_zero_left]
    exact (DartLean.SkewPolynomial.natDegree_monomial_mul_le 0 c f).trans (by omega)

theorem L_mono (h : ∀ c : R, ∃ u, c = u * (φ : R →+* R) c) (I : Ideal (SkewPolynomial R)) :
    Monotone (L I) := by
  refine monotone_nat_of_le_succ fun k c ⟨f, hf, hfd, hfc⟩ => ?_
  obtain ⟨u, hu⟩ := h c
  have hX : (φ : R →+* R) c ∈ L I (k + 1) := by
    refine ⟨X * f, I.mul_mem_left _ hf, ?_, ?_⟩
    · rw [← monomial_one_one_eq_X]
      exact (DartLean.SkewPolynomial.natDegree_monomial_mul_le 1 1 f).trans (by omega)
    · rw [DartLean.SkewPolynomial.coeff_X_mul_succ, hfc]
  rw [hu]
  exact (L I (k + 1)).mul_mem_left u hX

/-- The degree-`≤ N` part of `I`, as a left `R`-submodule. -/
noncomputable def lowPart (I : Ideal (SkewPolynomial R)) (N : ℕ) :
    Submodule R (SkewPolynomial R) where
  carrier := {f | f ∈ I ∧ DartLean.SkewPolynomial.natDegree f ≤ N}
  add_mem' hf hg := ⟨I.add_mem hf.1 hg.1,
    (DartLean.SkewPolynomial.natDegree_add_le _ _).trans (max_le hf.2 hg.2)⟩
  zero_mem' := ⟨I.zero_mem, by simp [DartLean.SkewPolynomial.natDegree]⟩
  smul_mem' c f hf := by
    refine ⟨?_, (DartLean.SkewPolynomial.natDegree_smul_le c f).trans hf.2⟩
    rw [DartLean.SkewPolynomial.smul_eq_C_mul]
    exact I.mul_mem_left _ hf.1

/-- **Hilbert basis theorem for `R[Y; α]` with `c ∈ R α(c)`.** -/
theorem isNoetherianRing_of_mem_span_phi [IsNoetherianRing R]
    (h : ∀ c : R, ∃ u, c = u * (φ : R →+* R) c) : IsNoetherianRing (SkewPolynomial R) := by
  classical
  refine ⟨fun I => ?_⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨L I, L_mono h I⟩
  simp only [OrderHom.coe_mk] at hN
  have hnoeth : IsNoetherian R (DartLean.SkewPolynomial.degreeLE (R := R) N) :=
    isNoetherian_of_linearEquiv (DartLean.SkewPolynomial.degreeLEEquiv N)
  obtain ⟨G, hG⟩ := isNoetherian_submodule.mp hnoeth (lowPart I N) fun f hf => hf.2
  have hspan : ∀ f ∈ Submodule.span R (G : Set (SkewPolynomial R)), f ∈ Ideal.span (G : Set _) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span hx
    | zero => exact Ideal.zero_mem _
    | add x y _ _ hx hy => exact Ideal.add_mem _ hx hy
    | smul c x _ hx =>
      rw [DartLean.SkewPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hx
  have hbase : ∀ f ∈ I, DartLean.SkewPolynomial.natDegree f ≤ N → f ∈ Ideal.span (G : Set _) :=
    fun f hf hfd => hspan f (hG ▸ ⟨hf, hfd⟩)
  have key : ∀ n, ∀ f ∈ I, DartLean.SkewPolynomial.natDegree f ≤ n →
      f ∈ Ideal.span (G : Set _) := by
    intro n
    induction n with
    | zero => exact fun f hf hfd => hbase f hf (by omega)
    | succ k ih =>
      intro f hf hfd
      by_cases hkN : k + 1 ≤ N
      · exact hbase f hf (by omega)
      have hc : coeff f (k + 1) ∈ L I N := by
        rw [hN (k + 1) (by omega)]
        exact ⟨f, hf, hfd, rfl⟩
      obtain ⟨g, hg, hgd, hgc⟩ := hc
      obtain ⟨e, he⟩ := exists_eq_mul_iterate h (k + 1 - N) (coeff f (k + 1))
      set f' := f - monomial (k + 1 - N) e * g with hf'
      have hf'I : f' ∈ I := I.sub_mem hf (Ideal.mul_mem_left I _ hg)
      have hf'd : DartLean.SkewPolynomial.natDegree f' ≤ k := by
        rw [DartLean.SkewPolynomial.natDegree_le_iff]
        intro m hm
        rw [hf', coeff_sub, DartLean.SkewPolynomial.coeff_monomial_mul, ite_eq_left (by omega)]
        rcases Nat.eq_or_lt_of_le (show k + 1 ≤ m by omega) with rfl | hm'
        · rw [show k + 1 - (k + 1 - N) = N by omega, hgc, ← he, sub_self]
        · rw [DartLean.SkewPolynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega),
            DartLean.SkewPolynomial.coeff_eq_zero_of_natDegree_lt (p := g) (n := m - (k + 1 - N))
              (by omega), iterate_map_zero, mul_zero, sub_zero]
      have hfeq : f = f' + monomial (k + 1 - N) e * g := by rw [hf']; abel
      rw [hfeq]
      exact Ideal.add_mem _ (ih f' hf'I hf'd)
        (Ideal.mul_mem_left _ _ (hbase g hg hgd))
  refine ⟨G, le_antisymm ?_ fun f hf => key _ f hf le_rfl⟩
  rw [Ideal.span_le]
  intro x hx
  exact (hG ▸ Submodule.subset_span hx : x ∈ lowPart I N).1

end SkewLeftNoetherian

end DartLean
