module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Analysis.Real.Cardinality

/-! # `MvPolynomial ℕ ℝ` is a Jacobson ring

`MvPolynomial ℕ ℝ` Jacobson, algebraic-extension helpers.
-/

@[expose] public section

open Cardinal MvPolynomial

namespace DartLean

/-- **Nullstellensatz over an uncountable field, cardinality form.** If `K/k` is a field extension
with `Module.rank k K < #k`, then `K` is algebraic over `k`: otherwise `K` is transcendental over
`k`, and then `Module.rank k K = #K ≥ #k` (`Algebra.Transcendental.rank_eq_cardinalMk`). -/
private theorem isAlgebraic_of_rank_lt {k K : Type} [Field k] [Field K] [Algebra k K]
    (h : Module.rank k K < #k) : Algebra.IsAlgebraic k K := by
  by_contra hK
  rw [← Algebra.transcendental_iff_not_isAlgebraic] at hK
  rw [Algebra.Transcendental.rank_eq_cardinalMk k K] at h
  exact absurd (Cardinal.mk_le_of_injective (algebraMap k K).injective) (not_le.2 h)

/-- The residue field at any maximal ideal of `ℝ[xᵢ : i ∈ σ]`, `σ` countable, is algebraic over
`ℝ`: it is a quotient of a countable-dimensional `ℝ`-vector space (the monomial basis is indexed by
`σ →₀ ℕ`), so its rank is at most `ℵ₀ < 𝔠 = #ℝ`, and `isAlgebraic_of_rank_lt` applies. -/
private theorem isAlgebraic_quotient {σ : Type} [Countable σ] (M : Ideal (MvPolynomial σ ℝ))
    [M.IsMaximal] : Algebra.IsAlgebraic ℝ (MvPolynomial σ ℝ ⧸ M) := by
  let _ : Field (MvPolynomial σ ℝ ⧸ M) := Ideal.Quotient.field M
  refine isAlgebraic_of_rank_lt (k := ℝ) (K := MvPolynomial σ ℝ ⧸ M) ?_
  have h1 : Module.rank ℝ (MvPolynomial σ ℝ ⧸ M) ≤ Module.rank ℝ (MvPolynomial σ ℝ) :=
    (Ideal.Quotient.mkₐ ℝ M).toLinearMap.rank_le_of_surjective Ideal.Quotient.mk_surjective
  rw [MvPolynomial.rank_eq] at h1
  calc Module.rank ℝ (MvPolynomial σ ℝ ⧸ M) ≤ #(σ →₀ ℕ) := h1
    _ ≤ ℵ₀ := Cardinal.mk_le_aleph0
    _ < 𝔠 := Cardinal.aleph0_lt_continuum
    _ = #ℝ := Cardinal.mk_real.symm

/-- `ℝ[x₁,x₂,…]` (countably many indeterminates) is a Jacobson ring. Mathlib's
`MvPolynomial.isJacobsonRing` instance only covers finitely many variables, so we argue directly,
by the Rabinowitsch trick plus the cardinality form of the Nullstellensatz (which is available
because `ℝ` is uncountable while the polynomial ring is countable-dimensional over it).

Given a prime `P` and `f ∉ P`, adjoin one more variable — `ι : ℝ[xᵢ : i ∈ ℕ] → ℝ[xᵢ : i ∈ Option ℕ]`
— and set `J = ι(P) + (ι f · X none - 1)`. Evaluating `X none ↦ (ρ f)⁻¹` in `Frac(R ⧸ P)` shows
`J ≠ ⊤`, so `J` sits inside some maximal `M'`. Its contraction `M = ι⁻¹(M')` contains `P` and
avoids `f` (as `ι f` becomes a unit mod `M'`). Finally `M` is *maximal*: the residue field
`ℝ[xᵢ : i ∈ Option ℕ] ⧸ M'` is algebraic over `ℝ` by `isAlgebraic_quotient`, hence so is the
subring `R ⧸ M`, which is therefore a domain integral over a field, i.e. a field. -/
theorem isJacobsonRing_mvPolynomial_nat_real : IsJacobsonRing (MvPolynomial ℕ ℝ) := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  refine le_antisymm ?_ Ideal.le_jacobson
  intro f hf
  by_contra hfP
  set F := FractionRing (MvPolynomial ℕ ℝ ⧸ P) with hFdef
  set ρ : MvPolynomial ℕ ℝ →+* F :=
    (algebraMap (MvPolynomial ℕ ℝ ⧸ P) F).comp (Ideal.Quotient.mk P) with hρdef
  have hρf : ρ f ≠ 0 := by
    rw [hρdef]
    simp only [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ F),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  set ι : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial (Option ℕ) ℝ := rename Option.some with hιdef
  set φ : MvPolynomial (Option ℕ) ℝ →+* F :=
    eval₂Hom (ρ.comp MvPolynomial.C) (fun o => o.elim (ρ f)⁻¹ fun i => ρ (X i)) with hφdef
  have hcomp : ∀ p, φ (ι p) = ρ p := by
    intro p
    have : φ.comp (ι : MvPolynomial ℕ ℝ →+* _) = ρ := by
      apply MvPolynomial.ringHom_ext <;> intro r <;> simp [hφdef, hιdef]
    exact congrArg (fun g => g p) this
  have hXnone : φ (X none) = (ρ f)⁻¹ := by simp [hφdef]
  set J : Ideal (MvPolynomial (Option ℕ) ℝ) :=
    Ideal.map (ι : MvPolynomial ℕ ℝ →+* _) P ⊔ Ideal.span {ι f * X none - 1} with hJdef
  have hJker : J ≤ RingHom.ker φ := by
    rw [hJdef]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.coe_toRingHom, hcomp p, hρdef]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    · rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, hcomp f, hXnone,
        mul_inv_cancel₀ hρf, sub_self]
  have hJtop : J ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Option ℕ) ℝ) ∈ J := h ▸ Submodule.mem_top
    have h2 := hJker h1
    rw [RingHom.mem_ker, map_one] at h2
    exact one_ne_zero h2
  obtain ⟨M', hM'max, hJM'⟩ := Ideal.exists_le_maximal J hJtop
  have := hM'max
  set M : Ideal (MvPolynomial ℕ ℝ) := M'.comap (ι : MvPolynomial ℕ ℝ →+* _) with hMdef
  have hPM : P ≤ M := fun p hp =>
    Ideal.mem_comap.mpr (hJM' (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp)))
  have hfM : f ∉ M := by
    intro hfm
    have h1 : (ι : MvPolynomial ℕ ℝ →+* _) f ∈ M' := Ideal.mem_comap.mp hfm
    have h2 : ι f * X none - 1 ∈ M' := hJM' (Ideal.mem_sup_right (Ideal.subset_span rfl))
    have h3 : (1 : MvPolynomial (Option ℕ) ℝ) ∈ M' := by
      have h4 := sub_mem (M'.mul_mem_right (X none) h1) h2
      simpa using h4
    exact hM'max.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 isUnit_one)
  have halg : Algebra.IsAlgebraic ℝ (MvPolynomial (Option ℕ) ℝ ⧸ M') := isAlgebraic_quotient M'
  have hinj : Function.Injective (Ideal.quotientMapₐ M' ι le_rfl) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have halg' : Algebra.IsAlgebraic ℝ (MvPolynomial ℕ ℝ ⧸ M) :=
    Algebra.IsAlgebraic.of_injective (Ideal.quotientMapₐ M' ι le_rfl) hinj
  have hMprime : M.IsPrime := hM'max.isPrime.comap _
  have hMmax : M.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField ℝ))
  exact hfM ((sInf_le (show M ∈ {J | P ≤ J ∧ J.IsMaximal} from ⟨hPM, hMmax⟩) : P.jacobson ≤ M) hf)

end DartLean
