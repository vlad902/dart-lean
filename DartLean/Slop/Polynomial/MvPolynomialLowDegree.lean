module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

open MvPolynomial

namespace DartLean

universe u v

variable {σ : Type u} {K : Type v} [CommRing K]

/-! # Low-degree filtration of a multivariate polynomial ring

For the ACCP arguments about `RING_000212` and `RING_000214` one needs the elementary half of
the theory of graded quotients: if `I` is a *homogeneous* ideal of `K[X_i : i ∈ σ]` and `J` is
the irrelevant ideal `(X_i : i ∈ σ)`, then

    ⋂ₙ (Jⁿ + I) = I.

This is the separation statement that makes the `J`-adic order of `K[X]/I` a genuine order
function (finite on nonzero elements).  The proof is the obvious one: `Jⁿ` only contains
polynomials all of whose monomials have total degree `≥ n` (`lowDegIdeal`), so for `n` past the
total degree of `F` every homogeneous component of `F` is a homogeneous component of the
`I`-part, and homogeneous components of elements of a homogeneous ideal stay in the ideal. -/

/-- The ideal of polynomials all of whose monomials have total degree at least `n`. -/
def lowDegIdeal (σ : Type u) (K : Type v) [CommRing K] (n : ℕ) : Ideal (MvPolynomial σ K) where
  carrier := {f | ∀ d ∈ f.support, n ≤ d.degree}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro a b ha hb d hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  smul_mem' := by
    classical
    intro c a ha d hd
    rw [smul_eq_mul] at hd
    obtain ⟨d₁, -, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul c a hd)
    exact le_trans (ha d₂ hd₂) (by simp)

theorem mem_lowDegIdeal {n : ℕ} {f : MvPolynomial σ K} :
    f ∈ lowDegIdeal σ K n ↔ ∀ d ∈ f.support, n ≤ d.degree := Iff.rfl

theorem lowDegIdeal_zero : lowDegIdeal σ K 0 = ⊤ := by
  ext f; simp [mem_lowDegIdeal]

/-- The low-degree filtration is multiplicative. -/
theorem lowDegIdeal_mul_le (a b : ℕ) :
    lowDegIdeal σ K a * lowDegIdeal σ K b ≤ lowDegIdeal σ K (a + b) := by
  classical
  rw [Ideal.mul_le]
  intro r hr s hs d hd
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r s hd)
  have := Nat.add_le_add (hr d₁ hd₁) (hs d₂ hd₂)
  simpa using this

/-- The irrelevant ideal sits in the first step of the filtration. -/
theorem span_X_le_lowDegIdeal :
    Ideal.span (Set.range (X : σ → MvPolynomial σ K)) ≤ lowDegIdeal σ K 1 := by
  classical
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩ d hd
  rcases subsingleton_or_nontrivial K with hK | hK
  · simp [Subsingleton.elim (X i : MvPolynomial σ K) 0] at hd
  · rw [MvPolynomial.support_X] at hd
    simp [Finset.mem_singleton.mp hd]

/-- `Jⁿ` only contains polynomials whose monomials all have total degree `≥ n`. -/
theorem span_X_pow_le_lowDegIdeal (n : ℕ) :
    (Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ n ≤ lowDegIdeal σ K n := by
  induction n with
  | zero => simp [lowDegIdeal_zero]
  | succ n ih =>
      rw [pow_succ]
      calc (Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ n
              * Ideal.span (Set.range (X : σ → MvPolynomial σ K))
          ≤ lowDegIdeal σ K n * lowDegIdeal σ K 1 := Ideal.mul_mono ih span_X_le_lowDegIdeal
        _ ≤ lowDegIdeal σ K (n + 1) := lowDegIdeal_mul_le _ _

theorem homogeneousComponent_eq_zero_of_mem_lowDegIdeal {n j : ℕ} (hj : j < n)
    {f : MvPolynomial σ K} (hf : f ∈ lowDegIdeal σ K n) : homogeneousComponent j f = 0 :=
  homogeneousComponent_eq_zero' j f fun d hd => by
    have := hf d hd
    omega

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Separation.**  If `I` is homogeneous, then `⋂ₙ (Jⁿ + I) = I`, where `J = (X_i : i ∈ σ)` is
the irrelevant ideal.  Only the nontrivial inclusion is stated. -/
theorem mem_of_forall_mem_sup_span_X_pow {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) {F : MvPolynomial σ K}
    (hF : ∀ n, F ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ n ⊔ I) : F ∈ I := by
  obtain ⟨G, hG, H, hH, hGH⟩ := Submodule.mem_sup.mp (hF (F.totalDegree + 1))
  have hGlow : G ∈ lowDegIdeal σ K (F.totalDegree + 1) :=
    span_X_pow_le_lowDegIdeal _ hG
  have key : ∀ j < F.totalDegree + 1, homogeneousComponent j F ∈ I := by
    intro j hj
    have hGj : homogeneousComponent j G = 0 :=
      homogeneousComponent_eq_zero_of_mem_lowDegIdeal hj hGlow
    have : homogeneousComponent j F = homogeneousComponent j H := by
      rw [← hGH, map_add, hGj, zero_add]
    rw [this]
    exact homogeneousComponent_mem_of_mem hI hH j
  rw [← sum_homogeneousComponent F]
  exact Ideal.sum_mem _ fun j hj => key j (Finset.mem_range.mp hj)

/-! ## Translated gradings

`RING_000212`'s defining ideal `I = (A_k(B_n − 1) : n ≥ k)` is *not* homogeneous, but it becomes
homogeneous after the translation `B_n ↦ B_n + 1`, which is exactly the statement that it is
homogeneous for the grading centred at the point `Q` cuts out.  `shiftEquiv` is that translation
and `mem_of_forall_mem_sup_span_shifted` transports the separation statement across it. -/

/-- The translation `X i ↦ X i + C (c i)` of `K[X]`, as an algebra map. -/
noncomputable def translateHom (c : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => X i + C (c i)

@[simp] theorem translateHom_X (c : σ → K) (i : σ) : translateHom c (X i) = X i + C (c i) :=
  aeval_X _ i

@[simp] theorem translateHom_C (c : σ → K) (a : K) : translateHom c (C a) = C a :=
  aeval_C _ a

theorem translateHom_comp_translateHom (c : σ → K) :
    (translateHom c).comp (translateHom (-c)) = AlgHom.id K (MvPolynomial σ K) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp

theorem translateHom_bijective (c : σ → K) : Function.Bijective (translateHom c) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨translateHom (-c), fun x => ?_, fun x => ?_⟩
  · have := congrArg (fun f : MvPolynomial σ K →ₐ[K] MvPolynomial σ K => f x)
      (translateHom_comp_translateHom (-c))
    simpa using this
  · have := congrArg (fun f : MvPolynomial σ K →ₐ[K] MvPolynomial σ K => f x)
      (translateHom_comp_translateHom c)
    simpa using this

theorem map_translateHom_span_shifted (c : σ → K) :
    Ideal.map (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K)
        (Ideal.span (Set.range fun i => X i - C (c i)))
      = Ideal.span (Set.range (X : σ → MvPolynomial σ K)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun i => ?_))
  simp

/-- **Separation for a translated-homogeneous ideal.**  If `I` becomes homogeneous after the
translation `X i ↦ X i + C (c i)`, then `⋂ₙ (J_cⁿ + I) = I` for `J_c = (X i − C (c i) : i ∈ σ)`,
the maximal ideal of the translated origin. -/
theorem mem_of_forall_mem_sup_span_shifted (c : σ → K) {I : Ideal (MvPolynomial σ K)}
    (hI : (Ideal.map (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K) I).IsHomogeneous
      (homogeneousSubmodule σ K))
    {F : MvPolynomial σ K}
    (hF : ∀ n, F ∈ (Ideal.span (Set.range fun i => X i - C (c i))) ^ n ⊔ I) : F ∈ I := by
  have hmem : translateHom c F ∈
      Ideal.map (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K) I := by
    refine mem_of_forall_mem_sup_span_X_pow hI fun n => ?_
    have hn := Ideal.mem_map_of_mem (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K) (hF n)
    rwa [Ideal.map_sup, Ideal.map_pow, map_translateHom_span_shifted] at hn
  have hcomap : F ∈ Ideal.comap (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K)
      (Ideal.map (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K) I) := hmem
  rwa [Ideal.comap_map_of_bijective (translateHom c : MvPolynomial σ K →+* MvPolynomial σ K)
    (translateHom_bijective c)] at hcomap

end DartLean
