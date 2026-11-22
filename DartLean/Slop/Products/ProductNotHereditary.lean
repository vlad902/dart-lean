module

public import DartLean.RingProperties.P_70.Def
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # An infinite product of nonzero rings is not (left) hereditary

For an infinite index type `ι`, a family of nontrivial rings `R i`, and a free (non-principal)
ultrafilter `U` on `ι` (we use `Filter.hyperfilter`), the left ideal
`M_U = {a | a i = 0 for U-almost all i}` of `∏ i, R i` is not projective.

Elementary dual-basis argument (a special case of B. Osofsky, *Noninjective cyclic modules*,
Proc. Amer. Math. Soc. 19 (1968), 1383–1384, First Corollary): if `s : M →ₗ (M →₀ Π R)` splits
`Finsupp.linearCombination`, then for each coordinate `i` some basis element `J i ∈ M` has
`(J i) i ≠ 0` and `(s eᵢ (J i)) i ≠ 0`. If `J` has finite range, then `(J i) i = 0` for
`U`-almost all `i`, absurd. Otherwise pick `i₀, i₁, …` with the `J iₖ` distinct, and let `T` be
the even- or odd-indexed ones, whichever is not in `U`; then the indicator `x` of `T` lies in `M`
and `s x (J iₖ) ≠ 0` for infinitely many `k`, contradicting finiteness of the support. -/

@[expose] public section

namespace DartLean

open Filter

namespace ProductNotHereditary

variable {ι : Type*} [Infinite ι] (R : ι → Type*) [∀ i, Ring (R i)]

/-- The left ideal of elements vanishing `U`-almost everywhere, `U = hyperfilter ι`. -/
def M : Ideal (∀ i, R i) where
  carrier := {a | ∀ᶠ i in (hyperfilter ι : Filter ι), a i = 0}
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb] with i h1 h2
    simp [h1, h2]
  zero_mem' := by simp
  smul_mem' c a ha := by
    filter_upwards [ha] with i h
    simp [h]

theorem single_mem [DecidableEq ι] (i : ι) : (Pi.single i 1 : ∀ i, R i) ∈ M R := by
  have : ∀ᶠ j in (cofinite : Filter ι), j ≠ i := eventually_cofinite_ne i
  have h := hyperfilter_le_cofinite (α := ι) this
  change ∀ᶠ j in (hyperfilter ι : Filter ι), Pi.single i 1 j = (0 : R j)
  filter_upwards [h] with j hj
  simp [hj]

theorem not_projective [∀ i, Nontrivial (R i)] : ¬ Module.Projective (∀ i, R i) (M R) := by
  classical
  rintro ⟨s, hs⟩
  set U := hyperfilter ι
  let e : ι → M R := fun i => ⟨Pi.single i 1, single_mem R i⟩
  -- coordinate formula for the dual basis
  have hcoord : ∀ (x : M R) (i : ι),
      (x : ∀ i, R i) i = ∑ j ∈ (s x).support, (s x j) i * (j : ∀ i, R i) i := by
    intro x i
    have h := congrArg (fun y : M R => (y : ∀ i, R i) i) (hs x)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← h]
    simp [Finset.sum_apply]
  -- Claim A
  have hA : ∀ i, ∃ j ∈ (s (e i)).support, (s (e i) j) i ≠ 0 ∧ (j : ∀ i, R i) i ≠ 0 := by
    intro i
    have h1 := hcoord (e i) i
    have h2 : ((e i : M R) : ∀ i, R i) i = 1 := by simp [e]
    rw [h2] at h1
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    exact ⟨j, hj, fun h => hne (by simp [h]), fun h => hne (by simp [h])⟩
  choose J hJs hJ1 hJ2 using hA
  -- Claim B
  have hB : ∀ (x : M R) (i : ι), (x : ∀ i, R i) i = 1 → (s x (J i)) i ≠ 0 := by
    intro x i hx
    have hex : (Pi.single i 1 : ∀ i, R i) • x = e i := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [e, hx]
      · simp [e, hk]
    have h := congrArg (fun f => (f (J i) : ∀ i, R i) i) (s.map_smul (Pi.single i 1 : ∀ i, R i) x)
    simp only [hex, Finsupp.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.single_eq_same,
      one_mul] at h
    rw [← h]
    exact hJ1 i
  by_cases hfin : (Set.range J).Finite
  · have hall : ∀ j ∈ Set.range J, ∀ᶠ i in (U : Filter ι), (j : ∀ i, R i) i = 0 :=
      fun j _ => j.property
    rw [← eventually_all_finite hfin] at hall
    have : ∀ᶠ i in (U : Filter ι), False := by
      filter_upwards [hall] with i hi
      exact hJ2 i (hi _ ⟨i, rfl⟩)
    exact (this.exists).elim fun _ h => h
  · have hinf : (Set.range J).Infinite := hfin
    let emb := hinf.natEmbedding
    have hpre : ∀ k, ∃ i, J i = (emb k : M R) := fun k => (emb k).property
    choose idx hidx using hpre
    have hinj : Function.Injective (fun k => J (idx k)) := by
      intro a b h
      simp only [hidx] at h
      exact emb.injective (Subtype.ext h)
    let T : ℕ → Set ι := fun b => Set.range (fun m : ℕ => idx (2 * m + b))
    -- not both `T 0` and `T 1` are `U`-large
    have hdisj : ¬ ((∀ᶠ i in (U : Filter ι), i ∈ T 0) ∧ ∀ᶠ i in (U : Filter ι), i ∈ T 1) := by
      rintro ⟨h0, h1⟩
      have : ∀ᶠ i in (U : Filter ι), False := by
        filter_upwards [h0, h1] with i ⟨m, hm⟩ ⟨m', hm'⟩
        have := hinj (show J (idx (2 * m + 0)) = J (idx (2 * m' + 1)) by
          simp only at hm hm'; rw [hm, hm'])
        omega
      exact (this.exists).elim fun _ h => h
    obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ i in (U : Filter ι), i ∉ T b := by
      by_cases h0 : ∀ᶠ i in (U : Filter ι), i ∈ T 0
      · exact ⟨1, Ultrafilter.eventually_not.mpr fun h1 => hdisj ⟨h0, h1⟩⟩
      · exact ⟨0, Ultrafilter.eventually_not.mpr h0⟩
    let x : M R := ⟨fun i => if i ∈ T b then 1 else 0, by
      change ∀ᶠ i in (U : Filter ι), _
      filter_upwards [hb] with i hi
      simp [hi]⟩
    have hmem : ∀ m : ℕ, J (idx (2 * m + b)) ∈ ((s x).support : Set (M R)) := by
      intro m
      have hx : (x : ∀ i, R i) (idx (2 * m + b)) = 1 := by
        simp [x, T]
      have := hB x _ hx
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0; exact this (by rw [h0]; rfl)
    refine Set.infinite_of_injective_forall_mem (α := ℕ) ?_ hmem (s x).support.finite_toSet
    intro m m' h
    have := hinj h
    omega

end ProductNotHereditary

/-- An infinite product of nontrivial rings is not left hereditary. -/
theorem not_P_70_left_pi {ι : Type*} [Infinite ι] (R : ι → Type*) [∀ i, Ring (R i)]
    [∀ i, Nontrivial (R i)] : ¬ P_70.left (∀ i, R i) := fun h =>
  ProductNotHereditary.not_projective R (h _)

end DartLean
