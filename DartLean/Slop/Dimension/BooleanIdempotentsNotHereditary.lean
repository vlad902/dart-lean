module

public import DartLean.RingProperties.P_70.Def
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # A ring with a Boolean family of idempotents indexed by `Set ℕ` is not left hereditary

Generalizes `DartLean.Slop.Products.ProductNotHereditary` (Osofsky's ultrafilter argument).  Let `e : Set ℕ → R`
satisfy `e (S ∩ T) = e S * e T`, `e ∅ = 0` and `e {i} ≠ 0`.  Then the left ideal
`I = {x | ∃ A ∈ hyperfilter ℕ, x * e A = 0}` is not projective. -/

@[expose] public section

namespace DartLean

open Filter

namespace BooleanIdempotents

variable {R : Type*} [Ring R] (e : Set ℕ → R)

/-- The left ideal `{x | ∃ A ∈ U, x * e A = 0}`. -/
def I (h1 : ∀ S T, e (S ∩ T) = e S * e T) : Ideal R where
  carrier := {x | ∃ A ∈ (hyperfilter ℕ : Filter ℕ), x * e A = 0}
  add_mem' := by
    rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
    refine ⟨A ∩ B, inter_mem hA hB, ?_⟩
    have e1 : e (A ∩ B) = e A * e B := h1 A B
    have e2 : e (A ∩ B) = e B * e A := by rw [Set.inter_comm]; exact h1 B A
    have z1 : x * e (A ∩ B) = 0 := by rw [e1, ← mul_assoc, hx, zero_mul]
    have z2 : y * e (A ∩ B) = 0 := by rw [e2, ← mul_assoc, hy, zero_mul]
    rw [add_mul, z1, z2, add_zero]
  zero_mem' := ⟨Set.univ, univ_mem, by simp⟩
  smul_mem' c x := by
    rintro ⟨A, hA, hx⟩
    exact ⟨A, hA, by rw [smul_eq_mul, mul_assoc, hx, mul_zero]⟩

theorem not_projective (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0)
    (h3 : ∀ i, e {i} ≠ 0) : ¬ Module.Projective R (I e h1) := by
  classical
  rintro ⟨s, hs⟩
  set U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
  have hcomm : ∀ S T, e S * e T = e T * e S := fun S T => by
    rw [← h1, ← h1, Set.inter_comm]
  have hidem : ∀ i, e {i} * e {i} = e {i} := fun i => by rw [← h1, Set.inter_self]
  have hne : ∀ i, {j : ℕ | j ≠ i} ∈ U := fun i =>
    hyperfilter_le_cofinite (α := ℕ) (eventually_cofinite_ne i)
  let ε : ℕ → I e h1 := fun i => ⟨e {i}, ⟨{j | j ≠ i}, hne i, by
    rw [← h1, show ({i} : Set ℕ) ∩ {j | j ≠ i} = ∅ by ext; simp +contextual, h2]⟩⟩
  have hcoord : ∀ (x : I e h1),
      (x : R) = ∑ j ∈ (s x).support, (s x j) * (j : R) := by
    intro x
    have h := congrArg (fun y : I e h1 => (y : R)) (hs x)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← h]
    simp
  -- Claim A
  have hA : ∀ i, ∃ j ∈ (s (ε i)).support, (s (ε i) j) * (j : R) * e {i} ≠ 0 := by
    intro i
    have h := hcoord (ε i)
    have h' : ∑ j ∈ (s (ε i)).support, (s (ε i) j) * (j : R) * e {i} = e {i} := by
      rw [← Finset.sum_mul, ← h]
      exact hidem i
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h' ▸ h3 i)
    exact ⟨j, hj, hne⟩
  choose J hJs hJ using hA
  -- Claim B
  have hB : ∀ (x : I e h1) (i : ℕ), e {i} * (x : R) = e {i} → (s x (J i)) ≠ 0 := by
    intro x i hx
    have hex : (e {i}) • x = ε i := Subtype.ext (by
      change e {i} * (x : R) = e {i}
      exact hx)
    have h := congrArg (fun f => f (J i)) (s.map_smul (e {i}) x)
    simp only [hex, Finsupp.smul_apply, smul_eq_mul] at h
    intro h0
    rw [h0, mul_zero] at h
    exact hJ i (by rw [h, zero_mul, zero_mul])
  by_cases hfin : (Set.range J).Finite
  · have hall : ∀ j : Set.range J, ∃ A ∈ U, ((j.val : I e h1) : R) * e A = 0 := fun j => j.val.property
    choose A hAU hAz using hall
    have : Finite (Set.range J) := hfin.to_subtype
    have hint : (⋂ j, A j) ∈ U := Filter.iInter_mem.mpr hAU
    obtain ⟨i, hi⟩ := (Filter.nonempty_of_mem hint)
    have hiA : i ∈ A ⟨J i, ⟨i, rfl⟩⟩ := Set.mem_iInter.mp hi _
    apply hJ i
    have : e {i} = e (A ⟨J i, ⟨i, rfl⟩⟩) * e {i} := by
      rw [← h1, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hiA)]
    have hz := hAz ⟨J i, ⟨i, rfl⟩⟩
    have hz' : (J i : R) * e (A ⟨J i, ⟨i, rfl⟩⟩) = 0 := hz
    calc (s (ε i) (J i)) * (J i : R) * e {i}
        = (s (ε i) (J i)) * (J i : R) * (e (A ⟨J i, ⟨i, rfl⟩⟩) * e {i}) := by rw [← this]
      _ = (s (ε i) (J i)) * ((J i : R) * e (A ⟨J i, ⟨i, rfl⟩⟩)) * e {i} := by
        simp only [mul_assoc]
      _ = 0 := by rw [hz']; simp
  · have hinf : (Set.range J).Infinite := hfin
    let emb := hinf.natEmbedding
    have hpre : ∀ k, ∃ i, J i = (emb k : I e h1) := fun k => (emb k).property
    choose idx hidx using hpre
    have hinj : Function.Injective (fun k => J (idx k)) := by
      intro a b h
      simp only [hidx] at h
      exact emb.injective (Subtype.ext h)
    let T : ℕ → Set ℕ := fun b => Set.range (fun m : ℕ => idx (2 * m + b))
    have hdisj : ¬ (T 0 ∈ U ∧ T 1 ∈ U) := by
      rintro ⟨h0, h1'⟩
      obtain ⟨i, ⟨m, hm⟩, ⟨m', hm'⟩⟩ := Filter.nonempty_of_mem (inter_mem h0 h1')
      have := hinj (show J (idx (2 * m + 0)) = J (idx (2 * m' + 1)) by
        simp only at hm hm'; rw [hm, hm'])
      omega
    obtain ⟨b, hb⟩ : ∃ b, (T b)ᶜ ∈ U := by
      by_cases h0 : T 0 ∈ U
      · exact ⟨1, Ultrafilter.compl_mem_iff_notMem.mpr fun h1' => hdisj ⟨h0, h1'⟩⟩
      · exact ⟨0, Ultrafilter.compl_mem_iff_notMem.mpr h0⟩
    let x : I e h1 := ⟨e (T b), ⟨(T b)ᶜ, hb, by rw [← h1, Set.inter_compl_self, h2]⟩⟩
    have hmem : ∀ m : ℕ, J (idx (2 * m + b)) ∈ ((s x).support : Set (I e h1)) := by
      intro m
      have hx : e {idx (2 * m + b)} * (x : R) = e {idx (2 * m + b)} := by
        change e _ * e (T b) = _
        rw [← h1]
        congr 1
        exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ⟨m, rfl⟩)
      simpa [Finsupp.mem_support_iff] using hB x _ hx
    refine Set.infinite_of_injective_forall_mem (α := ℕ) ?_ hmem (s x).support.finite_toSet
    intro m m' h
    have := hinj h
    omega

end BooleanIdempotents

/-- A ring with a `Set ℕ`-indexed Boolean family of idempotents `e` with `e {i} ≠ 0` is not
left hereditary. -/
theorem not_P_70_left_of_booleanIdempotents {R : Type*} [Ring R] (e : Set ℕ → R)
    (h1 : ∀ S T, e (S ∩ T) = e S * e T) (h2 : e ∅ = 0) (h3 : ∀ i, e {i} ≠ 0) :
    ¬ P_70.left R := fun h =>
  BooleanIdempotents.not_projective e h1 h2 h3 (h _)

end DartLean
