module

public import DartLean.Slop.Radicals.LocalRingBasic
public import Mathlib.Algebra.Module.Projective

@[expose] public section

universe u

namespace DartLean

/-! # Minimal generating families and projective modules over a noncommutative local ring

For a (noncommutative, Mathlib `IsLocalRing`) local ring `R`:

* `IsMinGen g` — `g : Fin n → P` generates `P` and no family of fewer than `n` elements does;
  `exists_isMinGen` for a finitely generated `P`.
* `not_isUnit_of_relation` — **every relation `∑ vᵢ gᵢ = 0` among a minimal generating family has
  all coefficients in the Jacobson radical** (a unit coefficient would make `gᵢ` redundant).
* `exists_linearEquiv_pi_of_projective` — **a finitely generated projective module over a local
  ring is free** (Chatters–Hajarnavis, *Rings with Chain Conditions*, Cor. 10.3; Lam, *First
  Course*, (19.29)): the kernel `K` of `Rⁿ → P` (minimal `n`) is a direct summand lying in `J Rⁿ`,
  so `K ≤ J • K` and Nakayama gives `K = 0`. -/

variable {R : Type u} [Ring R] {P : Type u} [AddCommGroup P] [Module R P]

/-- `g` is a generating family of `P` of minimal length. -/
def IsMinGen {n : ℕ} (g : Fin n → P) : Prop :=
  Submodule.span R (Set.range g) = ⊤ ∧
    ∀ m < n, ∀ g' : Fin m → P, Submodule.span R (Set.range g') ≠ ⊤

theorem exists_isMinGen [Module.Finite R P] : ∃ n, ∃ g : Fin n → P, IsMinGen (R := R) g := by
  classical
  have hex : ∃ n, ∃ g : Fin n → P, Submodule.span R (Set.range g) = ⊤ := Module.Finite.exists_fin
  refine ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec,
    fun m hm g' hg' ↦ Nat.find_min hex hm ⟨g', hg'⟩⟩

/-- **Coefficients of a relation among a minimal generating family are non-units.** -/
theorem not_isUnit_of_relation {n : ℕ} {g : Fin n → P} (hg : IsMinGen (R := R) g)
    (v : Fin n → R) (hv : ∑ i, v i • g i = 0) (i : Fin n) : ¬ IsUnit (v i) := by
  rintro ⟨u, hu⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  apply hg.2 m (Nat.lt_succ_self m) (g ∘ i.succAbove)
  set S := Submodule.span R (Set.range (g ∘ i.succAbove))
  have hgi : g i ∈ S := by
    rw [Fin.sum_univ_succAbove _ i] at hv
    have hw : (↑u⁻¹ : R) * v i = 1 := by rw [← hu, Units.inv_mul]
    have h2 := congrArg (fun x ↦ (↑u⁻¹ : R) • x) hv
    simp only [smul_add, smul_smul, hw, one_smul, smul_zero] at h2
    have : g i = -((↑u⁻¹ : R) • ∑ j, v (i.succAbove j) • g (i.succAbove j)) :=
      eq_neg_of_add_eq_zero_left h2
    rw [this]
    refine S.neg_mem (S.smul_mem _ (S.sum_mem fun j _ ↦ S.smul_mem _ ?_))
    exact Submodule.subset_span ⟨j, rfl⟩
  refine eq_top_iff.mpr (hg.1 ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨j, rfl⟩
  · exact h ▸ hgi
  · exact Submodule.subset_span ⟨j, rfl⟩

variable [IsLocalRing R]

/-- **A finitely generated projective module over a local ring is free.** -/
theorem exists_linearEquiv_pi_of_projective [Module.Finite R P] [Module.Projective R P] :
    ∃ n, Nonempty (P ≃ₗ[R] (Fin n → R)) := by
  classical
  obtain ⟨n, g, hg⟩ := exists_isMinGen (R := R) (P := P)
  let π : (Fin n → R) →ₗ[R] P := Fintype.linearCombination R g
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hg.1
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let q : (Fin n → R) →ₗ[R] (Fin n → R) := LinearMap.id - s ∘ₗ π
  have hqK : ∀ v, q v ∈ LinearMap.ker π := fun v ↦ by
    have := congrArg (fun f ↦ f (π v)) hs
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
    simp [q, this]
  have hqv : ∀ v ∈ LinearMap.ker π, q v = v := fun v hv ↦ by
    simp [q, LinearMap.mem_ker.mp hv]
  have hrange : LinearMap.range q = LinearMap.ker π :=
    le_antisymm (LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun v _ ↦ hqK v))
      fun v hv ↦ ⟨v, hqv v hv⟩
  have hfg : (LinearMap.ker π).FG := by
    rw [← hrange, LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map q
  have hK : LinearMap.ker π = ⊥ := by
    refine Submodule.FG.eq_bot_of_le_jacobson_smul hfg fun v hv ↦ ?_
    have hrel : ∑ i, v i • g i = 0 := by
      have := LinearMap.mem_ker.mp hv
      simpa [π, Fintype.linearCombination_apply] using this
    have hv' : v = ∑ i, v i • q (Pi.single i 1) := by
      conv_lhs => rw [← hqv v hv, show v = ∑ i, v i • (Pi.single i (1 : R) : Fin n → R) by
        ext j; simp [Pi.single_apply]]
      simp [map_sum]
    rw [hv']
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul
      (IsLocalRing.mem_jacobson_of_not_isUnit (not_isUnit_of_relation hg v hrel i)) (hqK _)
  exact ⟨n, ⟨(LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp hK, hπ⟩).symm⟩⟩

end DartLean
