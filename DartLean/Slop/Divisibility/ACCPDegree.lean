module

public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

namespace DartLean

/-! # ACC on principal left ideals from an additive degree

If a ring without zero divisors carries a degree `deg : R → ℕ` with `deg (xy) = deg x + deg y`
for nonzero `x, y`, and every nonzero element of degree `0` is a unit, then `R` has ACC on
principal left ideals: in a chain `Ra₀ ⊆ Ra₁ ⊆ ⋯`, `aₙ = tₙ aₙ₊₁`, the degrees of the `aₙ`
eventually stop dropping, after which every `tₙ` has degree `0`, so is a unit. -/

namespace ACCPDegree

universe u

theorem P_88_left_of_degree {R : Type u} [Ring R] (deg : R → ℕ)
    (hmul : ∀ x y : R, x ≠ 0 → y ≠ 0 → x * y ≠ 0 ∧ deg (x * y) = deg x + deg y)
    (hunit : ∀ x : R, x ≠ 0 → deg x = 0 → IsUnit x) : P_88.left R := by
  change WellFoundedGT {I : Ideal R // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have hgen : ∀ n, ∃ g : R, (c n).val = Ideal.span {g} := fun n =>
    @Submodule.IsPrincipal.principal _ _ _ _ _ (c n).val (c n).property
  choose a ha using hgen
  have hstep : ∀ n, ∃ s : R, a n = s * a (n + 1) := fun n => by
    have hmem : a n ∈ (c (n + 1)).val :=
      c.monotone (Nat.le_succ n) (by rw [ha n]; exact Ideal.subset_span rfl)
    rw [ha (n + 1)] at hmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨s, hs.symm⟩
  choose t ht using hstep
  suffices H : ∃ n0, ∀ m ≥ n0, a m ∈ Ideal.span {a n0} by
    obtain ⟨n0, hn0⟩ := H
    refine ⟨n0, fun m hm => Subtype.ext (le_antisymm (c.monotone hm) ?_)⟩
    change (c m).val ≤ (c n0).val
    rw [ha m, ha n0, Ideal.span_le, Set.singleton_subset_iff]
    exact hn0 m hm
  by_cases hz : ∀ n, a n = 0
  · exact ⟨0, fun m _ => by rw [hz m]; exact zero_mem _⟩
  push Not at hz
  obtain ⟨N, hN⟩ := hz
  have hne : ∀ k, a (N + k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact hN
    | succ k ih =>
      intro h0
      apply ih
      rw [ht (N + k), show N + k + 1 = N + (k + 1) from rfl, h0, mul_zero]
  have htne : ∀ k, t (N + k) ≠ 0 := fun k h0 => hne k (by rw [ht (N + k), h0, zero_mul])
  set D : ℕ → ℕ := fun k => deg (a (N + k)) with hDdef
  have hD : ∀ k, D k = deg (t (N + k)) + D (k + 1) := fun k => by
    simp only [hDdef]
    rw [← (hmul _ _ (htne k) (hne (k + 1))).2, show N + (k + 1) = N + k + 1 from rfl,
      ← ht (N + k)]
  obtain ⟨k0, hk0⟩ : ∃ k0, ∀ k ≥ k0, D k = D k0 :=
    (WellFoundedLT.antitone_chain_condition (f := D) (antitone_nat_of_succ_le fun k => by
      rw [hD k]; omega)).imp fun _ h k hk => (h k hk).symm
  have htu : ∀ j, IsUnit (t (N + k0 + j)) := fun j => by
    refine hunit _ (by simpa [add_assoc] using htne (k0 + j)) ?_
    have h1 := hD (k0 + j)
    have h2 := hk0 (k0 + j) (by omega)
    have h3 := hk0 (k0 + j + 1) (by omega)
    rw [show N + (k0 + j) = N + k0 + j by omega] at h1
    omega
  refine ⟨N + k0, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = N + k0 + j := ⟨m - (N + k0), by omega⟩
  induction j with
  | zero => exact Ideal.subset_span rfl
  | succ j ih =>
    obtain ⟨u, hu⟩ := htu j
    have hnext : a (N + k0 + (j + 1)) = (↑u⁻¹ : R) * a (N + k0 + j) := by
      rw [ht (N + k0 + j), ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rfl
    rw [hnext]
    exact Ideal.mul_mem_left _ _ (ih (by omega))

end ACCPDegree

end DartLean
