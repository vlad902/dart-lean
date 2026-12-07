module

public import DartLean.Slop.RingTheorems.T_101284

@[expose] public section

/-! # Finite relations over a right chain, left duo ring

Choose the pivot by its principal **right** ideal. Entries in its row are
right multiples of it; left duo makes the entries in its column left
multiples as well. This is the local matrix argument behind the serial
decomposition of finitely presented modules. -/

namespace DartLean.T101467

open MulOpposite DuoChainFPF

variable {R : Type*} [Ring R] [Nontrivial R]

theorem exists_unit_solution (hduo : P_84.left R) (hchain : P_76.right R) :
    ∀ (n p : ℕ) (A : Fin p → Fin n → R),
      (∀ r : R, (∀ v : Fin n → R, r • v ∈ Submodule.span R (Set.range A)) → r = 0) →
      ∃ y : Fin n → R, (∀ k, ∑ j, A k j * y j = 0) ∧ ∃ i, IsUnit (y i) := by
  have hleft := P_76_left_of_duo hduo hchain
  intro n
  induction n with
  | zero =>
    intro p A hA
    exact absurd (hA 1 fun v => by
      rw [Subsingleton.elim v 0, smul_zero]; exact Submodule.zero_mem _) one_ne_zero
  | succ n ih =>
    intro p A hA
    by_cases hz : ∀ k j, A k j = 0
    · exact ⟨Pi.single 0 1, fun k => by simp [hz], 0, by simp⟩
    simp only [not_forall] at hz
    obtain ⟨k₁, j₁, hk₁⟩ := hz
    have : Nonempty (Fin p × Fin (n + 1)) := ⟨(k₁, j₁)⟩
    obtain ⟨⟨k₀, j₀⟩, hmax⟩ :=
      exists_max_of_chain hchain (fun kj : Fin p × Fin (n + 1) => Ideal.span {op (A kj.1 kj.2)})
    let a := A k₀ j₀
    have hent (k : Fin p) (j : Fin (n + 1)) : ∃ t, a * t = A k j := by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hmax (k, j) (Ideal.mem_span_singleton_self _))
      exact ⟨t.unop, congrArg unop ht⟩
    have hcol (k : Fin p) : ∃ t, t * a = A k j₀ := by
      obtain ⟨t, ht⟩ := hent k j₀
      exact Ideal.mem_span_singleton'.mp (ht ▸ DartLean.DuoDistributive.mul_mem_span_of_duo hduo a t)
    choose r hr using hcol
    choose c hc using fun u : Fin n => hent k₀ (j₀.succAbove u)
    let B : Fin p → Fin n → R := fun k u => A k (j₀.succAbove u) - r k * A k₀ (j₀.succAbove u)
    let w : Fin (n + 1) → R := Fin.insertNth j₀ 1 c
    have hw : a • w = A k₀ := by
      funext j
      refine Fin.succAboveCases j₀ (by simp [w, a]) (fun u => by simp [w, hc u]) j
    -- The annihilator of the residual presentation meets the pivot ideal trivially.
    have key (s : R) (hs : s ∈ Ideal.span {a}) (hsB : s ∈ annQ (Submodule.span R (Set.range B))) :
        s ∈ annQ (Submodule.span R (Set.range A)) := by
      intro v
      let v' := v - v j₀ • w
      have hv' : v' j₀ = 0 := by simp [v', w]
      have hv : s • v = (s * v j₀) • w + s • v' := by
        dsimp [v']
        rw [smul_sub, smul_smul]
        abel
      rw [hv]
      refine Submodule.add_mem _ ?_ ?_
      · have := hduo (Ideal.span {a})
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (Ideal.mul_mem_right (v j₀) _ hs)
        rw [← ht, mul_smul, hw]
        exact Submodule.smul_mem _ t (Submodule.subset_span ⟨k₀, rfl⟩)
      · obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
          (hsB (fun u => v' (j₀.succAbove u)))
        have heq : s • v' = ∑ k, d k • (A k - r k • A k₀) := by
          funext j
          refine Fin.succAboveCases j₀ ?_ (fun u => ?_) j
          · simp only [Pi.smul_apply, smul_eq_mul, hv', mul_zero, Finset.sum_apply,
              Pi.sub_apply, hr, ← show a = A k₀ j₀ from rfl, sub_self]
            simp
          · have hu := congrFun hd u
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B] at hu
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply]
            rw [← hu]
        rw [heq]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₀, rfl⟩))
    have ha0 : a ≠ 0 := by
      obtain ⟨t, ht⟩ := hent k₁ j₁
      intro h
      exact hk₁ (by rw [← ht, h, zero_mul])
    have hB (s : R) (hs : ∀ v : Fin n → R, s • v ∈ Submodule.span R (Set.range B)) :
        s = 0 := by
      rcases hleft (Ideal.span {a}) (annQ (Submodule.span R (Set.range B))) with h | h
      · exact absurd (hA a (key a (Ideal.mem_span_singleton_self a)
          (h (Ideal.mem_span_singleton_self a)))) ha0
      · exact hA s (key s (h hs) hs)
    obtain ⟨y, hy, i, hi⟩ := ih p B hB
    refine ⟨Fin.insertNth j₀ (-(∑ u, c u * y u)) y, fun k => ?_, j₀.succAbove i, by simpa⟩
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hBk := hy k
    simp only [B, sub_mul, Finset.sum_sub_distrib, ← hc, mul_assoc, ← Finset.mul_sum] at hBk
    rw [← hr k, sub_eq_zero.mp hBk, mul_neg, mul_assoc, neg_add_cancel]

theorem exists_one_solution (hduo : P_84.left R) (hchain : P_76.right R) {n : ℕ}
    (s : Finset (Fin n → R))
    (hs : ∀ r : R, (∀ v : Fin n → R, r • v ∈ Submodule.span R (s : Set (Fin n → R))) → r = 0) :
    ∃ y : Fin n → R, (∀ v ∈ s, ∑ j, v j * y j = 0) ∧ ∃ i, y i = 1 := by
  let A : Fin s.card → Fin n → R := fun k => (s.equivFin.symm k : Fin n → R)
  have hrange : Set.range A = (s : Set (Fin n → R)) := by
    ext v
    refine ⟨?_, fun hv => ⟨s.equivFin ⟨v, hv⟩, by simp [A]⟩⟩
    rintro ⟨k, rfl⟩
    exact (s.equivFin.symm k).property
  obtain ⟨y, hy, i, ⟨u, hu⟩⟩ :=
    exists_unit_solution hduo hchain n s.card A (by rw [hrange]; exact hs)
  refine ⟨fun j => y j * ↑u⁻¹, fun v hv => ?_, i, by simp [← hu]⟩
  obtain ⟨k, rfl⟩ : ∃ k, A k = v := by rw [← Set.mem_range, hrange]; exact hv
  simp only [← mul_assoc, ← Finset.sum_mul, hy, zero_mul]

end DartLean.T101467
