module

public import DartLean.Slop.Triangular.TriangularSerial
public import DartLean.Slop.ChainConditions.GoldieDimension

@[expose] public section

namespace DartLean

/-! # The uniform (Goldie) dimension of a triangular ring `[[A, N], [0, B]]`

The Peirce decomposition `_TT = colOne ⊕ colTwo` of a triangular ring
`T = [[A, N], [0, B]]` (`DartLean/Slop/Triangular/TriangularSerial.lean`) has *uniform* summands as soon as

* `A` is a left uniform ring — any two nonzero principal left ideals of `A` meet
  (`isUniformSubmodule_colOne`), and
* `N` is a left uniform `A`-module whose nonzero elements are not killed by the right action of a
  nonzero element of `B` (`isUniformSubmodule_colTwo`).

So such a triangular ring has left uniform dimension `2`
(`hasFiniteUniformDimension_of_triangular`), hence is orthogonally finite together with all its
matrix rings — which is exactly the hypothesis of Small's theorem
(`isLeftSemihereditaryRing_of_op_of_orthogonallyFinite`,
`DartLean/Slop/Modules/Semihereditary.lean`).  This is what makes `RING_000019 = [[ℤ, ℚ], [0, ℚ]]`
*left* semihereditary: it is right hereditary, and Small's theorem transports that to the left.

Note that `colTwo` is uniform even though it is *not* a uniform `B`-module in any naive sense: the
argument is that every nonzero left ideal inside `colTwo` contains a nonzero purely off-diagonal
element `[[0, n], [0, 0]]`, so that uniformity of `colTwo` is decided inside `N`. -/

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

theorem colOne_ne_bot [Nontrivial A] : (colOne : Ideal (Triangular A B N)) ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hmem : mk a (0 : B) (0 : N) ∈ (colOne : Ideal (Triangular A B N)) := by
    rw [mem_colOne]; simp
  rw [h, Submodule.mem_bot, mk_eq_zero_iff] at hmem
  exact ha hmem.1

theorem colTwo_ne_bot [Nontrivial N] : (colTwo : Ideal (Triangular A B N)) ≠ ⊥ := by
  intro h
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have hmem : mk (0 : A) (0 : B) n ∈ (colTwo : Ideal (Triangular A B N)) := by
    rw [mem_colTwo]; simp
  rw [h, Submodule.mem_bot, mk_eq_zero_iff] at hmem
  exact hn hmem.2.2

/-- **The first column is a uniform left ideal** as soon as any two nonzero elements of `A`
have a common nonzero left multiple (i.e. `A` is a left uniform ring). -/
theorem isUniformSubmodule_colOne [Nontrivial A]
    (hA : ∀ a a' : A, a ≠ 0 → a' ≠ 0 → ∃ c c' : A, c * a = c' * a' ∧ c * a ≠ 0) :
    IsUniformSubmodule (colOne : Ideal (Triangular A B N)) := by
  refine ⟨colOne_ne_bot, fun K L hK hL hK0 hL0 => ?_⟩
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
  obtain ⟨y, hyL, hy0⟩ := (Submodule.ne_bot_iff L).mp hL0
  obtain ⟨hxB, hxN⟩ := hK hxK
  obtain ⟨hyB, hyN⟩ := hL hyL
  have hx : x = mk (entA x) (0 : B) (0 : N) := ext' (by simp) (by simp [hxB]) (by simp [hxN])
  have hy : y = mk (entA y) (0 : B) (0 : N) := ext' (by simp) (by simp [hyB]) (by simp [hyN])
  have hxa : entA x ≠ 0 := fun h => hx0 (by rw [hx, h, mk_zero_zero_zero])
  have hya : entA y ≠ 0 := fun h => hy0 (by rw [hy, h, mk_zero_zero_zero])
  obtain ⟨c, c', hcc, hne⟩ := hA _ _ hxa hya
  refine (Submodule.ne_bot_iff _).mpr ⟨mk (c * entA x) (0 : B) (0 : N), ⟨?_, ?_⟩, ?_⟩
  · have : mk c (0 : B) (0 : N) * x = mk (c * entA x) (0 : B) (0 : N) := by
      rw [hx, mk_mul_mk]; simp
    rw [← this]
    exact K.smul_mem _ hxK
  · have : mk c' (0 : B) (0 : N) * y = mk (c' * entA y) (0 : B) (0 : N) := by
      rw [hy, mk_mul_mk]; simp
    rw [hcc, ← this]
    exact L.smul_mem _ hyL
  · rw [Ne, mk_eq_zero_iff]
    exact fun h => hne h.1

/-- Every nonzero left ideal inside the second column contains a nonzero purely off-diagonal
element `[[0, n], [0, 0]]`. -/
theorem exists_off_mem_of_le_colTwo [Nontrivial N]
    (hBN : ∀ (b : B) (n : N), b ≠ 0 → n ≠ 0 → (MulOpposite.op b : Bᵐᵒᵖ) • n ≠ 0)
    {K : Ideal (Triangular A B N)} (hK : K ≤ colTwo) (hK0 : K ≠ ⊥) :
    ∃ n : N, n ≠ 0 ∧ mk (0 : A) (0 : B) n ∈ K := by
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have hxA : entA x = 0 := hK hxK
  have hx : x = mk (0 : A) (entB x) (entN x) := ext' (by simp [hxA]) (by simp) (by simp)
  by_cases hb : entB x = 0
  · refine ⟨entN x, ?_, ?_⟩
    · intro h
      exact hx0 (by rw [hx, hb, h, mk_zero_zero_zero])
    · have hxx : mk (0 : A) (0 : B) (entN x) = x := by rw [hb] at hx; exact hx.symm
      rw [hxx]
      exact hxK
  · obtain ⟨n₀, hn₀⟩ := exists_ne (0 : N)
    refine ⟨(MulOpposite.op (entB x) : Bᵐᵒᵖ) • n₀, hBN _ _ hb hn₀, ?_⟩
    have : mk (0 : A) (0 : B) n₀ * x
        = mk (0 : A) (0 : B) ((MulOpposite.op (entB x) : Bᵐᵒᵖ) • n₀) := by
      rw [hx, mk_mul_mk]; simp
    rw [← this]
    exact K.smul_mem _ hxK

/-- **The second column is a uniform left ideal** as soon as `N` is a uniform left `A`-module on
which nonzero elements of `B` act without annihilating anything. -/
theorem isUniformSubmodule_colTwo [Nontrivial N]
    (hBN : ∀ (b : B) (n : N), b ≠ 0 → n ≠ 0 → (MulOpposite.op b : Bᵐᵒᵖ) • n ≠ 0)
    (hN : ∀ n n' : N, n ≠ 0 → n' ≠ 0 → ∃ c c' : A, c • n = c' • n' ∧ c • n ≠ 0) :
    IsUniformSubmodule (colTwo : Ideal (Triangular A B N)) := by
  refine ⟨colTwo_ne_bot, fun K L hK hL hK0 hL0 => ?_⟩
  obtain ⟨n, hn, hnK⟩ := exists_off_mem_of_le_colTwo hBN hK hK0
  obtain ⟨n', hn', hn'L⟩ := exists_off_mem_of_le_colTwo hBN hL hL0
  obtain ⟨c, c', hcc, hne⟩ := hN _ _ hn hn'
  refine (Submodule.ne_bot_iff _).mpr ⟨mk (0 : A) (0 : B) (c • n), ⟨?_, ?_⟩, ?_⟩
  · have : mk c (0 : B) (0 : N) * mk (0 : A) (0 : B) n = mk (0 : A) (0 : B) (c • n) := by
      rw [mk_mul_mk]; simp
    rw [← this]
    exact K.smul_mem _ hnK
  · have : mk c' (0 : B) (0 : N) * mk (0 : A) (0 : B) n' = mk (0 : A) (0 : B) (c' • n') := by
      rw [mk_mul_mk]; simp
    rw [hcc, ← this]
    exact L.smul_mem _ hn'L
  · rw [Ne, mk_eq_zero_iff]
    exact fun h => hne h.2.2

/-- **A triangular ring over a left uniform ring `A` and a uniform bimodule `N` has left uniform
dimension `2`**: `_TT = colOne ⊕ colTwo` with both summands uniform. -/
theorem isUniformSum_two_top [Nontrivial A] [Nontrivial N]
    (hA : ∀ a a' : A, a ≠ 0 → a' ≠ 0 → ∃ c c' : A, c * a = c' * a' ∧ c * a ≠ 0)
    (hBN : ∀ (b : B) (n : N), b ≠ 0 → n ≠ 0 → (MulOpposite.op b : Bᵐᵒᵖ) • n ≠ 0)
    (hN : ∀ n n' : N, n ≠ 0 → n' ≠ 0 → ∃ c c' : A, c • n = c' • n' ∧ c • n ≠ 0) :
    IsUniformSum 2 (⊤ : Submodule (Triangular A B N) (Triangular A B N)) := by
  refine ⟨colOne, colTwo, isUniformSubmodule_colOne hA, ?_, ?_, colOne_sup_colTwo.symm⟩
  · exact ⟨colTwo, ⊥, isUniformSubmodule_colTwo hBN hN, rfl, disjoint_bot_right,
      (sup_bot_eq _).symm⟩
  · rw [disjoint_iff]
    exact colOne_inf_colTwo

/-- The uniform dimension of such a triangular ring is finite (it is `2`). -/
theorem hasFiniteUniformDimension_triangular [Nontrivial A] [Nontrivial N]
    (hA : ∀ a a' : A, a ≠ 0 → a' ≠ 0 → ∃ c c' : A, c * a = c' * a' ∧ c * a ≠ 0)
    (hBN : ∀ (b : B) (n : N), b ≠ 0 → n ≠ 0 → (MulOpposite.op b : Bᵐᵒᵖ) • n ≠ 0)
    (hN : ∀ n n' : N, n ≠ 0 → n' ≠ 0 → ∃ c c' : A, c • n = c' • n' ∧ c • n ≠ 0) :
    HasFiniteUniformDimension (Triangular A B N) (Triangular A B N) :=
  hasFiniteUniformDimension_of_isUniformSum (isUniformSum_two_top hA hBN hN) isEssential_top

end Triangular

end DartLean
