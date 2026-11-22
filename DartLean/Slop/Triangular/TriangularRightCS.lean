module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

namespace DartLean

/-! # Right CS for triangular rings `[[A, N], [0, B]]` with `N_B` simple

Let `T = [[A, N], [0, B]]` with `B` a division ring, `N` a simple right `B`-module (every nonzero
`n` generates `N` over `B`) and `A` acting faithfully on `N` (`a ≠ 0` moves some `m`). Then `T` is
right CS (`PROP_000110` on the right): every nonzero right ideal `K` is essential in a summand.

Write `S' = [[0, N], [0, 0]]` (a simple right ideal, essential in the first row `U = e₁₁T`).
* If `S' ⊆ K` and `K ⊆ U`, then `K` is essential in the summand `U` (complement `[[0,0],[0,B]]`).
* If `S' ⊆ K ⊄ U`, then `K ⊇ [[0, N], [0, B]]`, which is essential in `T`.
* If `S' ⊄ K`, then `K ∩ S' = 0`, every element of `K` has zero `(1,1)`-entry, and an element
  `(0, b, n)` of `K` with `b ≠ 0` shows `K ⊕ U = T`, so `K` is itself a summand.

This covers `RING_000019 = [[ℤ, ℚ], [0, ℚ]]` and `RING_000020 = [[ℚ, k], [0, k]]`.
-/

namespace TriangularRightCS

open MulOpposite Triangular

variable {A B N : Type*} [Ring A] [DivisionRing B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The first row `e₁₁T = {[[a, n], [0, 0]]}`, as a left ideal of `Tᵐᵒᵖ`. -/
def rowU : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {z | (unop z).fst.2 = 0}
  add_mem' {x y} hx hy := by
    change (unop x + unop y).fst.2 = 0
    rw [TrivSqZeroExt.fst_add, Prod.snd_add, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c z hz := by
    change (unop z * unop c).fst.2 = 0
    rw [TrivSqZeroExt.fst_mul, Prod.snd_mul, hz, zero_mul]

/-- The corner `[[0, 0], [0, B]]`, as a left ideal of `Tᵐᵒᵖ`. -/
def cornerF : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {z | (unop z).fst.1 = 0 ∧ (unop z).snd = 0}
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · change (unop x + unop y).fst.1 = 0
      rw [TrivSqZeroExt.fst_add, Prod.fst_add, hx.1, hy.1, add_zero]
    · change (unop x + unop y).snd = 0
      rw [TrivSqZeroExt.snd_add, hx.2, hy.2, add_zero]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c z hz := by
    refine ⟨?_, ?_⟩
    · change (unop z * unop c).fst.1 = 0
      rw [TrivSqZeroExt.fst_mul, Prod.fst_mul, hz.1, zero_mul]
    · change (unop z * unop c).snd = 0
      rw [TrivSqZeroExt.snd_mul, hz.2, smul_zero, add_zero, TriBimod.smul_def, hz.1,
        zero_smul]

theorem exists_mk (x : Triangular A B N) : ∃ a b n, x = mk a b n :=
  ⟨_, _, _, (mk_fst_snd x).symm⟩

theorem mk_mul_mk' (a a' : A) (b b' : B) (n n' : N) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') (a • n' + (op b' : Bᵐᵒᵖ) • n) :=
  Triangular.mk_mul_mk a a' b b' n n'

theorem mk_ne_zero_of_snd {a : A} {b : B} {n : N} (h : n ≠ 0) :
    (mk a b n : Triangular A B N) ≠ 0 := fun hc => by
  rw [← mk_zero_zero_zero, mk_eq_mk_iff] at hc
  exact h hc.2.2

theorem mk_ne_zero_of_snd_fst {a : A} {b : B} {n : N} (h : b ≠ 0) :
    (mk a b n : Triangular A B N) ≠ 0 := fun hc => by
  rw [← mk_zero_zero_zero, mk_eq_mk_iff] at hc
  exact h hc.2.1

variable (hN : ∀ n m : N, n ≠ 0 → ∃ b : B, (op b : Bᵐᵒᵖ) • n = m)
  (hA : ∀ a : A, a ≠ 0 → ∃ m : N, a • m ≠ 0)
include hN hA

/-- **Triangular rings `[[A, N], [0, B]]` with `N_B` simple and `A` faithful on `N` are right
CS.** -/
theorem P_110_right : P_110.right (Triangular A B N) := by
  intro K hK
  have hmul : ∀ {L : Ideal (Triangular A B N)ᵐᵒᵖ} {x : Triangular A B N} (y : Triangular A B N),
      op x ∈ L → op (x * y) ∈ L := fun {L} {_} y hx => L.smul_mem (op y) hx
  -- `S'`-elements regenerate `S'`.
  have F0 : ∀ {L : Ideal (Triangular A B N)ᵐᵒᵖ} {n : N}, n ≠ 0 →
      op (mk (0 : A) (0 : B) n) ∈ L → ∀ m : N, op (mk (0 : A) (0 : B) m) ∈ L := by
    intro L n hn hL m
    obtain ⟨b, hb⟩ := hN n m hn
    have := hmul (mk (0 : A) b (0 : N)) hL
    rwa [mk_mul_mk', zero_mul, zero_mul, smul_zero, zero_add, hb] at this
  -- an element with nonzero `(1,1)`-entry produces a nonzero `S'`-element
  have F1 : ∀ {L : Ideal (Triangular A B N)ᵐᵒᵖ} {a : A} {b : B} {n : N}, a ≠ 0 →
      op (mk a b n) ∈ L → ∃ m : N, m ≠ 0 ∧ op (mk (0 : A) (0 : B) m) ∈ L := by
    intro L a b n ha hL
    obtain ⟨m, hm⟩ := hA a ha
    refine ⟨a • m, hm, ?_⟩
    have := hmul (mk (0 : A) (0 : B) m) hL
    rwa [mk_mul_mk', mul_zero, mul_zero, op_zero, zero_smul, add_zero] at this
  -- every nonzero left ideal of `Tᵒᵖ` has a nonzero element with zero `(1,1)`-entry
  have E1 : ∀ {L : Ideal (Triangular A B N)ᵐᵒᵖ}, L ≠ ⊥ →
      ∃ (b : B) (n : N), (mk (0 : A) b n : Triangular A B N) ≠ 0 ∧ op (mk (0 : A) b n) ∈ L := by
    intro L hL
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨a, b, n, hzab⟩ := exists_mk (unop z)
    have hz' : op (mk a b n) ∈ L := by rw [← hzab, op_unop]; exact hz
    by_cases ha : a = 0
    · subst ha
      refine ⟨b, n, fun hc => hz0 ?_, hz'⟩
      rw [← op_unop z, hzab, hc, op_zero]
    · obtain ⟨m, hm, hmL⟩ := F1 ha hz'
      exact ⟨0, m, mk_ne_zero_of_snd hm, hmL⟩
  by_cases hS : ∀ m : N, op (mk (0 : A) (0 : B) m) ∈ K
  · by_cases hU : K ≤ rowU
    · -- `K` is essential in the first row
      refine ⟨rowU, ⟨cornerF, ?_⟩, hU, fun L hLU hL => ?_⟩
      · constructor
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          rintro z ⟨hz1, hz2, hz3⟩
          rw [← op_unop z, ← mk_fst_snd (unop z)]
          change (unop z).fst.2 = 0 at hz1
          rw [hz1, hz2, hz3]
          simp
        · rw [codisjoint_iff, Ideal.eq_top_iff_one]
          have : (1 : (Triangular A B N)ᵐᵒᵖ) =
              op (mk (1 : A) (0 : B) (0 : N)) + op (mk (0 : A) (1 : B) (0 : N)) := by
            rw [← op_add, mk_add_mk]; simp
          rw [this]
          refine Submodule.add_mem_sup (show (unop (op (mk (1 : A) (0 : B) (0 : N)))).fst.2 = 0
            by simp) ⟨by simp, by simp⟩
      · obtain ⟨b, n, hne, hmem⟩ := E1 hL
        have hb : b = 0 := by
          have := hLU hmem
          change (mk (0 : A) b n).fst.2 = 0 at this
          simpa using this
        subst hb
        have hn : n ≠ 0 := fun hc => hne (by rw [hc]; simp)
        exact fun hc => hne (by
          have : op (mk (0 : A) (0 : B) n) ∈ K ⊓ L := ⟨hS n, hmem⟩
          rw [hc, Submodule.mem_bot] at this
          exact op_injective (by simpa using this))
    · -- `K ⊇ [[0, N], [0, B]]`, essential in `T`
      obtain ⟨z, hzK, hzU⟩ := IsConcreteLE.not_le_iff_exists.mp hU
      obtain ⟨a₀, b₀, n₀, hz⟩ := exists_mk (unop z)
      have hb₀ : b₀ ≠ 0 := fun hc => hzU (by
        change (unop z).fst.2 = 0
        rw [hz, fst_mk, hc])
      have hzK' : op (mk a₀ b₀ n₀) ∈ K := by rw [← hz, op_unop]; exact hzK
      have hX : ∀ (b : B) (n : N), op (mk (0 : A) b n) ∈ K := by
        intro b n
        have h1 := hmul (mk (0 : A) (b₀⁻¹ * b) (0 : N)) hzK'
        rw [mk_mul_mk', mul_zero, ← mul_assoc, mul_inv_cancel₀ hb₀, one_mul, smul_zero,
          zero_add] at h1
        have h2 := hS (n - (op (b₀⁻¹ * b) : Bᵐᵒᵖ) • n₀)
        have := K.add_mem h1 h2
        rwa [← op_add, mk_add_mk, add_zero, add_zero, add_sub_cancel] at this
      refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun L _ hL => ?_⟩
      obtain ⟨b, n, hne, hmem⟩ := E1 hL
      intro hc
      have : op (mk (0 : A) b n) ∈ K ⊓ L := ⟨hX b n, hmem⟩
      rw [hc, Submodule.mem_bot] at this
      exact hne (op_injective (by simpa using this))
  · -- `K ∩ S' = 0`: `K` is a summand with complement the first row
    have G2 : ∀ n : N, op (mk (0 : A) (0 : B) n) ∈ K → n = 0 := fun n hn => by
      by_contra h
      exact hS (F0 h hn)
    have G1 : ∀ (a : A) (b : B) (n : N), op (mk a b n) ∈ K → a = 0 := fun a b n hab => by
      by_contra h
      obtain ⟨m, hm, hmK⟩ := F1 h hab
      exact hm (G2 m hmK)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨a, b, n, hzab⟩ := exists_mk (unop z)
    have hz' : op (mk a b n) ∈ K := by rw [← hzab, op_unop]; exact hz
    have ha := G1 a b n hz'
    subst ha
    have hb : b ≠ 0 := by
      intro hb
      subst hb
      have := G2 n hz'
      subst this
      exact hz0 (by rw [← op_unop z, hzab]; simp)
    refine ⟨K, ⟨rowU, ?_⟩, le_rfl, fun L hL hL0 => by rwa [inf_eq_right.mpr hL]⟩
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro w ⟨hwK, hwU⟩
      obtain ⟨a', b', n', hw⟩ := exists_mk (unop w)
      have hw' : op (mk a' b' n') ∈ K := by rw [← hw, op_unop]; exact hwK
      have ha' := G1 a' b' n' hw'
      have hb' : b' = 0 := by
        change (unop w).fst.2 = 0 at hwU
        rw [hw, fst_mk] at hwU
        exact hwU
      subst ha' hb'
      have hn' := G2 n' hw'
      subst hn'
      rw [← op_unop w, hw]; simp
    · rw [codisjoint_iff, Ideal.eq_top_iff_one]
      have h1 := hmul (mk (0 : A) b⁻¹ (0 : N)) hz'
      rw [mk_mul_mk', mul_zero, mul_inv_cancel₀ hb, smul_zero, zero_add] at h1
      have : (1 : (Triangular A B N)ᵐᵒᵖ) = op (mk (0 : A) (1 : B) ((op b⁻¹ : Bᵐᵒᵖ) • n)) +
          op (mk (1 : A) (0 : B) (-((op b⁻¹ : Bᵐᵒᵖ) • n))) := by
        rw [← op_add, mk_add_mk]; simp
      rw [this]
      exact Submodule.add_mem_sup h1 (show (mk (1 : A) (0 : B) _).fst.2 = 0 by simp)

end TriangularRightCS

end DartLean
