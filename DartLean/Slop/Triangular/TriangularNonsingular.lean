module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Triangular.TriangularSocle

@[expose] public section

namespace DartLean

/-! # Nonsingularity of a triangular ring over two division rings

`[[A, N], [0, B]]` with `A`, `B` **division** rings and `N ≠ 0` is left *and* right nonsingular,
even though it is never semiprime (the off-diagonal ideal squares to zero).  This is the
subset-level fact DART records for `RING_000087` (`[[ℂ, ℍ], [0, ℍ]]`) and `RING_000217`
(`T_2(𝔽_2)`): both singular ideals are `{0}`.

The proof is uniform and elementary.  Both `[[A, 0], [0, 0]]` and `[[0, N], [0, 0]]` are nonzero
one-sided ideals, and for **every** `x ≠ 0` at least one of them meets the annihilator of `x`
trivially — so no annihilator of a nonzero element is essential:

* left, `x = [[a, n], [0, b]]`: if `b ≠ 0` then `[[0, m], [0, 0]] · x = [[0, m b], [0, 0]]`
  vanishes only for `m = 0`, so `l(x) ⊓ [[0, N], [0, 0]] = 0`; if `b = 0` then
  `[[c, 0], [0, 0]] · x = [[c a, c n], [0, 0]]` vanishes only for `c = 0` (as `a ≠ 0` or `n ≠ 0`),
  so `l(x) ⊓ [[A, 0], [0, 0]] = 0`.
* right, mirrored: if `a ≠ 0` use `[[0, N], [0, 0]]`, otherwise `[[0, 0], [0, B]]`.

Because the corner rings are division rings, "vanishes only for `m = 0`" is just invertibility —
no faithfulness hypothesis on the bimodule is needed beyond `Nontrivial N`.
-/

namespace Triangular

section AnyRing

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The off-diagonal entries form a square-zero two-sided ideal: `[[0, m], [0, 0]] · p ·
[[0, n], [0, 0]] = 0` for every `p`.  So a triangular ring with `N ≠ 0` is never semiprime. -/
theorem off_mul_mul_off (m n : N) (p : Triangular A B N) : off m * p * off n = 0 := by
  rw [off_mul, off_mul_off]

end AnyRing

section DivisionRing

variable {A B N : Type*} [DivisionRing A] [DivisionRing B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- A nonzero scalar from a division ring cannot kill a nonzero vector. -/
theorem smul_eq_zero_iff_left {a : A} {n : N} (ha : a ≠ 0) (h : a • n = 0) : n = 0 := by
  have := congrArg (fun x : N => a⁻¹ • x) h
  simpa [smul_smul, inv_mul_cancel₀ ha] using this

/-- The right-hand counterpart, for the `Bᵐᵒᵖ`-action. -/
theorem smul_eq_zero_iff_right {b : B} {n : N} (hb : b ≠ 0)
    (h : (MulOpposite.op b : Bᵐᵒᵖ) • n = 0) : n = 0 := by
  have hb' : (MulOpposite.op b : Bᵐᵒᵖ) ≠ 0 := fun hcon => hb (by
    simpa using congrArg MulOpposite.unop hcon)
  have := congrArg (fun x : N => (MulOpposite.op b : Bᵐᵒᵖ)⁻¹ • x) h
  simpa [smul_smul, inv_mul_cancel₀ hb'] using this

/-! ### The four one-sided ideals used as witnesses -/

/-- The left ideal `[[A, 0], [0, 0]]`. -/
def diagLeftIdeal : Ideal (Triangular A B N) where
  carrier := {p | p.fst.2 = 0 ∧ p.snd = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_add, Prod.snd_add, hp.1, hq.1, add_zero]
    · rw [TrivSqZeroExt.snd_add, hp.2, hq.2, add_zero]
  smul_mem' c {p} hp := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, fst_mul, Prod.snd_mul, hp.1, mul_zero]
    · rw [smul_eq_mul, snd_mul, hp.2, smul_zero, zero_add, TriBimod.op_smul_def]
      simp [hp.1]

/-- The left (indeed two-sided) ideal `[[0, N], [0, 0]]`. -/
def offLeftIdeal : Ideal (Triangular A B N) where
  carrier := {p | p.fst = 0}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change (p + q).fst = 0
    rw [TrivSqZeroExt.fst_add, hp, hq, add_zero]
  smul_mem' c {p} hp := by
    change (c * p).fst = 0
    rw [fst_mul, hp, mul_zero]

/-- The right ideal `[[0, 0], [0, B]]`, as a left ideal of the opposite ring. -/
def diagRightIdeal : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {X | X.unop.fst.1 = 0 ∧ X.unop.snd = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩
    · change ((X + Y).unop).fst.1 = 0
      rw [MulOpposite.unop_add, TrivSqZeroExt.fst_add, Prod.fst_add, hX.1, hY.1, add_zero]
    · change ((X + Y).unop).snd = 0
      rw [MulOpposite.unop_add, TrivSqZeroExt.snd_add, hX.2, hY.2, add_zero]
  smul_mem' S {X} hX := by
    refine ⟨?_, ?_⟩
    · change ((S * X).unop).fst.1 = 0
      rw [MulOpposite.unop_mul, fst_mul, Prod.fst_mul, hX.1, zero_mul]
    · change ((S * X).unop).snd = 0
      rw [MulOpposite.unop_mul, snd_mul, hX.2, smul_zero, add_zero, TriBimod.smul_def]
      simp [hX.1]

/-- The right ideal `[[0, N], [0, 0]]`, as a left ideal of the opposite ring. -/
def offRightIdeal : Ideal (Triangular A B N)ᵐᵒᵖ where
  carrier := {X | X.unop.fst = 0}
  zero_mem' := rfl
  add_mem' {X Y} hX hY := by
    change ((X + Y).unop).fst = 0
    rw [MulOpposite.unop_add, TrivSqZeroExt.fst_add, hX, hY, add_zero]
  smul_mem' S {X} hX := by
    change ((S * X).unop).fst = 0
    rw [MulOpposite.unop_mul, fst_mul, hX, zero_mul]

/-! ### The two nonsingularity theorems -/

variable [Nontrivial N]

omit [Nontrivial N] in
theorem diagLeftIdeal_ne_bot : (diagLeftIdeal : Ideal (Triangular A B N)) ≠ ⊥ := by
  intro h
  have hmem : (e : Triangular A B N) ∈ (diagLeftIdeal : Ideal (Triangular A B N)) := by
    refine ⟨?_, ?_⟩
    · rw [e, fst_mk]
    · rw [e, snd_mk]; rfl
  rw [h, Ideal.mem_bot] at hmem
  have : (1 : A) = 0 := by
    have := congrArg (fun p : Triangular A B N => p.fst.1) hmem
    rwa [e, fst_mk] at this
  exact one_ne_zero this

theorem offLeftIdeal_ne_bot : (offLeftIdeal : Ideal (Triangular A B N)) ≠ ⊥ := by
  intro h
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have hmem : (off n : Triangular A B N) ∈ (offLeftIdeal : Ideal (Triangular A B N)) := by
    change (off n : Triangular A B N).fst = 0
    rw [off, fst_mk]; rfl
  rw [h, Ideal.mem_bot] at hmem
  exact hn (off_eq_zero_iff.mp hmem)

/-- **`[[A, N], [0, B]]` is left nonsingular** when `A`, `B` are division rings and `N ≠ 0`. -/
theorem isLeftNonsingular : IsLeftNonsingular (Triangular A B N) := by
  intro x hx
  by_contra hx0
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, x = mk a b n := ⟨_, _, _, (mk_fst_snd x).symm⟩
  by_cases hb : b = 0
  · subst hb
    -- `a ≠ 0` or `n ≠ 0`
    have han : a ≠ 0 ∨ n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx0 (by rw [hcon.1, hcon.2, mk_zero_zero_zero])
    refine hx diagLeftIdeal diagLeftIdeal_ne_bot
      ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    obtain ⟨hyd, hyo⟩ : y.fst.2 = 0 ∧ y.snd = 0 := hy2
    rw [mem_leftAnnihilator_singleton] at hy1
    -- `y = [[c, 0], [0, 0]]`
    have hyeq : y = mk y.fst.1 0 0 := by
      refine ext ?_ ?_
      · rw [fst_mk, ← hyd]
      · rw [snd_mk, hyo]; rfl
    rw [hyeq, mk_mul_mk] at hy1
    obtain ⟨h1, _, h3⟩ := mk_eq_mk_iff.mp (hy1.trans mk_zero_zero_zero.symm)
    rw [MulOpposite.op_zero, zero_smul, add_zero] at h3
    have hc : y.fst.1 = 0 := by
      rcases han with ha | hn
      · exact by
          rcases mul_eq_zero.mp h1 with h | h
          · exact h
          · exact absurd h ha
      · by_contra hc0
        exact hn (smul_eq_zero_iff_left hc0 h3)
    rw [hyeq, hc, mk_zero_zero_zero]
  · refine hx offLeftIdeal offLeftIdeal_ne_bot
      ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    have hyf : y.fst = 0 := hy2
    rw [mem_leftAnnihilator_singleton] at hy1
    have hyeq : y = off y.snd.val := by
      refine ext ?_ ?_
      · rw [off, fst_mk]; exact hyf
      · rw [off, snd_mk]; rfl
    rw [hyeq, off_mul, fst_mk] at hy1
    have hm : y.snd.val = 0 :=
      smul_eq_zero_iff_right hb (off_eq_zero_iff.mp hy1)
    rw [hyeq, hm, off_zero]

omit [Nontrivial N] in
theorem diagRightIdeal_ne_bot : (diagRightIdeal : Ideal (Triangular A B N)ᵐᵒᵖ) ≠ ⊥ := by
  intro h
  have hmem : MulOpposite.op (mk (0 : A) (1 : B) (0 : N)) ∈
      (diagRightIdeal : Ideal (Triangular A B N)ᵐᵒᵖ) := by
    refine ⟨?_, ?_⟩
    · change (mk (0 : A) (1 : B) (0 : N)).fst.1 = 0
      rw [fst_mk]
    · change (mk (0 : A) (1 : B) (0 : N)).snd = 0
      rw [snd_mk]; rfl
  rw [h, Ideal.mem_bot] at hmem
  have : (1 : B) = 0 := by
    have := congrArg (fun X : (Triangular A B N)ᵐᵒᵖ => X.unop.fst.2) hmem
    rwa [MulOpposite.unop_op, fst_mk] at this
  exact one_ne_zero this

theorem offRightIdeal_ne_bot : (offRightIdeal : Ideal (Triangular A B N)ᵐᵒᵖ) ≠ ⊥ := by
  intro h
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  have hmem : MulOpposite.op (off n : Triangular A B N) ∈
      (offRightIdeal : Ideal (Triangular A B N)ᵐᵒᵖ) := by
    change (off n : Triangular A B N).fst = 0
    rw [off, fst_mk]; rfl
  rw [h, Ideal.mem_bot] at hmem
  exact hn (off_eq_zero_iff.mp (by simpa using congrArg MulOpposite.unop hmem))

/-- **`[[A, N], [0, B]]` is right nonsingular** when `A`, `B` are division rings and `N ≠ 0`. -/
theorem isLeftNonsingular_op : IsLeftNonsingular (Triangular A B N)ᵐᵒᵖ := by
  intro X hX
  by_contra hX0
  obtain ⟨a, b, n, hx⟩ : ∃ a b n, X.unop = mk a b n := ⟨_, _, _, (mk_fst_snd X.unop).symm⟩
  by_cases ha : a = 0
  · have hbn : b ≠ 0 ∨ n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hX0 (MulOpposite.unop_injective ?_)
      rw [hx, ha, hcon.1, hcon.2, mk_zero_zero_zero, MulOpposite.unop_zero]
    refine hX diagRightIdeal diagRightIdeal_ne_bot
      ((Submodule.eq_bot_iff _).mpr fun Y hY => ?_)
    obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY
    obtain ⟨hYa, hYo⟩ : Y.unop.fst.1 = 0 ∧ Y.unop.snd = 0 := hY2
    rw [mem_leftAnnihilator_singleton] at hY1
    have hprod : X.unop * Y.unop = 0 := by
      simpa using congrArg MulOpposite.unop hY1
    have hYeq : Y.unop = mk 0 Y.unop.fst.2 0 := by
      refine ext ?_ ?_
      · rw [fst_mk, ← hYa]
      · rw [snd_mk, hYo]; rfl
    rw [hx, ha, hYeq, mk_mul_mk] at hprod
    obtain ⟨_, h2, h3⟩ := mk_eq_mk_iff.mp (hprod.trans mk_zero_zero_zero.symm)
    rw [smul_zero, zero_add] at h3
    have hd : Y.unop.fst.2 = 0 := by
      rcases hbn with hb | hn
      · rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h hb
        · exact h
      · by_contra hd0
        exact hn (smul_eq_zero_iff_right hd0 h3)
    refine MulOpposite.unop_injective ?_
    rw [hYeq, hd, mk_zero_zero_zero, MulOpposite.unop_zero]
  · refine hX offRightIdeal offRightIdeal_ne_bot
      ((Submodule.eq_bot_iff _).mpr fun Y hY => ?_)
    obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY
    have hYf : Y.unop.fst = 0 := hY2
    rw [mem_leftAnnihilator_singleton] at hY1
    have hprod : X.unop * Y.unop = 0 := by
      simpa using congrArg MulOpposite.unop hY1
    have hYeq : Y.unop = off Y.unop.snd.val := by
      refine ext ?_ ?_
      · rw [off, fst_mk]; exact hYf
      · rw [off, snd_mk]; rfl
    rw [hYeq, mul_off, hx, fst_mk] at hprod
    have hm : Y.unop.snd.val = 0 := smul_eq_zero_iff_left ha (off_eq_zero_iff.mp hprod)
    refine MulOpposite.unop_injective ?_
    rw [hYeq, hm, off_zero, MulOpposite.unop_zero]

end DivisionRing

end Triangular

end DartLean
