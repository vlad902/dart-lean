module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Ring

/-! # Zero divisors of triangular rings

`Triangular.mem_zeroDivisors_iff` characterizes the zero divisors of `Triangular A B N`
when `A` and `B` have no zero divisors and `N` is nontrivial.
-/

@[expose] public section

namespace DartLean

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **Zero divisors of a triangular ring `[[A, N], [0, B]]`** with `A`, `B` having no zero
divisors and `N` nontrivial: `[[a, *], [0, b]]` is a zero divisor iff `a` or `b` has a nonzero
torsion element of `N` (`a • n = 0`, resp. `n • b = 0`); this includes `a = 0` and `b = 0`. -/
theorem mem_zeroDivisors_iff [NoZeroDivisors A] [NoZeroDivisors B] [Nontrivial N]
    (x : Triangular A B N) :
    x ∈ zeroDivisors (Triangular A B N) ↔
      (∃ n : N, n ≠ 0 ∧ x.fst.1 • n = 0) ∨
        (∃ n : N, n ≠ 0 ∧ (MulOpposite.op x.fst.2 : Bᵐᵒᵖ) • n = 0) := by
  obtain ⟨a, b, nx, rfl⟩ : ∃ (a : A) (b : B) (nx : N), x = mk a b nx :=
    ⟨x.fst.1, x.fst.2, x.snd.val, (mk_fst_snd x).symm⟩
  simp only [fst_mk]
  have hmk : ∀ (p : A) (q : B) (r : N), mk p q r = 0 ↔ p = 0 ∧ q = 0 ∧ r = 0 := by
    intro p q r
    rw [← mk_zero_zero_zero (A := A) (B := B) (N := N), mk_eq_mk_iff]
  change mk a b nx ∉ nonZeroDivisors _ ↔ _
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨n, hn⟩ := exists_ne (0 : N)
      exact h1 n hn (zero_smul _ _)
    have hb : b ≠ 0 := by
      rintro rfl
      obtain ⟨n, hn⟩ := exists_ne (0 : N)
      exact h2 n hn (by simp)
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨a', b', n', rfl⟩ : ∃ (a' : A) (b' : B) (n' : N), y = mk a' b' n' :=
        ⟨y.fst.1, y.fst.2, y.snd.val, (mk_fst_snd y).symm⟩
      rw [mk_mul_mk, hmk] at hy
      obtain ⟨e1, e2, e3⟩ := hy
      have ha' : a' = 0 := (mul_eq_zero.mp e1).resolve_left ha
      have hb' : b' = 0 := (mul_eq_zero.mp e2).resolve_left hb
      subst ha' hb'
      have : a • n' = 0 := by simpa using e3
      have hn' : n' = 0 := by_contra fun hne => h1 n' hne this
      subst hn'
      exact (hmk 0 0 0).mpr ⟨rfl, rfl, rfl⟩
    · obtain ⟨a', b', n', rfl⟩ : ∃ (a' : A) (b' : B) (n' : N), y = mk a' b' n' :=
        ⟨y.fst.1, y.fst.2, y.snd.val, (mk_fst_snd y).symm⟩
      rw [mk_mul_mk, hmk] at hy
      obtain ⟨e1, e2, e3⟩ := hy
      have ha' : a' = 0 := (mul_eq_zero.mp e1).resolve_right ha
      have hb' : b' = 0 := (mul_eq_zero.mp e2).resolve_right hb
      subst ha' hb'
      have : (MulOpposite.op b : Bᵐᵒᵖ) • n' = 0 := by simpa using e3
      have hn' : n' = 0 := by_contra fun hne => h2 n' hne this
      subst hn'
      exact (hmk 0 0 0).mpr ⟨rfl, rfl, rfl⟩
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩) hreg
    · have := hreg.1 (off n) (by
        rw [off, mk_mul_mk, hmk]
        simp [h])
      exact hn (off_eq_zero_iff.mp this)
    · have := hreg.2 (off n) (by
        rw [off, mk_mul_mk, hmk]
        simp [h])
      exact hn (off_eq_zero_iff.mp this)

end Triangular

end DartLean
