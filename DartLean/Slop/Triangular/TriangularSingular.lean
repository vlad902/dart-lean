module

public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # A triangular ring over a torsion bimodule is singular on both sides

For `R = [[A, N], [0, B]]` with `A` (resp. `B`) a commutative domain, an off-diagonal element
`[[0,n],[0,0]]` with `n ≠ 0` lies in the **left** (resp. **right**) singular ideal as soon as `n`
is killed by some nonzero `c ∈ A` (resp. `e ∈ B`):

* `x · [[0,n],[0,0]] = [[0, x₁ n],[0,0]]`, so `l(off n) = {x : x₁ n = 0}`; given any nonzero left
  ideal `K` and `0 ≠ z ∈ K`, either `z₁ = 0` (and `z` itself is in the annihilator) or
  `[[c,0],[0,1]] · z` is a nonzero element of `K` whose `(1,1)`-entry `c z₁` kills `n`.
* the mirror statement on the right.

This is DART's *"left/right singular ideal is …"* reason for `RING_000097`
(`[[ℤ_(2), ℤ_{2^∞}], [0, ℤ₂]]`, whose bimodule `ℤ_{2^∞}` is `2`-torsion on both sides).
-/

namespace Triangular

section Left

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **`l([[0,n],[0,0]])` is an essential left ideal** as soon as the annihilator of `n` in `A` is
"elementwise essential": every `a` that does not kill `n` has a left multiple `c a ≠ 0` that
does. -/
theorem isEssential_leftAnnihilator_off_gen {n : N}
    (hess : ∀ a : A, a • n ≠ 0 → ∃ c : A, (c * a) • n = 0 ∧ c * a ≠ 0) :
    IsEssential (leftAnnihilator {(off n : Triangular A B N)}) := by
  intro K hK hbot
  obtain ⟨z, hzK, hz⟩ := (Submodule.ne_bot_iff K).mp hK
  by_cases h1 : z.fst.1 • n = 0
  · refine hz ?_
    have hzann : z ∈ leftAnnihilator {(off n : Triangular A B N)} := by
      rw [mem_leftAnnihilator_singleton, mul_off, h1, off_zero]
    have hmem : z ∈ leftAnnihilator {(off n : Triangular A B N)} ⊓ K := ⟨hzann, hzK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · obtain ⟨c, hcn, hcne⟩ := hess z.fst.1 h1
    set w : Triangular A B N := mk c 1 0 * z with hw
    have hwfst : w.fst = (c * z.fst.1, z.fst.2) := by
      rw [hw, TrivSqZeroExt.fst_mul, fst_mk]
      exact Prod.ext rfl (one_mul _)
    have hwne : w ≠ 0 := by
      intro h0
      have h1' : w.fst.1 = 0 := by rw [h0]; rfl
      rw [hwfst] at h1'
      exact hcne h1'
    have hwann : w ∈ leftAnnihilator {(off n : Triangular A B N)} := by
      rw [mem_leftAnnihilator_singleton, mul_off, hwfst, hcn, off_zero]
    have hmem : w ∈ leftAnnihilator {(off n : Triangular A B N)} ⊓ K :=
      ⟨hwann, K.smul_mem _ hzK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hwne hmem

/-- **`[[A,N],[0,B]]` is not left nonsingular** under the same hypothesis. -/
theorem not_P_73_of_essential_ann {n : N} (hn : n ≠ 0)
    (hess : ∀ a : A, a • n ≠ 0 → ∃ c : A, (c * a) • n = 0 ∧ c * a ≠ 0) :
    ¬ P_73.left (Triangular A B N) := fun h =>
  hn (off_eq_zero_iff.mp (h _ (isEssential_leftAnnihilator_off_gen hess)))

end Left

section LeftDomain

variable {A B N : Type u} [CommRing A] [IsDomain A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **`l([[0,n],[0,0]])` is an essential left ideal** when `n` is killed by a nonzero `c ∈ A`. -/
theorem isEssential_leftAnnihilator_off {n : N} {c : A} (hc : c ≠ 0) (hcn : c • n = 0) :
    IsEssential (leftAnnihilator {(off n : Triangular A B N)}) := by
  intro K hK hbot
  obtain ⟨z, hzK, hz⟩ := (Submodule.ne_bot_iff K).mp hK
  by_cases h1 : z.fst.1 = 0
  · refine hz ?_
    have hzann : z ∈ leftAnnihilator {(off n : Triangular A B N)} := by
      rw [mem_leftAnnihilator_singleton, mul_off, h1, zero_smul, off_zero]
    have hmem : z ∈ leftAnnihilator {(off n : Triangular A B N)} ⊓ K := ⟨hzann, hzK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · set w : Triangular A B N := mk c 1 0 * z with hw
    have hwfst : w.fst = (c * z.fst.1, z.fst.2) := by
      rw [hw, TrivSqZeroExt.fst_mul, fst_mk]
      exact Prod.ext rfl (one_mul _)
    have hwne : w ≠ 0 := by
      intro h0
      have : w.fst.1 = 0 := by rw [h0]; rfl
      rw [hwfst] at this
      exact (mul_ne_zero hc h1) this
    have hwann : w ∈ leftAnnihilator {(off n : Triangular A B N)} := by
      rw [mem_leftAnnihilator_singleton, mul_off, hwfst]
      have : (c * z.fst.1) • n = z.fst.1 • (c • n) := by
        rw [mul_comm, mul_smul]
      rw [this, hcn, smul_zero, off_zero]
    have hmem : w ∈ leftAnnihilator {(off n : Triangular A B N)} ⊓ K :=
      ⟨hwann, K.smul_mem _ hzK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hwne hmem

/-- **`[[A,N],[0,B]]` is not left nonsingular** (`PROP_000073` fails on the left). -/
theorem not_P_73_of_torsion {n : N} (hn : n ≠ 0) {c : A} (hc : c ≠ 0) (hcn : c • n = 0) :
    ¬ P_73.left (Triangular A B N) := by
  intro h
  exact hn (off_eq_zero_iff.mp (h _ (isEssential_leftAnnihilator_off hc hcn)))

end LeftDomain

section Right

variable {A B N : Type u} [Ring A] [CommRing B] [IsDomain B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **The right-hand mirror**: `r([[0,n],[0,0]])` is an essential right ideal when `n` is killed
by a nonzero `e ∈ B`. -/
theorem isEssential_leftAnnihilator_off_op {n : N} {e : B} (he : e ≠ 0)
    (hen : (MulOpposite.op e : Bᵐᵒᵖ) • n = 0) :
    IsEssential (leftAnnihilator {(MulOpposite.op (off n : Triangular A B N))}) := by
  intro K hK hbot
  obtain ⟨Z, hZK, hZ⟩ := (Submodule.ne_bot_iff K).mp hK
  by_cases h2 : (MulOpposite.op Z.unop.fst.2 : Bᵐᵒᵖ) • n = 0
  · refine hZ ?_
    have hZann : Z ∈ leftAnnihilator {(MulOpposite.op (off n : Triangular A B N))} := by
      rw [mem_leftAnnihilator_singleton]
      refine MulOpposite.unop_injective ?_
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, off_mul, h2, off_zero]
      rfl
    have hmem : Z ∈ leftAnnihilator {(MulOpposite.op (off n : Triangular A B N))} ⊓ K :=
      ⟨hZann, hZK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · have hz2 : Z.unop.fst.2 ≠ 0 := by
      intro hzero
      exact h2 (by rw [hzero, MulOpposite.op_zero, zero_smul])
    set W : (Triangular A B N)ᵐᵒᵖ := MulOpposite.op (mk 1 e 0) * Z with hW
    have hWun : W.unop = Z.unop * mk 1 e 0 := rfl
    have hWfst : W.unop.fst = (Z.unop.fst.1, Z.unop.fst.2 * e) := by
      rw [hWun, TrivSqZeroExt.fst_mul, fst_mk]
      exact Prod.ext (mul_one _) rfl
    have hWne : W ≠ 0 := by
      intro h0
      have h1 : W.unop.fst.2 = 0 := by rw [h0]; rfl
      rw [hWfst] at h1
      exact (mul_ne_zero hz2 he) h1
    have hWann : W ∈ leftAnnihilator {(MulOpposite.op (off n : Triangular A B N))} := by
      rw [mem_leftAnnihilator_singleton]
      refine MulOpposite.unop_injective ?_
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, off_mul, hWfst]
      have hkey : (MulOpposite.op (Z.unop.fst.2 * e) : Bᵐᵒᵖ) • n = 0 := by
        rw [show Z.unop.fst.2 * e = e * Z.unop.fst.2 from mul_comm _ _,
          MulOpposite.op_mul, mul_smul, hen, smul_zero]
      rw [hkey, off_zero]
      rfl
    have hmem : W ∈ leftAnnihilator {(MulOpposite.op (off n : Triangular A B N))} ⊓ K :=
      ⟨hWann, K.smul_mem _ hZK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hWne hmem

/-- **`[[A,N],[0,B]]` is not right nonsingular** (`PROP_000073` fails on the right). -/
theorem not_P_73_op_of_torsion {n : N} (hn : n ≠ 0) {e : B} (he : e ≠ 0)
    (hen : (MulOpposite.op e : Bᵐᵒᵖ) • n = 0) :
    ¬ P_73.right (Triangular A B N) := by
  intro h
  have := h _ (isEssential_leftAnnihilator_off_op (A := A) he hen)
  exact hn (off_eq_zero_iff.mp (MulOpposite.op_injective this))

end Right

end Triangular

end DartLean
