module

public import DartLean.Slop.Injectivity.PerfectSimpleInjectiveCountable
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_100171
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.RingTheorems.T_618

@[expose] public section

universe u

namespace DartLean

/-! # `T_101030` — right simple-injective ∧ left perfect ∧ countable ⟹ quasi-Frobenius

**Citation** (`T_101030/CITE.yaml`): W. K. Nicholson, M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158, CUP (2003), Theorem 6.53: a left perfect, right simple injective
ring is QF iff `soc₂(R)` is countably generated as a left module.  In a countable ring every
submodule is countably generated.

**Proof formalized** (not the book's route; no Erdős–Kaplansky, Björk or Theorem 6.16).  Put
`S = Rᵐᵒᵖ`, so `S` is left simple-injective and right perfect.
1. `S` is semiperfect (`T_106`) with essential left socle (`T_551_mirror`, `T_552_mirror`), hence
   left Kasch (`T_100171_core`).
2. **Counting** (`PerfectSICountable.exists_fg_of_countable`): `J(S) ⊆ Σ_{x ∈ X} S x + J(S)²` for a
   finite `X ⊆ J(S)`; otherwise `2^ℵ₀` distinct extensions of maps into one simple left ideal.
3. Transported to `R`, `J = F + J²` with `F` a finitely generated right ideal; `J` is left
   T-nilpotent, so a König argument on words in `X` gives `J` nilpotent
   (`PerfectSICountable.isNilpotent_of_fg`).  So `R` is semiprimary (`T_93`).
4. Semiprimary ∧ right simple-injective ⟹ right self-injective (Baba–Oshiro, `T_463` at `Rᵐᵒᵖ`),
   and a countable right self-injective ring is QF (Lawrence, `T_618`). -/

namespace PerfectSICountable

open MulOpposite

variable {R : Type u} [Ring R]

theorem unop_mem_jacobson_sq {q : Rᵐᵒᵖ} (hq : q ∈ Ring.jacobson Rᵐᵒᵖ ^ 2) :
    q.unop ∈ Ring.jacobson R ^ 2 := by
  rw [Submodule.pow_succ, Submodule.pow_one] at hq
  rw [Submodule.pow_succ, Submodule.pow_one]
  refine Submodule.mul_induction_on hq (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [unop_mul]
    exact Submodule.mul_mem_mul (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hb)
      (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp ha)
  · rw [unop_add]; exact add_mem hx hy

/-- Left perfect ∧ right simple-injective ∧ countable ⟹ semiprimary. -/
theorem P_20_of_P_107_right_of_P_82_left (h149 : P_149 R) (h107 : P_107.right R)
    (h82 : P_82.left R) : P_20 R := by
  classical
  have : Countable R := h149
  have : Countable Rᵐᵒᵖ := Countable.of_equiv _ MulOpposite.opEquiv
  have h82S : P_82.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp h82
  have h25S : P_25 Rᵐᵒᵖ := T_106 (Or.inr h82S)
  have h101S : P_101.left Rᵐᵒᵖ := T_552_mirror (T_551_mirror h82S)
  have h107S : P_107.left Rᵐᵒᵖ := h107
  have h81S : P_81.left Rᵐᵒᵖ := (T_100171_core h25S h107S h101S).1.1
  obtain ⟨X, hXJ, hXspan⟩ := exists_fg_of_countable h107S h25S h81S
  have hnil : IsNilpotent (Ring.jacobson R) := by
    refine isNilpotent_of_fg (X := X.image unop) ?_ (isLeftTNilpotent_iff_old.mpr h82.2) ?_
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp (hXJ x hx)
    · intro y hy
      have hy' : op y ∈ Ring.jacobson Rᵐᵒᵖ := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hy
      obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp (hXspan hy')
      obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp ha
      refine ⟨fun r => (g (op r)).unop, ?_⟩
      have hsum : ∑ r ∈ X.image unop, r * (g (op r)).unop = a.unop := by
        rw [Finset.sum_image fun x _ z _ h => unop_injective h, ← hg, Finset.unop_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_eq_mul, unop_mul, op_unop]
      rw [hsum]
      have hyq : y - a.unop = q.unop := by
        rw [← unop_op y, ← haq, unop_add]; abel
      rw [hyq]
      exact unop_mem_jacobson_sq hq
  exact T_93.mpr ⟨hnil, h82.1⟩

end PerfectSICountable

variable {R : Type u} [Ring R]

/-- **T_101030**: right simple-injective ∧ left perfect ∧ countable ⟹ quasi-Frobenius
(Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 6.53, countable case). -/
@[dart_ring_theorem]
theorem T_101030 : P_107.right R ∧ P_82.left R ∧ P_149 R → P_19 R := by
  rintro ⟨h107, h82, h149⟩
  have h20 : P_20 R := PerfectSICountable.P_20_of_P_107_right_of_P_82_left h149 h107 h82
  have h80 : P_80.right R :=
    T_463 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_20).mp h20, h107⟩
  exact T_618 ⟨h149, h80⟩

/-- Mirror of `T_101030`: left simple-injective ∧ right perfect ∧ countable ⟹ quasi-Frobenius. -/
theorem T_101030_mirror : P_107.left R ∧ P_82.right R ∧ P_149 R → P_19 R := by
  rintro ⟨h107, h82, h149⟩
  have h149' : P_149 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_149).mp h149
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_101030 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp h107, h82, h149'⟩)

end DartLean
