module

public import DartLean.Slop.Dimension.SemihereditaryRightFlat
public import DartLean.Slop.FPF.FPFQuotientDenoms
public import DartLean.Slop.RingTheorems.T_60
public import DartLean.Slop.RingTheorems.T_59
public import DartLean.Slop.RingTheorems.T_61
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100248` — right FPF: left s.h. ∧ right coherent ⟺ right semihereditary

**Citation** (`T_100248/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Theorem 3.31.1 (ii ⟺ iv) (due to S. Page).

**Proof.**
* *⟹* holds for **every** ring (`P_71_right_of_P_71_left_of_P_87_right`): a left semihereditary
  ring has right weak global dimension `≤ 1` (`weakGlobalDim_op_le_one_of_P_71_left`, a direct
  equational-criterion argument, no `Tor`), and right coherent ∧ right w.gl.dim `≤ 1` ⟹ right
  semihereditary is Chase's theorem (`T_100250`, on `Rᵐᵒᵖ`).
* *⟸*: right semihereditary ⟹ right coherent is `T_60`.  Right semihereditary ⟹ left
  semihereditary is where right FPF + right nonsingular (`T_59`, `T_61`) enter (Faith–Page:
  `Q_max^r(R)` is a flat epimorphic, regular extension (Page, FP 3.12), so for a f.g. left ideal `I`,
  `Q ⊗ I ≅ QI` is a summand of `Q`, and Sandomierski's theorem gives `I` projective).  This step
  is `FPFQuot.P_71_left_of_P_71_right_of_P_79_right_of_P_73_right'`
  (`DartLean/Slop/FPF/FPFQuotientDenoms.lean`): `R → Q_max` is a flat epimorphism (on `Rᵐᵒᵖ`), and an
  elementwise idempotent-syzygy argument replaces Sandomierski's theorem.

The ⟹ direction is proved without the FPF
hypothesis (`P_71_right_of_P_71_left_of_P_87_right`). -/

variable {R : Type u} [Ring R]

/-- **T_100248**: *ring is semihereditary on the left AND ring is coherent on the right AND ring
is finitely pseudo-Frobenius on the right <==> ring is semihereditary on the right AND ring is
finitely pseudo-Frobenius on the right.*  Faith–Page's right nonsingularity is implied by right
semihereditary (`T_59`, `T_61`). -/
@[dart_ring_theorem]
theorem T_100248 :
    P_79.{u}.right R ∧ (P_71.left R ∧ P_87.right R) ↔ P_79.{u}.right R ∧ P_71.right R :=
  and_congr_right_iff.mpr fun hfpf => ⟨fun ⟨h71, h87⟩ ↦ P_71_right_of_P_71_left_of_P_87_right h71 h87, fun h ↦
    ⟨DartLean.FPFQuot.P_71_left_of_P_71_right_of_P_79_right_of_P_73_right' hfpf
      (T_61 (R := Rᵐᵒᵖ) (T_59 (R := Rᵐᵒᵖ) h)) h, T_60 (R := Rᵐᵒᵖ) h⟩⟩

/-- **T_100248**, the row recorded in `T_100248/LOG_2.yaml`: left semihereditary ∧ right coherent ⟹
right semihereditary, for every ring. -/
@[dart_ring_theorem]
theorem T_100248_2 : P_71.left R ∧ P_87.right R → P_71.right R :=
  fun ⟨h71, h87⟩ => P_71_right_of_P_71_left_of_P_87_right h71 h87

end DartLean
