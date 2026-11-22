module

public import DartLean.Slop.RingTheorems.T_101149.FPFSemiArtinianSemilocal
public import DartLean.Slop.RingTheorems.T_563
public import DartLean.Slop.RingTheorems.T_378
public import DartLean.Slop.RingTheorems.T_377

@[expose] public section

universe u

namespace DartLean

/-! # `T_101149` — left FPF ∧ right semi-Artinian ⟹ semilocal

**Citation.**  None: this project's own proof (we searched DaRT's publications and the held FPF
literature, Faith–Page, *FPF Ring Theory*, LMS Lecture Notes 88 (1984), for a semi-Artinian
criterion; none found).

**`FPFSASemilocal.rAnn_le_jacobson`.**  Let `R` be left FPF and `I_0`, and let `X` be a
right-ideal-closed subset of `R` meeting every nonzero two-sided ideal.  Then
`r(X) = {y | X y = 0} ⊆ J(R)`.
1. By Zorn pick a left ideal `L` maximal with `L ∩ X = 0`.  Its core (the largest two-sided ideal
   inside `L`) misses `X`, so it is `0`: `R ⧸ L` is faithful and cyclic, and left FPF gives
   `1 = Σ aₖ yₖ` with `L yₖ = 0`.
2. If some `yₖ n ∉ J` (`n ∈ r(X)`), `I_0` on the right ideal `yₖ r(X)` gives an idempotent
   `u = yₖ n' ≠ 0`.  Then `(L + R u) ∩ X = 0` (for `x = l + r u ∈ X`, `x u = 0` as `x yₖ ∈ X`, and
   `x u = r u`), so `u ∈ L` by maximality and `u = u yₖ n' = 0`.
3. Hence every `yₖ n ∈ J` and `n = Σ aₖ (yₖ n) ∈ J`.

**Proof of the rule.**  Right semi-Artinian gives `I_0` (`T_563`, `T_378`, `T_377`).  Apply
`rAnn_le_jacobson` to `X` = the union of the minimal right ideals: every nonzero right ideal
contains a minimal one, and `r(X) = r(soc R_R)`.  So `r(soc R_R) ⊆ J`, and
`FPFSASemilocal.P_24_of_socAnn_le` makes `R ⧸ J` semisimple.

The mirror `T_101149_right` is the same theorem for `Rᵐᵒᵖ`.
-/

open MulOpposite

variable {R : Type u} [Ring R]

/-- **T_101149** (side codes `2:79 ∧ 3:177 ⟹ 0:24`): *left FPF ∧ right semi-Artinian ⟹
semilocal.* -/
@[dart_ring_theorem]
theorem T_101149 : P_79.{u}.left R ∧ P_177.right R → P_24 R := fun ⟨hfpf, hsA⟩ =>
  FPFSASemilocal.P_24_of_socAnn_le hfpf hsA
    (FPFSASemilocal.socAnn_le_jacobson_of_P_48 hfpf hsA (T_377.mp (T_378 (T_563 hsA))).1)

/-- **T_101149, mirror** (side codes `3:79 ∧ 2:177 ⟹ 0:24`). -/
theorem T_101149_right : P_79.{u}.right R ∧ P_177.left R → P_24 R := fun ⟨hfpf, hsA⟩ =>
  P_24.well_defined (RingEquiv.opOp R).symm
    (P_24.symmetric (T_101149 (R := Rᵐᵒᵖ) ⟨hfpf, P_177.well_defined (RingEquiv.opOp R) hsA⟩))

end DartLean
