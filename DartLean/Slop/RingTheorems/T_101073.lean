module

public import DartLean.Slop.FPF.FPFStronglyRegularTop

@[expose] public section

universe u

namespace DartLean

/-! # `T_101073` — continuous ∧ quasi-duo ∧ FPF (right) ⟹ self-injective (right)

**Citation.**  None: this project's own proof.  We searched DaRT's publications and the held FPF
literature (C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS
Lecture Note Series 88, Cambridge Univ. Press (1984); M. F. Yousif, *On large FPF-rings*, Comm.
Algebra 26 (1998)) and found no statement of it.  The two continuity inputs are Utumi's
(Y. Utumi, *On continuous rings and self-injective rings*, Trans. AMS 118 (1965) 158–173).

**Statement vs entry.**  Stronger: quasi-duo may be on *either* side (`T_101073_general`), since it
is used only through "`R ⧸ J` is reduced".  The left mirror `T_101073_left` holds too.  No
`Nontrivial` hypothesis is needed.

**Proof** (left-handed, `FPFTopSR` in `DartLean/Slop/FPF/FPFStronglyRegularTop.lean`).
1. Left continuity gives `Z(_R R) ⊆ J` (C2), `J ⊆ Z(_R R)` (Utumi, CS + C2) and `R ⧸ J` regular
   (continuous rings are semiregular).  Quasi-duo (either side) makes `R ⧸ J` reduced, so it is
   strongly regular.
2. *Theorem A*: left FPF + `J = Z` + `R ⧸ J` strongly regular ⟹ left self-injective.  For `z` in
   the injective hull `E` of `R`, `M = R + R z` is finitely generated and faithful, so FPF writes
   `1 = ∑ gⱼ(mⱼ)` with `gⱼ : M → R`.  Put `dⱼ = gⱼ(1)`.  If `dⱼ c ∈ Z` for all `j` then
   `c ∈ Z` (`gⱼ(z) c` is killed by the essential preimage of `l(dⱼ c)` under `t ↦ t z`).
   Strong regularity of `R ⧸ J` gives `q = ∑ dⱼ aⱼ` with `dⱼ (1 - q) ∈ J = Z`, so `1 - q ∈ J`
   and `q = (∑ ·aⱼ ∘ gⱼ)(1)` is a unit.  Scaling, some `G : M → R` restricts to the identity on
   `R`; `ker G` meets the essential `R` trivially, so `z = G z ∈ R`.  Hence `R = E`. -/

open FPFTopSR

variable {R : Type u} [Ring R]

/-- **T_101073, strengthened, left-handed**: left continuous ∧ quasi-duo (either side) ∧ left FPF ⟹
left self-injective. -/
theorem T_101073_general_left :
    P_92.left R ∧ (P_96.left R ∨ P_96.right R) ∧ P_79.left R → P_80.left R :=
  fun ⟨hc, hqd, hfpf⟩ => P_80_left_of_P_92_left hc hqd hfpf

/-- **T_101073, strengthened**: right continuous ∧ quasi-duo (either side) ∧ right FPF ⟹ right
self-injective. -/
theorem T_101073_general :
    P_92.right R ∧ (P_96.left R ∨ P_96.right R) ∧ P_79.right R → P_80.right R :=
  fun ⟨hc, hqd, hfpf⟩ => T_101073_general_left (R := Rᵐᵒᵖ)
    ⟨hc, hqd.symm.imp id (RingProperty.right_op_of_left R), hfpf⟩

/-- **T_101073, left mirror**: left continuous ∧ left quasi-duo ∧ left FPF ⟹ left self-injective. -/
theorem T_101073_left : P_92.left R ∧ P_96.left R ∧ P_79.left R → P_80.left R :=
  fun ⟨hc, hqd, hfpf⟩ => T_101073_general_left ⟨hc, Or.inl hqd, hfpf⟩

/-- **T_101073**: `P_92.right ∧ P_96.right ∧ P_79.right ⟹ P_80.right`. -/
@[dart_ring_theorem]
theorem T_101073 : P_92.right R ∧ P_96.right R ∧ P_79.right R → P_80.right R :=
  fun ⟨hc, hqd, hfpf⟩ => T_101073_general ⟨hc, Or.inr hqd, hfpf⟩

end DartLean
