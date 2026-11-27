module

public import DartLean.Slop.FPF.FPFTopSRBezoutHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101135` — one-sided quasi-duo ∧ semiprime ∧ top regular ∧ right FPF ⟹ right Bezout

"ring is quasi-duo on the left or right AND ring is semiprime AND ring is top regular AND ring is
finitely pseudo-Frobenius on the right ===> ring is Bezout on the right"

Both halves (quasi-duo on the left, quasi-duo on the right) are instances of one Lean theorem,
`FPFTopSRBezout.P_67_left`, which takes quasi-duo on **either** side: quasi-duo on either side
makes the regular ring `R ⧸ J` reduced (`FPFTopSR.mem_jacobson_of_mul_self`, via the left–right
symmetry of the Jacobson radical), and nothing else about quasi-duo is used.

**Source.**  This project's own proof; a search of the held FPF literature (Faith–Page, *FPF Ring
Theory* (1984); Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984); Page 1982;
Kobayashi 1985; Herbera–Menal 1989) found no statement of it.

**Proof** (`DartLean/Slop/FPF/FPFTopSRBezoutHelpers.lean`, written left-handed).  Quasi-duo (either
side) makes the regular ring `S = R ⧸ J` reduced, i.e. strongly regular, and only this is used.
1. For a f.g. one-sided ideal `I`, the central idempotent `g` of Faith–Page 3.3B for `I R` makes
   `I + R(1 - g)` faithful; its being principal makes `I` principal.
2. FPF makes a faithful f.g. ideal `L` a generator: `1 = ∑ fₖ(cₖ)` with `fₖ ∈ Hom(L, R)`.
3. The residues `φ(y) mod J` (`y ∈ L`, `φ ∈ Hom(L, R)`) are closed under gluing along central
   idempotents of `S`; in a strongly regular ring this folds the `fₖ(cₖ)` into one `φ(y)` that is
   right invertible mod `J`, hence in `R`; rescale to `θ(y) = 1`.
4. `θ` is multiplication by some `δ` in the maximal quotient ring `Q` (Johnson–Utumi), which is
   Dedekind finite (Faith–Page 3.11B), so `δ y = 1` too and `z = θ(z) y` for every `z ∈ L`.

Unlike the informal argument through Burgess's Pierce stalks, the Lean proof is global.
-/

variable {R : Type u} [Ring R]

/-- **T_101135**: quasi-duo on the left or right ∧ semiprime ∧ top regular ∧ right FPF ⟹ right
Bezout. -/
@[dart_ring_theorem]
theorem T_101135 :
    (P_96.left R ∨ P_96.right R) ∧ P_11 R ∧ P_31 R ∧ P_79.{u}.right R → P_67.right R :=
  fun ⟨h96, h11, h31, h79⟩ => FPFTopSRBezout.P_67_left (B := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11)
    ((SymmetricRingProperty.symmetric_iff' R P_31).mp h31)
    (h96.elim (fun h => Or.inr (RingProperty.right_op_of_left R h)) Or.inl) h79

/-- Mirror of **T_101135**: quasi-duo on the left or right ∧ semiprime ∧ top regular ∧ left FPF ⟹
left Bezout. -/
theorem T_101135_left :
    (P_96.left R ∨ P_96.right R) ∧ P_11 R ∧ P_31 R ∧ P_79.{u}.left R → P_67.left R :=
  fun ⟨h96, h11, h31, h79⟩ => FPFTopSRBezout.P_67_left h11 h31 h96 h79

end DartLean
