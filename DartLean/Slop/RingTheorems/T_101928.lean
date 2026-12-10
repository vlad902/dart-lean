module

public import DartLean.Slop.FPF.RightHereditaryFPF

@[expose] public section

universe u

namespace DartLean

/-! # `T_101928` — right hereditary ∧ right FPF ⟹ left Noetherian

**Source.**  This project's own proof.  Faith–Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88 (1984), has only
special cases: Thm 4.6 (two-sided Noetherian), Cor 4.18B–D (which assume
the Cohen property), and Beauregard, *Left Ore principal right ideal domains*, Proc. AMS 102
(1988), Cor 13 (right PID).

**Proof** (`DartLean/Slop/FPF/RightHereditaryFPF.lean`).
1. `R` is semiprime (`T_609`) and right Noetherian (`T_100522`, `T_100227`), so it is a finite
   product of directly irreducible rings; each factor is prime (Faith–Page 3.4(1)), right
   hereditary and right FPF.  Let `R` be prime.
2. For a nonzero prime `P`, regular elements of `A = R / P` act bijectively on the left of
   `V = P / P²` (the right ideal `cR + P` is projective; a Noetherian module is Hopfian), so the
   classical right quotient ring `S` of `A` acts on `V`.
3. `V` has finite length over `S`: otherwise two elements of `V` span `S²`, and the relation
   module of their lifts is a nonzero f.g. projective left module `X ⊆ R²` with `X = P X`,
   impossible because nonzero f.g. left ideals are generators (right FPF applied to a fractional
   dual).
4. Lenagan's theorem (Proc. AMS 51 (1975)) in Morita form: `End(V_R)` is left Artinian and right
   Noetherian, hence right Artinian, so `V` and then `A` are right Artinian (right FPF: `P`
   generates).  Hence every nonzero factor ring is right Artinian.
5. `R` is right bounded (right FPF), so `R / cR` has finite length for regular `c`, and fractional
   duality turns this into ACC on left ideals.
-/

variable {R : Type u} [Ring R]

/-- **T_101928**: a right hereditary, right FPF ring is left Noetherian. -/
@[dart_ring_theorem]
theorem T_101928 : P_70.right R ∧ P_79.{u}.right R → P_64.left R :=
  fun ⟨hh, hf⟩ => RightHereditaryFPF.P_64_left hh hf

/-- Mirror of **T_101928**: a left hereditary, left FPF ring is right Noetherian. -/
theorem T_101928_left : P_70.left R ∧ P_79.{u}.left R → P_64.right R :=
  fun ⟨hh, hf⟩ => RightHereditaryFPF.P_64_left (R := Rᵐᵒᵖ)
    (P_70.well_defined (RingEquiv.opOp R) hh) (P_79.well_defined (RingEquiv.opOp R) hf)

end DartLean
