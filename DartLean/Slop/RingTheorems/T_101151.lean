module

public import DartLean.Slop.Divisibility.BezoutCompressibleHelpers
public import DartLean.Slop.RingTheorems.T_101298.PeirceIdeal
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

namespace T101151

open BezoutSemilocal MulOpposite

/-- Left Bézout, semilocal and right ACC on annihilators imply compressible. -/
theorem p144_of_right_acc {R : Type*} [Ring R] :
    P_67.left R ∧ P_24 R ∧ P_89.right R → P_144 R := by
  rintro ⟨h67, h24, h89⟩
  have : IsBezout R := h67
  refine p144_of_lift h24 fun {e} he c hcen _ hc hec => ?_
  obtain ⟨a, _, hstep, hπa⟩ := exists_left_identity_chain h24 he c hcen hc hec
  let A := fun n => {x : Rᵐᵒᵖ | x * op (1 - a n) = 0}
  have hmem (n : ℕ) (x : Rᵐᵒᵖ) : x ∈ A n ↔ a n * x.unop = x.unop := by
    change x * op (1 - a n) = 0 ↔ _
    rw [← unop_inj]
    change (1 - a n) * x.unop = 0 ↔ _
    rw [sub_mul, one_mul, sub_eq_zero, eq_comm]
  obtain ⟨n, hn⟩ := h89 A (fun n => ⟨{op (1 - a n)}, by ext x; simp [A]⟩) (by
    intro n x hx
    rw [hmem] at hx ⊢
    calc
      a (n + 1) * x.unop = a (n + 1) * (a n * x.unop) := congrArg (a (n + 1) * ·) hx.symm
      _ = x.unop := by rw [← mul_assoc, hstep, hx])
  refine ⟨a n, ?_, hπa n⟩
  exact (hmem n (op (a n))).mp (hn ((hmem (n + 1) (op (a n))).mpr (hstep n)))

end T101151

variable {R : Type u} [Ring R]

/-- *"ring is Bezout on the left or right AND ring is semilocal AND ring is ACC annihilator on
the left `===>` ring is compressible."*

**Citation.**  `citation: []`.  A search of DaRT's publications and the held compressibility papers
(Armendariz–Park 1984, Bergman 1984, Cho–Kim–Lim–Park 1988, Castella 1987/1991) found no source.

**Proof, right Bezout** (`T101151.p144_of_right_acc` applied to `Rᵐᵒᵖ`).  `p144_of_lift` reduces
(for left Bezout `R`) to lifting a central idempotent of `R ⧸ J`; `exists_left_identity_chain`
gives elements `a n` lifting it with `a (n + 1) a n = a n`, and right ACC on the annihilators
`r(1 - a n)` stops the chain, so `a n` is an idempotent lift.

**Proof, left Bezout** (`BezoutCompressible.p144_of_acc` in `DartLean/Slop/Divisibility/BezoutCompressibleHelpers.lean`).
The left Bezout ∧ semiperfect argument (`BezoutSemiperfect.exists_central_of_lift`) needs only
semilocal plus a lift of one central idempotent `f` of `R̄ = R ⧸ J` (the one with `R̄ ē R̄ = R̄ f`).
`BezoutCompressible.lift_of_acc` lifts it.  Write `f = ∑ āᵢ ē b̄ᵢ` and let
`L = R e + ∑ R e bᵢ = R a` (Bezout).  Then `f = β̄ ā`.  Every generator of `L` lies in `eR` and
`(1 - f) ē = 0`, so `(1 - β a) a ∈ J a`, giving `x ∈ l(a)` with `x̄ = 1 - f`.  So `β a + x` is a
unit, `R = l(a) + R a`, and `a = t a²`.  ACC on the left annihilators `l(aᵏ)` gives `c = aᵐ` with
`l(c²) = l(c)` and `c = s c²`.  Fitting: `ε = s c` is an idempotent, `R ε = R a`, and `ε̄ = f`.

**Over the entry.**  Same statement.  Of ACC on left annihilators only "`l(aᵏ)` stabilises for each
element `a`" is used. -/
@[dart_ring_theorem]
theorem T_101151 : (P_67.left R ∨ P_67.right R) ∧ P_24 R ∧ P_89.left R → P_144 R
  | ⟨.inl hb, h24, hacc⟩ => BezoutCompressible.p144_of_acc hb h24 hacc
  | ⟨.inr hb, h24, hacc⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T101151.p144_of_right_acc (R := Rᵐᵒᵖ)
      ⟨hb, P_24.symmetric h24, (RingProperty.left_iff_right_op R).mp hacc⟩)

/-- **Mirror** (side codes `4 ∧ 0 ∧ 3 ⟹ 0`), by `T_101151` at `Rᵐᵒᵖ`. -/
theorem T_101151_right : (P_67.left R ∨ P_67.right R) ∧ P_24 R ∧ P_89.right R → P_144 R :=
  fun ⟨hb, h24, hacc⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101151 (R := Rᵐᵒᵖ) ⟨hb.symm.imp (RingProperty.right_iff_left_op R).1
      (RingProperty.left_iff_right_op R).1, P_24.symmetric h24, hacc⟩)

end DartLean
