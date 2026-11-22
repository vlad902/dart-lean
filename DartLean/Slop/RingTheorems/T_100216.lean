module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingTheorems.T_420
public import DartLean.Slop.RingTheorems.T_421

@[expose] public section

universe u

namespace DartLean

/-! # `T_100216` — a right Rickart ring is right McCoy iff it is reduced

**Source** (extended here, so not the rule's citation): V. Camillo, T. K. Kwak and Y. Lee, *On a generalization of
McCoy rings*, J. Korean Math. Soc. 50 (2013), no. 5, 959–972, running text before Example 13
(p. 968): a von Neumann regular ring is reduced iff it is right (left) McCoy.  The McCoy part is
T. K. Kwak and Y. Lee, *Rings over which coefficients of nilpotent polynomials are nilpotent*,
Internat. J. Algebra Comput. 21 (2011) 745–762, Theorem 20 (6) ⟹ (5) (cited by Camillo–Kwak–Lee as
"Theorem 19"); its proof uses regularity essentially.

**Generalization.**  The entry has *von Neumann regular* as the standing hypothesis.  The proof
below only uses that the ring is *right Rickart*, so `T_100216` is: *for a right Rickart ring,
right McCoy ⟺ reduced* (mirror `T_100216_left`).  Von Neumann regular rings are Rickart on both
sides, so the entry is the corollary `T_100216_entry`.  The Rickart form goes beyond the source.

Proof (left-handed core `isReduced_of_P_72_left_of_P_156_left`): let `a² = 0`, and write
`l(a) = R f` with `f² = f` (left Rickart).  Then `f a = 0` and `a = a f` (as `a ∈ l(a)`).  The
polynomials `F = -a + (1 - f) X` and `G = a + f X` satisfy `F G = 0`; if `a ≠ 0` both are nonzero,
so left McCoy gives `r ≠ 0` with `r a = 0 = r f`, but then `r ∈ R f` forces `r = r f = 0`.  Hence
`R` has no nonzero square-zero elements, i.e. is reduced.  The converse is
reduced ⟹ Armendariz ⟹ McCoy (`T_420`, `T_421`). -/

variable {R : Type u} [Ring R]

open Polynomial

namespace T100216

end T100216

open T100216 in
/-- **Left Rickart ∧ left McCoy ⟹ reduced.** -/
theorem isReduced_of_P_72_left_of_P_156_left (h72 : P_72.left R) (h156 : P_156.left R) :
    IsReduced R := by
  refine DartLean.DuoDistributive.isReduced_of_sq fun a ha => ?_
  by_contra ha0
  obtain ⟨f, hf, hL⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 a
  have hmem : ∀ z : R, z * a = 0 ↔ ∃ t, t * f = z := fun z => by
    rw [← mem_leftAnnihilator_singleton, hL, Ideal.mem_span_singleton']
  have hfa : f * a = 0 := (hmem f).mpr ⟨1, one_mul f⟩
  have haf : a * f = a := by
    obtain ⟨t, ht⟩ := (hmem a).mp ha
    rw [← ht, mul_assoc, hf.eq]
  have hff : f * f = f := hf.eq
  set F : R[X] := C (-a) + C (1 - f) * X with hF
  set G : R[X] := C a + C f * X with hG
  have hFG : F * G = 0 := by
    have e1 : F * G = C (-a) * C a + (C (-a) * C f + C (1 - f) * C a) * X
        + C (1 - f) * C f * X ^ 2 := by
      rw [hF, hG, pow_two]
      calc (C (-a) + C (1 - f) * X) * (C a + C f * X)
          = C (-a) * C a + C (-a) * C f * X + C (1 - f) * (X * C a)
            + C (1 - f) * (X * C f) * X := by noncomm_ring
        _ = _ := by rw [X_mul_C, X_mul_C]; noncomm_ring
    rw [e1, ← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_add]
    have z1 : -a * a = 0 := by rw [neg_mul, ha, neg_zero]
    have z2 : -a * f + (1 - f) * a = 0 := by
      rw [neg_mul, haf, sub_mul, one_mul, hfa]; abel
    have z3 : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hff, sub_self]
    rw [z1, z2, z3]; simp
  have hF0 : F ≠ 0 := fun h => ha0 (by
    have := congrArg (fun p => p.coeff 0) h
    simpa [hF] using this)
  have hG0 : G ≠ 0 := fun h => ha0 (by
    have := congrArg (fun p => p.coeff 0) h
    simpa [hG] using this)
  obtain ⟨r, hr0, hrG⟩ := h156 F G hF0 hG0 hFG
  have hra : r * a = 0 := by
    have := congrArg (fun p => p.coeff 0) hrG
    simpa [hG, coeff_C_mul] using this
  have hrf : r * f = 0 := by
    have := congrArg (fun p => p.coeff 1) hrG
    simpa [hG, coeff_C_mul] using this
  obtain ⟨t, rfl⟩ := (hmem r).mp hra
  apply hr0
  rw [← hrf, mul_assoc, hff]

/-- Mirror: right Rickart ∧ right McCoy ⟹ reduced. -/
theorem isReduced_of_P_72_right_of_P_156_right (h72 : P_72.right R) (h156 : P_156.right R) :
    IsReduced R :=
  P_10.symmetric_iff R |>.mpr (isReduced_of_P_72_left_of_P_156_left (R := Rᵐᵒᵖ) h72 h156)

/-- **T_100216, generalized**: for a right Rickart ring, *right McCoy ⟺ reduced*. -/
@[dart_ring_theorem]
theorem T_100216 :
    P_72.right R ∧ P_156.right R ↔ P_72.right R ∧ P_10 R :=
  and_congr_right_iff.mpr fun hc0 => (show P_72.right R → (P_156.right R ↔ P_10 R) from fun h72 =>
  ⟨isReduced_of_P_72_right_of_P_156_right h72, fun h => (T_421 (T_420 h)).2⟩) hc0

/-- Mirror of `T_100216`: for a left Rickart ring, *left McCoy ⟺ reduced*. -/
theorem T_100216_left : P_72.left R → (P_156.left R ↔ P_10 R) := fun h72 =>
  ⟨isReduced_of_P_72_left_of_P_156_left h72, fun h => (T_421 (T_420 h)).1⟩

/-- **T_100216** as stated (Camillo–Kwak–Lee): *for a von Neumann regular ring, reduced ⟺ right
McCoy*. -/
theorem T_100216_entry : P_14 R → (P_10 R ↔ P_156.right R) := fun h =>
  ((and_congr_right_iff.mp T_100216 (KaschNonsingular.P_72_left_of_regular (R := Rᵐᵒᵖ)
    fun a => (P_14.symmetric h) a |>.imp fun _ hb => hb.symm))).symm

end DartLean
