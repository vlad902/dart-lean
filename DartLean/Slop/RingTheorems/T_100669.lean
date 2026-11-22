module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import Mathlib.RingTheory.Idempotents

@[expose] public section

universe u

open Polynomial

namespace DartLean

/-! # `T_100669` — semiprime ∧ left McCoy ∧ nonzero socle (either side) ⟹ IBN

Side code `4` ("left or right") is formalized as `P_100.left R ∨ P_100.right R`.

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
1. *A division corner.*  A minimal left ideal of a semiprime ring is `R e` with `e ≠ 0`
   idempotent (Brauer's lemma, `exists_isIdempotentElem_of_isAtom`), and then `e R e` is a
   division ring (`exists_corner_inverse`).  For a minimal right ideal apply this in `Rᵐᵒᵖ`; the
   corner condition is self-dual.
2. *Peirce vanishing.*  Let `u = e x (1 - e)`.  With `f = e + u t`, `g = (1 - e) - u t` we have
   `f g = 0` over `R[t]`.  If `u ≠ 0`, left McCoy gives `r ≠ 0` with `r g = 0`, i.e.
   `r = r e` and `r u = 0`.  Semiprimeness gives `s` with `e s r ≠ 0` (else `r R r = r e R r = 0`),
   and `e s r ∈ e R e` has a left inverse `q` there, so `u = e u = q e s r u = 0`.  Hence
   `e R (1 - e) = 0`.
3. *IBN.*  Now `r ↦ e r e` is a unital ring map `R → e R e` (since `e r = e r e`) onto a division
   ring, and IBN pulls back along ring maps (`invariantBasisNumber_of_ringHom`).
-/

namespace T100669

variable {R : Type u} [Ring R]

/-- `e` is a nonzero idempotent whose corner `e R e` is a division ring, elementwise. -/
def CornerDiv (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ a : R, e * a * e ≠ 0 →
    ∃ b : R, (e * b * e) * (e * a * e) = e ∧ (e * a * e) * (e * b * e) = e

/-- A semiprime ring with nonzero left socle has a division corner. -/
theorem exists_cornerDiv (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hsoc : Ring.socle R ≠ ⊥) : ∃ e : R, CornerDiv e := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal R, IsAtom I := by
    by_contra h
    push Not at h
    apply hsoc
    rw [socle_eq_sSup_atoms]
    have : {p : Ideal R | IsAtom p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
    rw [this, sSup_empty]
  obtain ⟨e, he, he0, rfl⟩ := exists_isIdempotentElem_of_isAtom hsemi hI
  exact ⟨e, he, he0, fun a ha => exists_corner_inverse he hI ha⟩

/-- The division-corner condition is self-dual. -/
theorem cornerDiv_unop {e : Rᵐᵒᵖ} (h : CornerDiv e) : CornerDiv e.unop := by
  obtain ⟨he, he0, hinv⟩ := h
  refine ⟨?_, fun h0 => he0 (MulOpposite.unop_injective h0), fun a ha => ?_⟩
  · change e.unop * e.unop = e.unop
    rw [← MulOpposite.unop_mul, he.eq]
  · have ha' : e * MulOpposite.op a * e ≠ 0 := by
      intro h0
      apply ha
      have := congrArg MulOpposite.unop h0
      simpa [mul_assoc] using this
    obtain ⟨b, h1, h2⟩ := hinv _ ha'
    refine ⟨b.unop, ?_, ?_⟩
    · have := congrArg MulOpposite.unop h2
      simpa [mul_assoc] using this
    · have := congrArg MulOpposite.unop h1
      simpa [mul_assoc] using this

/-- The polynomial identity `(e + u t) ((1 - e) - u t) = 0`. -/
theorem mul_eq_zero_poly {e u : R} (he : IsIdempotentElem e) (heu : e * u = u)
    (hue : u * (1 - e) = u) (huu : u * u = 0) :
    (C e + C u * X) * (C (1 - e) - C u * X) = 0 := by
  have hX : ∀ a : R, X * C a = C a * X := fun a => (commute_X (C a)).eq
  have h1 : C e * C (1 - e) = 0 := by
    rw [← C_mul, mul_sub, mul_one, he.eq, sub_self, map_zero]
  have h2 : C e * (C u * X) = C u * X := by rw [← mul_assoc, ← C_mul, heu]
  have h3 : C u * X * C (1 - e) = C u * X := by
    rw [mul_assoc, hX, ← mul_assoc, ← C_mul, hue]
  have h4 : C u * X * (C u * X) = 0 := by
    rw [mul_assoc, ← mul_assoc X, hX, mul_assoc, ← mul_assoc, ← C_mul, huu, map_zero, zero_mul]
  rw [add_mul, mul_sub, mul_sub, h1, h2, h3, h4]
  abel

/-- **Peirce vanishing**: left McCoy plus a division corner in a semiprime ring. -/
theorem peirce_eq_zero (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hmc : P_156.left R) {e : R} (hc : CornerDiv e) (x : R) : e * x * (1 - e) = 0 := by
  obtain ⟨he, he0, hinv⟩ := hc
  set u := e * x * (1 - e) with hu
  by_contra hu0
  have heu : e * u = u := by rw [hu, ← mul_assoc, ← mul_assoc, he.eq]
  have hue : u * (1 - e) = u := by
    have h11 : (1 - e) * (1 - e) = 1 - e := by
      rw [sub_mul, one_mul, mul_sub, mul_one, he.eq, sub_self, sub_zero]
    rw [hu, mul_assoc (e * x), h11]
  have huu : u * u = 0 := by
    have : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    rw [hu]
    calc e * x * (1 - e) * (e * x * (1 - e)) = e * x * ((1 - e) * e) * (x * (1 - e)) := by
          simp only [mul_assoc]
      _ = 0 := by rw [this, mul_zero, zero_mul]
  have hf : C e + C u * X ≠ 0 := by
    intro h
    have := congrArg (·.coeff 0) h
    exact he0 (by simpa using this)
  have hg : C (1 - e) - C u * X ≠ 0 := by
    intro h
    have := congrArg (·.coeff 1) h
    exact hu0 (by simpa [coeff_one] using this)
  obtain ⟨r, hr0, hrg⟩ := hmc _ _ hf hg (mul_eq_zero_poly he heu hue huu)
  have hr1 : r * (1 - e) = 0 := by
    have := congrArg (·.coeff 0) hrg
    simpa using this
  have hr2 : r * u = 0 := by
    have := congrArg (·.coeff 1) hrg
    simpa [coeff_one] using this
  have hre : r * e = r := by
    rw [mul_sub, mul_one, sub_eq_zero] at hr1
    exact hr1.symm
  obtain ⟨s, hs⟩ : ∃ s : R, e * s * r ≠ 0 := by
    by_contra h
    push Not at h
    apply hr0
    apply hsemi
    intro t
    have : r * t * r = r * (e * t * r) :=
      calc r * t * r = r * e * t * r := by rw [hre]
        _ = r * (e * t * r) := by simp only [mul_assoc]
    rw [this, h t, mul_zero]
  have hform : e * (s * r) * e = e * s * r := by
    rw [mul_assoc e (s * r) e, mul_assoc s r e, hre, ← mul_assoc]
  obtain ⟨b, hb, -⟩ := hinv (s * r) (by rw [hform]; exact hs)
  rw [hform] at hb
  apply hu0
  calc u = e * u := heu.symm
    _ = (e * b * e) * (e * s * r) * u := by rw [hb]
    _ = (e * b * e) * (e * s) * (r * u) := by simp only [mul_assoc]
    _ = 0 := by rw [hr2, mul_zero]

/-- **IBN from a division corner with vanishing Peirce component.** -/
theorem invariantBasisNumber_of_cornerDiv {e : R} (hc : CornerDiv e)
    (hp : ∀ x : R, e * x * (1 - e) = 0) : InvariantBasisNumber R := by
  obtain ⟨he, he0, hinv⟩ := hc
  have hre : ∀ r : R, e * r * e = e * r := by
    intro r
    have := hp r
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  let φ : R →+* he.Corner :=
    { toFun := fun r => ⟨e * r * e, ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (by
        change e * 1 * e = e
        rw [mul_one, he.eq])
      map_mul' := fun r s => Subtype.ext (by
        change e * (r * s) * e = e * r * e * (e * s * e)
        rw [hre r, show e * r * (e * s * e) = e * r * e * s * e by simp only [mul_assoc], hre r,
          mul_assoc e r s])
      map_zero' := Subtype.ext (by simp; rfl)
      map_add' := fun r s => Subtype.ext (by
        change e * (r + s) * e = e * r * e + e * s * e
        rw [mul_add, add_mul]) }
  have hnt : Nontrivial he.Corner :=
    ⟨⟨1, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
  have hunit : ∀ q : he.Corner, IsUnit q ∨ q = 0 := by
    rintro ⟨v, a, rfl⟩
    by_cases hv : e * a * e = 0
    · exact Or.inr (Subtype.ext hv)
    · obtain ⟨b, h1, h2⟩ := hinv a hv
      left
      exact ⟨⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, Subtype.ext h2, Subtype.ext h1⟩, rfl⟩
  let : DivisionRing he.Corner := DivisionRing.ofIsUnitOrEqZero hunit
  exact invariantBasisNumber_of_ringHom φ

/-- The left-McCoy core, for an arbitrary socle side once a division corner is known. -/
theorem core (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (hmc : P_156.left R)
    (hsoc : Ring.socle R ≠ ⊥ ∨ Ring.socle Rᵐᵒᵖ ≠ ⊥) : InvariantBasisNumber R := by
  obtain ⟨e, he⟩ : ∃ e : R, CornerDiv e := by
    rcases hsoc with h | h
    · exact exists_cornerDiv hsemi h
    · obtain ⟨e, he⟩ := exists_cornerDiv (R := Rᵐᵒᵖ) (P_11.symmetric hsemi) h
      exact ⟨_, cornerDiv_unop he⟩
  exact invariantBasisNumber_of_cornerDiv he (peirce_eq_zero hsemi hmc he)

end T100669

open T100669

/-- **T_100669**: a semiprime left McCoy ring with nonzero left or right socle has IBN. -/
@[dart_ring_theorem]
theorem T_100669 {R : Type u} [Ring R] :
    P_156.left R ∧ P_11 R ∧ (P_100.left R ∨ P_100.right R) → P_44 R :=
  fun ⟨h156, h11, h100⟩ => core h11 h156 h100

/-- **T_100669, mirror**: a semiprime right McCoy ring with nonzero left or right socle has IBN. -/
theorem T_100669_right {R : Type u} [Ring R] (h156 : P_156.right R) (h11 : P_11 R)
    (h100 : P_100.left R ∨ P_100.right R) : P_44 R := by
  have hsoc : Ring.socle Rᵐᵒᵖ ≠ ⊥ ∨ Ring.socle Rᵐᵒᵖᵐᵒᵖ ≠ ⊥ := by
    rcases h100 with h | h
    · exact Or.inr (P_100.well_defined (RingEquiv.opOp R) h)
    · exact Or.inl h
  have := core (R := Rᵐᵒᵖ) (P_11.symmetric h11) h156 hsoc
  exact MulOpposite.invariantBasisNumber_iff.mp this

end DartLean
