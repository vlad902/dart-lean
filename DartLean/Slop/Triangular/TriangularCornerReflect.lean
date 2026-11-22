module

public import DartLean.Slop.Triangular.TriangularExtra
public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # Properties of a triangular ring reflected from (or refuted by) its corners

Three independent generic facts about `[[A, N], [0, B]]`, all used by the triangular rings
`RING_000046`, `RING_000097`, `RING_000126`:

* **Never reversible** (`Triangular.not_P_35`) — `[[0,n],[0,0]]·[[1,0],[0,0]] = 0` but
  `[[1,0],[0,0]]·[[0,n],[0,0]] = [[0,n],[0,0]] ≠ 0`.  (This is strictly stronger than
  `Triangular.not_P_32` of `TriangularExtra.lean`, since reversible ⟹ semicommutative.)
* **NI when both corners are reduced** (`Triangular.P_33_of_isReduced`) — the nilpotent elements
  are then exactly the off-diagonal ones, which form a square-zero two-sided ideal.
* **Corner refutations** — the corner maps `[[A,N],[0,B]] ↠ A` and `↠ B` are surjective ring
  homomorphisms, so any property that passes along surjections (π-regularity, Artinian) refutes
  the triangular ring as soon as it fails for a corner.
-/

/-- **π-regularity (`PROP_000046`) passes along any surjective ring homomorphism.** -/
theorem P_46_of_surjective {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_46 R) : P_46 S := by
  intro b
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨x, n, hn, hx⟩ := h a
  refine ⟨f x, n, hn, ?_⟩
  rw [← map_pow, ← map_mul, ← map_mul, hx]

/-- **A π-regular commutative domain is a field.**  For `a ≠ 0`, `aⁿ x aⁿ = aⁿ` cancels to
`aⁿ x = 1`, so `a` is a unit. -/
theorem isField_of_P_46_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    (h : P_46 R) : IsField R := by
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨x, n, hn, hx⟩ := h a
  have hpow : a ^ n ≠ 0 := pow_ne_zero _ ha
  have hcancel : x * a ^ n = 1 := by
    refine mul_left_cancel₀ hpow ?_
    rw [mul_one, ← mul_assoc, hx]
  refine ⟨x * a ^ (n - 1), ?_⟩
  rw [← mul_assoc, mul_comm a x, mul_assoc, ← pow_succ']
  rwa [Nat.sub_add_cancel hn]

namespace Triangular

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **A triangular ring with nonzero off-diagonal part is never reversible** (`PROP_000035`). -/
theorem not_P_35 [Nontrivial N] : ¬ P_35 (Triangular A B N) := by
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  intro h
  have hz := h (off n) e (off_mul_e n)
  rw [e_mul_off] at hz
  exact hn (off_eq_zero_iff.mp hz)

/-- **The nilpotent elements of a triangular ring with reduced corners are exactly the
off-diagonal ones.** -/
theorem isNilpotent_iff_fst_eq_zero [IsReduced A] [IsReduced B] {x : Triangular A B N} :
    IsNilpotent x ↔ x.fst = 0 := by
  constructor
  · intro hx
    have h1 : IsNilpotent x.fst.1 :=
      (hx.map (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N))).map (RingHom.fst A B)
    have h2 : IsNilpotent x.fst.2 :=
      (hx.map (TrivSqZeroExt.fstRingHom (A × B) (TriBimod A B N))).map (RingHom.snd A B)
    exact Prod.ext h1.eq_zero h2.eq_zero
  · intro hx
    rw [eq_off_of_fst_eq_zero hx]
    exact isNilpotent_off _

/-- **`PROP_000033` (NI) for a triangular ring with reduced corners**: the nilpotent elements are
the off-diagonal ones, a square-zero two-sided ideal. -/
theorem P_33_of_isReduced [IsReduced A] [IsReduced B] : P_33 (Triangular A B N) := by
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩ <;>
    rw [isNilpotent_iff_fst_eq_zero] at *
  · rw [TrivSqZeroExt.fst_add, ha, hb, add_zero]
  · rw [TrivSqZeroExt.fst_mul, ha, mul_zero]
  · rw [TrivSqZeroExt.fst_mul, ha, zero_mul]

/-- A property refuted on the upper corner `A` is refuted on `[[A, N], [0, B]]`, for any property
that passes along surjective ring homomorphisms. -/
theorem not_P_46_of_corner (h : ¬ P_46 A) : ¬ P_46 (Triangular A B N) :=
  fun hR => h (P_46_of_surjective fstRingHom fstRingHom_surjective' hR)

/-- **`PROP_000063` (Artinian) fails on the left as soon as the upper corner is not Artinian.** -/
theorem not_P_63_of_corner (h : ¬ IsArtinianRing A) : ¬ P_63.left (Triangular A B N) :=
  fun hR => h (Function.Surjective.isArtinianRing (f := fstRingHom (A := A) (B := B) (N := N))
    fstRingHom_surjective' (H := hR))

theorem opFstRingHom_surjective :
    Function.Surjective (RingHom.op (fstRingHom (A := A) (B := B) (N := N))) := by
  intro y
  obtain ⟨x, hx⟩ := fstRingHom_surjective' (A := A) (B := B) (N := N) y.unop
  exact ⟨MulOpposite.op x, MulOpposite.unop_injective hx⟩

/-- **`PROP_000063` (Artinian) fails on the right as soon as `Aᵐᵒᵖ` is not Artinian.** -/
theorem not_P_63_op_of_corner (h : ¬ IsArtinianRing Aᵐᵒᵖ) :
    ¬ P_63.right (Triangular A B N) :=
  fun hR => h (Function.Surjective.isArtinianRing
    (f := RingHom.op (fstRingHom (A := A) (B := B) (N := N))) opFstRingHom_surjective (H := hR))

end Triangular

end DartLean
