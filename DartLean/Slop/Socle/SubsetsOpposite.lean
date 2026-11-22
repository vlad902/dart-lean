module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

namespace DartLean

open MulOpposite

/-! # DART's right-hand subset cells, transported along a ring isomorphism

DART records the right socle (`SUBSET_000007`) and the right singular ideal (`SUBSET_000005`)
separately from their left counterparts (`SUBSET_000008` / `SUBSET_000006`), even for a
commutative ring where the two obviously agree.  Per this repo's side convention the *right*
cell is a statement about `Rᵐᵒᵖ` — `socle Rᵐᵒᵖ`, `singularIdeal Rᵐᵒᵖ` — so it is not literally
the left statement, but for a commutative ring it is one rewrite away: `RingEquiv.toOpposite R`
is a ring isomorphism `R ≃+* Rᵐᵒᵖ`, and both constructions transport along ring isomorphisms
(`socle_map`, `isEssential_leftAnnihilator_congr`).

This file packages that transport once — first along an arbitrary ring isomorphism
`φ : R ≃+* S` (used with an *anti*-automorphism's `R ≃+* Rᵐᵒᵖ`, e.g. `R_170.revEquiv`), then for
a commutative ring via `RingEquiv.toOpposite` — so that a ring's right-hand socle /
singular-ideal cell is a one-line consequence of its left-hand one. -/

section Equiv

variable {R S : Type u} [Ring R] [Ring S]

/-- Membership in the socle transports along a ring isomorphism. -/
theorem mem_socle_congr (φ : R ≃+* S) {z : S} : z ∈ Ring.socle S ↔ φ.symm z ∈ Ring.socle R := by
  rw [← socle_map φ]
  exact (Ideal.symm_apply_mem_of_equiv_iff (I := Ring.socle R) (f := φ) (y := z)).symm

/-- Membership in the singular ideal transports along a ring isomorphism. -/
theorem mem_singularIdeal_congr (φ : R ≃+* S) {z : S} :
    z ∈ singularIdeal S ↔ φ.symm z ∈ singularIdeal R := by
  rw [mem_singularIdeal, mem_singularIdeal]
  have h := isEssential_leftAnnihilator_congr φ (φ.symm z)
  rwa [φ.apply_symm_apply] at h

end Equiv

section CommRing

variable (R : Type u) [CommRing R]

/-! ### The socle -/

/-- For a commutative ring, `soc(Rᵐᵒᵖ)` is the image of `soc(R)` under `op`. -/
theorem socle_op_eq_map_toOpposite :
    Ring.socle Rᵐᵒᵖ = (Ring.socle R).map (RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ) :=
  (socle_map (RingEquiv.toOpposite R)).symm

variable {R}

/-- Membership in the *right* socle of a commutative ring, read off the left socle. -/
theorem unop_mem_socle_op_iff {z : Rᵐᵒᵖ} : z ∈ Ring.socle Rᵐᵒᵖ ↔ unop z ∈ Ring.socle R := by
  rw [socle_op_eq_map_toOpposite]
  constructor
  · intro h
    have := Ideal.symm_apply_mem_of_equiv_iff (I := Ring.socle R) (f := RingEquiv.toOpposite R)
      (y := z)
    exact this.mpr h
  · intro h
    exact (Ideal.symm_apply_mem_of_equiv_iff (I := Ring.socle R) (f := RingEquiv.toOpposite R)
      (y := z)).mp h

theorem op_mem_socle_op_iff {x : R} : op x ∈ Ring.socle Rᵐᵒᵖ ↔ x ∈ Ring.socle R :=
  unop_mem_socle_op_iff

/-- The *right* socle of a commutative ring as a set: the `op`-image of the left socle. -/
theorem coe_socle_op_eq (s : Set R) (h : (Ring.socle R : Set R) = s) :
    (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = op '' s := by
  ext z
  rw [Set.mem_image]
  constructor
  · intro hz
    exact ⟨unop z, by rw [← h]; exact unop_mem_socle_op_iff.mp hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact op_mem_socle_op_iff.mpr (by rw [← SetLike.mem_coe, h]; exact hx)

/-- A principal left socle stays principal on the right: `soc(R) = (x)` gives
`soc(Rᵐᵒᵖ) = (op x)`. -/
theorem socle_op_eq_span_op {x : R} (h : Ring.socle R = Ideal.span {x}) :
    Ring.socle Rᵐᵒᵖ = Ideal.span {op x} := by
  rw [socle_op_eq_map_toOpposite, h, Ideal.map_span]
  congr 1
  simp

/-! ### The singular ideal -/

/-- Membership in the *right* singular ideal of a commutative ring, read off the left one. -/
theorem unop_mem_singularIdeal_op_iff {z : Rᵐᵒᵖ} :
    z ∈ singularIdeal Rᵐᵒᵖ ↔ unop z ∈ singularIdeal R := by
  rw [mem_singularIdeal, mem_singularIdeal]
  have h := isEssential_leftAnnihilator_congr (RingEquiv.toOpposite R) (unop z)
  simpa using h

theorem op_mem_singularIdeal_op_iff {x : R} :
    op x ∈ singularIdeal Rᵐᵒᵖ ↔ x ∈ singularIdeal R :=
  unop_mem_singularIdeal_op_iff

/-- The *right* singular ideal of a commutative ring as a set: the `op`-image of the left one. -/
theorem coe_singularIdeal_op_eq (s : Set R) (h : (singularIdeal R : Set R) = s) :
    (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) = op '' s := by
  ext z
  rw [Set.mem_image]
  constructor
  · intro hz
    refine ⟨unop z, ?_, rfl⟩
    rw [← h]
    exact unop_mem_singularIdeal_op_iff.mp (by simpa using hz)
  · rintro ⟨x, hx, rfl⟩
    have : x ∈ singularIdeal R := by rw [← SetLike.mem_coe, h]; exact hx
    simpa using op_mem_singularIdeal_op_iff.mpr this

end CommRing

end DartLean
