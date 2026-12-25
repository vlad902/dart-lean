module

public import DartLean.Slop.Rings.R_228.Def
public import DartLean.Slop.Rings.R_228.DorrohCoord
public import DartLean.Slop.Socle.SocleZeroCells

@[expose] public section

/-! # Subsets of `RING_000228`

The units, idempotents and zero divisors are described on the eventually periodic integer
sequences, through `R_228.seqEquiv`. -/

namespace DartLean

open R_221

/-- The units of `R_228` are the sequences with every entry `±1`. -/
@[dart_ring_fact]
theorem R_228_units_eq : units R_228 =
    {x | ∀ i, (R_228.seqEquiv x).val i = 1 ∨ (R_228.seqEquiv x).val i = -1} := by
  ext x
  refine ⟨fun hx i => Int.isUnit_iff.mp (IsUnit.map (DorrohExt.ev (D := ℤ) i) hx),
    fun hx => IsUnit.of_mul_eq_one x (DorrohExt.ext_ev (D := ℤ) fun i => ?_)⟩
  rw [map_mul, map_one]
  have h : DorrohExt.ev (D := ℤ) i x = 1 ∨ DorrohExt.ev (D := ℤ) i x = -1 := hx i
  rcases h with h | h <;> rw [h] <;> rfl

/-- The idempotents of `R_228` are the sequences with every entry `0` or `1`. -/
@[dart_ring_fact]
theorem R_228_idempotents_eq : idempotents R_228 =
    {x | ∀ i, (R_228.seqEquiv x).val i = 0 ∨ (R_228.seqEquiv x).val i = 1} :=
  DorrohExt.idempotents_eq (D := ℤ)

/-- The zero divisors of `R_228` are the sequences with some entry `0`. -/
@[dart_ring_fact]
theorem R_228_zeroDivisors_eq : zeroDivisors R_228 =
    {x | ∃ i, (R_228.seqEquiv x).val i = 0} :=
  DorrohExt.zeroDivisors_eq (D := ℤ)

/-- `R_228` has zero socle, since the coordinates separate points into `ℤ`. -/
@[dart_ring_fact]
theorem R_228_socle_eq : Ring.socle R_228 = ⊥ :=
  socle_eq_bot_of_intHom_separating fun _ hb =>
    (DorrohExt.exists_ev_ne_zero (D := ℤ) hb).imp' (fun i => (DorrohExt.ev i).toAddMonoidHom)
      fun _ h => h

end DartLean
