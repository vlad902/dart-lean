module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_222.Properties
public import DartLean.Slop.Rings.R_209.Def

@[expose] public section

namespace DartLean

open EndFinsupp

namespace RR_240

/-- The diagonal of an element of `R_222` is eventually constant (equal to its scalar part). -/
theorem diagHom_mem (x : R_222) : R_222.diagHom x ∈ evConstSubring := by
  obtain ⟨-, c, n, hn⟩ := R_222.toEnd_mem x
  refine ⟨c, n, fun i hi => ?_⟩
  rw [R_222.diagHom_apply, entry_def, hn i hi, Finsupp.single_eq_same, mul_one]

/-- The diagonal map `R_222 → R_209`. -/
noncomputable def diag : R_222 →+* R_209 :=
  RingHom.codRestrict R_222.diagHom evConstSubring diagHom_mem

/-- A diagonal matrix with eventually constant diagonal lies in `R_222`. -/
theorem diagEnd_mem {q : ℕ → ℚ} (hq : EvConstQ q) : R_176.diagEnd q ∈ R_222Sub := by
  obtain ⟨c, N, hN⟩ := hq
  refine ⟨R_176.diagEnd_mem q, c, N, fun i hi v => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply, mul_add]
  | single j b =>
    rw [R_176.diagEnd_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [hN _ hi]
    · rw [mul_zero]

theorem diag_surjective : Function.Surjective diag := by
  rintro ⟨q, hq⟩
  refine ⟨⟨R_176.diagEnd q, diagEnd_mem hq⟩, Subtype.ext (funext fun i => ?_)⟩
  change entry (R_176.diagEnd q) i i = q i
  rw [R_176.entry_diagEnd, ite_eq_left rfl]

end RR_240

/-- `RINGRELATION_000240`: `RING_000209` (eventually constant sequences in `ℚ`) `IMAGE_OF`
`RING_000222`, via the diagonal `x ↦ (x_{ii})ᵢ` (whose kernel is `J(R_222)`). -/
@[dart_ring_rel]
theorem RR_240 : ImageOf R_209 R_222 := ⟨RR_240.diag, RR_240.diag_surjective⟩

end DartLean
