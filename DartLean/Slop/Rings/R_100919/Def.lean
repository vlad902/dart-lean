module

public import DartLean.Slop.Rings.R_118.ParamNonempty
public import DartLean.Slop.Rings.R_118.LeftDivision
public import DartLean.Slop.Rings.R_100919.AlmostAllProduct.Basic
public import DartLean.Slop.Regular.OreIBN
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-! # R_100919: sequences in `∏_ℕ D` almost all in Cohn's simple left PID

This ring has no DaRT `RING` id.

* `T = K[t; α, δ]` is Cohn's simple left principal ideal domain (`R_118.Gen prm`, with
  `t a = α(a) t + δ(a)`); DaRT's `RING_000118` is the member `prm = R_118.Param.cohnOp`.
* `T` is a left PID, hence a left Ore domain (`oreSet`), and `D = T⁰⁻¹ T` is its left classical
  quotient division ring (`D`), with `T ↪ D` by `ι`. Every `q ∈ D` is `s⁻¹ r` with `r, s ∈ T`.
* `R_100919 prm = {x ∈ ∏_ℕ D : xₙ ∈ T for all but finitely many n}`
  (`R_100919.ring`), the shape of D. Herbera, P. Menal, J. Algebra **122** (1989),
  Prop. 1.5.

Every fact proved here holds for every `prm : R_118.Param`. -/

namespace DartLean

namespace R_100919

universe u

variable (prm : R_118.Param.{u})

/-- `T = K[t; α, δ]` is a left Ore domain (a left PID is left Bezout). The Ore data is chosen once
here and used for `D`. -/
@[instance_reducible]
noncomputable def oreSet : OreLocalization.OreSet (nonZeroDivisors (R_118.Gen prm)) :=
  (nonempty_oreSet_of_isBezout (R := R_118.Gen prm)).some

/-- The left classical quotient division ring `D` of `T = K[t; α, δ]`. -/
@[implicit_reducible]
def D : Type u :=
  letI := oreSet prm
  OreLocalization (nonZeroDivisors (R_118.Gen prm)) (R_118.Gen prm)

noncomputable instance : DivisionRing (D prm) :=
  letI := oreSet prm
  inferInstanceAs (DivisionRing (OreLocalization (nonZeroDivisors (R_118.Gen prm))
    (R_118.Gen prm)))

/-- The embedding `T → D`, `r ↦ r/1`. -/
noncomputable def ι : R_118.Gen prm →+* D prm :=
  letI := oreSet prm
  OreLocalization.numeratorRingHom

theorem ι_injective : Function.Injective (ι prm) := by
  let _ := oreSet prm
  exact OreLocalization.numeratorHom_inj (fun s hs => (mem_nonZeroDivisors_iff'.mp hs).1)

/-- `T` as a subring of `D`. -/
noncomputable def Tsub : Subring (D prm) := (ι prm).range

theorem mem_Tsub {q : D prm} : q ∈ Tsub prm ↔ ∃ r, ι prm r = q := Iff.rfl

/-- **Left fractions.** Every `q ∈ D` is `s⁻¹ r`: some nonzero `s ∈ T` has `s q ∈ T`. -/
theorem exists_left_denom (q : D prm) : ∃ s : R_118.Gen prm, s ≠ 0 ∧ ι prm s * q ∈ Tsub prm := by
  let _ := oreSet prm
  induction q using OreLocalization.ind with
  | _ r s =>
    refine ⟨s, nonZeroDivisors.coe_ne_zero s, r, ?_⟩
    change OreLocalization.numeratorHom r = OreLocalization.numeratorHom (s : R_118.Gen prm) *
      (r /ₒ s : OreLocalization (nonZeroDivisors (R_118.Gen prm)) (R_118.Gen prm))
    rw [OreLocalization.numeratorHom_apply, OreLocalization.numeratorHom_apply,
      OreLocalization.mul_cancel]

/-- **Common left denominators.** Every finite family in `D` has a common left denominator in
`T`. -/
theorem exists_common_left_denom (s : Finset (D prm)) :
    ∃ d : R_118.Gen prm, d ≠ 0 ∧ ∀ q ∈ s, ι prm d * q ∈ Tsub prm := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q s _ ih =>
    obtain ⟨d, hd0, hd⟩ := ih
    obtain ⟨d', hd'0, hd'⟩ := exists_left_denom prm q
    let _ := oreSet prm
    let d'' : nonZeroDivisors (R_118.Gen prm) := ⟨d', mem_nonZeroDivisors_of_ne_zero hd'0⟩
    have he := OreLocalization.ore_eq (S := nonZeroDivisors (R_118.Gen prm)) d d''
    set a := OreLocalization.oreNum (S := nonZeroDivisors (R_118.Gen prm)) d d''
    set b := OreLocalization.oreDenom (S := nonZeroDivisors (R_118.Gen prm)) d d''
    -- `he : b * d = a * d'`; the new denominator is `b d`.
    refine ⟨(b : R_118.Gen prm) * d, mul_ne_zero (nonZeroDivisors.coe_ne_zero b) hd0, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [he, map_mul, mul_assoc]
      exact (Tsub prm).mul_mem ⟨a, rfl⟩ hd'
    · rw [map_mul, mul_assoc]
      exact (Tsub prm).mul_mem ⟨b, rfl⟩ (hd x hx)

end R_100919

open R_100919

/-- `R_100919` is indexed by `R_118`'s parameters. -/
abbrev R_100919.Param.{v} := R_118.Param.{v}

/-- Vacuity guard: the family is nonempty. -/
instance R_100919.Param.nonempty : Nonempty R_100919.Param.{u} := R_118.Param.nonempty

/-- **R_100919**: the sequences in `∏_ℕ D` that lie in `T = K[t; α, δ]` (Cohn's simple left PID,
`R_118.Gen prm`) at almost all coordinates, `D` the left classical quotient division ring of
`T`. -/
@[implicit_reducible]
def R_100919 (prm : R_100919.Param.{u}) : Type u := R_100919.ring (Tsub prm)

variable (prm : R_100919.Param.{u})

noncomputable instance : Ring (R_100919 prm) :=
  inferInstanceAs (Ring (R_100919.ring (Tsub prm)))

instance : Nontrivial (R_100919 prm) :=
  inferInstanceAs (Nontrivial (R_100919.ring (Tsub prm)))

end DartLean
