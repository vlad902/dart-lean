module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

universe u

namespace DartLean

namespace T_254Aux

variable {R : Type u} [Ring R]

/-- The **left Ore condition** for the monoid `nonZeroDivisors R`, in the exact shape Mathlib's
`OreLocalization.OreSet` demands: for every `r : R` and every non-zero-divisor `s` there are a
non-zero-divisor `u` and an element `v` with `u * r = v * s` (i.e. `Sr ∩ Rs ≠ ∅`).

This is the entire content of **Goldie's theorem** for this rule.  It is proved in
`DartLean/Slop/ChainConditions/Goldie.lean` (`DartLean.Goldie.exists_ore`), following Lam, *Lectures on Modules
and Rings*, (11.13)/(11.14) in the mirror; all this wrapper does is unfold `P_86`/`P_11` into the
three plain hypotheses that proof takes — semiprimeness, ACC on left annihilators, and finite
left uniform dimension. -/
theorem exists_ore_of_goldie_semiprime (hgoldie : P_86.left R) (hsemiprime : P_11 R)
    (r : R) (s : nonZeroDivisors R) :
    ∃ (u : nonZeroDivisors R) (v : R), (u : R) * r = v * (s : R) :=
  Goldie.exists_ore hsemiprime hgoldie.2 hgoldie.1 r s

/-- Package an existence statement of left Ore data into Mathlib's data-carrying `OreSet`.

The `ore_right_cancel` field is free: `s ∈ nonZeroDivisors R` includes `z * s = 0 → z = 0`, so
`r₁ * s = r₂ * s` already forces `r₁ = r₂` and one may take `s' = 1`. -/
@[instance_reducible] noncomputable def oreSetOfExists
    (h : ∀ (r : R) (s : nonZeroDivisors R),
      ∃ (u : nonZeroDivisors R) (v : R), (u : R) * r = v * (s : R)) :
    OreLocalization.OreSet (nonZeroDivisors R) where
  ore_right_cancel r₁ r₂ s hs := by
    refine ⟨1, ?_⟩
    have hzero : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
    have hr : r₁ = r₂ := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ hzero)
    rw [hr]
  oreNum r s := (h r s).choose_spec.choose
  oreDenom r s := (h r s).choose
  ore_eq r s := (h r s).choose_spec.choose_spec

end T_254Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000254`: *"ring is Goldie on the right AND ring is semiprime `===>` ring is Ore ring
on the right."*

**Handedness.** `PROP_000086` (Goldie) and `PROP_000094` (Ore ring) both carry side code `3` ("on
the right") and are plain `RingProperty`s, hence `.left` under this repo's mirroring;
`PROP_000011` (semiprime) has side `0` and `P_11` is a `SymmetricRingProperty`. All mirrored
occurrences flip together, so this is DART's rule read at `Rᵐᵒᵖ`.

The two left-handed spellings match each other exactly:

* `P_86.left R` = finite *left* uniform dimension (`P_85.left`, definitionally
  `HasFiniteUniformDimension R R`) + ACC on *left* annihilators `{r | ∀ x ∈ X, r * x = 0}`;
* `P_94.left R` = `Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`, and Mathlib's `OreSet` is
  the **left** Ore condition (`oreDenom r s * r = oreNum r s * s`, i.e. `Sr ∩ Rs ≠ ∅`), giving the
  *left* ring of fractions. Mathlib's `nonZeroDivisors R` is the **two-sided** condition
  (`(∀ x, r * x = 0 → x = 0) ∧ ∀ x, x * r = 0 → x = 0`), i.e. exactly the *regular* elements —
  the monoid Goldie's theorem inverts.

So "semiprime left Goldie ⟹ left Ore" is what is stated, the honest mirror of DART's sentence.

The mathematics is Goldie's theorem, in
`DartLean/Slop/ChainConditions/Goldie.lean`: semiprime + ACC on left annihilators gives left nonsingularity
(Mewborn–Winton), finite left uniform dimension then makes `R·s` essential for every regular `s`
and upgrades zero-left-annihilator elements to regular ones (Lam (11.14)(a)), and Lam (11.14)(b)
produces, in every left ideal `A`, an element with `l(a) ⊓ A = ⊥` — so an essential left ideal
contains a regular element, which applied to `{x | x * r ∈ R·s}` is the Ore condition. -/
@[dart_ring_theorem]
theorem T_254 : P_86.left R ∧ P_11 R → P_94.left R := by
  dsimp [P_94, RingProperty.left]
  rintro ⟨hgoldie, hsemiprime⟩
  exact ⟨T_254Aux.oreSetOfExists
    (T_254Aux.exists_ore_of_goldie_semiprime hgoldie hsemiprime)⟩

end DartLean
