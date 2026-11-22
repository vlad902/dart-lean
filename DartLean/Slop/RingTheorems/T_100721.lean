module

public import DartLean.Slop.RingTheorems.T_100721.CSSemiArtinianFUD
public import DartLean.Slop.RingTheorems.T_460
public import DartLean.Slop.RingTheorems.T_563
public import DartLean.Slop.RingTheorems.T_378
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.RingTheorems.T_240
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_555

@[expose] public section

universe u

namespace DartLean

/-! # `T_100721` — left CS ∧ left semi-Artinian ⟹ right perfect

**Proof.**  This project's own argument (no statement of it is known, including in
Dung–Huynh–Smith–Wisbauer, *Extending Modules* (1994), §3).

1. *Left CS ∧ left semi-Artinian ⟹ left finite uniform dimension* (`T_100721_fud`, the new
   content; `CSSemiArtinian.P_85_left` in `DartLean/Slop/RingTheorems/T_100721/CSSemiArtinianFUD.lean`).  For a summand
   `D` of `_RR` let `μ D = (lev D, top D)`, where `lev D = γ + 1` is the first Loewy index with
   `D ≤ L_{γ+1}` and `top D` the length of the image of `D` in `Soc(R ⧸ L_γ)`.  A summand
   containing an infinite independent family splits, by CS applied to a closure of the even half,
   into two summands containing infinite independent families, one of which has smaller `μ`.
   A `μ`-minimal such summand therefore cannot exist.
2. The rest is DaRT's own rule base: left semi-Artinian ⟹ exchange (`T_563_mirror`) ⟹ potent
   (`T_378`) ⟹ I₀ (`T_377`); I₀ ∧ finite uniform dimension ⟹ semiperfect (`T_240`) ⟹ semilocal
   (`T_103`); left semi-Artinian ⟹ `J` right T-nilpotent (`T_555_mirror`); together right perfect
   (`T_105_right`).

**Statement vs. entry.**  Same as the entry. -/

variable {R : Type u} [Ring R]

/-- **The new content of T_100721**: *left CS ∧ left semi-Artinian ⟹ left finite uniform
dimension.* -/
theorem T_100721_fud : P_110.left R ∧ P_177.left R → P_85.left R := fun ⟨h110, hsa⟩ ↦
  CSSemiArtinian.P_85_left (isCSRing_of_P_110 h110) hsa

/-- **T_100721** (matching `T_100721/LOG.yaml`, side codes `2:110 ∧ 2:177 ⟹ 3:82`):
*left CS ∧ left semi-Artinian ⟹ right perfect.* -/
@[dart_ring_theorem]
theorem T_100721 : P_110.left R ∧ P_177.left R → P_82.right R := by
  rintro ⟨h110, hsa⟩
  have h85 : P_85.left R := T_100721_fud ⟨h110, hsa⟩
  have h48 : P_48 R := (T_377.mp (T_378 (T_563_mirror hsa))).1
  have h24 : P_24 R := (T_103.mp (T_240 ⟨h48, Or.inl h85⟩)).2
  exact T_105_right.mpr ⟨T_555_mirror hsa, h24⟩

/-- The mirror of **T_100721**: `3:110 ∧ 3:177 ⟹ 2:82`. -/
theorem T_100721_right : P_110.right R ∧ P_177.right R → P_82.left R := fun h ↦
  (RingProperty.left_iff_right_op R).mpr (T_100721 (R := Rᵐᵒᵖ) h)

end DartLean
