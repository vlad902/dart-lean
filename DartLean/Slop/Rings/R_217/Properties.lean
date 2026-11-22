module

public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.Triangular.TriangularKasch
public import DartLean.Slop.Rings.R_217.Basic
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingTheorems.T_463
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.Rings.R_16.Properties
public import DartLean.Slop.Rings.R_217.UpperTriangular
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.Slop.Rings.R_217.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Rings.R_217.Ideals
public import DartLean.Slop.RingTheorems.T_84
public import DartLean.Slop.RingTheorems.T_256
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingProperties.P_95.Meta
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # `R_217`: ring-property facts

Proofs of `P_m` facts about `R_217` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000217` is not principally injective on either side

DART records `PROP_000095` for `T_2(𝔽_2)` as `has_on_left = has_on_right = false`.

A ring is left P-injective iff `l(r(a)) = Ra` for every `a`.  For `a = n = [[0,1],[0,0]]`:
`r(n) = {[[c,d],[0,0]]}`, so `l(r(n)) = {[[0,*],[0,*]]}` has four elements, while `Rn = {0, n}`
has two.  Concretely, `Rn = {[[0,t],[0,0]]}` and the assignment `[[0,t],[0,0]] ↦ [[t,0],[0,0]]`
(`R_217.pinj`) is `R`-linear — `R` acts on `Rn` through the `(1,1)` entry, and it acts the same
way on `Re` — but it is not right multiplication by anything: `n · d = [[0, d₂₂],[0,0]]` always
has zero `(1,1)` entry, whereas the map sends `n` to `[[1,0],[0,0]]`.

The right cell is DART's *"(symmetry)"*: `R_217 ≅ R_217ᵐᵒᵖ` (`R_217_left_iff_right`). -/

namespace R_217

/-- Every element of `R · [[0,1],[0,0]]` is off-diagonal. -/
theorem eq_off_of_mem_spanN {x : R_217} (hx : x ∈ Ideal.span ({mk 0 0 1} : Set R_217)) :
    x = mk 0 0 x.entry := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul] at hc
  obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
  rw [mk_mul_mk] at hc
  have hx' : x = mk 0 0 c₁ := by
    rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩
  rw [hx', entry_mk]

/-- The `R_217`-linear map `R · [[0,1],[0,0]] → R_217`, `[[0,t],[0,0]] ↦ [[t,0],[0,0]]`. -/
def pinj : (Ideal.span ({mk 0 0 1} : Set R_217)) →ₗ[R_217] R_217 where
  toFun x := mk (x : R_217).entry 0 0
  map_add' x y := by
    have h : ((x + y : Ideal.span ({mk 0 0 1} : Set R_217)) : R_217) = (x : R_217) + y := rfl
    change mk ((x + y : Ideal.span ({mk 0 0 1} : Set R_217)) : R_217).entry 0 0
      = mk (x : R_217).entry 0 0 + mk (y : R_217).entry 0 0
    rw [h, entry_add, mk_add_mk, add_zero]
  map_smul' r x := by
    have hmul : ((r • x : Ideal.span ({mk 0 0 1} : Set R_217)) : R_217) = r * (x : R_217) := rfl
    obtain ⟨a, b, n, hr⟩ := exists_mk r
    have hx := eq_off_of_mem_spanN x.property
    change mk ((r • x : Ideal.span ({mk 0 0 1} : Set R_217)) : R_217).entry 0 0
      = r • mk (x : R_217).entry 0 0
    rw [hmul, smul_eq_mul]
    conv_lhs => rw [hr, hx, mk_mul_mk, entry_mk]
    rw [hr, mk_mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

end R_217

/-- `PROP_000095` (principally injective) fails for `RING_000217` on the left — DART's recorded
cell. -/
@[dart_ring_property]
theorem not_P_95_left_R_217 : ¬ P_95.left R_217 := by
  intro h
  obtain ⟨g, hg⟩ := h (R_217.mk 0 0 1) R_217.pinj
  have ha : R_217.mk 0 0 1 ∈ Ideal.span ({R_217.mk 0 0 1} : Set R_217) :=
    Ideal.subset_span rfl
  have hval := hg _ ha
  rw [IdealHomExtension.apply_eq_mul] at hval
  obtain ⟨d₁, d₂, d₃, hd⟩ := R_217.exists_mk (g 1)
  rw [hd, R_217.mk_mul_mk] at hval
  have hrhs : R_217.pinj ⟨R_217.mk 0 0 1, ha⟩ = R_217.mk 1 0 0 := by
    change R_217.mk (R_217.mk 0 0 1 : R_217).entry 0 0 = R_217.mk 1 0 0
    rw [R_217.entry_mk]
  rw [hrhs] at hval
  have hc := (R_217.mk_eq_mk_iff.mp hval).1
  rw [zero_mul] at hc
  exact absurd hc (by decide)

/-- `PROP_000095` (principally injective) fails for `RING_000217` on the right — DART's
*"(symmetry)"*. -/
@[dart_ring_property]
theorem not_P_95_right_R_217 : ¬ P_95.right R_217 := fun hr =>
  not_P_95_left_R_217 ((R_217_left_iff_right P_95).mpr hr)

end

section

/-- **`RING_000217` is not quasi-Frobenius** (`PROP_000019`, DART's `has_on_left = false`).

`P_19` is "left Noetherian **and** left self-injective".  `T_2(𝔽_2)` is certainly Noetherian
(it is finite), so the failure is self-injectivity — and it already fails in the much weaker
principal form: `not_P_95_left_R_217` exhibits an `R`-linear map out of `R · [[0,1],[0,0]]` that is
not right multiplication by a ring element, while a left self-injective ring is left P-injective
(`pInjective_of_injective`, Baer's criterion). -/
@[dart_ring_property]
theorem not_P_19_R_217 : ¬ P_19 R_217 := by
  dsimp [P_19]
  rintro ⟨-, hinj⟩
  exact not_P_95_left_R_217 (pInjective_of_injective hinj)

end

section

/-- **`PROP_000034` (2-primal) for `RING_000217`** (`T_2(𝔽_2)`), DART's `has_on_left = true`.
Proved in the stronger form supplied by `Triangular.P_34`: every prime two-sided ideal of a
triangular ring with commutative corners is completely prime. -/
@[dart_ring_property]
theorem P_34_R_217 : P_34 R_217 :=
  Triangular.P_34 (A := ZMod 2) (B := ZMod 2) (N := R_217N) (fun _ _ => mul_comm _ _)
    (fun _ _ => mul_comm _ _)

end

section

/-- `RING_000217` (`T_2(𝔽_2)`) is **finite** (`PROP_000043`): it has `2 · 2 · 2 = 8` elements. -/
@[dart_ring_property]
theorem P_43_R_217 : P_43 R_217 := by
  dsimp [P_43]
  infer_instance

end

section

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_000217`.  It is
immediate from `PROP_000043`: the ring is finite, and a finite ring is left Artinian. -/
@[dart_ring_property]
theorem P_63_left_R_217 : P_63.left R_217 := inferInstanceAs (IsArtinianRing R_217)

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_217ᵐᵒᵖ` is finite too. -/
@[dart_ring_property]
theorem P_63_right_R_217 : P_63.right R_217 := by
  have : Finite R_217ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact inferInstanceAs (IsArtinianRing R_217ᵐᵒᵖ)

end

section

/-! ### `RING_000217` is serial on both sides

DART records `PROP_000077` for `T_2(𝔽_2)` as `has_on_left = has_on_right = true`.

`_R R = R e ⊕ R f` for the orthogonal idempotents `e = [[1,0],[0,0]]`, `f = [[0,0],[0,1]]`, and
each summand is uniserial: `R e = {[[a,0],[0,0]]}` is simple, and `R f = {[[0,m],[0,b]]}` has the
single chain `0 ⊂ R n ⊂ R f` (`R_217.le_eIdeal_cases`, `R_217.le_fIdeal_cases`).

The right cell is DART's *"(symmetry)"*: `R_217 ≅ R_217ᵐᵒᵖ` (`R_217_left_iff_right`). -/

/-- `PROP_000077` (serial) for `RING_000217`, on the left — DART's recorded cell. -/
@[dart_ring_property]
theorem P_77_left_R_217 : P_77.left R_217 := by
  refine ⟨Bool, fun b => cond b R_217.eIdeal R_217.fIdeal, ?_, ?_, ?_⟩
  · refine (iSupIndep_pair (i := true) (j := false) (by decide)
      (fun k => by cases k <;> simp)).mpr ?_
    refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    obtain ⟨a, rfl⟩ := R_217.mem_eIdeal_iff.mp hx
    obtain ⟨b, m, hbm⟩ := R_217.mem_fIdeal_iff.mp hx'
    obtain ⟨ha, -, hm⟩ := R_217.mk_eq_mk_iff.mp hbm
    rw [ha, ← R_217.mk_zero]
  · refine (Ideal.eq_top_iff_one _).mpr ?_
    have h1 : R_217.mk 1 0 0 + R_217.mk 0 1 0 = 1 := by
      rw [R_217.mk_add_mk, ← R_217.mk_one]
      exact R_217.mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩
    rw [← h1]
    refine Submodule.add_mem _ ?_ ?_
    · exact le_iSup (fun b => cond b R_217.eIdeal R_217.fIdeal) true
        (Ideal.subset_span rfl)
    · exact le_iSup (fun b => cond b R_217.eIdeal R_217.fIdeal) false
        (Ideal.subset_span rfl)
  · intro i J K hJ hK
    cases i with
    | true =>
      rcases R_217.le_eIdeal_cases hJ with rfl | rfl
      · exact Or.inl bot_le
      · rcases R_217.le_eIdeal_cases hK with rfl | rfl
        · exact Or.inr bot_le
        · exact Or.inl le_rfl
    | false =>
      rcases R_217.le_fIdeal_cases hJ with rfl | rfl | rfl
      · exact Or.inl bot_le
      · rcases R_217.le_fIdeal_cases hK with rfl | rfl | rfl
        · exact Or.inr bot_le
        · exact Or.inl le_rfl
        · exact Or.inl R_217.nIdeal_le_fIdeal
      · rcases R_217.le_fIdeal_cases hK with rfl | rfl | rfl
        · exact Or.inr bot_le
        · exact Or.inr R_217.nIdeal_le_fIdeal
        · exact Or.inl le_rfl

/-- `PROP_000077` (serial) for `RING_000217`, on the right — DART's *"(symmetry)"*. -/
@[dart_ring_property]
theorem P_77_right_R_217 : P_77.right R_217 :=
  (R_217_left_iff_right P_77).mp P_77_left_R_217

end

section

/-- **`RING_000217` is not left FI-injective (`PROP_000108`)**: FI-injective implies
principally injective (`T_160`), refuted by `not_P_95_left_R_217`. -/
@[dart_ring_property]
theorem not_P_108_left_R_217 : ¬ P_108.left R_217 := fun h => not_P_95_left_R_217 (T_160 h)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_108_right_R_217 : ¬ P_108.right R_217 := fun h =>
  not_P_108_left_R_217 ((R_217_left_iff_right P_108).mpr h)

end

section

/-- **`RING_000217` is not left self-injective (`PROP_000080`)**: self-injective implies
FI-injective (`T_91`), refuted by `not_P_108_left_R_217`. -/
@[dart_ring_property]
theorem not_P_80_left_R_217 : ¬ P_80.left R_217 := fun h => not_P_108_left_R_217 (T_91 h)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_80_right_R_217 : ¬ P_80.right R_217 := fun h =>
  not_P_80_left_R_217 ((R_217_left_iff_right P_80).mpr h)

end

section

/-- **`RING_000217` is not left pseudo-Frobenius (`PROP_000078`)**: PF implies
self-injective (`T_84`), refuted by `not_P_80_left_R_217`. -/
@[dart_ring_property]
theorem not_P_78_left_R_217 : ¬ P_78.left R_217 := fun h => not_P_80_left_R_217 (T_84.mp h).2

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_78_right_R_217 : ¬ P_78.right R_217 := fun h =>
  not_P_78_left_R_217 ((R_217_left_iff_right P_78).mpr h)

end

section

/-- **`RING_000217` is not left FPF (`PROP_000079`)**: a right Artinian left FPF ring is QF
(`T_256`); `R_217` is right Artinian (`P_63_right_R_217`) but not QF (`not_P_19_R_217`). -/
@[dart_ring_property]
theorem not_P_79_left_R_217 : ¬ P_79.left R_217 := fun h =>
  not_P_19_R_217 (T_256.mpr ⟨P_63_right_R_217, h⟩)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_79_right_R_217 : ¬ P_79.right R_217 := fun h =>
  not_P_79_left_R_217 ((R_217_left_iff_right P_79).mpr h)

end

section

/-! ### `RING_000217` is neither left nor right Kasch

DART records `PROP_000081` for `T_2(𝔽_2)` as `has_on_left = has_on_right = false`.  Both corners
are the field `𝔽_2`, so `⊥` is a maximal ideal of each, and both `𝔽_2`-actions on the off-diagonal
copy of `𝔽_2` are multiplication, hence faithful: `Triangular.not_P_81_left_of_isMaximal` and its
mirror apply directly. -/

/-- `PROP_000081` (Kasch) fails for `RING_000217` on the left. -/
@[dart_ring_property]
theorem not_P_81_left_R_217 : ¬ P_81.left R_217 := by
  refine Triangular.not_P_81_left_of_isMaximal (A := ZMod 2) (B := ZMod 2) (N := R_217N)
    Ideal.bot_isMaximal fun b hb => ?_
  have h2 : (MulOpposite.op b : (ZMod 2)ᵐᵒᵖ) • (R_217N.of 1) = 0 := hb _
  have h3 : R_217N.of (1 * b) = R_217N.of 0 := h2
  have h4 : (1 : ZMod 2) * b = 0 := congrArg R_217N.val h3
  simpa using h4

/-- `PROP_000081` (Kasch) fails for `RING_000217` on the right. -/
@[dart_ring_property]
theorem not_P_81_right_R_217 : ¬ P_81.right R_217 := by
  refine Triangular.not_P_81_right_of_isMaximal (A := ZMod 2) (B := ZMod 2) (N := R_217N)
    (fun _ _ => mul_comm _ _) Ideal.bot_isMaximal fun a ha => ?_
  have h2 : a • (R_217N.of 1) = 0 := ha _
  have h3 : R_217N.of (a * 1) = R_217N.of 0 := h2
  have h4 : a * (1 : ZMod 2) = 0 := congrArg R_217N.val h3
  simpa using h4

end

section

/-- **`RING_000217` is not a left dual ring (`PROP_000091`)**: `T_475` (left dual implies
right principally injective), refuted by `not_P_95_right_R_217`. -/
@[dart_ring_property]
theorem not_P_91_left_R_217 : ¬ P_91.left R_217 := fun h => not_P_95_right_R_217 (T_475 h)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_91_right_R_217 : ¬ P_91.right R_217 := fun h =>
  not_P_91_left_R_217 ((R_217_left_iff_right P_91).mpr h)

end

section

/-- **`RING_000217 = T_2(𝔽_2)` is not left quasi-continuous (`PROP_000109`)**: it is
`RING_000016` at `n = 2` (`R_217.equivUT`), and `not_P_109_left_R_16` applies. -/
@[dart_ring_property]
theorem not_P_109_left_R_217 : ¬ P_109.left R_217 := fun h =>
  not_P_109_left_R_16 ⟨2, by norm_num⟩ (P_109.well_defined R_217.equivUT h)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_109_right_R_217 : ¬ P_109.right R_217 := fun h =>
  not_P_109_left_R_217 ((R_217_left_iff_right P_109).mpr h)

end

section

/-- **`RING_000217` is not left continuous (`PROP_000092`)**: continuous implies
quasi-continuous (`T_138`), refuted by `not_P_109_left_R_217`. -/
@[dart_ring_property]
theorem not_P_92_left_R_217 : ¬ P_92.left R_217 := fun h => not_P_109_left_R_217 (T_138 h)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_92_right_R_217 : ¬ P_92.right R_217 := fun h =>
  not_P_92_left_R_217 ((R_217_left_iff_right P_92).mpr h)

end

section

/-! ### `RING_000217` is not a cogenerator ring on either side

DART records `PROP_000102` for `T_2(𝔽_2)` as `has_on_left = has_on_right = false`.

`P_102` says every nonzero element of every left module is detected by some map into `R`.  Take
`M = 𝔽_2` with `R` acting through the `(2,2)` entry, `m = 1`.  Any `R`-linear `φ : M → R` has
`r · φ(1) = φ(r · 1) = 0` for every `r` with `r₂₂ = 0`, i.e. `φ(1)` lies in the right annihilator
of the ideal `{[[a, m], [0, 0]]}` — and that annihilator is `0`:
`[[1,0],[0,0]] · c = 0` forces `c₁₁ = c₁₂ = 0` and `[[0,1],[0,0]] · c = 0` forces `c₂₂ = 0`.
So `φ(1) = 0` and `φ` cannot detect `m`.  (This is the failure of the Kasch condition made
explicit: the simple module `M` does not embed in `R`.)

The right cell is DART's *"(symmetry)"*: `R_217 ≅ R_217ᵐᵒᵖ` (`R_217_left_iff_right`). -/

/-- `PROP_000102` (cogenerator ring) fails for `RING_000217` on the left — DART's recorded
cell. -/
@[dart_ring_property]
theorem not_P_102_left_R_217 : ¬ P_102.{0}.left R_217 := by
  intro h
  let : Module R_217 (ZMod 2) :=
    Module.compHom (ZMod 2) (Triangular.sndRingHom (A := ZMod 2) (B := ZMod 2) (N := R_217N))
  have hsmul : ∀ (r : R_217) (x : ZMod 2), r • x = r.fst.2 * x := fun _ _ => rfl
  obtain ⟨φ, hφ⟩ := h (ZMod 2) 1 one_ne_zero
  -- Everything with zero `(2,2)` entry kills `φ 1` on the left.
  have key : ∀ r : R_217, r.fst.2 = 0 → r * φ 1 = 0 := by
    intro r hr
    have h1 : r • (1 : ZMod 2) = 0 := by rw [hsmul, hr, zero_mul]
    have h2 := φ.map_smul r (1 : ZMod 2)
    rw [h1, map_zero] at h2
    rw [← smul_eq_mul]
    exact h2.symm
  obtain ⟨c₁, c₂, c₃, hc⟩ := R_217.exists_mk (φ 1)
  have k1 := key (R_217.mk 1 0 0) (by rw [R_217.fst_mk])
  have k2 := key (R_217.mk 0 0 1) (by rw [R_217.fst_mk])
  rw [hc, R_217.mk_mul_mk, ← R_217.mk_zero] at k1 k2
  obtain ⟨hk11, -, hk13⟩ := R_217.mk_eq_mk_iff.mp k1
  obtain ⟨-, -, hk23⟩ := R_217.mk_eq_mk_iff.mp k2
  refine hφ ?_
  rw [hc, ← R_217.mk_zero]
  refine R_217.mk_eq_mk_iff.mpr ⟨?_, ?_, ?_⟩
  · simpa using hk11
  · simpa using hk23
  · simpa using hk13

/-- `PROP_000102` (cogenerator ring) fails for `RING_000217` on the right — DART's
*"(symmetry)"*. -/
@[dart_ring_property]
theorem not_P_102_right_R_217 : ¬ P_102.{0}.right R_217 := fun hr =>
  not_P_102_left_R_217 ((R_217_left_iff_right P_102.{0}).mpr hr)

end

section

/-! ### `RING_000217` is not an Ikeda–Nakayama ring on either side

DART records `PROP_000106` for `T_2(𝔽_2)` as `has_on_left = has_on_right = false`.

`P_106` is the identity `r(B ⊓ C) = r(B) + r(C)` for left ideals `B`, `C`.  Take the two
"diagonal" minimal left ideals

`B = R·[[1,0],[0,0]] = {[[a,0],[0,0]]}`  and  `C = R·[[1,1],[0,0]] = {[[t,t],[0,0]]}`.

They intersect in `0`, so `r(B ⊓ C) = R`.  But `r(B) = {[[0,0],[0,d]]}` and
`r(C) = {[[0,d],[0,d]]}`, whose sum is `{[[0,*],[0,*]]}` — it misses `[[1,0],[0,0]]`.  So the
identity fails at `a = [[1,0],[0,0]]`.

(In the `mk a b n = [[a, n], [0, b]]` notation of `Def.lean`, `B = span {mk 1 0 0}` and
`C = span {mk 1 0 1}`.)

The right cell is DART's *"(symmetry)"*: `R_217 ≅ R_217ᵐᵒᵖ` (`R_217_left_iff_right`). -/

namespace R_217

/-- Every element of `R·[[1,0],[0,0]]` is `[[a,0],[0,0]]`. -/
theorem mem_spanE {x : R_217} (hx : x ∈ Ideal.span ({mk 1 0 0} : Set R_217)) :
    ∃ a : ZMod 2, x = mk a 0 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul] at hc
  obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
  rw [mk_mul_mk] at hc
  exact ⟨c₁, by rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩

/-- Every element of `R·[[1,1],[0,0]]` is `[[t,t],[0,0]]`. -/
theorem mem_spanEN {x : R_217} (hx : x ∈ Ideal.span ({mk 1 0 1} : Set R_217)) :
    ∃ t : ZMod 2, x = mk t 0 t := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul] at hc
  obtain ⟨c₁, c₂, c₃, rfl⟩ := exists_mk c
  rw [mk_mul_mk] at hc
  exact ⟨c₁, by rw [← hc]; exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩⟩

end R_217

/-- `PROP_000106` (Ikeda–Nakayama) fails for `RING_000217` on the left — DART's recorded cell. -/
@[dart_ring_property]
theorem not_P_106_left_R_217 : ¬ P_106.left R_217 := by
  intro h
  set B : Ideal R_217 := Ideal.span ({R_217.mk 1 0 0} : Set R_217) with hB
  set C : Ideal R_217 := Ideal.span ({R_217.mk 1 0 1} : Set R_217) with hC
  -- `B ⊓ C = 0`, so the left-hand side of the Ikeda–Nakayama identity is vacuous.
  have hlhs : ∀ x ∈ B ⊓ C, x * R_217.mk 1 0 0 = 0 := by
    intro x hx
    obtain ⟨a, ha⟩ := R_217.mem_spanE hx.1
    obtain ⟨t, ht⟩ := R_217.mem_spanEN hx.2
    have h0 : t = 0 := by
      have := R_217.mk_eq_mk_iff.mp (ha.symm.trans ht)
      exact this.2.2.symm
    rw [ht, h0, R_217.mk_zero, zero_mul]
  obtain ⟨b, c, hb, hc, habc⟩ := (h B C (R_217.mk 1 0 0)).mp hlhs
  -- `b` is killed on the left by `[[1,0],[0,0]]` and `c` by `[[1,1],[0,0]]`.
  obtain ⟨b₁, b₂, b₃, rfl⟩ := R_217.exists_mk b
  obtain ⟨c₁, c₂, c₃, rfl⟩ := R_217.exists_mk c
  have hb' := hb _ (Ideal.subset_span (Set.mem_singleton _))
  have hc' := hc _ (Ideal.subset_span (Set.mem_singleton _))
  rw [R_217.mk_mul_mk, ← R_217.mk_zero] at hb' hc'
  obtain ⟨hb1, -, hb3⟩ := R_217.mk_eq_mk_iff.mp hb'
  obtain ⟨hc1, -, hc3⟩ := R_217.mk_eq_mk_iff.mp hc'
  rw [R_217.mk_add_mk] at habc
  obtain ⟨h1, -, -⟩ := R_217.mk_eq_mk_iff.mp habc
  -- `b₁ = 0` and `c₁ = 0`, so the `(1,1)` entry of `b + c` cannot be `1`.
  have hb1' : b₁ = 0 := by rw [one_mul] at hb1; exact hb1
  have hc1' : c₁ = 0 := by rw [one_mul] at hc1; exact hc1
  rw [hb1', hc1', add_zero] at h1
  exact absurd h1.symm (by decide)

/-- `PROP_000106` (Ikeda–Nakayama) fails for `RING_000217` on the right — DART's
*"(symmetry)"*. -/
@[dart_ring_property]
theorem not_P_106_right_R_217 : ¬ P_106.right R_217 := fun hr =>
  not_P_106_left_R_217 ((R_217_left_iff_right P_106).mpr hr)

end

section

/-- **`RING_000217` is not left simple-injective (`PROP_000107`)**: a semiprimary
(`T_8`, from Artinian) simple-injective ring is self-injective (`T_463`), refuted by
`not_P_80_left_R_217`. -/
@[dart_ring_property]
theorem not_P_107_left_R_217 : ¬ P_107.left R_217 := fun h =>
  not_P_80_left_R_217 (T_463 ⟨T_8 (Or.inl P_63_left_R_217), h⟩)

/-- The same on the right, by the symmetry `R_217_left_iff_right`. -/
@[dart_ring_property]
theorem not_P_107_right_R_217 : ¬ P_107.right R_217 := fun h =>
  not_P_107_left_R_217 ((R_217_left_iff_right P_107).mpr h)

end

section

/-- **`RING_000217` (`T_2(F_2)`) is compressible** (`PROP_000144`): transport of
`R_16.P_144_UT` along `R_217.equivUT`. -/
@[dart_ring_property]
theorem P_144_R_217 : P_144 R_217 :=
  P_144.well_defined R_217.equivUT.symm (R_16.P_144_UT 2 (ZMod 2))

end

section

/-- **`RING_000217` (`T_2(F_2)`) is subdirectly irreducible** (`PROP_000178`): transport of the
generic `P_178_UT` along `R_217.equivUT`. -/
@[dart_ring_property]
theorem P_178_R_217 : P_178 R_217 :=
  P_178.well_defined R_217.equivUT.symm (P_178_UT (K := ZMod 2) (m := 2) (by norm_num))

end

/-- **`PROP_000073` (nonsingular) for `RING_000217`**, on the right. -/
@[dart_ring_property]
theorem P_73_right_R_217 : P_73.right R_217 :=
  R_217_isLeftNonsingular_mop

end DartLean
