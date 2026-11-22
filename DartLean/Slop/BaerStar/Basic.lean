module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # Baer \*-rings: projections, sups, `LP`/`RP`, \*-equivalence (Berberian §§1, 3, 6, 11)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988).

Everything is stated for an abstract ring with involution `A` satisfying the **Baer \*-ring**
condition (Berberian 1.38/4.1 style; Kaplansky's Thm 2.3 form): *the right annihilator of every
subset `T ⊆ A` is `eA` for a projection `e`* (`IsBaerStarRing`).  The relation `~` of Berberian's
§§10–18 is always **\*-equivalence** here (`SEquiv`), so the axioms A–D, F of §10 become lemmas
(Berberian 11.2).

* Projections are Mathlib's `IsStarProjection`; `e ≤ₚ f` (`PLE e f`) is `f e = e`.
* `IsPSup P e`: `e` is the supremum of the set of projections `P` among projections; it exists
  in a Baer \*-ring (`IsBaerStarRing.exists_isPSup`, Berberian 1.24/4.1) and has the
  annihilator property `IsPSup.mul_eq_zero` (`p y = 0 ∀ p ∈ P ⇒ e y = 0`).
* `IsRP x e` / `IsLP x f`: right/left projection (Berberian 1.2–1.3), characterised by
  `x e = x` and `x y = 0 ⇒ e y = 0`; `IsLP x f := IsRP x* f`.
* `IsCentral u`, `exists_central_of_mul_mul_eq_zero` (Berberian 3.20–3.21 (ii): `xAy = 0` gives a
  central projection `u` with `uy = y`, `xu = 0`, i.e. `C(x) C(y) = 0`).
* `SEquiv e f` (Berberian 6.1): `∃ w, w w* = e ∧ w* w = f`; `SLE e f` (`e ≾ f`): `e ~ g ≤ f`.
  Axioms A (`SEquiv.eq_zero_left`), B (`SEquiv.mul_central`), C′ (`SEquiv.exists_le`), D
  (`SEquiv.add`) of §10, and `HasGC` (Berberian 13.1, generalized comparability).
-/

namespace DartLean

namespace BaerStar

variable {A : Type*} [Ring A] [StarRing A]

/-! ### Definitions -/

/-- **Baer \*-ring** (Berberian 1.38, 4.1; Kaplansky 1951 Thm 2.3): the right annihilator of every
subset `T` is `e A` for a projection `e`, i.e. `t y = 0 ∀ t ∈ T ↔ e y = y`. -/
def IsBaerStarRing (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ T : Set A, ∃ e : A, IsStarProjection e ∧ ∀ y : A, (∀ t ∈ T, t * y = 0) ↔ e * y = y

/-- The order on projections: `e ≤ₚ f` iff `f e = e` (Berberian 1.5). -/
def PLE (e f : A) : Prop := f * e = e

@[inherit_doc] scoped infix:50 " ≤ₚ " => PLE

/-- A central element. -/
def IsCentral (u : A) : Prop := ∀ a : A, u * a = a * u

/-- `e` is the supremum of the set `P` in the poset of projections. -/
def IsPSup (P : Set A) (e : A) : Prop :=
  IsStarProjection e ∧ (∀ p ∈ P, p ≤ₚ e) ∧
    ∀ q, IsStarProjection q → (∀ p ∈ P, p ≤ₚ q) → e ≤ₚ q

/-- `e = RP(x)`, the right projection of `x` (Berberian 1.2–1.3): the right annihilator of `x` is
`(1 - e) A`. -/
def IsRP (x e : A) : Prop :=
  IsStarProjection e ∧ x * e = x ∧ ∀ y, x * y = 0 → e * y = 0

/-- `f = LP(x) = RP(x*)`, the left projection of `x`. -/
def IsLP (x f : A) : Prop := IsRP (star x) f

/-- **\*-equivalence** of projections (Berberian 6.1): `e ~ f` iff `w w* = e`, `w* w = f`. -/
def SEquiv (e f : A) : Prop := ∃ w : A, w * star w = e ∧ star w * w = f

/-- `e ≾ f` (Berberian §10): `e ~ g ≤ f` for some projection `g`. -/
def SLE (e f : A) : Prop := ∃ g : A, IsStarProjection g ∧ g ≤ₚ f ∧ SEquiv e g

/-- **Generalized comparability** for \*-equivalence (Berberian 13.1): for every pair of
projections `e, f` there is a central projection `u` with `u e ≾ u f` and
`(1 - u) f ≾ (1 - u) e`. -/
def HasGC (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ e f : A, IsStarProjection e → IsStarProjection f →
    ∃ u : A, IsStarProjection u ∧ IsCentral u ∧ SLE (u * e) (u * f) ∧
      SLE ((1 - u) * f) ((1 - u) * e)

/-! ### Projections -/

section Proj

variable {e f g : A}

theorem proj_mul_self (he : IsStarProjection e) : e * e = e := he.isIdempotentElem.eq

theorem proj_star (he : IsStarProjection e) : star e = e := he.isSelfAdjoint.star_eq

theorem PLE.mul_left (he : IsStarProjection e) (hf : IsStarProjection f) (h : e ≤ₚ f) :
    e * f = e := by
  have := congrArg star h
  rwa [star_mul, proj_star he, proj_star hf] at this

theorem ple_iff_mul_left (he : IsStarProjection e) (hf : IsStarProjection f) :
    e ≤ₚ f ↔ e * f = e := by
  refine ⟨PLE.mul_left he hf, fun h => ?_⟩
  have := congrArg star h
  rwa [star_mul, proj_star he, proj_star hf] at this

theorem ple_refl (he : IsStarProjection e) : e ≤ₚ e := proj_mul_self he

omit [StarRing A] in
theorem PLE.trans (h1 : e ≤ₚ f) (h2 : f ≤ₚ g) : e ≤ₚ g := by
  unfold PLE at *
  rw [← h1, ← mul_assoc, h2]

theorem ple_antisymm (he : IsStarProjection e) (hf : IsStarProjection f) (h1 : e ≤ₚ f)
    (h2 : f ≤ₚ e) : e = f :=
  calc e = f * e := h1.symm
    _ = f := PLE.mul_left hf he h2

omit [StarRing A] in
theorem ple_one (e : A) : e ≤ₚ (1 : A) := one_mul e

omit [StarRing A] in
theorem zero_ple (e : A) : (0 : A) ≤ₚ e := mul_zero e

/-- `e (1 - f) = 0` iff `e ≤ f`. -/
theorem ple_iff_mul_one_sub_eq_zero (he : IsStarProjection e) (hf : IsStarProjection f) :
    e ≤ₚ f ↔ e * (1 - f) = 0 := by
  rw [ple_iff_mul_left he hf, mul_sub, mul_one, sub_eq_zero, eq_comm]

theorem mul_eq_zero_comm (he : IsStarProjection e) (hf : IsStarProjection f) :
    e * f = 0 ↔ f * e = 0 := by
  constructor <;> intro h <;> simpa [star_mul, proj_star he, proj_star hf] using congrArg star h

/-- A sub-projection of `f` is orthogonal to whatever `f` is orthogonal to. -/
theorem PLE.mul_eq_zero (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e ≤ₚ f)
    (hfg : f * g = 0) : e * g = 0 := by
  rw [← PLE.mul_left he hf hef, mul_assoc, hfg, mul_zero]

omit [StarRing A] in
theorem PLE.mul_eq_zero' (hef : e ≤ₚ f) (hgf : g * f = 0) : g * e = 0 := by
  unfold PLE at hef
  rw [← hef, ← mul_assoc, hgf, zero_mul]

theorem isStarProjection_sub (he : IsStarProjection e) (hf : IsStarProjection f) (h : e ≤ₚ f) :
    IsStarProjection (f - e) := he.sub_of_mul_eq_right hf h

theorem sub_ple (hf : IsStarProjection f) (h : e ≤ₚ f) :
    f - e ≤ₚ f := by
  unfold PLE at *
  rw [mul_sub, proj_mul_self hf, h]

theorem sub_mul_self_eq_zero (he : IsStarProjection e) (h : e ≤ₚ f) :
    (f - e) * e = 0 := by
  unfold PLE at h
  rw [sub_mul, h, proj_mul_self he, sub_self]

theorem mul_sub_self_eq_zero (he : IsStarProjection e) (hf : IsStarProjection f) (h : e ≤ₚ f) :
    e * (f - e) = 0 := by
  rw [mul_sub, PLE.mul_left he hf h, proj_mul_self he, sub_self]

omit [StarRing A] in
theorem add_ple (heg : e ≤ₚ g) (hfg : f ≤ₚ g) : e + f ≤ₚ g := by
  unfold PLE at *
  rw [mul_add, heg, hfg]

theorem ple_add_left (he : IsStarProjection e) (hf : IsStarProjection f) (hef : e * f = 0) :
    e ≤ₚ e + f := by
  have hfe : f * e = 0 := (mul_eq_zero_comm he hf).1 hef
  unfold PLE
  rw [add_mul, proj_mul_self he, hfe, add_zero]

theorem ple_add_right (hf : IsStarProjection f) (hef : e * f = 0) :
    f ≤ₚ e + f := by
  unfold PLE
  rw [add_mul, proj_mul_self hf, hef, zero_add]

end Proj

/-! ### Central projections -/

section Central

variable {u e f : A}

omit [StarRing A] in
theorem IsCentral.one_sub (hu : IsCentral u) : IsCentral (1 - u) := fun a => by
  rw [sub_mul, mul_sub, one_mul, mul_one, hu a]

omit [StarRing A] in
theorem IsCentral.commute (hu : IsCentral u) (a : A) : Commute u a := hu a

theorem isStarProjection_central_mul (hu : IsStarProjection u) (huc : IsCentral u)
    (he : IsStarProjection e) : IsStarProjection (u * e) := hu.mul he (huc e)

theorem central_mul_ple (huc : IsCentral u)
    (he : IsStarProjection e) : u * e ≤ₚ e := by
  unfold PLE
  rw [← mul_assoc, ← huc e, mul_assoc, proj_mul_self he]

theorem central_mul_ple_central_mul (hu : IsStarProjection u) (huc : IsCentral u) (h : e ≤ₚ f) :
    u * e ≤ₚ u * f := by
  unfold PLE at *
  rw [mul_assoc, ← mul_assoc f, ← huc f, mul_assoc, h, ← mul_assoc, proj_mul_self hu]

omit [StarRing A] in
theorem central_mul_add_one_sub (u e : A) : u * e + (1 - u) * e = e := by
  rw [sub_mul, one_mul, add_sub_cancel]

end Central

/-! ### Properness of the involution and partial isometries -/

section Proper

variable (hB : IsBaerStarRing A)
include hB

/-- A Baer \*-ring has a **proper** involution (Berberian 1.?): `x* x = 0 ⇒ x = 0`. -/
theorem IsBaerStarRing.eq_zero_of_star_mul_self {x : A} (hx : star x * x = 0) : x = 0 := by
  obtain ⟨h, hh, hT⟩ := hB {star x}
  have hxh : h * x = x := (hT x).1 (by simpa using hx)
  have hsh : star x * h = 0 := by
    have := (hT h).2 (proj_mul_self hh)
    simpa using this
  have : star x = 0 := by
    have := congrArg star hxh
    rw [star_mul, proj_star hh] at this
    rw [← this, hsh]
  simpa using congrArg star this

theorem IsBaerStarRing.eq_zero_of_mul_star_self {x : A} (hx : x * star x = 0) : x = 0 := by
  have := hB.eq_zero_of_star_mul_self (x := star x) (by simpa using hx)
  simpa using congrArg star this

/-- If `w* w = f` is a projection then `w f = w` (Berberian 6.2). -/
theorem IsBaerStarRing.mul_eq_of_star_mul {w f : A} (hf : IsStarProjection f)
    (hw : star w * w = f) : w * f = w := by
  have ff := proj_mul_self hf
  have : star (w - w * f) * (w - w * f) = 0 := by
    simp only [star_sub, star_mul, proj_star hf, sub_mul, mul_sub]
    have e1 : f * star w * w = f := by rw [mul_assoc, hw, ff]
    have e2 : star w * (w * f) = f := by rw [← mul_assoc, hw, ff]
    have e3 : f * star w * (w * f) = f := by rw [mul_assoc, ← mul_assoc (star w), hw, ff, ff]
    rw [hw, e1, e2, e3]; abel
  exact (sub_eq_zero.1 (hB.eq_zero_of_star_mul_self this)).symm

/-- If `w w* = e` is a projection then `e w = w`. -/
theorem IsBaerStarRing.mul_eq_of_mul_star {w e : A} (he : IsStarProjection e)
    (hw : w * star w = e) : e * w = w := by
  have := hB.mul_eq_of_star_mul (w := star w) he (by simpa using hw)
  simpa [star_mul, proj_star he] using congrArg star this

/-- If `w* w` is a projection, so is `w w*` (Berberian 6.2). -/
theorem IsBaerStarRing.isStarProjection_mul_star {w f : A} (hf : IsStarProjection f)
    (hw : star w * w = f) : IsStarProjection (w * star w) := by
  refine ⟨?_, ?_⟩
  · change w * star w * (w * star w) = w * star w
    rw [mul_assoc, ← mul_assoc (star w), hw, ← mul_assoc, hB.mul_eq_of_star_mul hf hw]
  · simp [IsSelfAdjoint, star_mul]

theorem IsBaerStarRing.isStarProjection_star_mul {w e : A} (he : IsStarProjection e)
    (hw : w * star w = e) : IsStarProjection (star w * w) := by
  simpa using hB.isStarProjection_mul_star (w := star w) he (by simpa using hw)

end Proper

/-! ### Suprema -/

section Sup

variable (hB : IsBaerStarRing A)
include hB

/-- Suprema of sets of projections exist in a Baer \*-ring (Berberian 1.24, 4.1): with
`r(P) = h A`, `sup P = 1 - h`. -/
theorem IsBaerStarRing.exists_isPSup (P : Set A) (hP : ∀ p ∈ P, IsStarProjection p) :
    ∃ e, IsPSup P e := by
  obtain ⟨h, hh, hT⟩ := hB P
  have hph : ∀ p ∈ P, p * h = 0 := fun p hp => (hT h).2 (proj_mul_self hh) p hp
  refine ⟨1 - h, hh.one_sub, fun p hp => ?_, fun q hq hub => ?_⟩
  · rw [ple_iff_mul_left (hP p hp) hh.one_sub, mul_sub, mul_one, hph p hp, sub_zero]
  · have h1 : h * (1 - q) = 1 - q := (hT _).1 fun p hp => by
      have := (ple_iff_mul_one_sub_eq_zero (hP p hp) hq).1 (hub p hp)
      exact this
    rw [ple_iff_mul_one_sub_eq_zero hh.one_sub hq, sub_mul, one_mul, h1, sub_self]

/-- The annihilator property of a supremum: `p y = 0` for all `p ∈ P` implies `(sup P) y = 0`
(cf. Kaplansky 1951, Lemma 2.2 (a)). -/
theorem IsPSup.mul_eq_zero {P : Set A} (hP : ∀ p ∈ P, IsStarProjection p) {e : A}
    (he : IsPSup P e) {y : A} (hy : ∀ p ∈ P, p * y = 0) : e * y = 0 := by
  obtain ⟨h, hh, hT⟩ := hB P
  have hph : ∀ p ∈ P, p * h = 0 := fun p hp => (hT h).2 (proj_mul_self hh) p hp
  have hle : e ≤ₚ 1 - h := he.2.2 _ hh.one_sub fun p hp => by
    rw [ple_iff_mul_left (hP p hp) hh.one_sub, mul_sub, mul_one, hph p hp, sub_zero]
  have heh : e * h = 0 := by
    rw [ple_iff_mul_left he.1 hh.one_sub, mul_sub, mul_one, sub_eq_self] at hle
    exact hle
  rw [← (hT y).1 hy, ← mul_assoc, heh, zero_mul]

theorem IsPSup.mul_eq_zero_right {P : Set A} (hP : ∀ p ∈ P, IsStarProjection p) {e : A}
    (he : IsPSup P e) {y : A} (hy : ∀ p ∈ P, y * p = 0) : y * e = 0 := by
  have := he.mul_eq_zero hB hP (y := star y) fun p hp => by
    simpa [star_mul, proj_star (hP p hp)] using congrArg star (hy p hp)
  simpa [star_mul, proj_star he.1] using congrArg star this

/-- A projection below `sup P` and orthogonal to every member of `P` is zero. -/
theorem IsPSup.eq_zero_of_ple {P : Set A} (hP : ∀ p ∈ P, IsStarProjection p) {e q : A}
    (he : IsPSup P e) (hqe : q ≤ₚ e) (hpq : ∀ p ∈ P, p * q = 0) :
    q = 0 := by
  rw [← hqe, he.mul_eq_zero hB hP hpq]

/-- An element commuting (together with its adjoint) with every member of `P` commutes with
`sup P` (Berberian 4.5). -/
theorem IsPSup.commute {P : Set A} (hP : ∀ p ∈ P, IsStarProjection p) {e : A}
    (he : IsPSup P e) {a : A} (ha : ∀ p ∈ P, Commute a p) (ha' : ∀ p ∈ P, Commute (star a) p) :
    Commute a e := by
  have ee := proj_mul_self he.1
  have key : ∀ b : A, (∀ p ∈ P, Commute b p) → e * b * (1 - e) = 0 := fun b hb => by
    rw [mul_assoc]
    refine he.mul_eq_zero hB hP fun p hp => ?_
    rw [← mul_assoc, ← (hb p hp).eq, mul_assoc,
      (ple_iff_mul_one_sub_eq_zero (hP p hp) he.1).1 (he.2.1 p hp), mul_zero]
  have h1 := key a ha
  have h2 : (1 - e) * a * e = 0 := by
    have := congrArg star (key (star a) ha')
    simpa [star_mul, proj_star he.1, mul_assoc] using this
  change a * e = e * a
  have ea : e * a = e * a * e := by
    have := h1; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this
  have ae : a * e = e * a * e := by
    have := h2; rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at this; exact this
  rw [ea, ae]

omit hB in
theorem IsPSup.unique {P : Set A} {e e' : A} (he : IsPSup P e) (he' : IsPSup P e') : e = e' :=
  ple_antisymm he.1 he'.1 (he.2.2 _ he'.1 he'.2.1) (he'.2.2 _ he.1 he.2.1)

/-- Suprema commute with a central projection (Berberian 3.23): `u (sup P) = sup (u P)`. -/
theorem IsPSup.central_mul {P : Set A} (hP : ∀ p ∈ P, IsStarProjection p) {e u : A}
    (he : IsPSup P e) (hu : IsStarProjection u) (huc : IsCentral u) :
    IsPSup ((u * ·) '' P) (u * e) := by
  refine ⟨isStarProjection_central_mul hu huc he.1, ?_, fun q hq hub => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact central_mul_ple_central_mul hu huc (he.2.1 p hp)
  · -- `p · u (1 - q) = 0` for all `p ∈ P`, hence `e u (1 - q) = 0`.
    have h0 : e * (u * (1 - q)) = 0 := he.mul_eq_zero hB hP fun p hp => by
      have := (ple_iff_mul_one_sub_eq_zero (isStarProjection_central_mul hu huc (hP p hp)) hq).1
        (hub _ ⟨p, hp, rfl⟩)
      rw [← mul_assoc, ← huc p]; exact this
    rw [ple_iff_mul_one_sub_eq_zero (isStarProjection_central_mul hu huc he.1) hq, huc e,
      mul_assoc, h0]

end Sup

/-! ### Right and left projections -/

section RP

variable {x e f : A}

theorem IsBaerStarRing.exists_isRP (hB : IsBaerStarRing A) (x : A) : ∃ e, IsRP x e := by
  obtain ⟨h, hh, hT⟩ := hB {x}
  have hxh : x * h = 0 := by simpa using (hT h).2 (proj_mul_self hh)
  refine ⟨1 - h, hh.one_sub, by rw [mul_sub, mul_one, hxh, sub_zero], fun y hy => ?_⟩
  rw [sub_mul, one_mul, (hT y).1 (by simpa using hy), sub_self]

theorem IsBaerStarRing.exists_isLP (hB : IsBaerStarRing A) (x : A) : ∃ f, IsLP x f :=
  hB.exists_isRP (star x)

theorem IsRP.le_of_mul_eq (hx : IsRP x e) {q : A} (hq : IsStarProjection q) (h : x * q = x) :
    e ≤ₚ q := by
  rw [ple_iff_mul_one_sub_eq_zero hx.1 hq]
  exact hx.2.2 _ (by rw [mul_sub, mul_one, h, sub_self])

theorem IsRP.unique (hx : IsRP x e) (hx' : IsRP x f) : e = f :=
  ple_antisymm hx.1 hx'.1 (hx.le_of_mul_eq hx'.1 hx'.2.1) (hx'.le_of_mul_eq hx.1 hx.2.1)

theorem IsLP.mul_eq (hx : IsLP x f) : f * x = x := by
  have := congrArg star hx.2.1
  rwa [star_mul, star_star, proj_star hx.1] at this

theorem IsLP.mul_eq_zero (hx : IsLP x f) {y : A} (hy : y * x = 0) : y * f = 0 := by
  have := hx.2.2 (star y) (by simpa [star_mul] using congrArg star hy)
  simpa [star_mul, proj_star hx.1] using congrArg star this

theorem IsLP.le_of_mul_eq (hx : IsLP x f) {q : A} (hq : IsStarProjection q) (h : q * x = x) :
    f ≤ₚ q :=
  IsRP.le_of_mul_eq hx hq (by simpa [star_mul, proj_star hq] using congrArg star h)

theorem IsLP.unique (hx : IsLP x e) (hx' : IsLP x f) : e = f := IsRP.unique hx hx'

end RP

/-! ### Central covers, in the form used (Berberian 3.20–3.21) -/

/-- **Berberian 3.20–3.21 (ii)**: if `x A y = 0` in a Baer \*-ring there is a central projection
`u` with `u y = y` and `x u = 0` (so `C(x) ≤ 1 - u`, `C(y) ≤ u`). -/
theorem IsBaerStarRing.exists_central_of_mul_mul_eq_zero (hB : IsBaerStarRing A) {x y : A}
    (h : ∀ a, x * a * y = 0) :
    ∃ u : A, IsStarProjection u ∧ IsCentral u ∧ u * y = y ∧ x * u = 0 := by
  obtain ⟨u, hu, hT⟩ := hB (Set.range fun a => x * a)
  have hmem : ∀ z, u * z = z ↔ ∀ a, x * a * z = 0 := fun z => by
    rw [← hT z]; simp
  have uu := proj_mul_self hu
  have hxu : ∀ a, x * a * u = 0 := (hmem u).1 uu
  -- `u A u ⊇ A u`, so `(1 - u) A u = 0`, and by adjoints `u A (1 - u) = 0`.
  have hl : ∀ b, u * (b * u) = b * u := fun b => (hmem _).2 fun a => by
    rw [← mul_assoc, mul_assoc x a b, hxu]
  have hc : IsCentral u := fun b => by
    have h1 := hl b
    have h2 := congrArg star (hl (star b))
    simp only [star_mul, proj_star hu, star_star, mul_assoc] at h2
    exact h2.symm.trans h1
  exact ⟨u, hu, hc, (hmem y).2 h, by simpa using hxu 1⟩

/-! ### \*-equivalence: axioms A–D of §10 (Berberian 6.3–6.5, 11.2) -/

section SEquiv

variable {e f g : A}

theorem SEquiv.refl (he : IsStarProjection e) : SEquiv e e :=
  ⟨e, by rw [proj_star he, proj_mul_self he], by rw [proj_star he, proj_mul_self he]⟩

theorem SEquiv.symm (h : SEquiv e f) : SEquiv f e := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨star w, by rwa [star_star], by rwa [star_star]⟩

theorem SEquiv.comm : SEquiv e f ↔ SEquiv f e := ⟨SEquiv.symm, SEquiv.symm⟩

variable (hB : IsBaerStarRing A)
include hB

theorem SEquiv.isStarProjection_right (he : IsStarProjection e) (h : SEquiv e f) :
    IsStarProjection f := by
  obtain ⟨w, h1, h2⟩ := h
  rw [← h2]; exact hB.isStarProjection_star_mul he h1

theorem SEquiv.isStarProjection_left (hf : IsStarProjection f) (h : SEquiv e f) :
    IsStarProjection e :=
  h.symm.isStarProjection_right hB hf

/-- `*`-equivalence is transitive (Berberian 6.3). -/
theorem SEquiv.trans (he : IsStarProjection e) (h1 : SEquiv e f) (h2 : SEquiv f g) :
    SEquiv e g := by
  have hf := h1.isStarProjection_right hB he
  have hg := h2.isStarProjection_right hB hf
  obtain ⟨x, hx1, hx2⟩ := h1
  obtain ⟨y, hy1, hy2⟩ := h2
  refine ⟨x * y, ?_, ?_⟩
  · calc x * y * star (x * y) = x * (y * star y) * star x := by
          rw [star_mul]; simp only [mul_assoc]
      _ = (x * star x) * (x * star x) := by rw [hy1, ← hx2]; simp only [mul_assoc]
      _ = e := by rw [hx1, proj_mul_self he]
  · calc star (x * y) * (x * y) = star y * (star x * x) * y := by
          rw [star_mul]; simp only [mul_assoc]
      _ = (star y * y) * (star y * y) := by rw [hx2, ← hy1]; simp only [mul_assoc]
      _ = g := by rw [hy2, proj_mul_self hg]

/-- **Axiom A**: `e ~ 0 ⇒ e = 0`. -/
theorem SEquiv.eq_zero_left (h : SEquiv e 0) : e = 0 := by
  obtain ⟨w, h1, h2⟩ := h
  rw [← h1, hB.eq_zero_of_star_mul_self h2, zero_mul]

theorem SEquiv.eq_zero_right (h : SEquiv 0 f) : f = 0 := h.symm.eq_zero_left hB

omit hB in
theorem star_mul_proj_mul {q w : A} (hq : IsStarProjection q) :
    star (q * w) * (q * w) = star w * q * w := by
  rw [star_mul, proj_star hq]; simp only [mul_assoc]; rw [← mul_assoc q q, proj_mul_self hq]

omit hB in
theorem proj_mul_mul_star {q w : A} (hq : IsStarProjection q) :
    q * w * star (q * w) = q * (w * star w) * q := by
  rw [star_mul, proj_star hq]; simp only [mul_assoc]

omit hB in
/-- **Axiom B**: `e ~ f ⇒ u e ~ u f` for a central projection `u`. -/
theorem SEquiv.mul_central {u : A} (hu : IsStarProjection u) (huc : IsCentral u)
    (h : SEquiv e f) : SEquiv (u * e) (u * f) := by
  obtain ⟨w, h1, h2⟩ := h
  refine ⟨u * w, ?_, ?_⟩
  · rw [proj_mul_mul_star hu, h1, mul_assoc, ← huc e, ← mul_assoc, proj_mul_self hu]
  · rw [star_mul_proj_mul hu, ← huc (star w), mul_assoc, h2]

/-- **Axiom C′** (Berberian 6.4–6.5 (3)): if `e ~ f` and `g ≤ e`, then `g ~ g' ≤ f` and
`e - g ~ f - g'`. -/
theorem SEquiv.exists_le (he : IsStarProjection e) (h : SEquiv e f) (hg : IsStarProjection g)
    (hge : g ≤ₚ e) :
    ∃ g', IsStarProjection g' ∧ g' ≤ₚ f ∧ SEquiv g g' ∧ SEquiv (e - g) (f - g') := by
  obtain ⟨w, h1, h2⟩ := h
  have hew : e * w = w := hB.mul_eq_of_mul_star he h1
  have hsw : star w * e = star w := by
    simpa [star_mul, proj_star he] using congrArg star hew
  have hq := isStarProjection_sub hg he hge
  have hge' : g * e = g := PLE.mul_left hg he hge
  have hqe : (e - g) * e = e - g := by rw [sub_mul, proj_mul_self he, hge']
  have hgg : (g * w) * star (g * w) = g := by
    rw [proj_mul_mul_star hg, h1, hge', proj_mul_self hg]
  have hgp : IsStarProjection (star w * g * w) := by
    have := hB.isStarProjection_star_mul hg hgg
    rwa [star_mul_proj_mul hg] at this
  refine ⟨star w * g * w, hgp, ?_, ⟨g * w, hgg, star_mul_proj_mul hg⟩, ⟨(e - g) * w, ?_, ?_⟩⟩
  · change f * (star w * g * w) = star w * g * w
    rw [← h2]
    calc star w * w * (star w * g * w) = star w * ((w * star w) * g) * w := by
          simp only [mul_assoc]
      _ = star w * g * w := by rw [h1, hge]
  · rw [proj_mul_mul_star hq, h1, hqe, proj_mul_self hq]
  · rw [star_mul_proj_mul hq, mul_sub, sub_mul, hsw, h2]

/-- **Axiom D** (Berberian 6.5 (4)): finite orthogonal additivity. -/
theorem SEquiv.add {e₁ e₂ f₁ f₂ : A} (he₁ : IsStarProjection e₁) (he₂ : IsStarProjection e₂)
    (h₁ : SEquiv e₁ f₁) (h₂ : SEquiv e₂ f₂) (he : e₁ * e₂ = 0) (hf : f₁ * f₂ = 0) :
    SEquiv (e₁ + e₂) (f₁ + f₂) := by
  have hf₁ := h₁.isStarProjection_right hB he₁
  have hf₂ := h₂.isStarProjection_right hB he₂
  obtain ⟨w₁, a₁, b₁⟩ := h₁
  obtain ⟨w₂, a₂, b₂⟩ := h₂
  have r₁ : w₁ * f₁ = w₁ := hB.mul_eq_of_star_mul hf₁ b₁
  have l₂ : e₂ * w₂ = w₂ := hB.mul_eq_of_mul_star he₂ a₂
  have l₁ : e₁ * w₁ = w₁ := hB.mul_eq_of_mul_star he₁ a₁
  have r₂ : w₂ * f₂ = w₂ := hB.mul_eq_of_star_mul hf₂ b₂
  have c₁ : w₁ * star w₂ = 0 := by
    have : star w₂ = f₂ * star w₂ := by
      simpa [star_mul, proj_star hf₂] using (congrArg star r₂).symm
    rw [this, ← r₁, mul_assoc, ← mul_assoc f₁, hf, zero_mul, mul_zero]
  have c₂ : star w₁ * w₂ = 0 := by
    have : star w₁ = star w₁ * e₁ := by
      simpa [star_mul, proj_star he₁] using (congrArg star l₁).symm
    rw [this, ← l₂, mul_assoc, ← mul_assoc e₁, he, zero_mul, mul_zero]
  have c₃ : w₂ * star w₁ = 0 := by simpa [star_mul] using congrArg star c₁
  have c₄ : star w₂ * w₁ = 0 := by simpa [star_mul] using congrArg star c₂
  refine ⟨w₁ + w₂, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, a₁, a₂, c₁, c₃, add_zero, zero_add]
  · rw [star_add, add_mul, mul_add, mul_add, b₁, b₂, c₂, c₄, add_zero, zero_add]

omit hB in
theorem SLE.of_sequiv (hf : IsStarProjection f) (h : SEquiv e f) : SLE e f :=
  ⟨f, hf, ple_refl hf, h⟩

omit hB in
theorem SLE.of_ple (he : IsStarProjection e) (h : e ≤ₚ f) : SLE e f :=
  ⟨e, he, h, SEquiv.refl he⟩

theorem SLE.trans (he : IsStarProjection e) (h1 : SLE e f) (h2 : SLE f g) : SLE e g := by
  obtain ⟨f₀, hf₀, hf₀f, hef₀⟩ := h1
  obtain ⟨g₀, hg₀, hg₀g, hfg₀⟩ := h2
  have hf := hfg₀.isStarProjection_left hB hg₀
  obtain ⟨g₁, hg₁, hg₁g₀, hf₀g₁, -⟩ := hfg₀.exists_le hB hf hf₀ hf₀f
  exact ⟨g₁, hg₁, hg₁g₀.trans hg₀g, hef₀.trans hB he hf₀g₁⟩

theorem SLE.trans_sequiv (he : IsStarProjection e) (hf : IsStarProjection f) (h1 : SLE e f)
    (h2 : SEquiv f g) : SLE e g :=
  h1.trans hB he (SLE.of_sequiv (h2.isStarProjection_right hB hf) h2)

theorem SEquiv.trans_sle (he : IsStarProjection e) (h1 : SEquiv e f) (h2 : SLE f g) : SLE e g :=
  (SLE.of_sequiv (h1.isStarProjection_right hB he) h1).trans hB he h2

theorem SLE.trans_ple (he : IsStarProjection e) (hf : IsStarProjection f) (h1 : SLE e f)
    (h2 : f ≤ₚ g) : SLE e g :=
  h1.trans hB he (SLE.of_ple hf h2)

end SEquiv

end BaerStar

end DartLean
