module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Radicals.Levitzki
public import DartLean.Slop.RingProperties.P_46.Def
public import Mathlib.RingTheory.HopkinsLevitzki
public import DartLean.Slop.Products.PiNilpotencyIndex

@[expose] public section

namespace DartLean

namespace T_241Aux

variable {R : Type*} [Ring R]

/-- **In a π-regular ring every element of the Jacobson radical is nilpotent.**

`aⁿ x aⁿ = aⁿ` makes `e := aⁿ x` idempotent, and `e` lies in `J(R)` (a two-sided ideal) as soon as
`a` does; but `1 - e` is a unit and `e * (1 - e) = 0`, so `e = 0` and `aⁿ = e * aⁿ = 0`. -/
theorem T_241_isNilpotent_of_mem_jacobson (R : Type*) [Ring R]
    (hreg : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n)
    {a : R} (ha : a ∈ Ring.jacobson R) : IsNilpotent a := by
  obtain ⟨x, n, hn, hx⟩ := hreg a
  have hpow : a ^ n ∈ Ring.jacobson R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ ha
  have hemem : a ^ n * x ∈ Ring.jacobson R := Ideal.mul_mem_right _ _ hpow
  have hidem : (a ^ n * x) * (a ^ n * x) = a ^ n * x := by
    rw [← mul_assoc, hx]
  have hunit : IsUnit (1 - a ^ n * x) := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hemem
  have hzero : (a ^ n * x) * (1 - a ^ n * x) = 0 := by
    rw [mul_sub, mul_one, hidem, sub_self]
  have he : a ^ n * x = 0 := by
    obtain ⟨u, hu⟩ := hunit
    have h0 : a ^ n * x * (u : R) = 0 := by rw [hu]; exact hzero
    calc a ^ n * x = a ^ n * x * (u : R) * (↑u⁻¹ : R) := by simp [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  exact ⟨n, by rw [← hx, he, zero_mul]⟩

/-- **Left Noetherian + π-regular ⟹ semiprimary.**

The semisimple half is now proved: `R ⧸ J(R)` is left Noetherian, π-regular and *semiprimitive*,
hence semiprime, hence — by **Goldie's theorem** (`DartLean/Slop/ChainConditions/Goldie.lean`) — left nonsingular
of finite left uniform dimension, in which every regular element is a unit (π-regularity), and
therefore semisimple: `Goldie.isSemisimpleRing_of_jacobson_eq_bot_of_piRegular`.

The nilpotence half is `DartLean.Levitzki.isNilpotent_jacobson`, i.e. Levitzki's theorem,
supplied by `DartLean/Slop/Radicals/Levitzki.lean`. -/
theorem T_241_isSemiprimaryRing_of_piRegular (R : Type*) [Ring R] [IsNoetherianRing R]
    (hreg : ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n) :
    IsSemiprimaryRing R := by
  refine ⟨?_, DartLean.Levitzki.isNilpotent_jacobson fun a ha =>
    T_241_isNilpotent_of_mem_jacobson R hreg ha⟩
  have hnq : IsNoetherianRing (R ⧸ Ring.jacobson R) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk (Ring.jacobson R))
      Ideal.Quotient.mk_surjective
  refine Goldie.isSemisimpleRing_of_jacobson_eq_bot_of_piRegular hnq
    (Ring.jacobson_quotient_jacobson R) ?_
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨x, n, hn, hx⟩ := hreg a
  refine ⟨Ideal.Quotient.mk _ x, n, hn, ?_⟩
  have := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) hx
  simpa using this

end T_241Aux

variable {R : Type*} [Ring R]

/-- DART `LOG_000241` (`app = "ring"`, `active = true`, `variety = 1`):
*"ring is Artinian on the right **<==>** ring is π-regular **AND** ring is Noetherian on the
right."*

Raw DART: `hyps = ring_deduced("has", 3, 63)`,
`concs = ring_deduced("has", 0, 46) AND ring_deduced("has", 3, 64)`. Side code `3` = right,
side code `0` = non-chiral (π-regularity is palindromic, and `P_46` is a
`SymmetricRingProperty` here). Following this repo's left-handed convention (see
`DartLean/RingProperty.lean`), the two genuinely chiral properties are stated on the **left**;
the right-handed reading DART states is the instantiation of this theorem at `Rᵐᵒᵖ`.

## Extra hypotheses

None beyond `Ring R`. In particular no commutativity and no `Nontrivial` is needed for the
forward direction, which is fully proved here.

## Status

The forward direction (`⟹`) is proved: Hopkins–Levitzki gives left Noetherian
(`instance [IsArtinianRing R] : IsNoetherianRing R`), and `T_241_piRegular_of_isArtinianRing`
gives π-regularity by a Fitting-lemma argument.

The converse (`⟸`, left Noetherian + π-regular ⟹ left Artinian) is proved as well.  Its last
missing ingredient was **Levitzki's theorem** (`DartLean.Levitzki.isNilpotent_jacobson`: a nil ideal of
a left Noetherian ring is nilpotent; Lam, *A First Course in Noncommutative Rings*, (10.30)), now
proved in `DartLean/Slop/Radicals/Levitzki.lean`.  The other ingredients:

* `T_241_isNilpotent_of_mem_jacobson` — π-regularity makes `J(R)` nil (idempotents in `J` vanish);
* `T_241_isSemiprimaryRing_of_piRegular` — the semisimplicity of `R ⧸ J(R)` now follows from
  **Goldie's theorem** (`DartLean/Slop/ChainConditions/Goldie.lean`), since `R ⧸ J(R)` is semiprimitive (hence
  semiprime), left Noetherian and π-regular, so it is left nonsingular of finite left uniform
  dimension and all its regular elements are units;
* given semiprimacy, Mathlib's Hopkins–Levitzki
  (`IsSemiprimaryRing.isNoetherian_iff_isArtinian`) finishes.

`#print axioms` for `T_241` reports only `propext, Classical.choice, Quot.sound`.  The two halves are kept split off as `T_241_mp` and `T_241_mpr`. -/
theorem T_241_mp : P_63.left R → P_46 R ∧ P_64.left R := by
  dsimp [P_63, P_64, P_46]
  intro h
  have : IsArtinianRing R := h
  exact ⟨T_241Aux.T_241_piRegular_of_isArtinianRing R, inferInstance⟩

/-- The converse half of `LOG_000241`: left Noetherian + π-regular ⟹ left Artinian. -/
theorem T_241_mpr : P_46 R ∧ P_64.left R → P_63.left R := by
  dsimp [P_63, P_64, P_46]
  rintro ⟨hreg, hnoeth⟩
  have hnoeth' : IsNoetherianRing R := hnoeth
  have hsemi : IsSemiprimaryRing R := T_241Aux.T_241_isSemiprimaryRing_of_piRegular R hreg
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hnoeth'

@[dart_ring_theorem]
theorem T_241 : P_63.left R ↔ P_46 R ∧ P_64.left R := ⟨T_241_mp, T_241_mpr⟩

end DartLean
