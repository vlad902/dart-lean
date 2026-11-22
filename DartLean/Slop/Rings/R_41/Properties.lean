module

public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Rings.R_41.Coords
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Annihilators.McCoyTools
public import DartLean.Slop.Polynomial.CoeffVanishTwisted
public import DartLean.Slop.RingProperties.P_38.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Distributive.SerialAnnihilator

@[expose] public section

/-! # `R_41`: ring-property facts

Proofs of `P_m` facts about `R_41` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000038` (directly irreducible) holds for `RING_000041`**, the right-not-left Kasch
ring; DART's reason: *"can be verified by hand that the central idempotents are the trivial
ones"*.  Here is that verification.

Write `p = [[a,0,b,c],[0,a,0,d],[0,0,a,0],[0,0,0,e]]`.  In characteristic `2` the `b`-slot of
`p²` is `a·b + b·a = 0`, so idempotence already forces `b = 0`, and leaves
`c(a + e) = c`, `d(a + e) = d`.  Commuting with `mk 0 0 1 0 0` compares the `c`-slots of
`p · mk 0 0 1 0 0 = mk 0 0 a 0 0` and `mk 0 0 1 0 0 · p = mk 0 0 e 0 0`, giving `a = e`; then
`a + e = 0`, so `c = d = 0` as well and `p = mk a 0 0 0 a`, which is `0` or `1`. -/
@[dart_ring_property]
theorem P_38_R_41 : P_38 R_41 := by
  intro p hp hc
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk p
  -- centrality against `mk 0 0 1 0 0` identifies the two diagonal slots
  have hae : a = e := by
    have h := hc (R_41.mk 0 0 1 0 0)
    rw [R_41.mk_mul_mk, R_41.mk_mul_mk] at h
    have h3 := (R_41.mk_injective h).2.2.1
    simpa using h3
  subst hae
  -- idempotence
  have hidem := R_41.mk_injective (by rw [← R_41.mk_mul_mk]; exact hp.eq :
    R_41.mk (a * a) (a * b + b * a) (a * c + c * a) (a * d + d * a) (a * a)
      = R_41.mk a b c d a)
  have hb : b = 0 := by
    have := hidem.2.1
    have h2 : a * b + b * a = 0 := by
      rw [mul_comm a b]
      exact CharTwo.add_self_eq_zero _
    rw [h2] at this
    exact this.symm
  have hcc : c = 0 := by
    have := hidem.2.2.1
    have h2 : a * c + c * a = 0 := by
      rw [mul_comm a c]
      exact CharTwo.add_self_eq_zero _
    rw [h2] at this
    exact this.symm
  have hd : d = 0 := by
    have := hidem.2.2.2.1
    have h2 : a * d + d * a = 0 := by
      rw [mul_comm a d]
      exact CharTwo.add_self_eq_zero _
    rw [h2] at this
    exact this.symm
  subst hb; subst hcc; subst hd
  have ha01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases ha01 a with rfl | rfl
  · exact Or.inl (by rw [← R_41.mk_zero])
  · exact Or.inr (by rw [← R_41.mk_one])

end

section

/-- DART records `PROP_000043` (finite) as **true** for `RING_000041`: it has `32` elements. -/
@[dart_ring_property]
theorem P_43_R_41 : P_43 R_41 := by
  dsimp [P_43]
  infer_instance

end

section

instance : Finite (R_41ᵐᵒᵖ) := Finite.of_equiv R_41 MulOpposite.opEquiv

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_000041`: a finite
ring is Artinian. -/
@[dart_ring_property]
theorem P_63_left_R_41 : P_63.left R_41 := by
  dsimp [P_63, RingProperty.left]
  exact isArtinian_of_finite

/-- DART records `PROP_000063` (Artinian) as **true on the right** for `RING_000041`: its
opposite is finite too, hence Artinian. -/
@[dart_ring_property]
theorem P_63_right_R_41 : P_63.right R_41 := by
  dsimp [P_63, RingProperty.right]
  exact isArtinian_of_finite

end

section

/-! ### `RING_000041` is serial on neither side (`PROP_000077`)

A serial decomposition yields idempotents `xₗ` with `∑ xₗ = 1` and each `R xₗ` (resp. `xₗ R`)
uniserial (`SerialAnn.exists_idempotents`).

* **Left.** Some `xₗ` has `(4,4)`-entry `1` (the entries sum to `1` in `𝔽₂`); then `E₁₄ = E₁₄ xₗ`
  and `E₂₄ = E₂₄ xₗ` lie in `R xₗ`, but `R E₁₄ = 𝔽₂ E₁₄` and `R E₂₄ = 𝔽₂ E₂₄` are incomparable.
* **Right.** Some `xₗ` has `(1,1)`-entry `1`; then `E₁₃ = xₗ E₁₃` and `E₁₄ = xₗ E₁₄` lie in
  `xₗ R`, but `E₁₃ R = 𝔽₂ E₁₃` and `E₁₄ R = 𝔽₂ E₁₄` are incomparable.

(Matrix positions are DART's; `E₁₃ = mk 0 1 0 0 0`, `E₁₄ = mk 0 0 1 0 0`, `E₂₄ = mk 0 0 0 1 0`.) -/

namespace R_41

theorem exists_coord_eq_one {κ : Type*} [Fintype κ] (x : κ → R_41) (hx : ∑ l, x l = 1)
    (i j : Fin 4) (hij : coord i j 1 = 1) : ∃ l, coord i j (x l) = 1 := by
  by_contra hc
  push Not at hc
  have h0 : ∀ l, coord i j (x l) = 0 := fun l => by
    have := hc l
    revert this
    generalize coord i j (x l) = t
    revert t; decide
  have := congrArg (coord i j) hx
  rw [map_sum, Finset.sum_eq_zero (fun l _ => h0 l), hij] at this
  exact zero_ne_one this

end R_41

open R_41 in
/-- **`PROP_000077` (serial) fails on the left for `RING_000041`.** -/
@[dart_ring_property]
theorem not_P_77_left_R_41 : ¬ P_77.left R_41 := by
  intro h
  obtain ⟨κ, _, x, hsum, -, hch⟩ := SerialAnn.exists_idempotents h
  obtain ⟨l, hl⟩ := exists_coord_eq_one x hsum 3 3 rfl
  have hx : x l = mk (coord 0 0 (x l)) (coord 0 2 (x l)) (coord 0 3 (x l)) (coord 1 3 (x l)) 1 := by
    rw [← hl]; exact eq_mk_coord _
  have hch := hch l
  rw [hx] at hch
  rcases hch (mk 0 0 1 0 0) (mk 0 0 0 1 0) with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
  · obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk r
    simp [mk_mul_mk, mk_eq_mk_iff] at hr

open R_41 in
/-- **`PROP_000077` (serial) fails on the right for `RING_000041`.** -/
@[dart_ring_property]
theorem not_P_77_right_R_41 : ¬ P_77.right R_41 := by
  intro h
  obtain ⟨κ, _, x, hsum, -, hch⟩ := SerialAnn.exists_idempotents h
  have hsum' : ∑ l, (x l).unop = 1 := by
    rw [← Finset.unop_sum, hsum, MulOpposite.unop_one]
  obtain ⟨l, hl⟩ := exists_coord_eq_one (fun l => (x l).unop) hsum' 0 0 rfl
  have hx : (x l).unop = mk 1 (coord 0 2 (x l).unop) (coord 0 3 (x l).unop)
      (coord 1 3 (x l).unop) (coord 3 3 (x l).unop) := by
    rw [← hl]; exact eq_mk_coord _
  have hu : (x l).unop * mk 0 1 0 0 0 = mk 0 1 0 0 0 := by
    rw [hx, mk_mul_mk]; simp
  have hv : (x l).unop * mk 0 0 1 0 0 = mk 0 0 1 0 0 := by
    rw [hx, mk_mul_mk]; simp
  rcases SerialAnn.row_chain (hch l) hu hv with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
  · obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk r
    simp [mk_mul_mk, mk_eq_mk_iff] at hr

end

section

/-! ### `RING_000041` is compressible (`PROP_000144`)

`R_41` has `32` elements, so `Z(eRe) = e Z(R) e` can be checked for every idempotent `e` by
exhaustion over the five `F₂`-coordinates, after computing `Z(R_41) = {mk a b 0 0 a}`
(`R_41.mem_center_iff`). -/

/-- Part of the `Decidable` instance for the exhaustive check in `P_144_R_41` (the goal after
`simp`): synthesizing it in one go exceeds the default `synthInstance.maxSize`. -/
private local instance decBC144 (e₁ e₂ e₃ e₄ e₅ x₁ x₂ x₃ x₄ x₅ : ZMod 2) : Decidable (
    (∃ a b c d e,
      e₁ * a * e₁ = x₁ ∧ e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁ = x₂ ∧
        e₁ * a * e₃ + (e₁ * c + e₃ * e) * e₅ = x₃ ∧
          e₁ * a * e₄ + (e₁ * d + e₄ * e) * e₅ = x₄ ∧ e₅ * e * e₅ = x₅) ∧
    ∀ (a b c d e : ZMod 2),
      x₁ * (e₁ * a * e₁) = e₁ * a * e₁ * x₁ ∧
        x₁ * (e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁) + x₂ * (e₁ * a * e₁) =
          e₁ * a * e₁ * x₂ + (e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁) * x₁ ∧
        x₁ * (e₁ * a * e₃ + (e₁ * c + e₃ * e) * e₅) + x₃ * (e₅ * e * e₅) =
          e₁ * a * e₁ * x₃ + (e₁ * a * e₃ + (e₁ * c + e₃ * e) * e₅) * x₅ ∧
        x₁ * (e₁ * a * e₄ + (e₁ * d + e₄ * e) * e₅) + x₄ * (e₅ * e * e₅) =
          e₁ * a * e₁ * x₄ + (e₁ * a * e₄ + (e₁ * d + e₄ * e) * e₅) * x₅ ∧
        x₅ * (e₅ * e * e₅) = e₅ * e * e₅ * x₅) :=
  inferInstance

/-- The body of the exhaustive check in `P_144_R_41`, decided via `decBC144`. -/
private local instance decBody144 (e₁ e₂ e₃ e₄ e₅ x₁ x₂ x₃ x₄ x₅ : ZMod 2) : Decidable (
    e₁ * e₁ = e₁ ∧ e₁ * e₂ + e₂ * e₁ = e₂ ∧ e₁ * e₃ + e₃ * e₅ = e₃ ∧
      e₁ * e₄ + e₄ * e₅ = e₄ ∧ e₅ * e₅ = e₅ →
      (((∃ a b c d e,
          e₁ * a * e₁ = x₁ ∧ e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁ = x₂ ∧
            e₁ * a * e₃ + (e₁ * c + e₃ * e) * e₅ = x₃ ∧
              e₁ * a * e₄ + (e₁ * d + e₄ * e) * e₅ = x₄ ∧ e₅ * e * e₅ = x₅) ∧
        ∀ (a b c d e : ZMod 2),
          x₁ * (e₁ * a * e₁) = e₁ * a * e₁ * x₁ ∧
            x₁ * (e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁) + x₂ * (e₁ * a * e₁) =
              e₁ * a * e₁ * x₂ + (e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁) * x₁ ∧
            x₁ * (e₁ * a * e₃ + (e₁ * c + e₃ * e) * e₅) + x₃ * (e₅ * e * e₅) =
              e₁ * a * e₁ * x₃ + (e₁ * a * e₃ + (e₁ * c + e₃ * e) * e₅) * x₅ ∧
            x₁ * (e₁ * a * e₄ + (e₁ * d + e₄ * e) * e₅) + x₄ * (e₅ * e * e₅) =
              e₁ * a * e₁ * x₄ + (e₁ * a * e₄ + (e₁ * d + e₄ * e) * e₅) * x₅ ∧
            x₅ * (e₅ * e * e₅) = e₅ * e * e₅ * x₅) ↔
        ∃ a b,
          e₁ * a * e₁ = x₁ ∧ e₁ * a * e₂ + (e₁ * b + e₂ * a) * e₁ = x₂ ∧
            e₁ * a * e₃ + (e₁ * 0 + e₃ * a) * e₅ = x₃ ∧
              e₁ * a * e₄ + (e₁ * 0 + e₄ * a) * e₅ = x₄ ∧ e₅ * a * e₅ = x₅)) :=
  inferInstance

open R_41 in
/-- **`PROP_000144` (compressible) for `RING_000041`.** -/
@[dart_ring_property]
theorem P_144_R_41 : P_144 R_41 := by
  intro E hE
  rw [centerCorner, center_eq, ← Set.range_comp]
  ext x
  obtain ⟨e₁, e₂, e₃, e₄, e₅, rfl⟩ := exists_mk E
  obtain ⟨x₁, x₂, x₃, x₄, x₅, rfl⟩ := exists_mk x
  unfold IsIdempotentElem at hE
  simp only [cornerCenter, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply,
    forall_exists_index, forall_apply_eq_imp_iff, Prod.exists] at hE ⊢
  simp only [forall_iff (P := fun _ => _), exists_iff (P := fun _ => _)]
  simp only [mk_mul_mk, mk_eq_mk_iff] at hE ⊢
  revert e₁ e₂ e₃ e₄ e₅ x₁ x₂ x₃ x₄ x₅
  decide +kernel

end

section

/-! ### `RING_000041` is left McCoy but not right McCoy (`PROP_000156`)

Write `x = mk a b c d e`.  `J = {a = e = 0}` squares to zero, `E₁₃ x = a(x) E₁₃` and
`E₁₄ x = e(x) E₁₄` (`E₁₃ = mk 0 1 0 0 0`, `E₁₄ = mk 0 0 1 0 0`).

* **Left.** If `f g = 0` with `f, g ≠ 0`: when every coefficient of `g` has `a = 0`, `E₁₃` kills
  `g` on the left; when every coefficient has `e = 0`, `E₁₄` does.  Otherwise the ring maps
  `a, e : R_41 → 𝔽₂` force `a(f) = e(f) = 0`, and then the `b`, `c`, `d` coordinates of `f g`
  are `f_b · g_a`, `f_c · g_e`, `f_d · g_e`, forcing `f = 0` (`McCoy.coeff_vanish_twisted`).
* **Right.** Peirce trick: `e = mk 1 0 0 0 0`, `u = mk 0 0 1 0 0 = E₁₄`,
  `f = e + u t`, `g = (1 - e) - u t` give `f g = 0`, but `e r = u r = 0` forces `r = 0`. -/

namespace R_41

open Polynomial

theorem mk_ne_zero_of_coord {x : R_41} (h : x ≠ 0) :
    coord 0 0 x ≠ 0 ∨ coord 0 2 x ≠ 0 ∨ coord 0 3 x ≠ 0 ∨ coord 1 3 x ≠ 0 ∨ coord 3 3 x ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  exact h (by rw [eq_mk_coord x, h1, h2, h3, h4, h5, mk_zero])

theorem coord_mul_00 (x y : R_41) : coord 0 0 (x * y) = coord 0 0 x * coord 0 0 y := by
  rw [eq_mk_coord x, eq_mk_coord y, mk_mul_mk]; simp

theorem coord_mul_33 (x y : R_41) : coord 3 3 (x * y) = coord 3 3 x * coord 3 3 y := by
  rw [eq_mk_coord x, eq_mk_coord y, mk_mul_mk]; simp

end R_41

open R_41 Polynomial in
/-- **`PROP_000156` (McCoy) holds on the left for `RING_000041`.** -/
@[dart_ring_property]
theorem P_156_left_R_41 : P_156.left R_41 := by
  intro f g hf hg hfg
  by_cases hA : ∀ j, coord 0 0 (g.coeff j) = 0
  · refine ⟨mk 0 1 0 0 0, fun h => by simpa using (mk_injective (h.trans mk_zero.symm)).2.1, ?_⟩
    ext j
    rw [coeff_C_mul, coeff_zero, eq_mk_coord (g.coeff j), hA j, mk_mul_mk]
    simp
  by_cases hE : ∀ j, coord 3 3 (g.coeff j) = 0
  · refine ⟨mk 0 0 1 0 0,
      fun h => by simpa using (mk_injective (h.trans mk_zero.symm)).2.2.1, ?_⟩
    ext j
    rw [coeff_C_mul, coeff_zero, eq_mk_coord (g.coeff j), hE j, mk_mul_mk]
    simp
  exfalso
  have : NoZeroDivisors (ZMod 2) := ⟨fun {a b} => by revert a b; decide⟩
  push Not at hA hE
  obtain ⟨ja, hja⟩ := hA
  obtain ⟨je, hje⟩ := hE
  have fa : ∀ i, coord 0 0 (f.coeff i) = 0 :=
    McCoy.coeff_vanish_twisted (coord 0 0) (coord 0 0) (coord 0 0) (fun _ => True) (fun _ => True)
      (fun u s _ _ => by rw [coord_mul_00, mul_comm]) (fun _ => trivial) (fun _ => trivial) hfg hja
  have fe : ∀ i, coord 3 3 (f.coeff i) = 0 :=
    McCoy.coeff_vanish_twisted (coord 3 3) (coord 3 3) (coord 3 3) (fun _ => True) (fun _ => True)
      (fun u s _ _ => by rw [coord_mul_33, mul_comm]) (fun _ => trivial) (fun _ => trivial) hfg hje
  set P : R_41 → Prop := fun u => coord 0 0 u = 0 ∧ coord 3 3 u = 0 with hP
  have hfP : ∀ i, P (f.coeff i) := fun i => ⟨fa i, fe i⟩
  have fb : ∀ i, coord 0 2 (f.coeff i) = 0 :=
    McCoy.coeff_vanish_twisted (coord 0 2) (coord 0 0) (coord 0 2) P (fun _ => True)
      (fun u s hu _ => by
        obtain ⟨hu1, hu2⟩ := hu
        rw [eq_mk_coord u, eq_mk_coord s, mk_mul_mk] at *
        simp only [coord_mk_00, coord_mk_33, coord_mk_02] at hu1 hu2 ⊢
        rw [hu1]; ring)
      hfP (fun _ => trivial) hfg hja
  have fc : ∀ i, coord 0 3 (f.coeff i) = 0 :=
    McCoy.coeff_vanish_twisted (coord 0 3) (coord 3 3) (coord 0 3) P (fun _ => True)
      (fun u s hu _ => by
        obtain ⟨hu1, hu2⟩ := hu
        rw [eq_mk_coord u, eq_mk_coord s, mk_mul_mk] at *
        simp only [coord_mk_00, coord_mk_33, coord_mk_03] at hu1 hu2 ⊢
        rw [hu1]; ring)
      hfP (fun _ => trivial) hfg hje
  have fd : ∀ i, coord 1 3 (f.coeff i) = 0 :=
    McCoy.coeff_vanish_twisted (coord 1 3) (coord 3 3) (coord 1 3) P (fun _ => True)
      (fun u s hu _ => by
        obtain ⟨hu1, hu2⟩ := hu
        rw [eq_mk_coord u, eq_mk_coord s, mk_mul_mk] at *
        simp only [coord_mk_00, coord_mk_33, coord_mk_13] at hu1 hu2 ⊢
        rw [hu1]; ring)
      hfP (fun _ => trivial) hfg hje
  apply hf
  ext i
  rw [coeff_zero, eq_mk_coord (f.coeff i), fa i, fb i, fc i, fd i, fe i, mk_zero]

open R_41 Polynomial in
/-- **`PROP_000156` (McCoy) fails on the right for `RING_000041`.** -/
@[dart_ring_property]
theorem not_P_156_right_R_41 : ¬ P_156.right R_41 := by
  set e : R_41 := mk 1 0 0 0 0
  set u : R_41 := mk 0 0 1 0 0
  have he : e * e = e := by simp [e, mk_mul_mk]
  have heu : e * u = u := by simp [e, u, mk_mul_mk]
  have hue : u * e = 0 := by simp [e, u, mk_mul_mk]
  have huu : u * u = 0 := by simp [u, mk_mul_mk]
  have hu0 : u ≠ 0 := fun h => by simpa using (mk_injective (h.trans mk_zero.symm)).2.2.1
  have hE1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have hu1 : u * (1 - e) = u := by rw [mul_sub, mul_one, hue, sub_zero]
  set f : R_41[X] := C e + C u * X with hf
  set g : R_41[X] := C (1 - e) - C u * X with hg
  have hf0 : f ≠ 0 := fun h => hu0 (by simpa [f, coeff_one] using congrArg (fun q => q.coeff 1) h)
  have hg0 : g ≠ 0 := fun h => hu0 (by simpa [g, coeff_one] using congrArg (fun q => q.coeff 1) h)
  have hfg : f * g = 0 := by
    have hX : ∀ a : R_41, X * C a = C a * X := fun a => X_mul_C a
    have hXu : X * (C u * X) = C u * (X * X) := by rw [← mul_assoc, hX, mul_assoc]
    calc f * g = C (e * (1 - e)) + C (u * (1 - e) - e * u) * X - C (u * u) * X * X := by
          simp only [f, g, add_mul, mul_sub, C_mul, C_sub, sub_mul, mul_assoc, hX, hXu]
          abel
      _ = 0 := by rw [hE1, hu1, heu, huu, sub_self]; simp
  refine McCoy.not_right_of_no_right_annihilator hf0 hg0 hfg fun r hr => ?_
  have h0 := hr 0
  have h1 := hr 1
  simp only [f, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
    coeff_C_succ, coeff_X_one, mul_one, zero_add] at h0 h1
  obtain ⟨a, b, c, d, e', rfl⟩ := exists_mk r
  simp only [e, u, mk_mul_mk, mk_eq_zero_iff'] at h0 h1
  obtain ⟨h01, h02, h03, h04, -⟩ := h0
  obtain ⟨-, -, h13, -, -⟩ := h1
  rw [mk_eq_zero_iff']
  refine ⟨by simpa using h01, by simpa using h02, by simpa using h03, by simpa using h04,
    by simpa using h13⟩

end

end DartLean
