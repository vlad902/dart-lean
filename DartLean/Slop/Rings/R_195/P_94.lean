module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_195.Basics

@[expose] public section

namespace DartLean

/-! # `PROP_000094` ("Ore ring") for `RING_000195`, Small's Noetherian non-Ore ring

DART records this cell as **mixed**: `has_on_left = false`, `has_on_right = true`.  Both facts are
proved here by *completely explicit* eight-parameter computation with `e195`, without appeal to
Goldie's theorem (`R_195` is not semiprime — its prime radical `J_195` is nonzero, see
`R_195_jacobson_eq` (the prime radical equals `J(R_195)`) — so the semiprime-Goldie route of `DartLean/Slop/ChainConditions/Goldie.lean` does not
apply here at all).

### The regularity criterion

The key computation (`R_195.castA_eq_one_of_isRegular` etc., and the converse
`R_195.isRegular_of_castA_eq_one`) shows: `e195 a b c d u v w z` is a two-sided non-zero-divisor of
`R_195` whenever `(a : ZMod 2) = 1`, `w ≠ 0`, `u = 1` and `z = 1` — for *any* `b, c, d, v` — and
conversely every non-zero-divisor has `(a : ZMod 2) = 1`, `w ≠ 0`, `u = 1`, `z = 1`.  Note this is
strictly stronger than "`a` and `w` are both nonzero in `ℤ`" (the naive guess from
`R_195 ⧸ J_195 ≅ ℤ × 𝔽₂ × ℤ × 𝔽₂`): e.g. `e195 2 0 0 0 1 0 1 1` is a genuine zero divisor (its
`(0,1)`-entry `1` kills it on the right: their product is `0`) even though `2 ≠ 0`.  The reason is
structural: only `a`'s reduction mod `2` (not `w`'s) ever interacts with the off-diagonal
`𝔽₂`-entries `b, d` in the multiplication rule `e195_mul` — the `(1,1)`- and `(2,2)`-blocks are
"linked" to the rest of the ring through `a` only, never through `w`.

### Left: not Ore (`not_P_94_left_R_195`)

Take `r = e195 0 0 1 0 0 0 0 0` (a bare `ℤ`-entry at the `(0,2)` slot) and the regular
`s = e195 1 0 0 0 1 0 2 1` (`a = 1` odd, `w = 2` *even*).  For any regular `t`,
`t * r = e195 0 0 ta 0 0 0 0 0` where `ta` is `t`'s own `a`-parameter, forced to have
`(ta : ZMod 2) = 1` by regularity.  But `y * s` always has `(0,2)`-entry `2 * (πa y)` for
**every** `y : R_195` — reading off `e195_mul`.  So the Ore equation
`oreDenom r s * r = oreNum r s * s` forces `ta = 2 * nc` for some integer `nc`, i.e.
`(ta : ZMod 2) = 0`, contradicting `(ta : ZMod 2) = 1`.

### Right: Ore (`P_94_right_R_195`)

Unfolding `P_94.right` through `MulOpposite`, the goal becomes the classical **right** Ore
condition on `R_195` itself: for every `ρ : R_195` and regular `σ`, find a regular `τ` and a
`μ : R_195` with `ρ * τ = σ * μ`.  Write `σ = e195 sa sb sc sd 1 sv sw 1`
(`(sa : ZMod 2) = 1`, `sw ≠ 0`, forced by the regularity criterion) and
`ρ = e195 pa pb pc pd pu pv pw pz`.  Then

`τ := e195 sa 0 0 0 1 0 (sw * sa) 1`

is regular (`(sa : ZMod 2) = 1` is inherited, `sw * sa ≠ 0` as a product of nonzero integers), and

`μ := e195 pa (pb - sb*pu) (pc*sw - sc*pw) (pd - sb*(pv - sv*pz) - sd*pz) pu (pv - sv*pz) (pw*sa) pz`

satisfies `ρ * τ = σ * μ` on the nose — an identity checked component-by-component by `e195_mul`
and `ring`, no case split or number theory needed.  The trick making this work despite the
left-hand obstruction: multiplying `τ`'s `w`-slot by `σ`'s own `sa` clears the exact divisibility
condition that would otherwise appear (`sa` copies of `sa` make any `mod sa` congruence trivial),
which is precisely the freedom the **left** Ore condition does *not* have (there the multiplier is
forced onto the left of the *fixed* element `r`, with no such clearing trick available) — the
chirality DART records. -/

namespace R_195

/-! ### The regularity criterion for `nonZeroDivisors R_195` -/

/-- `ZMod 2` has characteristic `2`. -/
theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

/-- **Sufficiency, clean case**: `(a : ZMod 2) = 1` and `w ≠ 0` alone make the "diagonal" element
(all off-diagonal entries `0`) a two-sided non-zero-divisor. This is the only case the two proofs
below actually need. -/
theorem isRegular_of_castA_eq_one {a w : ℤ} (ha : (a : ZMod 2) = 1) (hw : w ≠ 0) :
    e195 a 0 0 0 1 0 w 1 ∈ nonZeroDivisors R_195 := by
  have hane : a ≠ 0 := by rintro rfl; simp at ha
  refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, ha, e195_eq_zero_iff] at hy
    obtain ⟨hA, hB, hC, hD, hU, hV, hW, hZ⟩ := hy
    simp only [one_mul, zero_mul, add_zero] at hA hB hC hD hU hV hW hZ
    have ha' : a' = 0 := (mul_eq_zero.mp hA).resolve_left hane
    have hc' : c' = 0 := (mul_eq_zero.mp hC).resolve_left hane
    have hw' : w' = 0 := (mul_eq_zero.mp hW).resolve_left hw
    exact e195_eq_zero_iff.mpr ⟨ha', hB, hc', hD, hU, hV, hw', hZ⟩
  · obtain ⟨a', b', c', d', u', v', w', z', rfl⟩ := e195_surjective y
    rw [e195_mul, e195_eq_zero_iff] at hy
    obtain ⟨hA, hB, hC, hD, hU, hV, hW, hZ⟩ := hy
    simp only [mul_one, mul_zero, zero_add] at hA hB hC hD hU hV hW hZ
    have ha' : a' = 0 := (mul_eq_zero.mp hA).resolve_right hane
    have hc' : c' = 0 := (mul_eq_zero.mp hC).resolve_right hw
    have hw' : w' = 0 := (mul_eq_zero.mp hW).resolve_right hw
    exact e195_eq_zero_iff.mpr ⟨ha', hB, hc', hD, hU, hV, hw', hZ⟩

/-- **Necessity, step 1**: a regular element has `(a : ZMod 2) = 1`.  Otherwise
`e195 0 1 0 0 0 0 0 0 ≠ 0` is killed on the right. -/
theorem castA_eq_one_of_isRegular {a c w : ℤ} {b d u v z : ZMod 2}
    (hx : e195 a b c d u v w z ∈ nonZeroDivisors R_195) : (a : ZMod 2) = 1 := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (a : ZMod 2) with ha0 | ha1
  · exfalso
    have hL := (mem_nonZeroDivisors_iff.mp hx).1
    have hz : e195 a b c d u v w z * e195 0 1 0 0 0 0 0 0 = 0 := by
      rw [e195_mul]
      exact e195_eq_zero_iff.mpr ⟨by ring, by rw [ha0]; ring, by ring, by ring, by ring, by ring,
        by ring, by ring⟩
    have h0 := hL _ hz
    rw [e195_eq_zero_iff] at h0
    exact one_ne_zero h0.2.1
  · exact ha1

/-- **Necessity, step 2**: a regular element has `w ≠ 0`.  Otherwise `e195 0 0 1 0 0 0 0 0 ≠ 0`
kills it on the left. -/
theorem w_ne_zero_of_isRegular {a c w : ℤ} {b d u v z : ZMod 2}
    (hx : e195 a b c d u v w z ∈ nonZeroDivisors R_195) : w ≠ 0 := by
  intro hw0
  have hR := (mem_nonZeroDivisors_iff.mp hx).2
  have hz : e195 0 0 1 0 0 0 0 0 * e195 a b c d u v w z = 0 := by
    rw [e195_mul]
    exact e195_eq_zero_iff.mpr ⟨by ring, by ring, by rw [hw0]; ring, by ring, by ring, by ring,
      by rw [hw0]; ring, by ring⟩
  have h0 := hR _ hz
  rw [e195_eq_zero_iff] at h0
  exact one_ne_zero h0.2.2.1

/-- **Necessity, step 3**: given `(a : ZMod 2) = 1`, a regular element has `u = 1`.  Otherwise
`e195 0 b 0 0 1 0 0 0 ≠ 0` (its own `b`-entry) is killed on the right. -/
theorem u_eq_one_of_isRegular {a c w : ℤ} {b d u v z : ZMod 2}
    (hx : e195 a b c d u v w z ∈ nonZeroDivisors R_195) (ha : (a : ZMod 2) = 1) : u = 1 := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases u with hu0 | hu1
  · exfalso
    have hL := (mem_nonZeroDivisors_iff.mp hx).1
    have hz : e195 a b c d u v w z * e195 0 b 0 0 1 0 0 0 = 0 := by
      rw [e195_mul]
      refine e195_eq_zero_iff.mpr ⟨by ring, ?_, by ring, by ring, by rw [hu0]; ring, by ring,
        by ring, by ring⟩
      rw [ha]; linear_combination b * zmod2_two_eq_zero
    have h0 := hL _ hz
    rw [e195_eq_zero_iff] at h0
    exact one_ne_zero h0.2.2.2.2.1
  · exact hu1

/-- **Necessity, step 4**: given `(a : ZMod 2) = 1`, `u = 1`, a regular element has `z = 1`.
Otherwise `e195 0 0 0 (b*v+d) 0 v 0 1 ≠ 0` is killed on the right. -/
theorem z_eq_one_of_isRegular {a c w : ℤ} {b d u v z : ZMod 2}
    (hx : e195 a b c d u v w z ∈ nonZeroDivisors R_195) (ha : (a : ZMod 2) = 1) (hu : u = 1) :
    z = 1 := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases z with hz0 | hz1
  · exfalso
    have hL := (mem_nonZeroDivisors_iff.mp hx).1
    have hzero : e195 a b c d u v w z * e195 0 0 0 (b * v + d) 0 v 0 1 = 0 := by
      rw [e195_mul]
      refine e195_eq_zero_iff.mpr ⟨by ring, by ring, by ring, ?_, by ring, ?_, by ring, ?_⟩
      · rw [ha]; linear_combination (b * v + d) * zmod2_two_eq_zero
      · rw [hu]; linear_combination v * zmod2_two_eq_zero
      · rw [hz0]; ring
    have h0 := hL _ hzero
    rw [e195_eq_zero_iff] at h0
    exact one_ne_zero h0.2.2.2.2.2.2.2
  · exact hz1

/-! ### Transporting `nonZeroDivisors` through `MulOpposite` -/

theorem op_mem_nonZeroDivisors {x : R_195} (hx : x ∈ nonZeroDivisors R_195) :
    MulOpposite.op x ∈ nonZeroDivisors R_195ᵐᵒᵖ := by
  obtain ⟨hL, hR⟩ := mem_nonZeroDivisors_iff.mp hx
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h : y.unop * x = 0 := by
      have := congrArg MulOpposite.unop hy
      simpa using this
    exact MulOpposite.unop_injective (by simpa using hR _ h)
  · have h : x * y.unop = 0 := by
      have := congrArg MulOpposite.unop hy
      simpa using this
    exact MulOpposite.unop_injective (by simpa using hL _ h)

theorem unop_mem_nonZeroDivisors {x : R_195ᵐᵒᵖ} (hx : x ∈ nonZeroDivisors R_195ᵐᵒᵖ) :
    x.unop ∈ nonZeroDivisors R_195 := by
  obtain ⟨hL, hR⟩ := mem_nonZeroDivisors_iff.mp hx
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h : MulOpposite.op y * x = 0 := by
      apply MulOpposite.unop_injective; simpa using hy
    exact congrArg MulOpposite.unop (hR _ h)
  · have h : x * MulOpposite.op y = 0 := by
      apply MulOpposite.unop_injective; simpa using hy
    exact congrArg MulOpposite.unop (hL _ h)

/-! ### The explicit right-Ore construction -/

/-- **The right Ore condition for `R_195`, in closed form.** For every `ρ` and regular `σ`, the
explicit `τ` and `μ` described in the module docstring satisfy `ρ * τ = σ * μ`, with `τ`
regular. -/
theorem exists_right_ore (ρ : R_195) {σ : R_195} (hσ : σ ∈ nonZeroDivisors R_195) :
    ∃ τ ∈ nonZeroDivisors R_195, ∃ μ : R_195, ρ * τ = σ * μ := by
  obtain ⟨sa, sb, sc, sd, su, sv, sw, sz, hsdec⟩ := e195_surjective σ
  subst hsdec
  have hsa : (sa : ZMod 2) = 1 := castA_eq_one_of_isRegular hσ
  have hsw : sw ≠ 0 := w_ne_zero_of_isRegular hσ
  have hsu : su = 1 := u_eq_one_of_isRegular hσ hsa
  have hsz : sz = 1 := z_eq_one_of_isRegular hσ hsa hsu
  obtain ⟨pa, pb, pc, pd, pu, pv, pw, pz, hpdec⟩ := e195_surjective ρ
  have hsane : sa ≠ 0 := by rintro rfl; simp at hsa
  refine ⟨e195 sa 0 0 0 1 0 (sw * sa) 1, isRegular_of_castA_eq_one hsa (mul_ne_zero hsw hsane),
    e195 pa (pb - sb * pu) (pc * sw - sc * pw) (pd - sb * (pv - sv * pz) - sd * pz) pu
      (pv - sv * pz) (pw * sa) pz, ?_⟩
  subst hpdec
  rw [hsu, hsz, e195_mul, e195_mul, hsa]
  refine e195_inj_iff_basics.mpr ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The `τ` witness of `exists_right_ore`, packaged as a function. -/
noncomputable def rightOreTau (ρ σ : R_195) (hσ : σ ∈ nonZeroDivisors R_195) : R_195 :=
  (exists_right_ore ρ hσ).choose

theorem rightOreTau_mem (ρ σ : R_195) (hσ : σ ∈ nonZeroDivisors R_195) :
    rightOreTau ρ σ hσ ∈ nonZeroDivisors R_195 := (exists_right_ore ρ hσ).choose_spec.1

/-- The `μ` witness of `exists_right_ore`, packaged as a function. -/
noncomputable def rightOreMu (ρ σ : R_195) (hσ : σ ∈ nonZeroDivisors R_195) : R_195 :=
  (exists_right_ore ρ hσ).choose_spec.2.choose

theorem rightOre_eq (ρ σ : R_195) (hσ : σ ∈ nonZeroDivisors R_195) :
    ρ * rightOreTau ρ σ hσ = σ * rightOreMu ρ σ hσ :=
  (exists_right_ore ρ hσ).choose_spec.2.choose_spec

end R_195

open R_195

/-- **`PROP_000094` ("Ore ring") fails for `RING_000195` on the left.**

`r = e195 0 0 1 0 0 0 0 0` and the regular `s = e195 1 0 0 0 1 0 2 1` witness the failure: any
common left multiple `t * r = y * s` (`t` regular) forces `t`'s odd `a`-parameter to equal `2`
times an integer — impossible. -/
@[dart_ring_property]
theorem not_P_94_left_R_195 : ¬ P_94.left R_195 := by
  rintro ⟨inst⟩
  have hs : e195 1 0 0 0 1 0 2 1 ∈ nonZeroDivisors R_195 :=
    isRegular_of_castA_eq_one (by decide) (by norm_num)
  have he := inst.ore_eq (e195 0 0 1 0 0 0 0 0) ⟨e195 1 0 0 0 1 0 2 1, hs⟩
  obtain ⟨ta, tb, tc, td, tu, tv, tw, tz, htdec⟩ :=
    e195_surjective (inst.oreDenom (e195 0 0 1 0 0 0 0 0) ⟨e195 1 0 0 0 1 0 2 1, hs⟩ : R_195)
  obtain ⟨na, nb, nc, nd, nu, nv, nw, nz, hndec⟩ :=
    e195_surjective (inst.oreNum (e195 0 0 1 0 0 0 0 0) ⟨e195 1 0 0 0 1 0 2 1, hs⟩)
  have htreg : e195 ta tb tc td tu tv tw tz ∈ nonZeroDivisors R_195 := by
    rw [← htdec]
    exact (inst.oreDenom (e195 0 0 1 0 0 0 0 0) ⟨e195 1 0 0 0 1 0 2 1, hs⟩).property
  have hta : (ta : ZMod 2) = 1 := castA_eq_one_of_isRegular htreg
  rw [htdec, hndec, e195_mul, e195_mul] at he
  have hcC := congrArg sc he
  simp only [sc_e195] at hcC
  have hta2 : ta = nc * 2 := by linear_combination hcC
  have hcontra : (ta : ZMod 2) = 0 := by
    rw [hta2]; push_cast; rw [zmod2_two_eq_zero, mul_zero]
  rw [hta] at hcontra
  exact one_ne_zero hcontra

/-- **`PROP_000094` ("Ore ring") holds for `RING_000195` on the right.**

Unfolded through `MulOpposite`, this is exactly `R_195.exists_right_ore`, wrapped into an
`OreLocalization.OreSet (nonZeroDivisors R_195ᵐᵒᵖ)` instance. -/
@[dart_ring_property]
theorem P_94_right_R_195 : P_94.right R_195 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · -- `ore_right_cancel`: regular elements two-sided cancel, so `1` always works.
    rintro r₁ r₂ s hrs
    refine ⟨1, ?_⟩
    have hr : (s : R_195ᵐᵒᵖ).unop * r₁.unop = (s : R_195ᵐᵒᵖ).unop * r₂.unop := by
      have := congrArg MulOpposite.unop hrs
      simpa using this
    have hsreg := unop_mem_nonZeroDivisors s.property
    have h0 : (s : R_195ᵐᵒᵖ).unop * (r₁.unop - r₂.unop) = 0 := by rw [mul_sub, hr, sub_self]
    have heq : r₁.unop = r₂.unop := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hsreg).1 _ h0)
    rw [MulOpposite.unop_injective heq]
  · exact fun r s => MulOpposite.op (rightOreMu r.unop (s : R_195ᵐᵒᵖ).unop (unop_mem_nonZeroDivisors s.property))
  · exact fun r s => ⟨MulOpposite.op (rightOreTau r.unop (s : R_195ᵐᵒᵖ).unop (unop_mem_nonZeroDivisors s.property)),
      op_mem_nonZeroDivisors (rightOreTau_mem r.unop (s : R_195ᵐᵒᵖ).unop (unop_mem_nonZeroDivisors s.property))⟩
  · rintro r s
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul]
    exact rightOre_eq r.unop (s : R_195ᵐᵒᵖ).unop (unop_mem_nonZeroDivisors s.property)

end DartLean
