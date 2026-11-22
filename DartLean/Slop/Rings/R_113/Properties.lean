module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Rings.R_113.RightSocle
public import DartLean.Slop.Rings.R_113.CoordAPI
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

/-! # `R_113`: ring-property facts

Proofs of `P_m` facts about `R_113` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

namespace R_113

open Polynomial Coord

/-- `J(Coord)³ = 0`: `J = ker Q` (`coord_mem_jacobson_iff`) and `N · R₊ · R₊ = 0`. -/
theorem coord_jacobson_cube : Ring.jacobson Coord ^ 3 = ⊥ := by
  change Ring.jacobson Coord ^ (2 + 1) = ⊥
  rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
  refine le_bot_iff.mp (Submodule.mul_le.mpr fun m hm n hn => ?_)
  rw [Submodule.mem_bot]
  change m * n = 0
  have hn0 := f0_eq_zero_of_qq (qq_eq_zero_of_mem_jacobson hn)
  refine Submodule.mul_induction_on hm (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · change a * b * n = 0
    exact mul_mul_eq_zero (qq_eq_zero_of_mem_jacobson ha)
      (f0_eq_zero_of_qq (qq_eq_zero_of_mem_jacobson hb)) hn0
  · rw [add_mul, hx, hy, add_zero]

end R_113

/-- `RING_000113` has nilpotent Jacobson radical (`PROP_000021`): `J = ker(Q : R → F₂[x])` and
`J³ = 0`. -/
@[dart_ring_property]
theorem P_21_R_113 : P_21 R_113 :=
  R_113.toPred_of_coord P_21.toRingProperty ⟨3, R_113.coord_jacobson_cube⟩

end

section

namespace R_113

open Polynomial Coord

/-- In `F₂[x]`, `x + s (x² + x + 1)` is never a unit. -/
theorem not_isUnit_X_add_mul_F2 (s : Polynomial (ZMod 2)) :
    ¬ IsUnit ((X : Polynomial (ZMod 2)) + s * (X ^ 2 + X + 1)) := by
  intro hs
  have hnd := natDegree_eq_zero_of_isUnit hs
  have h1 : ((X : Polynomial (ZMod 2)) ^ 2 + X + 1) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 2) h0
    simp [coeff_one, coeff_X] at this
  have h2 : ((X : Polynomial (ZMod 2)) ^ 2 + X + 1).natDegree = 2 := by
    compute_degree!
  by_cases hs0 : s = 0
  · subst hs0
    simp at hnd
  · have h3 : (s * ((X : Polynomial (ZMod 2)) ^ 2 + X + 1)).natDegree = s.natDegree + 2 := by
      rw [natDegree_mul hs0 h1, h2]
    have h4 : (X : Polynomial (ZMod 2)).natDegree <
        (s * ((X : Polynomial (ZMod 2)) ^ 2 + X + 1)).natDegree := by
      rw [h3]; simp
    rw [natDegree_add_eq_right_of_natDegree_lt h4, h3] at hnd
    omega

theorem not_isStableRange1_coord : ¬ IsStableRange1 Coord := by
  have hx : A2hom (X + 1) * A2hom X + A2hom (X ^ 2 + X + 1) = 1 := by
    rw [← map_mul, ← map_add, ← map_one A2hom]
    congr 1
    have : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
    linear_combination (X ^ 2 + X : Polynomial (ZMod 2)) * this
  refine StableRangeRefute.not_isStableRange1_of_hom qqHom (A2hom X) (A2hom (X ^ 2 + X + 1))
    (A2hom (X + 1)) hx ?_
  intro s
  change ¬ IsUnit (qq (A2fun X) + s * qq (A2fun (X ^ 2 + X + 1)))
  rw [qq_A2fun, qq_A2fun]
  exact not_isUnit_X_add_mul_F2 s

end R_113

/-- `RING_000113` does not have stable range 1 (`PROP_000027`): it maps onto `F₂[x]` via `Q`,
where `(x, x² + x + 1)` is unimodular (`(x + 1) x + (x² + x + 1) = 1`) but `x + s (x² + x + 1)`
is never a unit (degree). -/
@[dart_ring_property]
theorem not_P_27_R_113 : ¬ P_27 R_113 := by
  intro h
  have h' : P_27 R_113.Coord := P_27.well_defined (R := R_113) (S := R_113.Coord)
    R_113.coordEquiv.toRingEquiv h
  exact R_113.not_isStableRange1_coord (p₂₇_iff_isStableRange1.mp h')

end

section

namespace R_113

open Polynomial Coord

/-- **Nielsen's Claim 6, in coordinates.**  If `u v = 0` in `Coord` then `u w v = 0` for every
`w`.

The three steps are: `f₀u = f₀v = 0` (an element with `f₀ = 1` is a left/right non-zero-divisor);
`Q u = 0` (else `v = 0`, `right_eq_zero_of_qq_ne`); and then `u w` again has `f₀ = 0` and
`Q = 0`, so all the coordinates of `(u w) v` are `f₀w` times the corresponding coordinate
of `u v = 0`. -/
theorem coord_semicomm (u v : Coord) (h : u * v = 0) (w : Coord) : u * w * v = 0 := by
  by_cases hu : u = 0
  · rw [hu, zero_mul, zero_mul]
  by_cases hv : v = 0
  · rw [hv, mul_zero]
  have hu0 : u.f0 = 0 := by
    rcases DartLean.SemiArtinianCompletion.zmod2_cases u.f0 with h' | h'
    · exact h'
    · exact absurd (right_eq_zero_of_f0_left h h') hv
  have hv0 : v.f0 = 0 := by
    rcases DartLean.SemiArtinianCompletion.zmod2_cases v.f0 with h' | h'
    · exact h'
    · exact absurd (left_eq_zero_of_f0_right h h') hu
  have hq : qq u = 0 := by
    by_contra hq
    exact hv (right_eq_zero_of_qq_ne h hu0 hv0 hq)
  have E0 : X * u.f1 * C (tau v) = 0 := by
    have hx := ez_n0 h
    rwa [hq, zero_mul, zero_add, hv0, map_zero, zero_mul, add_zero] at hx
  have E1 : u.f1 * C (r0 v) + u.g * C v.s0 = 0 := by
    have hx := ez_n1 h
    rwa [hq, zero_mul, zero_add, hv0, map_zero, zero_mul, add_zero] at hx
  have E3 : u.h * C (r0 v) + u.f2 * C v.s0 = 0 := by
    have hx := ez_n3 h
    rwa [hq, zero_mul, zero_add, hv0, map_zero, zero_mul, add_zero] at hx
  have hz0 : (u * w).f0 = 0 := by rw [mul_f0, hu0, zero_mul]
  have hzq : qq (u * w) = 0 := by rw [qq_mul, hq, zero_mul]
  have hzg : (u * w).g = C w.f0 * u.g := by rw [mul_g, hq, zero_mul, zero_add]
  have hzf1 : (u * w).f1 = C w.f0 * u.f1 := by rw [mul_f1, hq, zero_mul, zero_add]
  have hzf2 : (u * w).f2 = C w.f0 * u.f2 := by rw [mul_f2, hq, zero_mul, zero_add]
  have hzh : (u * w).h = C w.f0 * u.h := by rw [mul_h, hq, zero_mul, zero_add]
  refine eq_zero_of_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mul_f0, hz0, zero_mul]
  · rw [mul_s0, hz0, hv0, zero_mul, zero_mul, add_zero]
  · rw [mul_g, hzq, zero_mul, hv0, map_zero, zero_mul, add_zero]
  · rw [mul_f1, hzq, zero_mul, hv0, map_zero, zero_mul, add_zero]
  · rw [mul_f2, hzq, zero_mul, hv0, map_zero, zero_mul, add_zero]
  · rw [mul_h, hzq, zero_mul, hv0, map_zero, zero_mul, add_zero]
  · rw [mul_n0, hzq, zero_mul, zero_add, hv0, map_zero, zero_mul, add_zero, hzf1]
    linear_combination (C w.f0) * E0
  · rw [mul_n1, hzq, zero_mul, zero_add, hv0, map_zero, zero_mul, add_zero, hzf1, hzg]
    linear_combination (C w.f0) * E1
  · rw [mul_n3, hzq, zero_mul, zero_add, hv0, map_zero, zero_mul, add_zero, hzh, hzf2]
    linear_combination (C w.f0) * E3

end R_113

/-- **`PROP_000032` (semicommutative) is `true` for `RING_000113`** — Nielsen,
*Semi-commutativity and the McCoy condition*, Claim 6.  Transported from the coordinate
algebra `R_113.Coord` along `R_113.coordEquiv`. -/
@[dart_ring_property]
theorem P_32_R_113 : P_32 R_113 :=
  P_32.well_defined (R := R_113.Coord) (S := R_113)
    R_113.coordEquiv.symm.toRingEquiv
    (fun u v huv w => R_113.coord_semicomm u v huv w)

end

section

namespace R_113

open Polynomial Coord

/-- An idempotent of `Coord` with `f₀ = 0` is `0`: `Q e` is an idempotent of the domain `F₂[x]`
with zero constant term, hence `0`; then every remaining coordinate is killed by `e = e²`. -/
theorem coord_idem_f0_zero {e : Coord} (he : e * e = e) (h0 : e.f0 = 0) : e = 0 := by
  have hq2 : qq e * qq e = qq e := by rw [← qq_mul, he]
  have hq : qq e = 0 := by
    have : qq e * (qq e - 1) = 0 := by rw [mul_sub, hq2, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exfalso
      have h1 := qq_coeff_zero e
      have : qq e = 1 := sub_eq_zero.mp h
      rw [this, h0] at h1
      simp at h1
  have hg : e.g = 0 := by
    have := congrArg Coord.g he
    simpa [hq, h0] using this.symm
  have hf1 : e.f1 = 0 := by
    have := congrArg Coord.f1 he
    simpa [hq, h0] using this.symm
  have hf2 : e.f2 = 0 := by
    have := congrArg Coord.f2 he
    simpa [hq, h0] using this.symm
  have hh : e.h = 0 := by
    have := congrArg Coord.h he
    simpa [hq, h0] using this.symm
  have hs : e.s0 = 0 := by
    have := congrArg Coord.s0 he
    simpa [h0] using this.symm
  have hn0 : e.n0 = 0 := by
    have := congrArg Coord.n0 he
    simpa [hq, h0, hf1] using this.symm
  have hn1 : e.n1 = 0 := by
    have := congrArg Coord.n1 he
    simpa [hq, h0, hf1, hg, hs] using this.symm
  have hn3 : e.n3 = 0 := by
    have := congrArg Coord.n3 he
    simpa [hq, h0, hf2, hh, hs] using this.symm
  exact eq_zero_of_coords h0 hs hg hf1 hf2 hh hn0 hn1 hn3

theorem coord_idem_cases (e : Coord) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases e.f0 with h | h
  · exact Or.inl (coord_idem_f0_zero he h)
  · right
    have he' : IsIdempotentElem (1 - e) := he.one_sub
    have h' : (1 - e).f0 = 0 := by
      change (1 : ZMod 2) + -e.f0 = 0
      rw [h]; decide
    have := coord_idem_f0_zero he' h'
    exact (sub_eq_zero.mp this).symm

end R_113

/-- `RING_000113` has no nontrivial idempotents (`PROP_000037`, strongly connected). -/
@[dart_ring_property]
theorem P_37_R_113 : P_37 R_113 := by
  intro e he
  have h := R_113.coord_idem_cases (R_113.coordEquiv e) (he.map R_113.coordEquiv)
  rcases h with h | h
  · left; exact R_113.coordEquiv.injective (by simpa using h)
  · right; exact R_113.coordEquiv.injective (by simpa using h)

end

section

namespace R_113

open Polynomial Coord

/-- Commutators of `Coord` square to zero: a commutator `c` has `Q c = 0` and, since `r₀` and `s₀`
are symmetric in the two factors of a product, `r₀ c = s₀ c = 0`; then every coordinate of `c²`
vanishes. -/
theorem comm_sq_zero (x y : Coord) : (x * y - y * x) * (x * y - y * x) = 0 := by
  set c := x * y - y * x with hc
  have hq : qq c = 0 := by rw [hc, qq_sub, qq_mul, qq_mul, mul_comm, sub_self]
  have h0 : c.f0 = 0 := f0_eq_zero_of_qq hq
  have hr : r0 c = 0 := by
    have e1 := r0_mul x y
    have e2 := r0_mul y x
    simp only [r0] at e1 e2 ⊢
    simp only [hc, sub_eq_add_neg, add_n0, neg_n0, coeff_add, coeff_neg, e1, e2]
    ring
  have hs : c.s0 = 0 := by
    simp only [hc, sub_eq_add_neg, add_s0, neg_s0, mul_s0]
    ring
  have ht : tau c = 0 := by rw [tau, hr, hs, add_zero]
  ext : 1 <;> simp [hq, h0, hr, hs, ht]

end R_113

/-- `RING_000113` is a PI ring (`PROP_000051`): it satisfies `(x₀x₁ - x₁x₀)² = 0`. -/
@[dart_ring_property]
theorem P_51_R_113 : P_51 R_113 :=
  R_113.toPred_of_coord P_51.toRingProperty (P51.P_51_of_comm_sq_zero R_113.comm_sq_zero)

end

section

namespace R_113

open Polynomial Coord

/-- `a₁b₀`, the element with `n₁ = 1`. -/
noncomputable def e1 : Coord := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩

/-- `e₃ = a₃b₀`, the element with `n₃ = 1`. -/
noncomputable def eN3 : Coord := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩

/-- Every element is a left `F₂[a₂]`-combination of the nine elements
`1, a₀, a₁, a₂, a₃, b₀, a₁b₀, a₃b₀, b₁`. -/
theorem coord_decomp (c : Coord) :
    c = A2fun (C c.f0) * 1 + A2fun c.g * gen 0 + A2fun c.f1 * gen 1 + A2fun c.f2 * gen 2
      + A2fun c.h * gen 3 + A2fun c.n0 * gen 4 + A2fun c.n1 * DartLean.R_113.e1 + A2fun c.n3 * eN3
      + A2fun (C c.s0) * gen 5 := by
  rw [A2fun_mul_gen0, A2fun_mul_gen1, A2fun_mul_gen2, A2fun_mul_gen3, A2fun_mul_gen4, DartLean.R_113.e1, eN3,
    A2fun_mul_e1, A2fun_mul_e3, mul_one]
  ext : 1 <;> simp [gen, tau, r0, divX_C]

/-- `Coord` is left Noetherian: it is a finitely generated module over the Noetherian ring
`F₂[x]` acting by left multiplication by `p(a₂)`, and every left ideal is an `F₂[x]`-submodule. -/
theorem coord_isNoetherianRing : IsNoetherianRing Coord := by
  let _ : Module (Polynomial (ZMod 2)) Coord :=
    Module.compHom Coord (A2hom : Polynomial (ZMod 2) →+* Coord)
  have : IsScalarTower (Polynomial (ZMod 2)) Coord Coord :=
    ⟨fun p r m => mul_assoc (A2hom p) r m⟩
  set S : Set Coord := {1, gen 0, gen 1, gen 2, gen 3, gen 4, DartLean.R_113.e1, eN3, gen 5} with hS
  have hm : ∀ (p : Polynomial (ZMod 2)) (e : Coord), e ∈ S →
      A2fun p * e ∈ Submodule.span (Polynomial (ZMod 2)) S := fun p e he =>
    Submodule.smul_mem _ p (Submodule.subset_span he)
  have : Module.Finite (Polynomial (ZMod 2)) Coord := by
    refine ⟨Submodule.fg_def.mpr ⟨S, Set.toFinite _, ?_⟩⟩
    refine eq_top_iff.mpr fun c _ => ?_
    rw [coord_decomp c]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (hm _ _ ?_) (hm _ _ ?_)) (hm _ _ ?_)) (hm _ _ ?_)) (hm _ _ ?_)) (hm _ _ ?_))
        (hm _ _ ?_)) (hm _ _ ?_)) (hm _ _ ?_) <;> simp [hS]
  exact isNoetherian_of_tower (Polynomial (ZMod 2)) inferInstance

end R_113

/-- `RING_000113` is left Noetherian (`PROP_000064`). -/
@[dart_ring_property]
theorem P_64_left_R_113 : P_64.left R_113 :=
  R_113.toPred_of_coord P_64 R_113.coord_isNoetherianRing

end

section

namespace R_113

open Polynomial Coord MulOpposite

/-- `Coord` is left nonsingular: an essential `l(x)` meets `Coord · a₂` in some nonzero
`y = (… f₂ = Q v …)`, which has `f₀ y = 0` and `Q y = x Q v ≠ 0`; then `y x = 0` forces `x = 0`. -/
theorem coord_leftNonsingular : IsLeftNonsingular Coord := by
  intro x hx
  have hK : Submodule.span Coord {gen 2} ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    intro h
    have := congrArg Coord.f2 h
    simp [gen] at this
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hx _ hK)
  obtain ⟨hyx, hyK⟩ := Submodule.mem_inf.mp hy
  obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.mp hyK
  have hxy := (mem_leftAnnihilator.mp hyx) x (Set.mem_singleton x)
  have hy' : v • gen 2 = (⟨0, 0, 0, 0, qq v, 0, 0, 0, 0⟩ : Coord) := by
    rw [smul_eq_mul, mul_gen2]
  rw [hy'] at hxy hy0
  have hqv : qq v ≠ 0 := by
    intro h
    apply hy0
    rw [h]
    rfl
  have hq : qq (⟨0, 0, 0, 0, qq v, 0, 0, 0, 0⟩ : Coord) ≠ 0 := by
    change C 0 + X * (0 + qq v) ≠ 0
    rw [map_zero, zero_add, zero_add]
    exact mul_ne_zero X_ne_zero hqv
  rcases DartLean.SemiArtinianCompletion.zmod2_cases x.f0 with h | h
  · exact right_eq_zero_of_qq_ne hxy rfl h hq
  · exact absurd (left_eq_zero_of_f0_right hxy h) hy0

theorem e1_mul (v : Coord) : e1 * v = v.f0 • e1 := by
  ext : 1 <;> simp [e1, qq, tau, r0, smul_eq_C_mul]

/-- `Coord` is not right nonsingular: `a₁b₀ · v = f₀(v) a₁b₀`, so the right annihilator of
`a₁b₀` is the augmentation ideal, which is essential as a right ideal. -/
theorem not_coord_op_nonsingular : ¬ IsLeftNonsingular Coordᵐᵒᵖ := by
  intro h
  have hne : op e1 ≠ 0 := by
    intro h'
    have := congrArg (fun Y => (unop Y).n1) h'
    simp [e1] at this
  apply hne
  apply h
  have hmem : ∀ Z : Coordᵐᵒᵖ, (unop Z).f0 = 0 → Z ∈ leftAnnihilator {op e1} := by
    intro Z hZ
    refine mem_leftAnnihilator.mpr fun x hx => ?_
    rw [Set.mem_singleton_iff.mp hx]
    apply unop_injective
    simp [e1_mul, hZ]
  intro K hK
  obtain ⟨Y, hYK, hY0⟩ := (Submodule.ne_bot_iff _).mp hK
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (unop Y).f0 with h0 | h0
  · exact (Submodule.ne_bot_iff _).mpr ⟨Y, Submodule.mem_inf.mpr ⟨hmem Y h0, hYK⟩, hY0⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨op (gen 2) * Y, Submodule.mem_inf.mpr
      ⟨hmem _ ?_, K.smul_mem (op (gen 2)) hYK⟩, ?_⟩
    · rw [unop_mul, unop_op, mul_gen2]
    · intro h'
      have := congrArg (fun Y => (unop Y).f2) h'
      simp only [unop_mul, unop_op, mul_gen2, unop_zero, zero_f2] at this
      exact qq_ne_zero_of_f0 h0 this

end R_113

/-- `RING_000113` is left nonsingular (`PROP_000073`). -/
@[dart_ring_property]
theorem P_73_left_R_113 : P_73.left R_113 :=
  R_113.toPred_of_coord P_73 R_113.coord_leftNonsingular

/-- `RING_000113` is not right nonsingular (`PROP_000073`): `a₁b₀` has essential right
annihilator. -/
@[dart_ring_property]
theorem not_P_73_right_R_113 : ¬ P_73.right R_113 := fun h =>
  R_113.not_coord_op_nonsingular (R_113.coord_of_right P_73 h)

end

section

namespace R_113

open Polynomial Coord MulOpposite

/-- For `Q y = 0`, right multiplication by `v` only sees `f₀ v`, `r₀ v`, `s₀ v`. -/
theorem mul_eq_of_qq_eq_zero {y : Coord} (hy : qq y = 0) (v : Coord) :
    y * v = v.f0 • y + r0 v • (y * gen 4) + v.s0 • (y * gen 5) := by
  have hy0 := f0_eq_zero_of_qq hy
  have h12 : y.f1 = y.f2 := by
    have h := hy
    rw [qq, hy0, map_zero, zero_add] at h
    exact padd ((mul_eq_zero.mp h).resolve_left X_ne_zero)
  rw [mul_gen4, mul_gen5]
  ext : 1 <;> simp [hy, hy0, h12, tau, smul_eq_C_mul] <;> ring

theorem mem_principal_iff {I : Ideal Coordᵐᵒᵖ} [I.IsPrincipal] {Y : Coordᵐᵒᵖ} :
    Y ∈ I ↔ ∃ v : Coord, unop Y = unop (Submodule.IsPrincipal.generator I) * v := by
  have hspan := Submodule.IsPrincipal.span_singleton_generator I
  constructor
  · intro h
    rw [← hspan] at h
    obtain ⟨R, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨unop R, by rw [smul_eq_mul, unop_mul]⟩
  · rintro ⟨v, hv⟩
    have : Y = op v • Submodule.IsPrincipal.generator I := by
      apply unop_injective; rw [hv, smul_eq_mul, unop_mul, unop_op]
    rw [this]
    exact I.smul_mem _ (Submodule.IsPrincipal.generator_mem I)

/-- A principal right ideal `yR` with `Q y = 0` has at most `8` elements. -/
theorem principal_small {I : Ideal Coordᵐᵒᵖ} [I.IsPrincipal]
    (hq : qq (unop (Submodule.IsPrincipal.generator I)) = 0) :
    (I : Set Coordᵐᵒᵖ).Finite ∧ (I : Set Coordᵐᵒᵖ).ncard ≤ 8 := by
  classical
  set y := unop (Submodule.IsPrincipal.generator I)
  let φ : ZMod 2 × ZMod 2 × ZMod 2 → Coordᵐᵒᵖ := fun t =>
    op (t.1 • y + t.2.1 • (y * gen 4) + t.2.2 • (y * gen 5))
  have hsub : (I : Set Coordᵐᵒᵖ) ⊆ ↑(Finset.univ.image φ) := by
    intro Y hY
    obtain ⟨v, hv⟩ := mem_principal_iff.mp hY
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨(v.f0, r0 v, v.s0), ?_⟩
    apply unop_injective
    simp only [φ, unop_op, hv]
    exact (mul_eq_of_qq_eq_zero hq v).symm
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc (I : Set Coordᵐᵒᵖ).ncard ≤ (↑(Finset.univ.image φ) : Set Coordᵐᵒᵖ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image φ).card := Set.ncard_coe_finset _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = 8 := by simp [Finset.card_univ, ZMod.card]

/-- The measure: principal right ideals `xR` with `Q x ≠ 0` are ranked by `deg Q x`, those with
`Q x = 0` (which are finite) sit above them, ranked by `8 - #(xR)`. -/
noncomputable def accMeasure (I : {I : Ideal Coordᵐᵒᵖ // I.IsPrincipal}) : ℕ ×ₗ ℕ :=
  haveI := I.property
  if qq (unop (Submodule.IsPrincipal.generator I.val)) = 0 then
    toLex (1, 8 - (I.val : Set Coordᵐᵒᵖ).ncard)
  else toLex (0, (qq (unop (Submodule.IsPrincipal.generator I.val))).natDegree)

theorem accMeasure_lt {I J : {I : Ideal Coordᵐᵒᵖ // I.IsPrincipal}} (h : I < J) :
    accMeasure J < accMeasure I := by
  have := I.property
  have := J.property
  have hIJ : I.val < J.val := h
  set x := unop (Submodule.IsPrincipal.generator I.val) with hx
  set y := unop (Submodule.IsPrincipal.generator J.val) with hy
  obtain ⟨r, hr⟩ := mem_principal_iff.mp (hIJ.le (Submodule.IsPrincipal.generator_mem I.val))
  rw [← hx, ← hy] at hr
  have hqx : qq x = qq y * qq r := by rw [hr, qq_mul]
  unfold accMeasure
  by_cases hqy : qq y = 0
  · have hqx0 : qq x = 0 := by rw [hqx, hqy, zero_mul]
    simp only [← hx, ← hy, hqy, hqx0, ↓reduceIte, Prod.Lex.toLex_lt_toLex]
    right
    refine ⟨trivial, ?_⟩
    obtain ⟨hJfin, hJ8⟩ := principal_small (I := J.val) hqy
    have hlt : (I.val : Set Coordᵐᵒᵖ).ncard < (J.val : Set Coordᵐᵒᵖ).ncard :=
      Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hIJ) hJfin
    omega
  · simp only [← hx, ← hy, hqy, ↓reduceIte]
    by_cases hqx0 : qq x = 0
    · simp only [hqx0, ↓reduceIte, Prod.Lex.toLex_lt_toLex]
      left; exact Nat.zero_lt_one
    · simp only [hqx0, ↓reduceIte, Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨trivial, ?_⟩
      have hqr : qq r ≠ 0 := fun h0 => hqx0 (by rw [hqx, h0, mul_zero])
      rw [hqx, natDegree_mul hqy hqr]
      by_contra hle
      have hdeg : (qq r).natDegree = 0 := by omega
      -- `Q r` is a nonzero constant, hence `1`, so `r` is a unit and `J ≤ I`.
      obtain ⟨c, hc⟩ : ∃ c, qq r = C c := ⟨_, eq_C_of_natDegree_eq_zero hdeg⟩
      have hc1 : c = 1 := by
        rcases DartLean.SemiArtinianCompletion.zmod2_cases c with h0 | h1
        · exact absurd (by rw [hc, h0, map_zero]) hqr
        · exact h1
      rw [hc1, map_one] at hc
      obtain ⟨u, hu⟩ := isUnit_of_qq_eq_one hc
      have hyx : y = x * ↑u⁻¹ := by rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]
      apply (lt_irrefl _ (hIJ.trans_le ?_))
      rw [← Submodule.IsPrincipal.span_singleton_generator J.val, Submodule.span_le,
        Set.singleton_subset_iff]
      exact mem_principal_iff.mpr ⟨↑u⁻¹, by rw [← hx, ← hy]; exact hyx⟩

theorem coord_op_accp : WellFoundedGT {I : Ideal Coordᵐᵒᵖ // I.IsPrincipal} :=
  Subrelation.wf (fun {J I} (h : I < J) => accMeasure_lt h)
    (InvImage.wf accMeasure wellFounded_lt)

end R_113

/-- `RING_000113` has ACC on principal right ideals (`PROP_000088`). -/
@[dart_ring_property]
theorem P_88_right_R_113 : P_88.right R_113 :=
  R_113.right_of_coord P_88 R_113.coord_op_accp

end

section

namespace R_113

open Polynomial Coord MulOpposite

/-- Right division by an element `s` with `f₀ s = 1`: the unique `v` with `v * s = w`, given
`Q v = P` (solvable whenever `Q w = P · Q s`, `divR_mul`). -/
noncomputable def divR (w s : Coord) (P : Polynomial (ZMod 2)) : Coord :=
  ⟨w.f0, w.s0 - w.f0 * s.s0, w.g - P * s.g, w.f1 - P * s.f1, w.f2 - P * s.f2, w.h - P * s.h,
   w.n0 - P * s.n0 - X * (w.f1 - P * s.f1) * C (tau s),
   w.n1 - P * s.n1 - (w.f1 - P * s.f1) * C (r0 s) - (w.g - P * s.g) * C s.s0,
   w.n3 - P * s.n3 - (w.h - P * s.h) * C (r0 s) - (w.f2 - P * s.f2) * C s.s0⟩

theorem divR_mul {w s : Coord} {P : Polynomial (ZMod 2)} (hs : s.f0 = 1)
    (hw : qq w = P * qq s) : divR w s P * s = w := by
  have hq : qq (divR w s P) = P := by
    simp only [qq, divR, hs, map_one] at hw ⊢
    linear_combination hw
  ext : 1 <;>
    simp only [mul_f0, mul_s0, mul_g, mul_f1, mul_f2, mul_h, mul_n0, mul_n1, mul_n3, hq] <;>
    simp only [divR, hs, map_one, one_mul, mul_one] <;> ring

/-- The left Ore condition for the regular elements of `Coord` (those with `f₀ = 1`): given `r`
and regular `s`, `Q(s)(a₂) · r = v · s` with `v = divR (Q(s)(a₂) r) s (Q r)`. -/
@[instance_reducible]
noncomputable def coordOreSet : OreLocalization.OreSet (nonZeroDivisors Coord) where
  ore_right_cancel r₁ r₂ s h := ⟨1, by
    have hs := (_root_.mem_nonZeroDivisors_iff.mp s.property).2
    have : r₁ - r₂ = 0 := hs _ (by rw [sub_mul, h, sub_self])
    rw [sub_eq_zero.mp this]⟩
  oreNum r s := divR (A2fun (qq s) * r) s (qq r)
  oreDenom r s := ⟨A2fun (qq s), coord_mem_nonZeroDivisors_iff.mpr (by
      rw [A2fun_f0, qq_coeff_zero]; exact coord_mem_nonZeroDivisors_iff.mp s.property)⟩
  ore_eq r s := (divR_mul (coord_mem_nonZeroDivisors_iff.mp s.property)
      (by rw [qq_mul, qq_A2fun, mul_comm])).symm

theorem op_mem_nonZeroDivisors {x : Coord} (h : x.f0 = 1) :
    op x ∈ nonZeroDivisors Coordᵐᵒᵖ := by
  refine _root_.mem_nonZeroDivisors_iff.mpr ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · have : unop Y * x = 0 := by simpa using congrArg unop hY
    rw [← op_unop Y, left_eq_zero_of_f0_right this h, op_zero]
  · have : x * unop Y = 0 := by simpa using congrArg unop hY
    rw [← op_unop Y, right_eq_zero_of_f0_left this h, op_zero]

/-- No right Ore condition: `b₀ t = (1 + a₁) v` with `t` regular would give `(1 + a₁) v = b₀`,
whose `n₁`- and `n₀`-coordinates force `r₀ v = 0` (evaluate at `1`) and `r₀ v = 1` (constant
term). -/
theorem not_oreSet_op : ¬ Nonempty (OreLocalization.OreSet (nonZeroDivisors Coordᵐᵒᵖ)) := by
  rintro ⟨inst⟩
  have hs : op (1 + gen 1) ∈ nonZeroDivisors Coordᵐᵒᵖ :=
    op_mem_nonZeroDivisors (by simp [gen])
  have he := inst.ore_eq (op (gen 4)) ⟨_, hs⟩
  set D := inst.oreDenom (op (gen 4)) ⟨_, hs⟩
  set n := inst.oreNum (op (gen 4)) ⟨_, hs⟩
  have he' : gen 4 * unop (D : Coordᵐᵒᵖ) = (1 + gen 1) * unop n := by
    simpa using congrArg unop he
  have hD : (unop (D : Coordᵐᵒᵖ)).f0 = 1 := by
    rcases DartLean.SemiArtinianCompletion.zmod2_cases (unop (D : Coordᵐᵒᵖ)).f0 with h | h
    · exfalso
      have := (_root_.mem_nonZeroDivisors_iff.mp D.property).1 (op (gen 4)) (by
        apply unop_injective
        simp [gen4_mul_eq, h])
      exact gen4_ne_zero (op_injective this)
    · exact h
  rw [gen4_mul_eq, hD, one_smul] at he'
  set v := unop n
  have E1 : (1 + X) * v.n1 + C (r0 v) = 0 := by
    have h1 := congrArg Coord.n1 he'
    simp only [mul_n1, add_f1, add_g, add_n1, one_f1, one_g, one_n1] at h1
    simp only [qq_add, qq_one] at h1
    have hq1 : qq (gen 1) = X := by simp [gen, qq]
    rw [hq1] at h1
    simp only [gen] at h1
    simpa using h1.symm
  have E0 : (1 + X) * v.n0 + X * C (tau v) = 1 := by
    have h0 := congrArg Coord.n0 he'
    simp only [mul_n0, add_f1, add_n0, one_f1, one_n0] at h0
    simp only [qq_add, qq_one] at h0
    have hq1 : qq (gen 1) = X := by simp [gen, qq]
    rw [hq1] at h0
    simp only [gen] at h0
    simpa using h0.symm
  have a1 := congrArg (Polynomial.eval 1) E1
  have a0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) E0
  simp only [eval_add, eval_mul, eval_one, eval_X, eval_C, eval_zero] at a1
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h11, zero_mul, zero_add] at a1
  simp only [coeff_add, mul_coeff_zero, AddMonoidAlgebra.coeff_one_zero, coeff_X_zero, zero_mul, add_zero,
    one_mul] at a0
  rw [← r0, a1] at a0
  exact zero_ne_one a0

end R_113

/-- `RING_000113` is a left Ore ring (`PROP_000094`). -/
@[dart_ring_property]
theorem P_94_left_R_113 : P_94.left R_113 :=
  R_113.toPred_of_coord P_94 ⟨R_113.coordOreSet⟩

/-- `RING_000113` is not a right Ore ring (`PROP_000094`). -/
@[dart_ring_property]
theorem not_P_94_right_R_113 : ¬ P_94.right R_113 := fun h =>
  R_113.not_oreSet_op (R_113.coord_of_right P_94 h)

end

section

open R_113 Coord MulOpposite

/-- `RING_000113` is left quasi-duo (`PROP_000096`): commutators lie in `ker Q = J`, so `R/J` is
commutative. -/
@[dart_ring_property]
theorem P_96_left_R_113 : P_96.left R_113 :=
  toPred_of_coord P_96 (DartLean.P_96_of_commutator_mem_jacobson fun x y =>
    mem_jacobson_of_qq (by rw [qq_sub, qq_mul, qq_mul, mul_comm, sub_self]))

/-- `RING_000113` is right quasi-duo (`PROP_000096`): the same argument in `Coordᵐᵒᵖ`, using
`J(Rᵐᵒᵖ) = J(R)ᵒᵖ`. -/
@[dart_ring_property]
theorem P_96_right_R_113 : P_96.right R_113 :=
  right_of_coord P_96 (DartLean.P_96_of_commutator_mem_jacobson fun x y =>
    TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr (mem_jacobson_of_qq (by
      rw [unop_sub, unop_mul, unop_mul, qq_sub, qq_mul, qq_mul, mul_comm, sub_self])))

end

section

namespace R_113

open Polynomial Coord MulOpposite

theorem coord_op_essential_socle : IsEssential (Ring.socle Coordᵐᵒᵖ) := by
  intro K hK
  obtain ⟨Y, hYK, hY0⟩ := (Submodule.ne_bot_iff _).mp hK
  have key : ∃ Z ∈ K, IsW (unop Z) ∧ Z ≠ 0 := by
    by_cases hW : IsW (unop Y)
    · exact ⟨Y, hYK, hW, hY0⟩
    · exact exists_W_of_not K hYK hW
  obtain ⟨Z, hZK, hZW, hZ0⟩ := key
  refine (Submodule.ne_bot_iff _).mpr ⟨Z, Submodule.mem_inf.mpr ⟨?_, hZK⟩, hZ0⟩
  have hz : unop Z ≠ 0 := fun h => hZ0 (by rw [← op_unop Z, h, op_zero])
  simpa using mem_socle_op hZW hz

end R_113

/-- `RING_000113` has essential right socle (`PROP_000101`): every nonzero right ideal meets
`W'`, which lies in the right socle. -/
@[dart_ring_property]
theorem P_101_right_R_113 : P_101.right R_113 :=
  R_113.right_of_coord P_101 R_113.coord_op_essential_socle

end

section

namespace R_113

open Polynomial

instance countable_polyF2 : Countable (Polynomial (ZMod 2)) :=
  Function.Injective.countable (f := fun p : Polynomial (ZMod 2) => (p : AddMonoidAlgebra (ZMod 2) ℕ))
    Function.injective_id

instance countable_coord : Countable Coord := by
  let f : Coord → ZMod 2 × ZMod 2 × Polynomial (ZMod 2) × Polynomial (ZMod 2) ×
      Polynomial (ZMod 2) × Polynomial (ZMod 2) × Polynomial (ZMod 2) × Polynomial (ZMod 2) ×
      Polynomial (ZMod 2) := fun u => (u.f0, u.s0, u.g, u.f1, u.f2, u.h, u.n0, u.n1, u.n3)
  have hf : Function.Injective f := by
    intro u v h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact Coord.ext h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact hf.countable

end R_113

/-- `RING_000113` is countable (`PROP_000149`): it is isomorphic to its coordinate algebra
`Coord`, whose underlying set injects into `F₂² × F₂[x]⁷`. -/
@[dart_ring_property]
theorem P_149_R_113 : P_149 R_113 :=
  Countable.of_equiv _ R_113.coordEquiv.toEquiv.symm

end

section

namespace R_113

open Polynomial Coord MulOpposite

theorem qq_eq_one_of_mul_eq_one {r s : Coord} (h : qq r * qq s = 1) : qq r = 1 := by
  obtain ⟨c, hc, hcr⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h)
  rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
  · exact absurd hc not_isUnit_zero
  · rw [← hcr, map_one]

/-- Left UGP in coordinates: from `a = r b`, `b = s a` and `a ≠ 0`, the element `z = 1 - r s`
kills `a` on the left, which (by the zero-divisor analysis of `Coord`) forces `Q z = 0`, so
`Q r = 1` and `r` is a unit. -/
theorem coord_ugp_left : P_157.toPred Coord := by
  intro a b hab
  have ha : a ∈ {x : Coord | ∃ r, x = r * a} := ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : Coord | ∃ r, x = r * b} := ⟨1, (one_mul b).symm⟩
  rw [hab] at ha
  rw [← hab] at hb
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  by_cases ha0 : a = 0
  · exact ⟨1, isUnit_one, by rw [one_mul, hs, ha0, mul_zero]⟩
  have hz : (1 - r * s) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hs, ← hr, sub_self]
  have hq : qq (1 - r * s) = 0 := by
    by_contra hq
    rcases DartLean.SemiArtinianCompletion.zmod2_cases (1 - r * s).f0 with h0 | h0
    · rcases DartLean.SemiArtinianCompletion.zmod2_cases a.f0 with h1 | h1
      · exact ha0 (right_eq_zero_of_qq_ne hz h0 h1 hq)
      · exact hq (by rw [left_eq_zero_of_f0_right hz h1, qq_zero])
    · exact ha0 (right_eq_zero_of_f0_left hz h0)
  have hrs : qq r * qq s = 1 := by
    rw [qq_sub, qq_one, qq_mul, sub_eq_zero] at hq
    exact hq.symm
  exact ⟨r, isUnit_of_qq_eq_one (qq_eq_one_of_mul_eq_one hrs), hr⟩

/-- Right UGP in coordinates: `a = b r`, `b = a s`. -/
theorem coord_ugp_right_core {a b r s : Coord} (hr : a = b * r) (hs : b = a * s) :
    ∃ u : Coord, IsUnit u ∧ a = b * u := by
  by_cases ha0 : a = 0
  · exact ⟨1, isUnit_one, by rw [mul_one, hs, ha0, zero_mul]⟩
  have hz : a * (1 - s * r) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hs, ← hr, sub_self]
  have hz0 : (1 - s * r).f0 = 0 := by
    rcases DartLean.SemiArtinianCompletion.zmod2_cases (1 - s * r).f0 with h | h
    · exact h
    · exact absurd (left_eq_zero_of_f0_right hz h) ha0
  have hr0 : r.f0 = 1 := by
    have e : (1 - s * r).f0 = 1 - s.f0 * r.f0 := by simp [sub_eq_add_neg]
    rcases DartLean.SemiArtinianCompletion.zmod2_cases r.f0 with h | h
    · rw [e, h, mul_zero, sub_zero] at hz0
      exact absurd hz0 one_ne_zero
    · exact h
  by_cases hb : qq b = 0
  · have hb0 := f0_eq_zero_of_qq hb
    refine ⟨⟨1, r.s0, 0, 0, 0, 0, C (r0 r), 0, 0⟩, isUnit_of_qq_eq_one (by simp [qq]), ?_⟩
    rw [hr]
    ext : 1 <;> simp [hb, hb0, hr0, tau, r0]
  · have hzz : 1 - s * r = 0 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases a.f0 with h | h
      · have hqa : qq a ≠ 0 := by
          intro hqa
          exact hb (by rw [hs, qq_mul, hqa, zero_mul])
        exact right_eq_zero_of_qq_ne hz h hz0 hqa
      · exact right_eq_zero_of_f0_left hz h
    have hsr : qq r * qq s = 1 := by
      have := congrArg qq hzz
      rw [qq_sub, qq_one, qq_mul, qq_zero, sub_eq_zero] at this
      rw [mul_comm]; exact this.symm
    exact ⟨r, isUnit_of_qq_eq_one (qq_eq_one_of_mul_eq_one hsr), hr⟩

theorem coord_ugp_right : P_157.toPred Coordᵐᵒᵖ := by
  intro A B hab
  have ha : A ∈ {x : Coordᵐᵒᵖ | ∃ r, x = r * A} := ⟨1, (one_mul A).symm⟩
  have hb : B ∈ {x : Coordᵐᵒᵖ | ∃ r, x = r * B} := ⟨1, (one_mul B).symm⟩
  rw [hab] at ha
  rw [← hab] at hb
  obtain ⟨R, hR⟩ := ha
  obtain ⟨S, hS⟩ := hb
  obtain ⟨u, hu, h⟩ := coord_ugp_right_core (a := unop A) (b := unop B) (r := unop R)
    (s := unop S) (by rw [hR, unop_mul]) (by rw [hS, unop_mul])
  exact ⟨op u, hu.op, by apply unop_injective; rw [unop_mul, unop_op, h]⟩

end R_113

/-- `RING_000113` is a left UGP ring (`PROP_000157`). -/
@[dart_ring_property]
theorem P_157_left_R_113 : P_157.left R_113 :=
  R_113.toPred_of_coord P_157 R_113.coord_ugp_left

/-- `RING_000113` is a right UGP ring (`PROP_000157`). -/
@[dart_ring_property]
theorem P_157_right_R_113 : P_157.right R_113 :=
  R_113.right_of_coord P_157 R_113.coord_ugp_right

end

section

namespace R_113

open Polynomial Coord

/-- The two-sided ideal `W_k` of `Coord`: the elements whose only nonzero coordinates are
`n₀, n₁, n₃`, all divisible by `x^k` (`k ≥ 1`). -/
def WPred (k : ℕ) (u : Coord) : Prop :=
  u.f0 = 0 ∧ u.s0 = 0 ∧ u.g = 0 ∧ u.f1 = 0 ∧ u.f2 = 0 ∧ u.h = 0 ∧
    (X : Polynomial (ZMod 2)) ^ k ∣ u.n0 ∧ (X : Polynomial (ZMod 2)) ^ k ∣ u.n1 ∧
    (X : Polynomial (ZMod 2)) ^ k ∣ u.n3

theorem WPred_r0 {k : ℕ} (hk : 1 ≤ k) {u : Coord} (hu : WPred k u) : r0 u = 0 := by
  have h : (X : Polynomial (ZMod 2)) ∣ u.n0 :=
    (dvd_pow_self X (by omega : k ≠ 0)).trans hu.2.2.2.2.2.2.1
  exact X_dvd_iff.mp h

theorem WPred_qq {k : ℕ} {u : Coord} (hu : WPred k u) : qq u = 0 := by
  obtain ⟨h0, -, -, h1, h2, -⟩ := hu
  simp [qq, h0, h1, h2]

theorem WPred_mul_right {k : ℕ} (hk : 1 ≤ k) {u : Coord} (hu : WPred k u) (v : Coord) :
    WPred k (u * v) := by
  have hq := WPred_qq hu
  have hr := WPred_r0 hk hu
  obtain ⟨h0, hs, hg, h1, h2, hh, d0, d1, d3⟩ := hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp [h0, hs]
  · simp [hq, hg]
  · simp [hq, h1]
  · simp [hq, h2]
  · simp [hq, hh]
  · simp only [mul_n0, hq, h1, zero_mul, zero_add, mul_zero]
    exact dvd_mul_of_dvd_right d0 _
  · simp only [mul_n1, hq, h1, hg, zero_mul, zero_add, add_zero]
    exact dvd_mul_of_dvd_right d1 _
  · simp only [mul_n3, hq, hh, h2, zero_mul, zero_add, add_zero]
    exact dvd_mul_of_dvd_right d3 _

theorem WPred_mul_left {k : ℕ} (hk : 1 ≤ k) {u : Coord} (hu : WPred k u) (v : Coord) :
    WPred k (v * u) := by
  have hr := WPred_r0 hk hu
  obtain ⟨h0, hs, hg, h1, h2, hh, d0, d1, d3⟩ := hu
  have ht : tau u = 0 := by simp [tau, hr, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp [h0, hs]
  · simp [h0, hg]
  · simp [h0, h1]
  · simp [h0, h2]
  · simp [h0, hh]
  · simp only [mul_n0, ht, h0, map_zero, mul_zero, zero_mul, add_zero]
    exact dvd_mul_of_dvd_right d0 _
  · simp only [mul_n1, hr, hs, h0, map_zero, mul_zero, zero_mul, add_zero]
    exact dvd_mul_of_dvd_right d1 _
  · simp only [mul_n3, hr, hs, h0, map_zero, mul_zero, zero_mul, add_zero]
    exact dvd_mul_of_dvd_right d3 _

/-- The two-sided ideal `W_k`, `k ≥ 1`. -/
noncomputable def Wideal (k : ℕ) (hk : 1 ≤ k) : TwoSidedIdeal Coord :=
  TwoSidedIdeal.mk' {u | WPred k u}
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, dvd_zero _, dvd_zero _, dvd_zero _⟩
    (by
      rintro a b ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
      exact ⟨by simp [a0, b0], by simp [a1, b1], by simp [a2, b2], by simp [a3, b3],
        by simp [a4, b4], by simp [a5, b5], dvd_add a6 b6, dvd_add a7 b7, dvd_add a8 b8⟩)
    (by
      rintro a ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
      exact ⟨by simp [a0], by simp [a1], by simp [a2], by simp [a3], by simp [a4], by simp [a5],
        (dvd_neg).mpr a6, (dvd_neg).mpr a7, (dvd_neg).mpr a8⟩)
    (fun {x y} hy => WPred_mul_left hk hy x)
    (fun {x y} hx => WPred_mul_right hk hx y)

theorem mem_Wideal {k : ℕ} (hk : 1 ≤ k) {u : Coord} : u ∈ Wideal k hk ↔ WPred k u := by
  unfold Wideal
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem Wideal_ne_bot {k : ℕ} (hk : 1 ≤ k) : Wideal k hk ≠ ⊥ := by
  intro h
  have hm : (⟨0, 0, 0, 0, 0, 0, 0, X ^ k, 0⟩ : Coord) ∈ Wideal k hk :=
    (mem_Wideal hk).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, dvd_zero _, dvd_rfl, dvd_zero _⟩
  rw [h, TwoSidedIdeal.mem_bot] at hm
  have := congrArg Coord.n1 hm
  simp at this

theorem not_subdirIrr_coord : ¬ P_178 Coord := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (by
      apply le_antisymm _ bot_le
      intro z hz
      rw [TwoSidedIdeal.mem_bot]; exact hcon z hz)
  have hW : ∀ k (hk : 1 ≤ k), WPred k x := fun k hk =>
    (mem_Wideal hk).mp (hmin _ (Wideal_ne_bot hk) hxI)
  set k := x.n0.natDegree + x.n1.natDegree + x.n3.natDegree + 1 with hkdef
  have hk : 1 ≤ k := by omega
  obtain ⟨h0, hs, hg, h1, h2, hh, d0, d1, d3⟩ := hW k hk
  have hlt : ∀ p : Polynomial (ZMod 2), p.natDegree < k → (X : Polynomial (ZMod 2)) ^ k ∣ p →
      p = 0 := fun p hp hd =>
    eq_zero_of_dvd_of_natDegree_lt hd (by simpa using hp)
  exact hx0 (eq_zero_of_coords h0 hs hg h1 h2 hh (hlt _ (by omega) d0) (hlt _ (by omega) d1)
    (hlt _ (by omega) d3))

end R_113

/-- `RING_000113` is not subdirectly irreducible (`PROP_000178`): for each `k ≥ 1` the set `W_k`
of elements supported on the `n`-coordinates, divisible by `x^k`, is a nonzero two-sided ideal,
and `⋂ W_k = 0`. -/
@[dart_ring_property]
theorem not_P_178_R_113 : ¬ P_178 R_113 := by
  intro h
  exact R_113.not_subdirIrr_coord
    (P_178.well_defined (R := R_113) (S := R_113.Coord) R_113.coordEquiv.toRingEquiv h)

end

end DartLean
