module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_46.Properties

@[expose] public section

namespace DartLean

open Polynomial

/-- `RING_000046` is not left McCoy (`PROP_000156`): with `e = E₁₁`, `u = E₁₂`,
`f = e + u t`, `g = (1 - e) - u t` we have `f g = 0`, but `r g = 0` forces `r = 0`. -/
@[dart_ring_property]
theorem not_P_156_left_R_46 : ¬ P_156.left R_46 := by
  set e : R_46 := R_46.mk 1 0 0 with he
  set u : R_46 := R_46.mk 0 0 1 with hu
  have hone : (1 : R_46) - e = R_46.mk 0 1 0 := by
    rw [sub_eq_iff_eq_add, ← R_46.mk_one, he, R_46.mk_add_mk]; simp
  have h1e : e * (1 - e) = 0 := by
    rw [hone, he, R_46.mk_mul_mk]; simp [R_46.mk_zero]
  have h2e : e * u = u := by rw [he, hu, R_46.mk_mul_mk]; simp
  have h3e : u * (1 - e) = u := by rw [hone, hu, R_46.mk_mul_mk]; simp
  have h4e : u * u = 0 := by rw [hu, R_46.mk_mul_mk]; simp [R_46.mk_zero]
  intro h
  set f : Polynomial R_46 := Polynomial.C e + Polynomial.monomial 1 u with hfdef
  set g : Polynomial R_46 := Polynomial.C (1 - e) + Polynomial.monomial 1 (-u) with hgdef
  have hune : u ≠ 0 := fun hc => by
    have := (R_46_mk_ne_zero (a := 0) (b := 0) (n := 1)) (by simp)
    exact this hc
  have hene : e ≠ 0 := fun hc => by
    have := (R_46_mk_ne_zero (a := 1) (b := 0) (n := 0)) (by simp)
    exact this hc
  have hgne : (1 : R_46) - e ≠ 0 := fun hc => by
    rw [hone] at hc
    have := (R_46_mk_ne_zero (a := 0) (b := 1) (n := 0)) (by simp)
    exact this hc
  have hfne : f ≠ 0 := by
    intro hc
    apply hene
    have h0 : f.coeff 0 = (0 : Polynomial R_46).coeff 0 := by rw [hc]
    rwa [hfdef, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (by norm_num), add_zero, Polynomial.coeff_zero] at h0
  have hgne' : g ≠ 0 := by
    intro hc
    apply hgne
    have h0 : g.coeff 0 = (0 : Polynomial R_46).coeff 0 := by rw [hc]
    rwa [hgdef, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (by norm_num), add_zero, Polynomial.coeff_zero] at h0
  have hfg : f * g = 0 := by
    have hb : e * (-u) = -u := by rw [mul_neg, h2e]
    have hd : u * (-u) = (0 : R_46) := by rw [mul_neg, h4e, neg_zero]
    rw [hfdef, hgdef, add_mul, mul_add, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial,
      Polynomial.monomial_mul_C, Polynomial.monomial_mul_monomial, h1e, hb, h3e, hd, Polynomial.C_0,
      map_zero, zero_add, add_zero, ← map_add, neg_add_cancel, map_zero]
  obtain ⟨r, hr0, hreq⟩ := h f g hfne hgne' hfg
  apply hr0
  have hc0 : (Polynomial.C r * g).coeff 0 = r * (1 - e) := by
    rw [hgdef, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by norm_num), add_zero]
  have hc1 : (Polynomial.C r * g).coeff 1 = r * (-u) := by
    rw [hgdef, mul_add, ← Polynomial.C_mul, Polynomial.C_mul_monomial, Polynomial.coeff_add,
      Polynomial.coeff_C, ite_eq_right (by norm_num), Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl,
      zero_add]
  have hr1 : r * (1 - e) = 0 := by rw [← hc0, hreq]; rfl
  have hr2 : r * u = 0 := by
    have hrneg : r * (-u) = 0 := by rw [← hc1, hreq]; rfl
    rwa [mul_neg, neg_eq_zero] at hrneg
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk r
  rw [hone, R_46.mk_mul_mk] at hr1
  rw [hu, R_46.mk_mul_mk] at hr2
  simp only [mul_zero, zero_add, mul_one, map_zero, map_one, add_zero] at hr1 hr2
  have h1 := R_46.mk_eq_mk_iff.mp (hr1.trans R_46.mk_zero.symm)
  have h2 := R_46.mk_eq_mk_iff.mp (hr2.trans R_46.mk_zero.symm)
  rw [h1.2.1, h1.2.2, h2.2.2]
  exact R_46.mk_zero


namespace R_46

open MulOpposite

/-- The `(1,1)`-entry of `R_46` as a ring hom out of `R_46ᵐᵒᵖ` (the target is commutative). -/
noncomputable def pA : R_46ᵐᵒᵖ →+* ZMod 2 :=
  ((RingHom.fst (ZMod 2) R_69).comp (TrivSqZeroExt.fstRingHom _ _)).fromOpposite
    fun _ _ => Commute.all _ _

/-- The `(2,2)`-entry of `R_46` as a ring hom out of `R_46ᵐᵒᵖ` (the target is commutative). -/
noncomputable def pB : R_46ᵐᵒᵖ →+* R_69 :=
  ((RingHom.snd (ZMod 2) R_69).comp (TrivSqZeroExt.fstRingHom _ _)).fromOpposite
    fun _ _ => Commute.all _ _

/-- The off-diagonal entry. -/
def nn (x : R_46) : ZMod 2 := R_46N.val (TriBimod.val x.snd)

theorem pA_op_mk (a : ZMod 2) (b : R_69) (n : ZMod 2) : pA (op (R_46.mk a b n)) = a := by
  change (R_46.mk a b n).fst.1 = a
  rw [R_46_fst_mk]

theorem pB_op_mk (a : ZMod 2) (b : R_69) (n : ZMod 2) : pB (op (R_46.mk a b n)) = b := by
  change (R_46.mk a b n).fst.2 = b
  rw [R_46_fst_mk]

theorem nn_mk (a : ZMod 2) (b : R_69) (n : ZMod 2) : nn (R_46.mk a b n) = n := by
  simp [nn, R_46.mk]

theorem nn_add (x y : R_46) : nn (x + y) = nn x + nn y := by
  rfl

/-- The off-diagonal entry as an additive hom. -/
def nnHom : R_46 →+ ZMod 2 where
  toFun := nn
  map_zero' := rfl
  map_add' := nn_add

theorem nn_mul (x y : R_46) : nn (x * y) = x.fst.1 * nn y + nn x * R_46residue y.fst.2 := by
  obtain ⟨a, b, n, rfl⟩ := R_46_exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_46_exists_mk y
  rw [R_46.mk_mul_mk, nn_mk, nn_mk, nn_mk, R_46_fst_mk, R_46_fst_mk]

theorem eq_op_mk (x : R_46ᵐᵒᵖ) : x = op (R_46.mk (pA x) (pB x) (nn (unop x))) := by
  obtain ⟨a, b, n, h⟩ := R_46_exists_mk (unop x)
  rw [← op_unop x, h, pA_op_mk, pB_op_mk, unop_op, nn_mk]

end R_46

open R_46 MulOpposite Polynomial in
/-- **`RING_000046` is right McCoy (`PROP_000156`).** Read in `R_46`: if `G(x) F(x) = 0` with
`F ≠ 0`, then some `r ≠ 0` has `G r = 0`. If the `(1,1)`-entries of `G` all vanish, `r = E₁₁`
works; if the `(2,2)`-entries all vanish, `r = 2E₂₂` works (the off-diagonal is killed by
`res 2 = 0`). Otherwise `F₂[x]` and `ℤ_(2)[x]` being domains force the diagonal entries of `F` to
vanish, and then the off-diagonal entries of `GF` are `G_A F_N`, forcing `F_N = 0`. -/
@[dart_ring_property]
theorem P_156_right_R_46 : P_156.right R_46 := by
  intro f g hf hg hfg
  have hA : f.map pA * g.map pA = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have hB : f.map pB * g.map pB = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  by_cases hgA : g.map pA = 0
  · refine ⟨op (R_46.mk 1 0 0), fun h => R_46_mk_ne_zero (a := 1) (b := 0) (n := 0) (by simp)
      (op_eq_zero_iff _ |>.mp h), ?_⟩
    ext k
    rw [coeff_C_mul, coeff_zero]
    have hk : pA (g.coeff k) = 0 := by rw [← coeff_map, hgA, coeff_zero]
    rw [eq_op_mk (g.coeff k), hk, ← op_mul, R_46.mk_mul_mk]
    simp [DartLean.R_46.mk_zero]
  by_cases hgB : g.map pB = 0
  · refine ⟨op (R_46.mk 0 2 0), fun h => R_46_mk_ne_zero (a := 0) (b := 2) (n := 0)
      (by simp [R_69_two_ne_zero]) (op_eq_zero_iff _ |>.mp h), ?_⟩
    ext k
    rw [coeff_C_mul, coeff_zero]
    have hk : pB (g.coeff k) = 0 := by rw [← coeff_map, hgB, coeff_zero]
    rw [eq_op_mk (g.coeff k), hk, ← op_mul, R_46.mk_mul_mk]
    have h2 : R_46residue 2 = 0 := by rw [map_ofNat]; decide
    simp [DartLean.R_46.mk_zero, h2]
  exfalso
  have hfA : f.map pA = 0 := (mul_eq_zero.mp hA).resolve_right hgA
  have hfB : f.map pB = 0 := (mul_eq_zero.mp hB).resolve_right hgB
  have hfA' : ∀ k, pA (f.coeff k) = 0 := fun k => by rw [← coeff_map, hfA, coeff_zero]
  have hfB' : ∀ k, pB (f.coeff k) = 0 := fun k => by rw [← coeff_map, hfB, coeff_zero]
  set FN : (ZMod 2)[X] := ∑ j ∈ f.support, monomial j (nn (unop (f.coeff j))) with hFNdef
  have hFN : ∀ k, FN.coeff k = nn (unop (f.coeff k)) := by
    intro k
    rw [hFNdef, finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [notMem_support_iff.mp hk]; rfl
  have hprod : FN * g.map pA = 0 := by
    ext k
    rw [coeff_mul, coeff_zero]
    have h0 : nnHom (unop ((f * g).coeff k)) = 0 := by rw [hfg, coeff_zero, unop_zero, map_zero]
    rw [coeff_mul, Finset.unop_sum, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hFN, coeff_map, unop_mul]
    change _ = nn _
    rw [nn_mul, mul_comm]
    have : (unop (f.coeff x.1)).fst.2 = 0 := hfB' x.1
    rw [this, map_zero, mul_zero, add_zero]
    rfl
  have hFN0 : FN = 0 := (mul_eq_zero.mp hprod).resolve_right hgA
  apply hf
  ext k
  rw [eq_op_mk (f.coeff k), hfA', hfB', ← hFN, hFN0, coeff_zero, coeff_zero, DartLean.R_46.mk_zero,
    op_zero]

end DartLean
