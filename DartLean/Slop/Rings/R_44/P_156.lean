module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_44.Subsets
public import Mathlib.RingTheory.Polynomial.Opposites

@[expose] public section

namespace DartLean

open Module (End)
open Polynomial

/-! # `RING_000044` is left and right McCoy (`PROP_000156`)

Write `sc : R_44 →+* ℚ` for the scalar part (`R/J ≅ ℚ`).  If a polynomial `p ∈ R[x]` has a
coefficient outside `J`, then `p = p̄ + h` with `p̄ = sc(p)` a nonzero *central* scalar polynomial
and `h ∈ J[x]` **nilpotent** (its coefficients live in a common block `Layer N 1`, and
`Layer N a · Layer N b ⊆ Layer N (a+b)`, `Layer N (N+1) = 0`).  The geometric-sum identity for the
commuting pair `p̄, -h` gives `p̄ᴹ = p S = S p`, so `q p = 0` or `p q = 0` forces
`q p̄ᴹ = 0`, hence `q = 0` (leading coefficients; `R` is torsion-free over `ℚ`).

Hence in `f g = 0` with `f, g ≠ 0` both factors lie in `J[x]`; a finite subset of `J` is killed on
the left by `E_{N,N+1}` (`N` beyond all its nonzero columns) and on the right by `E₀₁`. -/

namespace R_44.P156

open R_44

/-- The scalar part `x₀₀`. -/
noncomputable def sc (r : R_44) : ℚ := ((r : End ℚ V_44) (ev44 0)) 0

theorem coord_eq_zero {v : V_44} {N m : ℕ} (hv : v ∈ Vlt N) (h : N ≤ m) : v m = 0 := by
  by_contra hm
  have := (Finsupp.mem_supported ℚ v).mp hv (Finsupp.mem_support_iff.mpr hm)
  change m < N at this
  omega

theorem eq_smul_ev_zero {v : V_44} (hv : v ∈ Vlt 1) : v = v 0 • ev44 0 := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ev44]
  · rw [coord_eq_zero hv hk, Finsupp.smul_apply, ev44, Finsupp.single_apply,
      ite_eq_right (Nat.ne_of_lt hk), smul_zero]

theorem apply_ev_zero (r : R_44) : (r : End ℚ V_44) (ev44 0) = sc r • ev44 0 :=
  eq_smul_ev_zero (map_Vlt_le_of_mem r 1 ⟨_, ev_mem_Vlt (by omega), rfl⟩)

/-- The scalar part, as a ring homomorphism `R_44 →+* ℚ`. -/
noncomputable def scHom : R_44 →+* ℚ where
  toFun := sc
  map_one' := by simp [sc, ev44]
  map_mul' r s := by
    change ((r : End ℚ V_44) ((s : End ℚ V_44) (ev44 0))) 0 = sc r * sc s
    rw [apply_ev_zero s, map_smul, apply_ev_zero r]
    simp [ev44, mul_comm]
  map_zero' := rfl
  map_add' _ _ := rfl

theorem scHom_apply (r : R_44) : scHom r = sc r := rfl

theorem sc_algebraMap (q : ℚ) : sc (algebraMap ℚ R_44 q) = q := by
  have := eq_ratCast (scHom.comp (algebraMap ℚ R_44)) q
  rw [RingHom.comp_apply, Rat.cast_id] at this
  exact this

theorem mem_J_of_sc_eq_zero {x : R_44} (h : sc x = 0) : x ∈ J := by
  obtain ⟨c, s, hs, hx⟩ := exists_repr x
  have h0 := hs.1 0
  rw [Vlt_zero, Submodule.mem_bot] at h0
  have hsc : sc x = c := by
    change ((x : End ℚ V_44) (ev44 0)) 0 = c
    rw [hx, LinearMap.add_apply, h0, add_zero]
    simp [ev44]
  exact (mem_J_iff_coeff_eq_zero hs hx).mpr (hsc ▸ h)

/-- A column bound for an element of `S` (junk `0` otherwise). -/
noncomputable def bound (x : R_44) : ℕ :=
  haveI := Classical.propDecidable ((x : End ℚ V_44) ∈ S_44)
  if h : (x : End ℚ V_44) ∈ S_44 then Classical.choose h.2 else 0

theorem bound_spec {x : R_44} (hx : x ∈ J) :
    ∀ j, bound x ≤ j → (x : End ℚ V_44) (ev44 j) = 0 := by
  have hx' : (x : End ℚ V_44) ∈ S_44 := hx
  have hb : bound x = Classical.choose hx'.2 := by rw [bound, dite_eq_left hx']
  rw [hb]
  exact Classical.choose_spec hx'.2

/-- A common column bound for the coefficients of a polynomial. -/
noncomputable def polyBound (h : R_44[X]) : ℕ := h.support.sup fun k => bound (h.coeff k)

theorem coeff_kills {h : R_44[X]} (hJ : ∀ k, h.coeff k ∈ J) (k j : ℕ) (hj : polyBound h ≤ j) :
    (h.coeff k : End ℚ V_44) (ev44 j) = 0 := by
  by_cases hk : k ∈ h.support
  · exact bound_spec (hJ k) j ((Finset.le_sup (f := fun k => bound (h.coeff k)) hk).trans hj)
  · rw [notMem_support_iff.mp hk]
    rfl

theorem layer_zero (N m : ℕ) : (0 : R_44) ∈ Layer N m :=
  ⟨fun _ => by rintro _ ⟨v, -, rfl⟩; exact Submodule.zero_mem _, fun _ _ => rfl⟩

theorem layer_add {N m : ℕ} {a b : R_44} (ha : a ∈ Layer N m) (hb : b ∈ Layer N m) :
    a + b ∈ Layer N m := by
  refine ⟨fun k => ?_, fun j hj => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change (a : End ℚ V_44) v + (b : End ℚ V_44) v ∈ _
    exact Submodule.add_mem _ (ha.1 k ⟨v, hv, rfl⟩) (hb.1 k ⟨v, hv, rfl⟩)
  · change (a : End ℚ V_44) (ev44 j) + (b : End ℚ V_44) (ev44 j) = 0
    rw [ha.2 j hj, hb.2 j hj, add_zero]

theorem coeff_pow_mem {h : R_44[X]} (hJ : ∀ k, h.coeff k ∈ J) :
    ∀ m t, (h ^ (m + 1)).coeff t ∈ Layer (polyBound h) (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro t
    rw [zero_add, pow_one]
    exact ⟨fun k => map_Vlt_le_pred (hJ t).1 k, coeff_kills hJ t⟩
  | succ m ih =>
    intro t
    rw [pow_succ, coeff_mul]
    refine Finset.sum_induction _ (· ∈ Layer (polyBound h) (m + 1 + 1))
      (fun _ _ => layer_add) (layer_zero _ _) fun x _ => ?_
    have := layer_mul (polyBound h) (m + 1) 1 _ (ih x.1) 1 _
      ⟨fun k => map_Vlt_le_pred (hJ x.2).1 k, coeff_kills hJ x.2⟩
    rwa [mul_one] at this

theorem pow_eq_zero_of_coeff_mem {h : R_44[X]} (hJ : ∀ k, h.coeff k ∈ J) :
    h ^ (polyBound h + 1) = 0 :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun t => by
    rw [coeff_zero]
    exact layer_eq_zero (polyBound h) (by omega) (coeff_pow_mem hJ _ t)

/-- **A polynomial with a coefficient outside `J` is a two-sided non-zero-divisor.** -/
theorem eq_zero_of_exists_coeff_notMem (p q : R_44[X]) (hp : ∃ k, p.coeff k ∉ J) :
    (q * p = 0 → q = 0) ∧ (p * q = 0 → q = 0) := by
  set P : ℚ[X] := p.map scHom
  have hP : P ≠ 0 := by
    obtain ⟨k, hk⟩ := hp
    intro h0
    apply hk
    apply mem_J_of_sc_eq_zero
    have := congrArg (fun r : ℚ[X] => r.coeff k) h0
    simp only [P, coeff_map, coeff_zero] at this
    exact this
  set pb : R_44[X] := P.map (algebraMap ℚ R_44)
  have central : ∀ (Q : ℚ[X]) (r : R_44[X]), Commute (Q.map (algebraMap ℚ R_44)) r :=
    fun Q r => @Algebra.commutes ℚ[X] R_44[X] _ _ (Polynomial.algebra ℚ R_44) Q r
  set h := p - pb
  have hJ : ∀ k, h.coeff k ∈ J := by
    intro k
    apply mem_J_of_sc_eq_zero
    rw [coeff_sub, ← scHom_apply, map_sub]
    simp [pb, P, coeff_map, scHom_apply]
  obtain ⟨M, hM⟩ : IsNilpotent (-h) :=
    (show IsNilpotent h from ⟨_, pow_eq_zero_of_coeff_mem hJ⟩).neg
  have hcomm : Commute pb (-h) := central P (-h)
  have hsub : pb - -h = p := by simp [h]
  have e1 := hcomm.mul_geom_sum₂ M
  rw [hsub, hM, sub_zero] at e1
  have e2 := hcomm.geom_sum₂_mul M
  rw [hsub, hM, sub_zero] at e2
  have hpbM : pb ^ M = (P ^ M).map (algebraMap ℚ R_44) := by rw [Polynomial.map_pow]
  have hPM : P ^ M ≠ 0 := pow_ne_zero _ hP
  have cancel : ∀ r : R_44[X], (P ^ M).map (algebraMap ℚ R_44) * r = 0 → r = 0 := by
    intro r hr
    by_contra hr0
    have hlc : ((P ^ M).map (algebraMap ℚ R_44)).leadingCoeff * r.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_map_of_injective (algebraMap ℚ R_44).injective, ← Algebra.smul_def]
      exact smul_ne_zero (leadingCoeff_ne_zero.mpr hPM) (leadingCoeff_ne_zero.mpr hr0)
    have := leadingCoeff_mul' hlc
    rw [hr, leadingCoeff_zero] at this
    exact hlc this.symm
  constructor
  · intro hqp
    apply cancel
    rw [(central (P ^ M) q).eq, ← hpbM, ← e1, ← mul_assoc, hqp, zero_mul]
  · intro hpq
    apply cancel
    rw [← hpbM, ← e2, mul_assoc, hpq, mul_zero]

end R_44.P156

open R_44 R_44.P156 in
/-- **`RING_000044` is left McCoy.** -/
@[dart_ring_property]
theorem P_156_left_R_44 : P_156.left R_44 := by
  intro f g hf _ hfg
  have hgJ : ∀ k, g.coeff k ∈ J := by
    by_contra hcon
    push Not at hcon
    exact hf ((eq_zero_of_exists_coeff_notMem g f hcon).1 hfg)
  set N := polyBound g
  refine ⟨E N (N + 1), E_ne_zero (by omega), AddMonoidAlgebra.ext <| Finsupp.ext fun k => ?_⟩
  rw [coeff_C_mul, coeff_zero]
  apply R_44_coe_injective
  apply End_ext_ev
  intro j
  change ((E N (N + 1) : R_44) : End ℚ V_44) ((g.coeff k : End ℚ V_44) (ev44 j))
    = ((0 : R_44) : End ℚ V_44) (ev44 j)
  have hr : (g.coeff k : End ℚ V_44) (ev44 j) ∈ Vlt N :=
    range_le_Vlt (hgJ k).1 (fun j' hj' => coeff_kills hgJ k j' hj') ⟨_, rfl⟩
  rw [coe_E (by omega), muMat_apply, coord_eq_zero hr (by omega), Finsupp.single_zero]
  rfl

open R_44 R_44.P156 in
/-- **`RING_000044` is right McCoy.** -/
@[dart_ring_property]
theorem P_156_right_R_44 : P_156.right R_44 := by
  intro f g hf _ hfg
  set F : R_44[X] := ((opRingEquiv R_44).symm f).unop
  set G : R_44[X] := ((opRingEquiv R_44).symm g).unop
  have hcG : ∀ k, G.coeff k = (g.coeff k).unop := by
    intro k
    have := coeff_opRingEquiv ((opRingEquiv R_44).symm g) k
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]
    rfl
  have hGF : G * F = 0 := by
    have := congrArg (fun z => ((opRingEquiv R_44).symm z).unop) hfg
    simpa [F, G] using this
  have hF0 : F ≠ 0 := by
    intro h0
    apply hf
    have h1 : (opRingEquiv R_44).symm f = 0 := MulOpposite.unop_injective h0
    simpa using congrArg (opRingEquiv R_44) h1
  have hGJ : ∀ k, G.coeff k ∈ J := by
    by_contra hcon
    push Not at hcon
    exact hF0 ((eq_zero_of_exists_coeff_notMem G F hcon).2 hGF)
  refine ⟨MulOpposite.op (E 0 1), fun h0 => E_ne_zero (by omega : 0 < 1)
    (MulOpposite.op_injective (h0.trans MulOpposite.op_zero.symm)), AddMonoidAlgebra.ext <| Finsupp.ext fun k => ?_⟩
  rw [coeff_C_mul, coeff_zero]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, ← hcG]
  apply R_44_coe_injective
  change ((G.coeff k : R_44) : End ℚ V_44) * ((E 0 1 : R_44) : End ℚ V_44) = 0
  rw [coe_E (by omega)]
  exact S_44_mul_muMat_zero_one (hGJ k)

end DartLean
