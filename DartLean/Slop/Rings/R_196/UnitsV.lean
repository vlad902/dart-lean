module

public import DartLean.Slop.FreeAlgebra.CohnUniversalRing
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-! # `R_196`, stream C, part 1: Cohn's `V_{2,2}` over `ℚ` and its units

`VZ` is Cohn's `V_{2,2}` over `ℤ` (`ℤ⟨a_{ij}, b_{ij}⟩ / (AB = BA = I₂)`), exhibited as a
`CohnPres 2 2` (`DartLean/Slop/FreeAlgebra/CohnUniversalRing.lean`), so its normal-form degree `nfdeg` is a
valuation (`CohnPres.nfdeg_mul`, Cohn, *Some remarks on the invariant basis property*, Thm 5.2).
`VQ := ℚ ⊗[ℤ] VZ` is `V_{2,2}` over `ℚ`.  Rather than redoing Cohn's normal form over `ℚ`, we
prove:

* `VZ` is `ℤ`-torsion-free (the normal form is a faithful map into a free `ℤ`-module), hence
  flat, so `VZ → VQ` is injective;
* every element of `VQ` is `(1/c) · v` with `v ∈ VZ` (clearing denominators);
* hence **every unit of `VQ` is a scalar** (`VQ.eq_algebraMap_of_isUnit`): if `u u' = 1` then
  `(c u)(d u') = cd` in `VZ`, and `nfdeg` is additive, so `c u` has degree `0`, i.e. is in `ℤ`.
-/

namespace DartLean.FreeField.R196.Units

open DartLean

/-! ## `V_{2,2}` over `ℤ` -/

/-- The defining relations `AB = I₂`, `BA = I₂` of `V_{2,2}`, entrywise. -/
inductive RelV : CohnFree 2 2 → CohnFree 2 2 → Prop
  | AB (i k : Fin 2) : RelV (∑ v : Fin 2, cohnA i v * cohnB v k) (if i = k then 1 else 0)
  | BA (v w : Fin 2) : RelV (∑ i : Fin 2, cohnB v i * cohnA i w) (if v = w then 1 else 0)

/-- Cohn's `V_{2,2}` over `ℤ`.  (A `def` with only its `Ring` instance, so that its `ℤ`-algebra
structure is `algebraInt` and base change `ℚ ⊗[ℤ] VZ` sees no instance diamond.) -/
@[implicit_reducible]
def VZ : Type := RingQuot RelV

instance : Ring VZ := inferInstanceAs (Ring (RingQuot RelV))

/-- The presentation map `ℤ⟨a, b⟩ → V_{2,2}`. -/
noncomputable def πV : CohnFree 2 2 →+* VZ := RingQuot.mkRingHom RelV

theorem rho_respects : ∀ ⦃x y : CohnFree 2 2⦄, RelV x y →
    (CohnNF.rho 2 2).toRingHom x = (CohnNF.rho 2 2).toRingHom y := by
  rintro _ _ (⟨i, k⟩ | ⟨v, w⟩)
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; rw [map_sum]; simp_rw [map_mul]
    rw [CohnNF.rho_AB (by norm_num) i k]; split_ifs <;> simp
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; rw [map_sum]; simp_rw [map_mul]
    rw [CohnNF.rho_BA (by norm_num) v w]; split_ifs <;> simp

/-- `VZ` as a presentation of `V_{2,2}`, carrying Cohn's normal form and valuation. -/
noncomputable def presV : CohnPres 2 2 VZ where
  φ := πV
  surj := RingQuot.mkRingHom_surjective RelV
  rel_AB i k := by
    have h : πV _ = πV _ := RingQuot.mkRingHom_rel (RelV.AB i k)
    simp_rw [← map_mul, ← map_sum]
    rw [h]; split_ifs <;> simp
  rel_BA v w := by
    have h : πV _ = πV _ := RingQuot.mkRingHom_rel (RelV.BA v w)
    simp_rw [← map_mul, ← map_sum]
    rw [h]; split_ifs <;> simp
  rep := RingQuot.lift ⟨(CohnNF.rho 2 2).toRingHom, rho_respects⟩
  rep_φ f := RingQuot.lift_mkRingHom_apply _ rho_respects f

theorem ev_one : (presV.ev 1 : CohnNF.Mod 2 2) = Finsupp.single [] 1 := by
  simp [CohnPres.ev]

theorem ev_intCast (k : ℤ) : (presV.ev (k : VZ) : CohnNF.Mod 2 2) = Finsupp.single [] k := by
  have : (k : VZ) = k • (1 : VZ) := by simp
  rw [this, presV.ev_zsmul, Submodule.coe_smul, ev_one, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem nfdeg_intCast {k : ℤ} (hk : k ≠ 0) : presV.nfdeg (k : VZ) = 0 := by
  rw [CohnPres.nfdeg, ev_intCast, CohnNF.mdeg_single _ hk]; rfl

theorem intCast_ne_zero {k : ℤ} (hk : k ≠ 0) : (k : VZ) ≠ 0 := by
  intro h
  have := nfdeg_intCast hk
  rw [h, presV.nfdeg_zero] at this
  exact WithBot.bot_ne_coe this

instance : Nontrivial VZ := ⟨⟨(1 : ℤ), 0, by simpa using intCast_ne_zero one_ne_zero⟩⟩

/-- An element of normal-form degree `≤ 0` is an integer. -/
theorem eq_intCast_of_nfdeg_le_zero {z : VZ} (h : presV.nfdeg z ≤ 0) : ∃ k : ℤ, z = k := by
  set t : CohnNF.Mod 2 2 := (presV.ev z : CohnNF.Mod 2 2) with ht_def
  have ht : t = Finsupp.single [] (t []) := by
    ext l
    by_cases hl : l = []
    · subst hl; simp
    · rw [Finsupp.single_eq_of_ne hl]
      by_contra hne
      have := (CohnNF.mdeg_le_iff (d := 0)).1 h l (Finsupp.mem_support_iff.2 hne)
      exact hl (List.length_eq_zero_iff.1 (Nat.le_zero.1 (by exact_mod_cast this)))
  refine ⟨t [], ?_⟩
  rw [← presV.PhiN_ev (by norm_num) (by norm_num) z, CohnPres.PhiN_apply, ← ht_def, ht,
    CohnPres.Phi_single, CohnPres.mon_nil]
  simp

/-- Cohn: `V_{2,2}` is a domain (`CohnPres.isDomain`, `2 ≤ m ≤ n`). -/
instance : IsDomain VZ := presV.isDomain (by norm_num) (by norm_num)

instance : CharZero VZ := ⟨fun a b h => by
  have : ((a : ℤ) - b : ℤ) = 0 := by
    by_contra hne; exact intCast_ne_zero hne (by push_cast; rw [h, sub_self])
  omega⟩

/-- **Units of `V_{2,2}` up to an integer.**  If `z w` is a nonzero integer then so is `z`: the
normal-form degree is additive (Cohn's Theorem 5.2, `CohnPres.nfdeg_mul`). -/
theorem eq_intCast_of_mul_eq_intCast {z w : VZ} {k : ℤ} (hk : k ≠ 0) (h : z * w = k) :
    ∃ j : ℤ, z = j := by
  apply eq_intCast_of_nfdeg_le_zero
  have := presV.nfdeg_mul (by norm_num) le_rfl z w
  rw [h, nfdeg_intCast hk] at this
  revert this
  induction presV.nfdeg z using WithBot.recBotCoe <;>
    induction presV.nfdeg w using WithBot.recBotCoe
  all_goals intro hd; simp at hd ⊢
  have hd' : (0 : ℕ) = _ + _ := WithBot.coe_injective (hd.trans (WithBot.coe_add _ _).symm)
  omega

/-! ## `V_{2,2}` over `ℚ` -/

/-- Cohn's `V_{2,2}` over `ℚ`, as the base change `ℚ ⊗[ℤ] V_{2,2}^ℤ`. -/
abbrev VQ : Type := TensorProduct ℤ ℚ VZ

/-- `V^ℤ → V^ℚ`. -/
noncomputable abbrev ιV : VZ →ₐ[ℤ] VQ := Algebra.TensorProduct.includeRight

/-- `V^ℤ → V^ℚ` is injective: `V^ℤ` is torsion-free, hence flat over `ℤ`. -/
theorem ιV_injective : Function.Injective ιV :=
  Algebra.TensorProduct.includeRight_injective (algebraMap ℤ ℚ).injective_int

instance : Nontrivial VQ := Function.Injective.nontrivial ιV_injective

/-- Clearing denominators: every element of `V^ℚ` is `(1/c) · v` with `v ∈ V^ℤ`. -/
theorem exists_smul_eq (x : VQ) : ∃ c : ℕ, c ≠ 0 ∧ ∃ v : VZ, (c : ℚ) • x = ιV v := by
  induction x using TensorProduct.inductionOn with
  | tmul q v =>
    refine ⟨q.den, q.den_nz, q.num • v, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, Rat.mul_den_eq_num,
      Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', zsmul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨c, hc, v, hv⟩ := hx
    obtain ⟨d, hd, w, hw⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, d • v + c • w, ?_⟩
    rw [smul_add, map_add, map_nsmul, map_nsmul, ← hv, ← hw, Nat.cast_mul, mul_smul,
      mul_comm (c : ℚ), mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_comm (c : ℚ) (d : ℚ) x, smul_comm (d : ℚ) (c : ℚ) y]

/-- **Every unit of `V^ℚ = V_{2,2} ⊗ ℚ` is a scalar.** -/
theorem eq_algebraMap_of_isUnit {u : VQ} (hu : IsUnit u) : ∃ q : ℚ, u = algebraMap ℚ VQ q := by
  obtain ⟨u', hu'⟩ : ∃ u', u * u' = 1 := ⟨↑hu.unit⁻¹, hu.mul_val_inv⟩
  obtain ⟨c, hc, z, hz⟩ := exists_smul_eq u
  obtain ⟨d, hd, w, hw⟩ := exists_smul_eq u'
  have h1 : ιV (z * w) = ιV (((c * d : ℕ) : ℤ) : VZ) := by
    rw [map_mul, ← hz, ← hw, smul_mul_smul_comm, hu', map_intCast, Int.cast_natCast,
      ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, nsmul_one]
  obtain ⟨j, rfl⟩ := eq_intCast_of_mul_eq_intCast (k := ((c * d : ℕ) : ℤ))
    (by exact_mod_cast mul_ne_zero hc hd) (ιV_injective h1)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨(c : ℚ)⁻¹ * j, ?_⟩
  rw [map_mul, ← Algebra.smul_def, map_intCast, ← map_intCast ιV, ← hz,
    smul_smul, inv_mul_cancel₀ hc', one_smul]

end DartLean.FreeField.R196.Units
