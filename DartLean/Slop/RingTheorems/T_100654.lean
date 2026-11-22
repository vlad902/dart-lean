module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nakayama


@[expose] public section

universe u

open Polynomial IsLocalRing

namespace DartLean

/-! # `T_100654` — commutative ∧ linearly compact ∧ local ⟹ Henselian

Equivalently: a maximal ring (`P_171`, commutative linearly compact) that is local is Henselian.

**Proof** (`LinearCompactHensel.exists_root`).  Uncited.  The informal route is Stacks 04GG ((10) ⟹ (1)): a finite `R`-algebra is linearly
compact, hence semiperfect, hence a product of local rings.  We only need it for
`B = R[X]/(f)`, and replace "product of local rings" by one lifted idempotent:
1. `f = (X - a₀) g + f(a₀)` with `g` monic of degree `n - 1` and `g(a₀) = f'(a₀)` a unit; put
   `c = g(a₀)⁻¹` and `x = c g(r) ∈ B` (`r` the root).  Then `x² - x` and `(r - a₀) x` lie in
   `𝔪 B ⊆ J(B)` (`B` is integral over `R`).
2. `B` is a finite free `R`-module, so it is linearly compact over `R`, hence as a ring; so
   idempotents lift modulo `J(B)` (`liftRad_of_isLinearlyCompact`): `e² = e`, `e - x ∈ J(B)`.
   As `y = e - x` has `y (1 - y²) ∈ 𝔪 B` and `1 - y²` is a unit, in fact `e - x ∈ 𝔪 B`.
3. The top coordinate of `x` in the basis `1, r, …, rⁿ⁻¹` is the unit `c`, so that of `e` is a
   unit: `s e = 0 ⟹ s = 0`.
4. `(r - a₀) e ∈ 𝔪 B` gives `e B = R e + 𝔪 (e B)`, so `e B = R e` (Nakayama): `e r = a e` for some
   `a ∈ R`.  Then `f(a) e = e f(r) = 0`, so `f(a) = 0`, and `(a - a₀) e ∈ 𝔪 e`, so
   `a ≡ a₀ (mod 𝔪)`.
-/

namespace LinearCompactHensel

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The polynomial data: `f = (X - a₀) g + f(a₀)`, `g` monic of degree `n - 1`, `c g(a₀) = 1`,
`c g - 1 = (X - a₀) h`. -/
theorem poly_data (f : R[X]) (hf : f.Monic) (a₀ : R) (h₁ : f.eval a₀ ∈ maximalIdeal R)
    (h₂ : IsUnit (f.derivative.eval a₀)) :
    0 < f.natDegree ∧ ∃ g h : R[X], ∃ c : R, (X - C a₀) * g + C (f.eval a₀) = f ∧ g.Monic ∧
      g.natDegree = f.natDegree - 1 ∧ c * g.eval a₀ = 1 ∧ (X - C a₀) * h = C c * g - 1 := by
  have hn : 0 < f.natDegree := by
    by_contra hcon
    have h0 : f.natDegree = 0 := by omega
    rw [hf.natDegree_eq_zero] at h0
    subst h0
    simp only [eval_one] at h₁
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h₁)
  refine ⟨hn, ?_⟩
  set g := f /ₘ (X - C a₀) with hg
  have hfg : (X - C a₀) * g + C (f.eval a₀) = f := by
    have := modByMonic_add_div f (X - C a₀)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    linear_combination this
  have hgmon : g.Monic := by
    have hdeg : (X - C a₀).degree ≤ f.degree := by
      rw [degree_X_sub_C, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hn
    exact (leadingCoeff_divByMonic_of_monic (monic_X_sub_C a₀) hdeg).trans hf.leadingCoeff
  have hgdeg : g.natDegree = f.natDegree - 1 := by
    rw [hg, natDegree_divByMonic f (monic_X_sub_C a₀), natDegree_X_sub_C]
  have hga : g.eval a₀ = f.derivative.eval a₀ := by
    have := congrArg (fun p => (derivative p).eval a₀) hfg
    simpa [derivative_mul] using this
  obtain ⟨c, hc⟩ : ∃ c, c * g.eval a₀ = 1 := by
    obtain ⟨u, hu⟩ := h₂
    exact ⟨↑u⁻¹, by rw [hga, ← hu, Units.inv_mul]⟩
  refine ⟨g, (C c * g - 1) /ₘ (X - C a₀), c, hfg, hgmon, hgdeg, hc, ?_⟩
  exact mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot, hc])

/-- **Hensel's lemma for a linearly compact local ring.** -/
theorem exists_root (hlc : IsLinearlyCompact R R) (f : R[X]) (hf : f.Monic) (a₀ : R)
    (h₁ : f.eval a₀ ∈ maximalIdeal R) (h₂ : IsUnit (f.derivative.eval a₀)) :
    ∃ a, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R := by
  classical
  obtain ⟨hn, g, h, c, hfg, hgmon, hgdeg, hc, hh⟩ := poly_data f hf a₀ h₁ h₂
  have hfin : Module.Finite R (AdjoinRoot f) := hf.finite_adjoinRoot
  set m := maximalIdeal R with hm
  set r : AdjoinRoot f := AdjoinRoot.root f with hr
  set mB : Ideal (AdjoinRoot f) := m.map (algebraMap R (AdjoinRoot f)) with hmB
  have halg : ∀ a : R, AdjoinRoot.mk f (C a) = algebraMap R (AdjoinRoot f) a := fun a => rfl
  have hfr : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  have hXr : AdjoinRoot.mk f X = r := AdjoinRoot.mk_X
  -- The Jacobson radical of `B` contains `m B`.
  have hJ : Ring.jacobson (AdjoinRoot f) = Ideal.jacobson ⊥ := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.jacobson]; simp
  have hmJ : mB ≤ Ideal.jacobson ⊥ := by
    refine le_sInf fun M ⟨_, hM⟩ => ?_
    rw [hmB, Ideal.map_le_iff_le_comap]
    have : Algebra.IsIntegral R (AdjoinRoot f) := Algebra.IsIntegral.of_finite R _
    have : (M.comap (algebraMap R (AdjoinRoot f))).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (Algebra.IsIntegral.isIntegral) M
    rw [IsLocalRing.eq_maximalIdeal this]
  -- `B` is linearly compact, so idempotents lift modulo `J(B)`.
  have hlcB : IsLinearlyCompact (AdjoinRoot f) (AdjoinRoot f) := by
    have : IsLinearlyCompact R (AdjoinRoot f) :=
      (hlc.funFin _).of_surjective (AdjoinRoot.powerBasis' hf).basis.equivFun.symm.toLinearMap
        (LinearEquiv.surjective _)
    exact this.of_restrictScalars
  have hlift := P25.liftRad_iff.mp (liftRad_of_isLinearlyCompact hlcB)
  -- The idempotent `x = c g(r)` of `B / m B`.
  set x : AdjoinRoot f := AdjoinRoot.mk f (C c * g) with hx
  have hxx : x * x - x ∈ mB := by
    have hpoly : C c * g * (C c * g) - C c * g = C c * h * (f - C (f.eval a₀)) := by
      linear_combination (-(C c * g)) * hh + (C c * h) * hfg
    have : x * x - x = -(AdjoinRoot.mk f (C c * h) * algebraMap R (AdjoinRoot f) (f.eval a₀)) := by
      rw [hx, ← map_mul, ← map_sub, hpoly, map_mul, map_sub, hfr, halg]; ring
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h₁))
  obtain ⟨e, he, hex⟩ := hlift x (hJ ▸ hmJ hxx)
  -- `e ≡ x (mod m B)`.
  have hy : e - x ∈ mB := by
    have hyJ : e - x ∈ Ring.jacobson (AdjoinRoot f) := hJ ▸ hex
    have hu : IsUnit (1 - (e - x) * (e - x)) := by
      have := (Ring.mem_jacobson_iff.mp hyJ) (-(e - x))
      convert this using 1; ring
    have h3 : (e - x) * (1 - (e - x) * (e - x)) ∈ mB := by
      have : (e - x) * (1 - (e - x) * (e - x)) = -((3 * e - x - 1) * (x * x - x)) := by
        linear_combination (-(e + 1 - 3 * x)) * he
      rw [this]; exact neg_mem (Ideal.mul_mem_left _ _ hxx)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have : e - x = (e - x) * (1 - (e - x) * (e - x)) * v := by rw [mul_assoc, hv, mul_one]
    rw [this]; exact Ideal.mul_mem_right _ _ h3
  -- `(r - a₀) x ∈ m B`, hence `(r - a₀) e ∈ m B`.
  have hrx : (r - algebraMap R (AdjoinRoot f) a₀) * x ∈ mB := by
    have hpoly : (X - C a₀) * (C c * g) = C c * (f - C (f.eval a₀)) := by
      linear_combination (C c) * hfg
    have : (r - algebraMap R (AdjoinRoot f) a₀) * x =
        -(AdjoinRoot.mk f (C c) * algebraMap R (AdjoinRoot f) (f.eval a₀)) := by
      rw [hx, ← hXr, ← halg, ← map_sub, ← map_mul, hpoly, map_mul, map_sub, hfr, halg, halg]; ring
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h₁))
  have hre : (r - algebraMap R (AdjoinRoot f) a₀) * e ∈ mB := by
    have : (r - algebraMap R (AdjoinRoot f) a₀) * e =
        (r - algebraMap R (AdjoinRoot f) a₀) * (e - x) + (r - algebraMap R (AdjoinRoot f) a₀) * x :=
      by ring
    rw [this]; exact add_mem (Ideal.mul_mem_left _ _ hy) hrx
  -- The `R`-module `N = e B`.
  let N : Submodule R (AdjoinRoot f) := (Ideal.span {e}).restrictScalars R
  have hmemN : ∀ b, b ∈ N ↔ ∃ c, c * e = b := fun b => Ideal.mem_span_singleton'
  have heN : e ∈ N := (hmemN e).mpr ⟨1, one_mul e⟩
  have L2 : ∀ w ∈ m • N, ∀ b : AdjoinRoot f, b * w ∈ m • N := by
    intro w hw b
    refine Submodule.smul_induction_on hw (fun a ha n hn => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
    · rw [mul_smul_comm]
      obtain ⟨c', rfl⟩ := (hmemN n).mp hn
      exact Submodule.smul_mem_smul ha ((hmemN _).mpr ⟨b * c', by ring⟩)
    · rw [mul_add]; exact add_mem h₁ h₂
  have L1 : ∀ y ∈ mB, e * y ∈ m • N := by
    intro y hy
    have : y ∈ m • (⊤ : Submodule R (AdjoinRoot f)) := by
      rw [Ideal.smul_top_eq_map]; exact hy
    refine Submodule.smul_induction_on this (fun a ha b _ => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
    · rw [mul_smul_comm]; exact Submodule.smul_mem_smul ha ((hmemN _).mpr ⟨b, mul_comm _ _⟩)
    · rw [mul_add]; exact add_mem h₁ h₂
  have her : e * r - a₀ • e ∈ m • N := by
    have : e * r - a₀ • e = e * ((r - algebraMap R (AdjoinRoot f) a₀) * e) := by
      rw [Algebra.smul_def]
      linear_combination (-(r - algebraMap R (AdjoinRoot f) a₀)) * he
    rw [this]; exact L1 _ hre
  -- Nakayama: `N = R e`.
  have key : ∀ p : R[X], e * AdjoinRoot.mk f p ∈ (R ∙ e) ⊔ m • N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
    | monomial k a =>
      induction k with
      | zero =>
        rw [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, halg, mul_comm, ← Algebra.smul_def]
        exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
      | succ k ih =>
        have hmon : AdjoinRoot.mk f (monomial (k + 1) a) = AdjoinRoot.mk f (monomial k a) * r := by
          rw [← hXr, ← map_mul, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ,
            mul_assoc]
        rw [hmon, ← mul_assoc]
        obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.mp ih
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
        rw [← hsw, add_mul]
        refine add_mem ?_ (Submodule.mem_sup_right (by rw [mul_comm]; exact L2 w hw r))
        have : t • e * r = (t * a₀) • e + t • (e * r - a₀ • e) := by
          rw [smul_mul_assoc, smul_sub, smul_smul]; abel
        rw [this]
        exact add_mem
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ her))
  have hNfg : N.FG := by
    have : N = (⊤ : Submodule R (AdjoinRoot f)).map (LinearMap.mulRight R e) := by
      ext b
      simp only [hmemN, Submodule.map_top, LinearMap.mem_range, LinearMap.mulRight_apply]
    rw [this]
    exact (Module.Finite.fg_top).map _
  have hNle : N ≤ R ∙ e := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := m) hNfg ?_ ?_
    · exact (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    · intro n hn
      obtain ⟨b, rfl⟩ := (hmemN n).mp hn
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
      rw [mul_comm]; exact key p
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hNle ((hmemN (e * r)).mpr ⟨r, mul_comm _ _⟩))
  -- Faithfulness of `e`, via the top coordinate in the power basis.
  have hfaith : ∀ s : R, s • e = 0 → s = 0 := by
    let i₀ : Fin f.natDegree := ⟨f.natDegree - 1, by omega⟩
    let coord : AdjoinRoot f →ₗ[R] R := (AdjoinRoot.powerBasis' hf).basis.coord i₀
    have hcm : ∀ y ∈ mB, coord y ∈ m := by
      intro y hy
      have : y ∈ m • (⊤ : Submodule R (AdjoinRoot f)) := by
        rw [Ideal.smul_top_eq_map]; exact hy
      refine Submodule.smul_induction_on this (fun a ha b _ => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
      · rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha
      · rw [map_add]; exact add_mem h₁ h₂
    have hcx : coord x = c := by
      have hdeg : (C c * g).degree < f.degree := by
        rw [← smul_eq_C_mul]
        refine lt_of_le_of_lt (degree_smul_le _ _) ?_
        rw [degree_eq_natDegree hgmon.ne_zero, degree_eq_natDegree hf.ne_zero, hgdeg]
        exact_mod_cast Nat.sub_lt hn one_pos
      change (AdjoinRoot.powerBasisAux' hf).repr x i₀ = c
      rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, hx, AdjoinRoot.modByMonicHom_mk,
        (modByMonic_eq_self_iff hf).mpr hdeg]
      change (C c * g).coeff (f.natDegree - 1) = c
      rw [coeff_C_mul, ← hgdeg, hgmon.coeff_natDegree, mul_one]
    have hcu : IsUnit c := IsUnit.of_mul_eq_one _ hc
    have hce : IsUnit (coord e) := by
      have hsplit : coord e = c + coord (e - x) := by rw [map_sub, hcx]; ring
      by_contra hne
      have h1 : coord e ∈ m := (mem_maximalIdeal _).mpr hne
      have : c ∈ m := by
        have := m.sub_mem h1 (hcm _ hy)
        rwa [hsplit, add_sub_cancel_right] at this
      exact (mem_maximalIdeal c).mp this hcu
    intro s hs
    have := congrArg coord hs
    rw [map_smul, map_zero, smul_eq_mul] at this
    exact (hce.mul_left_eq_zero).mp this
  -- `e · p(r) = p(a) e`.
  have hpow : ∀ k : ℕ, e * r ^ k = a ^ k • e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, ← ha, smul_smul, pow_succ]
  have hev : ∀ p : R[X], e * AdjoinRoot.mk f p = p.eval a • e := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, hp, hq, eval_add, add_smul]
    | monomial k b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hXr, halg, mul_left_comm, hpow,
        ← Algebra.smul_def, smul_smul, eval_mul, eval_C, eval_pow, eval_X]
  refine ⟨a, ?_, ?_⟩
  · have := hev f
    rw [hfr, mul_zero] at this
    exact hfaith _ this.symm
  · have h1 : (a - a₀) • e ∈ m • (R ∙ e) := by
      have : (a - a₀) • e = e * r - a₀ • e := by rw [sub_smul, ha]
      rw [this]; exact Submodule.smul_mono le_rfl hNle her
    obtain ⟨m', hm', hm'e⟩ := (Submodule.mem_smul_span_singleton).mp h1
    have h2 : (a - a₀ - m') • e = 0 := by rw [sub_smul, hm'e, sub_self]
    have h3 := hfaith _ h2
    have : a - a₀ = m' := by linear_combination h3
    rw [this]; exact hm'

end LinearCompactHensel

variable {R : Type u} [Ring R]

/-- **T_100654** (matching `T_100654/LOG.yaml`, side codes `2:170 ∧ 0:23 ∧ 0:1 ⟹ 0:150`):
*left linearly compact ∧ local ∧ commutative ⟹ Henselian.* -/
@[dart_ring_theorem]
theorem T_100654 : P_170.left R ∧ P_23 R ∧ P_1 R → P_150 R := by
  rintro ⟨h170, h23, h1⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsLocalRing R := h23
  exact ⟨hc, { is_henselian := fun f hf a₀ h₁ h₂ =>
    LinearCompactHensel.exists_root h170 f hf a₀ h₁ h₂ }⟩

/-- **T_100654, mirror** (side codes `3:170 ∧ 0:23 ∧ 0:1 ⟹ 0:150`). -/
theorem T_100654_right : P_170.right R ∧ P_23 R ∧ P_1 R → P_150 R := by
  rintro ⟨h170, h23, h1⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_150).mpr
    (T_100654 (R := Rᵐᵒᵖ) ⟨h170, (SymmetricRingProperty.symmetric_iff' R P_23).mp h23,
      P_1.symmetric h1⟩)

end DartLean
