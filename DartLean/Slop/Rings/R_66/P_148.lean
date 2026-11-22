module

public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Rings.R_66.Opposite
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000066` (the first Weyl algebra) is not a (left) max ring (`PROP_000148`)

Put `u = x y`.  Then `u y = y (u + 1)` and `u x = x (u − 1)`, so for `q ∈ ℚ[X]`,
`q(u) · yⁱxʲ = yⁱxʲ · q(u + i − j)`.

**Key lemma** (`R_66.false_of_mem_span`).  In any left module `S`, there is no `t` with
`s := uⁿ t ≠ 0`, `uⁿ s = 0` and `t ∈ R s`.  Write `t = r s`.  For each monomial `yⁱxʲ` with
`i ≠ j`, `q = (X − (i − j))ⁿ` gives `q(u) yⁱxʲ = yⁱxʲ uⁿ`, which kills `s`; and `yⁱxⁱ ∈ ℚ[u]`.
Multiplying these `q`'s (all with `q(0) ≠ 0`) gives `q(u) t = q(u) p(u) s` for some `p`.  As `u`
is nilpotent on `t − p(u) s` and `q(0) ≠ 0`, `t = p(u) s = p(u) uⁿ t`, whence `t = 0` — a
contradiction.  This is the generalized-eigenspace argument (`yⁱxʲ` shifts `u`-eigenvalues by
`i − j`), done with explicit polynomials.

**The module.**  `V = ℚ[t, t⁻¹, L]` (`L = log t`), basis `tᵏLʲ` (`k ∈ ℤ`, `j ∈ ℕ`), with `x = d/dt`
(`d L = t⁻¹`) and `y = t·`.  The elements `fₘ = t⁻¹Lᵐ` satisfy `u f₀ = 0` and
`u fₘ₊₁ = (m + 1) fₘ`.  In `M = R·{fₘ}`, a maximal submodule `N` misses some `fₘ`, hence
all `fₘ'` with `m' ≥ m`; in the simple module `M/N`, `t = [f_{2m+1}]` and `n = m + 1` violate the
key lemma.  So the nonzero module `M` has no maximal submodule.

This replaces the planned route through Camillo's lemma (PAMS 50 (1975), Prop. 2(a)): `M` is the
"Prüfer-type" union `⋃ R u⁻ⁿ / R` that underlies it (`R/Rxy` is a non-split extension). -/

namespace R_66

open R_66

/-- `u = x y`. -/
noncomputable abbrev u : R_66 := x * y

/-- `ℚ[u] → R_66`. -/
noncomputable def Umap : ℚ[X] →ₐ[ℚ] R_66 := aeval u

@[simp] theorem Umap_X : Umap X = u := by simp [Umap]

theorem Umap_comm (p q : ℚ[X]) : Umap p * Umap q = Umap q * Umap p := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem y_mul_x : y * x = x * y - 1 := by rw [x_mul_y]; abel

theorem u_mul_y : u * y = y * (u + 1) := by
  simp only [u]; conv_lhs => rw [x_mul_y]
  noncomm_ring

theorem u_mul_x : u * x = x * (u - 1) := by
  simp only [u]; rw [mul_assoc, y_mul_x]

theorem Umap_mul_y (q : ℚ[X]) : Umap q * y = y * Umap (q.comp (X + 1)) := by
  induction q using Polynomial.induction_on with
  | C a => simp [Umap, Algebra.commutes]
  | add p q hp hq => simp [add_mul, mul_add, hp, hq, add_comp]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Umap_X, mul_assoc, u_mul_y, ← mul_assoc, ih, mul_assoc,
      mul_comp (C a * X ^ n) X, X_comp, map_mul (Umap) _ (X + 1), map_add, Umap_X, map_one]

theorem Umap_mul_x (q : ℚ[X]) : Umap q * x = x * Umap (q.comp (X - 1)) := by
  induction q using Polynomial.induction_on with
  | C a => simp [Umap, Algebra.commutes]
  | add p q hp hq => simp [add_mul, mul_add, hp, hq, add_comp]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Umap_X, mul_assoc, u_mul_x, ← mul_assoc, ih, mul_assoc,
      mul_comp (C a * X ^ n) X, X_comp, map_mul (Umap) _ (X - 1), map_sub, Umap_X, map_one]

theorem Umap_mul_y_pow (q : ℚ[X]) (i : ℕ) :
    Umap q * y ^ i = y ^ i * Umap (q.comp (X + (i : ℚ[X]))) := by
  induction i generalizing q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, Umap_mul_y, ← mul_assoc, comp_assoc]
    congr 3
    simp only [add_comp, X_comp, natCast_comp]
    push_cast; ring

theorem Umap_mul_x_pow (q : ℚ[X]) (j : ℕ) :
    Umap q * x ^ j = x ^ j * Umap (q.comp (X - (j : ℚ[X]))) := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, Umap_mul_x, ← mul_assoc, comp_assoc]
    congr 3
    simp only [sub_comp, X_comp, natCast_comp]
    push_cast; ring

theorem exists_y_pow_mul_x_pow (i : ℕ) : ∃ P : ℚ[X], y ^ i * x ^ i = Umap P := by
  induction i with
  | zero => exact ⟨1, by simp⟩
  | succ i ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨(X - 1) * P.comp (X - 1), ?_⟩
    rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (y ^ i), hP, Umap_mul_x, ← mul_assoc,
      y_mul_x, map_mul, map_sub, Umap_X, map_one]

/-- `Good n r`: some `q(u)` with `q(0) ≠ 0` turns `r` into `q(u) p(u)` modulo `R uⁿ`. -/
def Good (n : ℕ) (r : R_66) : Prop :=
  ∃ p q : ℚ[X], q.eval 0 ≠ 0 ∧ ∃ c : R_66, Umap q * r = Umap q * Umap p + c * Umap (X ^ n)

theorem good_monomial (n i j : ℕ) : Good n (y ^ i * x ^ j) := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨P, hP⟩ := exists_y_pow_mul_x_pow i
    exact ⟨P, 1, by simp, 0, by rw [hP]; simp⟩
  · refine ⟨0, (X - C ((i : ℚ) - j)) ^ n, ?_, y ^ i * x ^ j, ?_⟩
    · simp only [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
      refine pow_ne_zero _ (neg_ne_zero.mpr (sub_ne_zero.mpr ?_))
      exact_mod_cast hij
    · rw [map_zero, mul_zero, zero_add, ← mul_assoc, Umap_mul_y_pow, mul_assoc, Umap_mul_x_pow,
        ← mul_assoc]
      congr 2
      simp only [pow_comp, sub_comp, add_comp, X_comp, C_comp, natCast_comp]
      congr 1
      rw [map_sub, map_natCast, map_natCast]; ring

theorem good_all (n : ℕ) (r : R_66) : Good n r := by
  have hr : r ∈ Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) := by
    rw [span_monomials]; trivial
  induction hr using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hz
    exact good_monomial n i j
  | zero => exact ⟨0, 1, by simp, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p1, q1, hq1, c1, h1⟩ := ha
    obtain ⟨p2, q2, hq2, c2, h2⟩ := hb
    refine ⟨p1 + p2, q1 * q2, by rw [eval_mul]; exact mul_ne_zero hq1 hq2,
      Umap q2 * c1 + Umap q1 * c2, ?_⟩
    have e1 : Umap (q1 * q2) * a = Umap q2 * (Umap q1 * a) := by
      rw [map_mul, Umap_comm, mul_assoc]
    have e2 : Umap (q1 * q2) * b = Umap q1 * (Umap q2 * b) := by
      rw [map_mul, mul_assoc]
    have h3 : Umap q2 * (Umap q1 * Umap p1) = Umap q1 * Umap q2 * Umap p1 := by
      rw [← mul_assoc, Umap_comm q2 q1]
    rw [mul_add, e1, e2, h1, h2, map_mul, map_add, mul_add, mul_add, h3]
    noncomm_ring
  | smul a z _ hz =>
    obtain ⟨p, q, hq, c, h⟩ := hz
    refine ⟨a • p, q, hq, a • c, ?_⟩
    rw [mul_smul_comm, h, smul_add, map_smul, mul_smul_comm, smul_mul_assoc]

variable {S : Type*} [AddCommGroup S] [Module R_66 S]

/-- If `q(0) ≠ 0`, `q(u) w = 0` and `u` is nilpotent on `w`, then `w = 0`. -/
theorem eq_zero_of_Umap {q : ℚ[X]} (hq : q.eval 0 ≠ 0) {w : S} (h : Umap q • w = 0) {N : ℕ}
    (hN : Umap (X ^ N) • w = 0) : w = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = q.eval 0 := ⟨_, rfl⟩
  rw [← hc] at hq
  set A : ℚ[X] := -(C c⁻¹ * X * q.divX) with hAdef
  have hqA : q = C c * (1 - A) := by
    have h0 := X_mul_divX_add q
    rw [coeff_zero_eq_eval_zero, ← hc] at h0
    have e : C c * (1 - A) = C c + C (c * c⁻¹) * X * q.divX := by
      simp only [hAdef, C_mul]; ring
    rw [e, mul_inv_cancel₀ hq, C_1, one_mul]
    conv_lhs => rw [← h0]
    ring
  have h1 : Umap (1 - A) • w = 0 := by
    have : Umap (C c⁻¹) • Umap q • w = 0 := by rw [h, smul_zero]
    rwa [← mul_smul, ← map_mul, hqA, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hq, C_1,
      one_mul] at this
  have hA : Umap A • w = w := by
    rw [map_sub, map_one, sub_smul, one_smul, sub_eq_zero] at h1
    exact h1.symm
  have hAk : ∀ k : ℕ, Umap (A ^ k) • w = w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, mul_smul, hA, ih]
  rw [← hAk N]
  have : A ^ N = (-(C c⁻¹ * q.divX)) ^ N * X ^ N := by
    rw [← mul_pow]; congr 1; simp only [A]; ring
  rw [this, map_mul, mul_smul, hN, smul_zero]

/-- **Key lemma.** -/
theorem false_of_mem_span {t : S} {n : ℕ} (hs : Umap (X ^ n) • t ≠ 0)
    (h2 : Umap (X ^ n) • Umap (X ^ n) • t = 0) {r : R_66}
    (hr : r • Umap (X ^ n) • t = t) : False := by
  set s := Umap (X ^ n) • t with hsdef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [s, pow_zero, map_one, one_smul] at hs h2; exact hs h2
  obtain ⟨p, q, hq, c, h⟩ := good_all n r
  have hU : ∀ P : ℚ[X], Umap (X ^ (2 * n)) • Umap P • s = 0 := fun P => by
    rw [← mul_smul, Umap_comm, mul_smul, two_mul, pow_add, map_mul, mul_smul, h2]
    simp
  have hw : Umap q • (t - Umap p • s) = 0 := by
    rw [smul_sub]
    conv_lhs => rw [← hr]
    rw [← mul_smul, h, add_smul, mul_smul, mul_smul c, h2, smul_zero, add_zero, sub_self]
  have hw0 : t - Umap p • s = 0 := by
    refine eq_zero_of_Umap hq hw (N := 2 * n) ?_
    rw [smul_sub, hU, sub_zero, two_mul, pow_add, map_mul, mul_smul, h2]
  have ht : Umap (1 - p * X ^ n) • t = 0 := by
    rw [map_sub, map_one, sub_smul, one_smul, map_mul, mul_smul, ← hsdef, ← sub_eq_zero.mp hw0,
      sub_self]
  have ht0 : t = 0 := by
    refine eq_zero_of_Umap (by simp [zero_pow hn.ne']) ht (N := 2 * n) ?_
    rw [two_mul, pow_add, map_mul, mul_smul, h2]
  exact hs (by rw [hsdef, ht0, smul_zero])

/-! ### The module `ℚ[t, t⁻¹, log t]` -/

/-- `V = ℚ[t, t⁻¹, L]`, with basis `tᵏLʲ ↔ single (k, j) 1`. -/
abbrev V := (ℤ × ℕ) →₀ ℚ

/-- `x = d/dt`: `tᵏLʲ ↦ k tᵏ⁻¹Lʲ + j tᵏ⁻¹Lʲ⁻¹`. -/
noncomputable def Dv : Module.End ℚ V :=
  Finsupp.linearCombination ℚ fun p : ℤ × ℕ =>
    (p.1 : ℚ) • Finsupp.single (p.1 - 1, p.2) 1 + (p.2 : ℚ) • Finsupp.single (p.1 - 1, p.2 - 1) 1

/-- `y = t·`. -/
noncomputable def Tv : Module.End ℚ V :=
  Finsupp.linearCombination ℚ fun p : ℤ × ℕ => Finsupp.single (p.1 + 1, p.2) 1

theorem Dv_single (k : ℤ) (j : ℕ) (c : ℚ) : Dv (Finsupp.single (k, j) c) =
    (c * k) • Finsupp.single (k - 1, j) 1 + (c * j) • Finsupp.single (k - 1, j - 1) 1 := by
  simp [Dv, Finsupp.linearCombination_single, smul_add]

theorem Tv_single (k : ℤ) (j : ℕ) (c : ℚ) : Tv (Finsupp.single (k, j) c) =
    c • Finsupp.single (k + 1, j) 1 := by
  simp [Tv, Finsupp.linearCombination_single]

theorem Dv_Tv_commutator : Dv * Tv - Tv * Dv = 1 := by
  refine Finsupp.lhom_ext fun ⟨k, j⟩ c => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, Tv_single,
    map_smul, Dv_single, map_add, smul_add, smul_smul, add_sub_cancel_right, sub_add_cancel]
  rw [← Finsupp.smul_single_one (k, j) c]
  push_cast
  module

/-- The representation `R_66 → End ℚ V`. -/
noncomputable def repV : R_66 →ₐ[ℚ] Module.End ℚ V :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun i => if i = 0 then Dv else Tv, by
    rintro _ _ ⟨⟩
    simp only [R_66.X0, R_66.Y0, map_sub, map_mul, FreeAlgebra.lift_ι_apply, map_one]
    exact Dv_Tv_commutator⟩

theorem repV_x : repV x = Dv := by
  change (RingQuot.liftAlgHom ℚ _) (RingQuot.mkAlgHom ℚ R_66.Rel (FreeAlgebra.ι ℚ 0)) = Dv
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem repV_y : repV y = Tv := by
  change (RingQuot.liftAlgHom ℚ _) (RingQuot.mkAlgHom ℚ R_66.Rel (FreeAlgebra.ι ℚ 1)) = Tv
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

/-- `fₘ = t⁻¹ Lᵐ`. -/
noncomputable def fv (m : ℕ) : V := Finsupp.single (-1, m) 1

theorem repV_u_fv_zero : repV u (fv 0) = 0 := by
  rw [map_mul, repV_x, repV_y, mul_apply_eq_comp, fv, Tv_single, one_smul, Dv_single]
  simp

theorem repV_u_fv_succ (m : ℕ) : repV u (fv (m + 1)) = ((m : ℚ) + 1) • fv m := by
  rw [map_mul, repV_x, repV_y, mul_apply_eq_comp, fv, Tv_single, one_smul, Dv_single, fv]
  simp

end R_66

open R_66 in
/-- **`RING_000066` is not a left max ring** (`PROP_000148`): the nonzero left module
`M = R·{t⁻¹Lᵐ} ⊆ ℚ[t, t⁻¹, log t]` has no maximal submodule. -/
@[dart_ring_property]
theorem not_P_148_left_R_66 : ¬ P_148.left R_66 := by
  intro h
  let _ : Module R_66 V := Module.compHom V repV.toRingHom
  have hsm : ∀ (r : R_66) (v : V), r • v = repV r v := fun _ _ => rfl
  let M : Submodule R_66 V := Submodule.span R_66 (Set.range fv)
  let g : ℕ → M := fun m => ⟨fv m, Submodule.subset_span ⟨m, rfl⟩⟩
  have hU : ∀ k : ℕ, Umap (X ^ k) = u ^ k := fun k => by rw [map_pow, Umap_X]
  -- `u (g (m+1)) = (m+1) g m`, `u (g 0) = 0`
  have hu0 : u • g 0 = 0 := Subtype.ext (by
    change u • fv 0 = 0; rw [hsm, repV_u_fv_zero])
  have hus : ∀ m, u • g (m + 1) = algebraMap ℚ R_66 ((m : ℚ) + 1) • g m := fun m =>
    Subtype.ext (by
      change u • fv (m + 1) = algebraMap ℚ R_66 ((m : ℚ) + 1) • fv m
      rw [hsm, hsm, repV_u_fv_succ, AlgHom.commutes]; rfl)
  have hcomm : ∀ (a : ℚ) (k : ℕ) (z : M),
      u ^ k • algebraMap ℚ R_66 a • z = algebraMap ℚ R_66 a • u ^ k • z := fun a k z => by
    rw [← mul_smul, ← mul_smul, Algebra.commutes]
  have hpow : ∀ k m : ℕ, ∃ c : ℚ, c ≠ 0 ∧ u ^ k • g (m + k) = algebraMap ℚ R_66 c • g m := by
    intro k m
    induction k with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc, hck⟩ := ih
      refine ⟨c * ((m + k : ℕ) + 1), mul_ne_zero hc (by positivity), ?_⟩
      rw [pow_succ, mul_smul, show m + (k + 1) = (m + k) + 1 by omega, hus, hcomm, hck,
        ← mul_smul, ← map_mul, mul_comm]
  have hkill : ∀ m : ℕ, u ^ (m + 1) • g m = 0 := by
    intro m
    obtain ⟨c, -, hc⟩ := hpow m 0
    rw [zero_add] at hc
    rw [pow_succ', mul_smul, hc, ← mul_smul, ← Algebra.commutes, mul_smul, hu0, smul_zero]
  have hnt : Nontrivial M := ⟨⟨g 0, 0, fun h0 => by
    have : fv 0 = 0 := congrArg Subtype.val h0
    simp [fv] at this⟩⟩
  obtain ⟨N, hN⟩ := h M hnt
  -- some generator is outside `N`
  obtain ⟨m, hm⟩ : ∃ m, g m ∉ N := by
    by_contra hall
    push Not at hall
    refine hN.1 (eq_top_iff.mpr fun z _ => ?_)
    have hle : M ≤ N.map M.subtype := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact ⟨g k, hall k, rfl⟩)
    obtain ⟨z', hz', hzz⟩ := hle z.property
    rwa [show z' = z from Subtype.ext hzz] at hz'
  have hS : IsSimpleModule R_66 (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  set n := m + 1
  set t : M ⧸ N := Submodule.Quotient.mk (g (m + n))
  obtain ⟨c, hc, hct⟩ := hpow n m
  have hs : Umap (X ^ n) • t = algebraMap ℚ R_66 c • Submodule.Quotient.mk (g m) := by
    rw [hU, ← Submodule.Quotient.mk_smul, hct, Submodule.Quotient.mk_smul]
  have hs0 : Umap (X ^ n) • t ≠ 0 := by
    rw [hs]
    intro h0
    have : algebraMap ℚ R_66 c⁻¹ • algebraMap ℚ R_66 c • Submodule.Quotient.mk (g m)
        = (0 : M ⧸ N) := by rw [h0, smul_zero]
    rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul,
      Submodule.Quotient.mk_eq_zero] at this
    exact hm this
  have h2 : Umap (X ^ n) • Umap (X ^ n) • t = 0 := by
    rw [hs, hU, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, hcomm, hkill,
      smul_zero, Submodule.Quotient.mk_zero]
  have htop : Submodule.span R_66 {Umap (X ^ n) • t} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
      (fun hb => hs0 (Submodule.span_singleton_eq_bot.mp hb))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : t ∈ _)
  exact false_of_mem_span hs0 h2 hr

/-- `RING_000066` is not a right max ring either (the anti-automorphism `x ↔ y`). -/
@[dart_ring_property]
theorem not_P_148_right_R_66 : ¬ P_148.right R_66 :=
  fun h => not_P_148_left_R_66 ((R_66_left_iff_right P_148).mpr h)

end DartLean
