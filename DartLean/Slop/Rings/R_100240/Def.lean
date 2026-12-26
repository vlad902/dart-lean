module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

/-! # A left ACCP ring whose centre is not ACCP

`R_100240 = [[ℚ[X], ℚ], [0, ℤ]]`, with `ℚ[X]` acting on `ℚ` through evaluation at `0` and `ℤ`
acting by multiplication.

* `R_100240` has **ACC on principal left ideals** (`P_88_left_R_100240`).  The diagonal parts of
  an ascending chain `R_100240 x₁ ⊆ R_100240 x₂ ⊆ ⋯` stabilise in the Noetherian ring `ℚ[X] × ℤ`;
  once they have, and once the chain is nonzero, it is constant (`mem_span_of_le`): if
  `x ∈ R_100240 y`, `x ≠ 0` and `y.diag ∈ (ℚ[X] × ℤ) · x.diag`, then `y ∈ R_100240 x`.
* The centre is `{[[f, 0], [0, n]] : f(0) = n} ≅ ℤ + Xℚ[X]` (`R_36`), and it is **not** ACCP
  (`not_P_88_center`): the central elements `zₙ = [[X/2ⁿ, 0], [0, 0]]` satisfy `zₙ = zₙ₊₁ · 2`,
  while `zₙ₊₁ = zₙ · w` with `w` central would force `w`'s `ℚ[X]`-corner to have constant term
  `1/2 = w`'s `ℤ`-corner.

Hence `MP_10 P_88` fails. -/

namespace R_100240

open Polynomial

/-- The off-diagonal bimodule `ℚ`, as a `(ℚ[X], ℤ)`-bimodule. -/
def N : Type := ℚ

instance : AddCommGroup N := inferInstanceAs (AddCommGroup ℚ)
instance : Module ℚ N := inferInstanceAs (Module ℚ ℚ)
noncomputable instance : Module ℚ[X] N := Module.compHom N (evalRingHom (0 : ℚ))
noncomputable instance : Module ℤᵐᵒᵖ N :=
  Module.compHom N ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)
instance : SMulCommClass ℚ[X] ℤᵐᵒᵖ N where
  smul_comm f z n := by
    change f.eval 0 * ((MulOpposite.unop z) • (show ℚ from n)) =
      (MulOpposite.unop z) • (f.eval 0 * (show ℚ from n))
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring

end R_100240

open Polynomial in
/-- **R_100240**: the ring `[[ℚ[X], ℚ], [0, ℤ]]`. -/
abbrev R_100240 : Type := Triangular ℚ[X] ℤ R_100240.N

namespace R_100240

open Polynomial

/-- Read an off-diagonal entry as a rational. -/
def toQ (n : N) : ℚ := n

/-- Read a rational as an off-diagonal entry. -/
def ofQ (q : ℚ) : N := q

theorem toQ_injective : Function.Injective toQ := fun _ _ h => h

@[simp] theorem toQ_ofQ (q : ℚ) : toQ (ofQ q) = q := rfl

@[simp] theorem toQ_zero : toQ 0 = 0 := rfl

@[simp] theorem toQ_add (m n : N) : toQ (m + n) = toQ m + toQ n := rfl

@[simp] theorem toQ_sub (m n : N) : toQ (m - n) = toQ m - toQ n := rfl

@[simp] theorem toQ_smul (f : ℚ[X]) (n : N) : toQ (f • n) = f.eval 0 * toQ n := rfl

@[simp] theorem toQ_op_smul (z : ℤ) (n : N) :
    toQ ((MulOpposite.op z : ℤᵐᵒᵖ) • n) = (z : ℚ) * toQ n :=
  zsmul_eq_mul _ _

/-- The off-diagonal entry of `[[a, m], [0, b]] = u * [[a', m'], [0, b']]`, read in `ℚ`. -/
theorem mk_eq_mul_iff {a a' u₁ : ℚ[X]} {b b' u₃ : ℤ} {m m' u₂ : N} :
    Triangular.mk a b m = Triangular.mk u₁ u₃ u₂ * Triangular.mk a' b' m' ↔
      a = u₁ * a' ∧ b = u₃ * b' ∧ toQ m = u₁.eval 0 * toQ m' + (b' : ℚ) * toQ u₂ := by
  rw [Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ?_, fun h => toQ_injective ?_⟩)
  · rw [h, toQ_add, toQ_smul, toQ_op_smul]
  · rw [h, toQ_add, toQ_smul, toQ_op_smul]

/-! ### ACC on principal left ideals -/

/-- **The stabilisation step.**  If `x ∈ R_100240 y`, `x ≠ 0`, and the diagonal
of `y` is a multiple of the diagonal of `x`, then `y ∈ R_100240 x`. -/
theorem mem_span_of_le (x y : R_100240) (hxy : x ∈ Ideal.span {y})
    (hyx : ∃ c : ℚ[X] × ℤ, c * x.fst = y.fst) (hx : x ≠ 0) : y ∈ Ideal.span {x} := by
  obtain ⟨a, b, m, rfl⟩ : ∃ a b m, x = Triangular.mk a b m := ⟨_, _, _, (x.mk_fst_snd).symm⟩
  obtain ⟨a', b', m', rfl⟩ : ∃ a b m, y = Triangular.mk a b m := ⟨_, _, _, (y.mk_fst_snd).symm⟩
  obtain ⟨⟨c₁, c₃⟩, hc⟩ := hyx
  rw [Triangular.fst_mk, Triangular.fst_mk, Prod.mk_mul_mk, Prod.mk.injEq] at hc
  obtain ⟨hc₁, hc₃⟩ := hc
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hxy
  obtain ⟨t₁, t₃, t₂, rfl⟩ : ∃ a b m, t = Triangular.mk a b m := ⟨_, _, _, (t.mk_fst_snd).symm⟩
  obtain ⟨ha, -, hm⟩ := mk_eq_mul_iff.mp ht.symm
  rw [Ideal.mem_span_singleton']
  by_cases hb : b = 0
  · subst hb
    have hb' : b' = 0 := by rw [← hc₃, mul_zero]
    subst hb'
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    by_cases ha0 : a = 0
    · subst ha0
      have ha'0 : a' = 0 := by rw [← hc₁, mul_zero]
      subst ha'0
      have hm0 : toQ m ≠ 0 := fun h => hx (by
        rw [← Triangular.mk_zero_zero_zero]
        exact Triangular.mk_eq_mk_iff.mpr ⟨rfl, rfl, toQ_injective h⟩)
      have ht0 : t₁.eval 0 ≠ 0 := fun h => hm0 (by rw [hm, h, zero_mul])
      refine ⟨Triangular.mk (C (t₁.eval 0)⁻¹) 0 0, (mk_eq_mul_iff.mpr ⟨by rw [mul_zero],
        by rw [mul_zero], ?_⟩).symm⟩
      rw [eval_C, hm, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul, Int.cast_zero, zero_mul,
        add_zero]
    · have h1 : c₁ * t₁ = 1 := by
        have : a = (t₁ * c₁) * a := by rw [mul_assoc, hc₁, ← ha]
        rw [mul_comm]
        exact (mul_eq_right₀ ha0).mp this.symm
      refine ⟨Triangular.mk c₁ 0 0, (mk_eq_mul_iff.mpr ⟨hc₁.symm, by rw [zero_mul], ?_⟩).symm⟩
      rw [hm, ← mul_assoc, ← eval_mul, h1, eval_one, one_mul, Int.cast_zero, zero_mul, add_zero]
  · have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    refine ⟨Triangular.mk c₁ c₃ (ofQ ((toQ m' - c₁.eval 0 * toQ m) / b)),
      (mk_eq_mul_iff.mpr ⟨hc₁.symm, hc₃.symm, ?_⟩).symm⟩
    rw [toQ_ofQ]
    field_simp
    ring

end R_100240

open Polynomial in
/-- **`[[ℚ[X], ℚ], [0, ℤ]]` has ACC on principal left ideals.** -/
theorem P_88_left_R_100240 : P_88.left R_100240 := by
  change WellFoundedGT {I : Ideal R_100240 // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have hgen : ∀ n, ∃ g : R_100240, (c n).val = Ideal.span {g} := fun n =>
    @Submodule.IsPrincipal.principal _ _ _ _ _ (c n).val (c n).property
  choose g hg using hgen
  have hmono : Monotone fun n => Ideal.span {(g n).fst} := by
    intro n n' hnn'
    have hle : Ideal.span {g n} ≤ Ideal.span {g n'} := by
      rw [← hg, ← hg]; exact c.monotone hnn'
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.subset_span rfl))
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨t.fst, by rw [← ht, Triangular.fst_mul, mul_comm]⟩
  obtain ⟨M, hM⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
    (inferInstance : WellFoundedGT (Ideal (ℚ[X] × ℤ))) ⟨_, hmono⟩
  by_cases h : ∃ k, M ≤ k ∧ (c k).val ≠ ⊥
  · obtain ⟨k, hk, hne⟩ := h
    refine ⟨k, fun m hm => le_antisymm (c.monotone hm) ?_⟩
    change (c m).val ≤ (c k).val
    have hgk : g k ∈ (c k).val := by rw [hg k]; exact Ideal.subset_span rfl
    rw [hg m, hg k, Ideal.span_le, Set.singleton_subset_iff]
    refine R_100240.mem_span_of_le (g k) (g m) ?_ ?_ ?_
    · rw [← hg m]
      exact c.monotone hm hgk
    · have hd : Ideal.span {(g m).fst} = Ideal.span {(g k).fst} :=
        (hM m (hk.trans hm)).symm.trans (hM k hk)
      have : (g m).fst ∈ Ideal.span {(g k).fst} := by rw [← hd]; exact Ideal.subset_span rfl
      exact Ideal.mem_span_singleton'.mp this
    · intro h0
      apply hne
      rw [hg k, h0, Ideal.span_singleton_eq_bot.mpr rfl]
  · push Not at h
    exact ⟨M, fun m hm => Subtype.ext ((h M le_rfl).trans (h m hm).symm)⟩

namespace R_100240

open Polynomial

/-! ### The centre -/

/-- `[[f, 0], [0, 0]]` is central when `f(0) = 0`. -/
theorem mk_mem_center {f : ℚ[X]} (hf : f.eval 0 = 0) :
    Triangular.mk f (0 : ℤ) (0 : N) ∈ Subring.center R_100240 := by
  refine Subring.mem_center_iff.mpr fun q => ?_
  obtain ⟨a', b', m', rfl⟩ : ∃ a b m, q = Triangular.mk a b m := ⟨_, _, _, (q.mk_fst_snd).symm⟩
  rw [Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
  refine ⟨mul_comm _ _, by rw [mul_zero, zero_mul], toQ_injective ?_⟩
  simp [hf]

/-- The chain element `zₙ = [[X/2ⁿ, 0], [0, 0]]` of the centre. -/
noncomputable def z (n : ℕ) : Subring.center R_100240 :=
  ⟨Triangular.mk (C ((2 : ℚ) ^ n)⁻¹ * X) 0 0, mk_mem_center (by simp)⟩

theorem two_eq : (2 : R_100240) = Triangular.mk 2 2 0 := by
  rw [show (2 : R_100240) = 1 + 1 from one_add_one_eq_two.symm, ← Triangular.mk_one_one_zero,
    Triangular.mk_add_mk, one_add_one_eq_two, one_add_one_eq_two, add_zero]

/-- `zₙ = zₙ₊₁ · 2`. -/
theorem z_dvd (n : ℕ) : z (n + 1) ∣ z n := by
  refine ⟨2, Subtype.ext ?_⟩
  change Triangular.mk (C ((2 : ℚ) ^ n)⁻¹ * X) 0 0 =
    Triangular.mk (C ((2 : ℚ) ^ (n + 1))⁻¹ * X) 0 0 * (2 : R_100240)
  rw [two_eq, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
  refine ⟨?_, by rw [zero_mul], ?_⟩
  · rw [(map_ofNat C 2).symm, mul_right_comm, ← C_mul]
    congr 2
    rw [pow_succ]
    field_simp
  · apply toQ_injective
    simp

/-- `zₙ₊₁ ∉ Z(R_100240) · zₙ`. -/
theorem z_not_dvd (n : ℕ) : ¬ z n ∣ z (n + 1) := by
  rintro ⟨w, hw⟩
  obtain ⟨f, k, m, hwm⟩ : ∃ f k m, (w : R_100240) = Triangular.mk f k m :=
    ⟨_, _, _, ((w : R_100240).mk_fst_snd).symm⟩
  -- centrality of `w` against `[[0, 1], [0, 0]]`: `f(0) = k`
  have hcen : f.eval 0 = (k : ℚ) := by
    have hc := (Subring.mem_center_iff.mp w.property) (Triangular.mk 0 0 (ofQ 1))
    rw [hwm, Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff] at hc
    have h3 := congrArg toQ hc.2.2
    simp at h3
    linarith
  -- the `ℚ[X]`-corner: `X/2ⁿ⁺¹ = (X/2ⁿ) f`
  have h1 : C ((2 : ℚ) ^ (n + 1))⁻¹ * X = C ((2 : ℚ) ^ n)⁻¹ * X * f := by
    have := congrArg (fun v : Subring.center R_100240 => (v : R_100240).fst.1) hw
    simp only [Subring.coe_mul, Triangular.fst_mul, Prod.fst_mul, hwm, Triangular.fst_mk] at this
    change (Triangular.mk (C ((2 : ℚ) ^ (n + 1))⁻¹ * X) (0 : ℤ) (0 : N)).fst.1 =
      (Triangular.mk (C ((2 : ℚ) ^ n)⁻¹ * X) (0 : ℤ) (0 : N)).fst.1 * f at this
    rwa [Triangular.fst_mk, Triangular.fst_mk] at this
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 1) h1
  simp only [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_X_one, mul_one] at h2
  rw [coeff_zero_eq_eval_zero, hcen] at h2
  have h3 : (1 : ℚ) = 2 * k := by
    rw [pow_succ] at h2
    field_simp at h2
    linarith
  have h4 : (1 : ℤ) = 2 * k := by exact_mod_cast h3
  omega

/-- **The centre of `R_100240` is not ACCP.** -/
theorem not_P_88_center : ¬ P_88.left (Subring.center R_100240) :=
  not_wellFoundedGT_isPrincipal_of_dvd_chain z z_dvd z_not_dvd

end R_100240

end DartLean
