module

public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Rings.R_121.P_37
public import DartLean.Slop.Rings.R_121.Properties
public import DartLean.Slop.Socle.SkewGroupMaxTransfer
public import Mathlib.RingTheory.Binomial

@[expose] public section

open Multiplicative SkewMonoidAlgebra Polynomial

namespace DartLean

universe u

/-! # `RING_000121` is not a max ring on either side (`PROP_000148`)

`R = S ∗ {1, h}` (`S` the quantum torus, `x y = λ y x`, `λ` not a root of unity).  `R` has zero
divisors (`(1 + h)² = 0`), so Camillo's Ore-domain lemma does not apply to `R` directly.  Instead:

1. **Descent** (`SkewGroupMax.P_148_left_of_skewMonoidAlgebra`): if `S ∗ G` is left max for a
   finite group `G`, then so is `S` (induced modules).
2. **`S` is not left max.**  Put `D = x − 1`.  *Key lemma* (`R_121.Max.false_of_mem`): in an
   `S`-module there is no `t` with `s := Dⁿ t ≠ 0`, `Dⁿ s = 0` and `t ∈ S s`.  Since
   `x · y^b x^a = λ^b · y^b x^a · x`, `(x − λ^b)ⁿ · y^b x^a = λ^{bn} y^b x^a Dⁿ`, and `λ^b ≠ 1` for
   `b ≠ 0`; the monomials with `b = 0` commute with `D`.  So every `r ∈ S` satisfies
   `q(x) r = q(x) p + c Dⁿ` with `q(1) ≠ 0` and `p` commuting with `D` (`R_121.Max.good_all`).
   For `t = r s`: `q(x)(t − p s) = 0 = D²ⁿ(t − p s)`, and `q` is coprime to `(X − 1)^{2n}`, so
   `t = p s`, whence `s = Dⁿ t = p Dⁿ s = 0`.
   *Module*: `V = Hom_ℤ(S, k)` with `(s φ)(r) = φ(r s)`, and `φ_m(c y^b x^a) = [b = 0] c (a choose m)`.
   Right multiplication by `x` shifts `a`, so `D φ_{m+1} = φ_m`, `D φ_0 = 0`, `φ_0(1) = 1`.  In
   `M = S·{φ_m}`, a maximal submodule misses some `φ_m`, and `t = [φ_{2m+1}]`, `n = m + 1`
   contradict the key lemma in the simple quotient.
3. **Right side**: `R_121` has an involution (`P_163_R_121`), so `R ≅ Rᵒᵖ`. -/

namespace R_121.Max

open R_121 R_121

variable (prm : R_121.Param.{u})

lemma Sx_eq : R_121.Sx prm = mono prm 1 0 1 := rfl

lemma Sconst_eq (c : prm.k) : R_121.Sconst prm c = mono prm 0 0 c := rfl

lemma one_eq : (1 : R_121.S prm) = mono prm 0 0 1 := (mono_zero_zero_one prm).symm

lemma Sconst_comm_mono (μ : prm.k) (a b : ℤ) (c : prm.k) :
    R_121.Sconst prm μ * mono prm a b c = mono prm a b c * R_121.Sconst prm μ := by
  rw [Sconst_eq, mono_mul, mono_mul]
  apply mono_congr <;> simp [mul_comm]

lemma Sconst_comm_Sx (μ : prm.k) : Commute (R_121.Sconst prm μ) (R_121.Sx prm) := by
  rw [Sx_eq]; exact Sconst_comm_mono prm μ 1 0 1

/-- `q ↦ q(x)`. -/
noncomputable def Qx : prm.k[X] →+* R_121.S prm :=
  eval₂RingHom' (R_121.Sconst prm) (R_121.Sx prm) (Sconst_comm_Sx prm)

lemma Qx_X : Qx prm X = R_121.Sx prm := eval₂_X _ _

lemma Qx_C (c : prm.k) : Qx prm (C c) = R_121.Sconst prm c := eval₂_C _ _

lemma Qx_comm (p q : prm.k[X]) : Qx prm p * Qx prm q = Qx prm q * Qx prm p := by
  rw [← map_mul, ← map_mul, mul_comm]

/-- `D = x − 1`. -/
noncomputable abbrev D : R_121.S prm := R_121.Sx prm - 1

lemma Qx_X_sub_one : Qx prm (X - C 1) = D prm := by
  rw [map_sub, Qx_X, Qx_C, map_one]

lemma Sconst_comm_D (μ : prm.k) : Commute (R_121.Sconst prm μ) (D prm) :=
  (Sconst_comm_Sx prm μ).sub_right (Commute.one_right _)

/-- `(x − λ^b) · c y^b x^a = c y^b x^a · (λ^b D)`. -/
lemma sub_mul_mono (a b : ℤ) (c : prm.k) :
    (R_121.Sx prm - R_121.Sconst prm (Lam prm b)) * mono prm a b c
      = mono prm a b c * (R_121.Sconst prm (Lam prm b) * D prm) := by
  rw [← mul_assoc, ← Sconst_comm_mono, mul_assoc, D, mul_sub, mul_one, Sx_eq, sub_mul, mul_sub,
    mono_mul, mono_mul, Sconst_eq, mono_mul, mono_mul]
  congr 1
  apply mono_congr
  all_goals simp only [Lam_zero, mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero]
  all_goals ring

lemma pow_sub_mul_mono (n : ℕ) (a b : ℤ) (c : prm.k) :
    (R_121.Sx prm - R_121.Sconst prm (Lam prm b)) ^ n * mono prm a b c
      = mono prm a b c * (R_121.Sconst prm (Lam prm b) * D prm) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, sub_mul_mono, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- `Good n r`: `q(x) r = q(x) p + c Dⁿ` with `q(1) ≠ 0` and `p` commuting with `D`. -/
def Good (n : ℕ) (r : R_121.S prm) : Prop :=
  ∃ (p : R_121.S prm) (q : prm.k[X]) (c : R_121.S prm), q.eval 1 ≠ 0 ∧ Commute p (D prm) ∧
    Qx prm q * r = Qx prm q * p + c * D prm ^ n

lemma good_mono (n : ℕ) (a b : ℤ) (c : prm.k) : Good prm n (mono prm a b c) := by
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨mono prm a 0 c, 1, 0, by simp, ?_, by simp⟩
    refine Commute.sub_right ?_ (Commute.one_right _)
    change mono prm a 0 c * R_121.Sx prm = R_121.Sx prm * mono prm a 0 c
    rw [Sx_eq, mono_mul, mono_mul]
    apply mono_congr <;> simp [add_comm]
  · refine ⟨0, (X - C (Lam prm b)) ^ n, mono prm a b c * R_121.Sconst prm (Lam prm b) ^ n, ?_,
      Commute.zero_left _, ?_⟩
    · simp only [eval_pow, eval_sub, eval_X, eval_C]
      refine pow_ne_zero _ (sub_ne_zero.mpr fun h => hb ?_)
      have := lam_zpow_inj prm (h.symm.trans (Lam_zero prm).symm)
      exact this
    · rw [map_pow, map_sub, Qx_X, Qx_C, pow_sub_mul_mono, mul_zero, zero_add,
        ((Sconst_comm_D prm _)).mul_pow, mul_assoc]

lemma good_all (n : ℕ) (r : R_121.S prm) : Good prm n r := by
  induction r using S_induction with
  | h0 => exact ⟨0, 1, 0, by simp, Commute.zero_left _, by simp⟩
  | hm a b c => exact good_mono prm n a b c
  | hadd r₁ r₂ h₁ h₂ =>
    obtain ⟨p₁, q₁, c₁, hq₁, hp₁, e₁⟩ := h₁
    obtain ⟨p₂, q₂, c₂, hq₂, hp₂, e₂⟩ := h₂
    refine ⟨p₁ + p₂, q₁ * q₂, Qx prm q₂ * c₁ + Qx prm q₁ * c₂,
      by rw [eval_mul]; exact mul_ne_zero hq₁ hq₂, hp₁.add_left hp₂, ?_⟩
    have f₁ : Qx prm (q₁ * q₂) * r₁ = Qx prm q₂ * (Qx prm q₁ * r₁) := by
      rw [map_mul, Qx_comm, mul_assoc]
    have f₂ : Qx prm (q₁ * q₂) * r₂ = Qx prm q₁ * (Qx prm q₂ * r₂) := by
      rw [map_mul, mul_assoc]
    have f₃ : Qx prm q₂ * (Qx prm q₁ * p₁) = Qx prm q₁ * Qx prm q₂ * p₁ := by
      rw [← mul_assoc, Qx_comm prm q₂ q₁]
    rw [mul_add, f₁, f₂, e₁, e₂, map_mul, mul_add, mul_add, f₃]
    noncomm_ring

/-- **Key lemma**: no `t` with `s = Dⁿ t ≠ 0`, `Dⁿ s = 0` and `t ∈ S s`. -/
theorem false_of_mem {M : Type*} [AddCommGroup M] [Module (R_121.S prm) M] {n : ℕ} {t : M}
    (hs : D prm ^ n • t ≠ 0) (h2 : D prm ^ n • D prm ^ n • t = 0) {r : R_121.S prm}
    (hr : r • D prm ^ n • t = t) : False := by
  obtain ⟨p, q, c, hq, hp, e⟩ := good_all prm n r
  have hpD : Commute p (D prm ^ n) := hp.pow_right n
  have h1 : Qx prm q • t = Qx prm q • p • D prm ^ n • t := by
    conv_lhs => rw [← hr]
    rw [← mul_smul, e, add_smul, mul_smul c, h2, smul_zero, add_zero, mul_smul]
  have hqv : Qx prm q • (t - p • D prm ^ n • t) = 0 := by rw [smul_sub, h1, sub_self]
  have hDv : D prm ^ n • D prm ^ n • (t - p • D prm ^ n • t) = 0 := by
    rw [smul_sub, smul_sub, h2, ← mul_smul (D prm ^ n) p, ← hpD.eq, mul_smul, h2]
    simp
  have hcop : IsCoprime q ((X - C 1) ^ (n + n)) :=
    (((irreducible_X_sub_C (1 : prm.k)).coprime_iff_not_dvd.mpr
      (by rw [dvd_iff_isRoot]; exact hq)).pow_left).symm
  obtain ⟨α, β, hαβ⟩ := hcop
  have hv : t - p • D prm ^ n • t = 0 := by
    have key : Qx prm α * Qx prm q + Qx prm β * (D prm ^ n * D prm ^ n) = 1 := by
      rw [← pow_add, ← Qx_X_sub_one, ← map_pow, ← map_mul, ← map_mul, ← map_add, hαβ, map_one]
    have h1 : (1 : R_121.S prm) • (t - p • D prm ^ n • t) =
        (Qx prm α * Qx prm q + Qx prm β * (D prm ^ n * D prm ^ n)) • (t - p • D prm ^ n • t) := by
      rw [key]
    rw [one_smul, add_smul, mul_smul, mul_smul, mul_smul, hqv, hDv, smul_zero, smul_zero,
      add_zero] at h1
    exact h1
  have htp : t = p • D prm ^ n • t := sub_eq_zero.mp hv
  apply hs
  calc D prm ^ n • t = D prm ^ n • p • D prm ^ n • t := by conv_lhs => rw [htp]
    _ = p • D prm ^ n • D prm ^ n • t := by rw [← mul_smul (D prm ^ n) p, ← hpD.eq, mul_smul]
    _ = 0 := by rw [h2, smul_zero]

/-! ## The module `Hom_ℤ(S, k)` and the functionals `φ_m` -/

/-- `Hom_ℤ(S, k)`, a left `S`-module via `(s φ)(r) = φ(r s)`. -/
def V : Type u := R_121.S prm →+ prm.k

noncomputable instance : AddCommGroup (V prm) := inferInstanceAs (AddCommGroup (R_121.S prm →+ prm.k))

/-- The right-regular representation on `Hom_ℤ(S, k)`. -/
noncomputable def rho : R_121.S prm →+* AddMonoid.End (V prm) where
  toFun s := AddMonoidHom.mk' (fun (φ : R_121.S prm →+ prm.k) => φ.comp (AddMonoidHom.mulRight s))
    (fun _ _ => rfl)
  map_one' := by
    refine AddMonoidHom.ext fun (φ : R_121.S prm →+ prm.k) => AddMonoidHom.ext fun r => ?_
    change φ (r * 1) = φ r
    rw [mul_one]
  map_mul' s t := by
    refine AddMonoidHom.ext fun (φ : R_121.S prm →+ prm.k) => AddMonoidHom.ext fun r => ?_
    change φ (r * (s * t)) = φ (r * s * t)
    rw [mul_assoc]
  map_zero' := by
    refine AddMonoidHom.ext fun (φ : R_121.S prm →+ prm.k) => AddMonoidHom.ext fun r => ?_
    change φ (r * 0) = 0
    rw [mul_zero, map_zero]
  map_add' s t := by
    refine AddMonoidHom.ext fun (φ : R_121.S prm →+ prm.k) => AddMonoidHom.ext fun r => ?_
    change φ (r * (s + t)) = φ (r * s) + φ (r * t)
    rw [mul_add, map_add]

noncomputable instance : Module (R_121.S prm) (V prm) := Module.compHom (V prm) (rho prm)

lemma smul_apply (s : R_121.S prm) (φ : V prm) (r : R_121.S prm) :
    (show R_121.S prm →+ prm.k from s • φ) r = (show R_121.S prm →+ prm.k from φ) (r * s) := rfl

/-- `φ_w(c y^b x^a) = [b = 0] c w(a)`. -/
noncomputable def phiW (w : ℤ → prm.k) : R_121.S prm →+ prm.k :=
  liftNC (MonoidAlgebra.liftNC (AddMonoidHom.id prm.k)
    (fun m : Multiplicative ℤ => if m = 1 then (1 : prm.k) else 0)) (fun a => w (toAdd a))

lemma phiW_mono (w : ℤ → prm.k) (a b : ℤ) (c : prm.k) :
    phiW prm w (mono prm a b c) = (if b = 0 then c else 0) * w a := by
  simp only [phiW, mono, liftNC_single, MonoidAlgebra.liftNC_single, AddMonoidHom.id_apply,
    toAdd_ofAdd]
  congr 1
  by_cases hb : b = 0
  · subst hb; simp
  · simp [hb, ← ofAdd_zero]

lemma phiW_mul_x (w w' : ℤ → prm.k) (hw : ∀ a, w (a + 1) - w a = w' a) (r : R_121.S prm) :
    phiW prm w (r * R_121.Sx prm) - phiW prm w r = phiW prm w' r := by
  induction r using S_induction with
  | h0 => simp
  | hadd r₁ r₂ h₁ h₂ => rw [add_mul, map_add, map_add, map_add, ← h₁, ← h₂]; abel
  | hm a b c =>
    rw [Sx_eq, mono_mul, mul_zero, Lam_zero, mul_one, mul_one, add_zero, phiW_mono, phiW_mono,
      phiW_mono, ← hw, mul_sub]

lemma phiW_zero : phiW prm (fun _ => 0) = 0 := by
  refine AddMonoidHom.ext fun r => ?_
  induction r using S_induction with
  | h0 => simp
  | hadd r₁ r₂ h₁ h₂ => rw [map_add, h₁, h₂]; simp
  | hm a b c => rw [phiW_mono, mul_zero]; rfl

/-- The weights `a ↦ (a choose m)`. -/
noncomputable def wt (m : ℕ) (a : ℤ) : prm.k := ((Ring.choose a m : ℤ) : prm.k)

/-- `φ_m ∈ V`. -/
noncomputable def phi (m : ℕ) : V prm := phiW prm (wt prm m)

lemma D_smul_phi_succ (m : ℕ) : D prm • phi prm (m + 1) = phi prm m := by
  refine AddMonoidHom.ext fun r => ?_
  rw [smul_apply]
  change phiW prm (wt prm (m + 1)) (r * (R_121.Sx prm - 1)) = phiW prm (wt prm m) r
  rw [mul_sub, mul_one, map_sub]
  refine phiW_mul_x prm _ _ (fun a => ?_) r
  simp only [wt, Ring.choose_succ_succ, Int.cast_add, add_sub_cancel_right]

lemma D_smul_phi_zero : D prm • phi prm 0 = 0 := by
  refine AddMonoidHom.ext fun r => ?_
  rw [smul_apply]
  change phiW prm (wt prm 0) (r * (R_121.Sx prm - 1)) = 0
  rw [mul_sub, mul_one, map_sub]
  have := phiW_mul_x prm (wt prm 0) (fun _ => 0) (fun a => by simp [wt]) r
  rw [this, phiW_zero]
  rfl

lemma phi_zero_ne_zero : phi prm 0 ≠ 0 := by
  intro h
  have h1 : phiW prm (wt prm 0) (mono prm 0 0 1) = 0 := by
    change (show R_121.S prm →+ prm.k from phi prm 0) _ = 0
    rw [h]; rfl
  rw [phiW_mono] at h1
  simp [wt] at h1

omit prm in
/-- A module with an infinite `d`-chain `g` (`d g(m+1) = g m`, `d g 0 = 0`, `g 0 ≠ 0`) has a
submodule without maximal submodules, provided no module has `t` with `s = dⁿ t ≠ 0`, `dⁿ s = 0`,
`t ∈ A s`. -/
theorem not_P_148_left_of_chain {A : Type u} [Ring A] {W : Type u} [AddCommGroup W] [Module A W]
    (d : A) (φ : ℕ → W) (hsucc : ∀ m, d • φ (m + 1) = φ m) (hzero : d • φ 0 = 0) (hφ0 : φ 0 ≠ 0)
    (hkey : ∀ (Q : Type u) [AddCommGroup Q] [Module A Q] (n : ℕ) (t : Q), d ^ n • t ≠ 0 →
      d ^ n • d ^ n • t = 0 → ∀ r : A, r • d ^ n • t ≠ t) :
    ¬ P_148.left A := by
  intro h
  let M : Submodule A W := Submodule.span A (Set.range φ)
  let g : ℕ → M := fun m => ⟨φ m, Submodule.subset_span ⟨m, rfl⟩⟩
  have hsucc' : ∀ m, d • g (m + 1) = g m := fun m => Subtype.ext (hsucc m)
  have hzero' : d • g 0 = 0 := Subtype.ext hzero
  have hpow : ∀ k m, d ^ k • g (m + k) = g m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih => intro m; rw [pow_succ, mul_smul, ← add_assoc, hsucc', ih]
  have hkill : ∀ m, d ^ (m + 1) • g m = 0 := by
    intro m
    have := hpow m 0
    rw [zero_add] at this
    rw [pow_succ', mul_smul, this, hzero']
  have hnt : Nontrivial M := ⟨⟨g 0, 0, fun h0 => hφ0 (congrArg Subtype.val h0)⟩⟩
  obtain ⟨N, hN⟩ := h M hnt
  obtain ⟨m, hm⟩ : ∃ m, g m ∉ N := by
    by_contra hall
    push Not at hall
    refine hN.1 (eq_top_iff.mpr fun z _ => ?_)
    have hle : M ≤ N.map M.subtype := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact ⟨g k, hall k, rfl⟩)
    obtain ⟨z', hz', hzz⟩ := hle z.property
    rwa [show z' = z from Subtype.ext hzz] at hz'
  have hS : IsSimpleModule A (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  set n := m + 1
  set t : M ⧸ N := Submodule.Quotient.mk (g (m + n))
  have hs : d ^ n • t = Submodule.Quotient.mk (g m) := by
    rw [← Submodule.Quotient.mk_smul, hpow]
  have hs0 : d ^ n • t ≠ 0 := by
    rw [hs]
    intro h0
    exact hm ((Submodule.Quotient.mk_eq_zero N).mp h0)
  have h2 : d ^ n • d ^ n • t = 0 := by
    rw [hs, ← Submodule.Quotient.mk_smul, hkill, Submodule.Quotient.mk_zero]
  have htop : Submodule.span A {d ^ n • t} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left
      (fun hb => hs0 (Submodule.span_singleton_eq_bot.mp hb))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : t ∈ _)
  exact hkey _ n t hs0 h2 r hr

/-- **The quantum torus `S` is not a left max ring.** -/
theorem not_P_148_left_S : ¬ P_148.left (R_121.S prm) :=
  not_P_148_left_of_chain (D prm) (phi prm) (D_smul_phi_succ prm) (D_smul_phi_zero prm)
    (phi_zero_ne_zero prm) (fun _ _ _ _ _ hs h2 _ hr => false_of_mem prm hs h2 hr)

end R_121.Max

/-- **`RING_000121` is not a left max ring**: a left max skew group ring `S ∗ {1, h}` would make
the quantum torus `S` left max (`SkewGroupMax.P_148_left_of_skewMonoidAlgebra`), which it is not
(`R_121.Max.not_P_148_left_S`). -/
@[dart_ring_property]
theorem not_P_148_left_R_121 (prm : R_121.Param.{u}) : ¬ P_148.left (R_121 prm) :=
  fun h => R_121.Max.not_P_148_left_S prm
    (SkewGroupMax.P_148_left_of_skewMonoidAlgebra
      (G := Multiplicative (ZMod 2)) (S := R_121.S prm) h)

/-- **`RING_000121` is not a right max ring**: it has an involution (`P_163_R_121`), so it is
isomorphic to its opposite. -/
@[dart_ring_property]
theorem not_P_148_right_R_121 (prm : R_121.Param.{u}) : ¬ P_148.right (R_121 prm) := by
  intro h
  obtain ⟨_⟩ := P_163_R_121 prm
  exact not_P_148_left_R_121 prm (P_148.well_defined (starRingEquiv (R := R_121 prm)).symm h)

end DartLean
