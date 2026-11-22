module

public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_210.Maps
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000210` is not coherent (`PROP_000087`)

The retraction `ρ : A → T`
alone suffices for the one ideal that matters, `I = (X, Y)A`, so no flatness is needed.

If `A` were coherent, `I` would be finitely presented and its syzygy module
`Syz = {(a, b) ∈ A² : aX + bY = 0}` finitely generated, say by `S`.  Push everything through
`Θ = Φ ∘ ρ : A → K[t, t⁻¹][ε]` (dual numbers; `Φ : X ↦ 0, Y ↦ ε, Z ↦ t` on `T ⊆ K[X, Y, Z][Z⁻¹]`):

* for `(a, b) ∈ Syz`, `Θ(a)` has no `ε`-free part (apply `X ↦ ε, Y ↦ 0` to `aX + bY = 0`);
* so `Θ(c · a)_ε = Θ(c)_0 · Θ(a)_ε`, and `Θ(c)_0 ∈ K[t]` (the `(0,0)`-part of `T` is `K[Z]`);
* hence every `Θ(a)_ε`, `(a, b) ∈ Syz`, lies in the `K[t]`-span of the finitely many `Θ(s₀)_ε`,
  `s ∈ S`, whose denominators are bounded by some `t^N`;
* but `(Y/Zⁿ, −X/Zⁿ) ∈ Syz` has `Θ(Y/Zⁿ)_ε = t⁻ⁿ` for every `n`. -/

namespace R_210

open R_210 MvPolynomial

variable (prm : R_210.Param.{u})

/-- `K[t, t⁻¹]`. -/
noncomputable abbrev Lau : Type u := LaurentPolynomial (R_210.K prm)

/-- The dual numbers `K[t, t⁻¹][ε]`. -/
noncomputable abbrev Dual : Type u := TrivSqZeroExt (Lau prm) (Lau prm)

/-- `ε`. -/
noncomputable abbrev eps : Dual prm := TrivSqZeroExt.inr 1

/-- `K[X, Y, Z][Z⁻¹] → K[t, t⁻¹][ε]`, `X ↦ a`, `Y ↦ b`, `Z ↦ t`. -/
noncomputable def dualEval (a b : Dual prm) : ZLoc prm →+* Dual prm :=
  IsLocalization.lift (M := zMonoid prm)
    (g := eval₂Hom ((TrivSqZeroExt.inlHom (Lau prm) (Lau prm)).comp LaurentPolynomial.C)
      ![a, b, TrivSqZeroExt.inl (LaurentPolynomial.T 1)]) (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow, eval₂Hom_X']
      exact ((LaurentPolynomial.isUnit_T 1).map
        (TrivSqZeroExt.inlHom (Lau prm) (Lau prm))).pow n)

theorem dualEval_algebraMap (a b : Dual prm) (p : Poly prm) :
    dualEval prm a b (algebraMap _ _ p) = eval₂Hom ((TrivSqZeroExt.inlHom (Lau prm) (Lau prm)).comp
      LaurentPolynomial.C) ![a, b, TrivSqZeroExt.inl (LaurentPolynomial.T 1)] p :=
  IsLocalization.lift_eq _ _

theorem fst_dualEval (a b : Dual prm) (ha : a.fst = 0) (hb : b.fst = 0) (l : ZLoc prm) :
    (dualEval prm a b l).fst = zLocEval prm l := by
  have : (TrivSqZeroExt.fstHom (Lau prm) (Lau prm) (Lau prm)).toRingHom.comp (dualEval prm a b)
      = zLocEval prm := by
    refine IsLocalization.ringHom_ext (zMonoid prm) (MvPolynomial.ringHom_ext (fun c ↦ ?_)
      (fun i ↦ ?_))
    · simp [dualEval_algebraMap, zLocEval_algebraMap]
    · fin_cases i <;> simp [dualEval_algebraMap, zLocEval_algebraMap, ha, hb]
  exact DFunLike.congr_fun this l

/-- `Θ = Φ ∘ ρ`, `Φ : X ↦ 0, Y ↦ ε`. -/
noncomputable def theta : R_210 prm →+* Dual prm :=
  (dualEval prm 0 (eps prm)).comp ((toZLocHom prm).comp (rho prm))

/-- `Θ' = Φ' ∘ ρ`, `Φ' : X ↦ ε, Y ↦ 0`. -/
noncomputable def theta' : R_210 prm →+* Dual prm :=
  (dualEval prm (eps prm) 0).comp ((toZLocHom prm).comp (rho prm))

theorem fst_theta (a : R_210 prm) :
    (theta prm a).fst = zLocEval prm (toZLocHom prm (rho prm a)) :=
  fst_dualEval prm _ _ rfl rfl _

theorem fst_theta' (a : R_210 prm) :
    (theta' prm a).fst = zLocEval prm (toZLocHom prm (rho prm a)) :=
  fst_dualEval prm _ _ rfl rfl _

theorem fst_theta_mem (a : R_210 prm) :
    (theta prm a).fst ∈ (Polynomial.toLaurent (R := R_210.K prm)).range := by
  rw [fst_theta]
  exact toZLocHom_mem prm _

theorem toZLocHom_Xelt : toZLocHom prm (Xelt prm) = algebraMap (Poly prm) (ZLoc prm) (X 0) :=
  toZLoc_eq prm (zLocToFrac_algebraMap _ _)

theorem toZLocHom_Yelt : toZLocHom prm (Yelt prm) = algebraMap (Poly prm) (ZLoc prm) (X 1) :=
  toZLoc_eq prm (zLocToFrac_algebraMap _ _)

theorem theta_ofT (t : R_210.T prm) :
    theta prm (ofT prm t) = dualEval prm 0 (eps prm) (toZLocHom prm t) := by
  simp [theta]

theorem theta'_ofT (t : R_210.T prm) :
    theta' prm (ofT prm t) = dualEval prm (eps prm) 0 (toZLocHom prm t) := by
  simp [theta']

/-- `Y/Zⁿ ∈ T`. -/
noncomputable def yDivT (n : ℕ) : R_210.T prm := tMk prm (yDiv prm n) (yDiv_mem prm n)

/-- `X/Zⁿ ∈ T`. -/
noncomputable def xDivT (n : ℕ) : R_210.T prm := tMk prm (xDiv prm n) (xDiv_mem prm n)

theorem toZLocHom_yDivT (n : ℕ) : toZLocHom prm (yDivT prm n)
    = IsLocalization.mk' (ZLoc prm) (X 1 : Poly prm)
      (⟨X 2 ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩ : zMonoid prm) := by
  refine toZLoc_eq prm ?_
  rw [yDivT, tHom_tMk, yDiv, eq_div_iff (pow_ne_zero n (Zg_ne_zero prm))]
  simp only [Yg, Zg, gen]
  rw [← map_pow, ← zLocToFrac_algebraMap prm (X 2 ^ n), ← map_mul, IsLocalization.mk'_spec,
    zLocToFrac_algebraMap]

theorem theta_yDivT (n : ℕ) :
    theta prm (ofT prm (yDivT prm n)) = TrivSqZeroExt.inr (LaurentPolynomial.T (-(n : ℤ))) := by
  rw [theta_ofT, toZLocHom_yDivT, dualEval, IsLocalization.lift_mk'_spec]
  simp only [eval₂Hom_X', map_pow]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, LaurentPolynomial.T_pow,
    ← LaurentPolynomial.T_add]
  simp

/-- `T(-1)` is not a polynomial. -/
theorem T_neg_one_notMem_range :
    (LaurentPolynomial.T (-1) : Lau prm) ∉ (Polynomial.toLaurent (R := R_210.K prm)).range := by
  rintro ⟨p, hp⟩
  have h1 : Polynomial.toLaurent (p * Polynomial.X) = Polynomial.toLaurent (1 : Polynomial (R_210.K prm)) := by
    rw [map_mul, hp, Polynomial.toLaurent_X, ← LaurentPolynomial.T_add, map_one]
    simp
  have h2 : Polynomial.X * p = 1 := by rw [mul_comm]; exact Polynomial.toLaurent_injective h1
  exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one p h2)

/-- `X ∈ A`. -/
noncomputable abbrev xA : R_210 prm := ofT prm (Xelt prm)

/-- `Y ∈ A`. -/
noncomputable abbrev yA : R_210 prm := ofT prm (Yelt prm)

/-- `(a, b) ↦ aX + bY`. -/
noncomputable def synL : (Fin 2 → R_210 prm) →ₗ[R_210 prm] R_210 prm :=
  Fintype.linearCombination (R_210 prm) ![xA prm, yA prm]

theorem synL_apply (w : Fin 2 → R_210 prm) : synL prm w = w 0 * xA prm + w 1 * yA prm := by
  simp [synL, Fintype.linearCombination_apply, Fin.sum_univ_two]

/-- **`Θ(a)` has no `ε`-free part for a syzygy `(a, b)` of `(X, Y)`.** -/
theorem fst_theta_of_mem_ker {w : Fin 2 → R_210 prm} (hw : w ∈ LinearMap.ker (synL prm)) :
    (theta prm (w 0)).fst = 0 := by
  rw [LinearMap.mem_ker, synL_apply] at hw
  have h' := congrArg (theta' prm) hw
  rw [map_add, map_mul, map_mul, map_zero, theta'_ofT, theta'_ofT,
    toZLocHom_Xelt, toZLocHom_Yelt, dualEval_algebraMap, dualEval_algebraMap] at h'
  simp only [eval₂Hom_X', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero] at h'
  have h'' := congrArg TrivSqZeroExt.snd h'
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_zero, smul_eq_mul, mul_one] at h''
  rw [fst_theta, ← fst_theta' prm]
  simpa using h''

theorem snd_theta_mul {a b : R_210 prm} (hb : (theta prm b).fst = 0) :
    ∃ p : Polynomial (R_210.K prm), (theta prm (a * b)).snd = p • (theta prm b).snd := by
  obtain ⟨p, hp⟩ := fst_theta_mem prm a
  refine ⟨p, ?_⟩
  rw [map_mul, TrivSqZeroExt.snd_mul, hb, ← hp, Algebra.smul_def (p : Polynomial (R_210.K prm)),
    LaurentPolynomial.algebraMap_eq_toLaurent]
  simp

/-- The `K[t]`-span of the `ε`-parts of a finite set of syzygies. -/
noncomputable def epsSpan (S : Finset (Fin 2 → R_210 prm)) :
    Submodule (Polynomial (R_210.K prm)) (Lau prm) :=
  Submodule.span (Polynomial (R_210.K prm))
    ((fun w : Fin 2 → R_210 prm ↦ (theta prm (w 0)).snd) '' (S : Set (Fin 2 → R_210 prm)))

theorem snd_mem_epsSpan {S : Finset (Fin 2 → R_210 prm)}
    (hS : Submodule.span (R_210 prm) (S : Set (Fin 2 → R_210 prm)) = LinearMap.ker (synL prm))
    {w : Fin 2 → R_210 prm} (hw : w ∈ LinearMap.ker (synL prm)) :
    (theta prm (w 0)).snd ∈ epsSpan prm S := by
  let M : Submodule (R_210 prm) (Fin 2 → R_210 prm) :=
    { carrier := {w | w ∈ LinearMap.ker (synL prm) ∧ (theta prm (w 0)).snd ∈ epsSpan prm S}
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨Submodule.add_mem _ hx hy, ?_⟩
        rw [Pi.add_apply, map_add, TrivSqZeroExt.snd_add]
        exact Submodule.add_mem _ hx' hy'
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      smul_mem' := by
        rintro a x ⟨hx, hx'⟩
        refine ⟨Submodule.smul_mem _ a hx, ?_⟩
        obtain ⟨p, hp⟩ := snd_theta_mul prm (a := a) (fst_theta_of_mem_ker prm hx)
        rw [Pi.smul_apply, smul_eq_mul, hp]
        exact Submodule.smul_mem _ p hx' }
  have hle : Submodule.span (R_210 prm) (S : Set (Fin 2 → R_210 prm)) ≤ M := by
    refine Submodule.span_le.mpr fun x hx ↦ ⟨?_, Submodule.subset_span ⟨x, hx, rfl⟩⟩
    rw [← hS]
    exact Submodule.subset_span hx
  rw [← hS] at hw
  exact (hle hw).2

/-- **Bounded denominators**: some `t^N` clears every element of `epsSpan S`. -/
theorem exists_bound_epsSpan (S : Finset (Fin 2 → R_210 prm)) :
    ∃ N : ℕ, ∀ l ∈ epsSpan prm S,
      ∃ p : Polynomial (R_210.K prm), Polynomial.toLaurent p = l * LaurentPolynomial.T (N : ℤ) := by
  choose nf f' hf' using fun w : Fin 2 → R_210 prm ↦
    LaurentPolynomial.exists_T_pow (theta prm (w 0)).snd
  refine ⟨S.sup nf, fun l hl ↦ ?_⟩
  let W : Submodule (Polynomial (R_210.K prm)) (Lau prm) :=
    { carrier := {l | ∃ p, Polynomial.toLaurent p = l * LaurentPolynomial.T ((S.sup nf : ℕ) : ℤ)}
      add_mem' := by
        rintro a b ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, by rw [map_add, hp, hq, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨p, hp⟩
        refine ⟨c * p, ?_⟩
        rw [map_mul, hp, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, mul_assoc] }
  have hJW : epsSpan prm S ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle : nf w ≤ S.sup nf := Finset.le_sup (f := nf) hw
    change ∃ p : Polynomial (R_210.K prm), Polynomial.toLaurent p
      = (theta prm (w 0)).snd * LaurentPolynomial.T ((S.sup nf : ℕ) : ℤ)
    refine ⟨f' w * Polynomial.X ^ (S.sup nf - nf w), ?_⟩
    rw [map_mul, hf', Polynomial.toLaurent_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
    congr 2
    push_cast [hle]
    ring
  exact hJW hl

/-- The syzygies `(Y/Zⁿ, −X/Zⁿ)`. -/
theorem syz_mem_ker (n : ℕ) :
    ![ofT prm (yDivT prm n), -ofT prm (xDivT prm n)] ∈ LinearMap.ker (synL prm) := by
  rw [LinearMap.mem_ker, synL_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, xA, yA,
    ← map_mul, ← map_neg, ← map_add]
  rw [map_eq_zero_iff _ (ofT_injective prm)]
  refine tHom_injective prm ?_
  simp only [map_add, map_neg, map_mul, map_zero, yDivT, xDivT, tHom_tMk, Xelt, Yelt,
    R_210.xDiv, R_210.yDiv]
  ring

/-- **The syzygy module of `(X, Y)` in `A` is not finitely generated.** -/
theorem not_fg_ker_synL : ¬ (LinearMap.ker (synL prm)).FG := by
  rintro ⟨S, hS⟩
  obtain ⟨N, hN⟩ := exists_bound_epsSpan prm S
  obtain ⟨p, hp⟩ := hN _ (snd_mem_epsSpan prm hS (syz_mem_ker prm (N + 1)))
  simp only [Fin.isValue, Matrix.cons_val_zero, theta_yDivT, TrivSqZeroExt.snd_inr] at hp
  rw [← LaurentPolynomial.T_add] at hp
  refine T_neg_one_notMem_range prm ⟨p, ?_⟩
  rw [hp]
  congr 1
  push_cast
  ring

end R_210

/-- **`RING_000210` is not coherent** (`PROP_000087`). -/
@[dart_ring_property]
theorem not_P_87_left_R_210 (prm : R_210.Param.{u}) : ¬ P_87.left (R_210 prm) := by
  intro h
  set L := R_210.synL prm
  set K : Ideal (R_210 prm) := LinearMap.range L with hK
  have hKfg : K.FG := by
    rw [hK, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  have := h K hKfg
  refine R_210.not_fg_ker_synL prm ?_
  simpa [LinearMap.ker_rangeRestrict] using
    Module.FinitePresentation.fg_ker L.rangeRestrict L.surjective_rangeRestrict

end DartLean
