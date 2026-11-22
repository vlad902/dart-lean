module

public import DartLean.Slop.Rings.R_210.AtomicClosureLift
public import DartLean.Slop.Rings.R_210.BaseRing
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

namespace DartLean

universe u

/-! # Maps out of `RING_000210` and its units

For DaRT's `T = K[Z, {X/Zⁿ, Y/Zⁿ}]` and `A = 𝒜^∞(T) = R_210`:

* `R_210.isUnit_T_iff` / `R_210.exists_const_of_isUnit` — `U(T) = U(A) = K^*`
  (Roitman Thm 3.3(2) for `U(A) = U(T)`).
* `R_210.phi0 : T → K[t]`, `X/Zⁿ, Y/Zⁿ ↦ 0`, `Z ↦ t` — surjective.  Built by restricting the
  evaluation `K[X, Y, Z][Z⁻¹] → K[t, t⁻¹]` (`X, Y ↦ 0`, `Z ↦ t`) to `T` and noticing it lands in
  `K[t]` (the `(0,0)`-part of `T` in the `X, Y`-degrees is `K[Z]`).
* `R_210.rho : A → T`, the retraction `X_s ↦ 1` (`Roitman.retraction`), and
  `R_210.pi0 = phi0 ∘ rho : A → K[t]`, surjective with `X ↦ 0`, `Z ↦ t`.
-/

namespace R_210

open MvPolynomial

variable (prm : R_210.Param.{u})

/-- The powers of `Z` in `K[X, Y, Z]`. -/
noncomputable abbrev zMonoid : Submonoid (Poly prm) := Submonoid.powers (X 2)

/-- `K[X, Y, Z][Z⁻¹]`. -/
noncomputable abbrev ZLoc : Type u := Localization (zMonoid prm)

theorem isUnit_algebraMap_zMonoid (y : zMonoid prm) :
    IsUnit (algebraMap (Poly prm) (Frac prm) y) := by
  refine isUnit_iff_ne_zero.mpr ?_
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  obtain ⟨n, hn⟩ := y.property
  rw [← hn]
  exact pow_ne_zero _ (X_ne_zero 2)

/-- `K[X, Y, Z][Z⁻¹] → K(X, Y, Z)`. -/
noncomputable def zLocToFrac : ZLoc prm →+* Frac prm :=
  IsLocalization.lift (M := zMonoid prm) (isUnit_algebraMap_zMonoid prm)

theorem zLocToFrac_algebraMap (p : Poly prm) :
    zLocToFrac prm (algebraMap (Poly prm) (ZLoc prm) p) = algebraMap (Poly prm) (Frac prm) p :=
  IsLocalization.lift_eq _ _

theorem zMonoid_le : zMonoid prm ≤ nonZeroDivisors (Poly prm) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero 2)

theorem zLocToFrac_injective : Function.Injective (zLocToFrac prm) := by
  refine (IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_
  rw [(IsLocalization.injective (ZLoc prm) (zMonoid_le prm)).eq_iff,
    (IsFractionRing.injective (Poly prm) (Frac prm)).eq_iff]

/-- The evaluation `K[X, Y, Z][Z⁻¹] → K[t, t⁻¹]`, `X, Y ↦ 0`, `Z ↦ t`. -/
noncomputable def zLocEval : ZLoc prm →+* LaurentPolynomial (K prm) :=
  IsLocalization.lift (M := zMonoid prm)
    (g := eval₂Hom LaurentPolynomial.C ![0, 0, LaurentPolynomial.T 1]) (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow, eval₂Hom_X']
      exact (LaurentPolynomial.isUnit_T 1).pow n)

theorem zLocEval_algebraMap (p : Poly prm) :
    zLocEval prm (algebraMap (Poly prm) (ZLoc prm) p)
      = eval₂Hom LaurentPolynomial.C ![0, 0, LaurentPolynomial.T 1] p :=
  IsLocalization.lift_eq _ _

/-- The subring of `K(X, Y, Z)` of elements `ι l` with `l` evaluating into `K[t]`. -/
noncomputable def goodSubring : Subring (Frac prm) :=
  ((Polynomial.toLaurent (R := K prm)).range.comap (zLocEval prm)).map (zLocToFrac prm)

theorem mk'_mem_goodSubring (i : Fin 3) (hi : i ≠ 2) (n : ℕ) :
    zLocToFrac prm (IsLocalization.mk' (ZLoc prm) (X i : Poly prm)
      (⟨X 2 ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩ : zMonoid prm)) ∈ goodSubring prm := by
  refine ⟨_, ⟨0, ?_⟩, rfl⟩
  rw [map_zero, eq_comm]
  change zLocEval prm _ = 0
  rw [zLocEval, IsLocalization.lift_mk'_spec, mul_zero]
  fin_cases i
  · simp
  · simp
  · exact absurd rfl hi

theorem baseSubring_le_goodSubring : baseSubring prm ≤ goodSubring prm := by
  refine Subring.closure_le.mpr ?_
  have hdiv : ∀ (i : Fin 3) (n : ℕ), gen prm i / Zg prm ^ n
      = zLocToFrac prm (IsLocalization.mk' (ZLoc prm) (X i : Poly prm)
        (⟨X 2 ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩ : zMonoid prm)) := by
    intro i n
    rw [div_eq_iff (pow_ne_zero n (Zg_ne_zero prm))]
    simp only [Zg, gen]
    rw [← map_pow, ← zLocToFrac_algebraMap prm (X 2 ^ n), ← map_mul, IsLocalization.mk'_spec,
      zLocToFrac_algebraMap]
  rintro _ (⟨c, rfl⟩ | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩)
  · refine ⟨algebraMap _ _ (C c), ⟨Polynomial.C c, ?_⟩, zLocToFrac_algebraMap _ _⟩
    rw [zLocEval_algebraMap]
    simp [Polynomial.toLaurent_C]
  · refine ⟨algebraMap _ _ (X 2), ⟨Polynomial.X, ?_⟩, zLocToFrac_algebraMap _ _⟩
    rw [zLocEval_algebraMap]
    simp [Polynomial.toLaurent_X]
  · rw [xDiv]
    exact hdiv 0 n ▸ mk'_mem_goodSubring prm 0 (by decide) n
  · rw [yDiv]
    exact hdiv 1 n ▸ mk'_mem_goodSubring prm 1 (by decide) n

/-- For `t ∈ T`, a preimage in `K[X, Y, Z][Z⁻¹]` (unique by injectivity of `zLocToFrac`). -/
theorem exists_zLoc (t : R_210.T prm) :
    ∃ l : ZLoc prm, zLocToFrac prm l = R_210.tHom prm t ∧
      zLocEval prm l ∈ (Polynomial.toLaurent (R := K prm)).range := by
  obtain ⟨l, hl, he⟩ := baseSubring_le_goodSubring prm (R_210.tHom_mem prm t)
  exact ⟨l, he, hl⟩

/-- The `K[X,Y,Z][Z⁻¹]`-preimage of `t ∈ T`. -/
noncomputable def toZLoc (t : R_210.T prm) : ZLoc prm := (exists_zLoc prm t).choose

theorem zLocToFrac_toZLoc (t : R_210.T prm) :
    zLocToFrac prm (toZLoc prm t) = R_210.tHom prm t := (exists_zLoc prm t).choose_spec.1

theorem toZLoc_eq {t : R_210.T prm} {l : ZLoc prm} (h : zLocToFrac prm l = R_210.tHom prm t) :
    toZLoc prm t = l :=
  zLocToFrac_injective prm ((zLocToFrac_toZLoc prm t).trans h.symm)

/-- `T → K[X, Y, Z][Z⁻¹]` as a ring hom. -/
noncomputable def toZLocHom : R_210.T prm →+* ZLoc prm where
  toFun := toZLoc prm
  map_one' := toZLoc_eq prm (by rw [map_one, map_one])
  map_mul' a b := toZLoc_eq prm (by rw [map_mul, map_mul, zLocToFrac_toZLoc, zLocToFrac_toZLoc])
  map_zero' := toZLoc_eq prm (by rw [map_zero, map_zero])
  map_add' a b := toZLoc_eq prm (by rw [map_add, map_add, zLocToFrac_toZLoc, zLocToFrac_toZLoc])

theorem toZLocHom_mem (t : R_210.T prm) :
    zLocEval prm (toZLocHom prm t) ∈ (Polynomial.toLaurent (R := K prm)).range :=
  (exists_zLoc prm t).choose_spec.2

/-- `K[t] ≅ (image of K[t] in K[t, t⁻¹])`. -/
noncomputable def polyEquivRange :
    Polynomial (K prm) ≃+* (Polynomial.toLaurent (R := K prm)).range :=
  RingEquiv.ofBijective (Polynomial.toLaurent (R := K prm)).rangeRestrict
    ⟨fun _ _ h ↦ Polynomial.toLaurent_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

end R_210

namespace R_210

open R_210 MvPolynomial

variable (prm : R_210.Param.{u})

/-- **`φ₀ : T → K[t]`, `X/Zⁿ, Y/Zⁿ ↦ 0`, `Z ↦ t`.** -/
noncomputable def phi0 : R_210.T prm →+* Polynomial (K prm) :=
  (polyEquivRange prm).symm.toRingHom.comp
    (((zLocEval prm).comp (toZLocHom prm)).codRestrict _ (toZLocHom_mem prm))

theorem toLaurent_phi0 (t : R_210.T prm) :
    Polynomial.toLaurent (phi0 prm t) = zLocEval prm (toZLocHom prm t) := by
  have h := (polyEquivRange prm).apply_symm_apply
    (((zLocEval prm).comp (toZLocHom prm)).codRestrict _ (toZLocHom_mem prm) t)
  exact congrArg Subtype.val h

theorem phi0_eq {t : R_210.T prm} {p : Polynomial (K prm)} {l : ZLoc prm}
    (hl : zLocToFrac prm l = tHom prm t) (hp : zLocEval prm l = Polynomial.toLaurent p) :
    phi0 prm t = p := by
  refine Polynomial.toLaurent_injective ?_
  rw [toLaurent_phi0, ← hp]
  exact congrArg _ (toZLoc_eq prm hl)

/-- The constant `c ∈ K`, as an element of `T`. -/
noncomputable def constT (c : K prm) : R_210.T prm := tMk prm (coeHom prm c) (coeHom_mem prm c)

/-- `constT` as a ring hom `K → T`. -/
noncomputable def constHom : K prm →+* R_210.T prm :=
  (coeHom prm).codRestrict (baseSubring prm) (coeHom_mem prm)

theorem constHom_apply (c : K prm) : constHom prm c = constT prm c := rfl

theorem constHom_injective : Function.Injective (constHom prm) := fun _ _ h ↦
  coeHom_injective prm (congrArg Subtype.val h)

@[simp] theorem phi0_constT (c : K prm) : phi0 prm (constT prm c) = Polynomial.C c :=
  phi0_eq prm (l := algebraMap _ _ (C c)) (zLocToFrac_algebraMap _ _)
    (by rw [zLocEval_algebraMap]; simp [Polynomial.toLaurent_C])

@[simp] theorem phi0_Zelt : phi0 prm (Zelt prm) = Polynomial.X :=
  phi0_eq prm (l := algebraMap _ _ (X 2)) (zLocToFrac_algebraMap _ _)
    (by rw [zLocEval_algebraMap]; simp [Polynomial.toLaurent_X])

@[simp] theorem phi0_Xelt : phi0 prm (Xelt prm) = 0 :=
  phi0_eq prm (l := algebraMap _ _ (X 0)) (zLocToFrac_algebraMap _ _)
    (by rw [zLocEval_algebraMap]; simp)

@[simp] theorem phi0_Yelt : phi0 prm (Yelt prm) = 0 :=
  phi0_eq prm (l := algebraMap _ _ (X 1)) (zLocToFrac_algebraMap _ _)
    (by rw [zLocEval_algebraMap]; simp)

/-- A section of `phi0`: `K[t] → T`, `t ↦ Z`. -/
noncomputable def phi0Section : Polynomial (K prm) →+* R_210.T prm :=
  Polynomial.eval₂RingHom (constHom prm) (Zelt prm)

theorem phi0_comp_section : (phi0 prm).comp (phi0Section prm) = RingHom.id _ := by
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · simp [phi0Section, constHom_apply]
  · simp [phi0Section]

theorem phi0_surjective : Function.Surjective (phi0 prm) := fun p ↦
  ⟨phi0Section prm p, by rw [← RingHom.comp_apply, phi0_comp_section, RingHom.id_apply]⟩

/-! ## Units -/

theorem monomial_eq_of_le {n : ℕ} {e : Fin 3 →₀ ℕ} (hle : e ≤ Finsupp.single 2 n) (c : K prm) :
    (monomial e c : Poly prm) = C c * X 2 ^ (e 2) := by
  have he : e = Finsupp.single 2 (e 2) := by
    refine Finsupp.ext fun j ↦ ?_
    fin_cases j
    · have := hle 0; simp at this ⊢; omega
    · have := hle 1; simp at this ⊢; omega
    · simp
  rw [C_mul_X_pow_eq_monomial, ← he]

theorem le_of_dvd_evZ {n k : ℕ} {e : Fin 3 →₀ ℕ} (hle : e ≤ Finsupp.single 2 n) {c : K prm}
    (hc : c ≠ 0) (hd : (X 2 : Poly prm) ^ k ∣ evZ prm (monomial e c)) : k ≤ e 2 := by
  rw [monomial_eq_of_le prm hle, map_mul, map_pow, evZ_C, evZ_X, ite_eq_left_iff.mpr (fun h => absurd rfl h),
    C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_dvd_monomial] at hd
  rcases hd with ⟨hd | hd, -⟩
  · exact absurd hd hc
  · simpa using hd 2

/-- **`U(T) = K^*`.** -/
theorem exists_const_of_isUnit_T {t : R_210.T prm} (ht : IsUnit t) :
    ∃ c : K prm, t = constT prm c := by
  obtain ⟨w, hw⟩ := ht.exists_right_inv
  obtain ⟨k, g, hg, hgd⟩ := exists_num prm (tHom_mem prm t)
  obtain ⟨l, h, hh, hhd⟩ := exists_num prm (tHom_mem prm w)
  have hinj := IsFractionRing.injective (Poly prm) (Frac prm)
  have htw : tHom prm t * tHom prm w = 1 := by rw [← map_mul, hw, map_one]
  have key : g * h = monomial (Finsupp.single 2 (k + l)) (1 : K prm) := by
    refine hinj ?_
    rw [← X_pow_eq_monomial, map_mul, ← hg, ← hh, pow_add, map_mul]
    calc tHom prm t * algebraMap (Poly prm) (Frac prm) (X 2 ^ k) *
          (tHom prm w * algebraMap (Poly prm) (Frac prm) (X 2 ^ l))
        = (tHom prm t * tHom prm w) * (algebraMap (Poly prm) (Frac prm) (X 2 ^ k) *
          algebraMap (Poly prm) (Frac prm) (X 2 ^ l)) := by ring
      _ = _ := by rw [htw, one_mul]
  obtain ⟨e₁, e₂, a₁, a₂, hsum, hprod, rfl, rfl⟩ :=
    Roitman.eq_monomial_of_mul_eq_monomial one_ne_zero key
  have hle₁ : e₁ ≤ Finsupp.single 2 (k + l) := hsum ▸ le_self_add
  have hle₂ : e₂ ≤ Finsupp.single 2 (k + l) := hsum ▸ le_add_self
  have ha₁ : a₁ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have ha₂ : a₂ ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have h1 := le_of_dvd_evZ prm hle₁ ha₁ hgd
  have h2 := le_of_dvd_evZ prm hle₂ ha₂ hhd
  have h3 : e₁ 2 + e₂ 2 = k + l := by
    have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) hsum
    simpa using this
  have hk : e₁ 2 = k := by omega
  refine ⟨a₁, tHom_injective prm ?_⟩
  refine mul_right_cancel₀ (pow_ne_zero k (Zg_ne_zero prm)) ?_
  have hZ : algebraMap (Poly prm) (Frac prm) (X 2 ^ k) = Zg prm ^ k := by rw [map_pow]; rfl
  rw [← hZ, hg, monomial_eq_of_le prm hle₁, hk, map_mul]
  rfl

/-- **`U(A) = K^*`** (Roitman, Thm 3.3(2): `U(𝒜^∞(T)) = U(T)`). -/
theorem exists_const_of_isUnit {a : R_210 prm} (ha : IsUnit a) :
    ∃ c : K prm, a = ofT prm (constT prm c) := by
  obtain ⟨v, hv, rfl⟩ := Roitman.exists_ofStage_isUnit (R_210.T prm) 0 ha
  obtain ⟨c, rfl⟩ := exists_const_of_isUnit_T prm hv
  exact ⟨c, rfl⟩

/-! ## The retraction `ρ : A → T` and `π₀ : A → K[t]` -/

/-- **The retraction `ρ : A → T`** (`X_s ↦ 1` at every stage). -/
noncomputable def rho : R_210 prm →+* R_210.T prm := Roitman.retraction (R_210.T prm)

@[simp] theorem rho_ofT (t : R_210.T prm) : rho prm (ofT prm t) = t :=
  Roitman.retraction_toAtomicClosure _ t

theorem rho_surjective : Function.Surjective (rho prm) := Roitman.retraction_surjective _

/-- **`π₀ = φ₀ ∘ ρ : A → K[t]`**, surjective, `X ↦ 0`, `Z ↦ t`. -/
noncomputable def pi0 : R_210 prm →+* Polynomial (K prm) := (phi0 prm).comp (rho prm)

theorem pi0_surjective : Function.Surjective (pi0 prm) :=
  (phi0_surjective prm).comp (rho_surjective prm)

@[simp] theorem pi0_ofT (t : R_210.T prm) : pi0 prm (ofT prm t) = phi0 prm t := by
  simp [pi0]

end R_210

end DartLean
