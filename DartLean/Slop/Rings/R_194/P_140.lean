module

public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.Rings.R_194.Lemma22
public import Mathlib.FieldTheory.RatFunc.Degree

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000194` is **not** Nagata (`PROP_000140`, lacks)

Heitmann, *A locally Nagata PID that is not Nagata*, J. Pure Appl. Algebra **226** (2022) 106985,
Lemma 2.3: with `z = y^{1/p}`, the integral closure of `R` in `L = Frac(R)(z)` is not a finite
`R`-module.  Heitmann's proof builds the chain `R[z₁] ⊊ R[z₂] ⊊ ⋯` with `zᵢ₊₁ = (zᵢ − bᵢ^{1/p})/fᵢ`
(so `zᵢᵖ = yᵢ`) and uses Nakayama at each `R_(fᵢ)`.  The version formalized here replaces the chain
by a single linear functional: let `λ : L → Frac R` be the coordinate of `z` in the power basis
`1, z, …, z^{p-1}`.  Then `λ(zₙ) = 1/(f₀⋯fₙ₋₁)`, and every `zₙ` is integral over `R`.  If the
integral closure were a finite `R`-module, `λ` of it would have a common denominator `d ≠ 0` in
`R`, forcing every `fⱼ` to divide `d` — impossible, since a nonzero element of the PID `R` has only
finitely many prime factors `fⱼ` (`R_194.exists_not_fR_dvd`, from Heitmann's Lemma 2.2).

So `R` is not N-2 (Japanese), hence not universally Japanese (`PROP_000139`), hence not Nagata
(`PROP_000140 = PROP_000139 ∧ Noetherian`). -/

namespace R_194

open R_194.Core R_194 Polynomial

theorem intDegree_pow {F : Type*} [Field F] {v : RatFunc F} (hv : v ≠ 0) (n : ℕ) :
    (v ^ n).intDegree = n * v.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hv) hv, ih]
      push_cast; ring

theorem field_aux {F : Type*} [Field F] (l D f : F) (hf : f ≠ 0) (h : l * D = 1) :
    f⁻¹ * l * (D * f) = 1 := by
  rw [show f⁻¹ * l * (D * f) = (l * D) * (f⁻¹ * f) by ring, h, inv_mul_cancel₀ hf, one_mul]

/-! ### The argument over an arbitrary domain

Everything below is stated for an arbitrary domain `R`; it is specialised to `R_194` afterwards.
Working generically keeps instance search and definitional unfolding away from the (deep) concrete
tower `Frac(R_194)`, `Frac(R_194)(y^{1/p})`. -/

namespace Gen

variable {R : Type*} [CommRing R] [IsDomain R]

/-- `Xᵖ − y ∈ Frac(R)[X]`. -/
noncomputable abbrev poly (p : ℕ) (y : R) : Polynomial (FractionRing R) :=
  X ^ p - C (algebraMap R (FractionRing R) y)

theorem poly_ne_zero {p : ℕ} (hp : 0 < p) (y : R) : poly p y ≠ 0 :=
  X_pow_sub_C_ne_zero hp _

theorem natDegree_poly (p : ℕ) (y : R) : (poly p y).natDegree = p :=
  natDegree_X_pow_sub_C _

/-- If `R ↪ k(T)` sends `y ↦ T`, then `y` is not a `p`-th power in `Frac R`. -/
theorem not_pth_power {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) (ι : R →+* RatFunc k)
    (hι : Function.Injective ι) {y : R} (hy : ι y = RatFunc.X) (w : FractionRing R) :
    w ^ p ≠ algebraMap R _ y := by
  intro h
  have h2 := congrArg (IsFractionRing.lift (K := FractionRing R) hι) h
  rw [map_pow, IsFractionRing.lift_algebraMap, hy] at h2
  set v := IsFractionRing.lift (K := FractionRing R) hι w
  have hv0 : v ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hp.ne_zero] at h2
    exact RatFunc.X_ne_zero h2.symm
  have hdeg := intDegree_pow hv0 p
  rw [h2, RatFunc.intDegree_X] at hdeg
  have hd : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨v.intDegree, by simpa using hdeg⟩
  exact hp.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))

/-- The coordinate of the root `z` in the power basis `1, z, …, z^{p-1}`. -/
noncomputable def lam {p : ℕ} (hp : 1 < p) (y : R) :
    AdjoinRoot (poly p y) →ₗ[FractionRing R] FractionRing R :=
  (AdjoinRoot.powerBasis (poly_ne_zero (zero_lt_one.trans hp) y)).basis.coord
    ⟨1, by rw [AdjoinRoot.powerBasis_dim, natDegree_poly]; exact hp⟩

theorem lam_root {p : ℕ} (hp : 1 < p) (y : R) : lam hp y (AdjoinRoot.root (poly p y)) = 1 := by
  rw [lam, ← AdjoinRoot.powerBasis_gen (poly_ne_zero (zero_lt_one.trans hp) y)]
  have : (AdjoinRoot.powerBasis (poly_ne_zero (zero_lt_one.trans hp) y)).gen =
      (AdjoinRoot.powerBasis (poly_ne_zero (zero_lt_one.trans hp) y)).basis
        ⟨1, by rw [AdjoinRoot.powerBasis_dim, natDegree_poly]; exact hp⟩ := by
    rw [PowerBasis.coe_basis]
    exact (pow_one _).symm
  rw [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem lam_algebraMap {p : ℕ} (hp : 1 < p) (y : R) (c : FractionRing R) :
    lam hp y (algebraMap (FractionRing R) (AdjoinRoot (poly p y)) c) = 0 := by
  have : algebraMap (FractionRing R) (AdjoinRoot (poly p y)) c =
      c • (AdjoinRoot.powerBasis (poly_ne_zero (zero_lt_one.trans hp) y)).basis
        ⟨0, by rw [AdjoinRoot.powerBasis_dim, natDegree_poly]; exact zero_lt_one.trans hp⟩ := by
    rw [PowerBasis.coe_basis]
    simp only [pow_zero, Algebra.smul_def, mul_one]
  rw [this, map_smul, lam, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]), smul_zero]

theorem algebraMap_injective (q : Polynomial (FractionRing R)) [Fact (Irreducible q)] :
    Function.Injective (algebraMap R (AdjoinRoot q)) := by
  rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AdjoinRoot q)]
  exact (algebraMap (FractionRing R) (AdjoinRoot q)).injective.comp
    (IsFractionRing.injective _ _)

/-- `z₀ = z = Y₀^{1/p}`, `zₙ₊₁ = (zₙ − cₙ)/fₙ`. -/
noncomputable def zz (p : ℕ) (Y c f : ℕ → R) [Fact (Irreducible (poly p (Y 0)))] :
    ℕ → AdjoinRoot (poly p (Y 0))
  | 0 => AdjoinRoot.root (poly p (Y 0))
  | (n + 1) => (zz p Y c f n - algebraMap R _ (c n)) / algebraMap R _ (f n)

variable {p : ℕ} {Y c f : ℕ → R} [Fact (Irreducible (poly p (Y 0)))]

theorem zz_pow [CharP R p] (hp : p.Prime) (hY : ∀ n, Y n = Y (n + 1) * f n ^ p + c n ^ p)
    (hf : ∀ n, f n ≠ 0) (n : ℕ) :
    zz p Y c f n ^ p = algebraMap R (AdjoinRoot (poly p (Y 0))) (Y n) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AdjoinRoot (poly p (Y 0))) p :=
    charP_of_injective_algebraMap (algebraMap_injective _) p
  induction n with
  | zero =>
      have h := AdjoinRoot.eval₂_root (poly p (Y 0))
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
      rw [zz, sub_eq_zero.mp h, IsScalarTower.algebraMap_apply R (FractionRing R)]
      rfl
  | succ n ih =>
      have hf' : algebraMap R (AdjoinRoot (poly p (Y 0))) (f n) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap_injective _)).mpr (hf n)
      rw [zz, div_pow, sub_pow_char, ih, div_eq_iff (pow_ne_zero _ hf'), ← map_pow, ← map_pow,
        ← map_mul, ← map_sub, hY n, add_sub_cancel_right]

theorem zz_isIntegral [CharP R p] (hp : p.Prime) (hY : ∀ n, Y n = Y (n + 1) * f n ^ p + c n ^ p)
    (hf : ∀ n, f n ≠ 0) (n : ℕ) : IsIntegral R (zz p Y c f n) :=
  ⟨X ^ p - C (Y n), monic_X_pow_sub_C _ hp.ne_zero, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, zz_pow hp hY hf, sub_self]⟩

theorem lam_zz (hp : 1 < p) (hf : ∀ n, f n ≠ 0) (n : ℕ) :
    lam hp (Y 0) (zz p Y c f n) *
      algebraMap R (FractionRing R) (∏ j ∈ Finset.range n, f j) = 1 := by
  induction n with
  | zero => rw [zz, lam_root, Finset.prod_range_zero, map_one, mul_one]
  | succ n ih =>
      set F := algebraMap R (FractionRing R) (f n)
      have hF : F ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hf n)
      have hz : zz p Y c f (n + 1) = F⁻¹ • (zz p Y c f n -
          algebraMap (FractionRing R) (AdjoinRoot (poly p (Y 0)))
            (algebraMap R _ (c n))) := by
        rw [zz, Algebra.smul_def, div_eq_inv_mul, map_inv₀,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      have e : lam hp (Y 0) (zz p Y c f (n + 1)) = F⁻¹ * lam hp (Y 0) (zz p Y c f n) := by
        rw [hz, map_smul, map_sub, lam_algebraMap, sub_zero, smul_eq_mul]
      rw [e, Finset.prod_range_succ, map_mul]
      exact field_aux _ _ _ hF ih

/-- The integral closure of `R` in `Frac(R)(Y₀^{1/p})` is not a finite `R`-module. -/
theorem not_finite (hp : p.Prime) [CharP R p] (hY : ∀ n, Y n = Y (n + 1) * f n ^ p + c n ^ p)
    (hf : ∀ n, f n ≠ 0) (hdiv : ∀ b : R, b ≠ 0 → ∃ j, ¬ f j ∣ b) :
    ¬ Module.Finite R (integralClosure R (AdjoinRoot (poly p (Y 0)))) := by
  classical
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (s.image fun c : integralClosure R (AdjoinRoot (poly p (Y 0))) =>
      lam hp.one_lt (Y 0) (c : AdjoinRoot (poly p (Y 0)))) (S := FractionRing R)
  have hall : ∀ c : integralClosure R (AdjoinRoot (poly p (Y 0))),
      IsLocalization.IsInteger R
        (algebraMap R (FractionRing R) b * lam hp.one_lt (Y 0) (c : AdjoinRoot (poly p (Y 0)))) := by
    intro c
    have hc : c ∈ Submodule.span R (s : Set _) := hs ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx =>
        have := hb _ (Finset.mem_image_of_mem _ hx)
        rwa [Algebra.smul_def] at this
    | zero =>
        rw [ZeroMemClass.coe_zero, map_zero, mul_zero]
        exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
        rw [AddMemClass.coe_add, map_add, mul_add]
        exact IsLocalization.isInteger_add hx hy
    | smul r x _ hx =>
        have : ((r • x : integralClosure R (AdjoinRoot (poly p (Y 0)))) :
              AdjoinRoot (poly p (Y 0))) =
            (algebraMap R (FractionRing R) r) • (x : AdjoinRoot (poly p (Y 0))) := by
          change r • (x : AdjoinRoot (poly p (Y 0))) = _
          rw [algebraMap_smul]
        rw [this, map_smul, smul_eq_mul, mul_left_comm]
        exact IsLocalization.isInteger_mul ⟨r, rfl⟩ hx
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.property
  obtain ⟨j, hj⟩ := hdiv (b : R) hb0
  apply hj
  obtain ⟨r, hr⟩ := hall ⟨zz p Y c f (j + 1),
    (mem_integralClosure_iff _ _).mpr (zz_isIntegral hp hY hf (j + 1))⟩
  have hkey : r * ∏ i ∈ Finset.range (j + 1), f i = b := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, hr]
    exact (mul_assoc _ _ _).trans (by rw [lam_zz hp.one_lt hf, mul_one])
  have hdvd : f j ∣ ∏ i ∈ Finset.range (j + 1), f i := by
    rw [Finset.prod_range_succ]
    exact dvd_mul_left _ _
  rw [← hkey]
  exact hdvd.mul_left r

section RingOnly

attribute [-instance] AdjoinRoot.instField

/-- The last step, generically: a non-finite integral closure in `AdjoinRoot q` refutes N-2. -/
private theorem not_isJapanese_of (q : Polynomial (FractionRing R)) [Fact (Irreducible q)]
    (h : ¬ Module.Finite R (integralClosure R (AdjoinRoot q))) : ¬ P138.IsJapanese R :=
  fun hJ => h (@hJ (AdjoinRoot q) AdjoinRoot.instField _ _ _
    (AdjoinRoot.powerBasis (Fact.out : Irreducible q).ne_zero).finite)

end RingOnly

end Gen

/-! ### Specialisation to `R_194` -/

variable (prm : R_194.Param.{u})

/-- `R ↪ K(x, y)`. -/
noncomputable def ι : Loc prm →+* Amb prm.K :=
  IsLocalization.lift (M := R_194.Sm prm) (g := (R_194.Asub prm).val.toRingHom) (fun s => by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have hs := R_194.Core.Sm_le_nonZeroDivisors _ _ _ s.property
    exact nonZeroDivisors.ne_zero hs (Subtype.ext h))

theorem ι_algebraMap (a : R_194.A prm) :
    ι prm (algebraMap (R_194.A prm) (Loc prm) a) = (a : Amb prm.K) :=
  IsLocalization.lift_eq _ _

theorem ι_injective : Function.Injective (ι prm) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (R_194.Sm prm) z
  dsimp only at hz ⊢
  have h := (IsLocalization.lift_mk'_spec _ _ _ _).mp hz
  rw [mul_zero] at h
  have ha : a = 0 := Subtype.ext h
  rw [ha, IsLocalization.mk'_zero]

/-- `Frac R ↪ K(x, y)`. -/
noncomputable def ιF : FractionRing (Loc prm) →+* Amb prm.K :=
  IsFractionRing.lift (ι_injective prm)

/-- `yₙ ∈ R`. -/
noncomputable def Yn (n : ℕ) : Loc prm :=
  algebraMap (R_194.A prm) (Loc prm) ⟨ys prm.f prm.b prm.p n, ys_mem_Asub _ _ _ n⟩

theorem Yn_eq (n : ℕ) :
    Yn prm n = Yn prm (n + 1) * fR prm n ^ prm.p + θ prm (Polynomial.C (prm.b n)) := by
  have h : (⟨ys prm.f prm.b prm.p n, ys_mem_Asub _ _ _ n⟩ : R_194.A prm) =
      ⟨ys prm.f prm.b prm.p (n + 1), ys_mem_Asub _ _ _ (n + 1)⟩ *
        fElt prm.f prm.b prm.p n ^ prm.p +
      ⟨pol (Polynomial.C (prm.b n)), pol_mem_Asub _ _ _ _⟩ :=
    Subtype.ext (ys_eq prm n)
  rw [Yn, h, RingHom.map_add, RingHom.map_mul, RingHom.map_pow, ← fR_eq]
  rfl

/-- **`y` is not a `p`-th power in `Frac R`** (it is not even one in `K(x)(y)`). -/
theorem not_pth_power (w : FractionRing (Loc prm)) :
    w ^ prm.p ≠ algebraMap (Loc prm) _ (Yn prm 0) :=
  Gen.not_pth_power (R_194.p_prime prm) (ι prm) (ι_injective prm)
    ((ι_algebraMap prm _).trans RatFunc.algebraMap_X) w

/-- `Xᵖ − y ∈ Frac(R)[X]`. -/
noncomputable abbrev polyL : Polynomial (FractionRing (Loc prm)) :=
  Gen.poly prm.p (Yn prm 0)

theorem polyL_irreducible : Irreducible (polyL prm) :=
  irreducible_X_pow_sub_C_of_prime (R_194.p_prime prm) (not_pth_power prm)

instance instFactIrreduciblePolyL : Fact (Irreducible (polyL prm)) := ⟨polyL_irreducible prm⟩

/-- **`L = Frac(R)(y^{1/p})`.** -/
noncomputable abbrev Lx : Type u := AdjoinRoot (polyL prm)

-- `L` is only used as a ring below; going through `AdjoinRoot.instField` makes every instance
-- search unify the `Field`- and `OreLocalization`-semiring structures on `Frac(R)`.
section RingOnly

attribute [-instance] AdjoinRoot.instField

theorem polyL_ne_zero : polyL prm ≠ 0 := Gen.poly_ne_zero (R_194.p_prime prm).pos _

theorem natDegree_polyL : (polyL prm).natDegree = prm.p := Gen.natDegree_poly _ _

/-- The power basis `1, z, …, z^{p-1}` of `L / Frac R`. -/
noncomputable def pb : PowerBasis (FractionRing (Loc prm)) (Lx prm) :=
  AdjoinRoot.powerBasis (polyL_ne_zero prm)

theorem pb_dim : (pb prm).dim = prm.p := by
  rw [pb, AdjoinRoot.powerBasis_dim, natDegree_polyL]

/-- The index of `z` in the power basis. -/
def i1 : Fin (pb prm).dim := ⟨1, by rw [pb_dim]; exact (R_194.p_prime prm).one_lt⟩

def i0 : Fin (pb prm).dim := ⟨0, by rw [pb_dim]; exact (R_194.p_prime prm).pos⟩

/-- **`λ`: the coordinate of `z` in the power basis.** -/
noncomputable def lam : Lx prm →ₗ[FractionRing (Loc prm)] FractionRing (Loc prm) :=
  Gen.lam (R_194.p_prime prm).one_lt (Yn prm 0)

theorem lam_root : lam prm (AdjoinRoot.root (polyL prm)) = 1 :=
  Gen.lam_root _ _

theorem lam_algebraMap (c : FractionRing (Loc prm)) :
    lam prm (algebraMap (FractionRing (Loc prm)) (Lx prm) c) = 0 :=
  Gen.lam_algebraMap _ _ c

theorem algebraMap_Loc_Lx_injective : Function.Injective (algebraMap (Loc prm) (Lx prm)) :=
  Gen.algebraMap_injective _

theorem fR_ne_zero (n : ℕ) : fR prm n ≠ 0 := by
  rw [fR_eq]
  refine (IsLocalization.to_map_eq_zero_iff (Loc prm) (R_194.Core.Sm_le_nonZeroDivisors _ _ _)).not.mpr ?_
  intro h
  exact pol_f_ne_zero prm n (congrArg Subtype.val h)

/-- A `p`-th root of `bₙ`. -/
noncomputable def sq (n : ℕ) : prm.K := Classical.choose (prm.b_mem_pow n)

theorem sq_pow (n : ℕ) : sq prm n ^ prm.p = prm.b n := (Classical.choose_spec (prm.b_mem_pow n)).symm

/-- **`z₀ = z = y^{1/p}`, `zₙ₊₁ = (zₙ − bₙ^{1/p})/fₙ`.** -/
noncomputable def zz (n : ℕ) : Lx prm :=
  Gen.zz prm.p (Yn prm) (fun n => θ prm (Polynomial.C (sq prm n))) (fR prm) n

instance instCharPLx : CharP (Lx prm) prm.p :=
  charP_of_injective_ringHom (f := (algebraMap (Loc prm) (Lx prm)).comp ((θ prm).comp C))
    (RingHom.injective _) prm.p

private theorem charP_loc : CharP (Loc prm) prm.p :=
  charP_of_injective_ringHom (f := (θ prm).comp C) (RingHom.injective _) prm.p

private theorem Yn_eq' (n : ℕ) :
    Yn prm n = Yn prm (n + 1) * fR prm n ^ prm.p + θ prm (Polynomial.C (sq prm n)) ^ prm.p := by
  rw [← map_pow, ← C_pow, sq_pow]
  exact Yn_eq prm n

theorem zz_pow (n : ℕ) : zz prm n ^ prm.p = algebraMap (Loc prm) (Lx prm) (Yn prm n) :=
  have := charP_loc prm
  Gen.zz_pow (R_194.p_prime prm) (Yn_eq' prm) (fR_ne_zero prm) n

theorem zz_isIntegral (n : ℕ) : IsIntegral (Loc prm) (zz prm n) :=
  have := charP_loc prm
  Gen.zz_isIntegral (R_194.p_prime prm) (Yn_eq' prm) (fR_ne_zero prm) n

/-- `Dₙ = f₀⋯fₙ₋₁ ∈ R`. -/
noncomputable def Dn (n : ℕ) : Loc prm := ∏ j ∈ Finset.range n, fR prm j

theorem lam_zz (n : ℕ) :
    lam prm (zz prm n) * algebraMap (Loc prm) (FractionRing (Loc prm)) (Dn prm n) = 1 :=
  Gen.lam_zz _ (fR_ne_zero prm) n

/-- **Heitmann's Lemma 2.3**: the integral closure of `R` in `L = Frac(R)(y^{1/p})` is not a finite
`R`-module. -/
theorem not_finite_integralClosure :
    ¬ Module.Finite (Loc prm) (integralClosure (Loc prm) (Lx prm)) :=
  have := charP_loc prm
  Gen.not_finite (R_194.p_prime prm) (Yn_eq' prm) (fR_ne_zero prm) (exists_not_fR_dvd prm)

end RingOnly

/-- **`R_194` is not N-2** (`PROP_000138`). -/
theorem not_isJapanese : ¬ P138.IsJapanese (Loc prm) :=
  Gen.not_isJapanese_of (polyL prm) (not_finite_integralClosure prm)

end R_194

/-- **`RING_000194` lacks `PROP_000140`** (Nagata): Heitmann's Lemma 2.3 / Proposition 2.5.
`R_194` is a finite-type domain over itself that is not Japanese (`R_194.not_isJapanese`), so it
is not universally Japanese (`PROP_000139`), and `P_140 = P_139 ∧ Noetherian`. -/
@[dart_ring_property]
theorem not_P_140_R_194 (prm : R_194.Param.{u}) : ¬ P_140 (R_194 prm) := by
  rintro ⟨hc, h139, -⟩
  obtain ⟨hc', hJ⟩ := h139
  exact R_194.not_isJapanese prm (hJ (R_194 prm) inferInstance inferInstance)

end DartLean
