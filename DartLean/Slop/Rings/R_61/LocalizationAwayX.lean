module

public import DartLean.Slop.Rings.R_61.Def
public import DartLean.Slop.Rings.R_61.Properties
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_103
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingTheorems.T_102
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # `R_61 = ℚ[X, Y]_{(X, Y)}` with `X` inverted

`T := R_61[1/x]` is a domain with infinitely many maximal ideals: for every `c : ℚ` the map
`φ_c : T → ℚ(X)`, `X ↦ X`, `Y ↦ cX` is **surjective**, so its kernel is maximal and contains
`J(T)`.  Every `f ∈ ℚ[X, Y]` with `f(X, cX) = 0` for infinitely many `c` vanishes at every `c`
(view `f(X, TX) ∈ ℚ[X][T]`), which gives:

* `T ⧸ J(T)` is not von Neumann regular (`¬ P_31`, hence `¬ P_24`, `¬ P_50`), tested at `a = y/x`:
  an inverse `a y a ≡ a` forces `1 - y a ∈ ker φ_c` for every `c ≠ 0`, hence also for `c = 0`,
  where `φ_0(a) = 0`;
* `T` is not `I₀` (`¬ P_48`, hence `¬ P_146`): `(a) ⊄ ker φ_1 ⊇ J(T)`, and a domain has no
  idempotent but `1`, which is not in `(a)` since `φ_0(a) = 0`;
* `T` does not have stable range `1` (`¬ P_27`): for `a = y`, `b = (x - y²)/x` with
  `(y/x) a + b = 1`, every `a + z b` is `w / x^{m+1}` with `w ≡ y x^{m+1} (mod x - y²)`, and
  `w ∣ xᴺ` (prime `x`) is impossible by the parity of the `t`-order of `w(t², t)`.

`R_61` itself is local, so it has all of these properties. -/

namespace DartLean

namespace LocR61

open Polynomial

/-- `T = ℚ[X, Y]_{(X, Y)}[1/X]`. -/
abbrev T61 : Type := Localization (Submonoid.powers x_61)

theorem powers_le : Submonoid.powers x_61 ≤ nonZeroDivisors R_61 :=
  powers_le_nonZeroDivisors_of_noZeroDivisors x_61_ne_zero

instance : IsDomain T61 := IsLocalization.isDomain_localization powers_le

theorem localizationOf : LocalizationOf T61 R_61 :=
  ⟨Submonoid.powers x_61, ⟨RingEquiv.refl _⟩⟩

/-- `ℚ(X)`. -/
abbrev K : Type := FractionRing ℚ[X]

/-- `ℚ[X, Y] → ℚ[X]`, `X ↦ X`, `Y ↦ c X`. -/
noncomputable def ev (c : ℚ) : Q2_61 →+* ℚ[X] :=
  (MvPolynomial.aeval (R := ℚ) ![(X : ℚ[X]), C c * X]).toRingHom

@[simp] theorem ev_X (c : ℚ) : ev c X_61 = X := by simp [ev, X_61]
@[simp] theorem ev_Y (c : ℚ) : ev c Y_61 = C c * X := by simp [ev, Y_61]

theorem eval_zero_ev (c : ℚ) (f : Q2_61) : (ev c f).eval 0 = MvPolynomial.eval 0 f := by
  revert f
  suffices h : (Polynomial.evalRingHom (0 : ℚ)).comp (ev c) = MvPolynomial.eval (0 : Fin 2 → ℚ)
    from fun f ↦ congrFun (congrArg DFunLike.coe h) f
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [ev]
  · fin_cases i <;> simp [ev]

theorem ev_ne_zero {c : ℚ} {g : Q2_61} (hg : g ∈ m_61.primeCompl) : ev c g ≠ 0 := by
  intro h
  refine hg ?_
  change g ∈ m_61
  rw [mem_m_61, ← eval_zero_ev c, h, eval_zero]

theorem algebraMap_K_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] K p ≠ 0 := by
  rwa [Ne, IsFractionRing.to_map_eq_zero_iff]

/-- `R_61 → ℚ(X)`, `X ↦ X`, `Y ↦ c X`. -/
noncomputable def rho (c : ℚ) : R_61 →+* K :=
  IsLocalization.lift (M := m_61.primeCompl) (g := (algebraMap ℚ[X] K).comp (ev c))
    fun y ↦ isUnit_iff_ne_zero.mpr (algebraMap_K_ne_zero (ev_ne_zero y.property))

@[simp] theorem rho_algebraMap (c : ℚ) (f : Q2_61) :
    rho c (algebraMap Q2_61 R_61 f) = algebraMap ℚ[X] K (ev c f) :=
  IsLocalization.lift_eq _ f

theorem rho_x (c : ℚ) : rho c x_61 = algebraMap ℚ[X] K X := by simp [x_61]

theorem rho_y (c : ℚ) : rho c y_61 = algebraMap ℚ[X] K (C c * X) := by simp [y_61]

/-- `φ_c : T → ℚ(X)`, `X ↦ X`, `Y ↦ c X`. -/
noncomputable def phi (c : ℚ) : T61 →+* K :=
  IsLocalization.lift (M := Submonoid.powers x_61) (g := rho c) fun y ↦ by
    obtain ⟨n, hn⟩ := y.property
    rw [← hn, map_pow, rho_x]
    exact (isUnit_iff_ne_zero.mpr (algebraMap_K_ne_zero X_ne_zero)).pow n

@[simp] theorem phi_algebraMap (c : ℚ) (r : R_61) :
    phi c (algebraMap R_61 T61 r) = rho c r :=
  IsLocalization.lift_eq _ r

/-- `ℚ[X] → ℚ[X, Y]`, `X ↦ X`. -/
noncomputable def iota : ℚ[X] →+* Q2_61 := Polynomial.eval₂RingHom MvPolynomial.C X_61

theorem ev_iota (c : ℚ) (p : ℚ[X]) : ev c (iota p) = p := by
  have : (ev c).comp iota = RingHom.id _ :=
    Polynomial.ringHom_ext (fun r ↦ by simp [iota, ev]) (by simp [iota])
  exact congrFun (congrArg DFunLike.coe this) p

theorem phi_surjective (c : ℚ) : Function.Surjective (phi c) := by
  intro k
  obtain ⟨⟨p, ⟨q, hq⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℚ[X]) k
  dsimp only
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  obtain ⟨h, hqe, hnd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq0 0
  set n := q.rootMultiplicity 0
  have hh : iota h ∈ m_61.primeCompl := by
    intro hm
    apply hnd
    change iota h ∈ m_61 at hm
    rw [mem_m_61, ← eval_zero_ev 0, ev_iota] at hm
    rw [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hm
  have hh0 : h ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
  refine ⟨IsLocalization.mk' T61 (IsLocalization.mk' R_61 (iota p) ⟨iota h, hh⟩)
    ⟨x_61 ^ n, pow_mem (Submonoid.mem_powers _) n⟩, ?_⟩
  have hA : rho c (IsLocalization.mk' R_61 (iota p) ⟨iota h, hh⟩) =
      algebraMap ℚ[X] K p / algebraMap ℚ[X] K h := by
    have := congrArg (rho c) (IsLocalization.mk'_spec R_61 (iota p) ⟨iota h, hh⟩)
    rw [map_mul] at this
    simp only [rho_algebraMap, ev_iota] at this
    exact eq_div_of_mul_eq (algebraMap_K_ne_zero hh0) this
  rw [phi, IsLocalization.lift_mk'_spec, hA, map_pow, rho_x, IsFractionRing.mk'_eq_div]
  have hX0 := algebraMap_K_ne_zero (X_ne_zero : (X : ℚ[X]) ≠ 0)
  have hh0' := algebraMap_K_ne_zero hh0
  simp only [hqe, map_zero, sub_zero, map_mul, map_pow]
  field_simp

theorem jacobson_le_ker (c : ℚ) : Ring.jacobson T61 ≤ RingHom.ker (phi c) := by
  have := RingHom.ker_isMaximal_of_surjective (phi c) (phi_surjective c)
  exact Ring.jacobson_le_of_isMaximal _

/-- `a = y / x`. -/
noncomputable def a : T61 :=
  IsLocalization.mk' T61 y_61 ⟨x_61, Submonoid.mem_powers _⟩

theorem phi_a (c : ℚ) : phi c a = algebraMap ℚ[X] K (C c) := by
  rw [a, phi, IsLocalization.lift_mk'_spec, rho_x, rho_y, map_mul, mul_comm]

/-! ### `ℚ[X, Y] → ℚ[X][T]`, `Y ↦ X T`: vanishing on infinitely many lines -/

/-- `f ↦ f(X, X T)`. -/
noncomputable def Psi : Q2_61 →+* ℚ[X][X] :=
  (MvPolynomial.aeval (R := ℚ) ![(C X : ℚ[X][X]), C X * X]).toRingHom

theorem eval_Psi (c : ℚ) (f : Q2_61) : (Psi f).eval (C c) = ev c f := by
  revert f
  suffices h : (Polynomial.evalRingHom (C c)).comp Psi = ev c
    from fun f ↦ congrFun (congrArg DFunLike.coe h) f
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [Psi, ev, Polynomial.algebraMap_apply]
  · fin_cases i <;> simp [Psi, ev]

theorem ev_zero_of_forall_ne {f : Q2_61} (hf : ∀ c : ℚ, c ≠ 0 → ev c f = 0) (c : ℚ) :
    ev c f = 0 := by
  have hF : Psi f = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (((Set.finite_singleton (0 : ℚ)).infinite_compl).image
      (C_injective.injOn))
    rintro _ ⟨d, hd, rfl⟩
    change IsRoot (Psi f) (C d)
    rw [IsRoot, eval_Psi]
    exact hf d hd
  rw [← eval_Psi, hF, eval_zero]

/-- For `z ∈ T`, `φ_c z = 0` for all `c ≠ 0` forces `φ_c z = 0` for all `c`. -/
theorem phi_eq_zero_of_forall_ne {z : T61} (hz : ∀ c : ℚ, c ≠ 0 → phi c z = 0) (c : ℚ) :
    phi c z = 0 := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x_61) z
  obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective m_61.primeCompl r
  have key : ∀ c, phi c (IsLocalization.mk' T61 (IsLocalization.mk' R_61 f g) s) = 0 ↔
      ev c f = 0 := fun c => by
    rw [phi, IsLocalization.lift_mk'_spec, mul_zero, rho, IsLocalization.lift_mk'_spec,
      mul_zero, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff]
  exact (key c).mpr (ev_zero_of_forall_ne (fun d hd => (key d).mp (hz d hd)) c)

/-! ### `T` fails `P_31`, `P_24`, `P_50`, `P_48`, `P_146` -/

theorem not_P_31_T61 : ¬ P_31 T61 := by
  intro h
  obtain ⟨y', hy'⟩ := h (Ideal.Quotient.mk _ a)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy'
  have hz : ∀ c : ℚ, c ≠ 0 → phi c (1 - y * a) = 0 := by
    intro c hc
    have h1 := jacobson_le_ker c hy'
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul] at h1
    have hca : phi c a ≠ 0 := by
      rw [phi_a]; exact algebraMap_K_ne_zero (by simpa using hc)
    rw [map_sub, map_one, map_mul]
    have : phi c a * (1 - phi c y * phi c a) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left hca
  have h0 := phi_eq_zero_of_forall_ne hz 0
  rw [map_sub, map_one, map_mul, phi_a, map_zero, map_zero, mul_zero, sub_zero] at h0
  exact one_ne_zero h0

theorem not_P_24_T61 : ¬ P_24 T61 := fun h => not_P_31_T61 (T_100 h)

theorem not_P_50_T61 : ¬ P_50 T61 := fun h => not_P_31_T61 (T_132.mp h).2

theorem not_P_48_T61 : ¬ P_48 T61 := by
  intro h
  obtain ⟨e, he, hidem, hne⟩ := h (Ideal.span {a}) (fun hle => by
    have := jacobson_le_ker 1 (hle (Ideal.mem_span_singleton_self a))
    rw [RingHom.mem_ker, phi_a] at this
    exact algebraMap_K_ne_zero (by simp) this)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem with h0 | h1
  · exact hne h0
  · subst h1
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp he
    have := congrArg (phi 0) ht
    rw [map_mul, phi_a, map_one, map_zero, map_zero, mul_zero] at this
    exact zero_ne_one this

/-! ### `T` fails `P_27` (stable range 1): a parity obstruction -/

theorem prime_x_61 : Prime x_61 := by
  have hX : (Ideal.span {X_61}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).mpr MvPolynomial.prime_X
  have hd : Disjoint (m_61.primeCompl : Set Q2_61) (Ideal.span {X_61} : Set Q2_61) := by
    rw [Set.disjoint_left]
    intro g hg hgX
    exact hg ((Ideal.span_singleton_le_iff_mem _).mpr X_61_mem_m_61 hgX)
  have := IsLocalization.isPrime_of_isPrime_disjoint m_61.primeCompl R_61 _ hX hd
  rw [Ideal.map_span, Set.image_singleton] at this
  exact (Ideal.span_singleton_prime x_61_ne_zero).mp this

/-- `ℚ[X, Y] → ℚ⟦t⟧`, `X ↦ t²`, `Y ↦ t`. -/
noncomputable def chi0 : Q2_61 →+* PowerSeries ℚ :=
  (MvPolynomial.aeval (R := ℚ) ![(PowerSeries.X ^ 2 : PowerSeries ℚ), PowerSeries.X]).toRingHom

theorem constantCoeff_chi0 (f : Q2_61) :
    PowerSeries.constantCoeff (chi0 f) = MvPolynomial.eval (0 : Fin 2 → ℚ) f := by
  revert f
  suffices h : (PowerSeries.constantCoeff.comp chi0) = MvPolynomial.eval (0 : Fin 2 → ℚ) from
    fun f ↦ congrFun (congrArg DFunLike.coe h) f
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [chi0]
  · fin_cases i <;> simp [chi0]

/-- `R_61 → ℚ⟦t⟧`, `x ↦ t²`, `y ↦ t`. -/
noncomputable def chi : R_61 →+* PowerSeries ℚ :=
  IsLocalization.lift (M := m_61.primeCompl) (g := chi0) fun y ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_chi0]
    exact isUnit_iff_ne_zero.mpr (fun h0 => y.property (mem_m_61.mpr h0))

theorem chi_x : chi x_61 = PowerSeries.X ^ 2 := by
  rw [x_61, chi, IsLocalization.lift_eq]; simp [chi0, X_61]

theorem chi_y : chi y_61 = PowerSeries.X := by
  rw [y_61, chi, IsLocalization.lift_eq]; simp [chi0, Y_61]

theorem not_P_27_T61 : ¬ P_27 T61 := by
  intro h
  set xT := algebraMap R_61 T61 x_61
  set yT := algebraMap R_61 T61 y_61
  set xi : T61 := IsLocalization.mk' T61 (1 : R_61) ⟨x_61, Submonoid.mem_powers _⟩
  have hxi : xT * xi = 1 := (IsLocalization.mk'_spec' T61 (1 : R_61) _).trans (map_one _)
  have hmk : ∀ (r : R_61) (k : ℕ) (hk : x_61 ^ k ∈ Submonoid.powers x_61),
      IsLocalization.mk' T61 r ⟨x_61 ^ k, hk⟩ = algebraMap R_61 T61 r * xi ^ k := by
    intro r k hk
    rw [IsLocalization.mk'_eq_iff_eq_mul, map_pow, mul_assoc, ← mul_pow, mul_comm xi, hxi,
      one_pow, mul_one]
  obtain ⟨z, hz⟩ := h yT ((xT - yT ^ 2) * xi) (yT * xi) (by linear_combination hxi)
  obtain ⟨⟨rz, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x_61) z
  obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
  dsimp only at hz
  rw [hmk] at hz
  set w := y_61 * x_61 ^ (m + 1) + rz * (x_61 - y_61 ^ 2)
  have hpow : (xT * xi) ^ (m + 1) = 1 := by rw [hxi, one_pow]
  have hw : algebraMap R_61 T61 w =
      (yT + algebraMap R_61 T61 rz * xi ^ m * ((xT - yT ^ 2) * xi)) * xT ^ (m + 1) := by
    simp only [w, map_add, map_mul, map_pow, map_sub]
    linear_combination (-(algebraMap R_61 T61 rz * (xT - yT ^ 2))) * hpow
  have hu : IsUnit (algebraMap R_61 T61 w) := by
    rw [hw]
    exact hz.mul ((IsUnit.of_mul_eq_one xi hxi).pow _)
  -- `w ∣ x ^ k`
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨⟨r', ⟨s', hs'⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x_61) v
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs'
  dsimp only at hv
  rw [hmk] at hv
  have hwr : w * r' = x_61 ^ k := by
    apply IsLocalization.injective T61 powers_le
    rw [map_mul, map_pow]
    calc algebraMap R_61 T61 w * algebraMap R_61 T61 r'
        = algebraMap R_61 T61 w * (algebraMap R_61 T61 r' * xi ^ k) * xT ^ k := by
          rw [mul_assoc, mul_assoc, ← mul_pow, mul_comm xi, hxi, one_pow, mul_one]
      _ = xT ^ k := by rw [hv, one_mul]
  obtain ⟨i, -, ⟨u, hu⟩⟩ := (dvd_prime_pow prime_x_61 k).mp ⟨r', hwr.symm⟩
  have hc := congrArg chi hu
  have hchiw : chi w = PowerSeries.X ^ (2 * m + 3) := by
    simp only [w, map_add, map_mul, map_pow, map_sub, chi_x, chi_y]
    ring
  rw [map_mul, hchiw, map_pow, chi_x, ← pow_mul] at hc
  have ho := congrArg PowerSeries.order hc
  rw [PowerSeries.order_mul, PowerSeries.order_X_pow, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_isUnit ((Units.isUnit u).map chi), add_zero] at ho
  have := congrArg ENat.toNat ho
  simp only [ENat.toNat_natCast] at this
  omega

/-! ### `R_61` has all of these properties (it is local) -/

theorem P_25_R_61' : P_25 R_61 := T_96 P_23_R_61
theorem P_24_R_61' : P_24 R_61 := (T_103.mp P_25_R_61').2
theorem P_31_R_61' : P_31 R_61 := T_100 P_24_R_61'
theorem P_50_R_61' : P_50 R_61 := T_102 P_25_R_61'
end LocR61

end DartLean
