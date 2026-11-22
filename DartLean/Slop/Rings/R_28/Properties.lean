module

public import DartLean.Slop.Rings.R_28.ParamWD
public import DartLean.Slop.Rings.R_28.DiffPolyAntiAutRestrict
public import DartLean.Slop.Rings.R_28.Cyclic3K156NoAntiAut
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.Rings.R_28.ParamWQ
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.Rings.R_28.ParamWP
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_28.ParamWMA
public import DartLean.Slop.Rings.R_28.WeylMatrixNotRickart
public import DartLean.Slop.Rings.R_28.DifferentialPolynomialNotVRing
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Rings.R_133.DiffPolyNotOre
public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

/-! # `R_28`: ring-property facts

Proofs of `P_m` facts about `R_28` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `1/t` has no antiderivative in `K(t)` (characteristic `0`)

If `(p/q)' = 1/t` then `q² = t (p' q - p q')` in `K[t]`.  Writing `p = tⁿ p₁`, `q = tᵐ q₁` with
`p₁(0), q₁(0) ≠ 0`, the right side is `t^{n+m} ((n - m) p₁ q₁ + t (…))` while the left side is
`t^{2m} q₁²`; comparing `t`-adic orders and constant terms gives a contradiction in each of the
cases `n < m`, `n = m`, `n > m`. -/

open Polynomial

-- Same canonical `ℤ`-algebra structure as `DartLean/Slop/CommutativeAlgebra/DerivationExtension.lean`.
attribute [local instance 2000] Ring.toIntAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- `t p' = tⁿ (n p₁ + t p₁')` for `p = tⁿ p₁`. -/
theorem X_mul_derivative_X_pow_mul (n : ℕ) (p₁ : K[X]) :
    X * derivative (X ^ n * p₁) = X ^ n * ((n : K[X]) * p₁ + X * derivative p₁) := by
  rw [derivative_mul, derivative_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    rw [C_eq_natCast, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- No `p, q ∈ K[t]` with `q ≠ 0` satisfy `q² = t (p' q - p q')`. -/
theorem sq_ne_X_mul_wronskian {p q : K[X]} (hq : q ≠ 0) :
    q ^ 2 ≠ X * (derivative p * q - p * derivative q) := by
  intro h
  by_cases hp : p = 0
  · subst hp
    simp only [derivative_zero, zero_mul, sub_self, mul_zero, pow_eq_zero_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at h
    exact hq h
  obtain ⟨p₁, hp₁, hp₁0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  obtain ⟨q₁, hq₁, hq₁0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  set n := rootMultiplicity 0 p
  set m := rootMultiplicity 0 q
  simp only [map_zero, sub_zero] at hp₁ hq₁ hp₁0 hq₁0
  rw [X_dvd_iff, coeff_zero_eq_eval_zero] at hp₁0 hq₁0
  set E : K[X] := ((n : K[X]) - (m : K[X])) * p₁ * q₁ +
    X * (derivative p₁ * q₁ - p₁ * derivative q₁) with hE
  have hkey : X ^ (m + m) * q₁ ^ 2 = X ^ (n + m) * E := by
    have h1 : X * (derivative p * q - p * derivative q) =
        (X * derivative p) * q - p * (X * derivative q) := by ring
    rw [h1, hp₁, hq₁, X_mul_derivative_X_pow_mul, X_mul_derivative_X_pow_mul] at h
    rw [hE, pow_add, pow_add]
    linear_combination h
  have hE0 : E.eval 0 = ((n : K) - m) * p₁.eval 0 * q₁.eval 0 := by
    simp [hE]
  have hX : ∀ k : ℕ, (X : K[X]) ^ k ≠ 0 := fun k => pow_ne_zero _ X_ne_zero
  rcases lt_trichotomy n m with hnm | hnm | hnm
  · have h2 : X ^ (n + m) * (X ^ (m - n) * q₁ ^ 2) = X ^ (n + m) * E := by
      rw [← mul_assoc, ← pow_add, show n + m + (m - n) = m + m by omega, hkey]
    have h3 := congrArg (eval 0) (mul_left_cancel₀ (hX _) h2)
    simp only [hE0, eval_mul, eval_pow, eval_X] at h3
    rw [zero_pow (by omega), zero_mul] at h3
    have hne : ((n : K) - m) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hnm.ne
    exact mul_ne_zero (mul_ne_zero hne hp₁0) hq₁0 h3.symm
  · rw [hnm] at hkey hE0
    have h3 := congrArg (eval 0) (mul_left_cancel₀ (hX _) hkey)
    rw [hE0, sub_self, zero_mul, zero_mul, eval_pow] at h3
    exact hq₁0 (pow_eq_zero_iff (by norm_num) |>.mp h3)
  · have h2 : X ^ (m + m) * q₁ ^ 2 = X ^ (m + m) * (X ^ (n - m) * E) := by
      rw [← mul_assoc, ← pow_add, show m + m + (n - m) = n + m by omega, hkey]
    have h3 := congrArg (eval 0) (mul_left_cancel₀ (hX _) h2)
    simp only [eval_mul, eval_pow, eval_X] at h3
    rw [zero_pow (by omega), zero_mul] at h3
    exact hq₁0 (pow_eq_zero_iff (by norm_num) |>.mp h3)

/-- **`1/t` has no antiderivative in `K(t)`**, for any derivation `D` of `K(t)` extending `d/dt`
on `K[t]` (characteristic `0`). -/
theorem RatFunc.derivation_ne_inv_X (D : Derivation ℤ (RatFunc K) (RatFunc K))
    (hD : ∀ p : K[X], D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p))
    (b : RatFunc K) : D b ≠ (RatFunc.X : RatFunc K)⁻¹ := by
  intro hb
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) b
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  set P := algebraMap K[X] (RatFunc K) p
  set Q := algebraMap K[X] (RatFunc K) q
  have hQ : Q ≠ 0 := by
    simpa [Q] using (IsFractionRing.injective K[X] (RatFunc K)).ne hq0
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hbQ : P / Q * Q = P := div_mul_cancel₀ P hQ
  have hL := congrArg D hbQ
  rw [Derivation.leibniz, hb, smul_eq_mul, smul_eq_mul] at hL
  have heq : Q ^ 2 = RatFunc.X * (D P * Q - P * D Q) := by
    rw [← hL]
    field_simp
    ring
  apply sq_ne_X_mul_wronskian hq0 (p := p)
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [map_pow, map_mul, map_sub, map_mul, map_mul, ← hD, ← hD, RatFunc.algebraMap_X]
  exact heq

end


section

universe u

/-! ### `RING_000028` × `PROP_000003` (simple): `true`

DaRT records `PROP_000003` for `RING_000028` — *"Non-Artinian simple ring"*, `k[x; d]` for `k` a
simple ring of characteristic `0` and `d` a non-inner derivation — as `has_on_left = true` and
`has_on_right = true`, cited to Amitsur (`CITE_000106`).  `P_3` is a `SymmetricRingProperty`
(`P_3 R := IsSimpleRing R`), so the single statement below discharges both sides.

All of the content is `DiffPoly.isSimpleRing_of_not_inner`
(`DartLean/Slop/OreExtension/DifferentialPolynomialSimple.lean`), which states:

> `k` a simple ring of characteristic `0`, `d` a non-inner derivation ⟹ `k[x; d]` is simple.

**Why the existing general theorem does not apply.**  `DartLean.OrePoly.isSimpleRing_of_not_inner`
(`DartLean/Slop/OreExtension/OrePolySimple.lean`) proves exactly this shape for a
general Ore extension `K[t; σ, δ]`, but its section assumes `[DivisionRing K]` — it obtains the
minimal-degree **monic** element of a two-sided ideal by dividing by a leading coefficient.
`R_28.Param.k` is only `[Ring] [IsSimpleRing]`, so that step is unavailable and the theorem
cannot be instantiated; the file used here is the simple-coefficient variant of it, where the
monic element is instead produced from `R a R = k` for `a ≠ 0`.  At `σ = id` the other two
hypotheses of that theorem match on the nose: `σδ = δσ` is vacuous, and `im σᵐ = k` for every `m`,
so "non-inner on every `im σᵐ`" *is* `R_28.Param.not_inner`.  `CharZero` is still needed, at the
same place (dividing the `xⁿ⁻¹`-coefficient identity by `n`) — over a simple ring `(n : k)` is
central and nonzero, hence invertible because the center of a simple ring is a field.

The other ingredient the division-ring proof gets for free and this one does not have is that
`k[x; d]` is a **domain**: over a merely simple `k` it need not be.  Nothing in the argument needs
it; see the module docstring of `DifferentialPolynomialSimple.lean`.

`R_28.Param.nonempty` (`Def.lean`, witness `k = ℚ(t)`, `d = d/dt`) means this cell carries no
vacuity caveat. -/

/-- **`PROP_000003` ("simple") holds for `RING_000028`**, DaRT's non-Artinian simple ring
`k[x; d]`.

`DiffPoly.isSimpleRing_of_not_inner` applied to `R_28.Param.not_inner`, with the `IsSimpleRing k`
and `CharZero k` instances coming from `R_28.Param`.  `P_3` is a `SymmetricRingProperty`, so this
discharges both of DaRT's recorded sides at once. -/
@[dart_ring_property]
theorem P_3_R_28 (prm : R_28.Param.{u}) : P_3 (R_28 prm) :=
  DiffPoly.isSimpleRing_of_not_inner prm.d prm.not_inner

/-- `RING_000028` is a simple ring, as an instance. -/
instance instIsSimpleRingR_28 (prm : R_28.Param.{u}) : IsSimpleRing (R_28 prm) := P_3_R_28 prm

end

section

universe u

/-! ### `RING_000028` × `PROP_000044` (IBN): the member WQ is not IBN

`k = End_{ℚ(t)}(V)/S` has `k ≅ k²` (`V ≅ V ⊕ V`), and the four split elements survive in
`R = k[x; d]` through `C`.  W1 (a domain, Noetherian) is IBN, so the cell varies. -/

theorem not_P_44_R_28_paramWQ : ¬ P_44 (R_28 R_28.paramWQ.{u}) :=
  EFRQ.not_invariantBasisNumber_of_hom (R_28.C R_28.paramWQ.{u})

theorem not_forall_P_44_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_44 (R_28 prm) :=
  fun h => not_P_44_R_28_paramWQ (h _)

end

section

universe u

/-- **`RING_000028` is not π-regular** (`PROP_000046`) for every member of the family: a relation
`xⁿ b xⁿ = xⁿ` is impossible by comparing top coefficients. -/
@[dart_ring_property]
theorem not_P_46_R_28 (prm : R_28.Param.{u}) : ¬ P_46 (R_28 prm) := fun h => by
  obtain ⟨b, n, hn, hb⟩ := h (R_28.X prm)
  exact DiffPoly.X_pow_mul_mul_X_pow_ne b hn hb

end

section

universe u

/-- **WP is `I₀`** (`PROP_000048`): `R_133^{ℚ(t)}[y; d/dt]` is purely infinite
(`R_133.exists_mul_mul_eq_one`), so every left ideal not in `J` contains a nonzero idempotent. -/
theorem P_48_R_28_paramWP : P_48 (R_28 R_28.paramWP.{u}) := by
  have : CharZero R_28.prmWP.{u}.K := inferInstanceAs (CharZero R_28.Wit.{u})
  exact P_48_of_forall_exists_mul_mul_eq_one fun a ha =>
    R_133.exists_mul_mul_eq_one (prm := R_28.prmWP.{u}) R_28.witDeriv.{u}
      R_28.not_isInner_witDeriv.{u} ha

end

section

universe u

/-! ### `RING_000028` × `PROP_000067` (Bezout): the member WA is not Bezout on either side

`R = A₁(ℚ(t))[x; d/dt]`: the left ideal `R p + R x` is not principal
(`WeylK.not_isBezout_weylD`, from `DiffPoly.not_isBezout_of`); the involution
`P_163_R_28_paramWA` gives the right side.  W1 (a PID, `P_65_left/right_R_28_paramW1`) is Bezout,
so the cell varies. -/

theorem not_P_67_left_R_28_paramWA : ¬ P_67.left (R_28 R_28.paramWA.{u}) :=
  show ¬ IsBezout (DiffPoly R_28.paramWA.{u}.d) from WeylK.not_isBezout_weylD R_28.witDeriv.{u}

theorem not_P_67_right_R_28_paramWA : ¬ P_67.right (R_28 R_28.paramWA.{u}) := by
  obtain ⟨st⟩ := P_163_R_28_paramWA.{u}
  exact RingProperty.not_right_of_starRing st not_P_67_left_R_28_paramWA

theorem not_forall_P_67_left_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_67.left (R_28 prm) :=
  fun h => not_P_67_left_R_28_paramWA (h _)

theorem not_forall_P_67_right_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_67.right (R_28 prm) :=
  fun h => not_P_67_right_R_28_paramWA (h _)

end

section

universe u

/-! ### `RING_000028` × `PROP_000072` (Rickart): the member WMA is not Rickart on either side

`R_28 paramWMA ≃+* M₂(B)`, `B = A₁(ℚ(t))[x; d/dt]`; the left annihilator of
`[[x, 0], [p, 0]]` is not a summand (`WeylK.not_P_72_left_matrix_weylD`).  The involution
`P_163_R_28_paramWMA` gives the right side.  W1 (a PID, hence hereditary) is Rickart. -/

theorem not_P_72_left_R_28_paramWMA : ¬ P_72.left (R_28 R_28.paramWMA.{u}) := fun h =>
  WeylK.not_P_72_left_matrix_weylD R_28.witDeriv.{u}
    (P_72.well_defined R_28.equivWMA.{u} h)

theorem not_P_72_right_R_28_paramWMA : ¬ P_72.right (R_28 R_28.paramWMA.{u}) := by
  obtain ⟨st⟩ := P_163_R_28_paramWMA.{u}
  exact RingProperty.not_right_of_starRing st not_P_72_left_R_28_paramWMA

theorem not_forall_P_72_left_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_72.left (R_28 prm) :=
  fun h => not_P_72_left_R_28_paramWMA (h _)

theorem not_forall_P_72_right_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_72.right (R_28 prm) :=
  fun h => not_P_72_right_R_28_paramWMA (h _)

end

section

universe u

/-! ### The member W1 `= ℚ(t)[x; d/dt]` of `RING_000028` is not a V ring (`PROP_000075`)

`R ⧸ R x ≅ ℚ(t)` with `x` acting as `d/dt` is a simple left module; it is not injective because
`1/t` has no antiderivative in `ℚ(t)` (`RatFunc.derivation_ne_inv_X`), see
`OrePoly.DiffPCI.not_P_75_left_of_not_mem_range`.  The right side follows from the involution
`x ↦ -x` (`P_163_R_28_paramW1`). -/

theorem R_28.witDeriv_ne_inv_X (b : R_28.Wit.{u}) :
    R_28.witDeriv.{u} b ≠ ULift.up (RatFunc.X : RatFunc ℚ)⁻¹ := by
  intro h
  have h' : R_28.ratDeriv (ULift.down b) = (RatFunc.X : RatFunc ℚ)⁻¹ :=
    congrArg ULift.down h
  refine RatFunc.derivation_ne_inv_X R_28.ratDeriv (fun p => ?_) _ h'
  rw [R_28.ratDeriv, derivLocalization_algebraMap]
  rfl

theorem not_P_75_left_R_28_paramW1 : ¬ P_75.left (R_28 R_28.paramW1.{u}) := fun h =>
  OrePoly.DiffPCI.not_P_75_left_of_not_mem_range (R_28.witDeriv.{u}).toOreDerivation
    (ULift.up (RatFunc.X : RatFunc ℚ)⁻¹)
    (fun b => by rw [RingDerivation.toOreDerivation_apply]; exact R_28.witDeriv_ne_inv_X b)
    (P_75.well_defined (DiffPoly.equivOrePoly R_28.witDeriv.{u}) h)

theorem not_P_75_right_R_28_paramW1 : ¬ P_75.right (R_28 R_28.paramW1.{u}) := by
  obtain ⟨st⟩ := P_163_R_28_paramW1.{u}
  exact RingProperty.not_right_of_starRing st not_P_75_left_R_28_paramW1

end

section

universe u

/-- **`RING_000028` is not co-Hopfian, left** (`PROP_000083`): `x` has zero annihilator but is not
a unit. -/
@[dart_ring_property]
theorem not_P_83_left_R_28 (prm : R_28.Param.{u}) : ¬ P_83.left (R_28 prm) := fun h =>
  DiffPoly.not_isUnit_X (h (R_28.X prm) fun _ hy => by
    by_contra hne; exact DiffPoly.mul_X_ne_zero hne hy)

/-- **`RING_000028` is not co-Hopfian, right** (`PROP_000083`). -/
@[dart_ring_property]
theorem not_P_83_right_R_28 (prm : R_28.Param.{u}) : ¬ P_83.right (R_28 prm) := fun h => by
  have := h (MulOpposite.op (R_28.X prm)) fun y hy => by
    by_contra hne
    apply DiffPoly.X_mul_ne_zero (d := prm.d) (g := MulOpposite.unop y)
      (fun h0 => hne (MulOpposite.unop_injective h0))
    exact MulOpposite.op_injective hy
  exact DiffPoly.not_isUnit_X (isUnit_op.mp this)

end

section

universe u

/-- **WP is not right Ore** (`PROP_000094`): `(1 - x x*) t ≠ (1 + x) b` for regular `t`
(`R_133.not_P_94_right_diffPoly`, the shift obstruction in the Fock space). -/
theorem not_P_94_right_R_28_paramWP : ¬ P_94.right (R_28 R_28.paramWP.{u}) :=
  R_133.not_P_94_right_diffPoly (prm := R_28.prmWP.{u}) R_28.witDeriv.{u}

/-- **WP is not left Ore**: the involution `x ↔ x*`, `y ↦ -y` (`P_163_R_28_paramWP`). -/
theorem not_P_94_left_R_28_paramWP : ¬ P_94.left (R_28 R_28.paramWP.{u}) := fun h => by
  obtain ⟨st⟩ := P_163_R_28_paramWP.{u}
  exact not_P_94_right_R_28_paramWP (RingProperty.right_of_starRing st h)

end

section

universe u

/-- If `a` is left-cancellable (`r * a = 0 → r = 0`) and has no right inverse `a * c = 1`, then
`r a ↦ r` on `R a` does not extend to `R`. -/
theorem not_P_95_toPred_of_regular {S : Type u} [Ring S] (a : S)
    (ha : ∀ r : S, r * a = 0 → r = 0) (hc : ∀ c : S, a * c ≠ 1) : ¬ P_95.toPred S := by
  intro h
  have hinj : Function.Injective (LinearMap.mulRight S a) := fun x y hxy => by
    have : (x - y) * a = 0 := by
      rw [sub_mul]; exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (ha _ this)
  have hrange : LinearMap.range (LinearMap.mulRight S a) = Ideal.span {a} := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mulRight_apply, Ideal.mem_span_singleton']
  let f : (Ideal.span {a} : Ideal S) →ₗ[S] S :=
    (LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap
  obtain ⟨g, hg⟩ := h a f
  have hf : ∀ r : S, f ⟨r * a, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩ = r := fun r => by
    have : (LinearEquiv.ofEq _ _ hrange.symm) ⟨r * a, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
        = ⟨r * a, ⟨r, rfl⟩⟩ := rfl
    change (LinearEquiv.ofInjective _ hinj).symm
      ((LinearEquiv.ofEq _ _ hrange.symm) ⟨r * a, _⟩) = r
    rw [this]
    exact (LinearEquiv.ofInjective _ hinj).symm_apply_eq.mpr rfl
  have h1 : g a = 1 := by
    have := hg (1 * a) (Ideal.mem_span_singleton'.mpr ⟨1, rfl⟩)
    rw [hf 1] at this
    simpa using this
  apply hc (g 1)
  have : g a = a * g 1 := by
    have := g.map_smul a 1
    simpa using this
  rw [← this, h1]

/-- **`RING_000028` is not principally injective, left** (`PROP_000095`). -/
@[dart_ring_property]
theorem not_P_95_left_R_28 (prm : R_28.Param.{u}) : ¬ P_95.left (R_28 prm) :=
  not_P_95_toPred_of_regular (R_28.X prm)
    (fun r hr => by by_contra hne; exact DiffPoly.mul_X_ne_zero hne hr)
    (fun c => DiffPoly.X_mul_ne_one c)

/-- **`RING_000028` is not principally injective, right** (`PROP_000095`). -/
@[dart_ring_property]
theorem not_P_95_right_R_28 (prm : R_28.Param.{u}) : ¬ P_95.right (R_28 prm) :=
  not_P_95_toPred_of_regular (MulOpposite.op (R_28.X prm))
    (fun r hr => by
      by_contra hne
      apply DiffPoly.X_mul_ne_zero (d := prm.d) (g := MulOpposite.unop r)
        (fun h0 => hne (MulOpposite.unop_injective h0))
      exact MulOpposite.op_injective hr)
    (fun c hc => DiffPoly.mul_X_ne_one (d := prm.d) (MulOpposite.unop c)
      (MulOpposite.op_injective hc))

end

section

universe u

/-! ### `RING_000028` × `PROP_000162` (anti-automorphic): the member WD is not

`R = D(t)[x; d/dt]`, `D = RING_000156`.  `D(t)` is a division ring, so the units of `R` are the
nonzero constants and an anti-automorphism of `R` restricts to one of `D(t)`
(`DiffPoly.exists_antiAut_coeff`).  `D(t) = (K₁₅₆(t), σ, 2)` has none: the argument of
`not_P_162_R_156`, run over `K₁₅₆(t)` (`R_28.false_of_antiAut`), ends with `2` a norm from
`K₁₅₆(t)`, which `RatFuncTwist.norm_ne` rules out.  W1 is involutive, so the cell varies. -/

theorem not_P_162_R_28_paramWD : ¬ P_162 (R_28 R_28.paramWD.{u}) := by
  rintro ⟨φ⟩
  obtain ⟨χ, hadd, hmul, hone⟩ :=
    DiffPoly.exists_antiAut_coeff (d := R_28.dWD.{u}) R_28.isUnit_kWD φ
  exact R_28.false_of_antiAut R_28.iWD.{u} R_28.σWD_iWD R_28.norm_ne_two_WD χ hadd hmul
    hone

theorem not_forall_P_162_R_28 : ¬ ∀ prm : R_28.Param.{u}, P_162 (R_28 prm) :=
  fun h => not_P_162_R_28_paramWD (h _)

end

end DartLean
