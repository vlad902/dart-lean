module

public import DartLean.RingProperties.P_125.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Rings.R_158.KillMaps
public import DartLean.Slop.Rings.R_167.Properties
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Rings.R_158.RatPlusXPolyNotJapanese
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Rings.R_148.Base
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Rings.R_148.PowerTwoChain
public import DartLean.Slop.RingProperties.P_167.Countable

@[expose] public section

/-! # `R_158`: ring-property facts

Proofs of `P_m` facts about `R_158` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `PROP_000037` (strongly connected): `RING_000158` has only the trivial idempotents. -/
@[dart_ring_property]
theorem P_37_R_158 : P_37 R_158 := by
  have key : ∀ e : R_158, IsIdempotentElem e → constantCoeffQuot e = 0 → e = 0 := by
    intro e he hc
    obtain ⟨f, rfl⟩ := R_158.mk_surjective e
    rw [R_158.mk, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_R_158Ideal_of_constantCoeff_zero ?_ ?_
    · rwa [constantCoeffQuot_mk] at hc
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
      have : (Ideal.Quotient.mk R_158Ideal f) ^ (f.totalDegree + 1)
          = Ideal.Quotient.mk R_158Ideal f := he.pow_succ_eq _
      rw [this, sub_self]
  intro e he
  have hc : constantCoeffQuot e * constantCoeffQuot e = constantCoeffQuot e := by
    rw [← map_mul, he]
  have hc' : constantCoeffQuot e * (constantCoeffQuot e - 1) = 0 := by
    rw [mul_sub, mul_one, hc, sub_self]
  rcases mul_eq_zero.mp hc' with h | h
  · exact Or.inl (key e he h)
  · refine Or.inr ?_
    have he' : IsIdempotentElem (1 - e) := he.one_sub
    have h1 : constantCoeffQuot e = 1 := sub_eq_zero.mp h
    have hz : constantCoeffQuot (1 - e) = 0 := by rw [map_sub, map_one, h1, sub_self]
    exact (sub_eq_zero.mp (key _ he' hz)).symm

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000158`: it is a quotient of
the commutative ring `ℚ[xᵢ : i ∈ ℤ]`. -/
@[dart_ring_property]
theorem P_1_R_158 : P_1 R_158 := by
  dsimp [P_1, R_158]
  infer_instance

end

section

open MvPolynomial Polynomial

/-! ### `RING_000158` (progression-free polynomial ring) does not have stable range 1

Killing every variable `x_i`, `i ≠ 0`, kills every generator `x_z x_{z+a} x_{z+2a}` (three distinct
indices, at most one of which is `0`), giving a surjection `R_158 ↠ ℚ[X]`; and `ℚ[X]` lacks
stable range 1 (`X * X + (1 - X²) = 1`). -/

namespace R_158

/-- `x₀ ↦ X`, all other variables `↦ 0`. -/
noncomputable def phi0 : MvPolynomial ℤ ℚ →ₐ[ℚ] ℚ[X] :=
  aeval fun i : ℤ => if i = 0 then (Polynomial.X : ℚ[X]) else 0

theorem phi0_gen_eq_zero (z a : ℤ) (ha : 0 < a) :
    phi0 (MvPolynomial.X z * MvPolynomial.X (z + a) * MvPolynomial.X (z + 2 * a)) = 0 := by
  simp only [phi0, map_mul, MvPolynomial.aeval_X]
  by_cases h1 : z = 0
  · have h2 : z + a ≠ 0 := by omega
    simp [h2]
  · simp [h1]

noncomputable def toPoly : R_158 →+* ℚ[X] :=
  Ideal.Quotient.lift R_158Ideal phi0.toRingHom (by
    have hle : R_158Ideal ≤ RingHom.ker phi0.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s, ⟨z, a, ha, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have h : (MvPolynomial.monomial (Finsupp.single z 1 + Finsupp.single (z + a) 1 +
          Finsupp.single (z + 2 * a) 1) (1 : ℚ)) =
          MvPolynomial.X z * MvPolynomial.X (z + a) * MvPolynomial.X (z + 2 * a) := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      simpa [h] using phi0_gen_eq_zero z a ha
    exact fun g hg => RingHom.mem_ker.mp (hle hg))

theorem toPoly_mk (f : MvPolynomial ℤ ℚ) : toPoly (R_158.mk f) = phi0 f :=
  Ideal.Quotient.lift_mk _ _ _

end R_158

/-- `PROP_000027` (stable range 1) fails for `RING_000158`. -/
@[dart_ring_property]
theorem not_P_27_R_158 : ¬ P_27 R_158 := by
  intro h
  refine StableRangeRefute.not_isStableRange1_of_hom R_158.toPoly
    (R_158.mk (MvPolynomial.X 0)) (R_158.mk (1 - MvPolynomial.X 0 ^ 2))
    (R_158.mk (MvPolynomial.X 0)) ?_ ?_ h
  · rw [← map_mul, ← map_add]
    have : (MvPolynomial.X 0 * MvPolynomial.X 0 + (1 - MvPolynomial.X 0 ^ 2) :
        MvPolynomial ℤ ℚ) = 1 := by ring
    rw [this, map_one]
  · intro s
    have h1 : R_158.toPoly (R_158.mk (MvPolynomial.X 0)) = Polynomial.X := by
      rw [R_158.toPoly_mk]; simp [R_158.phi0]
    have h2 : R_158.toPoly (R_158.mk (1 - MvPolynomial.X 0 ^ 2)) =
        1 - Polynomial.X ^ 2 := by
      rw [R_158.toPoly_mk]; simp [R_158.phi0]
    rw [h1, h2]
    exact StableRangeRefute.not_isUnit_X_add_mul_one_sub_X_sq s

end

section

open MvPolynomial

namespace R_158

/-! ### `PROP_000083` (co-Hopfian) fails for `RING_000158`

A ring is co-Hopfian (in the left-handed reading used here) when every left-regular element is a
unit.  `RING_000158` has the regular non-unit `1 - x₀`.

* **Not a unit.** The separating character `sep 0 : T → ℚ` of `Rings/R_148/Base.lean` sends `x₀`
  to `1` and every other variable to `0`, so it sends `1 - x₀` to `0`, which is not a unit of `ℚ`.
* **Regular.** `I` is a *monomial* ideal (`mem_R_158Ideal_iff`: `f ∈ I` iff every exponent vector
  in `supp f` dominates a three-term-progression vector), and the set of "good" exponent vectors —
  those dominating no generator — is closed downwards.  If `f · (1 - x₀) ∈ I` then for every good
  `m` the coefficient identity `coeff m f = coeff (m - e₀) f` holds (and `coeff m f = 0` outright
  when `m₀ = 0`), so descending induction on the `x₀`-exponent kills every good coefficient of
  `f`, i.e. `f ∈ I`.

DART records only the left cell (`has_on_left = false`); `R_158` is commutative, so the right cell
comes for free. -/

/-- An exponent vector dominating no arithmetic-progression generator. -/
def Good (m : ℤ →₀ ℕ) : Prop := ¬ ∃ g ∈ R_158Gens, g ≤ m

theorem Good.mono {m m' : ℤ →₀ ℕ} (h : Good m) (hle : m' ≤ m) : Good m' := by
  rintro ⟨g, hg, hgm⟩
  exact h ⟨g, hg, hgm.trans hle⟩

/-- **`1 - x₀` is left regular in `ℚ[xᵢ]`, modulo `I`.** -/
theorem mem_R_158Ideal_of_mul_one_sub_X_zero {f : MvPolynomial ℤ ℚ}
    (h : f * (1 - X 0) ∈ R_158Ideal) : f ∈ R_158Ideal := by
  have key : ∀ n : ℕ, ∀ m : ℤ →₀ ℕ, m 0 = n → Good m → f.coeff m = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hmn hgood
      have hz : (f * (1 - X 0)).coeff m = 0 := by
        by_contra hc
        exact hgood (mem_R_158Ideal_iff.mp h m (mem_support_iff.mpr hc))
      rw [mul_sub, mul_one, AddMonoidAlgebra.coeff_sub_apply, coeff_mul_X'] at hz
      by_cases h0 : (0 : ℤ) ∈ m.support
      · rw [ite_eq_left h0] at hz
        have happ : ((m - Finsupp.single (0 : ℤ) 1 : ℤ →₀ ℕ)) 0 = m 0 - 1 := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hne : m 0 ≠ 0 := by simpa using h0
        have hlt : ((m - Finsupp.single (0 : ℤ) 1 : ℤ →₀ ℕ)) 0 < n := by
          rw [happ, ← hmn]; omega
        have hgood' : Good (m - Finsupp.single (0 : ℤ) 1) := hgood.mono tsub_le_self
        rw [ih _ hlt _ rfl hgood'] at hz
        simpa using hz
      · rw [ite_eq_right h0, sub_zero] at hz
        exact hz
  by_contra hf
  rw [mem_R_158Ideal_iff] at hf
  push Not at hf
  obtain ⟨m, hm, hgood⟩ := hf
  exact (mem_support_iff.mp hm) (key (m 0) m rfl (by rintro ⟨g, hg, hle⟩; exact hgood g hg hle))

/-- `1 - x₀ ∈ T`. -/
noncomputable def w83 : R_158 := 1 - R_158.x 0

theorem w83_regular : ∀ y : R_158, y * w83 = 0 → y = 0 := by
  intro y hy
  obtain ⟨g, rfl⟩ := R_158.mk_surjective y
  rw [w83, R_158.x, show (1 : R_158) = R_158.mk 1 from (map_one _).symm, ← map_sub,
    ← map_mul, R_158.mk, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [R_158.mk, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_R_158Ideal_of_mul_one_sub_X_zero hy

theorem w83_not_isUnit : ¬ IsUnit w83 := by
  intro hu
  have h := hu.map (R_148.sep 0)
  rw [w83, map_sub, map_one, R_148.sep_x, ite_eq_left rfl, sub_self] at h
  exact not_isUnit_zero h

end R_158

/-- **`PROP_000083` (co-Hopfian) fails for `RING_000158` on the left** — DART's recorded cell. -/
@[dart_ring_property]
theorem not_P_83_left_R_158 : ¬ P_83.left R_158 := fun h =>
  R_158.w83_not_isUnit (h R_158.w83 R_158.w83_regular)

/-- **`PROP_000083` (co-Hopfian) fails for `RING_000158` on the right**, since `R_158` is
commutative. -/
@[dart_ring_property]
theorem not_P_83_right_R_158 : ¬ P_83.right R_158 := fun h =>
  not_P_83_left_R_158 ((RingProperty.left_iff_right_of_isMulCommutative
    (R := R_158) ⟨⟨mul_comm⟩⟩).mpr h)

end

section

open MvPolynomial

/-! ### `RING_000158` (progression-free polynomial ring) is not coherent (`PROP_000087`)

`ann(x₀)` is not finitely generated, so the principal ideal `(x₀)` is not finitely presented
(`not_P_87_of_not_fg_leftAnnihilator`).  Suppose `ann(x₀)` were spanned by a finite `F`; choose
lifts of the elements of `F` and `a > 0` larger than every index occurring in them.  Then
`x_a x_{2a} ∈ ann(x₀)` (`0, a, 2a` is a progression).  Test against
`ψ : R_158 → ℚ[t] × ℚ`, `x₀ ↦ (t, 0)`, `x_a, x_{2a} ↦ (0, 1)`, all other variables `↦ 0` (the only
progression inside `{0, a, 2a}` is `0, a, 2a`, which `ψ` kills).  For `r ∈ F`: `r x₀ = 0` gives
`(ψ r)₁ · t = 0`, so `(ψ r)₁ = 0`; and `r` does not involve `x_a, x_{2a}`, so
`(ψ r)₂ = (ψ r)₁(0) = 0`.  Hence `ψ` kills the span of `F`, but `ψ (x_a x_{2a}) = (0, 1)`. -/

namespace R_158

open R_158

/-- The test map `x₀ ↦ (t, 0)`, `x_a, x_{2a} ↦ (0, 1)`, other variables `↦ 0`. -/
noncomputable def v (a : ℤ) (i : ℤ) : Polynomial ℚ × ℚ :=
  if i = 0 then (Polynomial.X, 0) else if i = a ∨ i = 2 * a then (0, 1) else 0

theorem hv {a : ℤ} (ha : 0 < a) :
    ∀ z d : ℤ, 0 < d → v a z * v a (z + d) * v a (z + 2 * d) = 0 := by
  intro z d hd
  simp only [v]
  split_ifs <;> first | omega | simp

end R_158

open R_158 R_158 in
/-- `ann(x₀)` is not finitely generated in `T = R_158` (used for `not_P_87_left_R_158`). -/
theorem R_158.not_fg_leftAnnihilator_x0 : ¬ (leftAnnihilator ({x 0} : Set R_158)).FG := by
  rintro ⟨F, hF⟩
  choose g hg using fun r : R_158 => mk_surjective r
  set B : ℕ := F.sup fun r => (g r).vars.sup Int.natAbs with hB
  set a : ℤ := (B : ℤ) + 1 with ha
  have ha0 : 0 < a := by omega
  set ψ := lift (v a) (hv ha0) with hψ
  have hvars : ∀ r ∈ F, ∀ i ∈ (g r).vars, i ≠ a ∧ i ≠ 2 * a := by
    intro r hr i hi
    have h1 : i.natAbs ≤ (g r).vars.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    have h2 : (g r).vars.sup Int.natAbs ≤ B :=
      Finset.le_sup (f := fun r => (g r).vars.sup Int.natAbs) hr
    omega
  have hψF : ∀ r ∈ F, ψ r = 0 := by
    intro r hr
    have hann : r * x 0 = 0 := by
      have : r ∈ leftAnnihilator ({x 0} : Set R_158) := hF ▸ Submodule.subset_span hr
      simpa using this
    have h1 : (ψ r).1 = 0 := by
      have h := congrArg Prod.fst (congrArg ψ hann)
      rw [map_mul, lift_x, map_zero, Prod.fst_mul, Prod.fst_zero] at h
      simp only [v, ite_true] at h
      exact (mul_eq_zero.mp h).resolve_right Polynomial.X_ne_zero
    have h2 : (ψ r).2 = Polynomial.eval 0 (ψ r).1 := by
      have e := MvPolynomial.hom_congr_vars
        (f₁ := (RingHom.snd (Polynomial ℚ) ℚ).comp (aeval (v a)).toRingHom)
        (f₂ := (Polynomial.evalRingHom (0 : ℚ)).comp
          ((RingHom.fst (Polynomial ℚ) ℚ).comp (aeval (v a)).toRingHom))
        (p₁ := g r) (p₂ := g r) (RingHom.ext_rat _ _) (fun i hi _ => ?_) rfl
      · rw [← hg r, lift_mk]
        simpa using e
      · obtain ⟨hia, hi2a⟩ := hvars r hr i hi
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, v]
        split_ifs <;> simp_all
    exact Prod.ext h1 (by rw [h2, h1]; simp)
  have hmem : x a * x (2 * a) ∈ leftAnnihilator ({x 0} : Set R_158) := by
    rw [mem_leftAnnihilator_singleton, x, x, x, ← map_mul, ← map_mul, mk,
      Ideal.Quotient.eq_zero_iff_mem]
    have := R_158Ideal_gen 0 a ha0
    simp only [zero_add] at this
    rw [mul_comm, ← mul_assoc]
    exact this
  rw [← hF] at hmem
  have key : ∀ y ∈ Ideal.span (F : Set R_158), ψ y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem r hr => exact hψF r hr
    | zero => exact map_zero ψ
    | add r s _ _ hr hs => rw [map_add, hr, hs, add_zero]
    | smul c r _ hr => rw [smul_eq_mul, map_mul, hr, mul_zero]
  have hzero := key _ hmem
  rw [map_mul, lift_x, lift_x] at hzero
  have h2 := congrArg Prod.snd hzero
  simp only [v, Prod.snd_mul, Prod.snd_zero] at h2
  split_ifs at h2 <;> first | omega | simp_all

/-- **`RING_000158` is not coherent.** -/
@[dart_ring_property]
theorem not_P_87_left_R_158 : ¬ P_87.left R_158 :=
  not_P_87_of_not_fg_leftAnnihilator (g := R_158.x 0) R_158.not_fg_leftAnnihilator_x0

end

section

/-! ### `PROP_000089` (ACC on annihilators) fails for `RING_000158`

DART's recorded reason is *"the powers of 2 is known to be a 3-AP free sequence.  Let
`pₙ = ∏_{i=0}^n x_{2^i}` and `aₙ = x_{3·2^{n-1}}`; then `aₙ` annihilates `pₙ` but not
`p_{n-1}`."*

All of that is already available: `DartLean/Slop/Rings/R_148/PowerTwoChain.lean` builds `pₙ` and
`aₙ = x_{3·2ⁿ}` **as elements of `R_158`** (`R_148.pT`, `R_148.qT`) in order to feed them, via
`SkewPolynomial.C`, into the Ore extension `R_148 = R_158[x; σ]`.  Here they are used directly in
`R_158`, one layer down, where the chain is even shorter to write.

No Szemerédi/van der Waerden input is needed: progression-freeness of `{2⁰, …, 2ⁿ} ∪ {3·2ⁿ}` is
the elementary inequality `2^α + 2^γ = 2^{β+1} ≤ 2^γ` (`R_148.pow2Set_progressionFree`).

`R_158` is commutative, so the same chain settles the (DART-unrecorded) right-hand cell too. -/

/-- The annihilator chain `Aₙ = ann(pₙ)`. -/
def R_158_annChain (n : ℕ) : Set R_158 := {a : R_158 | ∀ x ∈ ({R_148.pT n} : Set R_158), a * x = 0}

theorem R_158_annChain_mono (n : ℕ) : R_158_annChain n ⊆ R_158_annChain (n + 1) := by
  intro a ha
  rintro x rfl
  rw [R_148.pT_succ, ← mul_assoc, ha _ rfl, zero_mul]

theorem R_158_qT_mem : ∀ n, R_148.qT n ∈ R_158_annChain (n + 1) := by
  rintro n x rfl
  exact R_148.qT_mul_pT_succ n

theorem R_158_qT_notMem : ∀ n, R_148.qT n ∉ R_158_annChain n := by
  intro n hn
  exact R_148.qT_mul_pT_ne_zero n (hn _ rfl)

/-- **`PROP_000089` fails for `RING_000158` on the left** — DART's recorded cell. -/
@[dart_ring_property]
theorem not_P_89_left_R_158 : ¬ P_89.left R_158 := by
  intro h0
  obtain ⟨n, hn⟩ := h0 R_158_annChain (fun n => ⟨_, rfl⟩) R_158_annChain_mono
  exact R_158_qT_notMem n (hn (R_158_qT_mem n))

/-- The same chain on the right: `R_158` is commutative, so the opposite ring is isomorphic to it
and the left-hand refutation transports (`RingProperty.left_iff_right_of_isMulCommutative`). -/
@[dart_ring_property]
theorem not_P_89_right_R_158 : ¬ P_89.right R_158 := fun h =>
  not_P_89_left_R_158 ((RingProperty.left_iff_right_of_isMulCommutative
    (R := R_158) ⟨⟨mul_comm⟩⟩).mpr h)

end

section

open Polynomial

/-! ### `RING_000158` (progression-free polynomial ring) is not Jacobson (`PROP_000125`)

`R_158` maps onto every countable `ℚ`-algebra (`R_158.exists_surjective`), in particular onto the
local domain `ℚ[t]_(t)`, which is not Jacobson (its Jacobson radical `(t)` is not `(0)`,
`not_isJacobsonRing_of_isLocalRing_of_isDomain`); Jacobson rings pass to quotients. -/

namespace R_158

theorem countable_polynomial_rat : Countable ℚ[X] :=
  Countable.of_equiv _ ((Equiv.refl _).trans
    (AddMonoidAlgebra.coeffEquiv (R := ℚ) (M := ℕ))).symm

end R_158

open R_158 in
/-- **`RING_000158` is not a Jacobson ring.** -/
@[dart_ring_property]
theorem not_P_125_R_158 : ¬ P_125 R_158 := by
  rintro ⟨_, hJ⟩
  have : IsJacobsonRing R_158 := hJ
  let p : Ideal ℚ[X] := Ideal.span {X}
  have hp : p.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have : Countable ℚ[X] := countable_polynomial_rat
  have : Countable (Localization.AtPrime p) := DartLean.Torch.countable_localization _
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  obtain ⟨f, hf⟩ := R_158.exists_surjective (Localization.AtPrime p)
  refine not_isJacobsonRing_of_isLocalRing_of_isDomain _ ?_ (isJacobsonRing_of_surjective ⟨f, hf⟩)
  intro hbot
  have hmem : algebraMap ℚ[X] (Localization.AtPrime p) X ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p X).mpr (Ideal.subset_span rfl)
  rw [hbot, Ideal.mem_bot] at hmem
  exact X_ne_zero ((IsLocalization.injective (Localization.AtPrime p)
    p.primeCompl_le_nonZeroDivisors) (by rw [hmem, map_zero]))

end

section

open MvPolynomial

/-! ### `RING_000158` (progression-free polynomial ring) is not catenary (`PROP_000131`)

As for `ℝ[x₁, x₂, …]` (`not_P_131_R_88`): with `Sₖ = {3^m : m ≥ k}` (progression-free, inside the
powers of `3`), the primes `pₖ = ker (piS Sₖ)` form a strictly increasing chain
`p₀ ⊊ p₁ ⊊ ⋯ ⊊ pₙ ⊊ 𝔪 = ker (piS ∅)` (`x_{3^k} ∈ p_{k+1} ∖ pₖ`), so the fixed pair `(p₀, 𝔪)`
is joined by chains of every length, which a catenary spectrum forbids
(`not_isCatenaryOrder_of_unbounded_chains`). -/

namespace R_158

open R_158

/-- `Sₖ = {3^m : m ≥ k}`. -/
def S (k : ℕ) : Set ℤ := {i | ∃ m : ℕ, k ≤ m ∧ i = 3 ^ m}

theorem S_subset_pow3 (k : ℕ) : S k ⊆ pow3 := fun _ ⟨m, _, hm⟩ => ⟨m, hm⟩

theorem progressionFree_S (k : ℕ) : ProgressionFree (S k) :=
  progressionFree_pow3.mono (S_subset_pow3 k)

theorem progressionFree_empty : ProgressionFree (∅ : Set ℤ) := fun _ _ _ h => h.1

theorem pow_mem_S (k : ℕ) : ((3 : ℤ) ^ k) ∈ S k := ⟨k, le_rfl, rfl⟩

theorem pow_notMem_S_succ (k : ℕ) : ((3 : ℤ) ^ k) ∉ S (k + 1) := by
  rintro ⟨m, hm, he⟩
  have := (pow_right_injective₀ (by norm_num : (0 : ℤ) < 3) (by norm_num)) he
  omega

/-- The prime `pₖ = ker (piS Sₖ)`. -/
noncomputable def P (k : ℕ) : PrimeSpectrum R_158 := pt (S k) (progressionFree_S k)

/-- The maximal ideal `𝔪 = (xᵢ : i ∈ ℤ) = ker (piS ∅)`. -/
noncomputable def M : PrimeSpectrum R_158 := pt ∅ progressionFree_empty

theorem x_notMem_P (k : ℕ) : x (3 ^ k) ∉ (P k).asIdeal := fun h => by
  have h' : piS (S k) (progressionFree_S k) (x (3 ^ k)) = 0 := RingHom.mem_ker.mp h
  rw [piS_x_of_mem _ (pow_mem_S k)] at h'
  exact X_ne_zero _ h'

theorem P_lt_succ (k : ℕ) : P k < P (k + 1) := by
  refine lt_of_le_of_ne (ker_piS_mono _ _ fun i ⟨m, hm, he⟩ => ⟨m, by omega, he⟩)
    fun hcon => x_notMem_P k ?_
  rw [hcon]
  exact RingHom.mem_ker.mpr (piS_x_of_notMem _ (pow_notMem_S_succ k))

theorem P_lt_M (k : ℕ) : P k < M := by
  refine lt_of_le_of_ne (ker_piS_mono _ _ (Set.empty_subset _)) fun hcon => x_notMem_P k ?_
  rw [hcon]
  exact RingHom.mem_ker.mpr (piS_x_of_notMem _ (Set.notMem_empty _))

/-- The chain `p₀ ⊊ ⋯ ⊊ pₙ ⊊ 𝔪`, of length `n + 1`. -/
noncomputable def chain (n : ℕ) : LTSeries (PrimeSpectrum R_158) where
  length := n + 1
  toFun i := if (i : ℕ) ≤ n then P i else M
  step i := by
    have hc : ((i.castSucc : Fin (n + 2)) : ℕ) = (i : ℕ) := rfl
    have hs : ((i.succ : Fin (n + 2)) : ℕ) = (i : ℕ) + 1 := rfl
    have hle : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp only [hc, hs, hle, ite_true]
    by_cases h : (i : ℕ) + 1 ≤ n
    · simpa [h] using P_lt_succ (i : ℕ)
    · simpa [h] using P_lt_M (i : ℕ)

theorem not_isCatenaryOrder : ¬ IsCatenaryOrder (PrimeSpectrum R_158) := by
  refine not_isCatenaryOrder_of_unbounded_chains (p := P 0) (q := M) fun n => ?_
  refine ⟨chain n, ?_, ?_, Nat.le_succ n⟩
  · change (if ((0 : Fin (n + 2)) : ℕ) ≤ n then P ((0 : Fin (n + 2)) : ℕ) else M) = P 0
    simp
  · change (if ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) ≤ n then
      P ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) else M) = M
    simp

end R_158

/-- **`RING_000158` is not catenary.** -/
@[dart_ring_property]
theorem not_P_131_R_158 : ¬ P_131 R_158 := by
  rintro ⟨_, hcat⟩
  exact R_158.not_isCatenaryOrder hcat

end

section

/-! ### `RING_000158` (progression-free polynomial ring) is not universally Japanese (`PROP_000139`)

`R_158` maps onto every countable `ℚ`-algebra (`R_158.exists_surjective`), in particular onto the
countable domain `A = ℚ + X·ℚ[s][X]`, which is not Japanese
(`R_158.not_isJapanese_A`: `b t` is integral over `A` for every `b ∈ ℚ[s]`,
`t² = X`, and `ℚ[s]` is not finite over `ℚ`).  As a quotient, `A` is a finite-type
`R_158`-algebra. -/

/-- **`RING_000158` is not universally Japanese.** -/
@[dart_ring_property]
theorem not_P_139_R_158 : ¬ P_139 R_158 := by
  rintro ⟨_, hJ⟩
  have : Countable R_158.A := R_158.countable_A
  obtain ⟨f, hf⟩ := R_158.exists_surjective R_158.A
  let : Algebra R_158 R_158.A := f.toAlgebra
  exact R_158.not_isJapanese_A
    (hJ _ (RingHom.FiniteType.of_surjective f hf) inferInstance)

end

section

open MvPolynomial

/-! ### `RING_000158` (progression-free polynomial ring) is not J-0 (`PROP_000142`)

Let `f ≠ 0`.  Pick a finite progression-free `V` with `piS V f ≠ 0`
(`R_158.exists_finset_piS_ne_zero`) and let `q = ker (piS V)`, a prime avoiding `f`.  With
`|v| ≤ B` on `V` and `N = 3B + 1`, the sets `V ∪ {N}` and `V ∪ {2N, 3N}` are still
progression-free while `x_N · (x_{2N} x_{3N}) = 0`; neither factor dies in `R_q`
(`R_158.not_isDomain_localization`), so `R_q` is not a domain, hence not regular local.  The
singular locus is dense (`not_P_142_of_dense_singular`). -/

open R_158 in
/-- Every nonzero `f` avoids a prime at which `R_158` is not regular. -/
theorem R_158.exists_singular (f : R_158) (hf : f ≠ 0) :
    ∃ q : PrimeSpectrum R_158, f ∉ q.asIdeal ∧ q ∉ regularLocus R_158 := by
  obtain ⟨V, hV, hfV⟩ := exists_finset_piS_ne_zero hf
  set B : ℤ := ∑ v ∈ V, |v| with hB
  have hbound : ∀ w ∈ V, -B ≤ w ∧ w ≤ B := fun w hw =>
    abs_le.mp (Finset.single_le_sum (f := fun v : ℤ => |v|) (fun _ _ => abs_nonneg _) hw)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set N : ℤ := 3 * B + 1 with hN
  have hTa : ProgressionFree ((V : Set ℤ) ∪ {N}) := by
    rintro z d hd ⟨h1, h2, h3⟩
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
      | exact hV z d hd ⟨h1, h2, h3⟩
      | (try have k1 := hbound _ h1
         try have k2 := hbound _ h2
         try have k3 := hbound _ h3
         omega)
  have hTb : ProgressionFree ((V : Set ℤ) ∪ {N + N, N + 2 * N}) := by
    rintro z d hd ⟨h1, h2, h3⟩
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      at h1 h2 h3
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      rcases h3 with h3 | h3 | h3 <;>
      first
      | exact hV z d hd ⟨h1, h2, h3⟩
      | (try have k1 := hbound _ h1
         try have k2 := hbound _ h2
         try have k3 := hbound _ h3
         omega)
  have hab : x N * (x (N + N) * x (N + 2 * N)) = 0 := by
    rw [x, x, x, ← map_mul, ← map_mul, mk, Ideal.Quotient.eq_zero_iff_mem, ← mul_assoc]
    exact R_158Ideal_gen N N (by omega)
  refine ⟨pt V hV, fun hmem => hfV (RingHom.mem_ker.mp hmem), fun hreg => ?_⟩
  have : IsRegularLocalRing (Localization.AtPrime (pt V hV).asIdeal) := hreg
  refine not_isDomain_localization hV hTa hTb Set.subset_union_left Set.subset_union_left hab
    ?_ ?_ inferInstance
  · rw [piS_x_of_mem hTa (by simp)]
    exact X_ne_zero _
  · rw [map_mul, piS_x_of_mem hTb (by simp), piS_x_of_mem hTb (by simp)]
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)

/-- **`RING_000158` is not J-0**: no nonempty open subset of `Spec R_158` is regular. -/
@[dart_ring_property]
theorem not_P_142_R_158 : ¬ P_142 R_158 :=
  not_P_142_of_dense_singular R_158 R_158.exists_singular

end

section

/-- `ℚ[xᵢ : i ∈ ℤ]` is countable: it is `(ℤ →₀ ℕ) →₀ ℚ`, a `Finsupp` over countable data. -/
theorem countable_mvPolynomial_int_rat : Countable (MvPolynomial ℤ ℚ) :=
  Countable.of_equiv _ (AddMonoidAlgebra.coeffEquiv (R := ℚ) (M := ℤ →₀ ℕ)).symm

/-- DART records `PROP_000149` (countable) as **true** for `RING_000158`: it is a quotient of the
countable ring `ℚ[xᵢ : i ∈ ℤ]`. -/
@[dart_ring_property]
theorem P_149_R_158 : P_149 R_158 := by
  dsimp [P_149]
  have := countable_mvPolynomial_int_rat
  exact R_158.mk_surjective.countable

end

end DartLean
