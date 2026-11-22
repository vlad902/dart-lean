module

public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_210.Maps
public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.Rings.R_210.Chains
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.RingProperties.P_23.Def
public import Mathlib.RingTheory.LocalRing.NonLocalRing
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Polynomial.PolynomialRingNegatives
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # `R_210`: ring-property facts

Proofs of `P_m` facts about `R_210` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_210 (prm : R_210.Param) : P_1 (R_210 prm) := by
  dsimp [P_1, R_210]
  infer_instance

end

section

universe u

/-! ### `RING_000210` is semiprimitive (`PROP_000006`)

`U(A) = U(T) = K^*` (`R_210.exists_const_of_isUnit`).  If `a ∈ J(A)` then
`a + 1` is a unit, hence a constant, so `a = d ∈ K`; if `d ≠ 0` then `a · (−d⁻¹) + 1 = 0` would
have to be a unit. -/

/-- **`RING_000210` is semiprimitive** (`PROP_000006`). -/
@[dart_ring_property]
theorem P_6_R_210 (prm : R_210.Param.{u}) : P_6 (R_210 prm) := by
  change Ring.jacobson (R_210 prm) = ⊥
  rw [eq_bot_iff]
  intro f hf
  set κ : R_210.K prm →+* R_210 prm := (R_210.ofT prm).comp (R_210.constHom prm) with hκ
  obtain ⟨c, hc⟩ := R_210.exists_const_of_isUnit prm (Ring.mem_jacobson_iff.mp hf 1)
  have hfc : f = κ (c - 1) := by
    rw [map_sub, map_one, hκ, RingHom.comp_apply, R_210.constHom_apply, ← hc]
    ring
  by_cases hd : c - 1 = 0
  · rw [hfc, hd, map_zero]; exact Submodule.zero_mem _
  · exfalso
    have hu := Ring.mem_jacobson_iff.mp hf (κ (-(c - 1)⁻¹))
    rw [hfc, ← map_mul, ← map_one κ, ← map_add, mul_neg, mul_inv_cancel₀ hd,
      neg_add_cancel, map_zero] at hu
    exact not_isUnit_zero hu

end

section

universe u

/-! ### `RING_000210` is not local (`PROP_000023`)

In the base ring `T = K[Z, {X/Zⁿ, Y/Zⁿ}]` both `Z` and `1 - Z` are non-units: `Z` is
`R_210.Zelt_not_isUnit`, and if `(1 - Z)·u = 1` with `u ∈ T`, write `u = g / Zᵏ` with `g` a
polynomial (`R_210.exists_num`); then `(1 - Z)·g = Zᵏ` in `K[X, Y, Z]`, and evaluating every
variable at `1` gives `0 = 1`.  Both stay non-units in the atomic closure `R_210 = 𝒜^∞(T)`
(`Roitman.isUnit_toAtomicClosure_iff`), and they sum to `1`. -/

namespace R_210

/-- `1 - Z` is not invertible in `T`. -/
theorem one_sub_Zg_not_isUnit_aux (prm : R_210.Param.{u}) :
    ¬ ∃ u ∈ baseSubring prm, (1 - Zg prm) * u = 1 := by
  rintro ⟨u, hu, hZu⟩
  obtain ⟨k, g, hg, -⟩ := exists_num prm hu
  have hinj := IsFractionRing.injective (Poly prm) (Frac prm)
  have key : (1 - MvPolynomial.X 2 : Poly prm) * g = (MvPolynomial.X 2 : Poly prm) ^ k := by
    refine hinj ?_
    rw [map_mul, ← hg, ← mul_assoc, map_sub, map_one,
      show algebraMap (Poly prm) (Frac prm) (MvPolynomial.X 2) = Zg prm from rfl, hZu, one_mul]
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : K prm))) key
  simp at hev

end R_210

namespace R_210

theorem one_sub_Zelt_not_isUnit (prm : R_210.Param.{u}) : ¬ IsUnit (1 - Zelt prm) := by
  rintro ⟨v, hv⟩
  have h1 : (1 - Zelt prm) * ((v⁻¹ : (R_210.T prm)ˣ) : R_210.T prm) = 1 := by
    rw [← hv]; exact v.mul_inv
  refine R_210.one_sub_Zg_not_isUnit_aux prm ⟨tHom prm ((v⁻¹ : (R_210.T prm)ˣ) : R_210.T prm),
    tHom_mem prm _, ?_⟩
  simpa [Zelt] using congrArg (tHom prm) h1

end R_210

/-- **`PROP_000023` (local) fails for `RING_000210`**: `Z` and `1 - Z` are non-units. -/
@[dart_ring_property]
theorem not_P_23_R_210 (prm : R_210.Param.{u}) : ¬ P_23 (R_210 prm) := by
  refine IsLocalRing.not_isLocalRing_def (a := R_210.ofT prm (R_210.Zelt prm))
    (b := R_210.ofT prm (1 - R_210.Zelt prm)) ?_ ?_ (by rw [map_sub, map_one]; abel)
  · exact (Roitman.isUnit_toAtomicClosure_iff _ _).not.mpr (R_210.Zelt_not_isUnit prm)
  · exact (Roitman.isUnit_toAtomicClosure_iff _ _).not.mpr (R_210.one_sub_Zelt_not_isUnit prm)

end

section

universe u

/-! ### `RING_000210` does not have stable range one (`PROP_000027`)

The retraction `ρ : A → T` followed by `T → K[Z]` (`X, Y ↦ 0`) is a
surjection `π₀ : A → K[t]` (`R_210.pi0`), stable range one passes to quotients, and `K[t]` does not
have it (`PolyNeg.not_stableRangeOne`). -/

/-- **`RING_000210` does not have stable range one** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_210 (prm : R_210.Param.{u}) : ¬ P_27 (R_210 prm) := by
  intro h
  refine PolyNeg.not_stableRangeOne (D := R_210.K prm) fun a' b' x' hx' ↦ ?_
  obtain ⟨a, rfl⟩ := R_210.pi0_surjective prm a'
  obtain ⟨x, rfl⟩ := R_210.pi0_surjective prm x'
  have hb : R_210.pi0 prm (1 - x * a) = b' := by
    rw [map_sub, map_one, map_mul]
    exact (eq_sub_of_add_eq' hx').symm
  obtain ⟨y, hy⟩ := h a (1 - x * a) x (by ring)
  refine ⟨R_210.pi0 prm y, ?_⟩
  have := hy.map (R_210.pi0 prm)
  rwa [map_add, map_mul, hb] at this

end

section

universe u

/-! ### `RING_000210` does not satisfy ACC on principal ideals (`PROP_000088`)

`X/Zⁿ = Z · X/Zⁿ⁺¹` in `T ⊆ A`, and `Z` is not a unit of `A`
(`U(A) = U(T)`, Roitman Thm 3.3(2)); `A` is a domain, so `(X/Zⁿ) ⊊ (X/Zⁿ⁺¹)`. -/

namespace R_210

variable (prm : R_210.Param.{u})

/-- `X / Zⁿ`, as an element of `A`. -/
noncomputable def xDivA (n : ℕ) : R_210 prm :=
  ofT prm (tMk prm (R_210.xDiv prm n) (R_210.xDiv_mem prm n))

theorem xDivA_eq (n : ℕ) : xDivA prm n = ofT prm (Zelt prm) * xDivA prm (n + 1) := by
  rw [xDivA, xDivA, ← map_mul]
  congr 1
  refine tHom_injective prm ?_
  rw [map_mul]
  simp only [tHom_tMk, Zelt, R_210.xDiv]
  rw [pow_succ, ← div_div, mul_div_cancel₀ _ (R_210.Zg_ne_zero prm)]

theorem xDivA_ne_zero (n : ℕ) : xDivA prm n ≠ 0 := by
  rw [xDivA, Ne, map_eq_zero_iff _ (ofT_injective prm)]
  intro h
  have := congrArg (tHom prm) h
  rw [tHom_tMk, map_zero, R_210.xDiv] at this
  exact div_ne_zero (R_210.gen_ne_zero prm 0) (pow_ne_zero n (R_210.Zg_ne_zero prm)) this

theorem ofT_Zelt_not_isUnit : ¬ IsUnit (ofT prm (Zelt prm)) := fun h ↦
  Zelt_not_isUnit prm ((Roitman.isUnit_toAtomicClosure_iff _ _).mp h)

end R_210

/-- **`RING_000210` does not satisfy ACC on principal ideals** (`PROP_000088`). -/
@[dart_ring_property]
theorem not_P_88_left_R_210 (prm : R_210.Param.{u}) : ¬ P_88.left (R_210 prm) := by
  intro h
  have : WellFoundedGT {I : Ideal (R_210 prm) // I.IsPrincipal} := h
  let f : ℕ → {I : Ideal (R_210 prm) // I.IsPrincipal} :=
    fun n ↦ ⟨Ideal.span {R_210.xDivA prm n}, ⟨⟨_, rfl⟩⟩⟩
  refine not_strictMono_of_wellFoundedGT f (strictMono_nat_of_lt_succ fun n ↦ ?_)
  refine lt_of_le_of_ne ?_ ?_
  · change Ideal.span {R_210.xDivA prm n} ≤ Ideal.span {R_210.xDivA prm (n + 1)}
    rw [Ideal.span_singleton_le_span_singleton, R_210.xDivA_eq prm n]
    exact dvd_mul_left _ _
  · intro heq
    have heq' : Ideal.span {R_210.xDivA prm n} = Ideal.span {R_210.xDivA prm (n + 1)} :=
      congrArg Subtype.val heq
    rw [Ideal.span_singleton_eq_span_singleton, R_210.xDivA_eq prm n] at heq'
    obtain ⟨u, hu⟩ := heq'.symm
    have h2 : (u : R_210 prm) = R_210.ofT prm (R_210.Zelt prm) :=
      mul_left_cancel₀ (R_210.xDivA_ne_zero prm (n + 1)) (hu.trans (mul_comm _ _))
    exact R_210.ofT_Zelt_not_isUnit prm (h2 ▸ u.isUnit)

end

section

/-! ### `RING_000210` is **not** a GCD domain (`PROP_000123`)

DaRT records `has_on_left = false` with citation `CITE_000694` = M. Roitman, *Polynomial
extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993), 187–199, **Example 5.1**
(pp. 196–197).

Roitman's own route is stronger than what is needed here: he shows that `X` and `Y` have no
*maximal* common divisor in `T`, hence (Theorem 3.3(7), p. 194) none in `A = 𝒜^∞(T)`, so `A` is
not even a *weak* GCD domain.  DaRT's `PROP_000123` is the (weaker) GCD-domain property, and for
that the other half of Example 5.1 already suffices:

by Theorem 3.3(5) *every* reducible element of `A` is a product of **two** atoms, while in a GCD
domain atoms are prime; applying this to `a³` for a nonzero nonunit `a` forces a factorization of
length 3 to have length 2, which is impossible.  See
`Roitman.not_isGCDMonoid_of_red_eq_mul_irreducible`.

The only input specific to this ring is that `T` is not a field: `X ∈ T` is a nonzero nonunit
(`R_210.Xelt_ne_zero`, `R_210.Xelt_not_isUnit`), and `𝒰(𝒜^∞(T)) = 𝒰(T)`. -/

@[dart_ring_property]
theorem not_P_123_R_210 (prm : R_210.Param.{u}) : ¬ P_123 (R_210 prm) := by
  rintro ⟨_hc, _hd, hgcd⟩
  exact Roitman.not_isGCDMonoid_atomicClosure (R_210.T prm)
    (R_210.Xelt_ne_zero prm) (R_210.Xelt_not_isUnit prm) hgcd

end

section

/-! ### `RING_000210` is an atomic domain (`PROP_000124`)

DaRT records `has_on_left = true` with citation `CITE_000694` = M. Roitman, *Polynomial
extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993), 187–199, **Example 5.1**
(pp. 196–197): "by Theorem 3.3(5), any reducible element in `A` is a product of two atoms, in
particular `A` is atomic".

`R_210 prm = 𝒜^∞(T)`, so this is Roitman's Theorem 3.3(5) (p. 194) applied to `T`; the theorem
itself holds for *every* domain and is proved in `DartLean/Slop/Divisibility/AtomicClosureAtoms.lean` as
`Roitman.atomicClosure_atomic`.  Nothing about the particular base ring `T` is used here. -/

@[dart_ring_property]
theorem P_124_R_210 (prm : R_210.Param.{u}) : P_124 (R_210 prm) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact Roitman.atomicClosure_atomic (R_210.T prm)

end

section

universe u

/-! ### `RING_000210` is not a Jacobson ring (`PROP_000125`)

`A = 𝒜^∞(T)` maps **onto**
`D = K[t]_(t)` (`R_210.jacMap_surjective`), and `D` is a local domain that is not a field, hence not
Jacobson; Jacobson passes to quotients.

The map: `T → K[t] → D` (`R_210.phi0`), extended to the first stage `𝒜¹(T)` by sending
`X_s ↦ (1 + φ s)⁻¹` whenever `1 + φ s` is a unit of `D` (and `X_s ↦ 1` otherwise), and by
`X_s ↦ 1` at every later stage (`Roitman.closureLift`).  Since `φ(Z · (Z · w)) = t² · φ(w)` and
`Z · (Z · w)` is reducible for `w ≠ 0`, the image contains `K[t]` and every `(1 + t² g)⁻¹`, and
`(1 + t q)⁻¹ = (1 − t q)(1 − t² q²)⁻¹`; so it contains every `a / b` with `b(0) ≠ 0`. -/

namespace R_210

open Polynomial

variable (prm : R_210.Param.{u})

/-- The prime `(t) = ker (t ↦ 0)` of `K[t]`. -/
noncomputable abbrev tIdeal : Ideal (Polynomial (R_210.K prm)) :=
  RingHom.ker (Polynomial.evalRingHom (0 : R_210.K prm))

instance tIdeal_isPrime : (tIdeal prm).IsPrime := RingHom.ker_isPrime _

/-- `D = K[t]_(t)`. -/
noncomputable abbrev DLoc : Type u := Localization.AtPrime (tIdeal prm)

/-- `T → K[t] → K[t]_(t)`. -/
noncomputable def phiD : R_210.T prm →+* DLoc prm :=
  (algebraMap (Polynomial (R_210.K prm)) (DLoc prm)).comp (phi0 prm)

/-- The unit choices at the first stage: `X_s ↦ (1 + φ s)⁻¹` when that is a unit. -/
noncomputable def wD (s : Roitman.Red (R_210.T prm)) : (DLoc prm)ˣ := by
  classical
  exact if h : IsUnit (1 + phiD prm s) then h.unit⁻¹ else 1

/-- `X_s`, as an element of the first stage `𝒜¹(T)`. -/
noncomputable def xElt1 (s : Roitman.Red (R_210.T prm)) : Roitman.Stage (R_210.T prm) 1 :=
  Roitman.xElt (R_210.T prm) (Roitman.Red (R_210.T prm)) s

/-- The first-stage hom `𝒜¹(T) → D`. -/
noncomputable def psiD : Roitman.Stage (R_210.T prm) 1 →+* DLoc prm :=
  Roitman.stepLift (R := R_210.T prm) (S := Roitman.Red (R_210.T prm)) (phiD prm) (wD prm)

/-- **The hom `A → K[t]_(t)`.** -/
noncomputable def jacMap : R_210 prm →+* DLoc prm :=
  Roitman.closureLift (R_210.T prm) 1 (psiD prm)

theorem jacMap_ofT (t : R_210.T prm) : jacMap prm (ofT prm t) = phiD prm t := by
  have h1 : ofT prm t = Roitman.ofStage (R_210.T prm) 1
      (Roitman.stageMap (R_210.T prm) 0 1 (Nat.zero_le 1) t) :=
    (Roitman.ofStage_stageMap _ 0 1 _ t).symm
  have h2 : Roitman.stageMap (R_210.T prm) 0 1 (Nat.zero_le 1)
      = Roitman.stageHom (R_210.T prm) 0 := by
    rw [Roitman.stageMap_succ _ 0 0 le_rfl (Nat.zero_le 1), Roitman.stageMap_self]
    rfl
  rw [h1, jacMap, Roitman.closureLift_ofStage, h2]
  exact Roitman.stepLift_stepHom (R := R_210.T prm) (S := Roitman.Red (R_210.T prm)) _ _ t

theorem jacMap_xElt (s : Roitman.Red (R_210.T prm)) :
    jacMap prm (Roitman.ofStage (R_210.T prm) 1 (xElt1 prm s)) = wD prm s := by
  rw [jacMap, Roitman.closureLift_ofStage]
  exact Roitman.stepLift_xElt (R := R_210.T prm) (S := Roitman.Red (R_210.T prm)) _ _ s

theorem not_isUnit_Zelt_mul (x : R_210.T prm) : ¬ IsUnit (Zelt prm * x) := fun h ↦
  Zelt_not_isUnit prm (isUnit_of_mul_isUnit_left h)

/-- The inverse of `1 + t² g` lies in the image of `jacMap`. -/
theorem exists_jacMap_inv (g : Polynomial (R_210.K prm)) :
    ∃ a : R_210 prm, jacMap prm a *
      algebraMap (Polynomial (R_210.K prm)) (DLoc prm) (1 + X * (X * g)) = 1 := by
  by_cases hg : g = 0
  · exact ⟨1, by simp [hg]⟩
  set w := phi0Section prm g
  have hw : phi0 prm w = g := by
    rw [← RingHom.comp_apply, phi0_comp_section, RingHom.id_apply]
  have hw0 : w ≠ 0 := fun h ↦ hg (by rw [← hw, h, map_zero])
  have hs : Zelt prm * (Zelt prm * w) ∈ Roitman.Red (R_210.T prm) :=
    ⟨mul_ne_zero (Zelt_ne_zero prm) (mul_ne_zero (Zelt_ne_zero prm) hw0), _, _,
      Zelt_not_isUnit prm, not_isUnit_Zelt_mul prm w, rfl⟩
  have hphi : 1 + phiD prm (Zelt prm * (Zelt prm * w))
      = algebraMap (Polynomial (R_210.K prm)) (DLoc prm) (1 + X * (X * g)) := by
    simp [phiD, hw]
  have hu : IsUnit (1 + phiD prm (Zelt prm * (Zelt prm * w))) := by
    rw [hphi]
    refine IsLocalization.map_units (DLoc prm) (⟨_, ?_⟩ : (tIdeal prm).primeCompl)
    simp [Ideal.primeCompl, tIdeal]
  refine ⟨Roitman.ofStage (R_210.T prm) 1 (xElt1 prm ⟨_, hs⟩), ?_⟩
  rw [jacMap_xElt, ← hphi, wD]
  split_ifs with h'
  · exact h'.val_inv_mul
  · exact absurd hu h'

/-- **`A = 𝒜^∞(T)` maps onto `K[t]_(t)`.** -/
theorem jacMap_surjective : Function.Surjective (jacMap prm) := by
  intro d
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (tIdeal prm).primeCompl d
  set α := algebraMap (Polynomial (R_210.K prm)) (DLoc prm)
  set c := (y : Polynomial (R_210.K prm)).coeff 0
  have hc : c ≠ 0 := by
    have := y.property
    simpa [Ideal.primeCompl, tIdeal, Polynomial.coeff_zero_eq_eval_zero, c] using this
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := (y : Polynomial (R_210.K prm)))
  set q' := C c⁻¹ * q
  have hy : (y : Polynomial (R_210.K prm)) = C c * (1 + X * q') := by
    have : (y : Polynomial (R_210.K prm)) = C c + X * q := by rw [← hq]; ring
    rw [this, mul_add, mul_one, ← mul_assoc, mul_comm (C c) X, mul_assoc, ← mul_assoc (C c),
      ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  obtain ⟨a, ha⟩ := exists_jacMap_inv prm (-(q' ^ 2))
  obtain ⟨b, hb⟩ := phi0_surjective prm (x * C c⁻¹ * (1 - X * q'))
  refine ⟨ofT prm b * a, ?_⟩
  change jacMap prm (ofT prm b * a) = IsLocalization.mk' (DLoc prm) x y
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, map_mul, jacMap_ofT, phiD, RingHom.comp_apply,
    hb, hy]
  have hc1 : α (C c⁻¹) * α (C c) = 1 := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, map_one]
  simp only [map_mul, map_add, map_sub, map_one, map_neg, map_pow] at ha ⊢
  linear_combination (-(α x) * (1 - α X * α q') * (1 + α X * α q') * jacMap prm a) * hc1
    + (-(α x)) * ha

/-- **`K[t]_(t)` is not a Jacobson ring**: it is local, so Jacobson would force its maximal
ideal to be the nilradical, but `t` is not nilpotent. -/
theorem not_isJacobsonRing_DLoc : ¬ IsJacobsonRing (DLoc prm) := by
  intro h
  have hj := IsJacobsonRing.out' _ (Ideal.radical_isRadical (⊥ : Ideal (DLoc prm)))
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ (fun h ↦ bot_ne_top (Ideal.radical_eq_top.mp h))] at hj
  have hX : algebraMap (Polynomial (R_210.K prm)) (DLoc prm) X
      ∈ IsLocalRing.maximalIdeal (DLoc prm) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (DLoc prm) (tIdeal prm) X).mpr (by simp)
  rw [hj] at hX
  obtain ⟨n, hn⟩ := hX
  rw [← map_pow, Ideal.mem_bot, ← map_zero (algebraMap (Polynomial (R_210.K prm)) (DLoc prm))]
    at hn
  have := IsLocalization.injective (DLoc prm) (Ideal.primeCompl_le_nonZeroDivisors (tIdeal prm)) hn
  exact pow_ne_zero n X_ne_zero this

end R_210

/-- **`RING_000210` is not a Jacobson ring** (`PROP_000125`). -/
@[dart_ring_property]
theorem not_P_125_R_210 (prm : R_210.Param.{u}) : ¬ P_125 (R_210 prm) := by
  rintro ⟨_, h⟩
  exact R_210.not_isJacobsonRing_DLoc prm
    (isJacobsonRing_of_surjective ⟨R_210.jacMap prm, R_210.jacMap_surjective prm⟩)

end

section

universe u

/-! ### `RING_000210` is not catenary (`PROP_000131`)

`A` maps to `E = K'[B₀, B₁, …]_{(B)}` (`K' = T/𝔪` for a
maximal ideal `𝔪` of `T`) with `Bₖ` in the image, and the primes
`Q₀ ⊊ Q₁ ⊊ ⋯ ⊊ Q_N ⊊ P` pulled back from `ker τₖ ⊆ (B)` give chains of every length between the
fixed pair `(Q₀, P)` (`R_210`, `DartLean/Slop/Rings/R_210/Chains.lean`).  Catenarity bounds
such chains (`not_isCatenaryOrder_of_unbounded_chains`), as in `Slop/Rings/R_88/P_131.lean`. -/

namespace R_210

open R_210

variable (prm : R_210.Param.{u})

/-- **`Spec RING_000210` is not catenary.** -/
theorem not_isCatenaryOrder : ¬ IsCatenaryOrder (PrimeSpectrum (R_210 prm)) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R_210.T prm)
  let := Ideal.Quotient.field m
  set χ : Roitman.Stage (R_210.T prm) 0 →+* (R_210.T prm ⧸ m) := Ideal.Quotient.mk m
  set r : Roitman.Stage (R_210.T prm) 0 := Zelt prm
  have hr0 : r ≠ 0 := Zelt_ne_zero prm
  have hru : ¬ IsUnit r := Zelt_not_isUnit prm
  let q : ℕ → PrimeSpectrum (R_210 prm) := fun k ↦ ⟨Q χ r k, Q_isPrime χ r k⟩
  let p : PrimeSpectrum (R_210 prm) := ⟨P χ r, P_isPrime χ r⟩
  have hq : ∀ k, q k < q (k + 1) := fun k ↦ Q_lt_succ χ hr0 hru k
  have hp : ∀ k, q k < p := fun k ↦ Q_lt_P χ hr0 hru k
  refine not_isCatenaryOrder_of_unbounded_chains (p := q 0) (q := p) fun N ↦ ?_
  let t : LTSeries (PrimeSpectrum (R_210 prm)) :=
    { length := N + 1
      toFun := fun i ↦ if (i : ℕ) ≤ N then q i else p
      step := fun i ↦ by
        have hc : ((i.castSucc : Fin (N + 2)) : ℕ) = (i : ℕ) := rfl
        have hs : ((i.succ : Fin (N + 2)) : ℕ) = (i : ℕ) + 1 := rfl
        have hle : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.isLt
        simp only [hc, hs, hle, ite_true]
        by_cases h : (i : ℕ) + 1 ≤ N
        · simpa [h] using hq (i : ℕ)
        · simpa [h] using hp (i : ℕ) }
  refine ⟨t, ?_, ?_, Nat.le_succ N⟩
  · change (if ((0 : Fin (N + 2)) : ℕ) ≤ N then q ((0 : Fin (N + 2)) : ℕ) else p) = q 0
    simp
  · change (if ((Fin.last (N + 1) : Fin (N + 2)) : ℕ) ≤ N then
      q ((Fin.last (N + 1) : Fin (N + 2)) : ℕ) else p) = p
    simp

end R_210

/-- **`RING_000210` is not catenary** (`PROP_000131`). -/
@[dart_ring_property]
theorem not_P_131_R_210 (prm : R_210.Param.{u}) : ¬ P_131 (R_210 prm) := by
  rintro ⟨_, hcat⟩
  exact R_210.not_isCatenaryOrder prm hcat

end

section

universe u

/-! ### `RING_000210` is not J-0 (`PROP_000142`)

Every nonempty open set of `Spec A` contains a basic open `D(f)`, `f ≠ 0`,
and `f` comes from a stage `𝒜ⁿ(T)`.  The units of `𝒜ⁿ(T)` are the constants (Roitman Thm 3.3(2)
and `U(T) = K^*`), so `J(𝒜ⁿ(T)) = 0` and some maximal ideal `𝔪` of `𝒜ⁿ(T)` avoids `f`.  The chain
engine (`R_210`, `DartLean/Slop/Rings/R_210/Chains.lean`) with `χ : 𝒜ⁿ(T) → 𝒜ⁿ(T)/𝔪` gives a
prime `P ∈ D(f)` of `A` containing a strictly increasing chain of primes `Q₀ ⊊ Q₁ ⊊ ⋯`.  Their
extensions to `A_P` are still strictly increasing, so `A_P` is not Noetherian, hence not regular.

(DaRT's argument maps `A_P` onto the non-Noetherian `(κ[X_k, Y_k]/(X_k Y_k))_{(X, Y)}`, which
needs non-unit images of the `X_s`; the chain of primes uses only units.) -/

namespace R_210

open R_210

variable (prm : R_210.Param.{u})

/-- **Units of every stage `𝒜ⁿ(T)` are constants.** -/
theorem exists_const_of_isUnit_stage {n : ℕ} {v : Roitman.Stage (R_210.T prm) n} (hv : IsUnit v) :
    ∃ c : R_210.K prm,
      v = Roitman.stageMap (R_210.T prm) 0 n (Nat.zero_le n) (constHom prm c) := by
  obtain ⟨w, hw, rfl⟩ := Roitman.exists_stageMap_of_isUnit (R_210.T prm) (Nat.zero_le n) hv
  obtain ⟨c, rfl⟩ := exists_const_of_isUnit_T prm hw
  exact ⟨c, rfl⟩

/-- **`J(𝒜ⁿ(T)) = 0`**: a nonzero element of a stage avoids some maximal ideal. -/
theorem exists_isMaximal_notMem_stage {n : ℕ} {f : Roitman.Stage (R_210.T prm) n} (hf : f ≠ 0) :
    ∃ m : Ideal (Roitman.Stage (R_210.T prm) n), m.IsMaximal ∧ f ∉ m := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hJ : f ∈ Ring.jacobson (Roitman.Stage (R_210.T prm) n) :=
    by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      exact Ideal.mem_sInf.mpr fun J hJ ↦ hcon J hJ
  set ι : R_210.K prm →+* Roitman.Stage (R_210.T prm) n :=
    (Roitman.stageMap (R_210.T prm) 0 n (Nat.zero_le n)).comp (constHom prm) with hι
  obtain ⟨c, hc⟩ := exists_const_of_isUnit_stage prm (Ring.mem_jacobson_iff.mp hJ 1)
  have hfc : f = ι (c - 1) := by
    rw [map_sub, map_one]
    change f = Roitman.stageMap (R_210.T prm) 0 n (Nat.zero_le n) (constHom prm c) - 1
    rw [← hc]
    ring
  by_cases hd : c - 1 = 0
  · exact hf (by rw [hfc, hd, map_zero])
  · have hu := Ring.mem_jacobson_iff.mp hJ (ι (-(c - 1)⁻¹))
    rw [hfc, ← map_mul, ← map_one ι, ← map_add, mul_neg, mul_inv_cancel₀ hd,
      neg_add_cancel, map_zero] at hu
    exact not_isUnit_zero hu

/-- **Every nonzero `f ∈ A` avoids a prime `P` with `A_P` not Noetherian.** -/
theorem exists_notMem_not_isNoetherianRing {f : R_210 prm} (hf : f ≠ 0) :
    ∃ (P : Ideal (R_210 prm)) (_ : P.IsPrime), f ∉ P ∧
      ¬ IsNoetherianRing (Localization.AtPrime P) := by
  obtain ⟨n, f₀, rfl⟩ := Roitman.exists_of (R_210.T prm) f
  have hf₀ : f₀ ≠ 0 := by rintro rfl; exact hf (map_zero _)
  obtain ⟨m, hm, hfm⟩ := exists_isMaximal_notMem_stage prm hf₀
  let := Ideal.Quotient.field m
  set χ : Roitman.Stage (R_210.T prm) n →+* (Roitman.Stage (R_210.T prm) n ⧸ m) :=
    Ideal.Quotient.mk m
  set r : Roitman.Stage (R_210.T prm) n :=
    Roitman.stageMap (R_210.T prm) 0 n (Nat.zero_le n) (Zelt prm)
  have hr0 : r ≠ 0 := fun h ↦ Zelt_ne_zero prm
    (Roitman.stageMap_injective (R_210.T prm) 0 n (Nat.zero_le n) (h.trans (map_zero _).symm))
  have hru : ¬ IsUnit r := fun h ↦
    Zelt_not_isUnit prm ((Roitman.isUnit_stageMap_iff (R_210.T prm) (Nat.zero_le n) (Zelt prm)).mp h)
  refine ⟨P χ r, P_isPrime χ r, ofStage_notMem_P χ r ?_, fun hN ↦ ?_⟩
  · rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  let I : ℕ → Ideal (Localization.AtPrime (P χ r)) :=
    fun k ↦ (Q χ r k).map (algebraMap (R_210 prm) (Localization.AtPrime (P χ r)))
  have hunder : ∀ k, (I k).under (R_210 prm) = Q χ r k := fun k ↦
    IsLocalization.under_map_of_isPrime_disjoint (P χ r).primeCompl _ (Q_isPrime χ r k)
      (Set.disjoint_left.mpr fun _ hx hxQ ↦ hx (Q_le_P χ r k hxQ))
  refine not_strictMono_of_wellFoundedGT I (strictMono_nat_of_lt_succ fun k ↦
    lt_of_le_of_ne (Ideal.map_mono (Q_le_succ χ r k)) fun h ↦ (Q_lt_succ χ hr0 hru k).ne ?_)
  rw [← hunder k, ← hunder (k + 1), h]

end R_210

/-- **`RING_000210` is not J-0** (`PROP_000142`): no nonempty open subset of `Spec A` is
contained in the regular locus. -/
@[dart_ring_property]
theorem not_P_142_R_210 (prm : R_210.Param.{u}) : ¬ P_142 (R_210 prm) := by
  rintro ⟨_, U, hUo, ⟨p, hpU⟩, hUreg⟩
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU hUo
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hpf (Submodule.zero_mem _)
  obtain ⟨P, hP, hfP, hN⟩ := R_210.exists_notMem_not_isNoetherianRing prm hf0
  have hmem : (⟨P, hP⟩ : PrimeSpectrum (R_210 prm)) ∈ PrimeSpectrum.basicOpen f := hfP
  have hreg : IsRegularLocalRing (Localization.AtPrime P) := hUreg (hfU hmem)
  exact hN inferInstance

end

section

universe u

/-! ### `RING_000210` is not an `h`-local domain (`PROP_000166`)

`π₀ : A → K[t]` (`R_210.pi0`, `X ↦ 0`, `Z ↦ t`) is surjective, so its kernel `P` is a prime of
`A`; it is nonzero since it contains `X`.  `P` lies in the two maximal ideals
`ker (A → K[t] → K, t ↦ 0)` and `ker (A → K[t] → K, t ↦ 1)`, which differ at `Z`.  (DaRT's
argument uses infinitely many maximal ideals over `XA`; the second `h`-local clause needs only
two.) -/

/-- **`RING_000210` is not an `h`-local domain** (`PROP_000166`). -/
@[dart_ring_property]
theorem not_P_166_R_210 (prm : R_210.Param.{u}) : ¬ P_166 (R_210 prm) := by
  rintro ⟨_hc, _hd, hh⟩
  set π := R_210.pi0 prm
  have hP : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  have hX : R_210.ofT prm (R_210.Xelt prm) ∈ RingHom.ker π := by
    simp [π, RingHom.mem_ker]
  have hP0 : RingHom.ker π ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, map_eq_zero_iff _ (R_210.ofT_injective prm)] at hX
    exact R_210.Xelt_ne_zero prm hX
  let ev : R_210.K prm → (R_210 prm →+* R_210.K prm) := fun c ↦ (Polynomial.evalRingHom c).comp π
  have hsurj : ∀ c, Function.Surjective (ev c) := fun c y ↦ by
    obtain ⟨a, ha⟩ := R_210.pi0_surjective prm (Polynomial.C y)
    exact ⟨a, by simp [ev, π, ha]⟩
  have hmax : ∀ c, (RingHom.ker (ev c)).IsMaximal := fun c ↦
    RingHom.ker_isMaximal_of_surjective _ (hsurj c)
  have hle : ∀ c, RingHom.ker π ≤ RingHom.ker (ev c) := fun c x hx ↦ by
    rw [RingHom.mem_ker] at hx ⊢
    simp [ev, hx]
  obtain ⟨M, -, huniq⟩ := hh.2 _ hP hP0
  have e0 := huniq _ ⟨hmax 0, hle 0⟩
  have e1 := huniq _ ⟨hmax 1, hle 1⟩
  have hZ : R_210.ofT prm (R_210.Zelt prm) ∈ RingHom.ker (ev 0) := by
    simp [ev, π, RingHom.mem_ker]
  rw [e0, ← e1, RingHom.mem_ker] at hZ
  simp [ev, π] at hZ

end

end DartLean
