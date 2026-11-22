module

public import DartLean.Slop.Rings.R_211.Def
public import DartLean.Slop.RingProperties.P_124.Def
public import DartLean.Slop.Rings.R_210.Properties
public import DartLean.Slop.Excellence.PolynomialN2Descent
public import DartLean.Slop.Rings.R_210.P_138
public import DartLean.Slop.Rings.R_167.Properties
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.Rings.R_198.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Rings.R_210.P_87

@[expose] public section

/-! # `R_211`: ring-property facts

Proofs of `P_m` facts about `R_211` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_211 (prm : R_211.Param) : P_1 (R_211 prm) := by
  dsimp [P_1, R_211]
  infer_instance

end

section

/-- `RING_000211` (`R_210[t]`, a polynomial ring over a domain) is semiprimitive
(`PROP_000006`): if `f ∈ J` then `1 + xf` is a unit, hence constant, so `f = 0`. -/
@[dart_ring_property]
theorem P_6_R_211 (prm : R_211.Param) : P_6 (R_211 prm) :=
  jacobson_polynomial_eq_bot (R_210 prm)

end

section

@[dart_ring_property]
theorem P_8_R_211 (prm : R_211.Param) : P_8 (R_211 prm) := by
  dsimp [P_8, R_211]
  infer_instance

end

section

/-! ### `RING_000211 = R_210[t]` does not have stable range one (`PROP_000027`)

No polynomial ring over a domain has stable range one (`PolyNeg.not_stableRangeOne`):
`t·t + (1 − t²) = 1`, but `t + y(1 − t²)` is never a constant. -/

/-- **`RING_000211` does not have stable range one** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_211 (prm : R_211.Param.{u}) : ¬ P_27 (R_211 prm) :=
  fun h => PolyNeg.not_stableRangeOne (D := R_210 prm) h

end

section

universe u

/-! ### `RING_000211 = R_210[t]` is not coherent (`PROP_000087`)

If `A[t]` (`A = R_210`) were coherent, the syzygy module of `(X, Y)` in `A[t]²` would be finitely
generated (the ideal `(X, Y)` is finitely presented).  Taking constant coefficients is a
retraction `A[t] → A` of `C : A → A[t]` compatible with the syzygy maps, so it carries a finite
generating set of the `A[t]`-syzygies onto one of the `A`-syzygies (`C` sends `A`-syzygies to
`A[t]`-syzygies, and applying `t ↦ 0` recovers them).  But the `A`-syzygies of `(X, Y)` are not
finitely generated (`R_210.not_fg_ker_synL`). -/

namespace R_211

open Polynomial

variable (prm : R_210.Param.{u})

/-- `(a, b) ↦ aX + bY` over `A[t]`. -/
noncomputable def synL : (Fin 2 → (R_210 prm)[X]) →ₗ[(R_210 prm)[X]] (R_210 prm)[X] :=
  Fintype.linearCombination (R_210 prm)[X] ![C (R_210.xA prm), C (R_210.yA prm)]

theorem synL_apply (w : Fin 2 → (R_210 prm)[X]) :
    synL prm w = w 0 * C (R_210.xA prm) + w 1 * C (R_210.yA prm) := by
  simp [synL, Fintype.linearCombination_apply, Fin.sum_univ_two]

/-- Constant coefficients, componentwise. -/
noncomputable def ev0 (w : Fin 2 → (R_210 prm)[X]) : Fin 2 → R_210 prm := fun i ↦ (w i).coeff 0

theorem synL_ev0 (w : Fin 2 → (R_210 prm)[X]) :
    R_210.synL prm (ev0 prm w) = (synL prm w).coeff 0 := by
  rw [R_210.synL_apply, synL_apply, coeff_add, mul_coeff_zero, mul_coeff_zero, coeff_C_zero,
    coeff_C_zero]
  rfl

/-- **The `A[t]`-syzygies of `(X, Y)` are not finitely generated.** -/
theorem not_fg_ker_synL : ¬ (LinearMap.ker (synL prm)).FG := by
  rintro ⟨S, hS⟩
  classical
  refine R_210.not_fg_ker_synL prm ⟨S.image (ev0 prm), le_antisymm ?_ ?_⟩
  · rw [Finset.coe_image, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ LinearMap.ker (synL prm) := hS ▸ Submodule.subset_span hs
    rw [LinearMap.mem_ker] at hs'
    change R_210.synL prm (ev0 prm s) = 0
    rw [synL_ev0, hs', coeff_zero]
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw' : (fun i ↦ C (w i) : Fin 2 → (R_210 prm)[X]) ∈ LinearMap.ker (synL prm) := by
      rw [LinearMap.mem_ker, synL_apply]
      change C (w 0) * C (R_210.xA prm) + C (w 1) * C (R_210.yA prm) = 0
      rw [← map_mul, ← map_mul, ← map_add, ← R_210.synL_apply, hw, map_zero]
    rw [← hS] at hw'
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hw'
    have hw0 : w = ∑ a ∈ S, (f a).coeff 0 • ev0 prm a := by
      funext i
      have := congrArg (fun v : Fin 2 → (R_210 prm)[X] ↦ (v i).coeff 0) hf
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finsetSum_coeff,
        mul_coeff_zero] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ev0]
      rw [coeff_C_zero] at this
      exact this.symm
    rw [hw0, Finset.coe_image]
    exact Submodule.sum_mem _ fun a ha ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

end R_211

/-- **`RING_000211` is not coherent** (`PROP_000087`). -/
@[dart_ring_property]
theorem not_P_87_left_R_211 (prm : R_211.Param.{u}) : ¬ P_87.left (R_211 prm) := by
  intro h
  replace h : P_87.left (Polynomial (R_210 prm)) := h
  set L := R_211.synL prm
  set K : Ideal (Polynomial (R_210 prm)) := LinearMap.range L with hK
  have hKfg : K.FG := by
    rw [hK, LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  have := h K hKfg
  refine R_211.not_fg_ker_synL prm ?_
  simpa [LinearMap.ker_rangeRestrict] using
    Module.FinitePresentation.fg_ker L.rangeRestrict L.surjective_rangeRestrict

end

section

/-! ### `RING_000211 = R_210[t]` is **not** an atomic domain (`PROP_000124`)

DaRT records `has_on_left = false` with citation `CITE_000694` = M. Roitman, *Polynomial
extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993), 187–199, **Example 5.1**
(pp. 196–197): *"By Theorem 3.3(7), `A` is not a weak GCD domain; so `A[X]` is not atomic."*

The three links of the chain, all proved in this repository:

1. `Roitman.isWeakGCD_of_polynomial_atomic` (Proposition 1.1 (2) ⇒ (1), p. 188): if `A[t]` is
   atomic then any two nonzero elements of `A` have a maximal common divisor — apply the
   irreducible factorization of the degree-one polynomial `a + b·t`.
2. `Roitman.exists_isMCD_of_atomicClosure` (Theorem 3.3(6)–(7), p. 194): an MCD in
   `A = 𝒜^∞(T)` of two elements of `T` descends to an MCD in `T`.
3. `R_210.no_isMCD_X_Y` (Example 5.1, p. 197): `X` and `Y` have no MCD in
   `T = K[Z, {X/Zⁿ, Y/Zⁿ}]`, because the common divisors are exactly the `c · Zⁱ` and `Z` is not
   a unit of `T`.
-/

@[dart_ring_property]
theorem not_P_124_R_211 (prm : R_211.Param.{u}) : ¬ P_124 (R_211 prm) := by
  rintro ⟨_hc, _hd, hatomic⟩
  have hwgcd : Roitman.IsWeakGCD (R_210 prm) :=
    Roitman.isWeakGCD_of_polynomial_atomic (A := R_210 prm) hatomic
  have hX0 : R_210.ofT prm (R_210.Xelt prm) ≠ 0 := fun h ↦
    R_210.Xelt_ne_zero prm (R_210.ofT_injective prm (by rw [h, map_zero]))
  have hY0 : R_210.ofT prm (R_210.Yelt prm) ≠ 0 := fun h ↦
    R_210.Yelt_ne_zero prm (R_210.ofT_injective prm (by rw [h, map_zero]))
  obtain ⟨m, hm⟩ := hwgcd _ _ hX0 hY0
  obtain ⟨n, hn⟩ := Roitman.exists_isMCD_of_atomicClosure (R_210.T prm)
    (R_210.Xelt_ne_zero prm) (R_210.Yelt_ne_zero prm) hm
  exact R_210.no_isMCD_X_Y prm ⟨n, hn⟩

end

section

universe u

/-! ### `RING_000211 = R_210[t]` is not a Jacobson ring (`PROP_000125`)

`R_210[t]` maps onto `R_210` (`t ↦ 0`), which maps onto the local domain `K[t]_(t)`
(`R_210.jacMap`).  Jacobson passes to quotients, and
`K[t]_(t)` is not Jacobson (`R_210.not_isJacobsonRing_DLoc`). -/

/-- **`RING_000211` is not a Jacobson ring** (`PROP_000125`). -/
@[dart_ring_property]
theorem not_P_125_R_211 (prm : R_211.Param.{u}) : ¬ P_125 (R_211 prm) := by
  rintro ⟨_, h⟩
  have h' : IsJacobsonRing (R_211 prm) := h
  refine R_210.not_isJacobsonRing_DLoc prm (isJacobsonRing_of_surjective (H := h')
    ⟨(R_210.jacMap prm).comp (Polynomial.constantCoeff : R_211 prm →+* R_210 prm), ?_⟩)
  exact (R_210.jacMap_surjective prm).comp fun a ↦ ⟨Polynomial.C a, Polynomial.coeff_C_zero⟩

end

section

/-! ### `RING_000211 = R_210[t]` is not a Schreier domain (`PROP_000126`)

If `R_210[t]` were Schreier, `R_210` would be primal (a factorization of a nonzero constant has
constant factors, `PolyNeg.primal_of_polynomial`), hence Schreier (it is integrally closed,
`P_127_R_210`).  An atomic Schreier domain is a UFD (`T_341`, Cohn), hence a GCD domain (`T_321`),
but `R_210` is not a GCD domain (`not_P_123_R_210`). -/

/-- **`RING_000211` is not a Schreier domain** (`PROP_000126`). -/
@[dart_ring_property]
theorem not_P_126_R_211 (prm : R_211.Param.{u}) : ¬ P_126 (R_211 prm) := by
  rintro ⟨_hc, -, hprimal⟩
  have h126 : P_126 (R_210 prm) := by
    obtain ⟨hc, h127⟩ := P_127_R_210 prm
    exact ⟨hc, ⟨hc, h127⟩, PolyNeg.primal_of_polynomial (D := R_210 prm) hprimal⟩
  have h114 := ((T_341 (R := R_210 prm)).mpr ⟨h126, P_124_R_210 prm, P_1_R_210 prm⟩)
  exact not_P_123_R_210 prm ((T_321 (R := R_210 prm)).mp h114).2.1

end

section

universe u

/-! ### `RING_000211 = R_210[t]` is not catenary (`PROP_000131`)

`R_210[t]` maps onto `R_210` (`t ↦ 0`), and the chains `Q₀ ⊊ Q₁ ⊊ ⋯ ⊊ Q_N ⊊ P` of primes of
`R_210` between a fixed pair (`R_210`, as in `not_P_131_R_210`) pull back to chains of the
same lengths in `R_210[t]` (comap along a surjection is strictly monotone). -/

namespace R_211

open R_210

variable (prm : R_210.Param.{u})

/-- **`Spec RING_000211` is not catenary.** -/
theorem not_isCatenaryOrder : ¬ IsCatenaryOrder (PrimeSpectrum (R_211 prm)) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R_210.T prm)
  let := Ideal.Quotient.field m
  set χ : Roitman.Stage (R_210.T prm) 0 →+* (R_210.T prm ⧸ m) := Ideal.Quotient.mk m
  set r : Roitman.Stage (R_210.T prm) 0 := R_210.Zelt prm
  have hr0 : r ≠ 0 := R_210.Zelt_ne_zero prm
  have hru : ¬ IsUnit r := R_210.Zelt_not_isUnit prm
  set π : R_211 prm →+* R_210 prm := Polynomial.constantCoeff
  have hπ : Function.Surjective π := fun a ↦ ⟨Polynomial.C a, Polynomial.coeff_C_zero⟩
  have hc : StrictMono (PrimeSpectrum.comap π) := by
    intro a b hab
    exact lt_of_le_of_ne (show (⟨_, _⟩ : PrimeSpectrum (R_211 prm)) ≤ ⟨_, _⟩ from
      Ideal.comap_mono (f := π) hab.le)
      fun h ↦ hab.ne (PrimeSpectrum.comap_injective_of_surjective π hπ h)
  let q : ℕ → PrimeSpectrum (R_211 prm) :=
    fun k ↦ PrimeSpectrum.comap π ⟨Q χ r k, Q_isPrime χ r k⟩
  let p : PrimeSpectrum (R_211 prm) := PrimeSpectrum.comap π ⟨P χ r, P_isPrime χ r⟩
  have hq : ∀ k, q k < q (k + 1) := fun k ↦ hc (Q_lt_succ χ hr0 hru k)
  have hp : ∀ k, q k < p := fun k ↦ hc (Q_lt_P χ hr0 hru k)
  refine not_isCatenaryOrder_of_unbounded_chains (p := q 0) (q := p) fun N ↦ ?_
  let t : LTSeries (PrimeSpectrum (R_211 prm)) :=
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

end R_211

/-- **`RING_000211` is not catenary** (`PROP_000131`). -/
@[dart_ring_property]
theorem not_P_131_R_211 (prm : R_211.Param.{u}) : ¬ P_131 (R_211 prm) := by
  rintro ⟨_, hcat⟩
  exact R_211.not_isCatenaryOrder prm hcat

end

section

universe u

/-! ### `RING_000211 = R_210[t]` is not N-2 (`PROP_000138`)

N-2 descends from `A[t]` to `A` (`PolyN2Descent.finite_integralClosure_of_polynomial`: for a
finite extension `L / Frac A`, the integral closure of `A[t]` in `Frac L[t]` is generated by
polynomials whose constant terms generate the integral closure of `A` in `L`), and
`A = R_210` is not N-2 (`not_P_138_R_210`). -/

/-- **`RING_000211` is not N-2** (`PROP_000138`). -/
@[dart_ring_property]
theorem not_P_138_R_211 (prm : R_211.Param.{u}) : ¬ P_138 (R_211 prm) := by
  rintro ⟨_, _, hN2⟩
  refine not_P_138_R_210 prm ⟨inferInstance, inferInstance, ?_⟩
  intro L _ _ _ _ hfin
  exact PolyN2Descent.finite_integralClosure_of_polynomial (A := R_210 prm) hN2 L hfin

end

section

universe u

/-! ### `RING_000211 = R_210[t]` is not J-0 (`PROP_000142`)

A nonempty open set of `Spec A[t]` (`A = R_210`) contains a basic open
`D(F)`, `F ≠ 0`; pick a nonzero coefficient `f` of `F`.  As in `not_P_142_R_210`, the chain engine
`R_210` gives a prime `P` of `A` with `f ∉ P` containing a strictly increasing chain of
primes `Q₀ ⊊ Q₁ ⊊ ⋯`.  Then `P[t]` is a prime of `A[t]` avoiding `F`, and it contains the strictly
increasing chain of primes `Qₖ[t]`, so `A[t]_{P[t]}` is not Noetherian
(`not_isNoetherianRing_atPrime_of_strictMono`), hence not regular. -/

namespace R_211

open R_210 Polynomial

variable (prm : R_210.Param.{u})

/-- **Every nonzero `f ∈ A` avoids a prime containing a strictly increasing chain of primes.** -/
theorem exists_chain {f : R_210 prm} (hf : f ≠ 0) :
    ∃ (P : Ideal (R_210 prm)) (_ : P.IsPrime) (Q : ℕ → Ideal (R_210 prm)), f ∉ P ∧
      (∀ k, (Q k).IsPrime) ∧ (∀ k, Q k ≤ P) ∧ StrictMono Q := by
  obtain ⟨n, f₀, rfl⟩ := Roitman.exists_of (R_210.T prm) f
  have hf₀ : f₀ ≠ 0 := by rintro rfl; exact hf (map_zero _)
  obtain ⟨m, hm, hfm⟩ := R_210.exists_isMaximal_notMem_stage prm hf₀
  let := Ideal.Quotient.field m
  set χ : Roitman.Stage (R_210.T prm) n →+* (Roitman.Stage (R_210.T prm) n ⧸ m) :=
    Ideal.Quotient.mk m
  set r : Roitman.Stage (R_210.T prm) n :=
    Roitman.stageMap (R_210.T prm) 0 n (Nat.zero_le n) (R_210.Zelt prm)
  have hr0 : r ≠ 0 := fun h ↦ R_210.Zelt_ne_zero prm
    (Roitman.stageMap_injective (R_210.T prm) 0 n (Nat.zero_le n) (h.trans (map_zero _).symm))
  have hru : ¬ IsUnit r := fun h ↦ R_210.Zelt_not_isUnit prm
    ((Roitman.isUnit_stageMap_iff (R_210.T prm) (Nat.zero_le n) (R_210.Zelt prm)).mp h)
  refine ⟨P χ r, P_isPrime χ r, Q χ r, ofStage_notMem_P χ r ?_, Q_isPrime χ r, Q_le_P χ r,
    strictMono_nat_of_lt_succ (Q_lt_succ χ hr0 hru)⟩
  rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]

/-- `I ↦ I[t]` is strictly monotone. -/
theorem map_C_strictMono {I J : Ideal (R_210 prm)} (h : I < J) :
    I.map (C : R_210 prm →+* R_211 prm) < J.map (C : R_210 prm →+* R_211 prm) := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun he ↦ ?_
  obtain ⟨a, haJ, haI⟩ := IsConcreteLE.exists_of_lt h
  have hC : (C a : R_211 prm) ∈ J.map (C : R_210 prm →+* R_211 prm) :=
    Ideal.mem_map_of_mem _ haJ
  rw [← he] at hC
  have := (Ideal.mem_map_C_iff.mp hC) 0
  rw [coeff_C_zero] at this
  exact haI this

end R_211

/-- **`RING_000211` is not J-0** (`PROP_000142`). -/
@[dart_ring_property]
theorem not_P_142_R_211 (prm : R_211.Param.{u}) : ¬ P_142 (R_211 prm) := by
  rintro ⟨_, U, hUo, ⟨p, hpU⟩, hUreg⟩
  obtain ⟨_, ⟨F, rfl⟩, hpF, hFU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU hUo
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hpF (Submodule.zero_mem _)
  obtain ⟨j, hj⟩ : ∃ j, (F : Polynomial (R_210 prm)).coeff j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF0 (AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦ by rw [hcon j]; rfl)
  obtain ⟨P, hP, Q, hjP, hQ, hQP, hmono⟩ := R_211.exists_chain prm hj
  set P' : Ideal (R_211 prm) := P.map (Polynomial.C : R_210 prm →+* R_211 prm)
  have hP' : P'.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hFP : F ∉ P' := fun h ↦ hjP (Ideal.mem_map_C_iff.mp h j)
  have hmem : (⟨P', hP'⟩ : PrimeSpectrum (R_211 prm)) ∈ PrimeSpectrum.basicOpen F := hFP
  have hreg : IsRegularLocalRing (Localization.AtPrime P') := hUreg (hFU hmem)
  exact not_isNoetherianRing_atPrime_of_strictMono P'
    (fun k ↦ (Q k).map (Polynomial.C : R_210 prm →+* R_211 prm))
    (fun k ↦ have := hQ k; Ideal.isPrime_map_C_of_isPrime) (fun k ↦ Ideal.map_mono (hQP k))
    (fun _ _ h ↦ R_211.map_C_strictMono prm (hmono h)) inferInstance

end

section

/-! ### `RING_000211 = R_210[t]` is not an `h`-local domain (`PROP_000166`)

`R_210` is not a field: in a field any two nonzero elements have the maximal common divisor `1`,
while `X, Y` have no maximal common divisor in `R_210` (Roitman, Example 5.1, as in
`not_P_124_R_211`).  So `R_210` has a nonzero maximal ideal `m`, and the nonzero prime `m[t]`
lies in the two maximal ideals `(m, t)` and `(m, t − 1)` (`PolyNeg.not_isHLocal`). -/

/-- `R_210` is not a field. -/
theorem R_210.not_isField (prm : R_210.Param.{u}) : ¬ IsField (R_210 prm) := by
  intro hF
  have hwgcd : Roitman.IsWeakGCD (R_210 prm) := by
    intro a b ha hb
    refine ⟨1, one_ne_zero, one_dvd a, one_dvd b, fun t ht _ _ _ => ?_⟩
    obtain ⟨t', ht'⟩ := hF.mul_inv_cancel ht
    exact (associated_one_iff_isUnit.mpr (IsUnit.of_mul_eq_one t' ht')).symm
  have hX0 : R_210.ofT prm (R_210.Xelt prm) ≠ 0 := fun h ↦
    R_210.Xelt_ne_zero prm (R_210.ofT_injective prm (by rw [h, map_zero]))
  have hY0 : R_210.ofT prm (R_210.Yelt prm) ≠ 0 := fun h ↦
    R_210.Yelt_ne_zero prm (R_210.ofT_injective prm (by rw [h, map_zero]))
  obtain ⟨m, hm⟩ := hwgcd _ _ hX0 hY0
  obtain ⟨n, hn⟩ := Roitman.exists_isMCD_of_atomicClosure (R_210.T prm)
    (R_210.Xelt_ne_zero prm) (R_210.Yelt_ne_zero prm) hm
  exact R_210.no_isMCD_X_Y prm ⟨n, hn⟩

/-- **`RING_000211` is not an `h`-local domain** (`PROP_000166`). -/
@[dart_ring_property]
theorem not_P_166_R_211 (prm : R_211.Param.{u}) : ¬ P_166 (R_211 prm) := by
  rintro ⟨_hc, _hd, hh⟩
  exact PolyNeg.not_isHLocal (D := R_210 prm) (R_210.not_isField prm) hh

end

end DartLean
