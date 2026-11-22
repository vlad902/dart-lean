module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section

open Polynomial

namespace DartLean

namespace AlgebraicPadicInt

/-! # The ring of algebraic `p`-adic integers, `ℤ_[p] ∩ ℚ̄`

For a prime `p`, `algSubring p : Subring ℤ_[p]` is the set of elements of `ℤ_[p]` that are
algebraic over `ℤ` (equivalently, over `ℚ`).  This is the **Henselization of `ℤ_(p)`**: for a
DVR `A` with fraction field `K` and completion `Â`, one has `A^h = Â ∩ K^{sep}` (Nagata, *Local
Rings*, Ch. VII §44; Raynaud, *Anneaux Locaux Henséliens*, LNM 169; Stacks project
[tag 04GE](https://stacks.math.columbia.edu/tag/04GE) and the surrounding section), and for
`A = ℤ_(p)`, `K = ℚ` — a field of characteristic `0`, so algebraic = separable — this reads
`ℤ_(p)^h = ℤ_[p] ∩ ℚ̄`.

Everything here is proved for a general prime `p`; `RING_000160` (`DartLean/Slop/Rings/R_160/`)
is the case `p = 2`.

Main results:
* `isAlgebraic_int_iff` — `x : ℤ_[p]` is algebraic over `ℤ` iff `(x : ℚ_[p])` is algebraic over `ℚ`.
  This is the workhorse: it moves questions about the subring into the *field* `ℚ_[p]`, where
  algebraic elements are closed under inverses and quotients.
* `mem_of_mul_eq` — the carrier is closed under division inside `ℤ_[p]` (if `a = c * b` with
  `a, b` algebraic and `b ≠ 0`, then `c` is algebraic).  This is what makes it a *valuation* ring
  rather than merely a ring.
* `isUnit_iff` — a unit of `ℤ_[p]` lying in `algSubring p` is already a unit there.
* `instIsDiscreteValuationRing` — `algSubring p` is a DVR with uniformizer `p`.
* `instHenselianLocalRing` — `algSubring p` is Henselian local, by Hensel's lemma in `ℤ_[p]`
  (`hensels_lemma`) plus the observation that a root of a *monic* polynomial with algebraic
  coefficients is itself algebraic.
-/

variable {p : ℕ} [Fact p.Prime]

/-- `PadicInt p`'s own `IsDomain` instance is built from a `NoZeroDivisors` instance supplied by
its normed-field structure that isn't visible to unqualified instance search; registering it
directly is what lets subrings of `ℤ_[p]` pick up `IsDomain`. -/
instance noZeroDivisors_padicInt (p : ℕ) [Fact p.Prime] : NoZeroDivisors ℤ_[p] :=
  isCancelMulZero_iff_noZeroDivisors.mp inferInstance

/-- The inclusion `ℤ_[p] ↪ ℚ_[p]`, as a `ℤ`-algebra map. -/
noncomputable def coeAlgHom (p : ℕ) [Fact p.Prime] : ℤ_[p] →ₐ[ℤ] ℚ_[p] :=
  (PadicInt.Coe.ringHom (p := p)).toIntAlgHom

theorem coeAlgHom_injective : Function.Injective (coeAlgHom p) := fun _ _ h => Subtype.ext h

/-- **Being algebraic over `ℤ` inside `ℤ_[p]` is the same as being algebraic over `ℚ` inside
`ℚ_[p]`.**  Both directions are formal: `ℚ = Frac ℤ` (`IsFractionRing.isAlgebraic_iff`) and the
inclusion `ℤ_[p] ↪ ℚ_[p]` is an injective `ℤ`-algebra map (`isAlgebraic_algHom_iff`). -/
theorem isAlgebraic_int_iff (x : ℤ_[p]) : IsAlgebraic ℤ x ↔ IsAlgebraic ℚ ((x : ℚ_[p])) := by
  rw [← IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ_[p]]
  exact (isAlgebraic_algHom_iff (coeAlgHom p) coeAlgHom_injective).symm

/-- **The ring of algebraic `p`-adic integers** `ℤ_[p] ∩ ℚ̄`, i.e. the Henselization of `ℤ_(p)`.
It is a subring because the elements of any algebra over a domain that are algebraic over that
domain form a subalgebra (`Subalgebra.algebraicClosure`). -/
noncomputable def algSubring (p : ℕ) [Fact p.Prime] : Subring ℤ_[p] :=
  (Subalgebra.algebraicClosure ℤ ℤ_[p]).toSubring

@[simp]
theorem mem_algSubring_iff {x : ℤ_[p]} : x ∈ algSubring p ↔ IsAlgebraic ℤ x := Iff.rfl

/-- The inclusion `algSubring p ↪ ℤ_[p]`, as a `ℤ`-algebra map. -/
noncomputable def inclAlgHom (p : ℕ) [Fact p.Prime] : ↥(algSubring p) →ₐ[ℤ] ℤ_[p] :=
  ((algSubring p).subtype).toIntAlgHom

theorem inclAlgHom_injective : Function.Injective (inclAlgHom p) := fun _ _ h => Subtype.ext h

instance instIsAlgebraic : Algebra.IsAlgebraic ℤ ↥(algSubring p) :=
  ⟨fun x => (isAlgebraic_algHom_iff (inclAlgHom p) inclAlgHom_injective).mp x.property⟩

/-- **Closure under division**: if `a = c * b` inside `ℤ_[p]` with `a`, `b` algebraic and `b ≠ 0`,
then the quotient `c` is algebraic too.  Proved in the field `ℚ_[p]`, where `c = a / b` and
algebraic elements are closed under products and inverses. -/
theorem mem_of_mul_eq {a b c : ℤ_[p]} (ha : a ∈ algSubring p) (hb : b ∈ algSubring p)
    (hb0 : b ≠ 0) (h : a = c * b) : c ∈ algSubring p := by
  rw [mem_algSubring_iff, isAlgebraic_int_iff] at ha hb ⊢
  have hb0' : ((b : ℚ_[p])) ≠ 0 := by simpa using hb0
  have hc : ((c : ℚ_[p])) = (a : ℚ_[p]) / (b : ℚ_[p]) := by
    have hcast := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h
    push_cast at hcast
    field_simp
    exact hcast.symm
  rw [hc]
  exact ha.mul hb.inv

/-- A unit of `ℤ_[p]` that happens to be algebraic is already a unit of the ring of algebraic
`p`-adic integers: its inverse is algebraic by `mem_of_mul_eq`. -/
theorem isUnit_iff {x : ↥(algSubring p)} : IsUnit x ↔ IsUnit (x : ℤ_[p]) := by
  refine ⟨fun h => h.map (algSubring p).subtype, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h
  have hx0 : (x : ℤ_[p]) ≠ 0 := by
    rw [← hu]; exact u.ne_zero
  have hinv : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ∈ algSubring p := by
    refine mem_of_mul_eq (a := 1) (b := (x : ℤ_[p])) (c := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
      (one_mem _) x.property hx0 ?_
    rw [← hu]
    simp
  refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : ↥(algSubring p)) ?_
  apply Subtype.ext
  push_cast
  rw [← hu]
  simp

theorem coe_natCast_p : (((p : ℕ) : ↥(algSubring p)) : ℤ_[p]) = (p : ℤ_[p]) := by
  simp

theorem irreducible_p : Irreducible ((p : ℕ) : ↥(algSubring p)) := by
  constructor
  · rw [isUnit_iff, coe_natCast_p]
    exact PadicInt.irreducible_p.not_isUnit
  · intro a b hab
    have hab' : (p : ℤ_[p]) = (a : ℤ_[p]) * (b : ℤ_[p]) := by
      rw [← coe_natCast_p, hab]; push_cast; ring
    rcases PadicInt.irreducible_p.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (isUnit_iff.mpr h)
    · exact Or.inr (isUnit_iff.mpr h)

/-- **`ℤ_[p] ∩ ℚ̄` is a discrete valuation ring with uniformizer `p`.**  Every nonzero `x` is
`u · p ^ n` in `ℤ_[p]` (which is a DVR); the unit `u = x / p ^ n` is again algebraic by
`mem_of_mul_eq`, and is then a unit of the subring by `isUnit_iff`. -/
noncomputable instance instIsDiscreteValuationRing :
    IsDiscreteValuationRing ↥(algSubring p) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨((p : ℕ) : ↥(algSubring p)), irreducible_p, ?_⟩
  intro x hx
  have hx0 : (x : ℤ_[p]) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 (PadicInt.irreducible_p (p := p))
  have hpn0 : ((p : ℤ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (PadicInt.irreducible_p (p := p)).ne_zero
  have hpn : ((p : ℤ_[p]) ^ n) ∈ algSubring p := pow_mem (natCast_mem (algSubring p) p) n
  have humem : ((u : ℤ_[p])) ∈ algSubring p := mem_of_mul_eq x.property hpn hpn0 hu
  obtain ⟨v, hv⟩ : IsUnit (⟨(u : ℤ_[p]), humem⟩ : ↥(algSubring p)) := isUnit_iff.mpr u.isUnit
  refine ⟨n, v, ?_⟩
  apply Subtype.ext
  have hvc : ((v : ↥(algSubring p)) : ℤ_[p]) = (u : ℤ_[p]) := by rw [hv]
  push_cast
  rw [hvc, hu]
  ring

theorem mem_maximalIdeal_iff {x : ↥(algSubring p)} :
    x ∈ IsLocalRing.maximalIdeal ↥(algSubring p) ↔ ¬ IsUnit (x : ℤ_[p]) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff]

theorem aeval_coe (x : ↥(algSubring p)) (f : Polynomial ↥(algSubring p)) :
    Polynomial.aeval ((x : ℤ_[p])) f = ((f.eval x : ↥(algSubring p)) : ℤ_[p]) := by
  exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (R := ↥(algSubring p))
    (A := ℤ_[p]) x f

/-- **`ℤ_[p] ∩ ℚ̄` is Henselian local.**  Given a monic `f` over the subring with a simple root
`a₀` mod the maximal ideal, Hensel's lemma in `ℤ_[p]` (`hensels_lemma`, applied to `f` itself as a
polynomial over the subring) produces a root `z ∈ ℤ_[p]` with `‖z - a₀‖ < 1`; and `z` is
*algebraic* because it is integral over the subring (`f` is monic) and the subring is algebraic
over `ℤ`.  So `z` lies back in the subring.  This is the "Henselization is Henselian" half of
`RING_000160`'s `PROP_000150` cell, done without any Henselization machinery. -/
noncomputable instance instHenselianLocalRing : HenselianLocalRing ↥(algSubring p) where
  is_henselian f hf a₀ hmem hunit := by
    have hderiv : Polynomial.aeval ((a₀ : ℤ_[p])) (Polynomial.derivative f)
        = ((Polynomial.derivative f).eval a₀ : ↥(algSubring p)) := aeval_coe a₀ _
    have hdnorm : ‖Polynomial.aeval ((a₀ : ℤ_[p])) (Polynomial.derivative f)‖ = 1 := by
      rw [hderiv]
      exact PadicInt.isUnit_iff.mp (isUnit_iff.mp hunit)
    have hfval : Polynomial.aeval ((a₀ : ℤ_[p])) f = ((f.eval a₀ : ↥(algSubring p)) : ℤ_[p]) :=
      aeval_coe a₀ f
    have hfnorm : ‖Polynomial.aeval ((a₀ : ℤ_[p])) f‖ < 1 := by
      rw [hfval]
      refine lt_of_le_of_ne (PadicInt.norm_le_one _) ?_
      intro hone
      exact (mem_maximalIdeal_iff.mp hmem) (PadicInt.isUnit_iff.mpr hone)
    obtain ⟨z, hz, hzclose, -⟩ := hensels_lemma (F := f) (a := (a₀ : ℤ_[p])) (by
      rw [hdnorm]; simpa using hfnorm)
    have hzint : IsIntegral ↥(algSubring p) z := ⟨f, hf, by simpa [Polynomial.aeval_def] using hz⟩
    have hzalg : IsAlgebraic ℤ z :=
      (Algebra.IsAlgebraic.isAlgebraic_iff (R := ℤ) (S := ↥(algSubring p))).mpr hzint.isAlgebraic
    refine ⟨⟨z, hzalg⟩, ?_, ?_⟩
    · have : ((f.eval ⟨z, hzalg⟩ : ↥(algSubring p)) : ℤ_[p]) = 0 := by
        rw [← aeval_coe ⟨z, hzalg⟩ f]
        simpa using hz
      exact Subtype.ext this
    · rw [mem_maximalIdeal_iff]
      have hcoe : ((⟨z, hzalg⟩ - a₀ : ↥(algSubring p)) : ℤ_[p]) = z - (a₀ : ℤ_[p]) := rfl
      rw [hcoe]
      intro hu
      rw [PadicInt.isUnit_iff] at hu
      rw [hdnorm] at hzclose
      exact absurd hu (ne_of_lt hzclose)

end AlgebraicPadicInt

end DartLean
