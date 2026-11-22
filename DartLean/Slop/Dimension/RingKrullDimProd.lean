module

public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

namespace DartLean

/-! # The Krull dimension of a product of two commutative rings

`ringKrullDim (R × S) = max (ringKrullDim R) (ringKrullDim S)`.

Mathlib knows that `Spec (R × S)` is *homeomorphic* to `Spec R ⊔ Spec S`
(`PrimeSpectrum.primeSpectrumProdHomeo`) but records nothing about the dimension.  The proof here
avoids the homeomorphism entirely and works with heights:

* `Ideal.ideal_prod_prime` splits the primes of `R × S` into the two families `p × S` and
  `R × q`;
* the two families are **mutually incomparable** (`prod p ⊤ ≤ prod ⊤ q` would force `q = ⊤`), so
  everything below a prime of the first family is again in the first family;
* hence `specL : Spec R → Spec (R × S)`, `p ↦ p × S`, satisfies the hypothesis of
  `Order.height_eq_of_strictMono` and preserves heights exactly, and
  `Order.krullDim_eq_iSup_height` finishes the `≤` direction.

The `≥` direction is just `ringKrullDim_le_of_surjective` applied to the two projections.
-/

namespace KrullProd

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `Ideal.prod` is an order embedding in each argument jointly. -/
theorem prod_le_prod_iff {I I' : Ideal R} {J J' : Ideal S} :
    Ideal.prod I J ≤ Ideal.prod I' J' ↔ I ≤ I' ∧ J ≤ J' := by
  refine ⟨fun h => ⟨fun x hx => ?_, fun y hy => ?_⟩, fun h => Ideal.prod_mono h.1 h.2⟩
  · have hmem : ((x, 0) : R × S) ∈ Ideal.prod I J := (Ideal.mem_prod I J).mpr ⟨hx, J.zero_mem⟩
    exact ((Ideal.mem_prod I' J').mp (h hmem)).1
  · have hmem : ((0, y) : R × S) ∈ Ideal.prod I J := (Ideal.mem_prod I J).mpr ⟨I.zero_mem, hy⟩
    exact ((Ideal.mem_prod I' J').mp (h hmem)).2

/-- The prime `p × S` of `R × S`. -/
def specL (p : PrimeSpectrum R) : PrimeSpectrum (R × S) :=
  haveI := p.isPrime
  ⟨Ideal.prod p.asIdeal ⊤, Ideal.isPrime_ideal_prod_top⟩

/-- The prime `R × q` of `R × S`. -/
def specR (q : PrimeSpectrum S) : PrimeSpectrum (R × S) :=
  haveI := q.isPrime
  ⟨Ideal.prod ⊤ q.asIdeal, Ideal.isPrime_ideal_prod_top'⟩

@[simp] theorem specL_asIdeal (p : PrimeSpectrum R) :
    (specL (S := S) p).asIdeal = Ideal.prod p.asIdeal ⊤ := rfl

@[simp] theorem specR_asIdeal (q : PrimeSpectrum S) :
    (specR (R := R) q).asIdeal = Ideal.prod ⊤ q.asIdeal := rfl

theorem specL_le_specL {p p' : PrimeSpectrum R} :
    specL (S := S) p ≤ specL p' ↔ p ≤ p' := by
  rw [← PrimeSpectrum.asIdeal_le_asIdeal p p', ← PrimeSpectrum.asIdeal_le_asIdeal,
    specL_asIdeal, specL_asIdeal, prod_le_prod_iff]
  simp

theorem specR_le_specR {q q' : PrimeSpectrum S} :
    specR (R := R) q ≤ specR q' ↔ q ≤ q' := by
  rw [← PrimeSpectrum.asIdeal_le_asIdeal q q', ← PrimeSpectrum.asIdeal_le_asIdeal,
    specR_asIdeal, specR_asIdeal, prod_le_prod_iff]
  simp

theorem specL_lt_specL {p p' : PrimeSpectrum R} :
    specL (S := S) p < specL p' ↔ p < p' := by
  simp only [lt_iff_le_not_ge, specL_le_specL]

theorem specR_lt_specR {q q' : PrimeSpectrum S} :
    specR (R := R) q < specR q' ↔ q < q' := by
  simp only [lt_iff_le_not_ge, specR_le_specR]

theorem specL_strictMono : StrictMono (specL (R := R) (S := S)) :=
  fun _ _ h => specL_lt_specL.mpr h

theorem specR_strictMono : StrictMono (specR (R := R) (S := S)) :=
  fun _ _ h => specR_lt_specR.mpr h

/-- **Every prime of `R × S` lies in one of the two families.** -/
theorem specL_or_specR (P : PrimeSpectrum (R × S)) :
    (∃ p, specL p = P) ∨ (∃ q, specR q = P) := by
  rcases (Ideal.ideal_prod_prime P.asIdeal).mp P.isPrime with ⟨p, hp, hP⟩ | ⟨q, hq, hP⟩
  · exact Or.inl ⟨⟨p, hp⟩, PrimeSpectrum.ext hP.symm⟩
  · exact Or.inr ⟨⟨q, hq⟩, PrimeSpectrum.ext hP.symm⟩

/-- Nothing of the form `R × q` sits below a `p × S`. -/
theorem not_specR_le_specL (p : PrimeSpectrum R) (q : PrimeSpectrum S) :
    ¬ specR (R := R) q ≤ specL (S := S) p := by
  intro h
  rw [← PrimeSpectrum.asIdeal_le_asIdeal, specR_asIdeal, specL_asIdeal, prod_le_prod_iff] at h
  exact p.isPrime.ne_top (top_le_iff.mp h.1)

/-- Nothing of the form `p × S` sits below an `R × q`. -/
theorem not_specL_le_specR (p : PrimeSpectrum R) (q : PrimeSpectrum S) :
    ¬ specL (S := S) p ≤ specR (R := R) q := by
  intro h
  rw [← PrimeSpectrum.asIdeal_le_asIdeal, specL_asIdeal, specR_asIdeal, prod_le_prod_iff] at h
  exact q.isPrime.ne_top (top_le_iff.mp h.2)

theorem height_specL (p : PrimeSpectrum R) :
    Order.height p = Order.height (specL (S := S) p) := by
  refine Order.height_eq_of_strictMono _ specL_strictMono (fun a P hP => ?_) p
  rcases specL_or_specR P with ⟨p', rfl⟩ | ⟨q, rfl⟩
  · exact ⟨p', specL_lt_specL.mp hP, rfl⟩
  · exact absurd hP.le (not_specR_le_specL a q)

theorem height_specR (q : PrimeSpectrum S) :
    Order.height q = Order.height (specR (R := R) q) := by
  refine Order.height_eq_of_strictMono _ specR_strictMono (fun a P hP => ?_) q
  rcases specL_or_specR P with ⟨p, rfl⟩ | ⟨q', rfl⟩
  · exact absurd hP.le (not_specL_le_specR p a)
  · exact ⟨q', specR_lt_specR.mp hP, rfl⟩

end KrullProd

open KrullProd in
/-- **`ringKrullDim (R × S) = max (ringKrullDim R) (ringKrullDim S)`.**

DART's `DIM_000001` for any ring it presents as a product of two commutative rings (e.g.
`RING_000150`, the `10`-adics `ℤ₂ × ℤ₅`). -/
theorem ringKrullDim_prod (R S : Type*) [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S] :
    ringKrullDim (R × S) = max (ringKrullDim R) (ringKrullDim S) := by
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective (RingHom.fst R S) Prod.fst_surjective)
    (ringKrullDim_le_of_surjective (RingHom.snd R S) Prod.snd_surjective))
  rw [ringKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun P => ?_
  rcases specL_or_specR P with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rw [← height_specL p]
    exact le_trans (Order.height_le_krullDim p) (le_max_left _ _)
  · rw [← height_specR q]
    exact le_trans (Order.height_le_krullDim q) (le_max_right _ _)

end DartLean
