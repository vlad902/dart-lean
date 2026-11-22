module

public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

/-! # Semilocalization: the complement of a union of prime ideals

`Ideal.primeCompl` handles a single prime.  DaRT's "semilocalization at the intersection of the
complements of the `P_i`" (`RING_000100`) and its "localization at `R₀ \ (M ∪ Q)`"
(`RING_000212`) need the multiplicative set obtained from a *family* of primes, which is what
`iUnionPrimeCompl` provides: it is multiplicatively closed exactly because each `P i` is prime.
-/

variable {R : Type*} [CommSemiring R]

/-- The complement of the union of a family of prime ideals, as a submonoid. -/
def iUnionPrimeCompl {ι : Type*} (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) : Submonoid R where
  carrier := (⋃ i, (P i : Set R))ᶜ
  one_mem' := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun i h => (hP i).ne_top (Ideal.eq_top_iff_one _ |>.mpr h)
  mul_mem' := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, SetLike.mem_coe]
    intro a b ha hb i hmem
    exact ((hP i).mem_or_mem hmem).elim (ha i) (hb i)

@[simp]
theorem mem_iUnionPrimeCompl {ι : Type*} {P : ι → Ideal R} {hP : ∀ i, (P i).IsPrime} {x : R} :
    x ∈ iUnionPrimeCompl P hP ↔ ∀ i, x ∉ P i := by
  simp [iUnionPrimeCompl, Submonoid.mem_mk]

theorem coe_iUnionPrimeCompl {ι : Type*} (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) :
    (iUnionPrimeCompl P hP : Set R) = (⋃ i, (P i : Set R))ᶜ := rfl

theorem iUnionPrimeCompl_le_primeCompl {ι : Type*} (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (i : ι) : iUnionPrimeCompl P hP ≤ (P i).primeCompl := fun _ hx => by
  simpa using (mem_iUnionPrimeCompl.mp hx) i

/-- The complement of the union of **two** prime ideals, as a submonoid — DaRT's
`R₀ \ (M ∪ Q)` for `RING_000212`. -/
def pairPrimeCompl (P Q : Ideal R) (hP : P.IsPrime) (hQ : Q.IsPrime) : Submonoid R where
  carrier := ((P : Set R) ∪ (Q : Set R))ᶜ
  one_mem' := by
    simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, not_or]
    exact ⟨fun h => hP.ne_top (Ideal.eq_top_iff_one _ |>.mpr h),
      fun h => hQ.ne_top (Ideal.eq_top_iff_one _ |>.mpr h)⟩
  mul_mem' := by
    simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, not_or]
    rintro a b ⟨haP, haQ⟩ ⟨hbP, hbQ⟩
    exact ⟨fun h => (hP.mem_or_mem h).elim haP hbP, fun h => (hQ.mem_or_mem h).elim haQ hbQ⟩

@[simp]
theorem mem_pairPrimeCompl {P Q : Ideal R} {hP : P.IsPrime} {hQ : Q.IsPrime} {x : R} :
    x ∈ pairPrimeCompl P Q hP hQ ↔ x ∉ P ∧ x ∉ Q := by
  simp [pairPrimeCompl, Submonoid.mem_mk]

theorem coe_pairPrimeCompl (P Q : Ideal R) (hP : P.IsPrime) (hQ : Q.IsPrime) :
    (pairPrimeCompl P Q hP hQ : Set R) = ((P : Set R) ∪ (Q : Set R))ᶜ := rfl

theorem pairPrimeCompl_le_primeCompl_left (P Q : Ideal R) (hP : P.IsPrime) (hQ : Q.IsPrime) :
    pairPrimeCompl P Q hP hQ ≤ P.primeCompl := fun _ hx => (mem_pairPrimeCompl.mp hx).1

theorem pairPrimeCompl_le_primeCompl_right (P Q : Ideal R) (hP : P.IsPrime) (hQ : Q.IsPrime) :
    pairPrimeCompl P Q hP hQ ≤ Q.primeCompl := fun _ hx => (mem_pairPrimeCompl.mp hx).2

end DartLean
