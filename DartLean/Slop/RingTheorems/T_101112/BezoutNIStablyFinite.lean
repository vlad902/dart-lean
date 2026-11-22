module

public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingTheorems.T_42
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet

@[expose] public section

universe u v

namespace DartLean

/-! # Left Bezout ∧ NI ⟹ stably finite

Helpers for `T_101112` / `T_101113`.

* `BezoutNI.PairCond` — "`Ra + Rb = Rc`", elementwise; it holds in a left Bezout ring and passes
  along surjective ring homs.
* `BezoutNI.isStablyFiniteRing_of_domain` — a domain with `PairCond` is left Ore (if
  `Da ∩ Db = 0` then the Bezout coefficients force `α ν = 0` and `α μ = 1`, so `ν = 0`, and then
  `b = β μ a`), so it embeds in its classical left quotient division ring, hence is stably finite.
* `BezoutNI.isStablyFiniteRing_of_isReduced` — a reduced ring with `PairCond` is stably finite:
  minimal primes are completely prime with zero intersection, and each `R ⧸ P` is a domain with
  `PairCond`.
* `BezoutNI.isStablyFiniteRing` — NI ∧ `PairCond` ⟹ stably finite: the nil ideal `N` lies in `J`,
  `R ⧸ N` is reduced, and stable finiteness lifts modulo `N`.
-/

namespace BezoutNI

/-- Every two-generated left ideal is principal, elementwise: `μ a + ν b = c`, `a = α c`,
`b = β c`. -/
def PairCond (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, ∃ c μ ν α β : R, μ * a + ν * b = c ∧ α * c = a ∧ β * c = b

theorem pairCond_of_isBezout (R : Type*) [Ring R] [IsBezout R] : PairCond R := by
  intro a b
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({a, b} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem : ∀ x, x ∈ Ideal.span ({a, b} : Set R) ↔ ∃ t, t * c = x := fun x => by
    rw [hc]; exact Ideal.mem_span_singleton'
  obtain ⟨α, hα⟩ := (hmem a).mp (Ideal.subset_span (by simp))
  obtain ⟨β, hβ⟩ := (hmem b).mp (Ideal.subset_span (by simp))
  obtain ⟨μ, ν, hμν⟩ := Ideal.mem_span_pair.mp ((hmem c).mpr ⟨1, one_mul c⟩)
  exact ⟨c, μ, ν, α, β, hμν, hα, hβ⟩

theorem PairCond.of_surjective {R S : Type*} [Ring R] [Ring S] (h : PairCond R) (f : R →+* S)
    (hf : Function.Surjective f) : PairCond S := by
  intro a b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  obtain ⟨c, μ, ν, α, β, h1, h2, h3⟩ := h a b
  exact ⟨f c, f μ, f ν, f α, f β, by rw [← h1]; simp, by rw [← h2]; simp, by rw [← h3]; simp⟩

/-- **A domain with `PairCond` is stably finite** (it is left Ore, so it embeds in a division
ring). -/
theorem isStablyFiniteRing_of_domain {D : Type u} [Ring D] [NoZeroDivisors D] [Nontrivial D]
    (h : PairCond D) : IsStablyFiniteRing D := by
  have hore : ∀ (r : D) (s : nonZeroDivisors D), ∃ (r' : D) (s' : nonZeroDivisors D),
      (s' : D) * r = r' * s := by
    intro r s
    have hs0 : (s : D) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    by_cases hr : r = 0
    · exact ⟨0, 1, by simp [hr]⟩
    obtain ⟨c, μ, ν, α, β, h1, h2, h3⟩ := h r s
    have key : (α * μ - 1) * r = -(α * ν) * s := by
      have : r = α * μ * r + α * ν * s := by rw [mul_assoc, mul_assoc, ← mul_add, h1, h2]
      calc (α * μ - 1) * r = α * μ * r - r := by noncomm_ring
        _ = α * μ * r - (α * μ * r + α * ν * s) := by rw [← this]
        _ = -(α * ν) * s := by noncomm_ring
    by_cases hne : α * μ - 1 = 0
    · have hαμ : α * μ = 1 := sub_eq_zero.mp hne
      have hαν : α * ν * s = 0 := by
        have := key
        rw [hne, zero_mul, neg_mul, eq_comm, neg_eq_zero] at this
        exact this
      have hα0 : α ≠ 0 := by rintro rfl; simp at hαμ
      have hν : ν = 0 := by
        rcases mul_eq_zero.mp hαν with h' | h'
        · exact (mul_eq_zero.mp h').resolve_left hα0
        · exact absurd h' hs0
      have hsr : β * μ * r = s := by
        have : (s : D) = β * μ * r + β * ν * s := by rw [mul_assoc, mul_assoc, ← mul_add, h1, h3]
        rw [hν, mul_zero, zero_mul, add_zero] at this
        exact this.symm
      have hβμ : β * μ ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at hsr
        exact hs0 hsr.symm
      exact ⟨1, ⟨β * μ, mem_nonZeroDivisors_of_ne_zero hβμ⟩, by rw [one_mul]; exact hsr⟩
    · exact ⟨-(α * ν), ⟨α * μ - 1, mem_nonZeroDivisors_of_ne_zero hne⟩, key⟩
  obtain ⟨inst⟩ := OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr hore
  have hinj : Function.Injective
      (OreLocalization.numeratorRingHom : D →+* OreLocalization (nonZeroDivisors D) D) :=
    OreLocalization.numeratorHom_inj fun s hs => by
      rw [mem_nonZeroDivisorsLeft_iff]
      intro y hy
      exact (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hs)
  exact IsStablyFiniteRing.of_injective _ hinj

/-- **A reduced ring with `PairCond` is stably finite.** -/
theorem isStablyFiniteRing_of_isReduced {S : Type u} [Ring S] [IsReduced S] (h : PairCond S) :
    IsStablyFiniteRing S := by
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  have hsemi : ∀ a : S, (∀ r : S, a * r * a = 0) → a = 0 := fun a ha =>
    IsReduced.eq_zero _ ⟨2, by simpa [pow_two] using ha 1⟩
  ext i j
  rw [← sub_eq_zero, ← Matrix.sub_apply]
  refine T_42.eq_zero_of_mem_minimalPrimes hsemi fun P hP => ?_
  have hPr : P.asIdeal.IsPrime := T_42.isCompletelyPrime_of_isReduced hP
  have hnt : Nontrivial (S ⧸ P.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hPr.ne_top
  have hnzd : NoZeroDivisors (S ⧸ P.asIdeal) := ⟨fun {a b} hab => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hab
    rcases hPr.mem_or_mem hab with h' | h'
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr h')
    · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr h')⟩
  have hsf : IsStablyFiniteRing (S ⧸ P.asIdeal) := isStablyFiniteRing_of_domain
    (h.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective)
  let f := (Ideal.Quotient.mk P.asIdeal).mapMatrix (m := Fin n)
  have h1 : f A * f B = 1 := by rw [← map_mul, hAB, map_one]
  have h2 : f (B * A - 1) = 0 := by
    rw [map_sub, map_mul, map_one, mul_eq_one_comm.mp h1, sub_self]
  have h3 := congrFun (congrFun h2 i) j
  simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at h3
  rw [← TwoSidedIdeal.mem_asIdeal]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3

variable {R : Type u} [Ring R]

/-- **NI ∧ `PairCond` ⟹ stably finite.** -/
theorem isStablyFiniteRing (hNI : P_33 R) (h : PairCond R) : IsStablyFiniteRing R := by
  set N := NITwoPrimal.nilIdeal hNI
  have hmemN : ∀ x, x ∈ N ↔ IsNilpotent x := fun x => Iff.rfl
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM => ⟨N, inferInstance, ?_, ?_⟩
  · intro x hx
    have hxJ : x ∈ Ring.jacobson R :=
      TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y => hNI.2.1 x y hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hxJ
    exact hxJ M hM
  · have hred : IsReduced (R ⧸ N) := ⟨fun z ⟨k, hk⟩ => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hmemN] at hk
      obtain ⟨m, hm⟩ := hk
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨k * m, by rw [pow_mul, hm]⟩⟩
    exact isStablyFiniteRing_of_isReduced
      (h.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective)

end BezoutNI

end DartLean
