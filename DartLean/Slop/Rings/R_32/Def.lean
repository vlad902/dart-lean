module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import DartLean.Attributes

@[expose] public section

open Cardinal Polynomial

namespace DartLean

/-- `ℤ[x]/(x²-1)`: not a domain (`(X-1)(X+1) = 0` with both factors nonzero), so the usual
domain-based shortcuts for the subset facts below don't apply. -/
noncomputable def R_32_ideal : Ideal (Polynomial ℤ) := Ideal.span {X ^ 2 - 1}

@[implicit_reducible]
noncomputable def R_32 := Polynomial ℤ ⧸ R_32_ideal

noncomputable instance : CommRing R_32 := Ideal.Quotient.commRing R_32_ideal

instance : Nontrivial R_32 :=
  -- `X ↦ 1` kills `X ^ 2 - 1`, so `R_32` maps onto `ℤ`.
  (Ideal.Quotient.lift R_32_ideal (Polynomial.evalRingHom 1) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp).domain_nontrivial

/-- Evaluate at `1` and at `-1`: these are the two roots of `x²-1`, giving a map into `ℤ × ℤ`
whose kernel is exactly `(x²-1)` (see `R_32_ker_eq`), so it descends to an injective ring hom
out of `R_32` (`R_32_toPairQuot_injective`) that every subset fact below is transferred through. -/
noncomputable def R_32_toPair : Polynomial ℤ →+* ℤ × ℤ :=
  (Polynomial.evalRingHom (1 : ℤ)).prod (Polynomial.evalRingHom (-1 : ℤ))

theorem R_32_toPair_apply (p : Polynomial ℤ) : R_32_toPair p = (p.eval 1, p.eval (-1)) := rfl

theorem R_32_ker_eq : RingHom.ker R_32_toPair = R_32_ideal := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker, R_32_toPair_apply, Prod.ext_iff] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h1
    have h2' : q.eval (-1) = 0 := by
      have hne : (X - C 1 : Polynomial ℤ).eval (-1) ≠ 0 := by simp
      simpa [mul_eq_zero, hne] using h2
    obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h2'
    rw [R_32_ideal, Ideal.mem_span_singleton]
    exact ⟨r, by simp only [map_one, map_neg]; ring⟩
  · rw [R_32_ideal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      R_32_toPair_apply]
    simp

/-- The induced (injective) embedding `R_32 ↪ ℤ × ℤ`, used to transfer facts about `R_32`'s
elements (nilpotency, idempotency) from the much simpler ring `ℤ × ℤ`. -/
noncomputable def R_32_toPairQuot : R_32 →+* ℤ × ℤ :=
  Ideal.Quotient.lift R_32_ideal R_32_toPair
    (fun a ha => by rw [← RingHom.mem_ker, R_32_ker_eq]; exact ha)

theorem R_32_toPairQuot_mk (p : Polynomial ℤ) :
    R_32_toPairQuot (Ideal.Quotient.mk R_32_ideal p) = (p.eval 1, p.eval (-1)) := by
  rw [R_32_toPairQuot, Ideal.Quotient.lift_mk, R_32_toPair_apply]

theorem R_32_toPairQuot_injective : Function.Injective R_32_toPairQuot :=
  RingHom.lift_injective_of_ker_le_ideal R_32_ideal _ R_32_ker_eq.le

/-- Evaluation at a root `a` of `x²-1` (i.e. `a = ±1`), as a ring hom out of `R_32`; used to build
enough maximal ideals (kernels of `R_32 → ℤ → ZMod q`) to pin down the Jacobson radical. -/
noncomputable def R_32_evalAt (a : ℤ) (ha : a ^ 2 = 1) : R_32 →+* ℤ :=
  Ideal.Quotient.lift R_32_ideal (Polynomial.evalRingHom a) (by
    intro p hp
    rw [R_32_ideal, Ideal.mem_span_singleton] at hp
    obtain ⟨r, rfl⟩ := hp
    simp [ha])

theorem R_32_evalAt_mk (a : ℤ) (ha : a ^ 2 = 1) (p : Polynomial ℤ) :
    R_32_evalAt a ha (Ideal.Quotient.mk R_32_ideal p) = p.eval a := by
  rw [R_32_evalAt, Ideal.Quotient.lift_mk, Polynomial.coe_evalRingHom]

theorem R_32_evalAt_surjective (a : ℤ) (ha : a ^ 2 = 1) : Function.Surjective (R_32_evalAt a ha) :=
  fun n => ⟨Ideal.Quotient.mk R_32_ideal (C n), by rw [R_32_evalAt_mk, Polynomial.eval_C]⟩

/-- For any root `a = ±1` of `x²-1`, reducing `R_32 →+* ℤ → ZMod q` mod a prime `q` not dividing
`p.eval a` gives a maximal ideal missing `mk p`: this pins `mk p` outside the Jacobson radical
whenever *some* evaluation of `p` at `±1` is nonzero, i.e. whenever `mk p ≠ 0` (by injectivity of
`R_32_toPairQuot`). -/
theorem R_32_not_mem_jacobson_of_ne_zero {a : ℤ} (ha : a ^ 2 = 1) {p : Polynomial ℤ}
    (hn : p.eval a ≠ 0) : Ideal.Quotient.mk R_32_ideal p ∉ Ring.jacobson R_32 := by
  obtain ⟨q, hq₁, hq₂⟩ := Nat.exists_infinite_primes (p.eval a).natAbs.succ
  have : Fact q.Prime := ⟨hq₂⟩
  have hqi : ¬ (q : ℤ) ∣ p.eval a := fun hdvd => by
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hn
    rw [Int.natAbs_natCast] at hle
    omega
  set f : R_32 →+* ZMod q := (Int.castRingHom (ZMod q)).comp (R_32_evalAt a ha) with hf
  have hsurj : Function.Surjective f :=
    Function.Surjective.comp (g := (Int.castRingHom (ZMod q))) ZMod.intCast_surjective
      (R_32_evalAt_surjective a ha)
  have : (RingHom.ker f).IsMaximal := RingHom.ker_isMaximal_of_surjective f hsurj
  intro hmem
  have hin : Ideal.Quotient.mk R_32_ideal p ∈ RingHom.ker f :=
    Ring.jacobson_le_of_isMaximal (RingHom.ker f) hmem
  rw [RingHom.mem_ker, hf, RingHom.comp_apply, R_32_evalAt_mk, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hin
  exact hqi hin

attribute [dart_ring] R_32

end DartLean
