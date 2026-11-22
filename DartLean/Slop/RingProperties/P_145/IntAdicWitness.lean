module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_55.Jacobson

@[expose] public section

/-! # `ℤ` (`R_1`) and `ℤ_{(2),(3)}` (`R_55`) as `MP_13` witnesses

Two `ℤ`-adic completions refute `MP_13` for whole families of properties that `ℤ` has:

* `ℤ` completed at `(6) = (2) * (3)` is `ℤ₂ × ℤ₃`: it has a nontrivial idempotent
  (`not_MP_13_of_comaximal`).  Kills domain / prime / semifir / connectedness properties
  (`not_MP_13_of_int_idempotent`; domain-forcing form `not_MP_13_of_forces_isDomain_R_1`).
* `ℤ` completed at `(2)` is `ℤ₂`: the image of `2` lies in `J(ℤ₂)` but is not nilpotent
  (`AdicCompletionEngines.not_MP_13_of_jacobson_witness`).  Kills `J = 0`, `J` nil, `J`
  nilpotent (`not_MP_13_of_int_radical`).

The semilocal PID `R_55 = ℤ_{(2),(3)}` completed at `(6)` is again `ℤ₂ × ℤ₃`
(`not_MP_13_of_forces_isDomain_R_55`), for domain properties that `ℤ` lacks (Goldman domains).

All work in `ULift.{u}` so that `MP_13.{u}` is refuted in every universe. -/

universe u

namespace DartLean

namespace IntAdicWitness

/-- The universe-lifted integers. -/
abbrev Z : Type u := ULift.{u} R_1

theorem not_isUnit_ofNat (n : ℕ) (hn : (n : ℤ) ≠ 1) (hn' : (n : ℤ) ≠ -1) :
    ¬ IsUnit (n : Z.{u}) := fun h => by
  have h' := h.map (ULift.ringEquiv : Z.{u} ≃+* R_1)
  rw [map_natCast] at h'
  change IsUnit (n : ℤ) at h'
  rcases Int.isUnit_iff.mp h' with h1 | h1
  · exact hn h1
  · exact hn' h1

theorem span_two_ne_top : Ideal.span {(2 : Z.{u})} ≠ ⊤ := fun h => by
  rw [Ideal.span_singleton_eq_top] at h
  exact not_isUnit_ofNat 2 (by norm_num) (by norm_num) (by exact_mod_cast h)

theorem span_three_ne_top : Ideal.span {(3 : Z.{u})} ≠ ⊤ := fun h => by
  rw [Ideal.span_singleton_eq_top] at h
  exact not_isUnit_ofNat 3 (by norm_num) (by norm_num) (by exact_mod_cast h)

theorem span_two_sup_span_three : Ideal.span {(2 : Z.{u})} ⊔ Ideal.span {(3 : Z.{u})} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have : (1 : Z.{u}) = -2 + 3 := by ring
  rw [this]
  exact add_mem (Ideal.mem_sup_left (neg_mem (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

/-- `2ᵏ ∉ (2)ᵏ⁺¹` in `ℤ`. -/
theorem two_pow_notMem (k : ℕ) : (2 : Z.{u}) ^ k ∉ Ideal.span {(2 : Z.{u})} ^ (k + 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd (ULift.ringEquiv : Z.{u} ≃+* R_1) h
  simp only [map_pow, map_ofNat] at h'
  change (2 : ℤ) ^ (k + 1) ∣ 2 ^ k at h'
  have h1 := Int.le_of_dvd (pow_pos (by norm_num) k) h'
  have h2 : (2 : ℤ) ^ k < 2 ^ (k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  exact absurd h1 (not_le.mpr h2)

/-- **`MP_13` fails for any property of `ℤ` that forbids nontrivial idempotents**, via the
`(6)`-adic completion `ℤ₂ × ℤ₃`. -/
theorem not_MP_13_of_int_idempotent {P : RingProperty} (hZ : P.left Z.{u})
    (hP : ∀ {D : Type u} [CommRing D], P.left D → ∀ e : D, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ¬ MP_13.{u} P :=
  not_MP_13_of_comaximal span_two_ne_top span_three_ne_top span_two_sup_span_three hZ hP

/-- **`MP_13` fails for any property of `ℤ` forcing radical elements to be nilpotent**, via
the `(2)`-adic completion `ℤ₂` (where `2 ∈ J(ℤ₂)`). -/
theorem not_MP_13_of_int_radical {P : RingProperty} (hZ : P.left Z.{u})
    (hP : ∀ {B : Type u} [CommRing B], P.left B → ∀ b ∈ Ring.jacobson B, IsNilpotent b) :
    ¬ MP_13.{u} P :=
  AdicCompletionEngines.not_MP_13_of_jacobson_witness _ span_two_ne_top hZ
    (Ideal.mem_span_singleton_self _) two_pow_notMem hP

end IntAdicWitness

/-- **`MP_13` fails for every domain-forcing property that `ℤ` has** (`ℤ` completed at `(6)` is
`ℤ₂ × ℤ₃`; `IntAdicWitness.not_MP_13_of_int_idempotent`). -/
theorem not_MP_13_of_forces_isDomain_R_1 {P : RingProperty}
    (hdom : ∀ {R : Type u} [Ring R], P.toPred R → IsDomain R)
    (hZ : P.left (ULift.{u} R_1)) : ¬ MP_13.{u} P :=
  IntAdicWitness.not_MP_13_of_int_idempotent hZ fun hD _ he =>
    haveI := hdom hD
    IsIdempotentElem.iff_eq_zero_or_one.mp he

/-- **`MP_13` fails for every domain-forcing property that the semilocal PID
`R_55 = ℤ_{(2),(3)}` has**: its completion at `(6)` is `ℤ₂ × ℤ₃` (`not_MP_13_of_isCoprime`).
Needed for `P_145` (Goldman domains), which `ℤ` is not. -/
theorem not_MP_13_of_forces_isDomain_R_55 {P : RingProperty}
    (hdom : ∀ {R : Type u} [Ring R], P.toPred R → IsDomain R)
    (h55 : P.left (ULift.{u} R_55)) : ¬ MP_13.{u} P :=
  not_MP_13_of_isCoprime (R := R_55) h55 (a := algebraMap ℤ R_55 2) (b := algebraMap ℤ R_55 3)
    ⟨algebraMap ℤ R_55 (-1), 1, by rw [one_mul, ← map_mul, ← map_add]; norm_num⟩
    R_55_not_isUnit_two R_55_not_isUnit_three fun S _ x hx h0 h1 hP => by
      have := hdom hP
      exact (IsIdempotentElem.iff_eq_zero_or_one.mp hx).elim h0 h1

end DartLean
