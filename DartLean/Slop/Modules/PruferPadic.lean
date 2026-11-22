module

public import DartLean.Slop.Modules.PruferTwoGroup
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-! # The Prüfer `2`-group as `ℚ_[2] ⧸ ℤ_[2]`, with its `2`-adic module structure

`DartLean/Slop/Modules/PruferTwoGroup.lean` builds `ℤ(2^∞)` as `ℚ ⧸ ℤ_(2)`, which is the cheapest
presentation for the `ℤ`-module facts (divisible, uniserial) that `RING_000063` needs.  Two
further DART rings — `RING_000097` (Puninski's triangular serial ring) and `RING_000122`
(pseudo-Frobenius, not quasi-Frobenius) — need `ℤ(2^∞)` together with the action of
`ℤ_2 = End(ℤ(2^∞))`, the `2`-adic integers.  For that the *other* standard presentation

  `ℤ(2^∞) = ℚ_[2] ⧸ ℤ_[2]`

is far cheaper: the `ℤ_[2]`-module structure is then literally the quotient module structure, and
nothing about `End` has to be computed.

`Zpinf` below is that quotient.  `Zpinf.equivPru : Pru2.Pru ≃+ Zpinf` identifies it with the
`ℚ ⧸ ℤ_(2)` model, so the two presentations really are the same group; the proof is the exact
kernel computation `(q : ℚ_[2]) ∈ ℤ_[2] ↔ q ∈ ℤ_(2)` (`rat_mem_zpSub_iff`) plus density of `ℚ`
in `ℚ_[2]`.
-/

namespace DartLean

/-- `ℤ_[2] ⊆ ℚ_[2]`, as a `ℤ_[2]`-submodule of `ℚ_[2]`. -/
noncomputable def zpSub : Submodule ℤ_[2] ℚ_[2] := LinearMap.range (Algebra.linearMap ℤ_[2] ℚ_[2])

theorem mem_zpSub_iff {x : ℚ_[2]} : x ∈ zpSub ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    simpa [Algebra.linearMap_apply] using z.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- **The Prüfer `2`-group** `ℤ(2^∞)`, presented as `ℚ_[2] ⧸ ℤ_[2]`. -/
abbrev Zpinf : Type := ℚ_[2] ⧸ zpSub

namespace Zpinf

/-- The class of `x : ℚ_[2]`. -/
noncomputable abbrev mk (x : ℚ_[2]) : Zpinf := Submodule.Quotient.mk x

theorem mk_eq_zero_iff {x : ℚ_[2]} : mk x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [Submodule.Quotient.mk_eq_zero, mem_zpSub_iff]

/-- The right `ℤ_[2]`-action: `ℤ_[2]` is commutative, so it is the left action read through
`ℤ_[2]ᵐᵒᵖ ≃+* ℤ_[2]`.  `TrivSqZeroExt`/`Triangular` need this as an instance and Mathlib does
not derive it from `Module ℤ_[2] _`. -/
noncomputable instance instModuleOp : Module ℤ_[2]ᵐᵒᵖ Zpinf :=
  Module.compHom _ ((RingEquiv.toOpposite ℤ_[2]).symm : ℤ_[2]ᵐᵒᵖ →+* ℤ_[2])

instance : IsCentralScalar ℤ_[2] Zpinf := ⟨fun _ _ => rfl⟩

theorem op_smul_eq (a : ℤ_[2]) (x : Zpinf) : MulOpposite.op a • x = a • x := rfl

/-! ### `ℤ(2^∞)` is a quotient of `ℚ` -/

/-- Every `2`-adic number is congruent to a rational modulo `ℤ_[2]`: `ℚ` is dense in `ℚ_[2]`, so
some rational lies within distance `1`. -/
theorem exists_rat_sub_mem (x : ℚ_[2]) : ∃ q : ℚ, x - (q : ℚ_[2]) ∈ zpSub := by
  obtain ⟨r, hr⟩ := Padic.rat_dense 2 x (ε := 1) one_pos
  exact ⟨r, mem_zpSub_iff.2 hr.le⟩

theorem mk_rat_surjective : Function.Surjective (fun q : ℚ => mk (q : ℚ_[2])) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨q, hq⟩ := exists_rat_sub_mem y
    exact ⟨q, (Submodule.Quotient.eq _).2 (by rw [← neg_sub]; exact neg_mem hq)⟩

instance : Countable Zpinf := mk_rat_surjective.countable

/-! ### The kernel: a rational is `2`-integral exactly when its denominator is odd -/

/-- An odd integer is a unit of `ℤ_[2]`. -/
theorem isUnit_intCast_of_odd {b : ℤ} (hb : Odd b) : IsUnit ((b : ℤ_[2])) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
  rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
  have hd : (2 : ℤ) ∣ b := by exact_mod_cast hlt
  exact (Int.not_even_iff_odd.2 hb) (even_iff_two_dvd.2 hd)

/-- **The kernel of `ℚ → ℚ_[2] ⧸ ℤ_[2]` is exactly `ℤ_(2)`.** -/
theorem rat_mem_zpSub_iff (q : ℚ) : ((q : ℚ_[2])) ∈ zpSub ↔ q ∈ Pru2.zloc := by
  constructor
  · rintro ⟨z, hz⟩
    rw [Algebra.linearMap_apply] at hz
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := q.den) q.den_nz
    have hQ : ((q.den : ℚ)) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
    rcases Nat.eq_zero_or_pos k with hk | hk
    · -- denominator odd: `q ∈ ℤ_(2)` with witness `b = den`
      refine ⟨(q.den : ℤ), ?_, q.num, ?_⟩
      · rw [hkm, hk, pow_zero, one_mul]
        exact_mod_cast hm
      · exact_mod_cast hQ
    · -- `2 ∣ den` would force `2 ∣ num`, contradicting `num/den` being reduced
      exfalso
      have hden : ((q.den : ℤ) : ℚ_[2]) * (q : ℚ_[2]) = ((q.num : ℤ) : ℚ_[2]) := by
        have := congrArg (fun r : ℚ => (r : ℚ_[2])) hQ
        push_cast at this ⊢
        exact this
      have hZ : ((q.den : ℤ) : ℤ_[2]) * z = ((q.num : ℤ) : ℤ_[2]) := by
        refine PadicInt.ext ?_
        push_cast
        rw [← hz] at hden
        push_cast at hden
        exact hden
      have h2 : ((2 : ℤ) : ℤ_[2]) ∣ ((q.num : ℤ) : ℤ_[2]) := by
        refine dvd_trans ?_ (⟨z, hZ.symm⟩ : ((q.den : ℤ) : ℤ_[2]) ∣ ((q.num : ℤ) : ℤ_[2]))
        refine ⟨((2 ^ (k - 1) * m : ℕ) : ℤ_[2]), ?_⟩
        have hd2 : (q.den : ℤ) = 2 * ((2 ^ (k - 1) * m : ℕ) : ℤ) := by
          rw [hkm]
          push_cast
          rw [← mul_assoc, ← pow_succ']
          congr 2
          omega
        rw [hd2]
        push_cast
        ring
      have hnorm : ‖((q.num : ℤ) : ℤ_[2])‖ < 1 := by
        obtain ⟨w, hw⟩ := h2
        have h2n : ‖((2 : ℤ) : ℤ_[2])‖ < 1 := by
          rw [PadicInt.norm_int_lt_one_iff_dvd]; norm_num
        rw [hw, norm_mul]
        calc ‖((2 : ℤ) : ℤ_[2])‖ * ‖w‖ ≤ ‖((2 : ℤ) : ℤ_[2])‖ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (norm_nonneg _)
          _ < 1 := by simpa using h2n
      rw [PadicInt.norm_int_lt_one_iff_dvd] at hnorm
      have h2num : (2 : ℕ) ∣ q.num.natAbs := by
        have hd : (2 : ℤ) ∣ q.num := by exact_mod_cast hnorm
        simpa using Int.natAbs_dvd_natAbs.2 hd
      have h2den : (2 : ℕ) ∣ q.den := by
        rw [hkm]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) m
      have := Nat.dvd_gcd h2num h2den
      rw [q.reduced] at this
      omega
  · rintro ⟨b, hb, a, hab⟩
    obtain ⟨u, hu⟩ := isUnit_intCast_of_odd hb
    refine ⟨(a : ℤ_[2]) * (↑u⁻¹ : ℤ_[2]), ?_⟩
    rw [Algebra.linearMap_apply]
    have hbq : ((b : ℤ) : ℚ_[2]) * (q : ℚ_[2]) = ((a : ℤ) : ℚ_[2]) := by
      have := congrArg (fun r : ℚ => (r : ℚ_[2])) hab
      push_cast at this ⊢
      exact this
    have hmul : ((b : ℤ) : ℤ_[2]) * (↑u⁻¹ : ℤ_[2]) = 1 := by rw [← hu]; exact u.mul_inv
    have hinv : ((b : ℤ) : ℚ_[2]) * (((↑u⁻¹ : ℤ_[2])) : ℚ_[2]) = 1 := by
      calc ((b : ℤ) : ℚ_[2]) * (((↑u⁻¹ : ℤ_[2])) : ℚ_[2])
          = ((((b : ℤ) : ℤ_[2]) * (↑u⁻¹ : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) := by push_cast; ring
        _ = 1 := by rw [hmul]; simp
    calc (((a : ℤ_[2]) * (↑u⁻¹ : ℤ_[2]) : ℤ_[2]) : ℚ_[2])
        = ((a : ℤ) : ℚ_[2]) * (((↑u⁻¹ : ℤ_[2])) : ℚ_[2]) := by push_cast; ring
      _ = (((b : ℤ) : ℚ_[2]) * (q : ℚ_[2])) * (((↑u⁻¹ : ℤ_[2])) : ℚ_[2]) := by rw [hbq]
      _ = (q : ℚ_[2]) * (((b : ℤ) : ℚ_[2]) * (((↑u⁻¹ : ℤ_[2])) : ℚ_[2])) := by ring
      _ = (q : ℚ_[2]) := by rw [hinv, mul_one]

/-- The `ℤ`-linear map `ℚ → ℤ(2^∞)`. -/
noncomputable def ofRat : ℚ →ₗ[ℤ] Zpinf :=
  ((Submodule.mkQ zpSub).toAddMonoidHom.comp
    (Rat.castHom ℚ_[2]).toAddMonoidHom).toIntLinearMap

@[simp] theorem ofRat_apply (q : ℚ) : ofRat q = mk (q : ℚ_[2]) := rfl

/-- **`ℚ_[2] ⧸ ℤ_[2] ≅ ℚ ⧸ ℤ_(2)`** — this repo's two presentations of `ℤ(2^∞)` agree. -/
noncomputable def equivPru : Pru2.Pru ≃+ Zpinf := by
  refine AddEquiv.ofBijective (Pru2.zloc.liftQ ofRat ?_).toAddMonoidHom ⟨?_, ?_⟩
  · intro q hq
    simp only [LinearMap.mem_ker, ofRat_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((rat_mem_zpSub_iff q).2 hq)
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H q =>
      have h0 : mk ((q : ℚ) : ℚ_[2]) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero]
      exact (rat_mem_zpSub_iff q).1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
  · intro x
    obtain ⟨q, hq⟩ := mk_rat_surjective x
    exact ⟨Submodule.Quotient.mk q, hq⟩

/-! ### Size -/

theorem norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 2)

theorem norm_inv_two_pow (k : ℕ) : ‖((2 : ℚ_[2]) ^ k)⁻¹‖ = (2 : ℝ) ^ k := by
  rw [norm_inv, norm_pow, norm_two, inv_pow, inv_inv]

/-- `1/2 ∉ ℤ_[2]`, so `ℤ(2^∞) ≠ 0`. -/
instance : Nontrivial Zpinf := by
  refine ⟨mk ((2 : ℚ_[2]) ^ 1)⁻¹, 0, ?_⟩
  rw [Ne, mk_eq_zero_iff, not_le, norm_inv_two_pow]
  norm_num

theorem mk_inv_two_pow_ne {i j : ℕ} (hij : i < j) :
    mk (((2 : ℚ_[2]) ^ i)⁻¹) ≠ mk (((2 : ℚ_[2]) ^ j)⁻¹) := by
  rw [Ne, Submodule.Quotient.eq, mem_zpSub_iff]
  intro h
  have hne : ‖((2 : ℚ_[2]) ^ i)⁻¹‖ ≠ ‖(-((2 : ℚ_[2]) ^ j)⁻¹)‖ := by
    rw [norm_neg, norm_inv_two_pow, norm_inv_two_pow]
    exact ne_of_lt (pow_lt_pow_right₀ (by norm_num) hij)
  have hmax := Padic.add_eq_max_of_ne (p := 2) hne
  rw [← sub_eq_add_neg, norm_neg, norm_inv_two_pow, norm_inv_two_pow] at hmax
  rw [hmax] at h
  have h1 : (2 : ℝ) ^ j ≤ 1 := le_trans (le_max_right _ _) h
  have h2 : (1 : ℝ) < 2 ^ j := one_lt_pow₀ (by norm_num) (by omega)
  linarith

instance : Infinite Zpinf :=
  Infinite.of_injective (fun k : ℕ => mk (((2 : ℚ_[2]) ^ k)⁻¹)) fun i j h => by
    rcases lt_trichotomy i j with hl | he | hg
    · exact absurd h (mk_inv_two_pow_ne hl)
    · exact he
    · exact absurd h.symm (mk_inv_two_pow_ne hg)

theorem card_eq : Cardinal.mk Zpinf = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 Zpinf

end Zpinf

end DartLean
