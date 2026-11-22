module

public import DartLean.Slop.Rings.R_103.Units
public import DartLean.Slop.Rings.R_103.Localizations
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Socle.SocleReduced
public import DartLean.Slop.Rings.R_103.P_38

public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

open Cardinal
open Polynomial

namespace DartLean

open R_103.Reduced

instance : IsReduced R_103 := R_103.Reduced.isReduced

/-- DART's `SUBSET_000002`: the units of `ℚ[M]` are the nonzero scalars. -/
@[dart_ring_fact]
theorem R_103_units_eq :
    units R_103 = {f : MonoidAlgebra ℚ M_103 | ∃ c : ℚ, c ≠ 0 ∧ f = MonoidAlgebra.single 1 c} := by
  ext f
  constructor
  · exact fun hf => R_103.eq_single_one_of_isUnit hf
  · rintro ⟨c, hc, rfl⟩
    exact isUnit_single_one hc

/-! # `RING_000103` has zero socle (`PROP_000100` fails)

DART's reason for the cell is exactly the general lemma already available as
`socle_eq_bot_of_isReduced` (`DartLean/Slop/Socle/SocleReduced.lean`): *"reduced + connected + not a
field means there are no minimal ideals"*.  All three hypotheses are on hand for Hochster's ring:

* reduced — `P_10_R_103`;
* connected (only trivial idempotents) — `R_103.isIdempotentElem_eq`, proved for `P_38`;
* not a field — a field is a domain, and `R_103_not_isDomain`. -/

theorem R_103_not_isField : ¬ IsField R_103 := fun h => R_103_not_isDomain h.isDomain

@[dart_ring_fact]
theorem R_103_socle_eq : Ring.socle R_103 = ⊥ :=
  socle_eq_bot_of_isReduced (R := R_103)
    (fun e he => R_103.isIdempotentElem_eq e he) R_103_not_isField

/-! # `RING_000103` is semiprimitive: `J(ℚ[M]) = 0`

DART's own reason for `PROP_000006` is "since the units are `ℚ`, one can use the characterization
that `1 + xr` is a unit for all `x ∈ J(R)`".  That route needs `R_103_units_eq`, so we take a **self-contained** route
instead.

For each `w ∈ ℚ` the assignment

  `χ_w 1 = 1`,  `χ_w (v, m) = 0` if `v < w`,  `= X^m` if `v = w`,  `= 1` if `v > w`

is a monoid homomorphism `M_103 →* ℚ[X]` (four cases against `L_103.mul_val = min` and
`L_103.mul_len`; the `v < w` case works because `0` is absorbing in `ℚ[X]`).  Via
`MonoidAlgebra.lift` it gives a `ℚ`-algebra map `Φ_w : ℚ[M] → ℚ[X]`.

Two observations finish the proof, and neither needs the minimum-support bookkeeping one might expect:

* **`Φ_w f = 0` for every `w`.**  If `f ∈ J` then `u = 1 + X^{(w,1)}·f` is a unit, and
  `Φ_w u = 1 + X·Φ_w f`.  A unit of `ℚ[X]` has `natDegree 0`, while `natDegree (1 + X·g)
  = 1 + natDegree g ≥ 1` whenever `g ≠ 0`.
* **`Φ_w` reads off a single coefficient.**  For `n : ℕ+`, `coeff n (Φ_w f) = f_{(w,n)}` on the
  nose: the monomials of `supp f` with `val < w` contribute `0`, those with `val > w` and the
  identity contribute constants, and among those with `val = w` only `(w, n)` contributes in
  degree `n`.

So `f_{(w,n)} = 0` for all `w, n`, i.e. `f = c·1`; and a nonzero `c·1` is a unit, which would make
`1 + (−c⁻¹·1)·f = 0` a unit.  Hence `f = 0`. -/

namespace R_103.Char

open Polynomial

variable (w : ℚ)

/-- `χ_w` on Hochster's semigroup `L`: kill everything strictly below the level `w`, record the
length at level `w`, and forget everything strictly above `w`. -/
noncomputable def chiL : L_103 →ₙ* Polynomial ℚ where
  toFun p := if p.val < w then 0 else if p.val = w then (X : ℚ[X]) ^ (p.len : ℕ) else 1
  map_mul' p q := by
    by_cases hp : p.val < w
    · have hm : min p.val q.val < w := lt_of_le_of_lt (min_le_left _ _) hp
      simp [hp, hm]
    by_cases hq : q.val < w
    · have hm : min p.val q.val < w := lt_of_le_of_lt (min_le_right _ _) hq
      simp [hp, hq, hm]
    have hpw : w ≤ p.val := not_lt.mp hp
    have hqw : w ≤ q.val := not_lt.mp hq
    by_cases hp' : p.val = w
    · by_cases hq' : q.val = w
      · have hlen : (p * q).len = p.len + q.len := by
          rw [L_103.mul_len]; simp [hp', hq']
        simp [hp', hq', hlen, PNat.add_coe, pow_add]
      · have hlt : p.val < q.val := by
          rw [hp']; exact lt_of_le_of_ne hqw (Ne.symm hq')
        have hlen : (p * q).len = p.len := by rw [L_103.mul_len]; simp [hlt]
        simp [hq, hp', hq', hlen]
    · by_cases hq' : q.val = w
      · have hlt : q.val < p.val := by
          rw [hq']; exact lt_of_le_of_ne hpw (Ne.symm hp')
        have hlen : (p * q).len = q.len := by
          rw [L_103.mul_len]; simp [hlt, asymm hlt]
        simp [hp, hp', hq', hlen]
      · have hmin : min p.val q.val ≠ w := by
          rcases min_cases p.val q.val with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
        simp [hp, hq, hp', hq', hmin]

/-- `χ_w` on the monoid `M = L ∪ {1}`. -/
noncomputable def chiM : M_103 →* Polynomial ℚ := WithOne.lift (chiL w)

@[simp] theorem chiM_coe (l : L_103) :
    chiM w (l : M_103) =
      if l.val < w then 0 else if l.val = w then (X : ℚ[X]) ^ (l.len : ℕ) else 1 :=
  WithOne.lift_coe _ _

@[simp] theorem chiM_one : chiM w (1 : M_103) = 1 := WithOne.lift_one _

/-- `Φ_w : ℚ[M] →ₐ[ℚ] ℚ[X]`. -/
noncomputable def Phi : MonoidAlgebra ℚ M_103 →ₐ[ℚ] Polynomial ℚ :=
  MonoidAlgebra.lift ℚ (Polynomial ℚ) M_103 (chiM w)

theorem Phi_single (p : M_103) (c : ℚ) :
    Phi w (MonoidAlgebra.single p c) = c • chiM w p :=
  MonoidAlgebra.lift_single _ _ _

/-- `Φ_w` reads off the coefficient of `ℚ[M]` at the monomial `(w, n)`. -/
theorem coeff_Phi (f : MonoidAlgebra ℚ M_103) (n : ℕ+) :
    (Phi w f).coeff (n : ℕ) = f.coeff ((⟨w, n⟩ : L_103) : M_103) := by
  classical
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  have hvanish : ∀ p : M_103, p ≠ ((⟨w, n⟩ : L_103) : M_103) →
      (chiM w p).coeff (n : ℕ) = 0 := by
    intro p hp
    induction p using WithOne.recOneCoe with
    | one => simp [Polynomial.coeff_one, hn]
    | coe l =>
      rw [chiM_coe]
      by_cases h1 : l.val < w
      · simp [h1]
      by_cases h2 : l.val = w
      · have hlen : (l.len : ℕ) ≠ (n : ℕ) := by
          intro hc
          exact hp (congrArg _ (L_103.ext' h2 (PNat.coe_injective hc)))
        simp [h2, Polynomial.coeff_X_pow, Ne.symm hlen]
      · simp [h1, h2, Polynomial.coeff_one, hn]
  rw [show Phi w f = MonoidAlgebra.lift ℚ (Polynomial ℚ) M_103 (chiM w) f from rfl,
    MonoidAlgebra.lift_apply, Finsupp.sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ((⟨w, n⟩ : L_103) : M_103)]
  · rw [AddMonoidAlgebra.coeff_smul_apply, chiM_coe]
    simp
  · intro p _ hp
    rw [AddMonoidAlgebra.coeff_smul_apply, hvanish p hp, smul_zero]
  · intro hmem
    rw [Finsupp.notMem_support_iff.mp hmem, zero_smul, Polynomial.coeff_zero]

end R_103.Char

/-- **`RING_000103` is semiprimitive**: `J(ℚ[M]) = 0`. -/
@[dart_ring_fact]
theorem R_103_jacobson_eq : Ring.jacobson R_103 = ⊥ := by
  change Ring.jacobson (MonoidAlgebra ℚ M_103) = ⊥
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hJ : ∀ y, IsUnit (1 + y * f) := fun y =>
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf y
  -- Step 1: every character kills `f`.
  have hPhi : ∀ w : ℚ, R_103.Char.Phi w f = 0 := by
    intro w
    by_contra hg
    have hu := (hJ (MonoidAlgebra.single ((⟨w, 1⟩ : L_103) : M_103) (1 : ℚ))).map (R_103.Char.Phi w)
    have hX : R_103.Char.chiM w ((⟨w, 1⟩ : L_103) : M_103) = (X : ℚ[X]) := by
      rw [R_103.Char.chiM_coe]; simp
    rw [map_add, map_one, map_mul, R_103.Char.Phi_single, hX, one_smul] at hu
    have hdeg : (1 + X * R_103.Char.Phi w f).natDegree = 1 + (R_103.Char.Phi w f).natDegree := by
      rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_mul X_ne_zero hg, natDegree_X]
      rw [natDegree_one, natDegree_mul X_ne_zero hg, natDegree_X]
      omega
    rw [natDegree_eq_zero_of_isUnit hu] at hdeg
    omega
  -- Step 2: hence every coefficient of `f` away from the identity vanishes.
  have hcoeff : ∀ (w : ℚ) (n : ℕ+), f.coeff ((⟨w, n⟩ : L_103) : M_103) = 0 := fun w n => by
    rw [← R_103.Char.coeff_Phi w f n, hPhi w, Polynomial.coeff_zero]
  -- Step 3: so `f` is a scalar.
  have hsingle : f = MonoidAlgebra.single (1 : M_103) (f.coeff 1) := by
    refine MonoidAlgebra.ext (Finsupp.ext fun p => ?_)
    induction p using WithOne.recOneCoe with
    | one => simp
    | coe l =>
      rw [show ((l : M_103)) = ((⟨l.val, l.len⟩ : L_103) : M_103) by cases l; rfl, hcoeff]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne WithOne.coe_ne_one]
  -- Step 4: a nonzero scalar is a unit, and `J` contains no unit.
  have hc1 : f.coeff 1 = 0 := by
    by_contra hc
    obtain ⟨c, hcdef⟩ : ∃ c : ℚ, f.coeff 1 = c := ⟨_, rfl⟩
    rw [hcdef] at hc hsingle
    have key : (-(MonoidAlgebra.single (1 : M_103) c⁻¹)) * f = -1 := by
      rw [hsingle, neg_mul, MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel₀ hc,
        ← MonoidAlgebra.one_def]
    have hu := hJ (-(MonoidAlgebra.single (1 : M_103) c⁻¹))
    rw [key, add_neg_cancel] at hu
    exact not_isUnit_zero hu
  rw [hsingle, hc1]
  simp

namespace R_103

/-- `t c - (t c)²` survives only the level map at `c`. -/
theorem Psi_t_sub_sq (c d : ℚ) :
    Psi d (t c - t c ^ 2) = if c = d then X - X ^ 2 else 0 := by
  rw [map_sub, map_pow, t, Psi_E]
  rcases lt_trichotomy c d with h | rfl | h
  · rw [wt_lt (show (⟨c, 1⟩ : L_103).val < d from h), ite_eq_right h.ne]; ring
  · rw [wt_eq (p := ⟨c, 1⟩) rfl, ite_eq_left rfl]; simp
  · rw [wt_gt (show d < (⟨c, 1⟩ : L_103).val from h), ite_eq_right h.ne']; ring

theorem X_sub_X_sq_ne_zero : (X - X ^ 2 : ℚ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℚ[X] => p.coeff 1) h
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at this

theorem exists_mul_eq_zero_iff (f : MonoidAlgebra ℚ M_103) :
    (∃ g : MonoidAlgebra ℚ M_103, g ≠ 0 ∧ g * f = 0) ↔ ∃ c : ℚ, Psi c f = 0 := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨c, hc⟩ := exists_Psi_ne_zero hg
    refine ⟨c, ?_⟩
    have := congrArg (Psi c) hgf
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  · rintro ⟨c, hc⟩
    refine ⟨t c - t c ^ 2, fun h => ?_, ?_⟩
    · have := congrArg (Psi c) h
      rw [Psi_t_sub_sq, ite_eq_left rfl, map_zero] at this
      exact X_sub_X_sq_ne_zero this
    · by_contra hne
      obtain ⟨d, hd⟩ := exists_Psi_ne_zero hne
      rw [map_mul, Psi_t_sub_sq] at hd
      split_ifs at hd with hcd
      · subst hcd; rw [hc, mul_zero] at hd; exact hd rfl
      · rw [zero_mul] at hd; exact hd rfl

end R_103

/-- **Zero divisors** of Hochster's reduced ring `ℚ[M]`: the elements killed by some level map
`Ψ_c : [(x,m)] ↦ 0 (x < c), Xᵐ (x = c), 1 (x > c)`, `c ∈ ℚ` (the minimal primes are the
`ker Ψ_c`). -/
theorem R_103_mem_zeroDivisors_iff (r : R_103) :
    r ∈ zeroDivisors R_103 ↔ ∃ c : ℚ, Psi c (show MonoidAlgebra ℚ M_103 from r) = 0 := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  exact R_103.exists_mul_eq_zero_iff r

/-- `zeroDivisors R_103` as a set (`R_103_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_103_zeroDivisors_eq :
    (zeroDivisors R_103 : Set R_103) =
      {r : R_103 | ∃ c : ℚ, Psi c (show MonoidAlgebra ℚ M_103 from r) = 0} :=
  Set.ext fun y => R_103_mem_zeroDivisors_iff (r := y)

end DartLean
