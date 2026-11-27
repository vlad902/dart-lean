module

public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_36.Meta
public import DartLean.Slop.ChainConditions.ACCPCorner
public import Mathlib.Tactic.ENatToNat
public import DartLean.Slop.RingTheorems.T_100813
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.RingProperties.P_104.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101153` — semiperfect ∧ right distributive ∧ left ACCP ⟹ symmetric

**Proof** (written left-handed: left distributive, ACC on principal right ideals).
1. *Abelian.*  In a left distributive ring every idempotent is central
   (`isCentral_of_isIdempotentElem_of_distrib`).
2. *Reduction to local.*  A semiperfect ring has a complete set of orthogonal local idempotents
   (`DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25`); being central, they split `R`
   as a finite product of local corner rings, each left distributive (`MP_7_P_104`) with right
   ACCP (`ACCPCorner.P_88_right_corner`).  Symmetric passes to finite products (`MP_5_P_36`).
3. *Local factor.*  A local left distributive ring is a left chain ring (Stephenson,
   `DistributiveCrossNoeth.P_76_left_of_local`), and with right ACCP every nonzero element is
   `w pᵏ` with `w` a unit (the T_100813 argument, `ChainACCP.exists_forall_eq_unit_mul_pow`).
4. *Symmetric.*  If `p` is a unit the ring is a division ring.  Otherwise every non-unit lies in
   `R p`, so `p r ∈ R p` and inductively `pⁿ r ∈ R pⁿ`; when `pⁿ ≠ 0` and `v` is a unit,
   `pⁿ v = v' pⁿ` with `v'` a unit (else `pⁿ = (v' v'') pⁿ` with `v' v''` a non-unit, forcing
   `pⁿ = 0`).  Hence `(u pⁱ)(v pʲ)(w pᵏ) = U p^{i+j+k}` and `(u pⁱ)(w pᵏ)(v pʲ) = U' p^{i+k+j}`
   with `U, U'` units, so one vanishes iff the other does.

The local factors are right PIRs as well (T_100813), but that conclusion is already derivable in
DaRT's rule base, so only `P_36` is recorded.
Citation: none found; Stephenson's criterion (W. Stephenson, *Modules whose lattice of submodules is
distributive*, Proc. London Math. Soc. (3) 28 (1974) 291–310) is the main ingredient.
-/

namespace SemiperfectDistACCP

open UniserialNoeth

variable {R : Type u} [Ring R]

/-- A local ring in which every nonzero element is `w pᵏ` (`w` a unit) is symmetric. -/
theorem P_36_of_forall_eq_unit_mul_pow [IsLocalRing R] {p : R}
    (hp : ∀ a : R, a ≠ 0 → ∃ k : ℕ, ∃ w : R, IsUnit w ∧ a = w * p ^ k) : P_36 R := by
  by_cases hpu : IsUnit p
  · -- every nonzero element is a unit: no zero divisors
    have hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
      intro a b hab
      by_contra h
      push Not at h
      obtain ⟨k, w, hw, rfl⟩ := hp a h.1
      exact h.2 ((hw.mul (hpu.pow k)).mul_right_eq_zero.mp hab)
    intro a b c habc
    rcases hdom _ _ habc with h | h
    · rcases hdom _ _ h with h | h <;> simp [h]
    · simp [h]
  -- every non-unit lies in `R p`
  have hJ : ∀ a : R, ¬IsUnit a → ∃ r, a = r * p := by
    intro a ha
    by_cases ha0 : a = 0
    · exact ⟨0, by rw [ha0, zero_mul]⟩
    obtain ⟨k, w, hw, rfl⟩ := hp a ha0
    rcases k with _ | k
    · exact absurd (by simpa using hw) ha
    · exact ⟨w * p ^ k, by rw [pow_succ, mul_assoc]⟩
  have hcomm : ∀ (n : ℕ) (r : R), ∃ r', p ^ n * r = r' * p ^ n := by
    intro n
    induction n with
    | zero => exact fun r => ⟨r, by simp⟩
    | succ n ih =>
      intro r
      obtain ⟨r₁, hr₁⟩ := hJ (p * r) (not_isUnit_mul_right hpu r)
      obtain ⟨r₂, hr₂⟩ := ih r₁
      exact ⟨r₂, by rw [pow_succ, mul_assoc, hr₁, ← mul_assoc, hr₂, mul_assoc, ← pow_succ]⟩
  have hunit : ∀ (n : ℕ) (v : R), IsUnit v → ∃ v', IsUnit v' ∧ p ^ n * v = v' * p ^ n := by
    intro n v hv
    by_cases hpn : p ^ n = 0
    · exact ⟨1, isUnit_one, by rw [hpn, zero_mul, mul_zero]⟩
    obtain ⟨v', hv'⟩ := hcomm n v
    refine ⟨v', ?_, hv'⟩
    by_contra hnu
    obtain ⟨V, rfl⟩ := hv
    obtain ⟨v'', hv''⟩ := hcomm n ↑V⁻¹
    apply hpn
    refine eq_zero_of_eq_mul (not_isUnit_mul_right hnu v'') ?_
    calc p ^ n = p ^ n * ↑V * ↑V⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = v' * (p ^ n * ↑V⁻¹) := by rw [hv', mul_assoc]
      _ = v' * v'' * p ^ n := by rw [hv'', mul_assoc]
  -- products of "unit times power"
  have hmul : ∀ (u v : R) (i j : ℕ), IsUnit u → IsUnit v →
      ∃ U, IsUnit U ∧ u * p ^ i * (v * p ^ j) = U * p ^ (i + j) := by
    intro u v i j hu hv
    obtain ⟨v', hv', h⟩ := hunit i v hv
    refine ⟨u * v', hu.mul hv', ?_⟩
    rw [pow_add, mul_assoc u, ← mul_assoc (p ^ i), h]
    simp only [mul_assoc]
  intro a b c habc
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨i, u, hu, rfl⟩ := hp a ha
  obtain ⟨j, v, hv, rfl⟩ := hp b hb
  obtain ⟨k, w, hw, rfl⟩ := hp c hc
  obtain ⟨U₁, hU₁, h₁⟩ := hmul u v i j hu hv
  obtain ⟨U₂, hU₂, h₂⟩ := hmul U₁ w (i + j) k hU₁ hw
  obtain ⟨U₃, hU₃, h₃⟩ := hmul u w i k hu hw
  obtain ⟨U₄, hU₄, h₄⟩ := hmul U₃ v (i + k) j hU₃ hv
  rw [h₁, h₂] at habc
  rw [h₃, h₄, show i + k + j = i + j + k by omega, hU₂.mul_right_eq_zero.mp habc, mul_zero]

/-- A local left distributive ring with right ACCP is symmetric. -/
theorem P_36_of_local [IsLocalRing R] (hd : P_104.left R) (h88 : P_88.right R) : P_36 R := by
  have hlc : LC R := lc_of_P76 (DistributiveCrossNoeth.P_76_left_of_local hd)
  obtain ⟨p, hp⟩ := ChainACCP.exists_forall_eq_unit_mul_pow hlc h88
  exact P_36_of_forall_eq_unit_mul_pow hp

/-- **T_101153 (left-handed).** A semiperfect left distributive ring with ACC on principal right
ideals is symmetric. -/
theorem P_36_left (h25 : P_25 R) (hd : P_104.left R) (h88 : P_88.right R) : P_36 R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro a b c _; exact Subsingleton.elim _ _
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z =>
      (isCentral_of_isIdempotentElem_of_distrib hd (hco.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    rcases n with _ | n
    · exfalso
      have h1 : (1 : R) = 0 := by rw [← hco.complete]; simp
      exact one_ne_zero h1
    · exact ⟨0⟩
  have hfac : ∀ i, P_36 (hco.idem i).Corner := fun i => by
    obtain ⟨he, hl⟩ := isLocalIdempotent_iff.mp (hloc i)
    exact P_36_of_local (MP_7_P_104 he hd) (ACCPCorner.P_88_right_corner he h88)
  have hprod : P_36 (∀ a : ULift.{u} (Fin n), (hco.idem (Equiv.ulift a)).Corner) :=
    MP_5_P_36 (fun a => (hco.idem (Equiv.ulift a)).Corner) fun a => hfac _
  exact P_36.well_defined (((RingEquiv.piCongrLeft (fun i => (hco.idem i).Corner)
    Equiv.ulift).trans (hco.ringEquivOfIsMulCentral hcen).symm)) hprod

end SemiperfectDistACCP

variable {R : Type u} [Ring R]

/-- **T_101153** (DaRT sides `0:25 ∧ 3:104 ∧ 2:88 ⟹ 0:36`): *a semiperfect ring whose right ideals
form a distributive lattice and which has ACC on principal left ideals is symmetric.* -/
@[dart_ring_theorem]
theorem T_101153 : P_25 R ∧ P_104.right R ∧ P_88.left R → P_36 R := fun ⟨h25, hd, h88⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_36).mpr
    (SemiperfectDistACCP.P_36_left (R := Rᵐᵒᵖ) (P_25.symmetric h25) hd
      (RingProperty.right_op_of_left R h88))

/-- The mirror of **T_101153**: *semiperfect ∧ left distributive ∧ right ACCP ⟹ symmetric.* -/
theorem T_101153_mirror : P_25 R ∧ P_104.left R ∧ P_88.right R → P_36 R :=
  fun ⟨h25, hd, h88⟩ => SemiperfectDistACCP.P_36_left h25 hd h88

end DartLean
