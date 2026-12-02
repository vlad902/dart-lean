module

public import DartLean.Slop.RingTheorems.T_100470
public import DartLean.Slop.RingTheorems.T_100473
public import DartLean.Slop.RingTheorems.T_100691
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_7.Def

@[expose] public section

/-! # Strong π-regularity and regular top from NI, Rickart and co-Hopfianity

This strengthens the proposed Baer, nilpotent-radical rule to use same-side Rickart and
opposite-side T-nilpotent radical. It adds strong π-regularity to the conclusion.

Let eₖ generate the left annihilator of aᵏ. If yaᵏ⁺¹ vanishes, then
yaᵏ = y((1 − eₖ)aeₖ)aᵏ⁻¹. The middle factor is square-zero and belongs to the Jacobson
radical by NI. Iterating produces a reversed product of radical elements. Right
T-nilpotence therefore makes the left annihilators stabilize. Left co-Hopfianity makes
aⁿ + eₙ a unit at a stationary index, yielding strong π-regularity. An NI strongly
π-regular ring has regular top.

No published source for this rule is known.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

namespace T101671

private theorem leftAnnihilator_eq_span (h : P_72.left R) (a : R) :
    ∃ e : R, IsIdempotentElem e ∧ leftAnnihilator {a} = Ideal.span {e} := by
  apply (P7.isCompl_iff_eq_span _).mp
  have hker : leftAnnihilator ({a} : Set R) = LinearMap.ker (LinearMap.mulRight R a) := by
    ext x
    simp [mem_leftAnnihilator]
  rw [hker]
  exact h a

/-- Opposite-side T-nilpotence bounds the power kernels of each element. -/
private theorem powerKernel_stabilizes (hRickart : P_72.left R) (hNI : P_33 R)
    (hT : P_97.right R) (a : R) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : R, x * a ^ (n + 1) = 0 → x * a ^ n = 0 := by
  classical
  choose e he hspan using fun n : ℕ => leftAnnihilator_eq_span hRickart (a ^ n)
  have hekill (n : ℕ) : e n * a ^ n = 0 :=
    mem_leftAnnihilator_singleton.mp (hspan n ▸ Ideal.mem_span_singleton_self (e n))
  let z (n : ℕ) := (1 - e n) * a * e n
  have hz (n : ℕ) : z n ∈ Ring.jacobson R := by
    apply NITNilTwoPrimal.mem_jacobson_of_isNilpotent hNI
    refine ⟨2, ?_⟩
    have hz0 : e n * (1 - e n) = 0 := by simp [mul_sub, (he n).eq]
    rw [pow_two]
    calc z n * z n = ((1 - e n) * a) * (e n * (1 - e n)) * a * e n := by
          dsimp [z]
          noncomm_ring
      _ = 0 := by simp [hz0]
  have key (n : ℕ) (x : R) (hx : x * a ^ (n + 1 + 1) = 0) :
      x * a ^ (n + 1) = x * z (n + 1) * a ^ n ∧
        x * z (n + 1) * a ^ (n + 1) = 0 := by
    have hxa : x * (1 - e (n + 1)) * a * a ^ (n + 1) = 0 := by
      have hnext : e (n + 1) * a ^ (n + 1 + 1) = 0 := by
        rw [pow_succ, ← mul_assoc, hekill, zero_mul]
      rw [mul_assoc, ← pow_succ', mul_sub, sub_mul, mul_one, hx, mul_assoc x, hnext,
        mul_zero, sub_zero]
    have hmem := mem_leftAnnihilator_singleton.mpr hxa
    rw [hspan, Ideal.mem_span_singleton'] at hmem
    obtain ⟨b, hb⟩ := hmem
    have hfix : x * (1 - e (n + 1)) * a * e (n + 1) = x * (1 - e (n + 1)) * a := by
      rw [← hb, mul_assoc, (he _).eq]
    have heq : x * z (n + 1) = x * (1 - e (n + 1)) * a := by
      rw [show x * z (n + 1) = x * (1 - e (n + 1)) * a * e (n + 1) by
        dsimp [z]; noncomm_ring, hfix]
    refine ⟨?_, by rwa [heq]⟩
    rw [heq, mul_assoc, ← pow_succ', mul_sub, sub_mul, mul_one, mul_assoc x, hekill,
      mul_zero, sub_zero]
  let q (n : ℕ) : R := unop (List.ofFn (fun i : Fin n => op (z (i.val + 1)))).prod
  have q_succ (n : ℕ) : q (n + 1) = z (n + 1) * q n := by
    dsimp [q]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton, unop_mul]
    rfl
  have product_eq (n : ℕ) (x : R) (hx : x * a ^ (n + 1) = 0) :
      x * a ^ n = x * q n := by
    induction n generalizing x with
    | zero => simp [q]
    | succ n ih =>
      obtain ⟨hstep, hkill⟩ := key n x hx
      rw [hstep, ih _ hkill, q_succ, mul_assoc]
  obtain ⟨n, hn⟩ := hT (fun i => op (z (i + 1))) fun i =>
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hz _)
  have hzero : q (n + 1) = 0 := congrArg unop hn
  exact ⟨n + 1, n.succ_pos, fun x hx => by rw [product_eq _ x hx, hzero, mul_zero]⟩

private theorem stronglyPiRegular (hRickart : P_72.left R) (hC : P_83.left R) (hNI : P_33 R)
    (hT : P_97.right R) : P_45 R := by
  apply (SymmetricRingProperty.symmetric_iff R P_45).mpr
  intro t
  let a := t.unop
  obtain ⟨n, hn, hstable⟩ := powerKernel_stabilizes hRickart hNI hT a
  obtain ⟨e, he, hspan⟩ := leftAnnihilator_eq_span hRickart (a ^ n)
  have hekill : e * a ^ n = 0 :=
    mem_leftAnnihilator_singleton.mp (hspan ▸ Ideal.mem_span_singleton_self e)
  have hstable' (k : ℕ) (x : R) (hx : x * a ^ (n + k) = 0) : x * a ^ n = 0 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      apply hstable
      have hstep : x * a * a ^ (n + k) = 0 := by
        rw [mul_assoc, ← pow_succ']
        exact hx
      simpa only [mul_assoc, ← pow_succ'] using ih (x * a) hstep
  have hreg (x : R) (hx : x * (a ^ n + e) = 0) : x = 0 := by
    have hxnn : x * a ^ (n + n) = 0 := by
      have hh := congrArg (· * a ^ n) hx
      simpa only [mul_add, add_mul, mul_assoc, hekill, mul_zero, add_zero, zero_mul,
        ← pow_add] using hh
    have hxn := hstable' n x hxnn
    have hxe : x * e = 0 := by simpa [mul_add, hxn] using hx
    have hmem := mem_leftAnnihilator_singleton.mpr hxn
    rw [hspan, Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, rfl⟩ := hmem
    simpa only [mul_assoc, he.eq] using hxe
  obtain ⟨u, hu⟩ := hC _ hreg
  have hpow : a ^ n = (↑u⁻¹ : R) * a ^ (n + n) := by
    rw [pow_add]
    calc a ^ n = (↑u⁻¹ : R) * ↑u * a ^ n := by rw [Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : R) * (a ^ n * a ^ n) := by rw [hu, mul_assoc, add_mul, hekill, add_zero]
  refine ⟨n, op ((↑u⁻¹ : R) * a ^ (n - 1)), hn, ?_⟩
  apply unop_injective
  change a ^ n = ((↑u⁻¹ : R) * a ^ (n - 1)) * a ^ (n + 1)
  rw [mul_assoc, ← pow_add, show n - 1 + (n + 1) = n + n by omega]
  exact hpow

end T101671

/-- **T_101671.** A left Rickart, left co-Hopfian NI ring with right T-nilpotent radical is
strongly π-regular and has regular top. -/
@[dart_ring_theorem]
theorem T_101671 :
    P_72.left R ∧ P_83.left R ∧ P_97.right R ∧ P_33 R → P_31 R ∧ P_45 R := by
  rintro ⟨hR, hC, hT, hNI⟩
  have h45 := T101671.stronglyPiRegular hR hC hNI hT
  have hQD := WeiNI.P_96_left_of_P_33_of_P_46 hNI (T_125 h45)
  exact ⟨AbelianQDStronglyPiRegular.P_31_of_P_96_left_of_P_45 hQD h45, h45⟩

theorem T_101671_right :
    P_72.right R ∧ P_83.right R ∧ P_97.left R ∧ P_33 R → P_31 R ∧ P_45 R := by
  rintro ⟨hR, hC, hT, hNI⟩
  have h := T_101671 (R := Rᵐᵒᵖ)
    ⟨hR, hC, P_97.well_defined (RingEquiv.opOp R) hT, P_33.symmetric hNI⟩
  exact ⟨(SymmetricRingProperty.symmetric_iff R P_31).mpr h.1,
    (SymmetricRingProperty.symmetric_iff R P_45).mpr h.2⟩

end DartLean
