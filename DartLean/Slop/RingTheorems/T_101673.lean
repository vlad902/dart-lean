module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.RingTheorems.T_100473
public import DartLean.Slop.RingTheorems.T_100470
public import DartLean.Slop.RingProperties.P_33.Def

@[expose] public section

namespace DartLean

/-! # Strong π-regularity of left FI-injective NI rings with nilpotent radical

If `ya^m = 0`, project onto the finitely generated left ideal spanned by the orbit of
`y` under right multiplication by `a`. The resulting multiplier `c` acts as the identity
on this ideal and kills a disjoint ideal whose sum with it is essential. Thus `(ca)^m` kills the essential sum
and belongs to the Jacobson radical. A uniform bound on the index of nilpotents then
bounds the power of `a` killing `y`. Principal injectivity turns this into strong
π-regularity. In the NI case this also yields a regular Jacobson quotient.
No published source was found for this projection argument. Nicholson–Yousif, *Quasi-Frobenius
Rings*, Theorem 5.14, supplies the singular-ideal step.
-/

namespace FIOrbit

variable {R : Type*} [Ring R]

/-- In a left FI-injective ring whose nilpotents have bounded index and whose radical is nil,
left annihilators of powers stabilize at a uniform exponent. -/
theorem p45_of_bounded_nilpotents (hfi : P_108.left R)
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) {d : ℕ}
    (hd : ∀ x : R, IsNilpotent x → x ^ d = 0) : P_45 R := by
  classical
  have hpi := T_160 hfi
  intro a
  refine ⟨d + 1, ?_⟩
  obtain ⟨b, hb⟩ := (P_95_iff R).mp hpi (a ^ (d + 1 + 1)) (a ^ (d + 1)) fun y hy => by
    let m := d + 1 + 1
    let s : Set R := (fun i : Fin m => y * a ^ i.val) '' Set.univ
    let L : Ideal R := Ideal.span s
    have hgen (i : ℕ) (hi : i < m) : y * a ^ i ∈ L :=
      Ideal.subset_span ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
    have hyL : y ∈ L := by simpa using hgen 0 (by dsimp [m]; omega)
    have hstable (z : R) (hz : z ∈ L) : z * a ∈ L := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, -, rfl⟩ := hz
        rw [mul_assoc, ← pow_succ]
        by_cases hi : i.val + 1 < m
        · exact hgen _ hi
        · rw [show i.val + 1 = m by have := i.isLt; omega, hy]
          exact L.zero_mem
      | zero => rw [zero_mul]; exact L.zero_mem
      | add x z _ _ hx hz => rw [add_mul]; exact L.add_mem hx hz
      | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact L.smul_mem r hx
    have hkill : L ≤ leftAnnihilator ({a ^ m} : Set R) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, -, rfl⟩
      change y * a ^ i.val ∈ leftAnnihilator ({a ^ m} : Set R)
      rw [mem_leftAnnihilator_singleton, mul_assoc, ← pow_add, add_comm, pow_add,
        ← mul_assoc, hy, zero_mul]
    obtain ⟨K, hdisj, hess⟩ := exists_disjoint_sup_essential L
    obtain ⟨c, hcK, hcL⟩ := FIInjective.exists_mul_of_disjoint hfi hdisj.symm
      (Submodule.fg_span (Set.toFinite s))
    have hpow (z : R) (hz : z ∈ L) (n : ℕ) : z * (c * a) ^ n = z * a ^ n := by
      induction n generalizing z with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← mul_assoc, ← mul_assoc, hcL z hz,
          ih (z * a) (hstable z hz), mul_assoc, ← pow_succ']
    have hrad : (c * a) ^ m ∈ Ring.jacobson R := by
      refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi
        (hess.mono fun z hz => mem_leftAnnihilator_singleton.mpr ?_)
      obtain ⟨l, hl, k, hk, rfl⟩ := Submodule.mem_sup.mp hz
      rw [add_mul, hpow l hl, mem_leftAnnihilator_singleton.mp (hkill hl), pow_succ' _ (d + 1),
        ← mul_assoc, ← mul_assoc, hcK k hk, zero_mul, zero_mul, add_zero]
    obtain ⟨n, hn⟩ := hJ _ hrad
    have hc : (c * a) ^ d = 0 := hd _ ⟨m * n, by rw [pow_mul, hn]⟩
    rw [pow_succ, ← mul_assoc, ← hpow y hyL, hc, mul_zero, zero_mul]
  exact ⟨b, Nat.succ_pos _, hb⟩

/-- A nilpotent radical converts a uniform bound modulo the radical into a bound in the ring. -/
theorem p45_of_pow_mem_jacobson (hfi : P_108.left R) (hJ : P_21 R) {d : ℕ}
    (hd : ∀ x : R, IsNilpotent x → x ^ d ∈ Ring.jacobson R) : P_45 R := by
  obtain ⟨n, hn⟩ := (hJ : IsNilpotent (Ring.jacobson R))
  have hpow (x : R) (hx : x ∈ Ring.jacobson R) : x ^ n = 0 := by
    have := Ideal.pow_mem_pow hx n
    rwa [show Ring.jacobson R ^ n = ⊥ from hn, Ideal.mem_bot] at this
  refine p45_of_bounded_nilpotents hfi (fun x hx => ⟨n, hpow x hx⟩)
    (d := d * n) fun x hx => ?_
  rw [pow_mul]
  exact hpow _ (hd x hx)

end FIOrbit

variable {R : Type*} [Ring R]

/-- Left FI-injective NI rings with nilpotent radical are strongly π-regular with regular top. -/
@[dart_ring_theorem]
theorem T_101673 : P_108.left R ∧ P_33 R ∧ P_21 R → P_45 R ∧ P_31 R := by
  rintro ⟨hfi, hni, hJ⟩
  have h45 := FIOrbit.p45_of_pow_mem_jacobson hfi hJ (d := 1) fun x hx => by
    rw [pow_one]
    exact TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun r => hni.2.1 x r hx
  have hqd := WeiNI.P_96_left_of_P_33_of_P_46 hni (T_125 h45)
  exact ⟨h45, AbelianQDStronglyPiRegular.P_31_of_P_96_left_of_P_45 hqd h45⟩

/-- Right-handed form of the FI-injective NI rule. -/
theorem T_101673_mirror : P_108.right R ∧ P_33 R ∧ P_21 R → P_45 R ∧ P_31 R := by
  rintro ⟨hfi, hni, hJ⟩
  obtain ⟨h45, h31⟩ := T_101673 (R := Rᵐᵒᵖ) ⟨hfi, P_33.symmetric hni, P_21.symmetric hJ⟩
  exact ⟨(P_45.symmetric_iff R).mpr h45, (P_31.symmetric_iff R).mpr h31⟩

end DartLean
