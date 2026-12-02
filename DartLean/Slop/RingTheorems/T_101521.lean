module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101521` — left distributive ∧ left linearly compact ⟹ 2-primal

**Statement.**  *"ring is distributive on the left AND ring is linearly compact on the left ===>
ring is 2-primal"* (`T_101521/LOG.yaml`, `symmetric: false`, so the mirror applies too).

**Proof** (no published source is known).  We prove more: *every* prime ideal `P` is completely
prime.  Put `S = R ⧸ P`.

1. `S` is left distributive (`distrib_quot`), left linearly compact
   (`IsLinearlyCompact.quotient`) and prime, and nontrivial since `P ≠ ⊤`.
2. `S` is semiperfect (`p25_of_isLinearlyCompact`), so `1` is a sum of finitely many orthogonal
   local idempotents.  Idempotents of a left distributive ring are central (`idem_comm`), and in a
   prime ring a central idempotent `e` has `e S (1 - e) = 0`, so `e ∈ {0, 1}`.  A local
   idempotent is nonzero, hence equals `1`, and `S` is a local ring.
3. A local left distributive ring is left chain (`P_76_left_of_local`).
4. A left chain, semiprime, left linearly compact ring is a domain by the opposite of `SerialSemiprimeSI.isDomain_of_chain_semiprime_LC`.

Hence `S` is a domain, i.e. `P` is completely prime; in particular every minimal prime is. -/

namespace T101521

variable {R : Type u} [Ring R]

/-- In a left distributive, left linearly compact ring, every prime ideal is completely prime. -/
theorem isPrime_of_isPrimeIdeal (hd : P_104.left R) (hlc : P_170.left R) {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) : P.asIdeal.IsPrime := by
  classical
  set I := P.asIdeal
  let S := R ⧸ I
  have hmk : ∀ x : R, Ideal.Quotient.mk I x = 0 ↔ x ∈ P := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have hItop : I ≠ ⊤ := (asIdeal_ne_top_iff P).mpr hP.1
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hItop
  -- `S` is a prime ring.
  have hprime : ∀ a b : S, (∀ r : S, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hmk, hmk]
    refine hP.2 a b fun r => ?_
    rw [← hmk, map_mul, map_mul]
    exact hab _
  have hdS : P_104.left S := DistributiveNoetherianDuo.distrib_quot hd I
  have hlcS : P_170.left S := IsLinearlyCompact.quotient hlc I
  -- `S` is local.
  obtain ⟨n, ε, hε, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25
    (p25_of_isLinearlyCompact (R := S) hlcS)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have hs := hε.complete
      simp at hs
    · exact h
  let i : Fin n := ⟨0, hn⟩
  have hei : ε i = 1 := by
    have hid := (hloc i).isIdempotentElem
    have hz : ∀ r : S, ε i * r * (1 - ε i) = 0 := fun r => by
      rw [DistributiveHelpers.idem_comm hdS hid r, mul_assoc, mul_sub, mul_one, hid.eq, sub_self,
        mul_zero]
    rcases hprime _ _ hz with h | h
    · exact absurd h (hloc i).ne_zero
    · exact (sub_eq_zero.mp h).symm
  have hloc1 := hloc i
  rw [hei] at hloc1
  have : IsLocalRing S := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rcases hloc1.mem_jacobson_or_isUnit a (one_mul a) (mul_one a) with hJ | ⟨b, -, -, hab, hba⟩
    · right
      have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ (-1)
      simpa [sub_eq_add_neg] using this
    · exact Or.inl ⟨⟨a, b, hab, hba⟩, rfl⟩
  -- `S` is left chain, semiprime and left linearly compact, hence a domain.
  have h76 : P_76.left S := DistributiveCrossNoeth.P_76_left_of_local hdS
  have h11 : P_11 S := fun a ha => (hprime a a ha).elim id id
  have hdom : IsDomain S := (P_8.symmetric_iff S).mpr
    (SerialSemiprimeSI.isDomain_of_chain_semiprime_LC Sᵐᵒᵖ
      (RingProperty.right_op_of_left S h76) (P_11.symmetric h11)
      (RingProperty.right_op_of_left S hlcS))
  refine ⟨hItop, fun {x y} hxy => ?_⟩
  have h0 : Ideal.Quotient.mk I x * Ideal.Quotient.mk I y = 0 := by
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hxy
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mp h)

end T101521

/-- **T_101521**: a left distributive, left linearly compact ring is 2-primal. -/
@[dart_ring_theorem]
theorem T_101521 (R : Type u) [Ring R] : P_104.left R ∧ P_170.left R → P_34 R :=
  fun ⟨hd, hlc⟩ _ hP => T101521.isPrime_of_isPrimeIdeal hd hlc hP.1

/-- Mirror of **T_101521**: a right distributive, right linearly compact ring is 2-primal. -/
theorem T_101521_right (R : Type u) [Ring R] : P_104.right R ∧ P_170.right R → P_34 R := by
  rintro ⟨hd, hlc⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_34).mpr (T_101521 Rᵐᵒᵖ ⟨hd, hlc⟩)

end DartLean
