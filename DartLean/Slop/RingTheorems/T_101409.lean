module

public import DartLean.Slop.RingTheorems.T_101409.FiniteLayer
public import DartLean.Slop.RingTheorems.T_101409.Pierce
public import DartLean.Slop.RingTheorems.T_27
public import DartLean.Slop.Framework.QuotientCorrespondence

@[expose] public section

namespace DartLean

/-! # Right distributivity, left coherence and a nilpotent radical give left Ore in PI rings

Left coherence gives finitely generated annihilators in the ring. Via the uniform right power
equation these give Rickart support in the reduced top. The Pierce stalks then have domain tops.
On each stalk, a regular element divides the terminal radical layer on the right by the
normalizing-power argument. On the nonterminal layers, complementary annihilators give finite
left rank, so injective right multiplication is also surjective. Patching gives right division of
the radical and lifts a left power denominator from the reduced top.

The proof combines these arguments for the mixed-sided coherent case. The distributive PI domain
step is Tuganbaev's normalizing-power argument; no published source for the mixed-sided
implication is known.
-/

open CoherentPIRadical

universe u

variable {R : Type u} [Ring R]

namespace CoherentPIRadical

private theorem right_divides_stalk (J : TwoSidedIdeal R) (hdom : IsDomain J.ringCon.Quotient)
    (hd : P_104.right R) (hpi : P_51 R) (hfg : ∀ x : R, (leftAnnihilator {x}).FG)
    {n : ℕ} (hJ : J.asIdeal ^ (n + 1) = ⊥) (s : R) (hs : s ∈ nonZeroDivisors R)
    (p : R) (hp : p ∈ J) : ∃ v ∈ J, v * s = p := by
  let P := J.asIdeal
  have : IsDomain (R ⧸ P) := (DartLean.TwoSidedIdeal.ringConQuotientRingEquiv J).symm.injective.isDomain
    (DartLean.TwoSidedIdeal.ringConQuotientRingEquiv J).symm
  let H : DomainLayers P := ⟨hd, hpi, hfg, fun _ => isNilpotent_of_power_eq_bot J hJ⟩
  have hsP : s ∉ P := by
    intro h
    obtain ⟨m, hm⟩ := H.nil s h
    have h0 : (1 : R) = 0 := (mem_nonZeroDivisors_iff.mp (pow_mem hs m)).2 1
      (by rw [hm, mul_zero])
    exact (one_ne_zero : (1 : R ⧸ P) ≠ 0) (by simpa using congrArg (Ideal.Quotient.mk P) h0)
  by_cases hmax : P.IsMaximal
  · have htop : P ⊔ Ideal.span {s} = ⊤ := hmax.out.2 _
      (lt_of_le_of_ne le_sup_left fun he =>
        hsP (he ▸ (show s ∈ P ⊔ Ideal.span {s} from
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))))
    obtain ⟨a, ha, b, hb, hsum⟩ := Submodule.mem_sup.mp
      (show (1 : R) ∈ P ⊔ Ideal.span {s} by rw [htop]; exact Submodule.mem_top)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    obtain ⟨w, hw⟩ := (H.nil a ha).isUnit_one_sub
    have hws : (↑w⁻¹ * r) * s = 1 := by
      rw [mul_assoc, show r * s = 1 - a by rw [← hsum]; abel, ← hw, Units.inv_mul]
    exact ⟨p * (↑w⁻¹ * r), J.mul_mem_right _ _ hp, by rw [mul_assoc, hws, mul_one]⟩
  have hE : ∃ k, P ^ (k + 1) = ⊥ := ⟨n, hJ⟩
  let h := Nat.find hE
  have hh : P ^ (h + 1) = ⊥ := Nat.find_spec hE
  by_cases hh0 : h = 0
  · have hp0 : p = 0 := by
      have hp' : p ∈ P := hp
      rw [hh0, Nat.zero_add, Submodule.pow_one] at hh
      rwa [hh, Submodule.mem_bot] at hp'
    exact ⟨0, J.zero_mem, by simp [hp0]⟩
  have hn : P ^ h ≠ ⊥ := by
    intro hz
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hh0
    exact (Nat.find_min hE
      (show k < h by omega)) (by rw [show k + 1 = h from hk.symm]; exact hz)
  have hsurj (i : ℕ) (hih : i ≤ h) :
      0 < i → ∀ x ∈ P ^ i, ∃ v ∈ P ^ i, v * s = x := by
    induction hih using Nat.decreasingInduction with
    | self =>
        intro hi x hx
        exact H.right_surjective_terminal hi hh hn hmax s hs x hx
    | of_succ i hih ih =>
        intro hi x hx
        obtain ⟨y, hy, hdef⟩ := H.right_surjective_layer hn hh hi (by omega) hmax hsP x hx
        obtain ⟨z, hz, hzs⟩ := ih (by omega) (x - y * s) hdef
        exact ⟨y + z, add_mem hy (Ideal.pow_le_pow_right (by omega) hz), by
          rw [add_mul, hzs]; abel⟩
  obtain ⟨v, hv, hvs⟩ := hsurj 1 (by omega) Nat.one_pos p (by rwa [Submodule.pow_one])
  exact ⟨v, by rwa [Submodule.pow_one] at hv, hvs⟩

/-- The nilpotent ideal in the proof can be any ideal with reduced quotient. -/
theorem left_ore_of_nilpotent_of_reduced_top (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] (hd : P_104.right R) (hpi : P_51 R)
    (hcoh : P_87.left R) {n : ℕ} (hP : P.asIdeal ^ (n + 1) = ⊥) : P_94.left R := by
  have hpiQ := P51.P_51_of_surjective P.ringCon.mk' P.ringCon.mk'_surjective hpi
  refine left_ore_of_surjective_mul_right P hd hpiQ fun s hs x hx => ?_
  exact right_surjective_of_domain_stalks P hd hpi hcoh hP
    (fun J hdom hd hpi hfg hJ => right_divides_stalk J hdom hd hpi hfg hJ) s hs x hx

end CoherentPIRadical

/-- A right distributive left coherent PI ring with nilpotent Jacobson radical is left Ore. -/
@[dart_ring_theorem]
theorem T_101409 :
    P_104.right R ∧ P_51 R ∧ P_87.left R ∧ P_21 R → P_94.left R := by
  rintro ⟨hd, hpi, hcoh, n, hn⟩
  let P := (Ring.jacobson R).toTwoSided
  let A := P.ringCon.Quotient
  have hP : P.asIdeal = Ring.jacobson R := Ideal.asIdeal_toTwoSided _
  have hker : RingHom.ker P.ringCon.mk' = Ring.jacobson R := by
    rw [← hP]
    ext x
    exact MarkovMaxPI.mk'_eq_zero_iff P x
  have h6 : P_6 A := by
    change Ring.jacobson A = ⊥
    let : RingHomSurjective P.ringCon.mk' := ⟨P.ringCon.mk'_surjective⟩
    rw [← Ring.map_jacobson_of_ker_le (f := P.ringCon.mk') hker.le]
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
    rw [Submodule.mem_bot]
    change P.ringCon.mk' r = 0
    exact RingHom.mem_ker.mp (hker.ge hr)
  have hpiQ := P51.P_51_of_surjective P.ringCon.mk' P.ringCon.mk'_surjective hpi
  have hdQ := PIRDistributive.P_104_right_of_surjective P.ringCon.mk' P.ringCon.mk'_surjective hd
  have hsp : P_11 A := T_27 h6
  have hdl : P_104.left A := T_101191 ⟨hsp, hpiQ, hdQ⟩
  let : IsReduced A := (T_224.mp ⟨hdl, (T_100188_both hsp hpiQ).1⟩).2
  apply left_ore_of_nilpotent_of_reduced_top P hd hpi hcoh (n := n)
  rw [hP, Ideal.IsTwoSided.pow_add, Submodule.pow_one, hn, Submodule.zero_eq_bot, Ideal.bot_mul]

/-- The opposite-ring form of `T_101409`. -/
theorem T_101409_right :
    P_104.left R ∧ P_51 R ∧ P_87.right R ∧ P_21 R → P_94.right R := by
  rintro ⟨hd, hpi, hcoh, hnil⟩
  exact T_101409 (R := Rᵐᵒᵖ)
    ⟨RingProperty.right_op_of_left R hd, P_51.symmetric hpi, hcoh, P_21.symmetric hnil⟩

end DartLean
