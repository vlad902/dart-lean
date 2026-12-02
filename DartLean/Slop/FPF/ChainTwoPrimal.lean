module

public import DartLean.Slop.FPF.ChainTwoPrimal.FPFCompactness
public import DartLean.Slop.FPF.ChainTwoPrimal.PrimeDescent
public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import DartLean.Slop.RingTheorems.T_602

@[expose] public section

/-! # Right chain left FPF rings are 2-primal

A nilpotent outside a minimal prime supplies a detector that strictly grows a
left annihilator when a principal direction is chosen sufficiently small.
Left FPF gives a common point for the resulting coset chains, which rules out
a nonzero square-zero element in the prime quotient by principal coset descent.

The proof combines ingredients from the chain-ring literature with the FPF graph
argument. A search found no published source for this implication itself.
-/

namespace DartLean

open MulOpposite FibredChain ChainTwoPrimal

universe u

variable {R : Type u} [Ring R]

private theorem rChain_of_rightChain (hc : P_76.right R) : RChain R := by
  intro a b
  rcases hc (Ideal.span {op a}) (Ideal.span {op b}) with h | h
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    exact Or.inl ⟨r.unop, (congrArg unop hr).symm⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    exact Or.inr ⟨r.unop, (congrArg unop hr).symm⟩

theorem ChainFPF.twoPrimal (hcR : P_76.right R) (hfpf : P_79.left R) : P_34 R := by
  classical
  intro Q hQ
  let T := R ⧸ Q.asIdeal
  let f : R →+* T := Ideal.Quotient.mk Q.asIdeal
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hf0 {a : R} : f a = 0 ↔ a ∈ Q := by
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf1 : f 1 ≠ 0 := fun h => hQ.1.1 (TwoSidedIdeal.eq_top Q (hf0.mp h))
  have : Nontrivial T := ⟨⟨f 1, 0, hf1⟩⟩
  have hc := rChain_of_rightChain hcR
  have hcT : RChain T := by
    intro a b
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    rcases hc a b with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨f r, by rw [← map_mul, ← hr]⟩
    · exact Or.inr ⟨f r, by rw [← map_mul, ← hr]⟩
  have : IsLocalRing T := T_602 (SerialSemiprimeSI.P_76_right_of_rc hcT)
  have : Nontrivial R := ⟨⟨1, 0, fun h => hf1 (by rw [h, map_zero])⟩⟩
  have : IsLocalRing R := T_602 hcR
  have primeT (a b : T) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ r, a * r * b ≠ 0 := by
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    by_contra! h
    rcases hQ.1.2 a b (fun r => hf0.mp (by simpa only [map_mul] using h (f r))) with h' | h'
    · exact ha (hf0.mpr h')
    · exact hb (hf0.mpr h')
  apply isPrime_of_sq hc hQ.1.1
  intro c hc2
  by_contra hcQ
  have hnil : IsNilpotent c := by
    have hcTnil : IsNilpotent (f c) := ⟨2, by rw [pow_two, ← map_mul, hf0.mpr hc2]⟩
    obtain ⟨n, hn⟩ := hcTnil
    have hn' : c ^ n ∈ Q := hf0.mp (by rwa [map_pow])
    obtain ⟨m, hm⟩ := isNilpotent_of_mem_minimal hc hQ hn'
    exact ⟨n * m, by rwa [pow_mul]⟩
  let lift (a : T) : R := (hf a).choose
  have hLift (a : T) : f (lift a) = a := (hf a).choose_spec
  -- Every principal right ideal with nonzero image contains the prime ideal.
  have principal_lift {a b : R} (hb : f b ≠ 0)
      (hab : ∃ r, f a = f b * r) : ∃ r, a = b * r := by
    obtain ⟨r, hr⟩ := hab
    obtain ⟨s, hs⟩ := hf r
    have hd : a - b * s ∈ Q := hf0.mp (by rw [map_sub, map_mul, hs, hr, sub_self])
    obtain ⟨z, hz⟩ := eq_mul_of_not_mem hc (fun h => hb (hf0.mpr h)) hd
    exact ⟨z + s, by rw [mul_add, ← hz, sub_add_cancel]⟩
  let height (a : T) : Ideal R := leftAnnihilator {lift a}
  have liftDirection {a b : T} (hb : b ≠ 0) (h : ∃ r, a = b * r) :
      ∃ r, lift a = lift b * r :=
    principal_lift (by rwa [hLift]) (by simpa only [hLift] using h)
  have mono {a b : T} (ha : a ≠ 0) (h : ∃ r, a = b * r) : height b ≤ height a := by
    have hb : b ≠ 0 := by rintro rfl; obtain ⟨r, hr⟩ := h; exact ha (by rw [hr, zero_mul])
    obtain ⟨r, hr⟩ := liftDirection hb h
    rw [show height a = leftAnnihilator {lift a} from rfl, hr]
    exact leftAnnihilator_singleton_le_mul_right _ _
  have compact {ι : Type u} (w z : ι → T) (hz : ∀ i, z i ≠ 0)
      (hchain : ∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i))
      (hnext : ∀ i, ∃ j, CosetLE (w j) (z j) (w i) (z i) ∧ height (z i) < height (z j)) :
      ∃ y, ∀ i, ∃ r, y - w i = z i * r := by
    have liftCoset {i j : ι} (h : CosetLE (w i) (z i) (w j) (z j)) :
        CosetLE (lift (w i)) (lift (z i)) (lift (w j)) (lift (z j)) := by
      refine ⟨principal_lift (show f (lift (z j)) ≠ 0 from (hLift (z j)).symm ▸ hz j) ?_, liftDirection (hz j) h.2⟩
      simpa only [map_sub, hLift] using h.1
    obtain ⟨y, hy⟩ := ChainFPF.compact_of_strict hc hfpf (lift ∘ w) (lift ∘ z)
      (fun i j => (hchain i j).imp liftCoset liftCoset) (fun i => by
        obtain ⟨j, hj, hj'⟩ := hnext i
        exact ⟨j, liftCoset hj, hj'⟩)
    refine ⟨f y, fun i => ?_⟩
    obtain ⟨r, hr⟩ := hy i
    exact ⟨f r, by simpa only [Function.comp_apply, map_sub, map_mul, hLift] using congrArg f hr⟩
  refine ChainFPF.false_of_squareZero height hcT primeT (fun ha h => mono ha h) ?_
    (fun w z hz hch hn => compact w z hz hch hn) (fun h => hcQ (hf0.mp h))
    (by rw [← map_mul, hf0.mpr hc2])
  intro z hz
  have hz0 : lift z ≠ 0 := fun h => hz (by rw [← hLift z, h, map_zero])
  have hzQ : lift z ∉ Q := fun h => hz (by rw [← hLift z, hf0.mpr h])
  -- Find the last nonzero layer c^j RZ, and choose a unit witnessing that it is nonzero.
  obtain ⟨n, hn⟩ := hnil
  let kills (n : ℕ) := ∀ r : R, c ^ n * r * lift z = 0
  have hex : ∃ n, kills n := ⟨n, by simp [kills, hn]⟩
  let k := Nat.find hex
  have hk : kills k := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h => hz0 (by simpa [h] using hk 1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hj' : ¬ kills j := Nat.find_min hex (by omega)
  obtain ⟨r, hr⟩ : ∃ r : R, c ^ j * r * lift z ≠ 0 := not_forall.mp hj'
  obtain ⟨U, hU⟩ : ∃ U : Rˣ, c ^ j * (U : R) * lift z ≠ 0 := by
    rcases IsLocalRing.isUnit_or_mem_jacobson r with ⟨U, rfl⟩ | h
    · exact ⟨U, hr⟩
    by_cases h₁ : c ^ j * lift z = 0
    · obtain ⟨U, hU⟩ := (mem_jacobson_iff_isUnit.mp h 1 1)
      refine ⟨U, ?_⟩
      simpa only [hU, one_mul, mul_one, mul_add, add_mul, h₁, zero_add] using hr
    · exact ⟨1, by simpa using h₁⟩
  obtain ⟨r', hr'⟩ : ∃ r' : R, c * r' * lift z ∉ Q := by
    by_contra! h
    exact (hQ.1.2 c (lift z) h).elim hcQ hzQ
  -- This direction is nonzero modulo Q and its lift is killed by c^j U.
  let d := (↑U⁻¹ : R) * (c * r' * lift z)
  have hdQ : d ∉ Q := fun h => hr' (by
    simpa only [d, Units.mul_inv_cancel_left] using Q.mul_mem_left U d h)
  let x := c ^ j * (U : R)
  have hx : x * lift z ≠ 0 := hU
  have hxd : x * d = 0 := by
    rw [show x * d = c ^ (j + 1) * r' * lift z by
      simp only [x, d, mul_assoc, Units.mul_inv_cancel_left, pow_succ]]
    simpa only [hj] using hk r'
  have hd0 : f d ≠ 0 := fun h => hdQ (hf0.mp h)
  have hdz : ∃ r, f d = z * r := by
    refine (hcT z (f d)).resolve_left ?_
    intro h
    obtain ⟨r, hr⟩ := principal_lift hd0 (by simpa only [hLift] using h : ∃ r, f (lift z) = f d * r)
    exact hx (by rw [hr, ← mul_assoc, hxd, zero_mul])
  refine ⟨f d, hd0, fun a ha had => lt_of_le_of_ne ?_ ?_⟩
  · obtain ⟨s, hs⟩ := had
    obtain ⟨r, hr⟩ := hdz
    exact mono ha ⟨r * s, by rw [hs, hr, mul_assoc]⟩
  · obtain ⟨r, hr⟩ := principal_lift (a := lift a) hd0 (by simpa only [hLift] using had)
    intro h
    have hxa : x ∈ height a := mem_leftAnnihilator_singleton.mpr (by rw [hr, ← mul_assoc, hxd, zero_mul])
    exact hx (mem_leftAnnihilator_singleton.mp (show x ∈ height z from h.symm ▸ hxa))

end DartLean
