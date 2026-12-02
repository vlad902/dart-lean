module

public import DartLean.Slop.Distributive.PowerDenominator
public import DartLean.Slop.FPF.FPFAdicLeading
public import DartLean.Slop.RingTheorems.T_101191

@[expose] public section

namespace DartLean.CoherentPIRadical

/-! # Adic layers over a distributive PI domain

Surjectivity of outsider left multiplication and distributivity of the right ideal lattice
make all nonterminal layers torsion-free on the right, with common nonzero right multiples.
-/

open _root_.TwoSidedIdeal

universe u

variable {R : Type u} [Ring R]

theorem right_split (hd : P_104.right R) (x y : R) :
    ∃ e a b : R, x * e = y * a ∧ y * (1 - e) = x * b := by
  obtain ⟨e, a, b, h₁, h₂⟩ := DistributiveHelpers.exists_stephenson
    (R := Rᵐᵒᵖ) hd (MulOpposite.op x) (MulOpposite.op y)
  exact ⟨e.unop, a.unop, b.unop, by simpa using congrArg MulOpposite.unop h₁,
    by simpa using congrArg MulOpposite.unop h₂⟩

/-- Common assumptions needed to study the powers of a nilpotent ideal with domain quotient. -/
structure DomainLayers (P : Ideal R) [P.IsTwoSided] : Prop where
  distrib : P_104.right R
  pi : P_51 R
  fg_ann : ∀ x : R, (leftAnnihilator {x}).FG
  nil : ∀ x ∈ P, IsNilpotent x

namespace DomainLayers

variable {P : Ideal R} [P.IsTwoSided] [IsDomain (R ⧸ P)] (H : DomainLayers P)

local notation "π" => Ideal.Quotient.mk P

include H in
theorem leftDistrib : P_104.left (R ⧸ P) := by
  have hs : P_11 (R ⧸ P) := fun x hx => mul_self_eq_zero.mp (by simpa using hx 1)
  exact T_101191 ⟨hs, P51.P_51_of_surjective π Ideal.Quotient.mk_surjective H.pi,
    PIRDistributive.P_104_right_of_surjective π Ideal.Quotient.mk_surjective H.distrib⟩

include H in
theorem left_divides {c : R} (hc : c ∉ P) (n : ℕ) (x : R) (hx : x ∈ P ^ (n + 1)) :
    ∃ y ∈ P ^ (n + 1), c * y = x := by
  have hdiv : ∀ x ∈ P, ∃ y ∈ P, c * y = x := by
    intro x hx
    have hc0 : π c ≠ 0 := fun h => hc (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hx0 : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    obtain ⟨e, a, b, he, hb⟩ := right_split H.distrib c x
    have heP : e ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      ((mul_eq_zero.mp (show π c * π e = 0 by rw [← map_mul, he, map_mul, hx0, zero_mul])).resolve_left hc0)
    have hbP : b ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      ((mul_eq_zero.mp (show π c * π b = 0 by rw [← map_mul, ← hb, map_mul, hx0, zero_mul])).resolve_left hc0)
    obtain ⟨u, hu⟩ := (H.nil e heP).isUnit_one_sub
    exact ⟨b * ↑u⁻¹, Ideal.mul_mem_right _ _ hbP, by
      rw [← mul_assoc, ← hb, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
  rw [Ideal.IsTwoSided.pow_succ] at hx ⊢
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro x hx y hy
    obtain ⟨v, hv, hcv⟩ := hdiv _ hx
    exact ⟨v * y, Ideal.mul_mem_mul hv hy, by rw [← mul_assoc, hcv]⟩
  · rintro x y ⟨v, hv, hcv⟩ ⟨w, hw, hcw⟩
    exact ⟨v + w, add_mem hv hw, by rw [mul_add, hcv, hcw]⟩

omit [IsDomain (R ⧸ P)] in
theorem pow_eq_bot_of_pow_eq_succ {n : ℕ} (hP : P ^ (n + 1) = ⊥) {k : ℕ}
    (hk : P ^ k = P ^ (k + 1)) : P ^ k = ⊥ := by
  have h : ∀ m, P ^ k = P ^ (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc P ^ k = P ^ (k + 1) := hk
        _ = P ^ k * P := Ideal.IsTwoSided.pow_add _ _
          |>.trans (by rw [Submodule.pow_one])
        _ = P ^ (k + m) * P := by rw [← ih]
        _ = P ^ (k + (m + 1)) := by
          rw [← Nat.add_assoc, Ideal.IsTwoSided.pow_add (m := k + m), Submodule.pow_one]
  rw [h (n + 1), Ideal.IsTwoSided.pow_add, hP, Ideal.mul_bot]

include H in
private theorem right_torsion_mul {x c : R} {n : ℕ} (hx : x ∈ P ^ n) (hc : c ∉ P)
    (hxc : x * c ∈ P ^ (n + 1)) (a : R) : ∃ d ∉ P, (x * a) * d ∈ P ^ (n + 1) := by
  have hd : P_104.right (R ⧸ P) :=
    PIRDistributive.P_104_right_of_surjective π Ideal.Quotient.mk_surjective H.distrib
  obtain ⟨k, _, b, hab⟩ := PowerDenominator.right_of_pi hd
    (P51.P_51_of_surjective π Ideal.Quotient.mk_surjective H.pi) (π a) (π c)
  refine ⟨c ^ k, fun h => (pow_ne_zero _ (fun hz => hc (Ideal.Quotient.eq_zero_iff_mem.mp hz)))
    (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
  have hdef : a * c ^ k - c * r ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw [map_sub, map_mul, map_pow, hab, map_mul, hr, sub_self])
  have hp : x * (c * r) ∈ P ^ (n + 1) := by rw [← mul_assoc]; exact Ideal.mul_mem_right _ _ hxc
  have hxP : x * (a * c ^ k - c * r) ∈ P ^ (n + 1) := by
    exact FPFAdicLeading.mul_mem_pow_add P hx (by simpa only [Submodule.pow_one] using hdef)
  rw [mul_sub] at hxP
  rw [mul_assoc]
  simpa using (P ^ (n + 1)).add_mem hxP hp

include H in
private theorem exists_right_torsionfree (n : ℕ) (hn : P ^ (n + 1) ≠ ⊥)
    {h : ℕ} (hP : P ^ (h + 1) = ⊥) :
    ∃ y ∈ P ^ n, ∀ c ∉ P, y * c ∉ P ^ (n + 1) := by
  by_contra! h
  apply hn
  apply pow_eq_bot_of_pow_eq_succ hP
  refine le_antisymm ?_ (Ideal.pow_le_pow_right (by omega))
  intro x hx
  rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hx
  refine Submodule.mul_induction_on hx ?_ (fun _ _ => add_mem)
  intro a ha b hb
  obtain ⟨c, hc, hac⟩ := h a ha
  obtain ⟨v, hv, hvb⟩ := H.left_divides hc 0 b (by simpa only [Nat.zero_add, Submodule.pow_one] using hb)
  rw [← hvb, ← mul_assoc]
  exact FPFAdicLeading.mul_mem_pow_add P hac hv

include H in
/-- A nonterminal layer is right torsion-free. -/
theorem right_regular (n : ℕ) (hn : P ^ (n + 1) ≠ ⊥) {h : ℕ} (hP : P ^ (h + 1) = ⊥)
    {x c : R} (hx : x ∈ P ^ n) (hc : c ∉ P) (hxc : x * c ∈ P ^ (n + 1)) :
    x ∈ P ^ (n + 1) := by
  obtain ⟨y, hy, hyreg⟩ := H.exists_right_torsionfree n hn hP
  obtain ⟨e, a, b, hxe, hyb⟩ := right_split H.distrib x y
  have hkill (d f : R) (heq : x * d = y * f) : f ∈ P := by
    by_contra hf
    obtain ⟨v, hv, hdv⟩ := H.right_torsion_mul hx hc hxc d
    rw [heq, mul_assoc] at hdv
    have hfv : f * v ∉ P := by
      intro hmem
      have hz : π f * π v = 0 := by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact hmem
      exact (mul_eq_zero.mp hz).elim
        (fun h0 => hf (Ideal.Quotient.eq_zero_iff_mem.mp h0))
        (fun h0 => hv (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    exact hyreg _ hfv hdv
  have ha := hkill e a hxe
  have he : (1 - e) ∈ P := hkill b (1 - e) hyb.symm
  have hmem₁ : x * e ∈ P ^ (n + 1) := hxe ▸ FPFAdicLeading.mul_mem_pow_add P hy
    (by simpa only [Submodule.pow_one] using ha)
  have hmem₂ : x * (1 - e) ∈ P ^ (n + 1) := FPFAdicLeading.mul_mem_pow_add P hx
    (by simpa only [Submodule.pow_one] using he)
  have hs := add_mem hmem₁ hmem₂
  rwa [← mul_add, add_sub_cancel, mul_one] at hs

include H in
/-- Two nonzero elements of a nonterminal layer have common nonzero right multiples. -/
theorem common_right_multiple (n : ℕ) (hn : P ^ (n + 1) ≠ ⊥) {h : ℕ}
    (hP : P ^ (h + 1) = ⊥) {x y : R} (hx : x ∈ P ^ n) (hy : y ∈ P ^ n)
    (hx0 : x ∉ P ^ (n + 1)) (hy0 : y ∉ P ^ (n + 1)) :
    ∃ a b : R, a ∉ P ∧ b ∉ P ∧ x * a = y * b := by
  obtain ⟨e, a, b, he, hb⟩ := right_split H.distrib x y
  by_cases heP : e ∈ P
  · have hne : (1 - e) ∉ P := by
      intro h
      have h1 : (1 : R) ∈ P := by simpa using add_mem h heP
      exact one_ne_zero (by rw [← map_one π, Ideal.Quotient.eq_zero_iff_mem]; exact h1)
    refine ⟨b, 1 - e, ?_, hne, hb.symm⟩
    intro hbP
    apply hy0 (H.right_regular n hn hP hy hne ?_)
    rw [hb]
    exact FPFAdicLeading.mul_mem_pow_add P hx (by simpa only [Submodule.pow_one] using hbP)
  · refine ⟨e, a, heP, ?_, he⟩
    intro haP
    apply hx0 (H.right_regular n hn hP hx heP ?_)
    rw [he]
    exact FPFAdicLeading.mul_mem_pow_add P hy (by simpa only [Submodule.pow_one] using haP)

include H in
theorem left_regular (n : ℕ) (hn : P ^ (n + 1) ≠ ⊥) {h : ℕ}
    (hP : P ^ (h + 1) = ⊥) {x c : R} (hx : x ∈ P ^ n)
    (hc : c ∉ P) (hcx : c * x ∈ P ^ (n + 1)) :
    x ∈ P ^ (n + 1) := by
  cases n with
  | zero =>
      rw [Submodule.pow_one] at hcx ⊢
      have hzero : π c * π x = 0 := by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hcx
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hzero).resolve_left
        (fun h => hc (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  | succ n =>
      by_contra hx0
      have hforall : ∀ y ∈ P ^ (n + 1), c * y ∈ P ^ (n + 1 + 1) := by
        intro y hy
        by_cases hy0 : y ∈ P ^ (n + 1 + 1)
        · exact Ideal.mul_mem_left _ c hy0
        obtain ⟨a, b, ha, hb, heq⟩ := H.common_right_multiple (n + 1) hn hP hx hy hx0 hy0
        apply H.right_regular (n + 1) hn hP (Ideal.mul_mem_left _ c hy) hb
        rw [mul_assoc, ← heq, ← mul_assoc]
        exact Ideal.mul_mem_right _ _ hcx
      have hstab : P ^ (n + 1) = P ^ (n + 1 + 1) := by
        refine le_antisymm ?_ (Ideal.pow_le_pow_right (by omega))
        intro y hy
        obtain ⟨v, hv, hcv⟩ := H.left_divides hc n y hy
        exact hcv ▸ hforall v hv
      exact hn (hstab ▸ pow_eq_bot_of_pow_eq_succ hP hstab)

end DomainLayers

end DartLean.CoherentPIRadical
