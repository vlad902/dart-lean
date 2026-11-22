module

public import DartLean.Slop.Distributive.DistributivePIOre
public import DartLean.Slop.FPF.DuoBezoutFPF
public import DartLean.Slop.FPF.CentralNormFPF
public import DartLean.RingProperties.P_68.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100818` — PI ∧ Bezout domain (L) ⟹ FPF (L)

**Source.**  Faith–Page, *FPF Ring Theory* (LMS Lecture Notes 88, 1984), Theorem 4.7 ("if"
direction): a right bounded ring that is Goldie on both sides and in which every nonzero f.g.
right ideal is a generator is right FPF.  A PI domain is an Ore domain on both sides and
bounded (Posner's theorem), and in a Bezout domain a nonzero f.g. one-sided ideal is free of
rank one, hence a generator.

**Formal proof** (left-handed).
1. *Central multiples* (`PIBezoutFPF.exists_central_mul`): in a PI domain every `x ≠ 0` has a
   nonzero central multiple `x w`.  By Posner–Kaplansky in elementary form
   (`DistributivePIOre.exists_central_relation`) `x` satisfies `∑ⱼ zⱼ xʲ = 0` with central `zⱼ`
   not all zero; cancelling powers of `x` from the bottom (domain) leaves a relation with
   `z₀ ≠ 0`, and `z₀ = x · (−∑ⱼ zⱼ₊₁ xʲ)`.
2. Central multiples give left Ore, right Ore and left boundedness
   (`CentralNormFPF.oreSet_nonempty`, `CentralNormFPF.bdd`), and a left bounded, left Bezout,
   two-sided Ore domain is left FPF (`DuoBezoutFPF.P_79_left_of_bounded`, the engine of T_100774). -/

variable {R : Type u} [Ring R]

namespace PIBezoutFPF

open P51 CentralNormFPF

/-- A nontrivial central relation `∑_{j<n} zⱼ xʲ = 0` for `x ≠ 0` in a domain yields a nonzero
central element `x w`. -/
theorem exists_central_mul_of_relation [IsDomain R] {x : R} (hx : x ≠ 0) :
    ∀ (n : ℕ) (z : Fin n → R), (∀ j, z j ∈ Subring.center R) → (∃ j, z j ≠ 0) →
      ∑ j : Fin n, z j * x ^ (j : ℕ) = 0 → ∃ w : R, x * w ≠ 0 ∧ x * w ∈ Set.center R := by
  intro n
  induction n with
  | zero => exact fun _ _ ⟨j, _⟩ => j.elim0
  | succ n ih =>
    intro z hz hne hsum
    have hcomm : ∀ j, z j * x = x * z j := fun j => (Subring.mem_center_iff.mp (hz j) x).symm
    set S : R := ∑ j : Fin n, z j.succ * x ^ (j : ℕ) with hS
    have hsplit : z 0 + x * S = 0 := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one] at hsum
      convert hsum using 2
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ', ← mul_assoc, ← mul_assoc, hcomm]
    by_cases h0 : z 0 = 0
    · rw [h0, zero_add] at hsplit
      have hS0 : S = 0 := (mul_eq_zero.mp hsplit).resolve_left hx
      refine ih (fun j => z j.succ) (fun j => hz _) ?_ hS0
      obtain ⟨j, hj⟩ := hne
      refine Fin.cases (fun h => absurd h0 h) (fun j hj => ⟨j, hj⟩) j hj
    · have hxS : x * -S = z 0 := by
        rw [mul_neg, neg_eq_iff_eq_neg]
        exact eq_neg_of_add_eq_zero_right hsplit
      exact ⟨-S, hxS ▸ h0, hxS ▸ hz 0⟩

/-- **Posner, elementwise.** In a PI domain every nonzero element has a nonzero central right
multiple. -/
theorem hasCentralNorm [IsDomain R] (hpi : P_51 R) : HasCentralNorm R := by
  intro x hx
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear hpi
  obtain ⟨t, -, z, hz, hne, hsum⟩ :=
    DistributivePIOre.exists_central_relation hpi hf h1 hid x
  exact exists_central_mul_of_relation hx _ z hz hne hsum

/-- **A PI left Bezout domain is left FPF.** -/
theorem P_79_left [IsDomain R] [IsBezout R] (hpi : P_51 R) : P_79.left R := by
  have hN := hasCentralNorm hpi
  obtain ⟨inst⟩ := oreSet_nonempty hN
  refine DuoBezoutFPF.P_79_left_of_bounded (fun r s hs => ?_) (bdd hN)
  obtain ⟨b, hb0, hbc⟩ := hN s hs
  exact ⟨s * b, b * r, hb0, by rw [← comm_of_mem_center hbc r, mul_assoc]⟩

end PIBezoutFPF

/-- **T_100818** (`0:51 ∧ 2:68 ⟹ 2:79`): *PI ∧ left Bezout domain ⟹ left FPF.* -/
@[dart_ring_theorem]
theorem T_100818 : P_51 R ∧ P_68.left R → P_79.left R := by
  rintro ⟨hpi, hdom, hbez⟩
  exact PIBezoutFPF.P_79_left (R := R) hpi

/-- Mirror of **T_100818** (`0:51 ∧ 3:68 ⟹ 3:79`): *PI ∧ right Bezout domain ⟹ right FPF.* -/
theorem T_100818_right : P_51 R ∧ P_68.right R → P_79.right R := fun ⟨hpi, h68⟩ =>
  T_100818 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_51).mp hpi, h68⟩

end DartLean
