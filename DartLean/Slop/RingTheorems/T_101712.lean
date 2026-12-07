module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.Radicals.JacobsonQuasiRegular

@[expose] public section

/-! # Ore conditions for a simple regular top and a T-nilpotent radical

T-nilpotence supplies a nonzero annihilator of the radical. Simplicity makes it
faithful over the top. Multiplication by a regular element is injective on the
annihilator, so its inner inverse in the top gives a one-sided inverse, which
lifts to the ring. A regular element with a one-sided inverse is a unit.
No published source for this implication was found.
-/

namespace DartLean

variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R
local notation "π" => Ideal.Quotient.mk J

private theorem leftAnnihilator_jacobson_ne_bot [Nontrivial R] (hT : P_97.left R) :
    leftAnnihilator (J : Set R) ≠ ⊥ := by
  classical
  intro hbot
  have extend (x : {x : R // x ≠ 0}) : ∃ j ∈ J, x.val * j ≠ 0 := by
    by_contra! h
    exact x.property ((Submodule.mem_bot R).mp
      (hbot ▸ (mem_leftAnnihilator.mpr h : x.val ∈ leftAnnihilator (J : Set R))))
  choose j hj hjx using extend
  let seq : ℕ → {x : R // x ≠ 0} :=
    Nat.rec ⟨1, one_ne_zero⟩ (fun _ x => ⟨x.val * j x, hjx x⟩)
  have hseq (n : ℕ) :
      (seq n).val = (List.ofFn (fun k : Fin n => j (seq k))).prod := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change (seq n).val * j (seq n) = _
      rw [ih, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      rfl
  obtain ⟨n, hn⟩ := hT (fun n => j (seq n)) (fun n => hj (seq n))
  exact (seq (n + 1)).property ((hseq (n + 1)).trans hn)

private theorem all_regular_are_units (hT : P_97.left R) (hS : P_29 R) (hV : P_31 R) :
    ∀ s ∈ nonZeroDivisors R, IsUnit s := by
  have : IsSimpleRing (R ⧸ J) := hS
  have : Nontrivial R := (π).domain_nontrivial
  let L := leftAnnihilator (J : Set R)
  have hL : L ≠ ⊥ := leftAnnihilator_jacobson_ne_bot hT
  let : L.IsTwoSided := ⟨fun {x} r hx => mem_leftAnnihilator.mpr fun j hj => by
    rw [mul_assoc]
    exact mem_leftAnnihilator.mp hx _ (Ideal.mul_mem_left J _ hj)⟩
  let A := rightAnnihilatorIdeal L
  let : A.IsTwoSided := ⟨fun {x} r hx => mem_rightAnnihilatorIdeal.mpr fun z hz => by
    rw [← mul_assoc, mem_rightAnnihilatorIdeal.mp hx _ hz, zero_mul]⟩
  have hJA : J ≤ A := fun j hj => mem_rightAnnihilatorIdeal.mpr fun z hz =>
    mem_leftAnnihilator.mp hz j hj
  let B := (A.map π).toTwoSided
  have hB : B ≠ ⊤ := by
    intro ht
    have h1 : (1 : R ⧸ J) ∈ A.map π :=
      Ideal.mem_toTwoSided.mp (show (1 : R ⧸ J) ∈ B from ht ▸ TwoSidedIdeal.mem_top _)
    obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h1
    have hxJ : x - 1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hx1, map_one, sub_self])
    have h1A : (1 : R) ∈ A := by
      simpa only [sub_sub_cancel] using A.sub_mem hx (hJA hxJ)
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff L).mp hL
    exact hz0 (by simpa only [mul_one] using mem_rightAnnihilatorIdeal.mp h1A z hz)
  have hB0 : B = ⊥ := (IsSimpleRing.simple.eq_bot_or_eq_top B).resolve_right hB
  have hAJ : A ≤ J := by
    intro x hx
    have hmem : π x ∈ B := Ideal.mem_toTwoSided.mpr (Ideal.mem_map_of_mem π hx)
    rw [hB0, TwoSidedIdeal.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  intro s hs
  obtain ⟨dbar, hdbar⟩ := hV (π s)
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective dbar
  have hdefect : (1 - s * d) * s ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_mul, map_sub, map_mul, map_one, sub_mul, one_mul, ← hdbar, sub_self])
  have hsd : 1 - s * d ∈ A := mem_rightAnnihilatorIdeal.mpr fun z hz =>
    (mem_nonZeroDivisors_iff.mp hs).2 _ (by rw [mul_assoc, mem_leftAnnihilator.mp hz _ hdefect])
  have hu : IsUnit (s * d) := by
    simpa only [sub_sub_cancel] using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (hAJ hsd)
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors' hs (by rw [← mul_assoc, hu])

/-- Simple regular top and left T-nilpotent radical give both Ore conditions. -/
@[dart_ring_theorem]
theorem T_101712 :
    P_97.left R ∧ P_29 R ∧ P_31 R → P_94.left R ∧ P_94.right R :=
  fun ⟨hT, hS, hV⟩ => P_94_left_right_of_forall_isUnit (all_regular_are_units hT hS hV)

/-- Simple regular top and right T-nilpotent radical give both Ore conditions. -/
theorem T_101712_right :
    P_97.right R ∧ P_29 R ∧ P_31 R → P_94.left R ∧ P_94.right R :=
  fun ⟨hT, hS, hV⟩ => by
    obtain ⟨hl, hr⟩ := T_101712 (R := Rᵐᵒᵖ) ⟨hT, P_29.symmetric hS, P_31.symmetric hV⟩
    exact ⟨(RingProperty.left_iff_right_op R).mpr hr, hl⟩

end DartLean
