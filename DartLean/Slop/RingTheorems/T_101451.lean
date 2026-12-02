module

public import DartLean.Slop.FPF.DistributiveFPFColon
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.RingProperties.P_162.Meta
public import DartLean.Slop.Socle.SocleAtom

@[expose] public section

/-! # Semilocal distributive FPF rings with essential opposite socle

Work in the opposite ring. Each uniform central factor has a nonzero right
socle. Its unique minimal right ideal meets every nonzero right ideal. The
faithful colon of an ordered pair contains a coefficient that acts nontrivially
on the minimal right ideal, so its right annihilator is zero. This yields both
left Bézout and left distributivity, strengthening the conclusion to include
the Bézout property.

No published source for the exact implication is known. Faticoni
(1988, Theorem 2.6) and Tuganbaev (1995, Remark 1 and 2002, Lemma 2.1(3))
supply related steps only.
-/

namespace DartLean

open MulOpposite DistributiveFPFColon

universe u

variable {R : Type u} [Ring R]

private theorem factor_socle_ne_bot {ι : Type*} (S : ι → Type u) [∀ i, Ring (S i)]
    (hess : IsEssential (Ring.socle (∀ i, S i))) (i : ι) [Nontrivial (S i)] :
    Ring.socle (S i) ≠ ⊥ := by
  classical
  let L := PiSocle.singleI (R := S) i ⊤
  have hL : L ≠ ⊥ := by
    refine fun h => ?_
    have hmem : (Pi.single i (1 : S i)) ∈ L := by
      exact PiSocle.piSingle_mem_singleI Submodule.mem_top
    rw [h, Submodule.mem_bot] at hmem
    exact (one_ne_zero : (1 : S i) ≠ 0) (by simpa using congrFun hmem i)
  obtain ⟨x, ⟨hxs, hxL⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess L hL)
  have heval : x i ∈ Ring.socle (S i) := (PiSocle.socle_le_pi hxs) i
  have hxine : x i ≠ 0 := by
    intro hi
    apply hx0
    funext j
    by_cases hj : j = i
    · subst j
      exact hi
    · exact (PiSocle.mem_singleI.mp hxL).2 j hj
  exact fun h => hxine ((Submodule.mem_bot _).mp (h ▸ heval))

private theorem exists_regular_colon_of_socle (hfpf : P_79.left R) (h85 : P_85.left R)
    (hu : P_105.right R) (hs : Ring.socle Rᵐᵒᵖ ≠ ⊥)
    {u v : R} (h : rightAnn u ≤ rightAnn v) :
    ∃ b ∈ colon u v, ∀ x : R, b * x = 0 → x = 0 := by
  obtain ⟨H, hH, _⟩ := SocleAtom.exists_isAtom_le_of_le_socle le_rfl hs
  obtain ⟨w, hwH, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH.ne_bot
  obtain ⟨b, hb, hbw⟩ := colon_detects hfpf h85 h
    (show w.unop ≠ 0 from fun h => hw0 (unop_injective h))
  refine ⟨b, hb, fun x hx => ?_⟩
  by_contra hn
  have hAnn : rightAnn b ≠ ⊥ := fun hbot => hn (op_injective
    ((Submodule.mem_bot Rᵐᵒᵖ).mp (hbot ▸ mem_rightAnn.mpr hx)))
  have hle : H ⊓ rightAnn b = H := by
    by_contra hne
    exact hu.2 H (rightAnn b) hH.ne_bot hAnn (hH.2 _ (lt_of_le_of_ne inf_le_left hne))
  exact hbw (mem_rightAnn.mp (show w ∈ rightAnn b from
    (show w ∈ H ⊓ rightAnn b from hle.symm ▸ hwH).2))

/-- The working orientation, with left FPF and right distributivity. -/
theorem T_101451_mirror [Nontrivial R] :
    P_24 R ∧ P_104.right R ∧ P_79.left R ∧ P_101.right R →
      P_104.left R ∧ P_67.left R := by
  rintro ⟨h24, hd, hfpf, hs⟩
  have hb := bezout_of_blocks h24 hd hfpf fun he hcent i h24' hd' hfpf' hu h85' => by
    let A j := (he.idem j).Corner
    let φ := he.ringEquivOfIsMulCentral hcent
    let ψ : Rᵐᵒᵖ ≃+* ∀ j, (A j)ᵐᵒᵖ := (RingEquiv.op φ).trans (piMulOppositeRingEquiv A)
    let := hu.1
    have hs' := factor_socle_ne_bot (fun j => (A j)ᵐᵒᵖ) (P_101.well_defined ψ hs) i
    exact bezout_of_regular_colons h24' hd' hu fun _ _ h =>
      exists_regular_colon_of_socle hfpf' h85' hu hs' h
  exact ⟨distrib_of_bezout hd hb, hb⟩

/-- A semilocal left distributive right FPF ring with essential left socle is right
distributive and right Bézout. -/
@[dart_ring_theorem]
theorem T_101451 [Nontrivial R] :
    P_24 R ∧ P_104.left R ∧ P_79.right R ∧ P_101.left R →
      P_104.right R ∧ P_67.right R := by
  rintro ⟨h24, hd, hfpf, hs⟩
  exact T_101451_mirror (R := Rᵐᵒᵖ) ⟨P_24.symmetric h24, RingProperty.right_op_of_left R hd,
    hfpf, RingProperty.right_op_of_left R hs⟩

end DartLean
