module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Socle.RightAction

@[expose] public section

/-! # Simple top, simple right socle, and ACCP imply locality

Left multiplication acts on the simple right socle. Iterating the inverse of a nonzero
action and applying ACCP shows that the inverse is itself given by left multiplication.
The kernel contains the Jacobson radical, and simplicity of the top forces equality.
Nonzero actions therefore lift to units of the ring. No published source for this rule
was found.
-/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

private theorem inverse_in_rightSocleAction (hacc : P_88.left R)
    [IsSimpleModule Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ)] {a : R} (ha : rightSocleAction a ≠ 0) :
    ∃ b : R, rightSocleAction (b * a) = 1 ∧ rightSocleAction (a * b) = 1 := by
  let S := Ring.socle Rᵐᵒᵖ
  have : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  let e : S ≃ₗ[Rᵐᵒᵖ] S := LinearEquiv.ofBijective (rightSocleAction a) (LinearMap.bijective_of_ne_zero ha)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : S)
  let x : ℕ → S := Nat.rec x₀ (fun _ z => e.symm z)
  have he (n : ℕ) : rightSocleAction a (x (n + 1)) = x n := e.apply_symm_apply _
  have hx (n : ℕ) : x n ≠ 0 := by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      intro h
      apply ih
      rw [← he n, h, map_zero]
  let y (n : ℕ) := unop (x n).val
  have hy (n : ℕ) : y n = a * y (n + 1) :=
    (congrArg (fun z : S => unop z.val) (he n)).symm
  let I : ℕ →o {I : Ideal R // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {y n}, ⟨y n, rfl⟩⟩, monotone_nat_of_le_succ fun n => by
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨a, (hy n).symm⟩)⟩
  let : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition I
  have hspan : Ideal.span {y n} = Ideal.span {y (n + 1)} := congrArg Subtype.val
    (hn (n + 1) (Nat.le_succ n))
  have hm : y (n + 1) ∈ Ideal.span {y n} := hspan ▸ Ideal.mem_span_singleton_self _
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hm
  have hab : rightSocleAction (b * a) = 1 := by
    by_contra hn
    have hine := LinearMap.injective_of_ne_zero (sub_ne_zero.mpr hn)
    apply hx (n + 1) (hine ?_)
    rw [map_zero, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    apply Subtype.ext
    apply unop_injective
    change (b * a) * y (n + 1) = y (n + 1)
    rw [mul_assoc, ← hy n, hb]
  refine ⟨b, hab, ?_⟩
  have hab' : rightSocleAction b * rightSocleAction a = 1 := by simpa only [map_mul] using hab
  rw [map_mul]
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  have h := DFunLike.congr_fun hab' w
  change rightSocleAction a (rightSocleAction b (rightSocleAction a w)) = rightSocleAction a w
  exact congrArg (rightSocleAction a) h

@[dart_ring_theorem]
theorem T_101748 : P_29 R ∧ P_98.right R ∧ P_88.left R → P_23 R := by
  rintro ⟨hs, hsoc, hacc⟩
  let : IsSimpleModule Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) := hsoc
  let : IsSimpleRing (R ⧸ Ring.jacobson R) := hs
  have : Nontrivial (Ring.socle Rᵐᵒᵖ) := IsSimpleModule.nontrivial Rᵐᵒᵖ _
  have hJ (j : R) (hj : j ∈ Ring.jacobson R) : rightSocleAction j = 0 := by
    by_contra h
    obtain ⟨b, -, hb⟩ := inverse_in_rightSocleAction hacc h
    have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_right b hj)
    exact (hu.map rightSocleAction).ne_zero (by rw [map_sub, map_one, hb, sub_self])
  let f := Ideal.Quotient.lift (Ring.jacobson R) rightSocleAction hJ
  have hinj := (IsSimpleRing.injective_ringHom_or_subsingleton_codomain f).resolve_right
    (not_subsingleton _)
  have hker (a : R) (ha : rightSocleAction a = 0) : a ∈ Ring.jacobson R :=
    Ideal.Quotient.eq_zero_iff_mem.mp (hinj (by simpa [f] using ha))
  have hunit (a : R) (ha : rightSocleAction a ≠ 0) : IsUnit a := by
    obtain ⟨b, hb, hb'⟩ := inverse_in_rightSocleAction hacc ha
    have h₁ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (hker (1 - a * b) (by rw [map_sub, map_one, hb', sub_self]))
    have h₂ := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (hker (1 - b * a) (by rw [map_sub, map_one, hb, sub_self]))
    exact NCAdicCompletion.isUnit_of_isUnit_mul_of_isUnit_mul (v := b)
      (by simpa using h₁) (by simpa using h₂)
  change IsLocalRing R
  have : Nontrivial R := ⟨0, 1, fun h => zero_ne_one (α := Module.End Rᵐᵒᵖ _)
    ((map_zero rightSocleAction).symm.trans ((congrArg rightSocleAction h).trans (map_one rightSocleAction)))⟩
  exact IsLocalRing.of_nonunits_add fun a b ha hb => by
    have hab : rightSocleAction (a + b) = 0 := by
      rw [map_add, not_not.mp (mt (hunit a) ha), not_not.mp (mt (hunit b) hb), add_zero]
    exact fun hu => (hu.map rightSocleAction).ne_zero hab

/-- The opposite-ring form of `T_101748`. -/
theorem T_101748_left : P_29 R ∧ P_98.left R ∧ P_88.right R → P_23 R := by
  rintro ⟨hs, hsoc, hacc⟩
  have hl := T_101748 (R := Rᵐᵒᵖ)
    ⟨P_29.symmetric hs, (RingProperty.left_iff_right_op R).mp hsoc, hacc⟩
  exact (P_23.symmetric_iff' R).mpr hl

end DartLean
