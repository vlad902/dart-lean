module

public import DartLean.Slop.Injectivity.FIAccQF
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingTheorems.T_93
public import DartLean.Slop.RingTheorems.T_256
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

universe u

namespace DartLean

/-! # `T_101320` — right FI-injective ∧ ACC on left annihilators ∧ nil radical ⟺ QF

Strengthened from `⟹` to `⟺`: a QF ring is right self-injective, left Noetherian and Artinian, so
its Jacobson radical is nilpotent.

**Citation.**  No published source is known.

Proof of `⟹`.  Write `J = J(R)` and `T` for the left socle.
1. `T` is a finitely generated (`T_101321`) semisimple left module, so `E = End_R(T)ᵐᵒᵖ` is a
   semisimple ring (Wedderburn–Artin) and has ACC on left and on right annihilators.
2. Right multiplication `ρ : R → E`, `ρ(r)(t) = t r`, is a ring map; ACC on left and right
   annihilators passes to the subring `A = ρ(R)` (`P_89_left_of_injective`).
3. `ρ(J)` is a nil two-sided ideal of `A`, so it is nilpotent (Herstein–Small: ACC on left and
   right annihilators, `FisherNil.isNilpotent_of_acc_both`).  Hence `T J^n = 0`.
4. `T J^n = 0` gives QF (`FIAccQF.P_19_of_socle_mul_pow`). -/

namespace FINilQF

open MulOpposite

/-- **ACC on left annihilators passes along an injective ring map** (in particular to subrings):
for an ascending chain `l_A(Xₙ)` in `A`, the chain `l_E(r_E(g(l_A(Xₙ))))` ascends in `E`, and
`l_A(Xₙ) = g⁻¹(l_E(r_E(g(l_A(Xₙ)))))`. -/
theorem P_89_left_of_injective {A E : Type*} [Ring A] [Ring E] (g : A →+* E)
    (hg : Function.Injective g) (hE : P_89.left E) : P_89.left A := by
  intro f hann hmono
  choose X hX using hann
  let Y : ℕ → Set E := fun n => {y | ∀ a ∈ f n, g a * y = 0}
  let F : ℕ → Set E := fun n => {e | ∀ y ∈ Y n, e * y = 0}
  obtain ⟨N, hN⟩ := hE F (fun n => ⟨Y n, rfl⟩)
    (fun n e he y hy => he y fun a ha => hy a (hmono n ha))
  refine ⟨N, fun a ha => ?_⟩
  have hgF : g a ∈ F (N + 1) := fun y hy => hy a ha
  have hgN := hN hgF
  rw [hX N]
  intro x hx
  apply hg
  rw [map_mul, map_zero]
  refine hgN (g x) fun a' ha' => ?_
  rw [hX N] at ha'
  rw [← map_mul, ha' x hx, map_zero]

/-- ACC on left and on right annihilators of a semisimple ring. -/
theorem P_89_of_isSemisimpleRing (S : Type u) [Ring S] [IsSemisimpleRing S] :
    P_89.left S ∧ P_89.right S :=
  ⟨(T_116_mirror.mp (T_10 (R := S) (inferInstance : IsNoetherianRing S))).1,
    (T_116_mirror.mp (T_10 (R := Sᵐᵒᵖ) (inferInstance : IsNoetherianRing Sᵐᵒᵖ))).1⟩

variable {R : Type u} [Ring R]

/-- Right multiplication on a left ideal `T` closed under right multiplication, as a ring map
`R → End_R(T)ᵐᵒᵖ`. -/
def rmulEnd (T : Ideal R) (hT : ∀ t ∈ T, ∀ r : R, t * r ∈ T) : R →+* (Module.End R T)ᵐᵒᵖ where
  toFun r := op
    { toFun := fun t => ⟨t.val * r, hT t.val t.property r⟩
      map_add' := fun a b => Subtype.ext (add_mul _ _ _)
      map_smul' := fun c a => Subtype.ext (mul_assoc _ _ _) }
  map_one' := by
    apply unop_injective
    ext t
    simp
  map_mul' r s := by
    apply unop_injective
    ext t
    simp [mul_assoc]
  map_zero' := by
    apply unop_injective
    ext t
    simp
  map_add' r s := by
    apply unop_injective
    ext t
    simp [mul_add]

theorem rmulEnd_apply (T : Ideal R) (hT : ∀ t ∈ T, ∀ r : R, t * r ∈ T) (r : R) (t : T) :
    ((unop (rmulEnd T hT r)) t : R) = t * r := rfl

/-- **`T J^n = 0` when `J` is nil.** -/
theorem exists_socle_mul_pow_eq_zero (h108 : P_108.right R) (h89 : P_89.left R)
    (h22 : P_22 R) : ∃ n : ℕ, ∀ t : R, (∀ j ∈ Ring.jacobson R, j * t = 0) →
      ∀ y ∈ Ring.jacobson R ^ n, t * y = 0 := by
  have h24 := FIAccQF.P_24_of_base h108 h89
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  have : Module.Finite R (Ring.socle R) :=
    Module.Finite.iff_fg.mpr (FISocleFG.socle_fg h108 h89 h24)
  have : IsSemisimpleRing (Module.End R (Ring.socle R)) := IsSemisimpleRing.moduleEnd R _
  set ρ := rmulEnd (Ring.socle R) fun t ht r => Dieudonne.socle_mul_mem ht r with hρ
  set A := ρ.range
  set ρ' : R →+* A := ρ.rangeRestrict
  have hsurj : Function.Surjective ρ' := ρ.rangeRestrict_surjective
  obtain ⟨hEl, hEr⟩ := P_89_of_isSemisimpleRing (Module.End R (Ring.socle R))ᵐᵒᵖ
  have hAl : P_89.left A := P_89_left_of_injective A.subtype Subtype.val_injective hEl
  have hAr : P_89.right A :=
    P_89_left_of_injective (RingHom.op A.subtype) (fun a b h => unop_injective
      (Subtype.val_injective (op_injective h))) hEr
  -- the image of `J` in `A`
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {a | ∃ j ∈ Ring.jacobson R, ρ' j = a}
    ⟨0, zero_mem _, map_zero ρ'⟩
    (by rintro _ _ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩; exact ⟨j + k, add_mem hj hk, map_add ρ' j k⟩)
    (by rintro _ ⟨j, hj, rfl⟩; exact ⟨-j, neg_mem hj, map_neg ρ' j⟩)
    (fun {r _} h => by
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨s, rfl⟩ := hsurj r
      exact ⟨s * j, Ideal.mul_mem_left _ s hj, map_mul ρ' s j⟩)
    (fun {_ r} h => by
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨s, rfl⟩ := hsurj r
      exact ⟨j * s, Ideal.mul_mem_right _ _ hj, map_mul ρ' j s⟩)
  have hmemI : ∀ a : A, a ∈ I.asIdeal ↔ ∃ j ∈ Ring.jacobson R, ρ' j = a := fun a => by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_mk']
    rfl
  have hnil : ∀ x ∈ I.asIdeal, IsNilpotent x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (hmemI x).mp hx
    exact (h22 j hj).map ρ'
  obtain ⟨n, hn⟩ := FisherNil.isNilpotent_of_acc_both hAl hAr I.asIdeal hnil
  have hpow : ∀ m : ℕ, ∀ y ∈ Ring.jacobson R ^ m, ρ' y ∈ I.asIdeal ^ m := by
    intro m
    induction m with
    | zero => intro y _; rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
    | succ m ih =>
      intro y hy
      rw [Submodule.pow_succ] at hy ⊢
      refine Submodule.mul_induction_on hy (fun b hb j hj => ?_) (fun a b ha hb => ?_)
      · rw [map_mul]
        exact Submodule.mul_mem_mul (ih b hb) ((hmemI _).mpr ⟨j, hj, rfl⟩)
      · rw [map_add]
        exact add_mem ha hb
  refine ⟨n, fun t ht y hy => ?_⟩
  have htT : t ∈ Ring.socle R := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal]
    exact ht
  have h0 : ρ' y = 0 := by
    have := hpow n y hy
    rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at this
    exact this
  have h1 : ρ y = 0 := congrArg Subtype.val h0
  have h2 := congrArg (fun e => ((unop e) ⟨t, htT⟩ : R)) h1
  simpa [hρ, rmulEnd_apply] using h2

end FINilQF

variable {R : Type u} [Ring R]

/-- **T_101320**: right FI-injective ∧ ACC on left annihilators ∧ nil Jacobson radical ⟺
quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101320 : P_108.right R ∧ P_89.left R ∧ P_22 R ↔ P_19 R := by
  constructor
  · rintro ⟨h108, h89, h22⟩
    obtain ⟨n, hn⟩ := FINilQF.exists_socle_mul_pow_eq_zero h108 h89 h22
    exact FIAccQF.P_19_of_socle_mul_pow h108 h89 hn
  · intro h19
    obtain ⟨h64, h80⟩ := T_78_mirror.mp h19
    obtain ⟨h89, -⟩ := T_116_mirror.mp (T_10 h64)
    obtain ⟨n, hn⟩ := (T_93.mp (T_8 (Or.inr (T_256.mp h19).1))).1
    refine ⟨T_91 (R := Rᵐᵒᵖ) h80, h89, fun x hx => ⟨n, ?_⟩⟩
    have := Ideal.pow_mem_pow hx n
    rwa [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at this

/-- Mirror of `T_101320`: left FI-injective ∧ ACC on right annihilators ∧ nil radical ⟺ QF. -/
theorem T_101320_left : P_108.left R ∧ P_89.right R ∧ P_22 R ↔ P_19 R := by
  rw [RingProperty.left_iff_right_op R (P := P_108), RingProperty.right_iff_left_op R (P := P_89),
    (SymmetricRingProperty.symmetric_iff' R P_22)]
  exact (T_101320 (R := Rᵐᵒᵖ)).trans (SymmetricRingProperty.symmetric_iff' R P_19).symm

end DartLean
