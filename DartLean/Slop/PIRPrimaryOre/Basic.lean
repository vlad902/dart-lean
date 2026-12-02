module

public import DartLean.Slop.Localization.OreStructureTheorems
public import DartLean.Slop.Localization.OreCentralMultiple -- shake: keep
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-! # Generic tools for `T_101137` (left PIR ∧ finite right uniform dimension ⟹ right Ore)

Small, ring-agnostic helpers for the primary decomposition argument of `T_101137` (after A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123 (1970), Ch. II).

* `P_94_right_of_forall_exists`, `exists_of_P_94_right`: the right Ore condition in elementwise
  form `a t = s b`.
* `hasFiniteUniformDimension_of_embedding`: if `π : A ↠ B` is a surjective ring map and
  `ψ : A → M` an `A`-linear map with `ker ψ = ker π`, then finite uniform dimension of `M` gives
  finite uniform dimension of `B` (the left ideals of `B` embed into the submodules of `M` via
  `X ↦ ψ (π⁻¹ X)`).
* `P_94_right_of_isArtinianRing`: a left Artinian ring is right Ore (regular elements are units).
-/

namespace DartLean.PIRPrimaryOre

universe u

open MulOpposite OreCentralMultiple

section Ore

variable {A : Type u} [Ring A]

/-- The **right Ore condition** in elementwise form gives `P_94.right`. -/
theorem P_94_right_of_forall_exists
    (h : ∀ a s : A, s ∈ nonZeroDivisors A → ∃ t ∈ nonZeroDivisors A, ∃ b, a * t = s * b) :
    P_94.right A :=
  PIROre.P_94_left_of_forall_exists fun r s hs => by
    obtain ⟨t, ht, b, hab⟩ := h r.unop s.unop (DartLean.unop_mem_nonZeroDivisors hs)
    exact ⟨op t, op_mem_nonZeroDivisors ht, op b, by
      apply unop_injective
      simpa using hab⟩

/-- `P_94.right` gives the **right Ore condition** in elementwise form. -/
theorem exists_of_P_94_right (h : P_94.right A) (a s : A) (hs : s ∈ nonZeroDivisors A) :
    ∃ t ∈ nonZeroDivisors A, ∃ b, a * t = s * b := by
  obtain ⟨inst⟩ := h
  let S : nonZeroDivisors Aᵐᵒᵖ := ⟨op s, op_mem_nonZeroDivisors hs⟩
  refine ⟨(inst.oreDenom (op a) S : Aᵐᵒᵖ).unop,
    DartLean.unop_mem_nonZeroDivisors (inst.oreDenom (op a) S).property, (inst.oreNum (op a) S).unop, ?_⟩
  have := inst.ore_eq (op a) S
  apply op_injective
  simpa [S] using this

/-- **A left Artinian ring is right Ore**: a regular `s` has `R s = R` (right multiplication by
`s` is an injective endomorphism of an Artinian module), so `s` is a unit. -/
theorem P_94_right_of_isArtinianRing [IsArtinianRing A] : P_94.right A := by
  refine (P_94_left_right_of_forall_isUnit fun s hs => ?_).2
  have hinj : Function.Injective (LinearMap.mulRight A s) := fun x y hxy => by
    have h0 : (x - y) * s = 0 := by
      simp only [LinearMap.mulRight_apply] at hxy
      rw [sub_mul, hxy, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).2 _ h0)
  obtain ⟨u, hu⟩ := IsArtinian.surjective_of_injective_endomorphism _ hinj 1
  exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors hs hu

end Ore

section Udim

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M] [Module A M]

/-- **Finite uniform dimension along an embedding of a quotient ring.**  Let `π : A ↠ B` be a
surjective ring map and `ψ : A →ₗ[A] M` with `ψ a = 0 ↔ π a = 0`.  Then `X ↦ ψ (π⁻¹ X)` embeds the
left ideals of `B` into the submodules of `M`, preserving `⊥`-ness and independence; so finite
uniform dimension of `M` gives finite uniform dimension of `B`. -/
theorem hasFiniteUniformDimension_of_embedding (π : A →+* B) (ψ : A →ₗ[A] M)
    (hker : ∀ a, ψ a = 0 ↔ π a = 0) (hπ : Function.Surjective π)
    (h : HasFiniteUniformDimension A M) : HasFiniteUniformDimension B B := by
  rintro ⟨f, hne, hind⟩
  let G : Ideal B → Submodule A M := fun X => Submodule.map ψ (X.comap π)
  have hG : ∀ {X Y : Ideal B}, X ≤ Y → G X ≤ G Y := fun hXY =>
    Submodule.map_mono (Ideal.comap_mono hXY)
  refine h ⟨fun n => G (f n), fun n => ?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
    obtain ⟨a, rfl⟩ := hπ x
    intro hbot
    have hmem : ψ a ∈ G (f n) := Submodule.mem_map_of_mem (by simpa [Ideal.mem_comap] using hx)
    rw [show G (f n) = ⊥ from hbot, Submodule.mem_bot] at hmem
    exact hx0 ((hker a).mp hmem)
  · rw [iSupIndep_def] at hind ⊢
    intro n
    have hle : (⨆ (m) (_ : m ≠ n), G (f m)) ≤ G (⨆ (m) (_ : m ≠ n), f m) :=
      iSup₂_le fun m hm => hG (le_iSup₂_of_le m hm le_rfl)
    refine (Submodule.disjoint_def.mpr ?_).mono_right hle
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hd : π (a - b) = 0 := (hker _).mp (by rw [map_sub, hab, sub_self])
    have hπab : π a = π b := sub_eq_zero.mp (by rw [← map_sub]; exact hd)
    have h0 : π a = 0 := Submodule.disjoint_def.mp (hind n) _ (Ideal.mem_comap.mp ha)
      (hπab ▸ Ideal.mem_comap.mp hb)
    exact (hker a).mpr h0

end Udim

end DartLean.PIRPrimaryOre
