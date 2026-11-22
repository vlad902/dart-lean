module

public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

universe u v w

namespace DartLean

/-! # Simplicity survives restriction of scalars along a surjection

If `f : A →+* B` is surjective and an `A`-module structure on `M` is the `B`-module structure read
through `f` (`a • m = f a • m`), then the `A`-submodules and the `B`-submodules of `M` are literally
the same subsets, so `M` is simple over `A` as soon as it is simple over `B`.

The intended use is a triangular ring `[[A, N], [0, B]]`, whose off-diagonal bimodule `N` carries
the `A × B`-actions through the two projections: `N` simple as a right `B`-module is then simple as
a right `A × B`-module (this is the hypothesis of `isNoetherianRing_op_trivSqZeroExt`).  The
existing `TriBimod.isSimpleModule_diagOp` is the same statement for the `TriBimod` type synonym;
this version applies to any concretely-given bimodule, in particular `RING_000126`'s `S/M`.
-/

variable {A : Type u} {B : Type v} {M : Type w} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module B M]

/-- The `A`-submodule `P` of `M`, read as a `B`-submodule, when the `A`-action factors through a
surjection onto `B`. -/
def Submodule.ofSurjectiveScalars (f : A →+* B) (hf : Function.Surjective f)
    (hsmul : ∀ (a : A) (m : M), a • m = f a • m) (P : Submodule A M) : Submodule B M where
  carrier := (P : Set M)
  add_mem' ha hb := P.add_mem ha hb
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by
    obtain ⟨a, rfl⟩ := hf c
    change f a • x ∈ P
    rw [← hsmul]
    exact P.smul_mem a hx

/-- **Restriction of scalars along a surjective ring map preserves simplicity.** -/
theorem isSimpleModule_of_surjective_smul (f : A →+* B) (hf : Function.Surjective f)
    (hsmul : ∀ (a : A) (m : M), a • m = f a • m) (h : IsSimpleModule B M) :
    IsSimpleModule A M := by
  have := h
  have hnt : Nontrivial M := IsSimpleModule.nontrivial B M
  obtain ⟨u, hu⟩ := exists_ne (0 : M)
  have hbotne : (⊥ : Submodule A M) ≠ ⊤ := fun hc => hu
    ((Submodule.mem_bot _).mp (hc ▸ Submodule.mem_top (R := A) (x := u)))
  have : Nontrivial (Submodule A M) := ⟨⊥, ⊤, hbotne⟩
  refine (isSimpleModule_iff _ _).mpr { eq_bot_or_eq_top := fun P => ?_ }
  rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.ofSurjectiveScalars f hf hsmul P) with hc | hc
  · left
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' : x ∈ Submodule.ofSurjectiveScalars f hf hsmul P := hx
    rw [hc] at hx'
    exact hx'
  · right
    refine le_antisymm le_top fun x _ => ?_
    have hx' : x ∈ Submodule.ofSurjectiveScalars f hf hsmul P := by
      rw [hc]; exact Submodule.mem_top
    exact hx'

end DartLean
