module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

@[expose] public section

universe u

namespace DartLean

/-! # `T_100847` — domain ∧ max ring (right) ⟹ primitive (right)

**Proof** (left-handed; the right version is the left one at `Rᵐᵒᵖ`).  Let `D` be a domain whose
nonzero left modules all have maximal submodules, and let `E ⊇ D` be an injective left module.

1. *`E` is divisible by every `d ≠ 0`* (`Module.Injective.exists_smul_eq`).  Given `e ∈ E`, the
   map `D → E`, `r ↦ r • e` factors through the injective map `D → D`, `r ↦ r d` (`D` is a
   domain), so by injectivity it extends to `h : D → E` with `h (r d) = r • e`; then
   `e = h d = d • h 1`.
2. `E ≠ 0`, so it has a maximal submodule `N` and `V = E ⧸ N` is simple.  If `d ≠ 0` annihilates
   `V` then `V = d V = 0` by step 1, a contradiction.  So `V` is a faithful simple left module.

**Citation.**  None; this is the project's own proof. -/

namespace DomainMaxPrimitive

variable {R : Type u} [Ring R] [IsDomain R]

/-- **A left max domain is left primitive.** -/
theorem P_74_left (h : P_148.left R) : P_74.left R := by
  obtain ⟨E, _, _, j, hj, hEinj⟩ := exists_injective_embedding (R := R) R
  have : Nontrivial E := hj.nontrivial
  obtain ⟨N, hN⟩ := h E inferInstance
  have hsimple : IsSimpleModule R (E ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  refine ⟨E ⧸ N, inferInstance, inferInstance, hsimple, ⟨fun {r s} hrs => ?_⟩⟩
  by_contra hne
  have hd : r - s ≠ 0 := sub_ne_zero.mpr hne
  have hann : ∀ v : E ⧸ N, (r - s) • v = 0 := fun v => by rw [sub_smul, hrs v, sub_self]
  have : Nontrivial (E ⧸ N) := IsSimpleModule.nontrivial R _
  obtain ⟨v, hv⟩ := exists_ne (0 : E ⧸ N)
  obtain ⟨e, rfl⟩ := N.mkQ_surjective v
  have hn : (r - s) ∈ nonZeroDivisorsRight R := by
    rw [mem_nonZeroDivisorsRight_iff]
    intro y hy
    exact (mul_eq_zero.mp hy).resolve_right hd
  obtain ⟨e', he'⟩ := Module.Injective.exists_smul_eq hn e
  apply hv
  rw [← he', map_smul]
  exact hann _

end DomainMaxPrimitive

variable {R : Type u} [Ring R]

/-- **`T_100847_left`**: a left max domain is left primitive. -/
theorem T_100847_left : P_8 R ∧ P_148.left R → P_74.left R := fun ⟨h8, h148⟩ =>
  have : IsDomain R := h8
  DomainMaxPrimitive.P_74_left h148

/-- **`T_100847`**: a right max domain is right primitive. -/
@[dart_ring_theorem]
theorem T_100847 : P_8 R ∧ P_148.right R → P_74.right R := fun ⟨h8, h148⟩ =>
  have : IsDomain Rᵐᵒᵖ := P_8.symmetric h8
  DomainMaxPrimitive.P_74_left (R := Rᵐᵒᵖ) h148

end DartLean
