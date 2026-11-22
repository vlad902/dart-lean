module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_115.Def
public import MathlibPRs.PR29534.RingTheory.RegularLocalRing.GlobalDimension
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization

@[expose] public section

universe u

namespace DartLean

/-! # `T_100209` — Serre: a commutative Noetherian local ring of finite global dimension is regular

**Citation.** H. Matsumura, *Commutative Ring Theory*, Cambridge (1986) (DaRT `PUB_000062`),
Theorem 19.2 (Serre), p. 156: for a Noetherian local ring `A`, `A` regular ⟺ `gl dim A = dim A`
⟺ `gl dim A < ∞`. In Lean the hard direction is `IsRegularLocalRing.of_globalDimension_lt_top`
(mathlib PRs #46021 and #29802, via the maximal ideal having finite projective dimension and a regular
sequence generating it), the easy one `IsRegularLocalRing.globalDimension_eq_ringKrullDim`
(PR #29534) plus finiteness of the Krull dimension of a Noetherian local ring.

**Strengthening over the entry.** The entry asks for Noetherian on both sides; one side suffices
(the ring is commutative). The conclusion is an **equivalence**: under commutative ∧ Noetherian ∧
local, *not regular local* ⟺ *left global dimension `∞`* ⟺ *right global dimension `∞`*
(`T_100209_iff`). `LOG.yaml` is the entry's row; `LOG_2.yaml` is the converse row
(*left global dimension `∞` ⟹ not regular local*, `T_100209_2`; its mirror is the same
statement for `Rᵐᵒᵖ`, so `symmetric: false`). -/

variable {R : Type u} [Ring R]

/-- Left-handed core: for a commutative left-Noetherian local ring, failure of regularity is
equivalent to infinite global dimension. -/
theorem not_P_115_iff_globalDimension_eq_top (h1 : P_1 R) (h64 : P_64.left R) (h23 : P_23 R) :
    ¬ P_115 R ↔ globalDimension.{u} R = ⊤ := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
  have : IsNoetherianRing R := h64
  have : IsLocalRing R := h23
  have hP : P_115 R ↔ IsRegularLocalRing R := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h1, h⟩⟩
  rw [hP, not_iff_comm, ← ne_eq, ← lt_top_iff_ne_top]
  refine ⟨IsRegularLocalRing.of_globalDimension_lt_top.{u, u}, fun _ ↦ ?_⟩
  rw [IsRegularLocalRing.globalDimension_eq_ringKrullDim.{u, u}]
  exact ringKrullDim_lt_top

/-- **T_100209** as an equivalence, both sides: for a commutative Noetherian local ring, not being
regular local is equivalent to having infinite global dimension on the left and on the right. -/
theorem T_100209_iff (h1 : P_1 R) (h64 : P_64.left R) (h23 : P_23 R) :
    ¬ P_115 R ↔ globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤ := by
  have h64' : P_64.left Rᵐᵒᵖ := by
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
    have : IsNoetherianRing R := h64
    exact isNoetherianRing_of_ringEquiv R (RingEquiv.toOpposite R)
  rw [← not_P_115_iff_globalDimension_eq_top h1 h64 h23,
    ← not_P_115_iff_globalDimension_eq_top (P_1.symmetric h1) h64' (P_23.symmetric h23),
    ← SymmetricRingProperty.symmetric_iff' R P_115, and_self]

/-- *"ring is commutative AND Noetherian (both sides) AND local AND not regular local `===>` has
global dimension `∞` on the left AND on the right"* — **T_100209** (Serre, Matsumura Thm 19.2), as
the entry states it. See `T_100209_iff` for the equivalence with one-sided Noetherianity. -/
@[dart_ring_theorem]
theorem T_100209 :
    P_1 R ∧ P_64.left R ∧ P_64.right R ∧ P_23 R ∧ ¬ P_115 R →
      globalDimension.{u} R = ⊤ ∧ globalDimension.{u} Rᵐᵒᵖ = ⊤ :=
  fun ⟨h1, h64, _, h23, h115⟩ ↦ (T_100209_iff h1 h64 h23).mp h115

/-- `LOG_2.yaml`: the converse row — a commutative Noetherian local ring of infinite (left) global
dimension is not regular local (Matsumura Thm 19.2, regular ⟹ `gl dim A = dim A < ∞`). -/
@[dart_ring_theorem]
theorem T_100209_2 :
    P_1 R ∧ P_64.left R ∧ P_23 R ∧ globalDimension.{u} R = ⊤ → ¬ P_115 R :=
  fun ⟨h1, h64, h23, h⟩ ↦ (not_P_115_iff_globalDimension_eq_top h1 h64 h23).mpr h

end DartLean
