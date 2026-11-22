module

public import DartLean.Slop.RingProperties.P_12.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Socle.VRing

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed half of `T_379`: a strongly regular ring is a left V ring.

Proved via `DartLean.sInf_coatoms_eq_bot_of_stronglyRegular` in `DartLean/Slop/Socle/VRing.lean`:
for `x ≠ 0` in `M` pick (Zorn) a submodule `N` maximal with respect to `x ∉ N`; in `M ⧸ N`
every nonzero submodule contains `x̄`, and strong regularity (via *centrality of idempotents in
a reduced ring*) forces `ann(x̄)` to annihilate all of `M ⧸ N`, whence `M ⧸ N` is simple and `N`
is a coatom avoiding `x`. -/
theorem T_379_left (h : P_12 R) : P_75.left R := by
  dsimp [P_12, P_75, RingProperty.left] at h ⊢
  obtain ⟨hreg, hred⟩ := h
  exact fun M _ _ => sInf_coatoms_eq_bot_of_stronglyRegular hreg M

/-- DART `LOG_000379`: *"ring is strongly regular `===>` ring is V ring on the left and right"*.

`P_12` (strongly regular = von Neumann regular + reduced) is a `SymmetricRingProperty`; `P_75`
(V ring) is a plain `RingProperty` formalized on the left, so DART's "on the left and right"
(side code 1) is `P_75.left R ∧ P_75.right R`. Because `P_12` is symmetric, the right-hand half is
the left-hand statement applied to `Rᵐᵒᵖ`, so the whole content is `T_379_left`.

The statement is true: a strongly regular ring is a subdirect product of division
rings, all of its one-sided ideals are two-sided, and every left ideal is an intersection of
maximal left ideals — Villamayor's criterion for a left V ring (Goodearl, *von Neumann Regular
Rings*, Ch. 3; Michler–Villamayor, *On rings whose simple modules are injective*, J. Algebra 25
(1973) 185–201). -/
@[dart_ring_theorem]
theorem T_379 : P_12 R → P_75.left R ∧ P_75.right R := by
  intro h
  exact ⟨T_379_left h, T_379_left (R := Rᵐᵒᵖ) ((P_12.symmetric_iff R).mp h)⟩

end DartLean
