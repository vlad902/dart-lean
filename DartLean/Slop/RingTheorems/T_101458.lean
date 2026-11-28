module

public import DartLean.Slop.PI.WedderburnCornerGens
public import DartLean.Slop.RingProperties.P_19.Def

@[expose] public section

/-! # Semiprimary PI self-injective rings are quasi-Frobenius

Koike and Oshiro, *Recent development of Faith conjecture*, Theorem 1.10,
together with Kaplansky's theorem on primitive PI rings. The proof counts the
mixed corners of the radical layers over the division rings of the Wedderburn
decomposition. Self-injectivity generates each full dual by multiplication.
-/

namespace DartLean

universe u

open _root_.Cardinal SemiprimaryLayerDual WedderburnLayerCorners

variable {R : Type u} [Ring R]

/-- Semiprimary PI left self-injective rings are quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101458 : P_20 R ∧ P_51 R ∧ P_80.left R → P_19 R := by
  classical
  rintro ⟨h20, h51, h80⟩
  have : IsSemiprimaryRing R := h20
  suffices IsArtinianRing R from ⟨inferInstanceAs (IsNoetherianRing R), h80⟩
  obtain ⟨n, D, d, _, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (K R)
  let I := (i : Fin n) × Fin (d i)
  let rk (k : ℕ) (p : I × I) :=
    Module.rank (D p.1.1) (corner e (Layer R k) p.1.1 p.1.2 p.2.1 p.2.2)
  apply SemiprimaryPIFiltration.isArtinianRing_of_corner_ranks rk
  · intro k hk
    exact finite_of_finite_corners e (Layer R k) fun i a j b =>
      Module.rank_lt_aleph0_iff.mp (hk (⟨i, a⟩, ⟨j, b⟩))
  · intro k κ hκ hk
    exact boundedGenerators e (Layer R k) κ hκ fun i a j b => hk (⟨i, a⟩, ⟨j, b⟩)
  · rintro k ⟨⟨i, a⟩, ⟨j, b⟩⟩ hk hgen
    have := SemiprimaryPIFiltration.finite_center e h51 i
    have := SemiprimaryPIFiltration.finite_center e h51 j
    obtain ⟨G, hG, hspan⟩ := WedderburnColumn.exists_dual_generators i e h80 k hgen
    let eval (g : Layer R k →ₗ[K R] WedderburnColumn.Column e i) : Layer R k →+ D i :=
      { toFun := fun x => g x a
        map_zero' := by rw [map_zero]; rfl
        map_add' := fun x y => by rw [map_add]; rfl }
    obtain ⟨H, hH, hHspan⟩ := WedderburnCornerGens.exists_small_gens e i a j b hk
      (WedderburnCornerGens.res e i a j b) (WedderburnCornerGens.res_surjective e i a j b)
      (fun g s => g.comp (CentralLayerCount.rho R k s).unop) eval (fun _ _ _ => rfl) hG hspan
    exact MixedDivisionLayerCount.false_of_small_dual (rho e (Layer R k) i a j b) hHspan hk hH

/-- The right self-injective form. -/
theorem T_101458_right : P_20 R ∧ P_51 R ∧ P_80.right R → P_19 R := by
  rintro ⟨h20, h51, h80⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_101458 (R := Rᵐᵒᵖ) ⟨P_20.symmetric h20, P_51.symmetric h51, h80⟩)

end DartLean
