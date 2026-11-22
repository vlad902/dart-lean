module

public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100502` — a Kasch ring (on either side) is not a ?-ring

**Citation:** none found (own argument, lemma (L1)).

Proof: by `QRing.exists_regular_mem_maximal` some maximal ideal `N` contains a non-zero-divisor
`x`.  Kasch embeds the simple module `R ⧸ N` into `R`; the image `s ≠ 0` of `1 + N` is killed by
`N ∋ x`, so `x s = 0`, a contradiction.

**Strengthening.** DaRT's row has Kasch on both sides (side `1`); one side suffices (side `4`).
Arithmeticity and the h-local clause of `P_175` are not used. -/

variable {R : Type u} [Ring R]

/-- **T_100502** (DaRT side codes `4 ⟹ ¬0`): a left or right Kasch ring is not a ?-ring. -/
@[dart_ring_theorem]
theorem T_100502 : P_81.left R ∨ P_81.right R → ¬ P_175 R := by
  rintro h ⟨hcomm, -, ⟨P, hP0, hP, hmin, hch, -, -⟩, hnl⟩
  have hl : P_81.left R := h.elim id (RingProperty.left_iff_right_of_isMulCommutative (P := P_81) hcomm).mpr
  obtain ⟨N, hN, x, hxN, hreg⟩ : ∃ N : Ideal R, N.IsMaximal ∧ ∃ x ∈ N, ∀ y, x * y = 0 → y = 0 := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact QRing.exists_regular_mem_maximal hP hmin hch hP0 hnl
  have hs : IsSimpleModule R (R ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN.out
  obtain ⟨I, -, ⟨e⟩⟩ := hl (R ⧸ N) hs
  have h1 : (Submodule.Quotient.mk 1 : R ⧸ N) ≠ 0 := fun h0 =>
    hN.ne_top ((Ideal.eq_top_iff_one _).mpr ((Submodule.Quotient.mk_eq_zero N).mp h0))
  have hx : x • (Submodule.Quotient.mk 1 : R ⧸ N) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact hxN
  have hs0 : ((e (Submodule.Quotient.mk 1) : I) : R) = 0 := by
    refine hreg _ ?_
    have := congrArg (fun m => ((m : I) : R)) (e.map_smul x (Submodule.Quotient.mk 1))
    simp only [hx, map_zero, ZeroMemClass.coe_zero, SetLike.val_smul, smul_eq_mul] at this
    exact this.symm
  exact h1 (e.injective (by rw [map_zero]; exact Subtype.ext hs0))

end DartLean
