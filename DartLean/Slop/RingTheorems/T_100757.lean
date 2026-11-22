module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.TorchJacobsonHelpers
public import DartLean.Slop.RingTheorems.T_535

@[expose] public section

universe u

namespace DartLean

/-! # `T_100757` — torch ∧ Jacobson ⟹ Krull dimension 1

**Proof.**  This project's own proof (no published source states the rule).  Let `P` be the unique minimal prime of the torch `R`, so `R ⧸ P` is an h-local
domain.  A prime `Q ≠ P` gives a nonzero prime of `R ⧸ P`, which lies in a unique maximal ideal;
so `Q` lies in a unique maximal ideal `M`, and as `R` is Jacobson, `Q = Q.jacobson = M`
(`Torch.isMaximal_of_isJacobsonRing`).  Hence every prime is minimal or maximal: `dim R ≤ 1`.
A torch has dimension `≠ 0` (`T_535_comm`: `P` would be the only maximal ideal, but a torch is
not local), and is nontrivial. -/

/-- **T_100757**, commutative form with Mathlib's `ringKrullDim`. -/
theorem T_100757_comm {R : Type u} [CommRing R] (h : Torch.IsTorch R) [IsJacobsonRing R] :
    ringKrullDim R = 1 := by
  have hle : ringKrullDim R ≤ (1 : ℕ) :=
    Ring.krullDimLE_iff.mp (Torch.krullDimLE_one_of_isJacobsonRing h)
  have h0 : ringKrullDim R ≠ 0 := fun hd => T_535_comm hd ⟨inferInstance, h⟩
  have hbot : ringKrullDim R ≠ ⊥ := by
    obtain ⟨-, ⟨P, hPp, -⟩, -⟩ := h
    rw [Ne, ringKrullDim_eq_bot_iff_subsingleton]
    exact fun _ => hPp.ne_top (Subsingleton.elim _ _)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp hbot
  rw [← hn] at hle h0 ⊢
  induction n using ENat.recTopCoe with
  | top => exact absurd hle (by decide)
  | coe k =>
    norm_cast at hle h0 ⊢
    omega

/-- **T_100757** (matching `T_100757/LOG.yaml`, side codes `0:167 ∧ 0:125 ⟹ DIM_000001 = 1`):
*torch ∧ Jacobson ⟹ Krull dimension (classical) 1.* -/
@[dart_ring_theorem]
theorem T_100757 {R : Type u} [Ring R] : P_167 R ∧ P_125 R → ringClassicalKrullDim R = 1 := by
  rintro ⟨⟨hc, htorch⟩, ⟨hc', hjac⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have := hjac
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact T_100757_comm htorch

end DartLean
