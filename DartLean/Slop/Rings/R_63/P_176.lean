module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Rings.R_63.Socle
public import DartLean.Slop.Rings.R_63.Def
public import DartLean.Slop.Idealization.TrivialExtensionOverInt

@[expose] public section

universe u

namespace DartLean

/-! # `RING_000063` is **not** semi-Noetherian (`PROP_000176`, recorded **false**)

DART's reason: *"the ideal `{0} × ℤ_{p^∞}` lacks a maximal submodule."*

`R_63 = ℤ ⋉ ℤ(2^∞)`, and the ideals contained in `N = 0 ⋉ ℤ(2^∞)` are exactly the `ℤ`-submodules
of `ℤ(2^∞)` (`TrivInt.idealToSub`), which form the strictly increasing chain
`J 0 < J 1 < J 2 < ⋯` with union `N`, where `J k = R ∙ (0, e k)`
(`Pru2.PruferTwo.exists_smul_e` gives the union, `Pru2.PruferTwo.smul_e_ne_e_succ` the
strictness).  A maximal submodule `A < N` would have to sit below some `J k` (the lattice below
`N` is a chain), and `J k` is then a strictly intermediate submodule — contradiction. -/

namespace R_63T

open TrivSqZeroExt in
/-- `J k = R ∙ (0, e k)`, the `k`-th step of the chain exhausting `0 ⋉ ℤ(2^∞)`. -/
noncomputable def chainIdeal (k : ℕ) : Ideal R_63T.{u} :=
  Ideal.span {inr (Pru2.PruferTwo.e k)}

open TrivSqZeroExt in
theorem chainIdeal_le_ker (k : ℕ) :
    chainIdeal.{u} k ≤ kerIdeal ℤ Pru2.PruferTwo.{u} := by
  rw [chainIdeal, Ideal.span_le, Set.singleton_subset_iff]
  exact TrivInt.mem_kerIdeal_iff_fst.mpr (fst_inr _ _)

open TrivSqZeroExt in
/-- The chain is **strictly** increasing: `(0, e (k+1)) ∉ J k`. -/
theorem chainIdeal_ne_ker (k : ℕ) :
    chainIdeal.{u} k ≠ kerIdeal ℤ Pru2.PruferTwo.{u} := by
  intro h
  have hmem : (inr (Pru2.PruferTwo.e (k + 1)) : R_63T.{u}) ∈ kerIdeal ℤ Pru2.PruferTwo.{u} :=
    TrivInt.mem_kerIdeal_iff_fst.mpr (fst_inr _ _)
  rw [← h, chainIdeal, Ideal.mem_span_singleton'] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [mul_inr] at hr
  exact Pru2.PruferTwo.smul_e_ne_e_succ k (fst r) (by
    have := congrArg TrivSqZeroExt.snd hr
    rwa [snd_inr, snd_inr] at this)

open TrivSqZeroExt in
/-- The chain **exhausts** `0 ⋉ ℤ(2^∞)`: every element of `ℤ(2^∞)` is a multiple of some `e k`. -/
theorem exists_mem_chainIdeal {z : R_63T.{u}} (hz : z ∈ kerIdeal ℤ Pru2.PruferTwo.{u}) :
    ∃ k, z ∈ chainIdeal.{u} k := by
  obtain ⟨k, m, hm⟩ := Pru2.PruferTwo.exists_smul_e (snd z)
  refine ⟨k, ?_⟩
  have hzeq : z = (inl m : R_63T.{u}) * inr (Pru2.PruferTwo.e k) := by
    rw [inl_mul_inr', hm]
    exact TrivSqZeroExt.ext (by rw [TrivInt.mem_kerIdeal_iff_fst.mp hz, fst_inr]) (by rw [snd_inr])
  rw [chainIdeal, hzeq]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

open TrivSqZeroExt in
/-- **`R_63` is not semi-Noetherian**, stated on the underlying trivial square-zero extension. -/
theorem not_P_176_left : ¬ P_176.left R_63T.{u} := by
  classical
  intro h
  obtain ⟨A, hAN, hAne, hmax⟩ := h (kerIdeal ℤ Pru2.PruferTwo.{u}) TrivInt.kerIdeal_ne_bot
  obtain ⟨z, hzN, hzA⟩ : ∃ z ∈ kerIdeal ℤ Pru2.PruferTwo.{u}, z ∉ A := by
    by_contra hc
    push Not at hc
    exact hAne (le_antisymm hAN hc)
  obtain ⟨k, hzk⟩ := exists_mem_chainIdeal hzN
  have hnotle : ¬ (chainIdeal.{u} k ≤ A) := fun hle => hzA (hle hzk)
  have hle : A ≤ chainIdeal.{u} k :=
    (TrivInt.ideal_le_total_of_le_kerIdeal Pru2.PruferTwo.cyclic_comparable A (chainIdeal.{u} k)
      hAN (chainIdeal_le_ker k)).resolve_right hnotle
  rcases hmax (chainIdeal.{u} k) hle (chainIdeal_le_ker k) with heq | heq
  · exact hnotle (le_of_eq heq)
  · exact chainIdeal_ne_ker k heq

end R_63T

/-- **`RING_000063` is not semi-Noetherian on the left.** -/
@[dart_ring_property]
theorem not_P_176_left_R_63 : ¬ P_176.left R_63.{u} := R_63T.not_P_176_left

/-- **`RING_000063` is not semi-Noetherian on the right** either (`R_63` is commutative). -/
@[dart_ring_property]
theorem not_P_176_right_R_63 : ¬ P_176.right R_63.{u} := fun hr =>
  not_P_176_left_R_63 ((RingProperty.left_iff_right_of_isMulCommutative
    CommMagma.to_isCommutative).mpr hr)

end DartLean
