module

public import Mathlib.LinearAlgebra.Finsupp.Span
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.ChainConditions.GoldieDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100445` — a serial ring has finite uniform dimension

**Citation** (`T_100445/CITE.yaml`): A. Facchini, *Module Theory: Endomorphism Rings and Direct Sum
Decompositions in Some Classes of Modules*, Progress in Math. 167, Birkhäuser (1998), §6.1, remark
after the definition of a Goldie ring: a right serial ring is a finite direct sum of uniserial
right ideals, so it has finite right uniform dimension, and it is right Goldie iff it has ACC on
right annihilators.

**Statement vs. entry.**  Generalized.  The entry was *right serial ⟹ (ACC on right annihilators ⟺
right Goldie)*; the row proved here is the stronger fact behind it, *right serial ⟹ finite right
uniform dimension* (`T_100445`; Facchini's remark states it in passing).  Together with `T_116`
(Goldie ⟺ ACC on annihilators ∧ finite uniform dimension) it gives the entry's iff, kept below as
`goldie_iff_P_89_of_P_77_right` (mirror `goldie_iff_P_89_of_P_77_left`).  The left mirror of the
row is `P_85_left_of_P_77_left`, so the row is `symmetric: false`.

Proof: in a decomposition `R = ⨁ fᵢ` into uniserial left ideals, `1` lies in a finite subsum, so
`R = ⨁_{i ∈ s} fᵢ` for a finite `s`.  Each nonzero `fᵢ` is uniform (two nonzero submodules of a
chain meet in the smaller one), so `R` is a finite direct sum of uniform left ideals and has finite
uniform dimension (`hasFiniteUniformDimension_of_isUniformSum`).  Then `T_116_mirror`
(Goldie ⟺ ACC annihilators ∧ finite uniform dimension) finishes. -/

variable {R : Type u} [Ring R]

/-- **A left serial ring has finite left uniform dimension.** -/
theorem P_85_left_of_P_77_left (h : P_77.left R) : P_85.left R := by
  classical
  obtain ⟨ι, f, hind, hsup, hchain⟩ := h
  -- each nonzero summand is uniform
  have hunif : ∀ i, f i ≠ ⊥ → IsUniformSubmodule (f i) := fun i hi =>
    ⟨hi, fun K L hK hL hK0 hL0 => by
      rcases hchain i K L hK hL with hKL | hLK
      · rwa [inf_eq_left.mpr hKL]
      · rwa [inf_eq_right.mpr hLK]⟩
  -- finite subsums are finite uniform sums
  have hsum : ∀ s : Finset ι, ∃ n, IsUniformSum n (⨆ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [isUniformSum_zero_iff]⟩
    | insert a s ha ih =>
      obtain ⟨n, hn⟩ := ih
      rw [Finset.iSup_insert]
      by_cases ha0 : f a = ⊥
      · exact ⟨n, by rwa [ha0, bot_sup_eq]⟩
      · exact ⟨n + 1, f a, _, hunif a ha0, hn, hind.disjoint_biSup ha, rfl⟩
  -- `1` lies in a finite subsum, which is therefore everything
  have h1 : (1 : R) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := (Submodule.mem_iSup_iff_exists_finset).mp h1
  have htop : (⨆ i ∈ s, f i) = ⊤ := Ideal.eq_top_of_isUnit_mem _ hs isUnit_one
  obtain ⟨n, hn⟩ := hsum s
  rw [htop] at hn
  exact hasFiniteUniformDimension_of_isUniformSum hn isEssential_top

/-- Left serial ⟹ (ACC on left annihilators ⟺ left Goldie): the entry's original iff, left side. -/
theorem goldie_iff_P_89_of_P_77_left (h77 : P_77.left R) : P_89.left R ↔ P_86.left R := by
  rw [T_116_mirror]
  exact ⟨fun h => ⟨h, P_85_left_of_P_77_left h77⟩, And.left⟩

/-- Right serial ⟹ (ACC on right annihilators ⟺ right Goldie): the entry's original iff (Facchini). -/
theorem goldie_iff_P_89_of_P_77_right (h77 : P_77.right R) : P_89.right R ↔ P_86.right R :=
  goldie_iff_P_89_of_P_77_left (R := Rᵐᵒᵖ) h77

/-- **T_100445** (`T_100445/LOG.yaml`, DaRT side codes `3 ⟹ 3`): *right serial ⟹ finite right uniform
dimension*. -/
@[dart_ring_theorem]
theorem T_100445 (h77 : P_77.right R) : P_85.right R :=
  P_85_left_of_P_77_left (R := Rᵐᵒᵖ) h77

end DartLean
