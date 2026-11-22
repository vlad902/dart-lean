module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.Distributive.FlatArithmetical

@[expose] public section

universe u

namespace DartLean

/-! # `T_100275` — a commutative ring of weak global dimension `≤ 1` is arithmetical and reduced

**Citation** (`T_100275/CITE.yaml`): S. Glaz and R. Schwarz, *Prüfer conditions in commutative
rings*, Arab. J. Sci. Eng. 36 (2011), no. 6, 967–983, Theorem 4.2 (a commutative ring of weak
global dimension at most one is arithmetical and reduced; Jensen).

**Statement vs entry:** same; `T_100275_le` is stated for `wgd ≤ 1`, the tagged row `T_100275` for `= 1`.  Arithmetical is `P_159_of_weakGlobalDim_le_one`.
Reduced: if `x² = 0`, the relation `x · x = 0` in the flat module `Rx` is trivial, i.e.
`x = ∑ aⱼ dⱼ x` with `x aⱼ = 0`, so `x = ∑ dⱼ (aⱼ x) = 0`. -/

/-- A commutative ring of weak global dimension `≤ 1` is arithmetical (S. Glaz, *Commutative
Coherent Rings*, LNM 1371, Corollary 4.2.6): every ideal is flat
(`flat_ideal_of_weakGlobalDim_le_one`), so `P_159_of_flat_fg` applies. -/
theorem P_159_of_weakGlobalDim_le_one {R : Type u} [Ring R] :
    P_1 R ∧ weakGlobalDim R ≤ 1 → P_159 R := by
  rintro ⟨hcomm, hw⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact P_159_of_flat_fg fun I _ => flat_ideal_of_weakGlobalDim_le_one hw I

/-- A commutative ring whose principal ideals are flat is reduced. -/
theorem isReduced_of_isFlat_span_singleton {R : Type u} [CommRing R]
    (h : ∀ a : R, IsFlat R (Ideal.span {a})) : IsReduced R := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦ ?_
  have hrel : ∑ i : Fin 1, (fun _ ↦ x) i •
      (fun _ ↦ (⟨x, Ideal.mem_span_singleton_self x⟩ : Ideal.span {x})) i = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Subtype.ext (by simpa [pow_two] using hx)
  obtain ⟨k, A, y, hxA, hA⟩ := h x hrel
  have hy : ∀ j, ∃ d, d * x = (y j : R) := fun j ↦ Ideal.mem_span_singleton'.mp (y j).property
  choose d hd using hy
  have hx0 := congrArg Subtype.val (hxA 0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, ← hd] at hx0
  rw [hx0]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have : x * A 0 j = 0 := by simpa using hA j
  linear_combination d j * this

variable {R : Type u} [Ring R]

/-- **T_100275**: *commutative ∧ weak global dimension `≤ 1` ⟹ arithmetical ∧ reduced*. -/
theorem T_100275_le : P_1 R ∧ weakGlobalDim R ≤ 1 → P_159 R ∧ P_10 R := by
  rintro ⟨hcomm, hw⟩
  refine ⟨P_159_of_weakGlobalDim_le_one ⟨hcomm, hw⟩, ?_⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact isReduced_of_isFlat_span_singleton fun a ↦ by
    intro l c x hx
    exact isFlat_ideal_of_weakGlobalDim_le_one hw _ hx

/-- **T_100275** (`T_100275/LOG.yaml`), the row's exact value `1` of `T_100275_le`. -/
@[dart_ring_theorem]
theorem T_100275 : weakGlobalDim R = 1 ∧ P_1 R → P_159 R ∧ P_10 R := fun ⟨hw, h⟩ =>
  T_100275_le ⟨h, hw.le⟩

end DartLean
