module

public import DartLean.Slop.Rings.R_86.Model
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_51.Meta
public import DartLean.Slop.RingProperties.P_6.Def
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.Slop.Rings.R_86.Spec
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Divisibility.ACCPDegree
public import DartLean.Slop.Rings.R_187.Properties
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # `R_86`: ring-property facts

Proofs of `P_m` facts about `R_86` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open R_86

/-- **`PROP_000006` (semiprimitive) holds for `RING_000086`.**  If `f ∈ J(R)` then
`1 - f·(tE₀₀)` is a unit, hence a rational `c` (the units of `R_86` are `ℚ^×`,
`exists_ratR_of_isUnit`).  So `f·tE₀₀ = 1 - c` is a rational: if it is `0` then `f = 0` (domain);
otherwise `deg86 (tE₀₀) = 0` would make `tE₀₀` a unit, which it is not
(`R_86.not_isUnit_t_smul_E`). -/
@[dart_ring_property]
theorem P_6_R_86 : P_6 R_86 := by
  have := R_86_isDomain
  change Ring.jacobson R_86 = ⊥
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hf (-tE 0 0)
  obtain ⟨c, -, hc⟩ := exists_ratR_of_isUnit hu
  have hfs : f * tE 0 0 = ratR (1 - c) := by
    have e : ratR (1 - c) = 1 - ratR c := by
      rw [eq_sub_iff_add_eq, ← ratR_add, sub_add_cancel, ratR_one]
    rw [e, ← hc]
    noncomm_ring
  by_cases hd : 1 - c = 0
  · rw [hd, ratR_zero] at hfs
    exact (mul_ne_zero hf0 tE00_ne_zero) hfs
  · have hdeg := (deg86_mul hf0 tE00_ne_zero).2
    have h0 : deg86 (ratR (1 - c)) = 0 := by
      have hne : ratR (1 - c) ≠ 0 := fun h => hd (ratR_injective (h.trans ratR_zero.symm))
      have h2 : deg86 (1 : R_86) = 0 := by simp [deg86]
      have h3 : ratR ((1 - c) * (1 - c)⁻¹) = 1 := by rw [mul_inv_cancel₀ hd, ratR_one]
      have h4 := (deg86_mul hne (show ratR (1 - c)⁻¹ ≠ 0 from fun h =>
        inv_ne_zero hd (ratR_injective (h.trans ratR_zero.symm)))).2
      rw [← ratR_mul, h3, h2] at h4
      omega
    rw [hfs, h0] at hdeg
    have hs0 : deg86 (tE 0 0) = 0 := by omega
    exact R_86.not_isUnit_t_smul_E 0 0 (isUnit_of_deg86_eq_zero tE00_ne_zero hs0)

end

section

open R_86

/-- **`PROP_000027` (stable range 1) fails for `RING_000086`.**  With `s = tE₀₀`, `a = s`,
`b = 1 - s²`, `x = s` we have `x a + b = 1`.  If `a + y b` were a unit it would be a rational `c`
(`exists_ratR_of_isUnit`); but the characters `chi11 (±1)` (the `(1,1)` entry of the
upper-triangular specialization at `X₁`, `t ↦ ±1`) send `s ↦ ±1`, hence `b ↦ 0`, giving
`c = 1` and `c = -1`. -/
@[dart_ring_property]
theorem not_P_27_R_86 : ¬ P_27 R_86 := by
  intro h0
  have h : ∀ a b x : R_86, x * a + b = 1 → ∃ y : R_86, IsUnit (a + y * b) := h0
  set s := tE 0 0 with hs
  obtain ⟨y, hy⟩ := h s (1 - s * s) s (by noncomm_ring)
  obtain ⟨c, -, hc⟩ := exists_ratR_of_isUnit hy
  have e1 := congrArg (chi11 1) hc
  have e2 := congrArg (chi11 (-1)) hc
  simp only [map_add, map_mul, map_sub, map_one, hs, chi11_tE00, (chi_ratR _ _).2] at e1 e2
  norm_num at e1 e2
  linarith

end

section

/-! ### `RING_000086` is a PI ring (`PROP_000051`)

DART records `PROP_000051` as `has_on_left = has_on_right = true` for `RING_000086`, with the
recorded reason *"Subring of a matrix ring over a field"* — and that is exactly the proof here,
with **no** appeal to Bergman's division ring `D`: `R_86` is by construction a `ℚ`-subalgebra of `M₂(K)` for `K = ℚ(t, x_{ij})`, and

* `M₂(K)` is PI, satisfying the standard identity `s₅` (`P51.P_51_matrix`: the four matrix units
  span it over the central subfield `K`);
* PI passes to subrings (`MP_3_P_51`).

`P_51` is a `SymmetricRingProperty`, so this covers both recorded sides. -/

@[dart_ring_property]
theorem P_51_R_86 : P_51 R_86 :=
  MP_3_P_51 R_86sub.toSubring (P51.P_51_matrix K_86 2)

end

section

open MvPolynomial Matrix R_86

/-! ### `RING_000086` is not left FPF (`PROP_000079`)

The rows `e₀ = (E₀₀, E₀₂)`, `e₁ = (E₂₀, E₂₂)` of the idempotent `E = (E_{pq}) ∈ M₂(R)` span a
finitely generated left submodule `M` of `R²`, faithful because `R` is a domain and `E₀₀ ≠ 0`.
Since `eᵢ = Σⱼ E_{ij} eⱼ`, every linear map `φ : M → R` satisfies `φ(eᵢ) = Σⱼ E_{ij} φ(eⱼ)`, so
its image lies in the kernel of the character `chi00 0 : R → ℚ` (which kills every `E_{pq}`).
Hence no map `Mⁿ → R` hits `1`: `M` is not a generator. -/

namespace R_86

/-- The row `eᵢ` of `E`. -/
noncomputable def row (i : Fin 2) : Fin 2 → R_86 := fun j => eE i j

/-- The left submodule of `R²` spanned by the rows of `E`. -/
noncomputable def M : Submodule R_86 (Fin 2 → R_86) := Submodule.span R_86 {row 0, row 1}

theorem row_mem (i : Fin 2) : row i ∈ M := by
  fin_cases i
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

theorem row_eq (i : Fin 2) : row i = eE i 0 • row 0 + eE i 1 • row 1 := by
  funext k
  simp [row, eE_idem]

theorem chi_map (g : ↥M →ₗ[R_86] R_86) (m : ↥M) : chi00 0 (g m) = 0 := by
  have hrow : ∀ i, chi00 0 (g ⟨row i, row_mem i⟩) = 0 := by
    have h : ∀ i, g ⟨row i, row_mem i⟩ =
        eE i 0 * g ⟨row 0, row_mem 0⟩ + eE i 1 * g ⟨row 1, row_mem 1⟩ := by
      intro i
      have : (⟨row i, row_mem i⟩ : ↥M) =
          eE i 0 • (⟨row 0, row_mem 0⟩ : ↥M) + eE i 1 • (⟨row 1, row_mem 1⟩ : ↥M) :=
        Subtype.ext (row_eq i)
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    intro i
    rw [h, map_add, map_mul, map_mul, chi00_eE, chi00_eE, zero_mul, zero_mul, add_zero]
  obtain ⟨m, hm⟩ := m
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hm
  have : (⟨a • row 0 + b • row 1, hm⟩ : ↥M) =
      a • (⟨row 0, row_mem 0⟩ : ↥M) + b • (⟨row 1, row_mem 1⟩ : ↥M) := rfl
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    hrow, hrow, mul_zero, mul_zero, add_zero]

theorem M_faithful : FaithfulSMul R_86 ↥M := by
  have := R_86_isDomain
  refine ⟨fun {r s} h => ?_⟩
  have h0 := congrArg (fun m : ↥M => (m : Fin 2 → R_86) 0) (h ⟨row 0, row_mem 0⟩)
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, row] at h0
  exact mul_right_cancel₀ eE00_ne_zero h0

end R_86

open R_86 in
/-- **`PROP_000079` (FPF) fails on the left for `RING_000086`**: the row module of the
idempotent `E` is finitely generated and faithful but every map from it to `R` lands in the
proper ideal `ker chi00`. -/
@[dart_ring_property]
theorem not_P_79_left_R_86 : ¬ P_79.left R_86 := by
  intro h
  have hfin : Module.Finite R_86 ↥M :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  obtain ⟨n, f, hf⟩ := h ↥M hfin M_faithful
  obtain ⟨w, hw⟩ := hf 1
  have hsum : f w = ∑ i, (f ∘ₗ LinearMap.single R_86 (fun _ : Fin n => ↥M) i) (w i) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    simp
  have h0 : chi00 0 (f w) = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ => chi_map _ _
  rw [hw, map_one] at h0
  exact one_ne_zero h0

end

section

open R_86

/-- **`PROP_000088` (ACC on principal left ideals) holds for `RING_000086`.**  The degree
`deg86 r = totalDegree (det Θ r)` of the generic-matrix model is additive on nonzero elements,
and an element of degree `0` is a nonzero rational, hence a unit
(`ACCPDegree.P_88_left_of_degree`). -/
@[dart_ring_property]
theorem P_88_left_R_86 : P_88.left R_86 :=
  ACCPDegree.P_88_left_of_degree deg86 (fun _ _ hx hy => deg86_mul hx hy)
    (fun _ hx h => isUnit_of_deg86_eq_zero hx h)

end

section

open MvPolynomial Matrix R_86

/-! ### `RING_000086` is not left quasi-duo (`PROP_000096`)

Specializing the generic matrix at the integer involution
`X₀ = [[0,0,1,1],[0,1,0,0],[0,1,-1,0],[1,-1,1,0]]` and `t ↦ 0` sends
`E₀₀ ↦ e₂₂`, `E₂₀ ↦ e₁₂ - e₂₂`, `E₂₂ ↦ e₂₁ + e₂₂`, so the specialization `R_86 → M₂(ℚ)` is
surjective; quasi-duo passes to images (`P_96_left_of_surjective`) and `M₂(ℚ)` is not left
quasi-duo (`R_187.Core.not_P_96_left_matrix`). -/

namespace R_86

/-- Left quasi-duo passes along a surjective ring hom. -/
theorem P_96_left_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_96.left R) : P_96.left S := by
  intro J hJ x hx r
  have hJ' : (J.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective (f := f) hf
  obtain ⟨x', rfl⟩ := hf x
  obtain ⟨r', rfl⟩ := hf r
  have := h (J.comap f) hJ' x' (by simpa [Ideal.mem_comap] using hx) r'
  simpa [Ideal.mem_comap] using this

/-- The integer involution `X₀`. -/
def X0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks !![0, 0; 0, 1] !![1, 1; 0, 0] !![0, 1; 1, -1] !![-1, 0; 1, 0]

theorem X0_mul_self : X0 * X0 = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [X0, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The specialization at `X₀`, `t ↦ 0`. -/
noncomputable abbrev sp : R_86 →+* Matrix (Fin 2) (Fin 2) ℚ := spec86 X0 X0 X0_mul_self 0

theorem sp_eE (p q : Fin 2) :
    sp (eE p q) = blk (X0 * Matrix.fromBlocks 1 0 0 0 * X0) p q := spec86_eE _ _ _ _ p q

theorem sp_00 : sp (eE 0 0) = Matrix.single 1 1 1 := by
  rw [sp_eE]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, X0, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      Matrix.toBlocks₁₁, Matrix.one_apply]

theorem sp_10 : sp (eE 1 0 + eE 0 0) = Matrix.single 0 1 1 := by
  rw [map_add, sp_eE, sp_eE]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, X0, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.one_apply]

theorem sp_11 : sp (eE 1 1 - eE 0 0) = Matrix.single 1 0 1 := by
  rw [map_sub, sp_eE, sp_eE]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, X0, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.one_apply]

theorem sp_surjective : Function.Surjective sp := by
  have hs : ∀ i j : Fin 2, Matrix.single i j (1 : ℚ) ∈ sp.range := by
    have h11 : Matrix.single 1 1 (1 : ℚ) ∈ sp.range := ⟨_, sp_00⟩
    have h01 : Matrix.single 0 1 (1 : ℚ) ∈ sp.range := ⟨_, sp_10⟩
    have h10 : Matrix.single 1 0 (1 : ℚ) ∈ sp.range := ⟨_, sp_11⟩
    have h00 : Matrix.single 0 0 (1 : ℚ) ∈ sp.range := by
      have := sp.range.mul_mem h01 h10
      rwa [Matrix.single_mul_single_same, one_mul] at this
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  intro M
  have hM : M ∈ sp.range := by
    rw [Matrix.matrix_eq_sum_single M]
    refine sp.range.sum_mem fun i _ => sp.range.sum_mem fun j _ => ?_
    have : Matrix.single i j (M i j) = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (M i j) *
        Matrix.single i j 1 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_single, smul_eq_mul,
        mul_one]
    rw [this]
    refine sp.range.mul_mem ⟨ratR (M i j), ?_⟩ (hs i j)
    exact spec86_ratR _ _ _ _ _
  exact hM

end R_86

/-- **`PROP_000096` (quasi-duo) fails on the left for `RING_000086`**: `R_86` maps onto
`M₂(ℚ)`, which is not left quasi-duo. -/
@[dart_ring_property]
theorem not_P_96_left_R_86 : ¬ P_96.left R_86 := fun h =>
  R_187.Core.not_P_96_left_matrix ℚ (R_86.P_96_left_of_surjective _ R_86.sp_surjective h)

end

/-- **`PROP_000008` (domain) for `RING_000086`**. -/
@[dart_ring_property]
theorem P_8_R_86 : P_8 R_86 :=
  R_86_isDomain

end DartLean
