module

public import DartLean.Slop.Annihilators.McCoyCornerTriangular
public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101144` — left FPF ∧ right quasi-duo ⟹ left McCoy

**Proof** (stated and proved for the mirror, then transported along `Rᵐᵒᵖ`).  This project's own:
DaRT's publications were searched for FPF / pseudo-Frobenius together with McCoy; none states this.
Let `f g = 0` with `g ≠ 0`, let `aᵢ` be the coefficients of `f`, and suppose no `r ≠ 0` has
`aᵢ r = 0` for all `i`.
1. The right ideal `L = Σ aᵢ R` is finitely generated and faithful (`L r = 0 ⟹ aᵢ r = 0 ⟹ r = 0`),
   hence a generator by right FPF: there is a surjection `Lⁿ ↠ R_R`, i.e. right-linear
   `φ₁, …, φₙ : L → R` and `vₖ ∈ L` with `Σ φₖ(vₖ) = 1`.
2. *Transport (Lemma F).*  For each `k`, `fₖ = Σ φₖ(aᵢ) xⁱ` has `fₖ g = 0`, since
   `Σ φₖ(aᵢ) bⱼ = φₖ(Σ aᵢ bⱼ) = 0`.
3. Concatenate: `F = Σₖ x^{N k} fₖ` with `N > deg f`, so `F g = 0` and every `φₖ(aᵢ)` is a
   coefficient of `F`.  By left quasi-duo (`exists_isMaximal_coeff_mem`, a Toeplitz argument) all coefficients of `F` lie in one maximal left ideal `𝔪`, which is two-sided.
4. Then `φₖ(L) ⊆ 𝔪` (`φₖ(aᵢ s) = φₖ(aᵢ) s ∈ 𝔪`), so `1 = Σ φₖ(vₖ) ∈ 𝔪`, a contradiction.

Only "finitely generated faithful one-sided ideals are generators" is used from FPF.
-/

namespace FPFQDMcCoy

open Polynomial MulOpposite

variable {R : Type u} [Ring R]

/-- **T_101144 core** (mirror form).  Right FPF, left quasi-duo: `f g = 0`, `g ≠ 0` gives a nonzero
common right annihilator of the coefficients of `f`. -/
theorem exists_right_annihilator (h79 : P_79.right R) (h96 : P_96.left R) {f g : R[X]}
    (hg : g ≠ 0) (hfg : f * g = 0) : ∃ r : R, r ≠ 0 ∧ ∀ i, f.coeff i * r = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set N := f.natDegree + 1 with hN
  set L : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ (Set.range fun i : Fin N => f.coeff i) with hL
  have hmemL : ∀ i, f.coeff i ∈ L := by
    intro i
    by_cases hi : i < N
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact L.zero_mem
  set α : ℕ → L := fun i => ⟨f.coeff i, hmemL i⟩ with hα
  have hα0 : ∀ i, N ≤ i → α i = 0 :=
    fun i hi => Subtype.ext (coeff_eq_zero_of_natDegree_lt (by omega))
  have hfin : Module.Finite Rᵐᵒᵖ L :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hfaith : FaithfulSMul Rᵐᵒᵖ L := by
    refine ⟨fun {x y} hxy => ?_⟩
    have hann : ∀ i, f.coeff i * (unop x - unop y) = 0 := by
      intro i
      have := congrArg Subtype.val (hxy (α i))
      simp only [Submodule.coe_smul, hα] at this
      rw [mul_sub, sub_eq_zero]
      simpa [MulOpposite.smul_eq_mul_unop] using this
    by_contra hne
    have hne' : unop x - unop y ≠ 0 := sub_ne_zero.mpr (fun h => hne (unop_injective h))
    obtain ⟨i, hi⟩ := hcon _ hne'
    exact hi (hann i)
  obtain ⟨n, ψ, hψ⟩ := h79 L hfin hfaith
  obtain ⟨v, hv⟩ := hψ 1
  set φ : Fin n → L →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := fun k => ψ ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => L) k with hφ
  have hsum : ∑ k, φ k (v k) = 1 := by
    rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    rfl
  set c : Fin n → ℕ → R := fun k i => unop (φ k (α i)) with hc
  have hc0 : ∀ k i, N ≤ i → c k i = 0 := fun k i hi => by
    simp only [hc, hα0 i hi, map_zero, unop_zero]
  -- the transported polynomials `fₖ = Σ φₖ(aᵢ) xⁱ`
  set fk : Fin n → R[X] := fun k => ∑ i ∈ Finset.range N, C (c k i) * X ^ i with hfk
  have hfkc : ∀ k j, (fk k).coeff j = c k j := by
    intro k j
    simp only [hfk, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · exact (hc0 k j (by simpa using hj)).symm
  have hfkg : ∀ k, fk k * g = 0 := by
    intro k
    ext s
    rw [coeff_mul, coeff_zero]
    simp only [hfkc]
    have hL0 : ∑ x ∈ Finset.antidiagonal s, op (g.coeff x.2) • α x.1 = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, hα, op_smul_eq_mul, Submodule.coe_zero]
      rw [← coeff_mul, hfg, coeff_zero]
    have := congrArg (fun y => unop (φ k y)) hL0
    simp only [map_sum, map_smul, smul_eq_mul, Finset.unop_sum, unop_mul, unop_op, map_zero,
      unop_zero] at this
    simpa [hc] using this
  -- concatenate them into one polynomial `F`
  set F : R[X] := ∑ k : Fin n, X ^ (N * (k : ℕ)) * fk k with hF
  have hFg : F * g = 0 := by
    rw [hF, Finset.sum_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [mul_assoc, hfkg k, mul_zero]
  have hFc : ∀ (k : Fin n) i, i < N → F.coeff (N * k + i) = c k i := by
    intro k i hi
    rw [hF, finsetSum_coeff, Finset.sum_eq_single k]
    · rw [coeff_X_pow_mul', hfkc, Nat.add_sub_cancel_left]
      exact ite_eq_left (Nat.le_add_right _ _)
    · intro k' _ hk'
      rw [coeff_X_pow_mul']
      split_ifs with hle
      · rw [hfkc]
        have hlt : (k' : ℕ) < k := by
          by_contra hge
          have hgt : (k : ℕ) < k' := lt_of_le_of_ne (not_lt.mp hge) (fun h => hk' (Fin.ext h.symm))
          have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hgt)
          rw [Nat.mul_succ] at this
          omega
        have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        exact hc0 k' _ (by omega)
      · rfl
    · intro h; exact absurd (Finset.mem_univ k) h
  obtain ⟨𝔪, hmax, hall⟩ := LocalQuasiDuoMcCoy.exists_isMaximal_coeff_mem h96 hg hFg
  have hc𝔪 : ∀ k i, c k i ∈ 𝔪 := by
    intro k i
    by_cases hi : i < N
    · rw [← hFc k i hi]; exact hall _
    · rw [hc0 k i (by omega)]; exact 𝔪.zero_mem
  have hφ𝔪 : ∀ k (x : L), unop (φ k x) ∈ 𝔪 := by
    intro k x
    obtain ⟨x, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hc𝔪 k i
    | zero =>
      have : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
      rw [this, map_zero, unop_zero]
      exact 𝔪.zero_mem
    | add y z hy hz ihy ihz =>
      have : (⟨y + z, L.add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [this, map_add, unop_add]
      exact 𝔪.add_mem ihy ihz
    | smul a y hy ihy =>
      have : (⟨a • y, L.smul_mem a hy⟩ : L) = a • ⟨y, hy⟩ := rfl
      rw [this, map_smul, smul_eq_mul, unop_mul]
      exact h96 𝔪 hmax _ ihy _
  apply hmax.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : R) = ∑ k, unop (φ k (v k)) := by
    rw [← Finset.unop_sum, hsum, unop_one]
  rw [h1]
  exact Ideal.sum_mem _ fun k _ => hφ𝔪 k (v k)

end FPFQDMcCoy

variable {R : Type u} [Ring R]

/-- Mirror of **T_101144** (`3:79 ∧ 2:96 ⟹ 3:156`): *a right FPF, left quasi-duo ring is right
McCoy.* -/
theorem T_101144_right : P_79.right R ∧ P_96.left R → P_156.right R :=
  fun ⟨h79, h96⟩ => McCoyCorner.P_156_right_of fun _ _ _ hg hfg =>
    FPFQDMcCoy.exists_right_annihilator h79 h96 hg hfg

/-- **T_101144** (matching `T_101144/LOG.yaml`, `2:79 ∧ 3:96 ⟹ 2:156`): *a left finitely
pseudo-Frobenius, right quasi-duo ring is left McCoy.* -/
@[dart_ring_theorem]
theorem T_101144 : P_79.left R ∧ P_96.right R → P_156.left R := by
  rintro ⟨h79, h96⟩
  exact (RingProperty.left_iff_right_op (P := P_156) R).mpr
    (T_101144_right (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h79, h96⟩)

end DartLean
