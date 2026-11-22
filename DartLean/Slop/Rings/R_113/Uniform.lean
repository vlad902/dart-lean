module

public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import DartLean.Slop.Rings.R_113.NormalForm

@[expose] public section

namespace DartLean

/-! # Left uniform dimension of Nielsen's ring `R_113`: `7`

Work in the coordinate model `Coord ≅ R_113` (`R_113.coordEquiv`): an element is
`f₀ + s₀ b₁ + Σ g a₂ᵏa₀ + Σ f₁ a₂ᵏa₁ + Σ f₂ a₂ᵏ⁺¹ + Σ h a₂ᵏa₃ + Σ n₀ a₂ᵏb₀ + Σ n₁ a₂ᵏa₁b₀ +
Σ n₃ a₂ᵏa₃b₀`, with seven polynomial coordinates `g, f₁, f₂, h, n₀, n₁, n₃ ∈ 𝔽₂[x]`.

On the left ideal `Pure = {f₀ = s₀ = 0, n₀(0) = 0}`, left multiplication by `r` multiplies all
seven polynomial coordinates by `Q(r) = f₀(r) + x(f₁(r) + f₂(r))`, and `Q` is onto `𝔽₂[x]`.  So
`Pure ≅ 𝔽₂[x]⁶ ⊕ x𝔽₂[x]` is a direct sum of seven uniform left ideals (one per coordinate).  It
is essential: `a₀ · u` lands in `Pure` and is nonzero when `f₀(u) ≠ 0` or `s₀(u) ≠ 0`, and
`a₂ · u = x u ∈ Pure` otherwise. -/

namespace R_113

namespace Coord

open Polynomial

/-- The seven polynomial coordinates. -/
def fld (i : Fin 7) (u : Coord) : Polynomial (ZMod 2) :=
  ![u.g, u.f1, u.f2, u.h, u.n0, u.n1, u.n3] i

/-- The element whose only nonzero coordinate is the `i`-th polynomial one, equal to `p`. -/
noncomputable def single (i : Fin 7) (p : Polynomial (ZMod 2)) : Coord :=
  ⟨0, 0, if i = 0 then p else 0, if i = 1 then p else 0, if i = 2 then p else 0,
    if i = 3 then p else 0, if i = 4 then p else 0, if i = 5 then p else 0,
    if i = 6 then p else 0⟩

theorem fld_single (i j : Fin 7) (p : Polynomial (ZMod 2)) :
    fld j (single i p) = if j = i then p else 0 := by
  fin_cases i <;> fin_cases j <;> simp [fld, single]

@[simp] theorem fld_add (i : Fin 7) (u v : Coord) : fld i (u + v) = fld i u + fld i v := by
  fin_cases i <;> simp [fld]

@[simp] theorem fld_zero (i : Fin 7) : fld i (0 : Coord) = 0 := by
  fin_cases i <;> simp [fld]

/-- Elements with `f₀ = s₀ = 0` are determined by their polynomial coordinates. -/
theorem ext_fld {u v : Coord} (hu0 : u.f0 = 0) (hus : u.s0 = 0) (hv0 : v.f0 = 0)
    (hvs : v.s0 = 0) (h : ∀ i, fld i u = fld i v) : u = v := by
  ext : 1
  · rw [hu0, hv0]
  · rw [hus, hvs]
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6

@[simp] theorem sub_f0' (u v : Coord) : (u - v).f0 = u.f0 - v.f0 := by
  rw [sub_eq_add_neg, add_f0, neg_f0, sub_eq_add_neg]
@[simp] theorem sub_s0' (u v : Coord) : (u - v).s0 = u.s0 - v.s0 := by
  rw [sub_eq_add_neg, add_s0, neg_s0, sub_eq_add_neg]

theorem fld_sub (i : Fin 7) (u v : Coord) : fld i (u - v) = fld i u - fld i v := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  fin_cases i <;> simp [fld]

/-- `DartLean.R_113.A2fun q` acts on elements with `f₀ = s₀ = 0` by multiplying every coordinate by `q`. -/
theorem L_mul {u : Coord} (hu0 : u.f0 = 0) (hus : u.s0 = 0) (q : Polynomial (ZMod 2)) :
    (DartLean.R_113.A2fun q * u).f0 = 0 ∧ (DartLean.R_113.A2fun q * u).s0 = 0 ∧ ∀ i, fld i (DartLean.R_113.A2fun q * u) = q * fld i u := by
  refine ⟨by simp [hu0], by simp [hu0, hus], fun i => ?_⟩
  fin_cases i <;> simp [fld, hu0, hus]

/-- On `Pure`, left multiplication by `r` multiplies all coordinates by `Q r`. -/
theorem mul_pure (r : Coord) {u : Coord} (hu0 : u.f0 = 0) (hus : u.s0 = 0)
    (hun : u.n0.coeff 0 = 0) :
    (r * u).f0 = 0 ∧ (r * u).s0 = 0 ∧ (r * u).n0.coeff 0 = 0 ∧
      ∀ i, fld i (r * u) = qq r * fld i u := by
  have htau : tau u = 0 := by simp [tau, r0, hun, hus]
  have hr0 : r0 u = 0 := by simp [r0, hun]
  refine ⟨by simp [hu0], by simp [hu0, hus], ?_, fun i => ?_⟩
  · have h : (r * u).n0 = qq r * u.n0 := by simp [htau, hu0]
    rw [h, mul_coeff_zero, hun, mul_zero]
  · fin_cases i <;> simp [fld, htau, hr0, hu0, hus]

/-- The left ideal `Pure`. -/
def pureTail (k : ℕ) : Submodule Coord Coord where
  carrier := {u | u.f0 = 0 ∧ u.s0 = 0 ∧ u.n0.coeff 0 = 0 ∧ ∀ j : Fin 7, j.val < k → fld j u = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    obtain ⟨hu0, hus, hun, hu⟩ := hu
    obtain ⟨hv0, hvs, hvn, hv⟩ := hv
    refine ⟨by simp [hu0, hv0], by simp [hus, hvs], by simp [hun, hvn], fun j hj => ?_⟩
    rw [fld_add, hu j hj, hv j hj, add_zero]
  smul_mem' r u hu := by
    obtain ⟨hu0, hus, hun, hu⟩ := hu
    obtain ⟨h0, hs, hn, hf⟩ := mul_pure r hu0 hus hun
    exact ⟨h0, hs, hn, fun j hj => by rw [smul_eq_mul, hf, hu j hj, mul_zero]⟩

/-- The `k`-th coordinate line inside `Pure`. -/
def line (k : Fin 7) : Submodule Coord Coord where
  carrier := {u | u.f0 = 0 ∧ u.s0 = 0 ∧ u.n0.coeff 0 = 0 ∧ ∀ j : Fin 7, j ≠ k → fld j u = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    obtain ⟨hu0, hus, hun, hu⟩ := hu
    obtain ⟨hv0, hvs, hvn, hv⟩ := hv
    refine ⟨by simp [hu0, hv0], by simp [hus, hvs], by simp [hun, hvn], fun j hj => ?_⟩
    rw [fld_add, hu j hj, hv j hj, add_zero]
  smul_mem' r u hu := by
    obtain ⟨hu0, hus, hun, hu⟩ := hu
    obtain ⟨h0, hs, hn, hf⟩ := mul_pure r hu0 hus hun
    exact ⟨h0, hs, hn, fun j hj => by rw [smul_eq_mul, hf, hu j hj, mul_zero]⟩

theorem eq_zero_of_pure {u : Coord} (hu0 : u.f0 = 0) (hus : u.s0 = 0)
    (h : ∀ i, fld i u = 0) : u = 0 :=
  ext_fld hu0 hus rfl rfl fun i => by rw [h i, fld_zero]

theorem isUniform_line (k : Fin 7) : IsUniformSubmodule (line k) := by
  refine UDC.isUniformSubmodule_of_forall ((Submodule.ne_bot_iff _).mpr
    ⟨single k X, ⟨rfl, rfl, ?_, fun j hj => by simp [fld_single, hj]⟩, fun h => ?_⟩)
    fun u hu v hv hu0' hv0' => ?_
  · fin_cases k <;> simp [single]
  · have := congrArg (fld k) h
    simp [fld_single] at this
  · obtain ⟨hu0, hus, -, hu⟩ := hu
    obtain ⟨hv0, hvs, -, hv⟩ := hv
    have hku : fld k u ≠ 0 := fun h => hu0' (eq_zero_of_pure hu0 hus fun i => by
      by_cases hi : i = k
      · rw [hi, h]
      · exact hu i hi)
    have hkv : fld k v ≠ 0 := fun h => hv0' (eq_zero_of_pure hv0 hvs fun i => by
      by_cases hi : i = k
      · rw [hi, h]
      · exact hv i hi)
    obtain ⟨a0, as, af⟩ := L_mul hu0 hus (fld k v)
    obtain ⟨b0, bs, bf⟩ := L_mul hv0 hvs (fld k u)
    refine ⟨DartLean.R_113.A2fun (fld k v), DartLean.R_113.A2fun (fld k u), ?_, ?_⟩
    · rw [smul_eq_mul, smul_eq_mul]
      refine ext_fld a0 as b0 bs fun i => ?_
      rw [af, bf]
      by_cases hi : i = k
      · rw [hi, mul_comm]
      · rw [hu i hi, hv i hi, mul_zero, mul_zero]
    · rw [smul_eq_mul]
      intro h
      have := congrArg (fld k) h
      rw [af, fld_zero] at this
      exact mul_ne_zero hkv hku this

theorem pureTail_seven : pureTail 7 = ⊥ := by
  rw [eq_bot_iff]
  rintro u ⟨hu0, hus, -, hu⟩
  exact (Submodule.mem_bot _).mpr (eq_zero_of_pure hu0 hus fun i => hu i i.isLt)

theorem pureTail_eq (k : Fin 7) :
    pureTail k.val = line k ⊔ pureTail (k.val + 1) := by
  refine le_antisymm (fun u hu => ?_) (sup_le (fun u hu => ?_) (fun u hu => ?_))
  · obtain ⟨hu0, hus, hun, hu⟩ := hu
    have hdec : u = single k (fld k u) + (u - single k (fld k u)) := by abel
    rw [hdec]
    have hs4 : (single k (fld k u)).n0.coeff 0 = 0 := by
      fin_cases k <;> simp [single, fld, hun]
    refine Submodule.add_mem_sup ⟨rfl, rfl, hs4, fun j hj => by simp [fld_single, hj]⟩
      ⟨?_, ?_, ?_, fun j hj => ?_⟩
    · rw [sub_f0', hu0]; simp [single]
    · rw [sub_s0', hus]; simp [single]
    · have : (u - single k (fld k u)).n0 = u.n0 - (single k (fld k u)).n0 := by
        rw [sub_eq_add_neg, add_n0, neg_n0, sub_eq_add_neg]
      rw [this, coeff_sub, hun, hs4, sub_zero]
    · rw [fld_sub, fld_single]
      by_cases hjk : j = k
      · simp [hjk]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjk), sub_zero]
        exact hu j (by
          have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          omega)
  · obtain ⟨hu0, hus, hun, hu⟩ := hu
    exact ⟨hu0, hus, hun, fun j hj => hu j (fun h => by rw [h] at hj; omega)⟩
  · obtain ⟨hu0, hus, hun, hu⟩ := hu
    exact ⟨hu0, hus, hun, fun j hj => hu j (by omega)⟩

theorem disjoint_line (k : Fin 7) : Disjoint (line k) (pureTail (k.val + 1)) := by
  rw [Submodule.disjoint_def]
  rintro u ⟨hu0, hus, -, hu⟩ ⟨-, -, -, hu'⟩
  exact eq_zero_of_pure hu0 hus fun i => by
    by_cases hi : i = k
    · rw [hi]; exact hu' k (by omega)
    · exact hu i hi

theorem isUniformSum_pureTail : ∀ n : ℕ, (h : n ≤ 7) → IsUniformSum n (pureTail (7 - n))
  | 0, _ => by rw [isUniformSum_zero_iff, Nat.sub_zero, pureTail_seven]
  | n + 1, h => by
      have hk : 7 - (n + 1) < 7 := by omega
      have heq := pureTail_eq ⟨7 - (n + 1), hk⟩
      simp only at heq
      rw [heq]
      have hn : 7 - (n + 1) + 1 = 7 - n := by omega
      refine ⟨_, _, isUniform_line _, ?_, ?_, rfl⟩
      · rw [hn]; exact isUniformSum_pureTail n (by omega)
      · exact disjoint_line ⟨7 - (n + 1), hk⟩

theorem gen0_mul (u : Coord) :
    gen 0 * u = ⟨0, 0, C u.f0, 0, 0, 0, 0, C u.s0, 0⟩ := by
  ext : 1 <;> simp [gen, qq, tau, r0]

theorem isEssential_pure : IsEssential (pureTail 0) := by
  refine DartLean.isEssential_of_forall_exists_smul fun u hu0' => ?_
  by_cases hf : u.f0 = 0
  · by_cases hs : u.s0 = 0
    · by_cases hn : u.n0.coeff 0 = 0
      · exact ⟨1, by rwa [one_smul], by
          rw [one_smul]; exact ⟨hf, hs, hn, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
      · refine ⟨DartLean.R_113.A2fun X, ?_, ?_⟩
        · obtain ⟨-, -, af⟩ := L_mul hf hs X
          intro h
          rw [smul_eq_mul] at h
          have h4 := congrArg (fld 4) h
          rw [af, fld_zero] at h4
          refine hn ?_
          have : u.n0 = 0 := by
            have h4' : X * u.n0 = 0 := h4
            exact (mul_eq_zero.mp h4').resolve_left X_ne_zero
          rw [this, coeff_zero]
        · obtain ⟨a0, as, af⟩ := L_mul hf hs X
          refine ⟨a0, as, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
          have h4 := af 4
          change (DartLean.R_113.A2fun X * u).n0 = X * u.n0 at h4
          rw [smul_eq_mul, h4, coeff_X_mul_zero]
    · refine ⟨gen 0, ?_, ?_⟩
      · rw [smul_eq_mul, gen0_mul]
        intro h
        have := congrArg Coord.n1 h
        simp only [zero_n1] at this
        exact hs (C_eq_zero.mp this)
      · rw [smul_eq_mul, gen0_mul, hf]
        exact ⟨rfl, rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · refine ⟨gen 0, ?_, ?_⟩
    · rw [smul_eq_mul, gen0_mul]
      intro h
      have := congrArg Coord.g h
      simp only [zero_g] at this
      exact hf (C_eq_zero.mp this)
    · rw [smul_eq_mul, gen0_mul]
      exact ⟨rfl, rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem udim_eq_seven : udim Coord Coord = 7 :=
  udim_eq_of_isUniformSum (isUniformSum_pureTail 7 le_rfl) isEssential_pure

end Coord

end R_113

end DartLean
