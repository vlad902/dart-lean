module

public import DartLean.Slop.Rings.R_176.Def

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # The diagonal of `T_ω(ℚ)`

Reading off the diagonal entries is a **surjective ring homomorphism**

`diagHom : T_ω(ℚ) →+* (ℕ → ℚ)`,  `x ↦ (i ↦ x_{ii})`,

because for upper triangular `x`, `y` the only surviving term of `∑_k x_{ik} y_{ki}` is `k = i`.
Its kernel is the ideal of *strictly* upper triangular matrices, which is DART's description of
`J(T_ω(ℚ))`, and its image `∏_ω ℚ` is DART's "top" of `RING_000176`.
-/

namespace R_176

/-- The diagonal of an upper triangular matrix. -/
noncomputable def diagFun (x : R_176) : ℕ → ℚ := fun i => entry (R_176.toEnd x) i i

theorem diagFun_apply (x : R_176) (i : ℕ) : diagFun x i = entry (R_176.toEnd x) i i := rfl

/-- **The diagonal entry of a product of upper triangular matrices is the product of the diagonal
entries**: `∑_k x_{ik} y_{ki}` has `x_{ik} = 0` for `k < i` and `y_{ki} = 0` for `k > i`. -/
theorem entry_mul_diag {f g : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_176Sub) (hg : g ∈ R_176Sub)
    (i : ℕ) : entry (f * g) i i = entry f i i * entry g i i := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : ℕ →₀ ℚ, g (Finsupp.single i (1 : ℚ)) = v := ⟨_, rfl⟩
  have hvi : v i = entry g i i := by rw [entry_def, hv]
  have hvk : ∀ k, i < k → v k = 0 := by
    intro k hk
    rw [← hv]
    exact hg k i hk
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ →₀ ℚ, w = v - Finsupp.single i (v i) := ⟨_, rfl⟩
  have hwsupp : ∀ k ∈ w.support, entry f i k = 0 := by
    intro k hk
    have hk0 : w k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hki : k ≠ i := by
      rintro rfl
      refine hk0 ?_
      rw [hwdef, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self]
    have hwk : w k = v k := by
      rw [hwdef, Finsupp.sub_apply, Finsupp.single_apply, ite_eq_right (fun h => hki h.symm), sub_zero]
    have hvk0 : v k ≠ 0 := by rw [← hwk]; exact hk0
    have hklt : k < i := lt_of_le_of_ne (not_lt.mp fun h => hvk0 (hvk k h)) hki
    exact hf i k hklt
  have hsplit : v = Finsupp.single i (v i) + w := by rw [hwdef]; abel
  have hkey : (f v) i = v i * entry f i i := by
    conv_lhs => rw [hsplit]
    rw [map_add, Finsupp.add_apply, apply_eq_zero_of_forall f w i hwsupp, add_zero]
    have hsm : (Finsupp.single i (v i) : ℕ →₀ ℚ) = v i • Finsupp.single i (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, entry_def]
  rw [entry_def, mul_apply_eq_comp, hv, hkey, hvi, mul_comm]

theorem diagFun_mul (x y : R_176) : diagFun (x * y) = diagFun x * diagFun y := by
  funext i
  rw [diagFun_apply, map_mul]
  exact entry_mul_diag (R_176.toEnd_mem x) (R_176.toEnd_mem y) i

theorem diagFun_one : diagFun 1 = 1 := by
  funext i
  rw [diagFun_apply, map_one, entry_def, one_apply_eq_self, Finsupp.single_eq_same]
  rfl

theorem diagFun_add (x y : R_176) : diagFun (x + y) = diagFun x + diagFun y := by
  funext i
  rw [diagFun_apply, map_add, entry_def, LinearMap.add_apply, Finsupp.add_apply]
  rfl

theorem diagFun_zero : diagFun 0 = 0 := by
  funext i
  rw [diagFun_apply, map_zero]
  rfl

/-- **The diagonal, as a ring homomorphism `T_ω(ℚ) →+* ∏_ω ℚ`.** -/
noncomputable def diagHom : R_176 →+* (ℕ → ℚ) where
  toFun := diagFun
  map_one' := diagFun_one
  map_mul' := diagFun_mul
  map_zero' := diagFun_zero
  map_add' := diagFun_add

@[simp] theorem diagHom_apply (x : R_176) (i : ℕ) :
    diagHom x i = entry (R_176.toEnd x) i i := rfl

/-! ### Surjectivity: the diagonal matrices -/

/-- The diagonal matrix `diag(q)`, as a column-finite endomorphism of `ℕ →₀ ℚ`. -/
noncomputable def diagEnd (q : ℕ → ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun i : ℕ => q i • (Finsupp.lsingle i : ℚ →ₗ[ℚ] (ℕ →₀ ℚ))

theorem diagEnd_single (q : ℕ → ℚ) (j : ℕ) (c : ℚ) :
    diagEnd q (Finsupp.single j c) = Finsupp.single j (q j * c) := by
  rw [diagEnd, Finsupp.lsum_single]
  rw [LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]

theorem entry_diagEnd (q : ℕ → ℚ) (i j : ℕ) :
    entry (diagEnd q) i j = if i = j then q j else 0 := by
  rw [entry_def, diagEnd_single, mul_one, Finsupp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.symm)]

theorem diagEnd_mem (q : ℕ → ℚ) : diagEnd q ∈ R_176Sub := by
  intro i j hji
  rw [entry_diagEnd, ite_eq_right (fun hc => absurd hc.symm hji.ne)]

/-- The diagonal matrix `diag(q)`, as an element of `T_ω(ℚ)`. -/
noncomputable def diagElt (q : ℕ → ℚ) : R_176 := ⟨diagEnd q, diagEnd_mem q⟩

theorem toEnd_diagElt (q : ℕ → ℚ) : R_176.toEnd (diagElt q) = diagEnd q := rfl

@[simp] theorem diagHom_diagElt (q : ℕ → ℚ) : diagHom (diagElt q) = q := by
  funext i
  rw [diagHom_apply, toEnd_diagElt, entry_diagEnd, ite_eq_left rfl]

theorem diagEnd_mul (q p : ℕ → ℚ) : diagEnd q * diagEnd p = diagEnd (q * p) := by
  refine Finsupp.lhom_ext fun j c => ?_
  rw [mul_apply_eq_comp, diagEnd_single, diagEnd_single, diagEnd_single]
  refine congrArg (Finsupp.single j) ?_
  simp [mul_assoc]

theorem diagElt_mul (q p : ℕ → ℚ) : diagElt q * diagElt p = diagElt (q * p) :=
  R_176.toEnd_injective (by rw [map_mul, toEnd_diagElt, toEnd_diagElt, toEnd_diagElt, diagEnd_mul])

theorem diagHom_surjective : Function.Surjective diagHom := fun q => ⟨diagElt q, diagHom_diagElt q⟩

/-- The kernel of the diagonal is the ideal of **strictly** upper triangular matrices. -/
theorem mem_ker_diagHom_iff {x : R_176} :
    x ∈ RingHom.ker diagHom ↔ ∀ i : ℕ, entry (R_176.toEnd x) i i = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h i
    have := congrFun h i
    rw [diagHom_apply] at this
    exact this
  · intro h
    funext i
    rw [diagHom_apply, h i]
    rfl

end R_176

end DartLean
