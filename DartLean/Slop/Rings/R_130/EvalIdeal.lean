module

public import DartLean.Slop.CommutativeAlgebra.ContinuousMapPrimeChain

@[expose] public section

namespace DartLean

/-! # The point ideals `M_x` of `RING_000130 = C([0,1], ℝ)` are not minimal primes

`M_x = {f | f x = 0}` is a maximal ideal (kernel of evaluation onto the field `ℝ`).  It is **not**
a minimal prime: the coordinate function `t ↦ t - x` lies in it, and an element of a minimal
prime of a reduced ring is killed by something outside the prime
(`CXPrime.exists_mul_eq_zero_of_mem_minimalPrimes`); but `y (t - x) = 0` forces `y = 0` on the
dense set `[0,1] \ {x}` (no point of the connected space `[0,1]` is isolated), so `y = 0`.
Hence some minimal prime lies strictly below `M_x`. -/

open scoped unitInterval

namespace R_130

/-- The maximal ideal `M_x = {f | f x = 0}` of `C([0,1], ℝ)`. -/
noncomputable def evalIdeal (x : I) : Ideal C(I, ℝ) :=
  RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom

theorem mem_evalIdeal {x : I} {f : C(I, ℝ)} : f ∈ evalIdeal x ↔ f x = 0 := Iff.rfl

instance evalIdeal_isMaximal (x : I) : (evalIdeal x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r => ⟨ContinuousMap.const _ r, rfl⟩

/-- No point of `[0,1]` is isolated. -/
theorem dense_compl_singleton (x : I) : Dense ({x}ᶜ : Set I) := by
  rw [dense_compl_singleton_iff_not_open]
  intro hopen
  rcases isClopen_iff.mp ⟨isClosed_singleton, hopen⟩ with h | h
  · exact (Set.singleton_nonempty x).ne_empty h
  · have h0 : (0 : I) ∈ ({x} : Set I) := h ▸ Set.mem_univ _
    have h1 : (1 : I) ∈ ({x} : Set I) := h ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)

/-- The coordinate function centred at `x`. -/
noncomputable def coord (x : I) : C(I, ℝ) := ⟨fun t => (t : ℝ) - x, by fun_prop⟩

/-- `M_x` is not a minimal prime. -/
theorem evalIdeal_notMem_minimalPrimes (x : I) : evalIdeal x ∉ minimalPrimes C(I, ℝ) := by
  intro hmin
  obtain ⟨y, hy, hcy⟩ := CXPrime.exists_mul_eq_zero_of_mem_minimalPrimes hmin
    (show coord x ∈ evalIdeal x by simp [mem_evalIdeal, coord])
  apply hy
  rw [mem_evalIdeal]
  have hy0 : (y : I → ℝ) = fun _ => 0 := by
    refine Continuous.ext_on (dense_compl_singleton x) y.continuous continuous_const ?_
    intro t ht
    have := congrArg (fun g : C(I, ℝ) => g t) hcy
    simp only [coord, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply,
      mul_eq_zero] at this
    refine this.resolve_left fun h => ht ?_
    exact Subtype.ext (sub_eq_zero.mp h)
  exact congrFun hy0 x

/-- Some minimal prime lies strictly below `M_x`. -/
theorem exists_minimalPrimes_lt_evalIdeal (x : I) :
    ∃ P ∈ minimalPrimes C(I, ℝ), P < evalIdeal x := by
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ evalIdeal x)
  refine ⟨P, hP, lt_of_le_of_ne hle fun h => evalIdeal_notMem_minimalPrimes x (h ▸ hP)⟩

end R_130

end DartLean
