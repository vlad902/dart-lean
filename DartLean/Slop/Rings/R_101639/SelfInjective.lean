module

public import DartLean.Slop.Rings.R_101639.Slots
public import DartLean.Slop.Rings.R_101639.SelfInjectiveTower.CosetLimit
public import Mathlib.Algebra.Module.Injective

@[expose] public section

/-! # R_101639: `A∞` is left self-injective

Baer's criterion.  Let `I` be a left ideal of `A∞` and `g : I → A∞` left linear.

1. **Finite step** (`exists_level_solution_finset`).  For finitely many `aᵢ ∈ I` and a level `n`,
   the equations `aᵢ(n) d = g(aᵢ)(n)` have a solution `d ∈ B n`.  Otherwise a functional
   `Λ = Σ νᵢ` on `B nᶠ` kills every `(aᵢ(n) b)ᵢ` but not `(g(aᵢ)(n))ᵢ`.  The row of slot elements
   `yᵢ = s(n, νᵢ)` then has `Σ yᵢ aᵢ = s(n, Σ νᵢ ⋆ aᵢ(n)) = 0`, so
   `0 = g(Σ yᵢ aᵢ) = Σ yᵢ g(aᵢ) = s(n, Σ νᵢ ⋆ g(aᵢ)(n))`, and evaluating at `1` gives `Λ(g(aᵢ)(n)) = 0`.
2. **All of `I` at one level** (`exists_level_solution`): choose the finite set with minimal
   solution direction (`B n` is finite-dimensional).
3. **All levels** (`baer`): the solution sets `{c : ∀ a ∈ I, (a c)(n) = g(a)(n)}` are decreasing
   cosets of subspaces containing `ker(A∞ → B n)`; they meet by
   `R_101639.exists_forall_sub_mem` (linear compactness of `A∞ = lim B n`).

No compactness of `K` is used, only linear compactness. -/

namespace DartLean

namespace R_101639

variable {K : Type} [Field K]

/-- **Finite step**: finitely many equations at one level are solvable. -/
theorem exists_level_solution_finset (I : Ideal (Ainf K)) (g : I →ₗ[Ainf K] Ainf K) (n : ℕ)
    (F : Finset I) : ∃ d : B K n, ∀ a ∈ F, ev n (a : Ainf K) * d = ev n (g a) := by
  classical
  let X : B K n →ₗ[K] (F → B K n) :=
    LinearMap.pi fun i => LinearMap.mulLeft K (ev n ((i : I) : Ainf K))
  let z : F → B K n := fun i => ev n (g i)
  by_contra hcon
  have hz : z ∉ LinearMap.range X := by
    rintro ⟨d, hd⟩
    exact hcon ⟨d, fun a ha => congrFun hd ⟨a, ha⟩⟩
  obtain ⟨Λ, hΛz, hΛX⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  let ν : F → SlotN K n := fun i => Slot.of (Λ ∘ₗ LinearMap.single K (fun _ => B K n) i)
  have hΛ : ∀ f : F → B K n, Λ f = ∑ i, ν i (f i) := by
    intro f
    conv_lhs => rw [← Finset.univ_sum_single f]
    rw [map_sum]
    rfl
  have hker : ∀ b : B K n, ∑ i, ν i (ev n ((i : I) : Ainf K) * b) = 0 := by
    intro b
    have h : Λ (X b) ∈ (LinearMap.range X).map Λ := Submodule.mem_map_of_mem ⟨b, rfl⟩
    rw [hΛX, Submodule.mem_bot, hΛ] at h
    exact h
  -- the slot row
  have hrow : ∀ v : F → Ainf K,
      ∑ i, slot n (ν i) * v i = slot n (∑ i, Slot.rsmul (ev n (v i)) (ν i)) := by
    intro v
    simp_rw [slot_mul]
    rw [← slotL_apply, map_sum]
    rfl
  have hs : (∑ i : F, slot n (ν i) • (i : I)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_smul, smul_eq_mul]
    rw [hrow (fun i => ((i : I) : Ainf K)), Submodule.coe_zero, slot_eq_zero_iff]
    refine Slot.ext fun c => ?_
    rw [Slot.sum_apply, Slot.zero_apply]
    simp_rw [Slot.rsmul_apply]
    exact hker c
  have hg := congrArg g hs
  rw [map_sum, map_zero] at hg
  simp_rw [map_smul, smul_eq_mul] at hg
  rw [hrow (fun i => g (i : I)), slot_eq_zero_iff] at hg
  have h1 := congrArg (fun μ : SlotN K n => μ 1) hg
  simp only [Slot.sum_apply, Slot.rsmul_apply, mul_one, Slot.zero_apply] at h1
  exact hΛz (by rw [hΛ]; exact h1)

/-- The solution directions at level `n` for a finite set of elements of `I`. -/
noncomputable def solDir (I : Ideal (Ainf K)) (n : ℕ) (F : Finset I) : Submodule K (B K n) :=
  ⨅ a ∈ F, LinearMap.ker (LinearMap.mulLeft K (ev n (a : Ainf K)))

theorem mem_solDir {I : Ideal (Ainf K)} {n : ℕ} {F : Finset I} {d : B K n} :
    d ∈ solDir I n F ↔ ∀ a ∈ F, ev n (a : Ainf K) * d = 0 := by
  simp [solDir, Submodule.mem_iInf, LinearMap.mem_ker]

/-- **One level, all of `I`**: some `d ∈ B n` has `a(n) d = g(a)(n)` for every `a ∈ I`. -/
theorem exists_level_solution (I : Ideal (Ainf K)) (g : I →ₗ[Ainf K] Ainf K) (n : ℕ) :
    ∃ d : B K n, ∀ a : I, ev n (a : Ainf K) * d = ev n (g a) := by
  classical
  obtain ⟨_, ⟨F₀, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule K (B K n))).has_min
    (Set.range (solDir I n)) ⟨_, ⟨∅, rfl⟩⟩
  obtain ⟨d₀, hd₀⟩ := exists_level_solution_finset I g n F₀
  refine ⟨d₀, fun a => ?_⟩
  obtain ⟨d₁, hd₁⟩ := exists_level_solution_finset I g n (insert a F₀)
  have hle : solDir I n (insert a F₀) ≤ solDir I n F₀ := fun d hd =>
    mem_solDir.mpr fun b hb => mem_solDir.mp hd b (Finset.mem_insert_of_mem hb)
  have heq : solDir I n (insert a F₀) = solDir I n F₀ :=
    eq_of_le_of_not_lt hle (hmin _ ⟨_, rfl⟩)
  have hdiff : d₁ - d₀ ∈ solDir I n (insert a F₀) := by
    rw [heq]
    refine mem_solDir.mpr fun b hb => ?_
    rw [mul_sub, hd₁ b (Finset.mem_insert_of_mem hb), hd₀ b hb, sub_self]
  have := mem_solDir.mp hdiff a (Finset.mem_insert_self a F₀)
  rw [mul_sub, sub_eq_zero] at this
  rw [← this, hd₁ a (Finset.mem_insert_self a F₀)]

/-- The kernel of `A∞ → B n`. -/
noncomputable def kerEv (n : ℕ) : Submodule K (Ainf K) := LinearMap.ker (ev (K := K) n).toLinearMap

theorem mem_kerEv {n : ℕ} {x : Ainf K} : x ∈ kerEv n ↔ ev n x = 0 := LinearMap.mem_ker

instance finiteDimensional_quot_kerEv (n : ℕ) : FiniteDimensional K (Ainf K ⧸ kerEv (K := K) n) :=
  LinearEquiv.finiteDimensional ((ev (K := K) n).toLinearMap.quotKerEquivRange).symm

/-- `A∞` is complete for the filtration `ker(A∞ → B n)`. -/
theorem complete_kerEv (x : ℕ → Ainf K) (hx : ∀ n, x (n + 1) - x n ∈ kerEv n) :
    ∃ y, ∀ n, y - x n ∈ kerEv n := by
  have hx' : ∀ n, ev n (x (n + 1)) = ev n (x n) := fun n => by
    have := mem_kerEv.mp (hx n)
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨⟨fun k => ev k (x k), fun k => ?_⟩, fun n => ?_⟩
  · change fst (ev (k + 1) (x (k + 1))) = ev k (x k)
    rw [fst_ev, hx']
  · rw [mem_kerEv, map_sub, sub_eq_zero]
    rfl

/-- The left `A∞`-solution directions at level `n`. -/
noncomputable def dirA (I : Ideal (Ainf K)) (n : ℕ) : Submodule K (Ainf K) :=
  ⨅ a : I, LinearMap.ker ((ev (K := K) n).toLinearMap ∘ₗ LinearMap.mulLeft K (a : Ainf K))

theorem mem_dirA {I : Ideal (Ainf K)} {n : ℕ} {y : Ainf K} :
    y ∈ dirA I n ↔ ∀ a : I, ev n ((a : Ainf K) * y) = 0 := by
  simp [dirA, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Baer's criterion holds for `A∞` as a left module over itself. -/
theorem baer : Module.Baer (Ainf K) (Ainf K) := by
  intro I g
  choose d hd using exists_level_solution I g
  choose c hc using fun n => ev_surjective (K := K) n (d n)
  have hUD : ∀ n, kerEv n ≤ dirA I n := fun n y hy =>
    mem_dirA.mpr fun a => by rw [map_mul, mem_kerEv.mp hy, mul_zero]
  have hD : ∀ n, dirA I (n + 1) ≤ dirA I n := fun n y hy =>
    mem_dirA.mpr fun a => by rw [← fst_ev, mem_dirA.mp hy a, fst_zero]
  have hc' : ∀ n, c (n + 1) - c n ∈ dirA I n := fun n => mem_dirA.mpr fun a => by
    have h1 := congrArg fst (hd (n + 1) a)
    rw [fst_mul, fst_ev, fst_ev, ← hc (n + 1), fst_ev] at h1
    rw [mul_sub, map_sub, map_mul, map_mul, h1, hc n, hd n a, sub_self]
  obtain ⟨y, hy⟩ := R_101639.exists_forall_sub_mem kerEv (dirA I) c
    finiteDimensional_quot_kerEv complete_kerEv hUD hD hc'
  refine ⟨LinearMap.toSpanSingleton (Ainf K) (Ainf K) y, fun x hx => Ainf.ext fun n => ?_⟩
  have h := mem_dirA.mp (hy n) ⟨x, hx⟩
  rw [mul_sub, map_sub, sub_eq_zero, map_mul (ev n) x (c n), hc n] at h
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, h]
  exact hd n ⟨x, hx⟩

/-- `A∞` is left self-injective. -/
theorem injective_self : Module.Injective (Ainf K) (Ainf K) := baer.injective

end R_101639

end DartLean
