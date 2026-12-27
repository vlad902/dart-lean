module

public import DartLean.Slop.Rings.R_174.Splitting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Fresh cyclic triples for nonalgebraic row-and-column-finite operators -/

namespace DartLean.R_174

open Polynomial

private noncomputable def tripleMap (T : Module.End ℚ VV) (x : VV) :
    (Fin 3 → ℚ) →ₗ[ℚ] VV :=
  ∑ i : Fin 3, (LinearMap.proj i).smulRight ((T ^ (i : ℕ)) x)

private theorem tripleMap_apply (T : Module.End ℚ VV) (x : VV) (c : Fin 3 → ℚ) :
    tripleMap T x c = ∑ i : Fin 3, c i • (T ^ (i : ℕ)) x := by
  simp [tripleMap, LinearMap.sum_apply]

private theorem tripleMap_add (T : Module.End ℚ VV) (x y : VV) (c : Fin 3 → ℚ) :
    tripleMap T (x + y) c = tripleMap T x c + tripleMap T y c := by
  simp only [tripleMap_apply, map_add, smul_add, Finset.sum_add_distrib]

private theorem tripleMap_mem (T : Module.End ℚ VV) (x : VV) (c : Fin 3 → ℚ)
    {S : Submodule ℚ VV} (h : ∀ i : Fin 3, (T ^ (i : ℕ)) x ∈ S) :
    tripleMap T x c ∈ S := by
  rw [tripleMap_apply]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

private theorem exists_tail_triple (T : Module.End ℚ VV) (hT : T ∈ R_174Sub) (k : ℕ) :
    ∃ m, k ≤ m ∧ ∀ x ∈ tail m, ∀ i : Fin 3, (T ^ (i : ℕ)) x ∈ tail k := by
  choose m hm using fun i : Fin 3 => exists_tail_map (R_174Sub.pow_mem hT (i : ℕ)) k
  refine ⟨max k (Finset.univ.sup m), le_max_left .., fun x hx i => hm i x (tail_anti ?_ hx)⟩
  exact (Finset.le_sup (f := m) (Finset.mem_univ i)).trans (le_max_right ..)

private theorem algebraic_of_aeval_kills_tail (T : Module.End ℚ VV)
    (p : ℚ[X]) (hp : p ≠ 0) (m : ℕ) (hz : ∀ x ∈ tail m, aeval T p x = 0) :
    IsAlgebraic ℚ T := by
  let F := aeval T p
  let S := LinearMap.range F
  have hcomm : T * F = F * T := by
    change T * aeval T p = aeval T p * T
    simpa only [map_mul, aeval_X] using congrArg (aeval T) (mul_comm (X : ℚ[X]) p)
  have hinv : ∀ x ∈ S, T x ∈ S := by
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, (congrArg (fun f : Module.End ℚ VV => f y) hcomm).symm⟩
  have hle : S ≤ (head m).map F := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, _⟩ :=
      Submodule.existsUnique_add_of_isCompl (isCompl_head_tail m) x
    refine ⟨a, ha, ?_⟩
    rw [← hab, map_add, hz b hb, add_zero]
  have hfg : S.FG := by
    obtain ⟨k, hk⟩ := exists_le_head ((head_fg m).map F)
    exact fg_of_le_head (hle.trans hk)
  let _ : Module.Finite ℚ S := Module.Finite.of_fg hfg
  let U : Module.End ℚ S := T.restrict hinv
  obtain ⟨q, hq, hqU⟩ := IsIntegral.of_finite ℚ U
  refine ⟨q * p, mul_ne_zero hq.ne_zero hp, ?_⟩
  rw [map_mul]
  apply LinearMap.ext
  intro x
  change aeval T q (F x) = 0
  let y : S := ⟨F x, ⟨x, rfl⟩⟩
  have hy := congrArg (fun f : Module.End ℚ S => (f y : VV)) hqU
  change (aeval U q y : VV) = ((0 : Module.End ℚ S) y : VV) at hy
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Submodule.coe_zero,
    Submodule.coe_smul, Submodule.coe_sum] at hy ⊢
  rw [← hy]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (U ^ i) = (T ^ i).restrict (Module.End.pow_apply_mem_of_forall_mem i hinv) :=
    Module.End.pow_restrict i hinv
  rw [hi]
  rfl

/-- Every tail contains a vector with an independent cyclic triple whose iterates lie past
any prescribed finite coordinate head. -/
theorem exists_fresh_triple (T : Module.End ℚ VV) (hT : T ∈ R_174Sub)
    (hna : ¬ IsAlgebraic ℚ T) (k : ℕ) :
    ∃ x ∈ tail k, (∀ i : Fin 3, (T ^ (i : ℕ)) x ∈ tail k) ∧
      LinearIndependent ℚ (fun i : Fin 3 => (T ^ (i : ℕ)) x) := by
  classical
  obtain ⟨m, hkm, hm⟩ := exists_tail_triple T hT k
  let dim (x : VV) := Module.finrank ℚ (LinearMap.ker (tripleMap T x))
  have hex : ∃ n, ∃ x ∈ tail m, dim x = n := ⟨_, 0, (tail m).zero_mem, rfl⟩
  obtain ⟨x, hx, hmin⟩ := Nat.find_spec hex
  refine ⟨x, tail_anti hkm hx, hm x hx, ?_⟩
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  have hlin : Fintype.linearCombination ℚ (fun i : Fin 3 => (T ^ (i : ℕ)) x) =
      tripleMap T x := by
    apply LinearMap.ext
    intro c
    rw [tripleMap_apply, Fintype.linearCombination_apply]
  rw [hlin, ← LinearMap.ker_eq_bot]
  by_contra hbot
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hfg : (Submodule.span ℚ (Set.range (fun i : Fin 3 => (T ^ (i : ℕ)) x))).FG :=
    Submodule.fg_span (Set.finite_range _)
  obtain ⟨l, hl⟩ := exists_le_head hfg
  obtain ⟨n, hln, hn⟩ := exists_tail_triple T hT (max l m)
  have hyker : ∀ y ∈ tail n, tripleMap T y c = 0 := by
    intro y hy
    have hy' : y ∈ tail m := tail_anti ((le_max_right l m).trans hln) hy
    have hmono : LinearMap.ker (tripleMap T (x + y)) ≤
        LinearMap.ker (tripleMap T x) := by
      intro b hb
      have hs : tripleMap T (x + y) b = 0 := hb
      rw [tripleMap_add] at hs
      have hh := tripleMap_mem T x b (fun i => hl (Submodule.subset_span ⟨i, rfl⟩))
      have ht := tripleMap_mem T y b (fun i => tail_anti (le_max_left l m) (hn y hy i))
      exact (Submodule.disjoint_def.mp (disjoint_head_tail l)) _ hh
        (by rw [eq_neg_of_add_eq_zero_left hs]; exact (tail l).neg_mem ht)
    have heq : LinearMap.ker (tripleMap T (x + y)) =
        LinearMap.ker (tripleMap T x) := by
      apply le_antisymm hmono
      by_contra hle
      have hh : dim (x + y) < dim x := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hmono hle)
      have hbound := Nat.find_min' hex ⟨x + y, (tail m).add_mem hx hy', rfl⟩
      omega
    have hz : tripleMap T (x + y) c = 0 := LinearMap.mem_ker.mp (heq.symm ▸ hc)
    rw [tripleMap_add, LinearMap.mem_ker.mp hc, zero_add] at hz
    exact hz
  let p : ℚ[X] := ∑ i : Fin 3, C (c i) * X ^ (i : ℕ)
  have hp : p ≠ 0 := by
    intro he
    apply hc0
    funext i
    have hi := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) he
    simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hi
  apply hna (algebraic_of_aeval_kills_tail T p hp n ?_)
  intro y hy
  simpa [p, aeval_C, Algebra.smul_def, tripleMap_apply] using hyker y hy

end DartLean.R_174

end

@[expose] public section

/-! # Restricted duality for the clean decomposition -/

namespace DartLean.R_174

open EndFinsupp

/-- Evaluation against a vector of the restricted dual. -/
noncomputable def pairLinear (y : VV) : VV →ₗ[ℚ] ℚ where
  toFun x := pair x y
  map_add' x x' := pair_add_left x x' y
  map_smul' c x := pair_smul_left c x y

@[simp] theorem pairLinear_apply (x y : VV) : pairLinear y x = pair x y := rfl

theorem pair_sum_left {ι : Type*} (s : Finset ι) (x : ι → VV) (y : VV) :
    pair (∑ i ∈ s, x i) y = ∑ i ∈ s, pair (x i) y :=
  map_sum (pairLinear y) x s

theorem pair_sum_right {ι : Type*} (s : Finset ι) (x : VV) (y : ι → VV) :
    pair x (∑ i ∈ s, y i) = ∑ i ∈ s, pair x (y i) := by
  simpa only [pair_comm x] using pair_sum_left s y x

theorem pair_single_right (x : VV) (i : ℕ) : pair x (Finsupp.single i 1) = x i := by
  rw [pair_comm, pair]
  simp

theorem pair_single_left (i : ℕ) (x : VV) : pair (Finsupp.single i 1) x = x i := by
  rw [pair_comm, pair_single_right]

theorem pair_transpose (T : Module.End ℚ VV) (hT : T ∈ R_174Sub) (x y : VV) :
    pair (T x) y = pair x (transpose T hT y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [pair]
  | add u v hu hv => rw [map_add, pair_add_right, pair_add_right, hu, hv]
  | single i q =>
    have hr : RowFinite T := hT
    change pair (T x) (Finsupp.single i q) = pair x (transpose T hr (Finsupp.single i q))
    rw [← Finsupp.smul_single_one i q, map_smul, pair_smul_right, pair_smul_right,
      pair_single_right, transpose_single, apply_eq_pair_row T hr]

theorem mem_of_adjoint {T U : Module.End ℚ VV} (h : ∀ x y, pair (T x) y = pair x (U y)) :
    T ∈ R_174Sub := by
  intro i
  refine (U (Finsupp.single i 1)).support.finite_toSet.subset ?_
  intro j hj
  apply Finsupp.mem_support_iff.mpr
  change entry T i j ≠ 0 at hj
  rw [entry_def, ← pair_single_right, h, pair_single_left] at hj
  exact hj

theorem pair_pow_transpose (T : Module.End ℚ VV) (hT : T ∈ R_174Sub) (n : ℕ) (x y : VV) :
    pair ((T ^ n) x) y = pair x ((transpose T hT ^ n) y) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, pair_transpose]

theorem isAlgebraic_of_transpose {T : Module.End ℚ VV} (hT : T ∈ R_174Sub)
    (h : IsAlgebraic ℚ (transpose T hT)) : IsAlgebraic ℚ T := by
  obtain ⟨p, hp, hz⟩ := h
  refine ⟨p, hp, LinearMap.ext fun x => Finsupp.ext fun i => ?_⟩
  rw [LinearMap.zero_apply, zero_apply, ← pair_single_right]
  have hpair (y : VV) :
      pair (Polynomial.aeval T p x) y = pair x (Polynomial.aeval (transpose T hT) p y) := by
    simp only [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [pair_sum_left, pair_sum_right, pair_smul_left, pair_smul_right]
    exact Finset.sum_congr rfl fun n _ => congrArg (p.coeff n * ·) (pair_pow_transpose T hT n x y)
  rw [hpair, hz, LinearMap.zero_apply]
  simp [pair]

end DartLean.R_174

end

public section

/-! # Finite extensions of paired cyclic families -/

namespace DartLean.R_174

open EndFinsupp

private theorem pair_sub_left (x y g : VV) : pair (x - y) g = pair x g - pair y g :=
  map_sub (pairLinear g) x y

private theorem trunc_eq_of_mem_head {k : ℕ} {x : VV} (hx : x ∈ head k) : trunc k x = x := by
  apply Finsupp.ext
  intro i
  rw [trunc_apply]
  split
  · rfl
  · exact (mem_head.mp hx i (by omega)).symm

/-- On a finite coordinate head, every linear functional has a restricted-dual representative. -/
theorem exists_pair_on_head (k : ℕ) (f : VV →ₗ[ℚ] ℚ) :
    ∃ g : VV, ∀ x ∈ head k, pair x g = f x := by
  let h : VV := Finsupp.onFinset (Finset.range k)
    (fun i => f (trunc k (Finsupp.single i 1))) (fun i hi => Finset.mem_range.mpr (by
      by_contra h
      have hz : trunc k (Finsupp.single i (1 : ℚ)) = 0 := by
        ext j
        by_cases hj : j < k
        · rw [trunc_apply, ite_eq_left hj, Finsupp.single_eq_of_ne (show j ≠ i by omega)]
          rfl
        · simp [trunc_apply, hj]
      exact hi (by simp [hz])))
  refine ⟨h, fun x hx => ?_⟩
  have he : pairLinear h = f.comp (trunc k) := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext
    intro c
    change pair (Finsupp.single i c) h = f (trunc k (Finsupp.single i c))
    rw [← Finsupp.smul_single_one i c, pair_smul_left, pair_single_left, map_smul, map_smul]
    rfl
  change pairLinear h x = f x
  rw [he, LinearMap.comp_apply, trunc_eq_of_mem_head hx]

private theorem exists_pair_separating (S : Submodule ℚ VV) (hS : S.FG) (x : VV) (hx : x ∉ S) :
    ∃ g : VV, (∀ y ∈ S, pair y g = 0) ∧ pair x g = 1 := by
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℚ] ℚ) hx 1
  obtain ⟨m, hm⟩ := exists_le_head hS
  obtain ⟨n, hn⟩ := exists_mem_head x
  obtain ⟨g, hg⟩ := exists_pair_on_head (max m n) f
  refine ⟨g, fun y hy => (hg y (head_mono (le_max_left ..) (hm hy))).trans ?_,
    (hg x (head_mono (le_max_right ..) hn)).trans hfx⟩
  exact DFunLike.congr_fun hf ⟨y, hy⟩

/-- The span of a cyclic family and its first iterates. -/
@[expose] noncomputable def cyclicSpan {ι : Type*} (T : Module.End ℚ VV) (x : ι → VV) : Submodule ℚ VV :=
  Submodule.span ℚ (Set.range x ∪ Set.range (T ∘ x))

theorem cyclicSpan_mem {ι : Type*} (T : Module.End ℚ VV) (x : ι → VV) (i : ι) :
    x i ∈ cyclicSpan T x :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem cyclicSpan_mem_iterate {ι : Type*} (T : Module.End ℚ VV) (x : ι → VV) (i : ι) :
    T (x i) ∈ cyclicSpan T x :=
  Submodule.subset_span (Or.inr ⟨i, rfl⟩)

private theorem cyclicSpan_fg {ι : Type*} [Finite ι] (T : Module.End ℚ VV) (x : ι → VV) :
    (cyclicSpan T x).FG := Submodule.fg_span ((Set.finite_range _).union (Set.finite_range _))

private theorem independent_triple_coeff {T : Module.End ℚ VV} {x : VV}
    (h : LinearIndependent ℚ (fun i : Fin 3 => (T ^ (i : ℕ)) x))
    {a b c : ℚ} (hz : a • x + b • T x + c • T (T x) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let coef : Fin 3 → ℚ := ![a, b, c]
  have hc := linearIndependent_iff_injective_fintypeLinearCombination.mp h
  have hs : Fintype.linearCombination ℚ (fun i : Fin 3 => (T ^ (i : ℕ)) x) coef =
      Fintype.linearCombination ℚ (fun i : Fin 3 => (T ^ (i : ℕ)) x) 0 := by
    rw [map_zero, Fintype.linearCombination_apply, Fin.sum_univ_three]
    simpa [coef, pow_two, mul_apply_eq_comp] using hz
  have he := hc hs
  exact ⟨congrFun he 0, congrFun he 1, congrFun he 2⟩

private theorem span_three_mem {M : Submodule ℚ VV} {x y z v : VV}
    (h : v ∈ M ⊔ Submodule.span ℚ {x, y, z}) :
    ∃ (m : VV), m ∈ M ∧ ∃ a b c : ℚ, v = m + a • x + b • y + c • z := by
  rw [Submodule.span_insert, Submodule.span_insert] at h
  obtain ⟨m, hm, u, hu, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, hu', w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨v, hv, w, hw', rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
  exact ⟨m, hm, a, b, c, by abel⟩

private theorem new_dual_vectors {M : Submodule ℚ VV} (hM : M.FG) (x y u v : VV)
    (hind : ∀ a b c d : ℚ, a • x + b • y + c • u + d • v ∈ M →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
    ∃ f g : VV, (∀ z ∈ M, pair z f = 0 ∧ pair z g = 0) ∧
      pair x f = 0 ∧ pair y f = 0 ∧ pair x g = 0 ∧ pair y g = 0 ∧
      pair u f = 1 ∧ pair v f = 0 ∧ pair u g = 0 ∧ pair v g = 1 := by
  let S := M ⊔ Submodule.span ℚ {x, y, v}
  let P := M ⊔ Submodule.span ℚ {x, y, u}
  have hs : u ∉ S := by
    intro hu
    obtain ⟨m, hm, a, b, d, he⟩ := span_three_mem hu
    have hc : (-a) • x + (-b) • y + (1 : ℚ) • u + (-d) • v = m := by
      rw [one_smul, he]
      simp only [neg_smul]
      abel
    exact one_ne_zero (hind (-a) (-b) 1 (-d) (hc.symm ▸ hm)).2.2.1
  have hp : v ∉ P := by
    intro hv
    obtain ⟨m, hm, a, b, c, he⟩ := span_three_mem hv
    have hc : (-a) • x + (-b) • y + (-c) • u + (1 : ℚ) • v = m := by
      rw [one_smul, he]
      simp only [neg_smul]
      abel
    exact one_ne_zero (hind (-a) (-b) (-c) 1 (hc.symm ▸ hm)).2.2.2
  have fg (z : VV) : (M ⊔ Submodule.span ℚ {x, y, z}).FG :=
    hM.sup (Submodule.fg_span (by simp))
  obtain ⟨f, hf, hfu⟩ := exists_pair_separating S (fg v) u hs
  obtain ⟨g, hg, hgv⟩ := exists_pair_separating P (fg u) v hp
  have mem (z : VV) : x ∈ M ⊔ Submodule.span ℚ {x, y, z} ∧
      y ∈ M ⊔ Submodule.span ℚ {x, y, z} ∧ z ∈ M ⊔ Submodule.span ℚ {x, y, z} :=
    ⟨Submodule.mem_sup_right (Submodule.subset_span (by simp)),
      Submodule.mem_sup_right (Submodule.subset_span (by simp)),
      Submodule.mem_sup_right (Submodule.subset_span (by simp))⟩
  exact ⟨f, g, fun z hz => ⟨hf z (Submodule.mem_sup_left hz), hg z (Submodule.mem_sup_left hz)⟩,
    hf x (mem v).1, hf y (mem v).2.1, hg x (mem u).1, hg y (mem u).2.1,
    hfu, hf v (mem v).2.2, hg u (mem u).2.2, hgv⟩


/-- The two cross-pairing identities for cyclic families. -/
@[expose] def CyclicPair {ι : Type*} [DecidableEq ι] (T : Module.End ℚ VV) (x g : ι → VV) : Prop :=
  (∀ i j, pair (x j) (g i) = 0) ∧
    (∀ i j, pair (T (x j)) (g i) = if i = j then 1 else 0)

theorem CyclicPair.transpose {ι : Type*} [DecidableEq ι]
    {T : Module.End ℚ VV} (hT : T ∈ R_174Sub) {x g : ι → VV} (h : CyclicPair T x g) :
    CyclicPair (EndFinsupp.transpose T hT) g x := by
  refine ⟨fun i j => (pair_comm _ _).trans (h.1 j i), fun i j => ?_⟩
  rw [pair_comm, ← pair_transpose T hT, h.2]
  simp [eq_comm]

private theorem correction_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Module.End ℚ VV) {x g : ι → VV} (h : CyclicPair T x g) (c : ι → ℚ) (i : ι) :
    pair (∑ j, c j • T (x j)) (g i) = c i := by
  simp only [pair_sum_left, pair_smul_left, h.2, mul_ite, mul_one, mul_zero]
  simp

private theorem old_span_le {ι κ : Type*} (T : Module.End ℚ VV) (x : ι → VV) (y : κ → VV)
    (h : ∀ i, ∃ j, y j = x i) : cyclicSpan T x ≤ cyclicSpan T y := by
  apply Submodule.span_le.mpr
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨j, hj⟩ := h i
    rw [← hj]
    exact cyclicSpan_mem T y j
  · obtain ⟨j, hj⟩ := h i
    change T (x i) ∈ _
    rw [← hj]
    exact cyclicSpan_mem_iterate T y j

private theorem corrected_vectors {ι : Type*} [Finite ι] [DecidableEq ι]
    (T : Module.End ℚ VV) (hT : T ∈ R_174Sub) (hna : ¬ IsAlgebraic ℚ T)
    {x g : ι → VV} (h : CyclicPair T x g) {v : VV} (hv : v ∉ cyclicSpan T x) :
    ∃ a b : VV,
      (∀ i, pair a (g i) = 0 ∧ pair b (g i) = 0 ∧
        pair (T a) (g i) = 0 ∧ pair (T b) (g i) = 0) ∧
      (∀ r s t u : ℚ, r • a + s • b + t • T a + u • T b ∈ cyclicSpan T x →
        r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0) ∧
      (∀ P : Submodule ℚ VV, cyclicSpan T x ≤ P → b ∈ P → T a ∈ P → v ∈ P) := by
  let _ := Fintype.ofFinite ι
  let M := cyclicSpan T x
  let p := ∑ i, pair v (g i) • T (x i)
  have hp : p ∈ M := M.sum_mem fun i _ => M.smul_mem _ (cyclicSpan_mem_iterate T x i)
  let w := v - p
  have hw : w ∉ M := by
    intro hw
    have hmem := M.add_mem hw hp
    rw [show w + p = v by dsimp [w]; abel] at hmem
    exact hv hmem
  have hwg (i : ι) : pair w (g i) = 0 := by
    rw [show w = v - p from rfl, pair_sub_left, correction_eval T h]
    exact sub_self _
  let S := M ⊔ Submodule.span ℚ ({w, T w} ∪ Set.range g)
  have hS : S.FG := (cyclicSpan_fg T x).sup
    (Submodule.fg_span ((by simp : ({w, T w} : Set VV).Finite).union (Set.finite_range _)))
  obtain ⟨k, hk⟩ := exists_le_head hS
  have hM : M ≤ head k := le_sup_left.trans hk
  have hwh : w ∈ head k := hk (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have hTwh : T w ∈ head k := hk (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have hgh (i : ι) : g i ∈ head k := hk (Submodule.mem_sup_right
    (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))
  obtain ⟨a, ha, has, hai⟩ := exists_fresh_triple T hT hna k
  have hTa : T a ∈ tail k := by simpa using has (1 : Fin 3)
  have hTTa : T (T a) ∈ tail k := by simpa [pow_two, mul_apply_eq_comp] using has (2 : Fin 3)
  let y := w - T a
  let q := ∑ i, pair (T y) (g i) • x i
  have hq : q ∈ M := M.sum_mem fun i _ => M.smul_mem _ (cyclicSpan_mem T x i)
  have hTq : T q ∈ M := by
    dsimp only [q]
    rw [map_sum]
    simp only [map_smul]
    exact M.sum_mem fun i _ => M.smul_mem _ (cyclicSpan_mem_iterate T x i)
  let b := y - q
  have hbg (i : ι) : pair b (g i) = 0 := by
    simp [b, y, q, pair_sub_left, hwg, pair_eq_zero_of_tail_head hTa (hgh i),
      pair_sum_left, pair_smul_left, h.1]
  have hTbg (i : ι) : pair (T b) (g i) = 0 := by
    rw [show b = y - q from rfl, map_sub, pair_sub_left]
    have he : T q = ∑ j, pair (T y) (g j) • T (x j) := by simp [q, map_sum]
    rw [he, correction_eval T h, sub_self]
  refine ⟨a, b, fun i => ⟨pair_eq_zero_of_tail_head ha (hgh i), hbg i,
    pair_eq_zero_of_tail_head hTa (hgh i), hTbg i⟩, ?_, ?_⟩
  · intro r s t u hrel
    let z := r • a + (t - s) • T a + (-u) • T (T a)
    have hz : z = (r • a + s • b + t • T a + u • T b) -
        s • w + s • q - u • T w + u • T q := by
      dsimp only [z, b, y]
      simp only [map_sub]
      module
    have hzh : z ∈ head k := by
      rw [hz]
      exact (head k).add_mem
        ((head k).sub_mem
          ((head k).add_mem ((head k).sub_mem (hM hrel) ((head k).smul_mem _ hwh))
            ((head k).smul_mem _ (hM hq)))
          ((head k).smul_mem _ hTwh))
        ((head k).smul_mem _ (hM hTq))
    have hzt : z ∈ tail k := (tail k).add_mem
      ((tail k).add_mem ((tail k).smul_mem _ ha) ((tail k).smul_mem _ hTa))
      ((tail k).smul_mem _ hTTa)
    have hz0 : z = 0 := Submodule.disjoint_def.mp (disjoint_head_tail k) z hzh hzt
    obtain ⟨hr, hts, hnu⟩ := independent_triple_coeff hai hz0
    have hu : u = 0 := neg_eq_zero.mp hnu
    have ht : t = s := sub_eq_zero.mp hts
    have hsw : s • w ∈ M := by
      have he : s • w = (r • a + s • b + t • T a + u • T b) + s • q := by
        rw [hr, hu, ht]
        dsimp only [b, y]
        module
      rw [he]
      exact M.add_mem hrel (M.smul_mem _ hq)
    have hs : s = 0 := by
      by_contra hn
      apply hw
      have hc := M.smul_mem s⁻¹ hsw
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hc
    exact ⟨hr, hs, ht.trans hs, hu⟩
  · intro P hMP hb hTa
    have he : v = b + T a + q + p := by dsimp [b, y, w]; abel
    rw [he]
    exact P.add_mem (P.add_mem (P.add_mem hb hTa) (hMP hq)) (hMP hp)


private structure CyclicStage (T : Module.End ℚ VV) (n : ℕ) where
  x : Fin n → VV
  g : Fin n → VV
  paired : CyclicPair T x g

private theorem CyclicStage.extend {T : Module.End ℚ VV} {n : ℕ} (st : CyclicStage T n)
    (hT : T ∈ R_174Sub) (hna : ¬ IsAlgebraic ℚ T) (v : VV) :
    ∃ next : CyclicStage T (n + 2),
      (∀ i : Fin n, next.x (Fin.castAdd 2 i) = st.x i ∧ next.g (Fin.castAdd 2 i) = st.g i) ∧
      v ∈ cyclicSpan T next.x := by
  classical
  let M := cyclicSpan T st.x
  have hM : M.FG := cyclicSpan_fg T st.x
  obtain ⟨k, hk⟩ := exists_le_head hM
  let w : VV := if v ∈ M then Finsupp.single k 1 else v
  have hw : w ∉ M := by
    dsimp only [w]
    split
    · intro h
      have hz := mem_head.mp (hk h) k le_rfl
      simp at hz
    · assumption
  obtain ⟨a, b, hab, hind, hspan⟩ := corrected_vectors T hT hna st.paired hw
  obtain ⟨f, g, hfg, hxaf, hxbf, hxag, hxbg, hTaf, hTbf, hTag, hTbg⟩ :=
    new_dual_vectors hM a b (T a) (T b) hind
  let x' : Fin n ⊕ Fin 2 → VV := Sum.elim st.x ![a, b]
  let g' : Fin n ⊕ Fin 2 → VV := Sum.elim st.g ![f, g]
  have hp : CyclicPair T x' g' := by
    constructor
    · intro i j
      rcases i with i | i <;> rcases j with j | j
      · exact st.paired.1 i j
      · fin_cases j
        · exact (hab i).1
        · exact (hab i).2.1
      · fin_cases i
        · exact (hfg _ (cyclicSpan_mem T st.x j)).1
        · exact (hfg _ (cyclicSpan_mem T st.x j)).2
      · fin_cases i <;> fin_cases j
        · exact hxaf
        · exact hxbf
        · exact hxag
        · exact hxbg
    · intro i j
      rcases i with i | i <;> rcases j with j | j
      · simpa [x', g'] using st.paired.2 i j
      · simp only [Sum.inl_ne_inr, ite_false]
        fin_cases j
        · exact (hab i).2.2.1
        · exact (hab i).2.2.2
      · simp only [Sum.inr_ne_inl, ite_false]
        fin_cases i
        · exact (hfg _ (cyclicSpan_mem_iterate T st.x j)).1
        · exact (hfg _ (cyclicSpan_mem_iterate T st.x j)).2
      · fin_cases i <;> fin_cases j
        · exact hTaf
        · exact hTbf
        · exact hTag
        · exact hTbg
  let next : CyclicStage T (n + 2) := by
    refine ⟨x' ∘ finSumFinEquiv.symm, g' ∘ finSumFinEquiv.symm, ?_⟩
    refine ⟨fun i j => hp.1 _ _, ?_⟩
    intro i j
    simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using
      hp.2 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  have hn (i : Fin n) : next.x (Fin.castAdd 2 i) = st.x i ∧
      next.g (Fin.castAdd 2 i) = st.g i := by
    simp [next, x', g', finSumFinEquiv_symm_apply_castAdd]
  have hMN : M ≤ cyclicSpan T next.x :=
    old_span_le T st.x next.x fun i => ⟨Fin.castAdd 2 i, (hn i).1⟩
  refine ⟨next, hn, ?_⟩
  by_cases hv : v ∈ M
  · exact hMN hv
  · have hnv : w = v := by simp [w, hv]
    rw [← hnv]
    apply hspan _ hMN
    · have h := cyclicSpan_mem T next.x (finSumFinEquiv (Sum.inr (1 : Fin 2)))
      simpa [next, x'] using h
    · have h := cyclicSpan_mem_iterate T next.x (finSumFinEquiv (Sum.inr (0 : Fin 2)))
      simpa [next, x'] using h

private theorem CyclicStage.extend_both {T : Module.End ℚ VV} {n : ℕ} (st : CyclicStage T n)
    (hT : T ∈ R_174Sub) (hna : ¬ IsAlgebraic ℚ T) (v w : VV) :
    ∃ next : CyclicStage T (n + 4),
      (∀ i : Fin n, next.x (Fin.castAdd 4 i) = st.x i ∧ next.g (Fin.castAdd 4 i) = st.g i) ∧
      v ∈ cyclicSpan T next.x ∧ w ∈ cyclicSpan (EndFinsupp.transpose T hT) next.g := by
  let U := EndFinsupp.transpose T hT
  have hU : U ∈ R_174Sub := rowFinite_transpose T hT
  have hUn : ¬ IsAlgebraic ℚ U := fun h => hna (isAlgebraic_of_transpose hT h)
  obtain ⟨p, hp, hv⟩ := st.extend hT hna v
  let dual : CyclicStage U (n + 2) := ⟨p.g, p.x, p.paired.transpose hT⟩
  obtain ⟨q, hq, hw⟩ := dual.extend hU hUn w
  have hTT : EndFinsupp.transpose U hU = T := transpose_involutive T hT
  let next : CyclicStage T (n + 4) := ⟨q.g, q.x, hTT ▸ q.paired.transpose hU⟩
  refine ⟨next, ?_, ?_, hw⟩
  · intro i
    exact ⟨(hq (Fin.castAdd 2 i)).2.trans (hp i).1, (hq (Fin.castAdd 2 i)).1.trans (hp i).2⟩
  · exact old_span_le T p.x next.x (fun i => ⟨Fin.castAdd 2 i, (hq i).2⟩) hv


private noncomputable def exhaustStage (T : Module.End ℚ VV) (hT : T ∈ R_174Sub)
    (hna : ¬ IsAlgebraic ℚ T) : ∀ n, CyclicStage T (4 * n)
  | 0 => ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | n + 1 => ((exhaustStage T hT hna n).extend_both hT hna
      (Finsupp.single n 1) (Finsupp.single n 1)).choose

private theorem exhaustStage_step (T : Module.End ℚ VV) (hT : T ∈ R_174Sub)
    (hna : ¬ IsAlgebraic ℚ T) (n : ℕ) :
    let p := exhaustStage T hT hna n
    let q := exhaustStage T hT hna (n + 1)
    (∀ i : Fin (4 * n), q.x (Fin.castAdd 4 i) = p.x i ∧ q.g (Fin.castAdd 4 i) = p.g i) ∧
      Finsupp.single n 1 ∈ cyclicSpan T q.x ∧
      Finsupp.single n 1 ∈ cyclicSpan (EndFinsupp.transpose T hT) q.g :=
  ((exhaustStage T hT hna n).extend_both hT hna (Finsupp.single n 1)
    (Finsupp.single n 1)).choose_spec

private theorem exhaustStage_preserves (T : Module.End ℚ VV) (hT : T ∈ R_174Sub)
    (hna : ¬ IsAlgebraic ℚ T) {m n : ℕ} (hmn : m ≤ n) (i : Fin (4 * m)) :
    let j : Fin (4 * n) := ⟨i, by omega⟩
    (exhaustStage T hT hna n).x j = (exhaustStage T hT hna m).x i ∧
      (exhaustStage T hT hna n).g j = (exhaustStage T hT hna m).g i := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ n h ih =>
    let j : Fin (4 * n) := ⟨i, by omega⟩
    have hstep := (exhaustStage_step T hT hna n).1 j
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩

private theorem span_top_of_singles {P : Submodule ℚ VV}
    (h : ∀ n, Finsupp.single n (1 : ℚ) ∈ P) : P = ⊤ := by
  apply le_antisymm le_top
  rw [← Finsupp.span_single_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, c, rfl⟩
  rw [← Finsupp.smul_single_one]
  exact P.smul_mem c (h i)

/-- Alternating extensions exhaust the primal and restricted-dual coordinate spaces. -/
theorem exists_cyclic_pair (T : Module.End ℚ VV) (hT : T ∈ R_174Sub)
    (hna : ¬ IsAlgebraic ℚ T) :
    ∃ x g : ℕ → VV, CyclicPair T x g ∧ cyclicSpan T x = ⊤ ∧
      cyclicSpan (EndFinsupp.transpose T hT) g = ⊤ := by
  let st := exhaustStage T hT hna
  let x : ℕ → VV := fun i => (st (i + 1)).x ⟨i, by omega⟩
  let g : ℕ → VV := fun i => (st (i + 1)).g ⟨i, by omega⟩
  have agree (m : ℕ) (i : Fin (4 * m)) : x i = (st m).x i ∧ g i = (st m).g i := by
    let n := max m ((i : ℕ) + 1)
    have hm : m ≤ n := le_max_left ..
    have hi : (i : ℕ) + 1 ≤ n := le_max_right ..
    have h₁ := exhaustStage_preserves T hT hna hm i
    have h₂ := exhaustStage_preserves T hT hna hi (⟨(i : ℕ), by omega⟩ : Fin (4 * ((i : ℕ) + 1)))
    exact ⟨h₂.1.symm.trans h₁.1, h₂.2.symm.trans h₁.2⟩
  refine ⟨x, g, ⟨?_, ?_⟩, span_top_of_singles ?_, span_top_of_singles ?_⟩
  · intro i j
    let m := max i j + 1
    let ii : Fin (4 * m) := ⟨i, by dsimp [m]; omega⟩
    let jj : Fin (4 * m) := ⟨j, by dsimp [m]; omega⟩
    change pair (x jj) (g ii) = 0
    rw [(agree m jj).1, (agree m ii).2]
    exact (st m).paired.1 ii jj
  · intro i j
    let m := max i j + 1
    let ii : Fin (4 * m) := ⟨i, by dsimp [m]; omega⟩
    let jj : Fin (4 * m) := ⟨j, by dsimp [m]; omega⟩
    change pair (T (x jj)) (g ii) = if (ii : ℕ) = (jj : ℕ) then 1 else 0
    rw [(agree m jj).1, (agree m ii).2]
    simpa only [Fin.ext_iff] using (st m).paired.2 ii jj
  · intro n
    have hle := old_span_le T (st (n + 1)).x x (fun i => ⟨i, (agree _ i).1⟩)
    exact hle (exhaustStage_step T hT hna n).2.1
  · intro n
    have hle := old_span_le (EndFinsupp.transpose T hT) (st (n + 1)).g g
      (fun i => ⟨i, (agree _ i).2⟩)
    exact hle (exhaustStage_step T hT hna n).2.2

end DartLean.R_174

end

public section

/-! # The change of coordinates and its restricted-dual inverse -/

namespace DartLean.R_174

open EndFinsupp

/-- The even coordinates start the cyclic pairs and the odd coordinates are their images. -/
def cyclicCoordinate : ℕ ⊕ ℕ ≃ ℕ := Equiv.natSumNatEquivNat

private noncomputable def cyclicVector (T : Module.End ℚ VV) (x : ℕ → VV) (i : ℕ) : VV :=
  Sum.elim x (T ∘ x) (cyclicCoordinate.symm i)

private noncomputable def synthesis (T : Module.End ℚ VV) (x : ℕ → VV) : Module.End ℚ VV :=
  Finsupp.linearCombination ℚ (cyclicVector T x)

private theorem synthesis_single (T : Module.End ℚ VV) (x : ℕ → VV) (i : ℕ ⊕ ℕ) :
    synthesis T x (Finsupp.single (cyclicCoordinate i) 1) = Sum.elim x (T ∘ x) i := by
  rw [synthesis, Finsupp.linearCombination_single, one_smul]
  simp [cyclicVector]

private theorem synthesis_surjective {T : Module.End ℚ VV} {x : ℕ → VV}
    (hspan : cyclicSpan T x = ⊤) : Function.Surjective (synthesis T x) := by
  rw [← LinearMap.range_eq_top, synthesis, Finsupp.range_linearCombination]
  rw [← hspan, cyclicSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := cyclicCoordinate.surjective i
    rcases i with i | i
    · exact Or.inl ⟨i, by simp [cyclicVector]⟩
    · exact Or.inr ⟨i, by simp [cyclicVector]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨cyclicCoordinate (Sum.inl i), by simp [cyclicVector]⟩
    · exact ⟨cyclicCoordinate (Sum.inr i), by simp [cyclicVector]⟩

private theorem synthesis_g {T : Module.End ℚ VV} {x g : ℕ → VV} (h : CyclicPair T x g)
    (z : VV) (i : ℕ) : pair (synthesis T x z) (g i) = z (cyclicCoordinate (Sum.inr i)) := by
  have he : (pairLinear (g i)).comp (synthesis T x) =
      FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) (cyclicCoordinate (Sum.inr i)) := by
    apply Finsupp.lhom_ext'
    intro j
    apply LinearMap.ext
    intro c
    obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
    change pair (synthesis T x (Finsupp.single (cyclicCoordinate j) c)) (g i) =
      Finsupp.single (cyclicCoordinate j) c (cyclicCoordinate (Sum.inr i))
    rw [← Finsupp.smul_single_one, map_smul, pair_smul_left, synthesis_single]
    rcases j with j | j
    · simp [h.1]
    · rw [show Sum.elim x (T ∘ x) (Sum.inr j) = T (x j) by rfl, h.2]
      simp [Finsupp.single_apply]
  exact DFunLike.congr_fun he z

private theorem synthesis_injective {T : Module.End ℚ VV} (hT : T ∈ R_174Sub)
    {x g : ℕ → VV} (h : CyclicPair T x g) : Function.Injective (synthesis T x) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro z hz
  change synthesis T x z = 0 at hz
  have hr (i : ℕ) : z (cyclicCoordinate (Sum.inr i)) = 0 := by
    rw [← synthesis_g h z i, hz]
    simp [pair]
  apply (Submodule.mem_bot ℚ).2
  apply Finsupp.ext
  intro j
  obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
  rcases j with i | i
  · have hs : pair (synthesis T x z) (EndFinsupp.transpose T hT (g i)) =
        z (cyclicCoordinate (Sum.inl i)) := by
      rw [apply_eq_sum, Finsupp.sum, pair_sum_left]
      let k := cyclicCoordinate (Sum.inl i)
      have hterm (l : ℕ) : pair (z l • synthesis T x (Finsupp.single l 1))
          (EndFinsupp.transpose T hT (g i)) = if l = k then z l else 0 := by
        obtain ⟨l, rfl⟩ := cyclicCoordinate.surjective l
        rw [pair_smul_left, synthesis_single]
        rcases l with l | l
        · change z (cyclicCoordinate (Sum.inl l)) * pair (x l)
              (EndFinsupp.transpose T hT (g i)) = _
          rw [← pair_transpose T hT, h.2]
          simp [k, eq_comm]
        · rw [hr]
          simp [k]
      simp_rw [hterm]
      by_cases hk : k ∈ z.support
      · simp [hk, k]
      · have hz' := Finsupp.notMem_support_iff.mp hk
        simpa [hk] using hz'.symm
    rw [hz] at hs
    simpa [pair] using hs.symm
  · exact hr i

private theorem exists_pair_coordinates {T : Module.End ℚ VV} (hT : T ∈ R_174Sub)
    {x g : ℕ → VV} (h : CyclicPair T x g)
    (hdual : cyclicSpan (EndFinsupp.transpose T hT) g = ⊤) (w : VV) :
    ∃ z : VV, ∀ i, pair (x i) w = z i := by
  let U := EndFinsupp.transpose T hT
  let P : Submodule ℚ VV :=
    { carrier := {v | ∃ z : VV, ∀ i, pair (x i) v = z i}
      zero_mem' := ⟨0, fun i => by simp [pair]⟩
      add_mem' := by
        rintro a b ⟨za, ha⟩ ⟨zb, hb⟩
        exact ⟨za + zb, fun i => by rw [pair_add_right, ha, hb, add_apply]⟩
      smul_mem' := by
        rintro c v ⟨z, hz⟩
        exact ⟨c • z, fun i => by rw [pair_smul_right, hz, smul_apply, smul_eq_mul]⟩ }
  have hle : cyclicSpan U g ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨0, h.1 i⟩
    · refine ⟨Finsupp.single i 1, fun j => ?_⟩
      change pair (x j) (EndFinsupp.transpose T hT (g i)) = _
      rw [← pair_transpose T hT, h.2, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
  exact hle (by rw [hdual]; trivial)

private theorem synthesis_mem {T : Module.End ℚ VV} (hT : T ∈ R_174Sub)
    {x g : ℕ → VV} (h : CyclicPair T x g)
    (hdual : cyclicSpan (EndFinsupp.transpose T hT) g = ⊤) :
    synthesis T x ∈ R_174Sub := by
  intro i
  let w : VV := Finsupp.single i 1
  obtain ⟨z, hz⟩ := exists_pair_coordinates hT h hdual w
  obtain ⟨y, hy⟩ := exists_pair_coordinates hT h hdual (EndFinsupp.transpose T hT w)
  refine ((z.support.finite_toSet.image (cyclicCoordinate ∘ Sum.inl)).union
    (y.support.finite_toSet.image (cyclicCoordinate ∘ Sum.inr))).subset ?_
  intro j hj
  change entry (synthesis T x) i j ≠ 0 at hj
  obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
  rw [entry_def, synthesis_single, ← pair_single_right] at hj
  rcases j with j | j
  · change pair (x j) w ≠ 0 at hj
    rw [hz] at hj
    exact Or.inl ⟨j, Finsupp.mem_support_iff.mpr hj, rfl⟩
  · change pair (T (x j)) w ≠ 0 at hj
    rw [pair_transpose T hT, hy] at hj
    exact Or.inr ⟨j, Finsupp.mem_support_iff.mpr hj, rfl⟩

private theorem transpose_synthesis_surjective {T : Module.End ℚ VV} (hT : T ∈ R_174Sub)
    {x g : ℕ → VV} (h : CyclicPair T x g) (hS : synthesis T x ∈ R_174Sub) :
    Function.Surjective (EndFinsupp.transpose (synthesis T x) hS) := by
  let S := synthesis T x
  let Q := EndFinsupp.transpose S hS
  have hcoord (w : VV) (j : ℕ ⊕ ℕ) :
      Q w (cyclicCoordinate j) = pair (Sum.elim x (T ∘ x) j) w := by
    rw [← pair_single_left, ← pair_transpose S hS, synthesis_single]
  have hr (i : ℕ) : Q (g i) = Finsupp.single (cyclicCoordinate (Sum.inr i)) 1 := by
    apply Finsupp.ext
    intro j
    obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
    rw [hcoord]
    rcases j with j | j
    · simp [h.1]
    · rw [show Sum.elim x (T ∘ x) (Sum.inr j) = T (x j) by rfl,
        h.2, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : ¬ cyclicCoordinate (Sum.inr j) = cyclicCoordinate (Sum.inr i) := by
          intro hc
          exact hij (Sum.inr.inj (cyclicCoordinate.injective hc)).symm
        simp [hij, hji]
  have hright (z : VV) (hz : ∀ i, z (cyclicCoordinate (Sum.inl i)) = 0) :
      z ∈ LinearMap.range Q := by
    rw [← Finsupp.sum_single z, Finsupp.sum]
    apply (LinearMap.range Q).sum_mem
    intro j hj
    obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
    rcases j with j | j
    · rw [hz, Finsupp.single_zero]
      exact (LinearMap.range Q).zero_mem
    · rw [← Finsupp.smul_single_one, ← hr]
      exact (LinearMap.range Q).smul_mem _ ⟨g j, rfl⟩
  have hl (i : ℕ) : Finsupp.single (cyclicCoordinate (Sum.inl i)) 1 ∈ LinearMap.range Q := by
    let w := EndFinsupp.transpose T hT (g i)
    let v := Finsupp.single (cyclicCoordinate (Sum.inl i)) (1 : ℚ)
    have hv : Q w - v ∈ LinearMap.range Q := by
      apply hright
      intro j
      rw [sub_apply, hcoord]
      change pair (x j) (EndFinsupp.transpose T hT (g i)) - _ = _
      rw [← pair_transpose T hT, h.2]
      simp [v, Finsupp.single_apply, eq_comm]
    simpa using (LinearMap.range Q).sub_mem (show Q w ∈ LinearMap.range Q from ⟨w, rfl⟩) hv
  rw [← LinearMap.range_eq_top]
  apply le_antisymm le_top
  rw [← Finsupp.span_single_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, c, rfl⟩
  rw [← Finsupp.smul_single_one]
  apply (LinearMap.range Q).smul_mem
  obtain ⟨j, rfl⟩ := cyclicCoordinate.surjective j
  rcases j with i | i
  · exact hl i
  · exact ⟨g i, hr i⟩

/-- In the coordinates of a cyclic pair together with its restricted-dual exhaustion,
synthesis is a unit of the row-and-column-finite ring. -/
theorem exists_cyclic_changeOfBasis (T : Module.End ℚ VV) (hT : T ∈ R_174Sub)
    (hna : ¬ IsAlgebraic ℚ T) :
    ∃ S : R_174ˣ, ∀ i : ℕ,
      T (R_174.toEnd (S : R_174) (Finsupp.single (cyclicCoordinate (Sum.inl i)) 1)) =
        R_174.toEnd (S : R_174) (Finsupp.single (cyclicCoordinate (Sum.inr i)) 1) := by
  obtain ⟨x, g, h, hx, hg⟩ := exists_cyclic_pair T hT hna
  let S := synthesis T x
  have hS : S ∈ R_174Sub := synthesis_mem hT h hg
  have hs := synthesis_surjective hx
  let e := LinearEquiv.ofBijective S ⟨synthesis_injective hT h, hs⟩
  let Q := EndFinsupp.transpose S hS
  have hq : Function.Surjective Q := transpose_synthesis_surjective hT h hS
  have hqi : Function.Injective Q := by
    intro u v huv
    apply Finsupp.ext
    intro i
    obtain ⟨z, hz⟩ := hs (Finsupp.single i 1)
    rw [← pair_single_left i u, ← pair_single_left i v, ← hz,
      pair_transpose S hS, pair_transpose S hS, huv]
  let f := LinearEquiv.ofBijective Q ⟨hqi, hq⟩
  have h_inv : e.symm.toLinearMap ∈ R_174Sub := by
    apply mem_of_adjoint (U := f.symm.toLinearMap)
    intro v w
    have hpair := pair_transpose S hS (e.symm v) (f.symm w)
    change pair (e (e.symm v)) (f.symm w) = pair (e.symm v) (f (f.symm w)) at hpair
    simpa using hpair.symm
  let U : R_174ˣ := ⟨⟨S, hS⟩, ⟨e.symm.toLinearMap, h_inv⟩,
    Subtype.ext (LinearMap.ext e.apply_symm_apply), Subtype.ext (LinearMap.ext e.symm_apply_apply)⟩
  refine ⟨U, fun i => ?_⟩
  change T (synthesis T x _) = synthesis T x _
  rw [synthesis_single, synthesis_single]
  rfl

end DartLean.R_174

end
