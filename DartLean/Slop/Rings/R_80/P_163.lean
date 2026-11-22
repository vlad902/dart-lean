module

public import DartLean.Slop.Rings.R_80.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000080` has an involution (`PROP_000163`)

O'Meara's `B = [[U, M], [N, V]]` carries the anti-automorphism
`φ [[u, m], [n, v]] = [[vᵀ, mᵀ], [nᵀ, uᵀ]]`.  It is realized here as the **adjoint** for the
symmetric, nondegenerate pairing on `Z = X × Y`
`⟨(x, y), (x', y')⟩ = x · y' + x' · y` (finite sums, as `y, y' ∈ Y` are finitely supported):
`⟨f z, w⟩ = ⟨z, f* w⟩`.  For `f ∈ B` the adjoint exists, its coordinates being
`(f* w)₁ j = ⟨f (0, eⱼ), w⟩` and `(f* w)₂ j = ⟨f (eⱼ, 0), w⟩` (finitely many nonzero by
row-finiteness of `U` and finiteness of `N`), and `f* ∈ B`.  Uniqueness of adjoints
(nondegeneracy) then gives `f** = f`, `(fg)* = g* f*`, `(f + g)* = f* + g*` abstractly.
-/

namespace R_80

variable {prm : R_80.Param.{u}}

/-! ### The pairing -/

/-- `x · y = ∑ₖ yₖ xₖ`. -/
noncomputable def dot (x : X_80 prm) (y : Y_80 prm) : F_80 prm := y.sum fun k c => c * x k

theorem dot_add_left (x x' : X_80 prm) (y : Y_80 prm) : dot (x + x') y = dot x y + dot x' y := by
  simp only [dot, Pi.add_apply, mul_add]
  exact Finsupp.sum_add

theorem dot_smul_left (c : F_80 prm) (x : X_80 prm) (y : Y_80 prm) :
    dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by ring

theorem dot_add_right (x : X_80 prm) (y y' : Y_80 prm) : dot x (y + y') = dot x y + dot x y' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem dot_smul_right (c : F_80 prm) (x : X_80 prm) (y : Y_80 prm) :
    dot x (c • y) = c * dot x y := by
  rw [dot, Finsupp.sum_smul_index' (fun _ => zero_mul _), dot, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, mul_assoc]

theorem dot_zero_left (y : Y_80 prm) : dot 0 y = 0 := by simp [dot]

theorem dot_zero_right (x : X_80 prm) : dot x 0 = 0 := by simp [dot]

theorem dot_single_right (x : X_80 prm) (j : ℕ) (c : F_80 prm) :
    dot x (Finsupp.single j c) = c * x j :=
  Finsupp.sum_single_index (zero_mul _)

theorem dot_single_left (y : Y_80 prm) (j : ℕ) :
    dot (Pi.single j 1 : X_80 prm) y = y j := by
  classical
  rw [dot, Finsupp.sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; simp [Finsupp.notMem_support_iff.mp hj]

theorem dot_eq_zero (x : X_80 prm) (y : Y_80 prm) (h : ∀ k ∈ y.support, x k = 0) :
    dot x y = 0 :=
  Finset.sum_eq_zero fun k hk => by simp only [h k hk, mul_zero]

/-- The pairing `⟨(x, y), (x', y')⟩ = x · y' + x' · y`. -/
noncomputable def pair (z w : Z_80 prm) : F_80 prm := dot z.1 w.2 + dot w.1 z.2

theorem pair_comm (z w : Z_80 prm) : pair z w = pair w z := add_comm _ _

theorem pair_add_right (z w w' : Z_80 prm) : pair z (w + w') = pair z w + pair z w' := by
  simp only [pair, Prod.fst_add, Prod.snd_add, dot_add_right, dot_add_left]; ring

theorem pair_smul_right (c : F_80 prm) (z w : Z_80 prm) : pair z (c • w) = c * pair z w := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, dot_smul_right, dot_smul_left]; ring

theorem pair_add_left (z z' w : Z_80 prm) : pair (z + z') w = pair z w + pair z' w := by
  rw [pair_comm, pair_add_right, pair_comm w, pair_comm w]

theorem pair_smul_left (c : F_80 prm) (z w : Z_80 prm) : pair (c • z) w = c * pair z w := by
  rw [pair_comm, pair_smul_right, pair_comm]

/-- The pairing against a fixed `w`, as a linear functional. -/
noncomputable def pairL (w : Z_80 prm) : Z_80 prm →ₗ[F_80 prm] F_80 prm where
  toFun z := pair z w
  map_add' z z' := pair_add_left z z' w
  map_smul' c z := pair_smul_left c z w

theorem pair_inl_single (w : Z_80 prm) (j : ℕ) :
    pair ((Pi.single j 1 : X_80 prm), (0 : Y_80 prm)) w = w.2 j := by
  simp [pair, dot_single_left, dot_zero_right]

theorem pair_inr_single (w : Z_80 prm) (j : ℕ) :
    pair ((0 : X_80 prm), (Finsupp.single j 1 : Y_80 prm)) w = w.1 j := by
  simp [pair, dot_single_right, dot_zero_left]

/-- **Nondegeneracy.** -/
theorem eq_of_pair_eq {w w' : Z_80 prm} (h : ∀ z, pair z w = pair z w') : w = w' := by
  refine Prod.ext (funext fun j => ?_) (Finsupp.ext fun j => ?_)
  · have := h (0, Finsupp.single j 1)
    rwa [pair_inr_single, pair_inr_single] at this
  · have := h (Pi.single j 1, 0)
    rwa [pair_inl_single, pair_inl_single] at this

/-- **A "continuous" functional is determined by its values on the basis.** -/
theorem functional_ext (φ : Z_80 prm →ₗ[F_80 prm] F_80 prm) (T : Finset ℕ)
    (hφ : ∀ x : X_80 prm, (∀ j ∈ T, x j = 0) → φ (x, 0) = 0)
    (hX : ∀ j, φ ((Pi.single j 1 : X_80 prm), 0) = 0)
    (hY : ∀ j, φ (0, (Finsupp.single j 1 : Y_80 prm)) = 0) : φ = 0 := by
  have h2 : ∀ y : Y_80 prm, φ (0, y) = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact φ.map_zero
    | add a b ha hb =>
      have : ((0 : X_80 prm), a + b) = (0, a) + (0, b) := by simp
      rw [this, map_add, ha, hb, add_zero]
    | single j c =>
      have : ((0 : X_80 prm), Finsupp.single j c) = c • (0, Finsupp.single j 1) := by
        simp [Finsupp.smul_single]
      rw [this, map_smul, hY, smul_zero]
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  have hsplit : ((x, y) : Z_80 prm) = (x, 0) + (0, y) := by simp
  rw [hsplit, map_add, LinearMap.zero_apply, h2, add_zero]
  have hx := hφ _ (sub_finset_sum_apply prm x T)
  have hlin : ((x - ∑ k ∈ T, x k • (Pi.single k 1 : X_80 prm), 0) : Z_80 prm)
      = (x, 0) - ∑ k ∈ T, x k • ((Pi.single k 1 : X_80 prm), (0 : Y_80 prm)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [hlin, map_sub, map_sum] at hx
  simp only [map_smul, hX, smul_zero, Finset.sum_const_zero, sub_zero] at hx
  exact hx

/-! ### Adjoints -/

/-- `g` is an adjoint of `f`. -/
def IsAdj (f g : E_80 prm) : Prop := ∀ z w, pair (f z) w = pair z (g w)

theorem IsAdj.unique {f g g' : E_80 prm} (h : IsAdj f g) (h' : IsAdj f g') : g = g' :=
  LinearMap.ext fun w => eq_of_pair_eq fun z => by rw [← h, h']

theorem IsAdj.symm {f g : E_80 prm} (h : IsAdj f g) : IsAdj g f := fun z w => by
  rw [pair_comm, ← h, pair_comm]

theorem IsAdj.mul {f g f' g' : E_80 prm} (h : IsAdj f g) (h' : IsAdj f' g') :
    IsAdj (f * f') (g' * g) := fun z w => by
  rw [mul_apply_eq_comp, h, h', mul_apply_eq_comp]

theorem IsAdj.add {f g f' g' : E_80 prm} (h : IsAdj f g) (h' : IsAdj f' g') :
    IsAdj (f + f') (g + g') := fun z w => by
  rw [LinearMap.add_apply, LinearMap.add_apply, pair_add_left, pair_add_right, h, h']

theorem isAdj_one : IsAdj (1 : E_80 prm) 1 := fun _ _ => rfl

variable (prm)

/-- For `f ∈ B`, the `N`-row finiteness and the row-finiteness of `U` in a form usable below. -/
theorem adj_snd_finite (f : E_80 prm) (hf : f ∈ sub prm) (w : Z_80 prm) :
    (Function.support fun j => pair (f ((Pi.single j 1 : X_80 prm), 0)) w).Finite := by
  classical
  obtain ⟨hR, S, T, hS, -⟩ := hf
  choose Sk hSk using hR
  refine (S ∪ w.2.support.biUnion Sk).finite_toSet.subset fun j hj => ?_
  by_contra hjn
  simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Finset.mem_coe, Set.mem_iUnion,
    not_or, not_exists] at hjn
  obtain ⟨hjS, hjk⟩ := hjn
  apply hj
  have h2 : (f ((Pi.single j 1 : X_80 prm), 0)).2 = 0 :=
    hS _ fun i hi => Pi.single_eq_of_ne (fun h : i = j => hjS (h ▸ hi)) _
  simp only [pair, h2, dot_zero_right, add_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  change w.2 k * (f ((Pi.single j 1 : X_80 prm), 0)).1 k = 0
  rw [hSk k _ fun i hi => Pi.single_eq_of_ne (fun h : i = j => hjk k hk (h ▸ hi)) _, mul_zero]

/-- The adjoint of `f ∈ B`, as a function. -/
noncomputable def adjFun (f : E_80 prm) (hf : f ∈ sub prm) (w : Z_80 prm) : Z_80 prm :=
  (fun j => pair (f (0, (Finsupp.single j 1 : Y_80 prm))) w,
   Finsupp.ofSupportFinite _ (adj_snd_finite prm f hf w))

theorem adjFun_fst (f : E_80 prm) (hf : f ∈ sub prm) (w : Z_80 prm) (j : ℕ) :
    (adjFun prm f hf w).1 j = pair (f (0, (Finsupp.single j 1 : Y_80 prm))) w := rfl

theorem adjFun_snd (f : E_80 prm) (hf : f ∈ sub prm) (w : Z_80 prm) (j : ℕ) :
    (adjFun prm f hf w).2 j = pair (f ((Pi.single j 1 : X_80 prm), 0)) w := by
  simp [adjFun, Finsupp.ofSupportFinite_coe]

/-- The adjoint of `f ∈ B`. -/
noncomputable def adj (f : E_80 prm) (hf : f ∈ sub prm) : E_80 prm where
  toFun := adjFun prm f hf
  map_add' w w' := Prod.ext (funext fun j => by
      simp only [adjFun_fst, Prod.fst_add, Pi.add_apply, pair_add_right])
    (Finsupp.ext fun j => by
      simp only [adjFun_snd, Prod.snd_add, Finsupp.coe_add, Pi.add_apply, pair_add_right])
  map_smul' c w := Prod.ext (funext fun j => by
      simp only [adjFun_fst, Prod.smul_fst, Pi.smul_apply, pair_smul_right, smul_eq_mul,
        RingHom.id_apply])
    (Finsupp.ext fun j => by
      simp only [adjFun_snd, Prod.smul_snd, Finsupp.coe_smul, Pi.smul_apply, pair_smul_right,
        smul_eq_mul, RingHom.id_apply])

theorem adj_fst (f : E_80 prm) (hf : f ∈ sub prm) (w : Z_80 prm) (j : ℕ) :
    (adj prm f hf w).1 j = pair (f (0, (Finsupp.single j 1 : Y_80 prm))) w := rfl

theorem adj_snd (f : E_80 prm) (hf : f ∈ sub prm) (w : Z_80 prm) (j : ℕ) :
    (adj prm f hf w).2 j = pair (f ((Pi.single j 1 : X_80 prm), 0)) w := adjFun_snd prm f hf w j

theorem pair_inl (x : X_80 prm) (w : Z_80 prm) : pair (x, 0) w = dot x w.2 := by
  simp [pair, dot_zero_right]

theorem adj_mem (f : E_80 prm) (hf : f ∈ sub prm) : adj prm f hf ∈ sub prm := by
  classical
  obtain ⟨-, S, T, hS, hT⟩ := id hf
  refine ⟨fun j => ⟨(f (0, (Finsupp.single j 1 : Y_80 prm))).2.support, fun u hu => ?_⟩,
    T, S, fun u hu => Finsupp.ext fun j => ?_, fun u j hj => ?_⟩
  · rw [adj_fst, pair_comm, pair_inl]
    exact dot_eq_zero _ _ hu
  · rw [adj_snd, pair_comm, pair_inl, Finsupp.coe_zero, Pi.zero_apply]
    refine dot_eq_zero _ _ fun k hk => hu k ?_
    by_contra hkT
    exact (Finsupp.mem_support_iff.mp hk) (hT _ k hkT)
  · rw [adj_snd, pair_comm, pair_inl]
    have h2 : (f ((Pi.single j 1 : X_80 prm), 0)).2 = 0 :=
      hS _ fun i hi => Pi.single_eq_of_ne (fun h : i = j => hj (h ▸ hi)) _
    rw [h2, dot_zero_right]

theorem isAdj_adj (f : E_80 prm) (hf : f ∈ sub prm) : IsAdj f (adj prm f hf) := by
  classical
  intro z w
  obtain ⟨hR, S, T, hS, -⟩ := id hf
  choose Sk hSk using hR
  have key : (pairL w ∘ₗ f) - pairL (adj prm f hf w) = 0 := by
    refine functional_ext _ (S ∪ w.2.support.biUnion Sk ∪
      (adj prm f hf w).2.support) ?_ ?_ ?_
    · intro x hx
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, pairL, LinearMap.coe_mk,
        AddHom.coe_mk]
      have h2 : (f (x, 0)).2 = 0 := hS x fun j hj => hx j (by simp [hj])
      have h1 : pair (f (x, 0)) w = 0 := by
        simp only [pair, h2, dot_zero_right, add_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        change w.2 k * (f (x, 0)).1 k = 0
        rw [hSk k x fun i hi => hx i (by
          simp only [Finset.mem_union, Finset.mem_biUnion]
          exact Or.inl (Or.inr ⟨k, hk, hi⟩)), mul_zero]
      rw [h1, pair_inl, dot_eq_zero _ _ fun k hk => hx k (by simp [hk]), sub_zero]
    · intro j
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, pairL, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [pair_inl_single, adj_snd, sub_self]
    · intro j
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, pairL, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [pair_inr_single, adj_fst, sub_self]
  have := congrArg (fun φ => φ z) key
  simpa [pairL, sub_eq_zero] using this

/-- The adjoint as an element of `R_80`. -/
noncomputable def starElt (a : R_80 prm) : R_80 prm := ⟨adj prm a.val a.property, adj_mem prm a.val a.property⟩

theorem isAdj_starElt (a : R_80 prm) : IsAdj a.val (starElt prm a).val := isAdj_adj prm a.val a.property

theorem starElt_eq_of_isAdj {a b : R_80 prm} (h : IsAdj a.val b.val) : starElt prm a = b :=
  Subtype.ext ((isAdj_starElt prm a).unique h)

/-- **The involution of `RING_000080`.** -/
@[instance_reducible]
noncomputable def starRing : StarRing (R_80 prm) where
  star := starElt prm
  star_involutive a := starElt_eq_of_isAdj prm (isAdj_starElt prm a).symm
  star_mul a b := starElt_eq_of_isAdj prm ((isAdj_starElt prm a).mul (isAdj_starElt prm b))
  star_add a b := starElt_eq_of_isAdj prm ((isAdj_starElt prm a).add (isAdj_starElt prm b))

end R_80

/-- **`RING_000080` is involutive** (`PROP_000163`). -/
@[dart_ring_property]
theorem P_163_R_80 (prm : R_80.Param.{u}) : P_163 (R_80 prm) := ⟨R_80.starRing prm⟩

end DartLean
