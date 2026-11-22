module

public import DartLean.Slop.Rings.R_159.Def
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.LocalRing.Basic

public import DartLean.RingProperties.P_162.Def
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

open Set

/-! # The monomial normal form of `RING_000159 = ⋀(V)`, `dim V = ℵ₀`

Everything DART records about the Grassmann algebra reads off one structure: the monomial basis
`{E s | s : Finset ℕ}` of `⋀(V)` over `ℚ`, together with the two multiplication rules

* `E s * E t = 0`             when `s ∩ t ≠ ∅`  (`E159_mul_of_not_disjoint`),
* `E s * E t = c • E (s ∪ t)` with `c = ±1`     when `s ∩ t = ∅`  (`E159_mul_of_disjoint`).

Mathlib supplies the basis (`Module.Basis.ExteriorAlgebra`, indexed by `Finset ℕ`) and both
rules (`ExteriorAlgebra.basis_mul_of_disjoint` / `_of_not_disjoint`); this file only strips the
`Set.powersetCard` bookkeeping off them and then derives, once and for all:

* the augmentation `ε159 : ⋀(V) →+* ℚ` and `ε159_E` (`ε(E s) = [s = ∅]`);
* **`isNilpotent_of_ε159_eq_zero`** — the augmentation ideal is nil (the key finiteness step:
  an element involves only finitely many generators, say `|S|` of them, and a product of
  `|S| + 1` monomials with nonempty support inside `S` must repeat a generator);
* **`R_159_isLocalRing`**, `mem_jacobson_R_159_iff` (`J(R) = ker ε`);
* **`E159_conj_eq_zero`** — `E s * r * E s = 0` for `s ≠ ∅` (`P_11`);
* **`exists_mul_eq_E159`** — every nonzero `a` has `r * a = c • E W` with `c ≠ 0` (`P_105`);
* the generators `g159 i` and `g159_listProd_ne_zero` (`P_89`, `P_97`);
* the anti-automorphism `R_159_antiAutomorphic` (`CliffordAlgebra.reverseOpEquiv`), which
  transports every one-sided cell from `.left` to `.right`.
-/

/-- The standard basis `eᵢ = δᵢ` of `V = ℕ →₀ ℚ`. -/
noncomputable def b159 : Module.Basis ℕ ℚ V_159 := Finsupp.basisSingleOne

/-- The monomial basis of `⋀(V)`: `E s = e_{i₁} ∧ ⋯ ∧ e_{i_k}` for `s = {i₁ < ⋯ < i_k}`. -/
noncomputable def E159 (s : Finset ℕ) : R_159 := b159.ExteriorAlgebra s

/-- `E159` *is* a basis of `R_159` over `ℚ`. -/
noncomputable def basis159 : Module.Basis (Finset ℕ) ℚ R_159 := b159.ExteriorAlgebra

theorem basis159_apply (s : Finset ℕ) : basis159 s = E159 s := rfl

theorem E159_ne_zero (s : Finset ℕ) : E159 s ≠ 0 := Module.Basis.ne_zero _ s

theorem E159_empty : E159 ∅ = 1 := by
  rw [E159, Module.Basis.ExteriorAlgebra]; simp

/-- A degree-one monomial is a generator. -/
theorem E159_singleton (i : ℕ) : E159 {i} = ExteriorAlgebra.ι ℚ (b159 i) := by
  rw [E159, ExteriorAlgebra.basis_apply_ofCard (n := 1) b159 (by simp)]
  change (ExteriorAlgebra.ιMulti ℚ 1 _ : R_159) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_apply]
  congr 2
  have h := Finset.orderEmbOfFin_mem ({i} : Finset ℕ)
    (Set.powersetCard.mem_iff.mp (Set.powersetCard.ofCard (n := 1) (s := {i})
      (by simp)).property) 0
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- Overlapping monomials multiply to `0`. -/
theorem E159_mul_of_not_disjoint {s t : Finset ℕ} (h : ¬ Disjoint s t) :
    E159 s * E159 t = 0 := by
  have := ExteriorAlgebra.basis_mul_of_not_disjoint b159
    (Set.powersetCard.ofCard (s := s) rfl) (Set.powersetCard.ofCard (s := t) rfl) h
  simpa [E159] using this

/-- Disjoint monomials multiply to `± E (s ∪ t)`. -/
theorem E159_mul_of_disjoint {s t : Finset ℕ} (h : Disjoint s t) :
    ∃ c : ℚ, c ≠ 0 ∧ E159 s * E159 t = c • E159 (s ∪ t) := by
  have h' : Disjoint (Set.powersetCard.ofCard (s := s) rfl).val
      (Set.powersetCard.ofCard (s := t) rfl).val := h
  have key := ExteriorAlgebra.basis_mul_of_disjoint b159 _ _ h'
  set ε := (Set.powersetCard.permOfDisjoint h').sign with hε
  refine ⟨((ε : ℤ) : ℚ), ?_, ?_⟩
  · rcases Int.units_eq_one_or ε with h1 | h1 <;> rw [h1] <;> norm_num
  · have hu : ((Set.powersetCard.disjUnion h' : Set.powersetCard ℕ _) : Finset ℕ) = s ∪ t := by
      simp [Finset.disjUnion_eq_union]
    rw [hu, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ] at key
    exact key

theorem E159_mul_ne_zero {s t : Finset ℕ} (h : Disjoint s t) : E159 s * E159 t ≠ 0 := by
  obtain ⟨c, hc, hst⟩ := E159_mul_of_disjoint h
  rw [hst]
  simpa [hc] using E159_ne_zero (s ∪ t)

/-- `E (s ∪ t)` is a left multiple of `E t` whenever `s` and `t` are disjoint. -/
theorem E159_union_mem_span {s t : Finset ℕ} (h : Disjoint s t) :
    ∃ r : R_159, r * E159 t = E159 (s ∪ t) := by
  obtain ⟨c, hc, hst⟩ := E159_mul_of_disjoint h
  exact ⟨c⁻¹ • E159 s, by rw [smul_mul_assoc, hst, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-! ### The augmentation -/

/-- The augmentation `ε : ⋀(V) →ₐ[ℚ] ℚ`, `ι v ↦ 0`.  Its kernel is the (unique) maximal ideal. -/
noncomputable def ε159A : R_159 →ₐ[ℚ] ℚ := ExteriorAlgebra.algebraMapInv

/-- The augmentation as a ring hom. -/
noncomputable def ε159 : R_159 →+* ℚ := ε159A.toRingHom

theorem ε159_apply (x : R_159) : ε159 x = ε159A x := rfl

@[simp] theorem ε159A_ι (v : V_159) : ε159A (ExteriorAlgebra.ι ℚ v) = 0 := by
  change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℚ v) = 0
  rw [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply]
  rfl

@[simp] theorem ε159_ι (v : V_159) : ε159 (ExteriorAlgebra.ι ℚ v) = 0 := ε159A_ι v

/-- `ε (E s) = 1` if `s = ∅` and `0` otherwise. -/
theorem ε159A_E (s : Finset ℕ) : ε159A (E159 s) = if s = ∅ then 1 else 0 := by
  classical
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp [E159_empty]
  · have hd : Disjoint ({i} : Finset ℕ) (s.erase i) := by
      simp [Finset.disjoint_singleton_left]
    obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint hd
    have hun : ({i} : Finset ℕ) ∪ s.erase i = s := by
      ext j; by_cases hj : j = i <;> simp [hj, hi]
    rw [hun] at hcm
    have h2 := congrArg ε159A hcm
    rw [map_mul, map_smul, E159_singleton, ε159A_ι, zero_mul, smul_eq_mul] at h2
    have hz : ε159A (E159 s) = 0 := by
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact absurd h hc
      · exact h
    rw [hz, ite_eq_right (Finset.ne_empty_iff_nonempty.mpr ⟨i, hi⟩)]

theorem ε159_E (s : Finset ℕ) : ε159 (E159 s) = if s = ∅ then 1 else 0 := ε159A_E s

/-- Expansion of `x` in the monomial basis, as a sum over the support. -/
theorem basis159_sum_repr (x : R_159) :
    ∑ s ∈ (basis159.repr x).support, (basis159.repr x s) • E159 s = x := by
  conv_rhs => rw [← basis159.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

/-- The augmentation reads off the coefficient of the empty monomial. -/
theorem ε159_eq_repr (x : R_159) : ε159 x = basis159.repr x ∅ := by
  classical
  conv_lhs => rw [← basis159_sum_repr x]
  rw [ε159_apply, map_sum]
  simp only [map_smul, ε159A_E, smul_eq_mul]
  by_cases h : ∅ ∈ (basis159.repr x).support
  · rw [Finset.sum_eq_single (∅ : Finset ℕ)]
    · simp
    · intro s _ hne; simp [hne]
    · intro hcon; exact absurd h hcon
  · rw [Finsupp.notMem_support_iff.mp h]
    refine Finset.sum_eq_zero fun s hs => ?_
    have : s ≠ ∅ := fun hc => h (hc ▸ hs)
    simp [this]

/-! ### The augmentation ideal is nil -/

/-- The span of the monomials `E s` with `s ⊆ S` and `k ≤ |s|`. -/
private noncomputable def W159 (S : Finset ℕ) (k : ℕ) : Submodule ℚ R_159 :=
  Submodule.span ℚ {y | ∃ s : Finset ℕ, s ⊆ S ∧ k ≤ s.card ∧ y = E159 s}

private theorem W159_mul (S : Finset ℕ) (j k : ℕ) : W159 S j * W159 S k ≤ W159 S (j + k) := by
  classical
  rw [W159, W159, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro y ⟨a, ⟨s, hsS, hsc, rfl⟩, b, ⟨t, htS, htc, rfl⟩, rfl⟩
  change E159 s * E159 t ∈ W159 S (j + k)
  by_cases hd : Disjoint s t
  · obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
    rw [hcm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s ∪ t, ?_, ?_, rfl⟩)
    · exact Finset.union_subset hsS htS
    · rw [Finset.card_union_of_disjoint hd]; omega
  · rw [E159_mul_of_not_disjoint hd]; exact Submodule.zero_mem _

private theorem W159_eq_bot {S : Finset ℕ} {k : ℕ} (hk : S.card < k) : W159 S k = ⊥ := by
  rw [W159, Submodule.span_eq_bot]
  rintro y ⟨s, hsS, hsc, rfl⟩
  exact absurd (le_trans hsc (Finset.card_le_card hsS)) (by omega)

private theorem pow_mem_W159 {S : Finset ℕ} {x : R_159} (hx : x ∈ W159 S 1) (k : ℕ) :
    x ^ k ∈ W159 S k := by
  induction k with
  | zero =>
      have h1 : (1 : R_159) ∈ W159 S 0 :=
        Submodule.subset_span ⟨∅, by simp, by simp, E159_empty.symm⟩
      simpa using h1
  | succ n ih =>
      rw [pow_succ]
      exact W159_mul S n 1 (Submodule.mul_mem_mul ih hx)

/-- **The augmentation ideal of `⋀(V)` is nil.**  If `ε x = 0` then `x` is a `ℚ`-combination of
monomials `E s` with `s ≠ ∅`; all those `s` lie in the finite set `S` of generators actually
occurring, and a product of `|S| + 1` such monomials must repeat a generator, hence vanish. -/
theorem isNilpotent_of_ε159_eq_zero {x : R_159} (hx : ε159 x = 0) : IsNilpotent x := by
  classical
  set r := basis159.repr x with hr
  set S : Finset ℕ := r.support.sup id with hS
  have hempty : r ∅ = 0 := by rw [hr, ← ε159_eq_repr, hx]
  have hxW : x ∈ W159 S 1 := by
    rw [← basis159_sum_repr x]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨s, ?_, ?_, rfl⟩
    · exact Finset.le_sup (f := id) hs
    · rcases Finset.eq_empty_or_nonempty s with rfl | hne
      · exact absurd (Finsupp.mem_support_iff.mp hs) (by simpa [← hr] using hempty)
      · exact Finset.card_pos.mpr hne
  exact ⟨S.card + 1, by
    have := pow_mem_W159 hxW (S.card + 1)
    rwa [W159_eq_bot (by omega), Submodule.mem_bot] at this⟩

/-! ### Locality -/

theorem isUnit_of_ε159_ne_zero {x : R_159} (hx : ε159 x ≠ 0) : IsUnit x := by
  set c : ℚ := ε159 x with hc
  have hn : IsNilpotent (x - algebraMap ℚ R_159 c) := by
    refine isNilpotent_of_ε159_eq_zero ?_
    rw [map_sub, ← hc]
    have : ε159 (algebraMap ℚ R_159 c) = c := by
      simp 
    rw [this, sub_self]
  have hu : IsUnit (algebraMap ℚ R_159 c) :=
    (Ne.isUnit hx).map (algebraMap ℚ R_159)
  have hcomm : Commute (x - algebraMap ℚ R_159 c) (algebraMap ℚ R_159 c) :=
    (Algebra.commutes c _).symm
  have := hn.isUnit_add_left_of_commute hu hcomm
  simpa using this

instance R_159_isLocalRing : IsLocalRing R_159 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : ε159 a = 0
  · exact Or.inr (isUnit_of_ε159_ne_zero (by simp [h]))
  · exact Or.inl (isUnit_of_ε159_ne_zero h)

/-- `J(⋀ V) = ker ε`: the Jacobson radical is exactly the augmentation ideal. -/
theorem mem_jacobson_R_159_iff {x : R_159} : x ∈ Ring.jacobson R_159 ↔ ε159 x = 0 := by
  constructor
  · intro hx
    by_contra hc
    obtain ⟨u, hu⟩ := isUnit_of_ε159_ne_zero hc
    have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx)
      (-(↑u⁻¹ : R_159))
    have hz : (1 : R_159) + -(↑u⁻¹ : R_159) * x = 0 := by
      rw [neg_mul, ← hu, u.inv_mul]; simp
    rw [hz] at h1
    exact zero_ne_one (isUnit_zero_iff.mp h1)
  · intro hx
    refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_
    exact isUnit_of_ε159_ne_zero (by simp [map_add, map_mul, hx])

/-! ### Conjugation by a monomial (`P_11`) -/

/-- `E s * r * E s = 0` for every `r`, as soon as `s ≠ ∅`: the two copies of `E s` overlap. -/
theorem E159_conj_eq_zero {s : Finset ℕ} (hs : s.Nonempty) (r : R_159) :
    E159 s * r * E159 s = 0 := by
  classical
  have hbasis : ∀ t : Finset ℕ, E159 s * E159 t * E159 s = 0 := by
    intro t
    by_cases hd : Disjoint s t
    · obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
      rw [hcm, smul_mul_assoc, E159_mul_of_not_disjoint (by
        simp only [Finset.disjoint_left, not_forall]
        obtain ⟨i, hi⟩ := hs
        exact ⟨i, by simp [hi], by simp [hi]⟩), smul_zero]
    · rw [E159_mul_of_not_disjoint hd, zero_mul]
  rw [← basis159_sum_repr r, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hbasis t, smul_zero]

/-! ### Every nonzero element has a monomial multiple (`P_105`) -/

/-- **Key normal-form computation.**  For `a ≠ 0`, choose `s₁` minimal *by inclusion* in the
support of `a` and let `T` be the union of the whole support.  Then `E (T \ s₁) * a` is a nonzero
scalar multiple of `E T`: a surviving term needs `s ∩ (T \ s₁) = ∅`, i.e. `s ⊆ s₁`, and
minimality forces `s = s₁`. -/
theorem exists_mul_eq_E159 {a : R_159} (ha : a ≠ 0) :
    ∃ (r : R_159) (W : Finset ℕ), r * a = E159 W := by
  classical
  set f := basis159.repr a with hf
  have hne : f.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    exact ha (by simpa [hf] using congrArg basis159.repr.symm (Finsupp.support_eq_empty.mp h))
  -- a support element minimal for `⊆`
  obtain ⟨s₁, hs₁mem, hs₁min⟩ :=
    f.support.exists_minimal (α := Finset ℕ) hne
  set T : Finset ℕ := f.support.sup id with hT
  have hsub : ∀ s ∈ f.support, s ⊆ T := fun s hs => Finset.le_sup (f := id) hs
  have hs₁T : s₁ ⊆ T := hsub _ hs₁mem
  set u : Finset ℕ := T \ s₁ with hu
  have hdisj : Disjoint u s₁ := Finset.sdiff_disjoint
  -- compute `E u * a`
  have hexp : E159 u * a = f s₁ • (E159 u * E159 s₁) := by
    conv_lhs => rw [← basis159_sum_repr a]
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single s₁]
    · simp [← hf]
    · intro s hs hne'
      have hnd : ¬ Disjoint u s := by
        intro hd
        have hss₁ : s ⊆ s₁ := by
          intro i hi
          by_contra hni
          have hiu : i ∈ u := by
            rw [hu, Finset.mem_sdiff]
            exact ⟨hsub s hs hi, hni⟩
          exact Finset.disjoint_left.mp hd hiu hi
        exact hne' (le_antisymm hss₁ (hs₁min hs hss₁))
      simp [E159_mul_of_not_disjoint hnd]
    · intro h; exact absurd hs₁mem h
  obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint hdisj
  have hfs₁ : f s₁ ≠ 0 := Finsupp.mem_support_iff.mp hs₁mem
  refine ⟨(f s₁ * c)⁻¹ • E159 u, u ∪ s₁, ?_⟩
  rw [smul_mul_assoc, hexp, hcm, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hfs₁ hc), one_smul]

/-! ### The generators, and long nonzero products (`P_89`, `P_97`) -/

/-- The `i`-th generator `eᵢ = ι(δᵢ)` of `⋀(V)`. -/
noncomputable def g159 (i : ℕ) : R_159 := ExteriorAlgebra.ι ℚ (b159 i)

theorem g159_eq_E159 (i : ℕ) : g159 i = E159 {i} := (E159_singleton i).symm

theorem ε159_g159 (i : ℕ) : ε159 (g159 i) = 0 := by simp [g159]

theorem g159_mem_jacobson (i : ℕ) : g159 i ∈ Ring.jacobson R_159 :=
  mem_jacobson_R_159_iff.mpr (ε159_g159 i)

/-- `g₀ g₁ ⋯ g_{n}` is a nonzero multiple of `E {0,…,n}`; in particular it is never `0`. -/
theorem g159_range_prod {n : ℕ} :
    ∃ c : ℚ, c ≠ 0 ∧ ((List.range n).map g159).prod = c • E159 (Finset.range n) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp [E159_empty]⟩
  | succ m ih =>
      obtain ⟨c, hc, hcm⟩ := ih
      have hd : Disjoint (Finset.range m) ({m} : Finset ℕ) := by
        simp [Finset.disjoint_singleton_right]
      obtain ⟨d, hd', hdm⟩ := E159_mul_of_disjoint hd
      have hun : Finset.range m ∪ ({m} : Finset ℕ) = Finset.range (m + 1) := by
        ext j; simp [Finset.mem_range]; omega
      rw [hun] at hdm
      refine ⟨c * d, mul_ne_zero hc hd', ?_⟩
      rw [List.range_succ, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hcm, g159_eq_E159, smul_mul_assoc, hdm, smul_smul]

theorem g159_range_prod_ne_zero (n : ℕ) : ((List.range n).map g159).prod ≠ 0 := by
  obtain ⟨c, hc, hcm⟩ := g159_range_prod (n := n)
  rw [hcm]
  simpa [hc] using E159_ne_zero (Finset.range n)

/-- The `List.ofFn` form of the same product, which is how `P_97` phrases it. -/
theorem g159_ofFn_eq_range (n : ℕ) :
    List.ofFn (fun i : Fin n => g159 i) = (List.range n).map g159 := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem g159_ofFn_prod_ne_zero (n : ℕ) : (List.ofFn (fun i : Fin n => g159 i)).prod ≠ 0 := by
  rw [g159_ofFn_eq_range]; exact g159_range_prod_ne_zero n

/-! ### The anti-automorphism -/

/-- `⋀(V)` is anti-automorphic (`PROP_000162`): Mathlib's `CliffordAlgebra.reverseOpEquiv`,
word reversal, is an algebra isomorphism onto the opposite algebra.  This collapses `.left` and
`.right` for every `RingProperty` (`RingProperty.left_iff_right_of_antiAutomorphic`). -/
theorem R_159_antiAutomorphic : P_162 R_159 :=
  ⟨(CliffordAlgebra.reverseOpEquiv (Q := (0 : QuadraticForm ℚ V_159))).toRingEquiv⟩

end DartLean
