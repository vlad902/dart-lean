module

public import DartLean.Slop.Dimension.OsofskyNiceSet
public import DartLean.Slop.Dimension.AuslanderFiltration

@[expose] public section

/-! # Osofsky's Theorem A, lower half: a nice family of size `ℵ_n` generates an ideal of `pd ≥ n`

B. L. Osofsky, *Homological dimension and cardinality*, Trans. Amer. Math. Soc. **151** (1970)
641–649, Theorem A (p. 644): if `e : J → R` is a nice family of idempotents (`IsNiceFamily`) and
`ℵ_ n ≤ #J`, the left ideal `I = Σ R e i` has projective dimension `≥ n`, so
`gl.dim R ≥ n + 1` (`IsNiceFamily.natCast_add_one_le_globalDimension`), and `gl.dim R = ⊤` when
`ℵ_ω ≤ #J`; `IsNiceFamily.alephIndexENat_add_one_le_globalDimension` packages both.  The family is
symmetric, so the same holds for `Rᵐᵒᵖ` (right ideals).  No commutativity of `R` is needed.

## The proof

We work in a commutative frame (`IsNiceFamily.exists_frame`): idempotents `e i` of a commutative
ring `A`, mapped to `R` by `φ`.  For a weight idempotent `w ∈ A` and `S ⊆ J`, the *Čech complex*
(Osofsky's `𝔓(𝔄)`, built from Pierce's resolution) has in degree `k` the chains
`Chn w k S = ⊕_{σ ⊆ S, |σ| = k} R φ(w e_σ)` (`e_σ = ∏_{i ∈ σ} e i`) and the simplicial
differential `d` with the usual signs.  Its homotopies `h_i` (cone with apex `i`) satisfy
`d h_i + h_i d = (· φ(e i))` (`d_hom_add_hom_d`), whence exactness in degrees `≥ 1`
(`exists_d_eq`), and `Mn w 1 S = d (Chn w 1 S) ≅ Σ_{i ∈ S} R φ(w e i)`.  So
`pd I < k ↔ Mn 1 k univ` is projective.

Instead of Osofsky's Prop. 2 (Kaplansky's decomposition) and her ordinal bookkeeping we use a
closure argument on arbitrary index sets:

* (**summand**) if `Mn w k S` is projective, choose a section `s` of `d`; every `T ⊆ S` closed under
  "add the indices used by `s (d gen_σ)`, `σ ⊆ T`" has `Mn w k T` a retract of `Mn w k S`
  (`exists_retraction`), and closures of sets of size `κ ≥ ℵ₀` have size `≤ κ`;
* (**tilt**) for such a closed `T` and `τ ∈ S \ T`, `Mn (w e τ) (k - 1) T` is a retract of
  `Mn w k S` (`projective_tilt`): the cone `h_τ` lifts it, and `d ∘ (· e τ) ∘ restrict_T` retracts;
* (**base**) `Mn w 1 S` is not projective if `S` is uncountable (`not_projective_base`): this is
  Osofsky's argument with `ū = w e_τ e_j ∏_{f ∈ F} (1 - e f)`.

Induction on `k` then gives: `Mn w k S` projective ⟹ `#S < ℵ_ k` (`mk_lt_aleph_of_projective`).
-/

universe u v

open CategoryTheory Cardinal

namespace DartLean

open AuslanderChain

namespace OsofskyCech

variable {R : Type u} [Ring R]

/-- `Finsupp`'s additive group, stated for `α →₀ R` directly: otherwise matching
`Finsupp.instAddCommGroup` against `AddCommGroup (α →₀ R)` needs a nested synthesis of
`AddCommGroup R` that the default `maxSynthPendingDepth` does not allow. -/
noncomputable local instance {α : Type*} : AddCommGroup (α →₀ R) := Finsupp.instAddCommGroup

/-! ### Chains -/

section Chains

variable (R) (J : Type u)

/-- Chains: finitely supported functions on `Finset J`. -/
abbrev Cc : Type u := Finset J →₀ R

variable {R J}

/-- The chain `x` at the simplex `σ`. -/
noncomputable def sg (σ : Finset J) (x : R) : Cc R J := Finsupp.single σ x

theorem sg_apply [DecidableEq J] (σ τ : Finset J) (x : R) :
    sg σ x τ = if σ = τ then x else 0 := by
  rw [sg, Finsupp.single_apply]
  by_cases h : σ = τ
  · simp [h]
  · have h' : ¬ τ = σ := fun hh => h hh.symm
    simp [h, h']

@[simp] theorem sg_apply_self (σ : Finset J) (x : R) : sg σ x σ = x := by
  classical
  simp [sg_apply]

theorem sg_zero (σ : Finset J) : sg σ (0 : R) = 0 := Finsupp.single_zero σ

theorem sg_add (σ : Finset J) (x y : R) : sg σ (x + y) = sg σ x + sg σ y :=
  Finsupp.single_add σ x y

theorem smul_sg (r : R) (σ : Finset J) (x : R) : r • sg σ x = sg σ (r * x) :=
  Finsupp.smul_single r σ x

theorem zsmul_sg (n : ℤ) (σ : Finset J) (x : R) : n • sg σ x = sg σ (n • x) :=
  Finsupp.smul_single n σ x

theorem add_apply (c c' : Cc R J) (σ : Finset J) : (c + c') σ = c σ + c' σ :=
  _root_.add_apply c c' σ

theorem sub_apply (c c' : Cc R J) (σ : Finset J) : (c - c') σ = c σ - c' σ :=
  _root_.sub_apply c c' σ

theorem smul_apply (r : R) (c : Cc R J) (σ : Finset J) : (r • c) σ = r * c σ := by
  rw [_root_.smul_apply c r σ, smul_eq_mul]

theorem zero_apply (σ : Finset J) : (0 : Cc R J) σ = 0 := rfl

theorem cc_ext {c c' : Cc R J} (h : ∀ σ, c σ = c' σ) : c = c' := Finsupp.ext h

/-- The support of a chain. -/
noncomputable def supp (c : Cc R J) : Finset (Finset J) := Finsupp.support c

theorem mem_supp {c : Cc R J} {σ : Finset J} : σ ∈ supp c ↔ c σ ≠ 0 :=
  Finsupp.mem_support_iff

theorem eq_sum_sg (c : Cc R J) : c = ∑ σ ∈ supp c, sg σ (c σ) :=
  (Finsupp.sum_single c).symm

/-- The indices used by a chain. -/
noncomputable def idx [DecidableEq J] (c : Cc R J) : Finset J := (supp c).biUnion id

theorem subset_idx [DecidableEq J] {c : Cc R J} {σ : Finset J} (h : c σ ≠ 0) : σ ⊆ idx c :=
  Finset.subset_biUnion_of_mem id (mem_supp.mpr h)

/-- The linear map sending `sg σ x` to `x • v σ`. -/
noncomputable def lc (v : Finset J → Cc R J) : Cc R J →ₗ[R] Cc R J :=
  (Finsupp.linearCombination R v : (Finset J →₀ R) →ₗ[R] Cc R J)

theorem lc_sg (v : Finset J → Cc R J) (σ : Finset J) (x : R) : lc v (sg σ x) = x • v σ :=
  Finsupp.linearCombination_single (M := Cc R J) R x σ

/-- Two linear maps out of the chains agreeing on every `sg σ x` are equal. -/
theorem lhom_ext {N : Type*} [AddCommGroup N] [Module R N] {f g : Cc R J →ₗ[R] N}
    (h : ∀ σ x, f (sg σ x) = g (sg σ x)) : f = g :=
  Finsupp.lhom_ext h

/-- The coordinatewise right multiplication `c σ ↦ c σ * f σ`. -/
noncomputable def diag (f : Finset J → R) : Cc R J →ₗ[R] Cc R J := lc fun σ ↦ sg σ (f σ)

theorem diag_sg (f : Finset J → R) (σ : Finset J) (x : R) : diag f (sg σ x) = sg σ (x * f σ) := by
  rw [diag, lc_sg, smul_sg]

theorem diag_apply (f : Finset J → R) (c : Cc R J) (σ : Finset J) : diag f c σ = c σ * f σ := by
  classical
  have h : ((FunLike.evalLinearMap R (Cc R J) σ : Cc R J →ₗ[R] R) ∘ₗ diag f) =
      LinearMap.mulRight R (f σ) ∘ₗ
        (FunLike.evalLinearMap R (Cc R J) σ : Cc R J →ₗ[R] R) := lhom_ext fun τ x ↦ by
    change diag f (sg τ x) σ = sg τ x σ * f σ
    rw [diag_sg, sg_apply, sg_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  exact LinearMap.congr_fun h c

/-- Right multiplication of every coordinate by `t`. -/
noncomputable abbrev rho (t : R) : Cc R J →ₗ[R] Cc R J := diag fun _ ↦ t

/-- Restriction of a chain to the simplices contained in `T`. -/
noncomputable def res (T : Set J) : Cc R J →ₗ[R] Cc R J :=
  open Classical in diag fun σ ↦ if (σ : Set J) ⊆ T then 1 else 0

open Classical in
theorem res_apply (T : Set J) (c : Cc R J) (σ : Finset J) :
    res T c σ = if (σ : Set J) ⊆ T then c σ else 0 := by
  classical
  rw [res, diag_apply]
  split_ifs <;> simp

open Classical in
theorem res_eq_self [DecidableEq J] {T : Set J} {c : Cc R J} (h : (idx c : Set J) ⊆ T) :
    res T c = c := by
  refine cc_ext fun σ ↦ ?_
  rw [res_apply]
  split_ifs with hσ
  · rfl
  · by_contra hne
    exact hσ ((Finset.coe_subset.mpr (subset_idx (Ne.symm hne))).trans h)

end Chains

/-! ### Signs -/

section Signs

variable {J : Type u} [LinearOrder J]

/-- The position of `a` in `σ`: the number of elements of `σ` below `a`. -/
def pos (σ : Finset J) (a : J) : ℕ := (σ.filter (· < a)).card

/-- The sign `(-1) ^ pos σ a`. -/
def sgn (σ : Finset J) (a : J) : ℤ := (-1) ^ pos σ a

theorem sgn_mul_self (σ : Finset J) (a : J) : sgn σ a * sgn σ a = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

theorem pos_erase_self (σ : Finset J) (a : J) : pos (σ.erase a) a = pos σ a := by
  unfold pos
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

theorem pos_insert_self (σ : Finset J) (a : J) : pos (insert a σ) a = pos σ a := by
  unfold pos
  simp only [Finset.filter_insert, lt_irrefl, ↓reduceIte]

theorem sgn_erase_self (σ : Finset J) (a : J) : sgn (σ.erase a) a = sgn σ a := by
  rw [sgn, sgn, pos_erase_self]

theorem sgn_insert_self (σ : Finset J) (a : J) : sgn (insert a σ) a = sgn σ a := by
  rw [sgn, sgn, pos_insert_self]

/-- Removing `a ∈ σ` shifts the position of `b` iff `a < b`. -/
theorem sgn_erase {σ : Finset J} {a b : J} (ha : a ∈ σ) :
    sgn σ b = (if a < b then -1 else 1) * sgn (σ.erase a) b := by
  unfold sgn pos
  rw [Finset.filter_erase]
  split_ifs with hab
  · have hmem : a ∈ σ.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [Finset.card_erase_of_mem hmem]
    have hpos : 0 < (σ.filter (· < b)).card := Finset.card_pos.mpr ⟨a, hmem⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hm]; simp [pow_succ]
  · rw [Finset.erase_eq_of_notMem (by simp [hab]), one_mul]

/-- Inserting `i ∉ σ` shifts the position of `a` iff `i < a`. -/
theorem sgn_insert {σ : Finset J} {i a : J} (hi : i ∉ σ) :
    sgn (insert i σ) a = (if i < a then -1 else 1) * sgn σ a := by
  unfold sgn pos
  rw [Finset.filter_insert]
  split_ifs with hia
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · rw [one_mul]

theorem ite_lt_swap {a b : J} (hab : a ≠ b) :
    ((if b < a then -1 else 1) : ℤ) = -(if a < b then -1 else 1) := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

/-- An antisymmetric double sum over the ordered pairs of distinct elements vanishes. -/
theorem sum_sum_erase_eq_zero {M : Type*} [AddCommGroup M] (σ : Finset J) (F : J → J → M)
    (h : ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → F a b = -F b a) :
    ∑ a ∈ σ, ∑ b ∈ σ.erase a, F a b = 0 := by
  have hsplit : ∀ a ∈ σ, ∑ b ∈ σ.erase a, F a b =
      ∑ b ∈ σ, ((if a < b then F a b else 0) + (if b < a then F a b else 0)) := by
    intro a ha
    rw [← Finset.sum_erase_add σ _ ha]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb).symm with h' | h'
    · simp [h', not_lt.mpr h'.le]
    · simp [h', not_lt.mpr h'.le]
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b ↦ if b < a then F a b else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  split_ifs with hab
  · rw [h b hb a ha (ne_of_gt hab), add_neg_cancel]
  · simp

end Signs

/-! ### Products of the idempotents -/

section Ew

variable {J : Type u} {A : Type v} [CommRing A] (e : J → A)

/-- `e_σ = ∏_{i ∈ σ} e i`. -/
def ew (σ : Finset J) : A := ∏ i ∈ σ, e i

theorem isIdempotentElem_ew (he : ∀ i, IsIdempotentElem (e i)) (σ : Finset J) :
    IsIdempotentElem (ew e σ) := by
  classical
  induction σ using Finset.induction_on with
  | empty => exact IsIdempotentElem.one
  | insert a σ ha ih => rw [ew, Finset.prod_insert ha]; exact (he a).mul ih

theorem ew_insert [DecidableEq J] {i : J} {σ : Finset J} (hi : i ∉ σ) :
    ew e (insert i σ) = e i * ew e σ :=
  Finset.prod_insert hi

theorem ew_mul_of_subset (he : ∀ i, IsIdempotentElem (e i)) {σ τ : Finset J} (h : τ ⊆ σ) :
    ew e σ * ew e τ = ew e σ := by
  classical
  have := (isIdempotentElem_ew e he τ).eq
  unfold ew at this ⊢
  rw [← Finset.prod_sdiff h, mul_assoc, this]

theorem ew_mul_of_mem (he : ∀ i, IsIdempotentElem (e i)) {σ : Finset J} {i : J} (hi : i ∈ σ) :
    ew e σ * e i = ew e σ := by
  have := ew_mul_of_subset e he (Finset.singleton_subset_iff.mpr hi)
  simp only [ew, Finset.prod_singleton] at this ⊢
  exact this

end Ew

/-! ### The differential and the homotopies -/

section Complex

variable {J : Type u} [LinearOrder J]

/-- The boundary of the simplex `σ` (coefficient `1`). -/
noncomputable def bd (σ : Finset J) : Cc R J := ∑ a ∈ σ, sgn σ a • sg (σ.erase a) (1 : R)

/-- **The simplicial differential** `d (x σ) = Σ_{a ∈ σ} (-1)^{pos σ a} x (σ ∖ a)`. -/
noncomputable def d : Cc R J →ₗ[R] Cc R J := lc bd

theorem d_sg (σ : Finset J) (x : R) : d (sg σ x) = ∑ a ∈ σ, sgn σ a • sg (σ.erase a) x := by
  rw [d, lc_sg, bd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_comm, smul_sg, mul_one]

theorem d_d_sg (σ : Finset J) (x : R) : d (d (sg σ x)) = (0 : Cc R J) := by
  rw [d_sg, map_sum]
  simp_rw [map_zsmul, d_sg, Finset.smul_sum, smul_smul]
  refine sum_sum_erase_eq_zero σ (fun a b ↦ (sgn σ a * sgn (σ.erase a) b) •
    sg ((σ.erase a).erase b) x) fun a ha b hb hab ↦ ?_
  rw [Finset.erase_right_comm, ← neg_smul]
  congr 1
  rw [sgn_erase ha (b := b), sgn_erase hb (b := a)]
  have := ite_lt_swap hab
  linear_combination (sgn (σ.erase b) a * sgn (σ.erase a) b) * this

/-- **`d ∘ d = 0`.** -/
theorem d_d (c : Cc R J) : d (d c) = 0 := by
  have : (d ∘ₗ d : Cc R J →ₗ[R] Cc R J) = 0 := lhom_ext fun σ x ↦ d_d_sg σ x
  exact LinearMap.congr_fun this c

/-- `d` commutes with right multiplications. -/
theorem d_rho (t : R) (c : Cc R J) : d (rho t c) = rho t (d c) := by
  have : (d ∘ₗ rho t : Cc R J →ₗ[R] Cc R J) = rho t ∘ₗ d := lhom_ext fun σ x ↦ by
    simp only [LinearMap.comp_apply, diag_sg, d_sg, map_sum, map_zsmul]
  exact LinearMap.congr_fun this c

variable {A : Type v} [CommRing A] (φ : A →+* R) (e : J → A)

/-- **The cone with apex `i`**: `h_i (x σ) = ± (x e i) (σ ∪ {i})` for `i ∉ σ`, `0` for `i ∈ σ`. -/
noncomputable def hom (i : J) : Cc R J →ₗ[R] Cc R J :=
  lc fun σ ↦ if i ∈ σ then 0 else sgn σ i • sg (insert i σ) (φ (e i))

theorem hom_sg (i : J) (σ : Finset J) (x : R) :
    hom φ e i (sg σ x) = if i ∈ σ then 0 else sgn σ i • sg (insert i σ) (x * φ (e i)) := by
  rw [hom, lc_sg]
  split_ifs
  · rw [smul_zero]
  · rw [smul_comm, smul_sg]

/-- **The homotopy formula on a simplex**: `d h_i + h_i d = (· e i)` on `x σ` with
`x * e_σ = x`. -/
theorem d_hom_add_hom_d_sg (he : ∀ i, IsIdempotentElem (e i)) (i : J) (σ : Finset J) (x : R)
    (hx : x * φ (ew e σ) = x) :
    d (hom φ e i (sg σ x)) + hom φ e i (d (sg σ x)) = sg σ (x * φ (e i)) := by
  rw [hom_sg, d_sg, map_sum]
  simp_rw [map_zsmul, hom_sg]
  by_cases hi : i ∈ σ
  · have hxi : x * φ (e i) = x := by
      rw [← hx, mul_assoc, ← map_mul, ew_mul_of_mem e he hi]
    simp only [hi, ↓reduceIte, map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        Finset.insert_erase hi, smul_smul, sgn_erase_self, sgn_mul_self, one_smul]
    · intro a _ hai
      have : i ∈ σ.erase a := Finset.mem_erase.mpr ⟨fun h ↦ hai h.symm, hi⟩
      simp [this]
    · intro h; exact absurd hi h
  · simp only [hi, ↓reduceIte]
    rw [map_zsmul, d_sg, Finset.sum_insert hi, Finset.erase_insert hi, smul_add, smul_smul,
      sgn_insert_self, sgn_mul_self, one_smul, add_assoc]
    convert add_zero (sg σ (x * φ (e i)))
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hia : i ≠ a := fun h ↦ hi (h ▸ ha)
    have hnot : i ∉ σ.erase a := fun h ↦ hi (Finset.mem_of_mem_erase h)
    simp only [hnot, ↓reduceIte]
    rw [smul_smul, smul_smul, Finset.erase_insert_of_ne hia, ← add_smul]
    convert zero_smul ℤ (sg (insert i (σ.erase a)) (x * φ (e i)))
    rw [sgn_insert hi (a := a), sgn_erase ha (b := i)]
    have hswap := ite_lt_swap (a := i) (b := a) hia
    have hsq : ((if i < a then -1 else 1 : ℤ)) * (if i < a then -1 else 1) = 1 := by
      split_ifs <;> norm_num
    linear_combination (sgn (σ.erase a) i * (if i < a then -1 else 1) * sgn σ a) * hswap -
      (sgn (σ.erase a) i * sgn σ a) * hsq

/-- **The homotopy formula** `d h_i + h_i d = (· e i)` on chains with `c σ * e_σ = c σ`. -/
theorem d_hom_add_hom_d (he : ∀ i, IsIdempotentElem (e i)) (i : J) (c : Cc R J)
    (hc : ∀ σ, c σ * φ (ew e σ) = c σ) :
    d (hom φ e i c) + hom φ e i (d c) = rho (φ (e i)) c := by
  conv_lhs => rw [eq_sum_sg c]
  conv_rhs => rw [eq_sum_sg c]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [d_hom_add_hom_d_sg φ e he i σ _ (hc σ), diag_sg]

end Complex

/-! ### The chain modules `Chn w k S` -/

section Chn

variable {J : Type u} {A : Type v} [CommRing A] (φ : A →+* R) (e : J → A)

/-- **Chains of degree `k` with weight `w` supported in `S`**:
`⊕_{σ ⊆ S, |σ| = k} R φ(w e_σ)`. -/
def Chn (w : A) (k : ℕ) (S : Set J) : Submodule R (Cc R J) where
  carrier := {c | ∀ σ, c σ * φ (w * ew e σ) = c σ ∧ (c σ ≠ 0 → σ.card = k ∧ (σ : Set J) ⊆ S)}
  add_mem' {c c'} hc hc' σ := by
    refine ⟨by rw [add_apply, add_mul, (hc σ).1, (hc' σ).1], fun h ↦ ?_⟩
    rw [add_apply] at h
    by_cases h1 : c σ = 0
    · rw [h1, zero_add] at h; exact (hc' σ).2 h
    · exact (hc σ).2 h1
  zero_mem' σ := ⟨by rw [zero_apply, zero_mul], fun h ↦ absurd (zero_apply σ) h⟩
  smul_mem' r c hc σ := by
    refine ⟨by rw [smul_apply, mul_assoc, (hc σ).1], fun h ↦ (hc σ).2 fun h0 ↦ h ?_⟩
    rw [smul_apply, h0, mul_zero]

variable {φ e}

theorem mem_Chn {w : A} {k : ℕ} {S : Set J} {c : Cc R J} :
    c ∈ Chn φ e w k S ↔
      ∀ σ, c σ * φ (w * ew e σ) = c σ ∧ (c σ ≠ 0 → σ.card = k ∧ (σ : Set J) ⊆ S) := Iff.rfl

theorem sg_mem_Chn {w : A} {k : ℕ} {S : Set J} {σ : Finset J} {x : R} :
    sg σ x ∈ Chn φ e w k S ↔
      x * φ (w * ew e σ) = x ∧ (x ≠ 0 → σ.card = k ∧ (σ : Set J) ⊆ S) := by
  classical
  constructor
  · intro h; simpa using h σ
  · rintro ⟨h1, h2⟩ τ
    rw [sg_apply]
    split_ifs with h
    · subst h; exact ⟨h1, h2⟩
    · exact ⟨zero_mul _, fun h0 ↦ absurd rfl h0⟩

/-- A chain of `Chn w k S` is the sum of its coordinates, each again in `Chn w k S`. -/
theorem sg_coord_mem {w : A} {k : ℕ} {S : Set J} {c : Cc R J} (hc : c ∈ Chn φ e w k S)
    (σ : Finset J) : sg σ (c σ) ∈ Chn φ e w k S :=
  sg_mem_Chn.mpr (hc σ)

/-- **Induction over `Chn w k S`**: a linear map sends `Chn w k S` into a submodule `P` as soon as
it sends every simplex chain `sg σ x ∈ Chn w k S` into `P`. -/
theorem chn_induction {w : A} {k : ℕ} {S : Set J} {N : Type*} [AddCommGroup N] [Module R N]
    (f : Cc R J →ₗ[R] N) (P : Submodule R N)
    (h : ∀ σ x, sg σ x ∈ Chn φ e w k S → f (sg σ x) ∈ P) {c : Cc R J}
    (hc : c ∈ Chn φ e w k S) : f c ∈ P := by
  rw [eq_sum_sg c, map_sum]
  exact Submodule.sum_mem _ fun σ _ ↦ h σ _ (sg_coord_mem hc σ)

variable (φ e)

/-- `(w e_σ)(w e_τ) = w e_σ` for `τ ⊆ σ`. -/
theorem wt_mul {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    {σ τ : Finset J} (h : τ ⊆ σ) : (w * ew e σ) * (w * ew e τ) = w * ew e σ := by
  calc (w * ew e σ) * (w * ew e τ) = (w * w) * (ew e σ * ew e τ) := by ring
  _ = w * ew e σ := by rw [hw.eq, ew_mul_of_subset e he h]

theorem coord_mul_ew {w : A} {k : ℕ} {S : Set J} {c : Cc R J} (hc : c ∈ Chn φ e w k S)
    (he : ∀ i, IsIdempotentElem (e i)) (σ : Finset J) : c σ * φ (ew e σ) = c σ := by
  rw [← (hc σ).1, mul_assoc, ← map_mul,
    show w * ew e σ * ew e σ = w * ew e σ by rw [mul_assoc, (isIdempotentElem_ew e he σ).eq]]

theorem Chn_mono {w : A} {k : ℕ} {S S' : Set J} (h : S ⊆ S') : Chn φ e w k S ≤ Chn φ e w k S' :=
  fun _ hc σ ↦ ⟨(hc σ).1, fun h0 ↦ ⟨((hc σ).2 h0).1, ((hc σ).2 h0).2.trans h⟩⟩

theorem Chn_tilt_le {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    (τ : J) {k : ℕ} {S : Set J} : Chn φ e (w * e τ) k S ≤ Chn φ e w k S := by
  intro c hc σ
  refine ⟨?_, (hc σ).2⟩
  rw [← (hc σ).1, mul_assoc, ← map_mul]
  congr 2
  calc w * e τ * ew e σ * (w * ew e σ) = (w * w) * e τ * (ew e σ * ew e σ) := by ring
  _ = w * e τ * ew e σ := by rw [hw.eq, (isIdempotentElem_ew e he σ).eq]

/-- `d` lowers the degree. -/
theorem d_mem [LinearOrder J] {w : A} (hw : IsIdempotentElem w)
    (he : ∀ i, IsIdempotentElem (e i)) {k : ℕ}
    {S : Set J} {c : Cc R J} (hc : c ∈ Chn φ e w (k + 1) S) : d c ∈ Chn φ e w k S := by
  refine chn_induction d _ (fun σ x hx ↦ ?_) hc
  rw [d_sg]
  refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_of_tower_mem _ _ (sg_mem_Chn.mpr ⟨?_, ?_⟩)
  · obtain ⟨h1, -⟩ := sg_mem_Chn.mp hx
    rw [← h1, mul_assoc, ← map_mul, wt_mul e hw he (Finset.erase_subset a σ)]
  · intro hx0
    obtain ⟨hcard, hS⟩ := (sg_mem_Chn.mp hx).2 hx0
    exact ⟨by rw [Finset.card_erase_of_mem ha, hcard]; rfl,
      (Finset.coe_subset.mpr (Finset.erase_subset a σ)).trans hS⟩

/-- `h_i` raises the degree (for `i ∈ S`). -/
theorem hom_mem [LinearOrder J] {w : A} (he : ∀ i, IsIdempotentElem (e i)) {k : ℕ}
    {S : Set J} {i : J} (hi : i ∈ S) {c : Cc R J} (hc : c ∈ Chn φ e w k S) :
    hom φ e i c ∈ Chn φ e w (k + 1) S := by
  refine chn_induction (hom φ e i) _ (fun σ x hx ↦ ?_) hc
  rw [hom_sg]
  split_ifs with hiσ
  · exact Submodule.zero_mem _
  refine Submodule.smul_of_tower_mem _ _ (sg_mem_Chn.mpr ⟨?_, fun hx0 ↦ ?_⟩)
  · obtain ⟨h1, -⟩ := sg_mem_Chn.mp hx
    rw [ew_insert e hiσ]
    calc x * φ (e i) * φ (w * (e i * ew e σ)) = x * φ (w * ew e σ * (e i * e i)) := by
          rw [mul_assoc, ← map_mul]; congr 2; ring
    _ = x * φ (e i) := by rw [(he i).eq, map_mul, ← mul_assoc, h1]
  · have hx0' : x ≠ 0 := fun h ↦ hx0 (by rw [h, zero_mul])
    obtain ⟨hcard, hS⟩ := (sg_mem_Chn.mp hx).2 hx0'
    refine ⟨by rw [Finset.card_insert_of_notMem hiσ, hcard], ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset hi hS

/-- Right multiplication by `e τ` tilts the weight. -/
theorem rho_mem_tilt {w : A} (he : ∀ i, IsIdempotentElem (e i)) {k : ℕ}
    {S : Set J} (τ : J) {c : Cc R J} (hc : c ∈ Chn φ e w k S) :
    rho (φ (e τ)) c ∈ Chn φ e (w * e τ) k S := by
  intro σ
  rw [diag_apply]
  refine ⟨?_, fun h ↦ (hc σ).2 fun h0 ↦ h (by rw [h0, zero_mul])⟩
  calc c σ * φ (e τ) * φ (w * e τ * ew e σ) = c σ * φ (w * ew e σ * (e τ * e τ)) := by
        rw [mul_assoc, ← map_mul]; congr 2; ring
  _ = c σ * φ (e τ) := by rw [(he τ).eq, map_mul, ← mul_assoc, (hc σ).1]

/-- Restriction to `T`. -/
theorem res_mem {w : A} {k : ℕ} {S : Set J} (T : Set J) {c : Cc R J} (hc : c ∈ Chn φ e w k S) :
    res T c ∈ Chn φ e w k T := by
  classical
  intro σ
  rw [res_apply]
  split_ifs with h
  · exact ⟨(hc σ).1, fun h0 ↦ ⟨((hc σ).2 h0).1, h⟩⟩
  · exact ⟨zero_mul _, fun h0 ↦ absurd rfl h0⟩

theorem idx_subset [DecidableEq J] {w : A} {k : ℕ} {S : Set J} {c : Cc R J}
    (hc : c ∈ Chn φ e w k S) :
    (idx c : Set J) ⊆ S := by
  intro j hj
  obtain ⟨σ, hσ, hjσ⟩ := Finset.mem_biUnion.mp hj
  exact ((hc σ).2 (mem_supp.mp hσ)).2 hjσ

theorem res_of_mem {w : A} {k : ℕ} {T : Set J} {c : Cc R J} (hc : c ∈ Chn φ e w k T) :
    res T c = c := by
  classical
  exact res_eq_self (idx_subset φ e hc)

/-- **Exactness** of the Čech complex in degrees `≥ 1`. -/
theorem exists_d_eq [LinearOrder J] {w : A} (hw : IsIdempotentElem w)
    (he : ∀ i, IsIdempotentElem (e i))
    {k : ℕ} (hk : 1 ≤ k) {S : Set J} {c : Cc R J} (hc : c ∈ Chn φ e w k S) (hdc : d c = 0) :
    ∃ b ∈ Chn φ e w (k + 1) S, d b = c := by
  induction hn : (idx c).card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hc0 : c = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hc0]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, c σ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (cc_ext fun σ ↦ h σ)
  obtain ⟨hcard, hS⟩ := (hc σ).2 hσ
  obtain ⟨i, hi⟩ : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hiS : i ∈ S := hS hi
  set b₁ := hom φ e i c
  have hb₁ : b₁ ∈ Chn φ e w (k + 1) S := hom_mem φ e he hiS hc
  have hdb₁ : d b₁ = rho (φ (e i)) c := by
    rw [← d_hom_add_hom_d φ e he i c (coord_mul_ew φ e hc he), hdc, map_zero, add_zero]
  set c₂ := c - d b₁
  have hc₂ : c₂ ∈ Chn φ e w k S := Submodule.sub_mem _ hc (d_mem φ e hw he hb₁)
  have hdc₂ : d c₂ = 0 := by rw [map_sub, hdc, d_d, sub_zero]
  have hidx : idx c₂ ⊆ (idx c).erase i := by
    refine Finset.biUnion_subset.mpr fun τ hτ ↦ ?_
    have hτ' : c₂ τ ≠ 0 := mem_supp.mp hτ
    have hcτ : c τ ≠ 0 := by
      intro h0
      apply hτ'
      rw [sub_apply, hdb₁, diag_apply, h0, zero_mul, sub_zero]
    have hiτ : i ∉ τ := by
      intro hiτ
      apply hτ'
      rw [sub_apply, hdb₁, diag_apply]
      conv_lhs => rw [← coord_mul_ew φ e hc he τ]
      rw [mul_assoc, ← map_mul, ew_mul_of_mem e he hiτ, sub_self]
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ hiτ (h ▸ hj), subset_idx hcτ hj⟩
  have hlt : (idx c₂).card < n := by
    rw [← hn]
    exact (Finset.card_le_card hidx).trans_lt
      (Finset.card_erase_lt_of_mem (subset_idx hσ hi))
  obtain ⟨b₂, hb₂, hdb₂⟩ := ih _ hlt hc₂ hdc₂ rfl
  exact ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, by
    rw [map_add, hdb₂]; exact add_sub_cancel _ _⟩

end Chn

/-! ### The modules `Mn w k S = d (Chn w k S)` and projective dimension -/

section Mn

variable {J : Type u} [LinearOrder J] {A : Type v} [CommRing A] (φ : A →+* R) (e : J → A)

/-- `Mn w k S = d (Chn w k S)`, the `(k - 1)`-st syzygy of `Mn w 1 S ≅ Σ_{i ∈ S} R φ(w e i)`. -/
noncomputable def Mn (w : A) (k : ℕ) (S : Set J) : Submodule R (Cc R J) := (Chn φ e w k S).map d

theorem d_mem_Mn {w : A} {k : ℕ} {S : Set J} {c : Cc R J} (hc : c ∈ Chn φ e w k S) :
    d c ∈ Mn φ e w k S :=
  Submodule.mem_map_of_mem hc

theorem Mn_le {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i)) {k : ℕ}
    {S : Set J} : Mn φ e w (k + 1) S ≤ Chn φ e w k S := by
  rintro _ ⟨c, hc, rfl⟩
  exact d_mem φ e hw he hc

theorem Mn_mono {w : A} {k : ℕ} {S S' : Set J} (h : S ⊆ S') : Mn φ e w k S ≤ Mn φ e w k S' :=
  Submodule.map_mono (Chn_mono φ e h)

/-- `d : Chn w k S → Mn w k S`. -/
noncomputable abbrev dk (w : A) (k : ℕ) (S : Set J) : Chn φ e w k S →ₗ[R] Mn φ e w k S :=
  d.submoduleMap _

theorem dk_surjective (w : A) (k : ℕ) (S : Set J) : Function.Surjective (dk φ e w k S) :=
  d.submoduleMap_surjective _

omit [LinearOrder J] in
theorem isIdempotentElem_wt {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    (σ : Finset J) : IsIdempotentElem (w * ew e σ) :=
  hw.mul (isIdempotentElem_ew e he σ)

omit [LinearOrder J] in
/-- `Chn w k S` is projective: a direct sum of the summands `R φ(w e_σ)` of `R`. -/
theorem projective_Chn {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    (k : ℕ) (S : Set J) : Module.Projective R (Chn φ e w k S) := by
  classical
  let f : Finset J → R := fun σ ↦ if σ.card = k ∧ (σ : Set J) ⊆ S then φ (w * ew e σ) else 0
  have hP : ∀ c : Cc R J, diag f c ∈ Chn φ e w k S := by
    intro c σ
    rw [diag_apply]
    by_cases h : σ.card = k ∧ (σ : Set J) ⊆ S
    · have hf : f σ = φ (w * ew e σ) := by simp [f, h]
      rw [hf]
      exact ⟨by rw [mul_assoc, ← map_mul, (isIdempotentElem_wt e hw he σ).eq], fun _ ↦ h⟩
    · have hf : f σ = 0 := by simp [f, h]
      rw [hf]
      simp
  refine Module.Projective.of_split (Chn φ e w k S).subtype ((diag f).codRestrict _ hP) ?_
  refine LinearMap.ext fun c ↦ Subtype.ext (cc_ext fun σ ↦ ?_)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply,
    LinearMap.id_apply]
  rw [diag_apply]
  by_cases h : σ.card = k ∧ (σ : Set J) ⊆ S
  · have hf : f σ = φ (w * ew e σ) := by simp [f, h]
    rw [hf]; exact (c.property σ).1
  · have hf : f σ = 0 := by simp [f, h]
    rw [hf, mul_zero]
    by_contra h0
    exact h ((c.property σ).2 (Ne.symm h0))

/-- `0 → Mn w (k+1) S → Chn w k S → Mn w k S → 0` is exact for `k ≥ 1`. -/
theorem exact_inclusion_dk {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    {k : ℕ} (hk : 1 ≤ k) (S : Set J) :
    Function.Exact (Submodule.inclusion (Mn_le φ e hw he (k := k) (S := S))) (dk φ e w k S) := by
  intro c
  constructor
  · intro h
    have hdc : d (c : Cc R J) = 0 := congrArg Subtype.val h
    obtain ⟨b, hb, hdb⟩ := exists_d_eq φ e hw he hk c.property hdc
    exact ⟨⟨c, ⟨b, hb, hdb⟩⟩, rfl⟩
  · rintro ⟨⟨_, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact Subtype.ext (d_d b)

/-- `pd (Mn w k S) < m + 1` ⟹ `Mn w (k + m) S` is projective. -/
theorem projective_Mn_of_pd {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    (S : Set J) (m : ℕ) : ∀ k, 1 ≤ k →
      HasProjectiveDimensionLT (ModuleCat.of R (Mn φ e w k S)) (m + 1) →
      Module.Projective R (Mn φ e w (k + m) S) := by
  induction m with
  | zero => intro k _ h; exact ProjChangeOfRings.projective_of_pd_one h
  | succ m ih =>
    intro k hk h
    have := projective_Chn φ e hw he k S
    have h' := ProjChangeOfRings.pd_X₁ _ _ (Submodule.inclusion_injective _)
      (exact_inclusion_dk φ e hw he hk S) (dk_surjective φ e w k S) (m + 1)
      (ProjChangeOfRings.pd_of_projective _ m) h
    have := ih (k + 1) (by omega) h'
    rwa [show k + 1 + m = k + (m + 1) by omega] at this

/-- `Mn w (k + m) S` projective ⟹ `pd (Mn w k S) < m + 1`. -/
theorem pd_of_projective_Mn {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    (S : Set J) (m : ℕ) : ∀ k, 1 ≤ k → Module.Projective R (Mn φ e w (k + m) S) →
      HasProjectiveDimensionLT (ModuleCat.of R (Mn φ e w k S)) (m + 1) := by
  induction m with
  | zero => intro k _ h; exact ProjChangeOfRings.pd_of_projective _ 0
  | succ m ih =>
    intro k hk h
    have := projective_Chn φ e hw he k S
    have h' := ih (k + 1) (by omega) (by rwa [show k + 1 + m = k + (m + 1) by omega])
    exact ProjChangeOfRings.pd_X₃ _ _ (Submodule.inclusion_injective _)
      (exact_inclusion_dk φ e hw he hk S) (dk_surjective φ e w k S) (m + 1) h'
      (ProjChangeOfRings.pd_of_projective _ (m + 1))

end Mn

/-! ### Retractions onto closed index sets -/

section Retract

variable {J : Type u} [LinearOrder J] {A : Type v} [CommRing A] (φ : A →+* R) (e : J → A)

/-- The generator `φ(w e_σ) σ`. -/
noncomputable def gen (w : A) (σ : Finset J) : Cc R J := sg σ (φ (w * ew e σ))

omit [LinearOrder J] in
theorem sg_eq_smul_gen {w : A} {σ : Finset J} {x : R} (hx : x * φ (w * ew e σ) = x) :
    sg σ x = x • gen φ e w σ := by
  rw [gen, smul_sg, hx]

/-- **The closure operation of a section** `s` of `d : Chn w k S → Mn w k S`: a finite `σ` adds
the indices used by `s (d gen_σ)`. -/
noncomputable def clo {w : A} {k : ℕ} {S : Set J}
    (s : Mn φ e w k S →ₗ[R] Chn φ e w k S) (σ : Finset J) : Set J :=
  open Classical in
  if h : gen φ e w σ ∈ Chn φ e w k S then (idx (s ⟨d (gen φ e w σ), d_mem_Mn φ e h⟩ : Cc R J))
  else ∅

theorem clo_countable {w : A} {k : ℕ} {S : Set J} (s : Mn φ e w k S →ₗ[R] Chn φ e w k S)
    (σ : Finset J) : (clo φ e s σ).Countable := by
  unfold clo
  split_ifs
  · exact (Finset.finite_toSet _).countable
  · exact Set.countable_empty

theorem isCClosed_clo {w : A} {k : ℕ} {S : Set J} (s : Mn φ e w k S →ₗ[R] Chn φ e w k S) :
    IsCClosed (clo φ e s) S := by
  intro σ _
  unfold clo
  split_ifs
  · exact idx_subset φ e (s _).property
  · exact Set.empty_subset _

omit [LinearOrder J] in
/-- **Induction over `Chn w k T`** for a linear map defined on `Chn w k T`. -/
theorem chn_induction_sub {w : A} {k : ℕ} {T : Set J} {N : Type*} [AddCommGroup N] [Module R N]
    (f : Chn φ e w k T →ₗ[R] N) (P : Submodule R N)
    (h : ∀ σ x (hx : sg σ x ∈ Chn φ e w k T), f ⟨sg σ x, hx⟩ ∈ P) (c : Chn φ e w k T) :
    f c ∈ P := by
  obtain ⟨c, hc⟩ := c
  have hsum : (⟨c, hc⟩ : Chn φ e w k T) =
      ∑ σ ∈ supp c, (⟨sg σ (c σ), sg_coord_mem hc σ⟩ : Chn φ e w k T) :=
    Subtype.ext (by rw [Submodule.coe_sum]; exact eq_sum_sg c)
  rw [hsum, map_sum]
  exact Submodule.sum_mem _ fun σ _ ↦ h σ _ _

omit [LinearOrder J] in
theorem gen_mem {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i)) {k : ℕ}
    {T : Set J} {σ : Finset J} (hσ : σ.card = k) (hσT : (σ : Set J) ⊆ T) :
    gen φ e w σ ∈ Chn φ e w k T :=
  sg_mem_Chn.mpr ⟨by rw [← map_mul, (isIdempotentElem_wt e hw he σ).eq], fun _ ↦ ⟨hσ, hσT⟩⟩

/-- **The retraction onto a closed index set.**  If `s` is a section of `d : Chn w k S → Mn w k S`
and `T ⊆ S` is closed under `clo s`, then `y ↦ d (res_T (s y))` retracts `Mn w k S` onto
`Mn w k T`. -/
theorem exists_retraction {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    {k : ℕ} {S T : Set J} (hTS : T ⊆ S)
    (s : Mn φ e w k S →ₗ[R] Chn φ e w k S) (hs : dk φ e w k S ∘ₗ s = LinearMap.id)
    (hT : IsCClosed (clo φ e s) T) :
    ∃ r : Mn φ e w k S →ₗ[R] Mn φ e w k T,
      ∀ y : Mn φ e w k S, (y : Cc R J) ∈ Mn φ e w k T → (r y : Cc R J) = y := by
  classical
  have hds : ∀ y : Mn φ e w k S, d (s y : Cc R J) = y := fun y ↦
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let r₀ : Mn φ e w k S →ₗ[R] Cc R J := d ∘ₗ res T ∘ₗ (Chn φ e w k S).subtype ∘ₗ s
  have hr₀ : ∀ y, r₀ y ∈ Mn φ e w k T := fun y ↦ d_mem_Mn φ e (res_mem φ e T (s y).property)
  refine ⟨r₀.codRestrict _ hr₀, fun y hy ↦ ?_⟩
  change d (res T (s y : Cc R J)) = y
  obtain ⟨c, hc, hcy⟩ := hy
  -- `F c = s (d c)` is a linear map out of `Chn w k T`
  let F : Chn φ e w k T →ₗ[R] Cc R J := (Chn φ e w k S).subtype ∘ₗ s ∘ₗ
    Submodule.inclusion (Mn_mono φ e hTS) ∘ₗ dk φ e w k T
  have hF : F ⟨c, hc⟩ ∈ LinearMap.ker (res T - LinearMap.id) := by
    refine chn_induction_sub φ e F _ (fun σ x hx ↦ ?_) _
    by_cases hx0 : x = 0
    · subst hx0
      have : (⟨sg σ 0, hx⟩ : Chn φ e w k T) = 0 := Subtype.ext (sg_zero σ)
      rw [this, map_zero]
      exact Submodule.zero_mem _
    obtain ⟨hx1, hx2⟩ := sg_mem_Chn.mp hx
    obtain ⟨hcard, hσT⟩ := hx2 hx0
    have hgT := gen_mem φ e hw he hcard hσT
    have hgS : gen φ e w σ ∈ Chn φ e w k S := Chn_mono φ e hTS hgT
    have heq : (⟨sg σ x, hx⟩ : Chn φ e w k T) = x • ⟨gen φ e w σ, hgT⟩ :=
      Subtype.ext (sg_eq_smul_gen φ e hx1)
    rw [heq, map_smul, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      sub_eq_zero]
    congr 1
    refine res_eq_self ?_
    have hclo := hT σ hσT
    unfold clo at hclo
    simp only [hgS, ↓reduceDIte] at hclo
    exact hclo
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hF
  have hsy : (s y : Cc R J) = F ⟨c, hc⟩ := by
    change (s y : Cc R J) = (s (Submodule.inclusion (Mn_mono φ e hTS) (dk φ e w k T ⟨c, hc⟩)) :
      Cc R J)
    congr 2
    exact Subtype.ext hcy.symm
  rw [hsy, hF, ← hsy, hds]

end Retract

/-! ### The tilt -/

section Tilt

variable {J : Type u} [LinearOrder J] {A : Type v} [CommRing A] (φ : A →+* R) (e : J → A)

omit [LinearOrder J] in
open Classical in
theorem res_sg (T : Set J) (σ : Finset J) (x : R) :
    res T (sg σ x) = if (σ : Set J) ⊆ T then sg σ x else 0 := by
  classical
  rw [res, diag_sg]
  split_ifs <;> simp [mul_one, mul_zero, sg_zero]

/-- The cone with apex `τ ∉ T` is invisible to `res T`. -/
theorem res_hom_eq_zero {T : Set J} {τ : J} (hτ : τ ∉ T) (z : Cc R J) :
    res T (hom φ e τ z) = 0 := by
  have : (res T ∘ₗ hom φ e τ : Cc R J →ₗ[R] Cc R J) = 0 := lhom_ext fun σ x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hom_sg]
    split_ifs
    · exact map_zero _
    · have hn : ¬ ((insert τ σ : Finset J) : Set J) ⊆ T := fun h ↦
        hτ (h (Finset.mem_coe.mpr (Finset.mem_insert_self τ σ)))
      rw [map_zsmul, res_sg]
      simp only [hn, ↓reduceIte, smul_zero]
  exact LinearMap.congr_fun this z

omit [LinearOrder J] in
theorem rho_eq_self_of_mem_tilt {w : A} (he : ∀ i, IsIdempotentElem (e i)) {k : ℕ} {T : Set J}
    {τ : J} {c : Cc R J} (hc : c ∈ Chn φ e (w * e τ) k T) : rho (φ (e τ)) c = c := by
  refine cc_ext fun σ ↦ ?_
  rw [diag_apply]
  calc c σ * φ (e τ) = c σ * φ (w * e τ * ew e σ) * φ (e τ) := by rw [(hc σ).1]
  _ = c σ * φ (w * e τ * ew e σ * e τ) := by rw [mul_assoc, ← map_mul]
  _ = c σ * φ (w * e τ * ew e σ) := by
    congr 2
    calc w * e τ * ew e σ * e τ = w * ew e σ * (e τ * e τ) := by ring
    _ = w * e τ * ew e σ := by rw [(he τ).eq]; ring
  _ = c σ := (hc σ).1

/-- **A retract through a factorization**: if `p : X ↠ Y` factors as `g ∘ f` through a projective
`P` and `f` kills `ker p`, then `Y` is projective. -/
theorem projective_of_factor {X Y P : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup P] [Module R P] [Module.Projective R P] (p : X →ₗ[R] Y)
    (hp : Function.Surjective p) (f : X →ₗ[R] P) (g : P →ₗ[R] Y) (hgf : g ∘ₗ f = p)
    (hker : LinearMap.ker p ≤ LinearMap.ker f) : Module.Projective R Y := by
  let q := p.quotKerEquivOfSurjective hp
  let ι : Y →ₗ[R] P := (LinearMap.ker p).liftQ f hker ∘ₗ q.symm.toLinearMap
  refine Module.Projective.of_split ι g (LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hp y
  have : q.symm (p x) = Submodule.Quotient.mk x :=
    q.symm_apply_eq.mpr (by simp [q])
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ι, this, Submodule.liftQ_apply,
    LinearMap.id_apply]
  exact LinearMap.congr_fun hgf x

/-- **The tilt.**  Let `Mn w (k + 1) S` be projective with section `s`, `T ⊆ S` closed under
`clo s`, and `τ ∈ S \ T`.  Then `Mn (w e τ) k T` is projective (`k ≥ 1`). -/
theorem projective_tilt {w : A} (hw : IsIdempotentElem w) (he : ∀ i, IsIdempotentElem (e i))
    {k : ℕ} (hk : 1 ≤ k) {S T : Set J} (hTS : T ⊆ S) {τ : J} (hτS : τ ∈ S) (hτT : τ ∉ T)
    [Module.Projective R (Mn φ e w (k + 1) S)]
    (s : Mn φ e w (k + 1) S →ₗ[R] Chn φ e w (k + 1) S)
    (hs : dk φ e w (k + 1) S ∘ₗ s = LinearMap.id) (hT : IsCClosed (clo φ e s) T) :
    Module.Projective R (Mn φ e (w * e τ) k T) := by
  obtain ⟨r, hr⟩ := exists_retraction φ e hw he hTS s hs hT
  have hle : Chn φ e (w * e τ) k T ≤ Chn φ e w k S :=
    (Chn_tilt_le φ e hw he τ).trans (Chn_mono φ e hTS)
  -- `f₀ c = d (h_τ c)`
  have hf₀ : ∀ c : Chn φ e (w * e τ) k T,
      (d ∘ₗ hom φ e τ ∘ₗ (Chn φ e (w * e τ) k T).subtype) c ∈ Mn φ e w (k + 1) S :=
    fun c ↦ d_mem_Mn φ e (hom_mem φ e he hτS (hle c.property))
  let f₀ := (d ∘ₗ hom φ e τ ∘ₗ (Chn φ e (w * e τ) k T).subtype).codRestrict _ hf₀
  let f := f₀ - Submodule.inclusion (Mn_mono φ e hTS) ∘ₗ r ∘ₗ f₀
  -- `g y = d ((res_T y) e τ)`
  have hg : ∀ y : Mn φ e w (k + 1) S,
      (d ∘ₗ rho (φ (e τ)) ∘ₗ res T ∘ₗ (Mn φ e w (k + 1) S).subtype) y ∈ Mn φ e (w * e τ) k T :=
    fun y ↦ d_mem_Mn φ e (rho_mem_tilt φ e he τ
      (res_mem φ e T (Mn_le φ e hw he y.property)))
  let g := (d ∘ₗ rho (φ (e τ)) ∘ₗ res T ∘ₗ (Mn φ e w (k + 1) S).subtype).codRestrict _ hg
  -- `g` kills `Mn w (k + 1) T`
  have hgT : ∀ m : Mn φ e w (k + 1) T, g (Submodule.inclusion (Mn_mono φ e hTS) m) = 0 := by
    rintro ⟨_, b, hb, rfl⟩
    refine Subtype.ext ?_
    change d (rho (φ (e τ)) (res T (d b))) = 0
    rw [res_of_mem φ e (d_mem φ e hw he hb), d_rho, d_d, map_zero]
  -- the homotopy formula on `Chn (w e τ) k T`
  have hhom : ∀ c : Chn φ e (w * e τ) k T,
      d (hom φ e τ c) = (c : Cc R J) - hom φ e τ (d c) := by
    intro c
    have := d_hom_add_hom_d φ e he τ c (coord_mul_ew φ e (hle c.property) he)
    rw [rho_eq_self_of_mem_tilt φ e he c.property] at this
    exact eq_sub_of_add_eq this
  refine projective_of_factor (dk φ e (w * e τ) k T) (dk_surjective φ e _ k T) f g ?_ ?_
  · refine LinearMap.ext fun c ↦ Subtype.ext ?_
    simp only [f, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hgT, sub_zero]
    change d (rho (φ (e τ)) (res T (d (hom φ e τ c)))) = d c
    rw [hhom, map_sub, res_hom_eq_zero φ e hτT, sub_zero,
      res_of_mem φ e c.property, rho_eq_self_of_mem_tilt φ e he c.property]
  · intro c hc
    have hdc : d (c : Cc R J) = 0 := congrArg Subtype.val hc
    obtain ⟨b, hb, hdb⟩ := exists_d_eq φ e hw he hk
      (Chn_tilt_le φ e hw he τ c.property) hdc
    have hf₀c : (f₀ c : Cc R J) = c := by
      change d (hom φ e τ c) = c
      rw [hhom, hdc, map_zero, sub_zero]
    have hcT : (f₀ c : Cc R J) ∈ Mn φ e w (k + 1) T := hf₀c ▸ ⟨b, hb, hdb⟩
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub,
      Submodule.coe_inclusion, ZeroMemClass.coe_zero]
    rw [hr _ hcT, sub_self]

end Tilt

/-! ### Niceness relative to a weight, the base case and the induction -/

section Main

variable {J : Type u} {A : Type v} [CommRing A] (φ : A →+* R) (e : J → A)

/-- **Niceness relative to the weight `w` on `S`**: `φ (w ∏_U e ∏_V (1 - e)) ≠ 0` for disjoint
finite `U, V ⊆ S`. -/
def Nice (w : A) (S : Set J) : Prop :=
  ∀ U V : Finset J, (U : Set J) ⊆ S → (V : Set J) ⊆ S → Disjoint U V →
    φ (w * (∏ i ∈ U, e i) * ∏ i ∈ V, (1 - e i)) ≠ 0

variable {φ e} in
/-- **Niceness passes to the tilted family** `w e τ` on `T ∌ τ`. -/
theorem Nice.tilt {w : A} {S T : Set J} {τ : J} (h : Nice φ e w S)
    (hTS : T ⊆ S) (hτS : τ ∈ S) (hτT : τ ∉ T) : Nice φ e (w * e τ) T := by
  classical
  intro U V hU hV hUV
  have hτU : τ ∉ U := fun h' ↦ hτT (hU h')
  have hτV : τ ∉ V := fun h' ↦ hτT (hV h')
  have := h (insert τ U) V (by rw [Finset.coe_insert]; exact Set.insert_subset hτS (hU.trans hTS))
    (hV.trans hTS) (Finset.disjoint_insert_left.mpr ⟨hτV, hUV⟩)
  rwa [Finset.prod_insert hτU, ← mul_assoc] at this

theorem isIdempotentElem_prod_one_sub (he : ∀ i, IsIdempotentElem (e i)) (F : Finset J) :
    IsIdempotentElem (∏ i ∈ F, (1 - e i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact IsIdempotentElem.one
  | insert a F ha ih => rw [Finset.prod_insert ha]; exact (he a).one_sub.mul ih

theorem mul_prod_one_sub_eq_zero (he : ∀ i, IsIdempotentElem (e i))
    {F : Finset J} {f : J} (hf : f ∈ F) : e f * ∏ i ∈ F, (1 - e i) = 0 := by
  classical
  rw [← Finset.mul_prod_erase F (fun i ↦ 1 - e i) hf, ← mul_assoc, mul_sub, mul_one,
    (he f).eq, sub_self, zero_mul]

theorem d_sg_singleton [LinearOrder J] (j : J) (x : R) : d (sg {j} x) = sg ∅ x := by
  rw [d_sg, Finset.sum_singleton, Finset.erase_singleton]
  simp [sgn, pos, Finset.filter_singleton]

/-- **The base case** (Osofsky's `k = 0`): for uncountable `S`, `Mn w 1 S ≅ Σ_{i ∈ S} R φ(w e i)`
is not projective. -/
theorem not_projective_base [LinearOrder J] {w : A} (hw : IsIdempotentElem w)
    (he : ∀ i, IsIdempotentElem (e i)) {S : Set J} (hnice : Nice φ e w S)
    (hS : ℵ_ ((1 : ℕ) : Ordinal.{u}) ≤ #S) : ¬ Module.Projective R (Mn φ e w 1 S) := by
  classical
  intro hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (dk φ e w 1 S) LinearMap.id
    (dk_surjective φ e w 1 S)
  have h1 : ℵ_ ((1 : ℕ) : Ordinal.{u}) = ℵ₁ := by simp
  obtain ⟨B, hBS, hB⟩ := le_mk_iff_exists_subset.mp ((aleph0_le_aleph 1).trans (h1 ▸ hS))
  set T := cClosure (clo φ e s) B
  have hTS : T ⊆ S := cClosure_subset _ hBS (isCClosed_clo φ e s)
  have hT : IsCClosed (clo φ e s) T := isCClosed_cClosure _ B
  have hTcard : #T ≤ ℵ₀ := mk_cClosure_le _ le_rfl (clo_countable φ e s) hB.le
  obtain ⟨τ, hτS, hτT⟩ : ∃ τ ∈ S, τ ∉ T := by
    by_contra h
    push Not at h
    have : ℵ₁ ≤ ℵ₀ := (h1 ▸ hS).trans ((mk_le_mk_of_subset h).trans hTcard)
    exact absurd this (not_le.mpr aleph0_lt_aleph_one)
  obtain ⟨r, hr⟩ := exists_retraction φ e hw he hTS s hs hT
  have hgτ : gen φ e w {τ} ∈ Chn φ e w 1 S :=
    gen_mem φ e hw he (Finset.card_singleton τ) (by simpa using hτS)
  let y : Mn φ e w 1 S := ⟨d (gen φ e w {τ}), d_mem_Mn φ e hgτ⟩
  have hy : (y : Cc R J) = sg ∅ (φ (w * e τ)) := by
    change d (gen φ e w {τ}) = _
    rw [gen, d_sg_singleton, ew, Finset.prod_singleton]
  obtain ⟨b, hb, hab⟩ := (r y).property
  set F := idx b
  have hFT : (F : Set J) ⊆ T := idx_subset φ e hb
  have hTinf : T.Infinite := by
    have hBinf : B.Infinite := by
      rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hB]
    exact hBinf.mono (subset_cClosure _ B)
  obtain ⟨j, hjT, hjF⟩ := (hTinf.sdiff F.finite_toSet).nonempty
  have hτj : τ ≠ j := fun h ↦ hτT (h ▸ hjT)
  set P := ∏ f ∈ F, (1 - e f)
  set u : A := w * (e τ * e j) * P
  have hu0 : φ u ≠ 0 := by
    have := hnice {τ, j} F (by
      rw [Finset.coe_pair]; exact Set.insert_subset hτS (Set.singleton_subset_iff.mpr (hTS hjT)))
      (hFT.trans hTS) (by
        rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        exact ⟨fun h ↦ hτT (hFT h), hjF⟩)
    rwa [Finset.prod_pair hτj] at this
  have hu : IsIdempotentElem u :=
    (hw.mul ((he τ).mul (he j))).mul (isIdempotentElem_prod_one_sub e he F)
  have huτ : u * (w * e τ) = u := by
    calc u * (w * e τ) = (w * w) * (e τ * e τ) * e j * P := by ring
    _ = u := by rw [hw.eq, (he τ).eq]; ring
  have huj : u * (w * e j) = u := by
    calc u * (w * e j) = (w * w) * e τ * (e j * e j) * P := by ring
    _ = u := by rw [hw.eq, (he j).eq]; ring
  have hsgj : sg {j} (φ u) ∈ Chn φ e w 1 T := sg_mem_Chn.mpr
    ⟨by rw [ew, Finset.prod_singleton, ← map_mul, huj], fun _ ↦ ⟨Finset.card_singleton j,
      by simpa using hjT⟩⟩
  have hz : ((φ u • y : Mn φ e w 1 S) : Cc R J) ∈ Mn φ e w 1 T := by
    rw [Submodule.coe_smul, hy, smul_sg, ← map_mul, huτ, ← d_sg_singleton j]
    exact d_mem_Mn φ e hsgj
  have key : φ u • d b = sg ∅ (φ u) := by
    have := hr _ hz
    rw [map_smul, Submodule.coe_smul, Submodule.coe_smul, ← hab, hy, smul_sg, ← map_mul,
      huτ] at this
    exact this
  have h1' : φ u * d b ∅ = φ u := by
    have := congrArg (fun c : Cc R J ↦ c ∅) key
    simpa [smul_apply] using this
  have hrho : rho (φ u) b = 0 := by
    refine cc_ext fun σ ↦ ?_
    rw [diag_apply, zero_apply]
    by_cases hσ : b σ = 0
    · rw [hσ, zero_mul]
    obtain ⟨hcard, -⟩ := (hb σ).2 hσ
    obtain ⟨f, hf⟩ : σ.Nonempty := Finset.card_pos.mp (by omega)
    have hfF : f ∈ F := subset_idx hσ hf
    have hzero : ew e σ * u = 0 := by
      calc ew e σ * u = ew e σ * e f * u := by rw [ew_mul_of_mem e he hf]
      _ = ew e σ * (w * (e τ * e j)) * (e f * P) := by ring
      _ = 0 := by rw [mul_prod_one_sub_eq_zero e he hfF, mul_zero]
    rw [← coord_mul_ew φ e hb he σ, mul_assoc, ← map_mul, hzero, map_zero, mul_zero]
  have h2 : d b ∅ * φ u = 0 := by
    have := congrArg (fun c : Cc R J ↦ c ∅) (d_rho (φ u) b)
    simp only [hrho, map_zero, diag_apply, zero_apply] at this
    exact this.symm
  apply hu0
  calc φ u = φ u * φ u := ((hu.map φ).eq).symm
  _ = φ u * d b ∅ * φ u := by rw [h1']
  _ = 0 := by rw [mul_assoc, h2, mul_zero]

/-- **The induction**: if `Mn w k S` is projective (i.e. `pd (Σ_{i ∈ S} R φ(w e i)) < k`) then
`#S < ℵ_ k`. -/
theorem mk_lt_aleph_of_projective [LinearOrder J] (he : ∀ i, IsIdempotentElem (e i)) (k : ℕ)
    (hk : 1 ≤ k) : ∀ (w : A) (S : Set J), IsIdempotentElem w → Nice φ e w S →
      Module.Projective R (Mn φ e w k S) → #S < ℵ_ (k : Ordinal.{u}) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro w S hw hn hP
    by_contra h
    push Not at h
    exact not_projective_base φ e hw he hn h hP
  | succ k hk ih =>
    intro w S hw hn hP
    classical
    by_contra hcard
    push Not at hcard
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (dk φ e w (k + 1) S) LinearMap.id
      (dk_surjective φ e w (k + 1) S)
    have hkk : ℵ_ (k : Ordinal.{u}) ≤ #S :=
      (aleph_natCast_le_aleph_natCast.mpr (Nat.le_succ k)).trans hcard
    obtain ⟨B, hBS, hB⟩ := le_mk_iff_exists_subset.mp hkk
    set T := cClosure (clo φ e s) B
    have hTS : T ⊆ S := cClosure_subset _ hBS (isCClosed_clo φ e s)
    have hT : IsCClosed (clo φ e s) T := isCClosed_cClosure _ B
    have hTcard : #T ≤ ℵ_ (k : Ordinal.{u}) :=
      mk_cClosure_le _ (aleph0_le_aleph _) (clo_countable φ e s) hB.le
    obtain ⟨τ, hτS, hτT⟩ : ∃ τ ∈ S, τ ∉ T := by
      by_contra h
      push Not at h
      have := hcard.trans ((mk_le_mk_of_subset h).trans hTcard)
      exact absurd this (not_le.mpr (aleph_natCast_lt_aleph_natCast.mpr (Nat.lt_succ_self k)))
    have hP' := projective_tilt φ e hw he hk hTS hτS hτT s hs hT
    have hlt := ih (w * e τ) T (hw.mul (he τ)) (hn.tilt hTS hτS hτT) hP'
    exact absurd (hB.symm.le.trans (mk_le_mk_of_subset (subset_cClosure _ B))) (not_le.mpr hlt)

/-- Chains of degree `0` live at `∅`. -/
theorem eq_sg_empty {w : A} {S : Set J} {y : Cc R J} (hy : y ∈ Chn φ e w 0 S) :
    y = sg ∅ (y ∅) := by
  classical
  refine cc_ext fun σ ↦ ?_
  rw [sg_apply]
  split_ifs with h
  · rw [h]
  · by_contra h0
    exact h (Finset.card_eq_zero.mp ((hy σ).2 h0).1).symm

/-- **`Mn 1 1 univ ≅ Σ_i R φ(e i)`.** -/
theorem nonempty_linearEquiv_span [LinearOrder J] (he : ∀ i, IsIdempotentElem (e i)) :
    Nonempty (Mn φ e 1 1 Set.univ ≃ₗ[R] Submodule.span R (Set.range fun i ↦ φ (e i))) := by
  classical
  let ev : Cc R J →ₗ[R] R := FunLike.evalLinearMap R (Cc R J) ∅
  have hinj : Function.Injective (ev ∘ₗ (Mn φ e 1 1 Set.univ).subtype) := by
    intro y y' h
    have hy := eq_sg_empty φ e (Mn_le φ e IsIdempotentElem.one he y.property)
    have hy' := eq_sg_empty φ e (Mn_le φ e IsIdempotentElem.one he y'.property)
    exact Subtype.ext (by rw [hy, hy']; exact congrArg (sg ∅) h)
  have hrange : LinearMap.range (ev ∘ₗ (Mn φ e 1 1 Set.univ).subtype) =
      Submodule.span R (Set.range fun i ↦ φ (e i)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Mn, ← Submodule.map_comp]
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap]
      intro c hc
      change (ev ∘ₗ d) c ∈ Submodule.span R (Set.range fun i ↦ φ (e i))
      refine chn_induction (ev ∘ₗ d) _ (fun σ x hx ↦ ?_) hc
      by_cases hx0 : x = 0
      · rw [hx0, sg_zero, map_zero]; exact Submodule.zero_mem _
      obtain ⟨hx1, hx2⟩ := sg_mem_Chn.mp hx
      obtain ⟨hcard, -⟩ := hx2 hx0
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [ew, Finset.prod_singleton, one_mul] at hx1
      change (d (sg {j} x)) ∅ ∈ _
      rw [d_sg_singleton, sg_apply_self, ← hx1]
      exact Submodule.smul_mem _ x (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨sg {j} (φ (e j)), sg_mem_Chn.mpr ⟨?_, fun _ ↦
        ⟨Finset.card_singleton j, Set.subset_univ _⟩⟩, ?_⟩
      · rw [ew, Finset.prod_singleton, one_mul, ← map_mul, (he j).eq]
      · change (d (sg {j} (φ (e j)))) ∅ = _
        rw [d_sg_singleton, sg_apply_self]
  exact ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

/-- **Osofsky's Theorem A, lower half (commutative-frame form).**  If `e : J → A` are idempotents
of a commutative ring with `φ (∏_U e ∏_V (1 - e)) ≠ 0` for disjoint finite `U, V`, and
`ℵ_ n ≤ #J` with `n ≥ 1`, the left ideal `Σ_i R φ(e i)` of `R` has projective dimension `≥ n`. -/
theorem not_hasProjectiveDimensionLT_span (he : ∀ i, IsIdempotentElem (e i))
    (hnice : ∀ U V : Finset J, Disjoint U V → φ ((∏ i ∈ U, e i) * ∏ i ∈ V, (1 - e i)) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hJ : ℵ_ (n : Ordinal.{u}) ≤ #J) :
    ¬ HasProjectiveDimensionLT
      (ModuleCat.of R (Submodule.span R (Set.range fun i ↦ φ (e i)))) n := by
  let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  intro h
  obtain ⟨E⟩ := nonempty_linearEquiv_span φ e he
  have h' : HasProjectiveDimensionLT (ModuleCat.of R (Mn φ e 1 1 Set.univ)) (n - 1 + 1) := by
    rw [Nat.sub_add_cancel hn]
    exact hasProjectiveDimensionLT_of_iso E.symm.toModuleIso n
  have hP := projective_Mn_of_pd φ e IsIdempotentElem.one he Set.univ (n - 1) 1 le_rfl h'
  rw [show 1 + (n - 1) = n by omega] at hP
  have := mk_lt_aleph_of_projective φ e he n hn 1 Set.univ IsIdempotentElem.one
    (fun U V _ _ hUV ↦ by rw [one_mul]; exact hnice U V hUV) hP
  rw [mk_univ] at this
  exact absurd hJ (not_le.mpr this)

end Main

end OsofskyCech

/-! ### Theorem A, lower half, for nice families -/

/-- An element of `WithBot ℕ∞` above every natural number is `⊤`. -/
theorem eq_top_of_forall_natCast_le {x : WithBot ℕ∞} (h : ∀ n : ℕ, ((n : ℕ) : WithBot ℕ∞) ≤ x) :
    x = ⊤ := by
  induction x with
  | bot => exact absurd (h 0) (by simp)
  | coe y =>
    rw [← WithBot.coe_top]
    congr 1
    exact ENat.eq_top_iff_forall_ge.mpr fun m ↦ by exact_mod_cast h m

namespace IsNiceFamily

variable {R : Type u} [Ring R] {J : Type u} {e : J → R}

/-- **Osofsky's Theorem A, lower half.**  A nice family of `ℵ_ n` idempotents (`n ≥ 1`) generates
a left ideal of projective dimension `≥ n`. -/
theorem not_hasProjectiveDimensionLT_span (he : IsNiceFamily e) {n : ℕ} (hn : 1 ≤ n)
    (hJ : ℵ_ (n : Ordinal.{u}) ≤ #J) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R (Submodule.span R (Set.range e))) n := by
  obtain ⟨A, _, φ, e₀, -, hφ, hidem, hne⟩ := he.exists_frame
  have : Set.range e = Set.range fun i ↦ φ (e₀ i) := by simp only [hφ]
  rw [this]
  exact OsofskyCech.not_hasProjectiveDimensionLT_span φ e₀ hidem hne hn hJ

/-- `pd (R ⧸ Σ R e i) ≥ n + 1`. -/
theorem not_hasProjectiveDimensionLT_quotient (he : IsNiceFamily e) {n : ℕ} (hn : 1 ≤ n)
    (hJ : ℵ_ (n : Ordinal.{u}) ≤ #J) :
    ¬ HasProjectiveDimensionLT
      (ModuleCat.of R (R ⧸ (Submodule.span R (Set.range e) : Ideal R))) (n + 1) := by
  intro h
  apply he.not_hasProjectiveDimensionLT_span hn hJ
  have hR : HasProjectiveDimensionLT (ModuleCat.of R R) n := by
    have := ProjChangeOfRings.pd_of_projective (R := R) R (n - 1)
    rwa [Nat.sub_add_cancel hn] at this
  exact (idealShortComplex_shortExact (Submodule.span R (Set.range e))).hasProjectiveDimensionLT_X₁
    n hR h

/-- **A nice family of `ℵ_ n` idempotents forces `l.gl.dim R ≥ n + 1`** (`n ≥ 1`). -/
theorem natCast_add_one_le_globalDimension (he : IsNiceFamily e) {n : ℕ} (hn : 1 ≤ n)
    (hJ : ℵ_ (n : Ordinal.{u}) ≤ #J) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  ProjChangeOfRings.natCast_le_globalDimension_of_not_hasProjectiveDimensionLT (n + 1) _
    (he.not_hasProjectiveDimensionLT_quotient hn hJ)

/-- **The right-handed version**: `r.gl.dim R = l.gl.dim Rᵐᵒᵖ ≥ n + 1`. -/
theorem natCast_add_one_le_globalDimension_op (he : IsNiceFamily e) {n : ℕ} (hn : 1 ≤ n)
    (hJ : ℵ_ (n : Ordinal.{u}) ≤ #J) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ globalDimension.{u} Rᵐᵒᵖ :=
  he.op.natCast_add_one_le_globalDimension hn hJ

/-- **A nice family of `≥ ℵ_ω` idempotents forces `l.gl.dim R = ⊤`** (Osofsky 1970, §3.1). -/
theorem globalDimension_eq_top (he : IsNiceFamily e) (hJ : ℵ_ Ordinal.omega0.{u} ≤ #J) :
    globalDimension.{u} R = ⊤ := by
  refine eq_top_of_forall_natCast_le fun n ↦ ?_
  have hJ' : ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) ≤ #J :=
    (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)).le.trans hJ
  have hle : ((n : ℕ) : WithBot ℕ∞) ≤ ((n + 1 + 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast (by omega : n ≤ n + 1 + 1)
  exact hle.trans (he.natCast_add_one_le_globalDimension (n := n + 1) (by omega) hJ')

theorem globalDimension_op_eq_top (he : IsNiceFamily e) (hJ : ℵ_ Ordinal.omega0.{u} ≤ #J) :
    globalDimension.{u} Rᵐᵒᵖ = ⊤ :=
  he.op.globalDimension_eq_top hJ

/-- **Theorem A, lower half, packaged**: a nice family of size `κ ≥ ℵ₁` forces
`l.gl.dim R ≥ alephIndexENat κ + 1` (`= ⊤` when `κ ≥ ℵ_ω`). -/
theorem alephIndexENat_add_one_le_globalDimension (he : IsNiceFamily e) (hJ : ℵ₁ ≤ #J) :
    ((alephIndexENat #J + 1 : ℕ∞) : WithBot ℕ∞) ≤ globalDimension.{u} R := by
  rcases eq_aleph_or_aleph_omega0_le ((aleph0_le_aleph 1).trans hJ) with ⟨hne, heq⟩ | ⟨htop, hω⟩
  · have h1 : (1 : ℕ∞) ≤ alephIndexENat #J := by
      have := le_alephIndexENat_of_aleph_le (n := 1) (by simpa using hJ)
      simpa using this
    have hm : 1 ≤ (alephIndexENat #J).toNat := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact_mod_cast h1
    have := he.natCast_add_one_le_globalDimension hm heq.ge
    rw [← ENat.natCast_toNat hne]
    exact_mod_cast this
  · rw [htop, top_add, he.globalDimension_eq_top hω]
    exact le_top

theorem alephIndexENat_add_one_le_globalDimension_op (he : IsNiceFamily e) (hJ : ℵ₁ ≤ #J) :
    ((alephIndexENat #J + 1 : ℕ∞) : WithBot ℕ∞) ≤ globalDimension.{u} Rᵐᵒᵖ :=
  he.op.alephIndexENat_add_one_le_globalDimension hJ

/-- The same with a cardinal `κ ≤ #J`, `ℵ₁ ≤ κ`. -/
theorem alephIndexENat_add_one_le_globalDimension_of_le (he : IsNiceFamily e) {κ : Cardinal.{u}}
    (hκ : ℵ₁ ≤ κ) (hκJ : κ ≤ #J) :
    ((alephIndexENat κ + 1 : ℕ∞) : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  (WithBot.coe_le_coe.mpr (by gcongr; exact alephIndexENat_mono hκJ)).trans
    (he.alephIndexENat_add_one_le_globalDimension (hκ.trans hκJ))

end IsNiceFamily

end DartLean
