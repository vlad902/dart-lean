module

public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Regular.Vaserstein


@[expose] public section

namespace DartLean

namespace VasersteinMatrix

/-! # Stable range 1 passes to matrix rings

This file proves `IsStableRange1 R → IsStableRange1 (Matrix (Fin n) (Fin n) R)`, i.e. the
`sr(R) = 1` case of Vaserstein's computation of the stable rank of a matrix ring,
`sr(Mₖ(J)) = ⌈(sr(J) − 1)/k⌉ + 1` (L. N. Vaserstein, *Stable rank of rings and dimensionality of
topological spaces*, Funct. Anal. Appl. **5** (1971), 102–110, Theorem 3).

## The argument

Vaserstein derives Theorem 3 from his Theorem 3′ (p. 22–23 of the Russian original), which
recasts the stable range condition as a statement about *rectangular* unimodular matrices.
Transposing his row/column bookkeeping into module language: an `N × k` matrix over `R` has a
left inverse exactly when its `N` rows generate the free **left** module `Rᵏ`, and the elementary
row operation `⎡1 v⎤` he uses is "add left multiples of the last row to the other rows".  So his
`⎣0 1⎦` condition `(1)ᵏₘ` reads:

> if `r₀, …, r_N` generate `Rᵏ` and `N ≥ k`, then there are `vᵢ ∈ R` with
> `r₁ + v₁·r₀, …, r_N + v_N·r₀` already generating `Rᵏ`.

(We drop the *first* member rather than the last; this is only a relabelling and it makes the
`Fin.cons` bookkeeping in Lean pleasant.)  This is `VasersteinMatrix.shorten`, proved by
induction on `k` exactly as in the paper:

* `k = 0` is trivial;
* for `k = j+1`, first apply the `k = 1` case (`shorten_one`, one direct use of stable range 1)
  to the *first coordinates* of the family, so that the survivors' first coordinates already
  generate `R`;
* then collapse those first coordinates into a single unit `ε` (`exists_isUnit_add`, again one
  direct use of stable range 1 — this is Vaserstein's appeal to `A·b' = e₁` for some
  `A ∈ GL(m+k−1, L)`, which for `sr = 1` needs no induction at all), giving a member
  `z` of the span with `z 0 = 1`;
* `z` splits off a free rank-one summand: `projZ z : Rʲ⁺¹ →ₗ[R] Rʲ`, `x ↦ tail x − x 0 • tail z`,
  is a surjection killing exactly `R·z`.  Pushing the family forward through it and applying the
  inductive hypothesis in `Rʲ` finishes, since a family whose `projZ`-image generates `Rʲ` and
  which contains `z` generates all of `Rʲ⁺¹`.

Each of the three "elementary row operations" Vaserstein performs (`A ∈ GL`, the column
normalisation, the final lift) is carried out here by exhibiting the new family inside the span
of the old one — only that inclusion is needed, so no inverse matrices ever have to be built.

`drop_rows` then iterates `shorten` `n` times, starting from the `2n` rows of `⎡A⎤` (which
generate `Rⁿ` because `X·A + B = 1`), deleting the rows of `B` one at a time.  `⎣B⎦`
All the modifications made to the rows of `A` along the way are left `R`-combinations of rows
of `B`, so what survives is exactly the row family of `A + Y·B` for an explicit `Y`; it generates
`Rⁿ`, i.e. `A + Y·B` has a left inverse, and `Vaserstein.isStablyFiniteRing_of_isStableRange1`
upgrades that to invertibility.

## Main results

* `VasersteinMatrix.shorten` — Vaserstein's Theorem 3′ specialised to `sr(R) = 1`.
* `VasersteinMatrix.isStableRange1_matrix` — `IsStableRange1 R → IsStableRange1 (Mₙ(R))`.
-/

universe u v w

variable {R : Type u} [Ring R]

/-! ## Generating families of a left module -/

/-- `Generates R g`: the family `g` generates `M` as a left `R`-module. -/
def Generates (R : Type u) [Ring R] {M : Type v} [AddCommGroup M] [Module R M] {ι : Type w}
    (g : ι → M) : Prop :=
  Submodule.span R (Set.range g) = ⊤

variable {M : Type v} [AddCommGroup M] [Module R M]

theorem generates_iff {ι : Type w} [Fintype ι] {g : ι → M} :
    Generates R g ↔ ∀ x : M, ∃ c : ι → R, ∑ i, c i • g i = x := by
  rw [Generates, eq_top_iff]
  exact Submodule.top_le_span_range_iff_forall_exists_fun R

theorem Generates.exists {ι : Type w} [Fintype ι] {g : ι → M} (h : Generates R g) (x : M) :
    ∃ c : ι → R, ∑ i, c i • g i = x := generates_iff.mp h x

theorem generates_of_forall {ι : Type w} [Fintype ι] {g : ι → M}
    (h : ∀ x : M, ∃ c : ι → R, ∑ i, c i • g i = x) : Generates R g := generates_iff.mpr h

/-- Transfer along membership in the span: this is the only form of "invertible change of the
generating family" the argument needs. -/
theorem Generates.of_mem_span {ι : Type w} {ι' : Type*} {g : ι → M} {g' : ι' → M}
    (h : Generates R g) (hmem : ∀ i, g i ∈ Submodule.span R (Set.range g')) :
    Generates R g' := by
  refine eq_top_iff.2 ?_
  rw [← h]
  exact Submodule.span_le.2 (Set.range_subset_iff.2 hmem)

theorem mem_span_range {ι : Type w} (g : ι → M) (i : ι) :
    g i ∈ Submodule.span R (Set.range g) :=
  Submodule.subset_span ⟨i, rfl⟩

theorem Generates.map {M' : Type*} [AddCommGroup M'] [Module R M'] {ι : Type w} {g : ι → M}
    (h : Generates R g) (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    Generates R fun i => f (g i) := by
  have hr : Set.range (fun i => f (g i)) = f '' Set.range g := by
    rw [← Set.range_comp]; rfl
  rw [Generates, hr, Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top.2 hf]

theorem Generates.reindex {ι : Type w} {ι' : Type*} {g : ι → M} (h : Generates R g) (e : ι' ≃ ι) :
    Generates R fun i => g (e i) := by
  have hr : Set.range (fun i => g (e i)) = Set.range g := by
    rw [show (fun i => g (e i)) = g ∘ e from rfl, Set.range_comp, e.surjective.range_eq,
      Set.image_univ]
  rw [Generates, hr, h]

/-- For `M = R` itself, generating means the family spans the unit left ideal. -/
theorem generates_self_of_exists {ι : Type w} [Fintype ι] {g : ι → R}
    (h : ∃ c : ι → R, ∑ i, c i * g i = 1) : Generates R g := by
  obtain ⟨c, hc⟩ := h
  refine generates_of_forall fun x => ⟨fun i => x * c i, ?_⟩
  simp only [smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, hc, mul_one]

theorem Generates.exists_eq_one {ι : Type w} [Fintype ι] {g : ι → R} (h : Generates R g) :
    ∃ c : ι → R, ∑ i, c i * g i = 1 := by
  obtain ⟨c, hc⟩ := h.exists 1
  exact ⟨c, by simpa using hc⟩

/-- Extend a family by one extra member, indexed by `Option`. -/
def consOpt {ι : Type w} (a : M) (s : ι → M) : Option ι → M
  | none => a
  | some i => s i

omit [AddCommGroup M] [Module R M] in
@[simp] theorem consOpt_none {ι : Type w} (a : M) (s : ι → M) : consOpt a s none = a := rfl

omit [AddCommGroup M] [Module R M] in
@[simp] theorem consOpt_some {ι : Type w} (a : M) (s : ι → M) (i : ι) :
    consOpt a s (some i) = s i := rfl

/-! ## Two direct consequences of stable range 1 -/

/-- **Collapsing a unimodular vector to a unit.** If `∑ dᵢ bᵢ = 1` then adding suitable left
multiples of `b₁, …, b_m` to `b₀` makes it a unit.

This is the `sr = 1` shortcut for Vaserstein's appeal to the transitivity of `GL` on unimodular
vectors: a single application of the stable range condition suffices. -/
theorem exists_isUnit_add (h : IsStableRange1 R) {m : ℕ} (b d : Fin (m + 1) → R)
    (hd : ∑ i, d i * b i = 1) :
    ∃ c : Fin m → R, IsUnit (b 0 + ∑ i : Fin m, c i * b i.succ) := by
  rw [Fin.sum_univ_succ] at hd
  obtain ⟨y, hy⟩ := h (b 0) (∑ i : Fin m, d i.succ * b i.succ) (d 0) hd
  refine ⟨fun i => y * d i.succ, ?_⟩
  simpa only [Finset.mul_sum, mul_assoc] using hy

/-- **Vaserstein's Theorem 3′ for `k = 1`.** If `a` together with `s 0, …, s m` generates `R` as a
left ideal, then after adding suitable left multiples of `a` to the `s i` the family `s` alone
generates `R`. -/
theorem shorten_one (h : IsStableRange1 R) {m : ℕ} (a : R) (s : Fin (m + 1) → R)
    (hgen : Generates R (Fin.cons a s : Fin (m + 2) → R)) :
    ∃ v : Fin (m + 1) → R, Generates R fun i => s i + v i * a := by
  obtain ⟨c, hc⟩ := hgen.exists_eq_one
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  rw [Fin.sum_univ_succ] at hc
  -- `hc : c 0 * a + (c 1 * s 0 + ∑ i : Fin m, c i.succ.succ * s i.succ) = 1`
  set β : R := c 0 * a + ∑ i : Fin m, c i.succ.succ * s i.succ with hβ
  have key : c (Fin.succ 0) * s 0 + β = 1 := by rw [hβ, ← hc]; abel
  obtain ⟨y, hy⟩ := h (s 0) β (c (Fin.succ 0)) key
  have hu : s 0 + y * β = s 0 + y * c 0 * a + ∑ i : Fin m, y * c i.succ.succ * s i.succ := by
    rw [hβ, mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    abel
  obtain ⟨w, hw⟩ := hy.exists_left_inv
  refine ⟨Fin.cons (y * c 0) 0, generates_self_of_exists
    ⟨Fin.cons w fun i : Fin m => w * (y * c i.succ.succ), ?_⟩⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul, add_zero]
  rw [← hw, hu]
  simp only [mul_add, Finset.mul_sum, mul_assoc]

/-! ## Splitting off a free rank-one summand -/

/-- Evaluation at the first coordinate: a surjection of left `R`-modules `Rʲ⁺¹ → R`. -/
def coord0 (R : Type u) [Ring R] (j : ℕ) : (Fin (j + 1) → R) →ₗ[R] R where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord0_apply (j : ℕ) (x : Fin (j + 1) → R) : coord0 R j x = x 0 := rfl

theorem coord0_surjective (j : ℕ) : Function.Surjective (coord0 R j) :=
  fun a => ⟨Fin.cons a 0, by simp⟩

/-- Projection of `Rʲ⁺¹` onto `Rʲ` along a free generator `z` (one with `z 0 = 1`):
`x ↦ tail x − x 0 • tail z`.  It is surjective and its kernel is exactly `R·z`. -/
def projZ {j : ℕ} (z : Fin (j + 1) → R) : (Fin (j + 1) → R) →ₗ[R] (Fin j → R) where
  toFun x i := x i.succ - x 0 * z i.succ
  map_add' x y := by funext i; simp only [Pi.add_apply, add_mul]; abel
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_assoc]

@[simp] theorem projZ_apply {j : ℕ} (z x : Fin (j + 1) → R) (i : Fin j) :
    projZ z x i = x i.succ - x 0 * z i.succ := rfl

theorem projZ_surjective {j : ℕ} (z : Fin (j + 1) → R) : Function.Surjective (projZ z) :=
  fun y => ⟨Fin.cons 0 y, by funext i; simp⟩

theorem projZ_self {j : ℕ} {z : Fin (j + 1) → R} (hz : z 0 = 1) : projZ z z = 0 := by
  funext i; simp [hz]

theorem eq_smul_of_projZ_eq_zero {j : ℕ} {z x : Fin (j + 1) → R} (hz : z 0 = 1)
    (hx : projZ z x = 0) : x = x 0 • z := by
  funext i
  induction i using Fin.cases with
  | zero => simp [hz]
  | succ i' =>
    have h1 : x i'.succ - x 0 * z i'.succ = 0 := congrFun hx i'
    simpa using sub_eq_zero.mp h1

/-! ## Vaserstein's Theorem 3′ for `sr = 1` -/

/-- **Vaserstein's Theorem 3′, specialised to `sr(R) = 1`** (Funct. Anal. Appl. **5** (1971),
Thm. 3′, p. 22).

If `a` together with `s 0, …, s (n−1)` generates the free left module `Rᵏ`, and `n ≥ k`, then
adding suitable left multiples of `a` to the `s i` makes the family `s` generate `Rᵏ` on its own.
-/
theorem shorten (h : IsStableRange1 R) :
    ∀ (k n : ℕ), k ≤ n → ∀ (a : Fin k → R) (s : Fin n → (Fin k → R)),
      Generates R (Fin.cons a s) →
      ∃ v : Fin n → R, Generates R fun i => s i + v i • a := by
  intro k
  induction k with
  | zero =>
    intro n _ a s _
    exact ⟨0, generates_of_forall fun x => ⟨0, funext fun i => i.elim0⟩⟩
  | succ j ih =>
    intro n hn a s hgen
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hjm : j ≤ m := by omega
    -- **Step 1.** Shorten the family of first coordinates inside `R`.
    have hfam : (fun l => coord0 R j ((Fin.cons a s : Fin (m + 2) → (Fin (j + 1) → R)) l))
        = (Fin.cons (a 0) fun i => s i 0 : Fin (m + 2) → R) := by
      funext l
      induction l using Fin.cases with
      | zero => simp
      | succ i => simp
    have hc0 : Generates R (Fin.cons (a 0) fun i => s i 0 : Fin (m + 2) → R) := by
      rw [← hfam]; exact hgen.map (coord0 R j) (coord0_surjective j)
    obtain ⟨v₁, hv₁⟩ := shorten_one h (a 0) (fun i => s i 0) hc0
    obtain ⟨t, ht⟩ : ∃ t : Fin (m + 1) → (Fin (j + 1) → R), t = fun i => s i + v₁ i • a :=
      ⟨_, rfl⟩
    have ht0 : Generates R fun i => t i 0 := by
      have : (fun i => t i 0) = fun i : Fin (m + 1) => s i 0 + v₁ i * a 0 := by
        funext i; simp [ht]
      rw [this]; exact hv₁
    have hgent : Generates R (Fin.cons a t : Fin (m + 2) → (Fin (j + 1) → R)) := by
      refine hgen.of_mem_span ?_
      intro l
      induction l using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        simpa using mem_span_range (Fin.cons a t : Fin (m + 2) → (Fin (j + 1) → R)) 0
      | succ i =>
        rw [Fin.cons_succ]
        have hs : s i = (Fin.cons a t : Fin (m + 2) → (Fin (j + 1) → R)) i.succ
            - v₁ i • (Fin.cons a t : Fin (m + 2) → (Fin (j + 1) → R)) 0 := by
          simp only [Fin.cons_succ, Fin.cons_zero, ht]
          abel
        rw [hs]
        exact Submodule.sub_mem _ (mem_span_range _ _) (Submodule.smul_mem _ _
          (mem_span_range _ _))
    -- It suffices to shorten `t`, since `t i = s i + v₁ i • a`.
    suffices hsuff : ∃ v : Fin (m + 1) → R, Generates R fun i => t i + v i • a by
      obtain ⟨v₂, hv₂⟩ := hsuff
      refine ⟨v₁ + v₂, ?_⟩
      have : (fun i => s i + (v₁ + v₂) i • a) = fun i => t i + v₂ i • a := by
        funext i
        simp only [ht, Pi.add_apply, add_smul, add_assoc]
      rw [this]; exact hv₂
    -- **Step 2.** Collapse the first coordinates into a single unit `ε`.
    obtain ⟨d, hd⟩ := ht0.exists_eq_one
    obtain ⟨cc, hcc⟩ := exists_isUnit_add h (fun i => t i 0) d hd
    obtain ⟨ε, hε⟩ := hcc
    obtain ⟨z, hzdef⟩ : ∃ z : Fin (j + 1) → R,
        z = (↑ε⁻¹ : R) • (t 0 + ∑ i : Fin m, cc i • t i.succ) := ⟨_, rfl⟩
    have hz0 : z 0 = 1 := by
      rw [hzdef]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
      rw [← hε]
      exact ε.inv_mul
    have hεz : (↑ε : R) • z = t 0 + ∑ i : Fin m, cc i • t i.succ := by
      rw [hzdef, smul_smul, ε.mul_inv, one_smul]
    -- **Step 3.** Clear the first coordinates of the remaining members against `z`.
    obtain ⟨th, hth⟩ : ∃ th : Fin (m + 1) → (Fin (j + 1) → R),
        th = Fin.cons z (fun i : Fin m => t i.succ - (t i.succ 0) • z) := ⟨_, rfl⟩
    have hthz : th 0 = z := by rw [hth, Fin.cons_zero]
    have hths : ∀ i : Fin m, th i.succ = t i.succ - (t i.succ 0) • z := by
      intro i; rw [hth, Fin.cons_succ]
    have hgenth : Generates R (Fin.cons a th : Fin (m + 2) → (Fin (j + 1) → R)) := by
      have hzmem : z ∈ Submodule.span R
          (Set.range (Fin.cons a th : Fin (m + 2) → (Fin (j + 1) → R))) := by
        have := mem_span_range (R := R) (Fin.cons a th : Fin (m + 2) → (Fin (j + 1) → R))
          (Fin.succ (0 : Fin (m + 1)))
        rwa [Fin.cons_succ, hthz] at this
      have hmems : ∀ i : Fin m, t i.succ ∈ Submodule.span R
          (Set.range (Fin.cons a th : Fin (m + 2) → (Fin (j + 1) → R))) := by
        intro i
        have hrw : t i.succ = (Fin.cons a th : Fin (m + 2) → (Fin (j + 1) → R)) i.succ.succ
            + (t i.succ 0) • z := by
          rw [Fin.cons_succ, hths]; abel
        rw [hrw]
        exact Submodule.add_mem _ (mem_span_range _ _) (Submodule.smul_mem _ _ hzmem)
      refine hgent.of_mem_span ?_
      intro l
      induction l using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        simpa using mem_span_range (Fin.cons a th : Fin (m + 2) → (Fin (j + 1) → R)) 0
      | succ i =>
        rw [Fin.cons_succ]
        induction i using Fin.cases with
        | zero =>
          have hrw : t 0 = (↑ε : R) • z - ∑ i : Fin m, cc i • t i.succ := by
            rw [hεz]; abel
          rw [hrw]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hzmem)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmems i))
        | succ i' => exact hmems i'
    -- **Step 4.** Push forward along `projZ z` and apply the inductive hypothesis.
    have hgenp : Generates R (Fin.cons (projZ z a) (fun i : Fin m => projZ z (th i.succ))
        : Fin (m + 1) → (Fin j → R)) := by
      have hmap := hgenth.map (projZ z) (projZ_surjective z)
      refine hmap.of_mem_span ?_
      intro l
      induction l using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        simpa using mem_span_range
          (Fin.cons (projZ z a) (fun i : Fin m => projZ z (th i.succ)) :
            Fin (m + 1) → (Fin j → R)) 0
      | succ i =>
        rw [Fin.cons_succ]
        induction i using Fin.cases with
        | zero =>
          rw [hthz, projZ_self hz0]
          exact Submodule.zero_mem _
        | succ i' =>
          have := mem_span_range (R := R)
            (Fin.cons (projZ z a) (fun i : Fin m => projZ z (th i.succ)) :
              Fin (m + 1) → (Fin j → R)) i'.succ
          rwa [Fin.cons_succ] at this
    obtain ⟨w, hw⟩ := ih m hjm (projZ z a) (fun i : Fin m => projZ z (th i.succ)) hgenp
    -- **Step 5.** Lift back: `z` plus the shortened family generates `Rʲ⁺¹`.
    obtain ⟨u, hu⟩ : ∃ u : Fin (m + 1) → (Fin (j + 1) → R),
        u = Fin.cons z (fun i : Fin m => th i.succ + w i • a) := ⟨_, rfl⟩
    have hu0 : u 0 = z := by rw [hu, Fin.cons_zero]
    have hus : ∀ i : Fin m, u i.succ = th i.succ + w i • a := by
      intro i; rw [hu, Fin.cons_succ]
    have hgenu : Generates R u := by
      refine generates_of_forall fun x => ?_
      obtain ⟨c', hc'⟩ := hw.exists (projZ z x)
      obtain ⟨dd, hdd⟩ : ∃ dd : Fin (j + 1) → R,
          dd = x - ∑ i : Fin m, c' i • u i.succ := ⟨_, rfl⟩
      have hpd : projZ z dd = 0 := by
        rw [hdd, map_sub, map_sum]
        rw [show (∑ i : Fin m, projZ z (c' i • u i.succ))
            = ∑ i : Fin m, c' i • (projZ z (th i.succ) + w i • projZ z a) from
          Finset.sum_congr rfl fun i _ => by rw [map_smul, hus i, map_add, map_smul]]
        rw [hc', sub_self]
      have hdz : dd = dd 0 • z := eq_smul_of_projZ_eq_zero hz0 hpd
      refine ⟨Fin.cons (dd 0) c', ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hu0]
      rw [← hdz, hdd]
      abel
    -- **Step 6.** Undo Step 3: exhibit `u` inside the span of the shortened `t`-family.
    obtain ⟨v₂, hv2⟩ : ∃ v₂ : Fin (m + 1) → R,
        v₂ = Fin.cons (-(∑ i : Fin m, cc i * w i)) w := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : Fin (m + 1) → (Fin (j + 1) → R), g = fun i => t i + v₂ i • a :=
      ⟨_, rfl⟩
    have hg0 : g 0 = t 0 + (-(∑ i : Fin m, cc i * w i)) • a := by
      rw [hg, hv2]; simp
    have hgs : ∀ i : Fin m, g i.succ = t i.succ + w i • a := by
      intro i; rw [hg, hv2]; simp
    have hzg : z ∈ Submodule.span R (Set.range g) := by
      have hsum : ∑ i : Fin m, cc i • g i.succ
          = (∑ i : Fin m, cc i • t i.succ) + (∑ i : Fin m, cc i * w i) • a := by
        rw [show (∑ i : Fin m, cc i • g i.succ)
            = ∑ i : Fin m, (cc i • t i.succ + (cc i * w i) • a) from
          Finset.sum_congr rfl fun i _ => by rw [hgs i, smul_add, smul_smul]]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      have hzeq : z = (↑ε⁻¹ : R) • (g 0 + ∑ i : Fin m, cc i • g i.succ) := by
        rw [hsum, hg0, hzdef]
        congr 1
        rw [neg_smul]
        abel
      rw [hzeq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (mem_span_range g 0)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_span_range g i.succ)))
    refine ⟨v₂, ?_⟩
    rw [show (fun i => t i + v₂ i • a) = g from hg.symm]
    refine hgenu.of_mem_span ?_
    intro l
    induction l using Fin.cases with
    | zero => rw [hu0]; exact hzg
    | succ i =>
      rw [hus i, hths i]
      have hrw : t i.succ - (t i.succ 0) • z + w i • a = g i.succ - (t i.succ 0) • z := by
        rw [hgs i]; abel
      rw [hrw]
      exact Submodule.sub_mem _ (mem_span_range g i.succ) (Submodule.smul_mem _ _ hzg)

/-- `shorten` for an arbitrary finite index type, obtained by transport along `Fintype.equivFin`. -/
theorem shortenOpt (h : IsStableRange1 R) (k : ℕ) {ι : Type w} [Fintype ι]
    (hcard : k ≤ Fintype.card ι) (a : Fin k → R) (s : ι → (Fin k → R))
    (hgen : Generates R (consOpt a s)) :
    ∃ v : ι → R, Generates R fun i => s i + v i • a := by
  set N := Fintype.card ι with hN
  set e : ι ≃ Fin N := Fintype.equivFin ι with he
  have hfam : (fun l : Fin (N + 1) =>
      consOpt a s (((finSuccEquiv N).trans (Equiv.optionCongr e.symm)) l))
      = (Fin.cons a fun i => s (e.symm i) : Fin (N + 1) → (Fin k → R)) := by
    funext l
    induction l using Fin.cases with
    | zero => rfl
    | succ i => rfl
  have hgen' : Generates R (Fin.cons a fun i => s (e.symm i) : Fin (N + 1) → (Fin k → R)) := by
    rw [← hfam]
    exact hgen.reindex _
  obtain ⟨v', hv'⟩ := shorten h k N hcard a (fun i => s (e.symm i)) hgen'
  refine ⟨fun i => v' (e i), ?_⟩
  have hrw : (fun i : ι => s i + v' (e i) • a)
      = fun i : ι => (fun i' : Fin N => s (e.symm i') + v' i' • a) (e i) := by
    funext i; simp
  rw [hrw]
  exact hv'.reindex e

/-! ## From generating row families to left inverses -/

/-- A left inverse for the row family `P` makes it generate `Rᵠ`. -/
theorem generates_of_left_inv {ι : Type w} [Fintype ι] {q : ℕ} (P : ι → (Fin q → R))
    (C : Fin q → ι → R) (hC : ∀ l l' : Fin q, ∑ i, C l i * P i l' = if l = l' then 1 else 0) :
    Generates R P := by
  refine generates_of_forall fun x => ⟨fun i => ∑ l, x l * C l i, ?_⟩
  funext l'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrow : ∀ l : Fin q, ∑ i, x l * C l i * P i l' = x l * (if l = l' then 1 else 0) := by
    intro l
    rw [← hC l l', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl fun l _ => hrow l]
  simp

/-- Conversely, a generating row family has a left inverse. -/
theorem exists_left_inv_of_generates {n q : ℕ} (P : Matrix (Fin n) (Fin q) R)
    (hP : Generates R fun i => P i) : ∃ C : Matrix (Fin q) (Fin n) R, C * P = 1 := by
  choose C hC using fun l : Fin q => hP.exists fun l' => if l = l' then (1 : R) else 0
  refine ⟨Matrix.of C, ?_⟩
  ext l l'
  have h1 := congrFun (hC l) l'
  simpa [Matrix.mul_apply, Matrix.one_apply] using h1

/-! ## Deleting the rows of `B` -/

/-- **Iterating `shorten`.** If the rows of `A + Y·B` together with `m` further rows, all drawn
from the row space of `B`, generate `Rⁿ`, then the rows of `A + Y'·B` generate `Rⁿ` on their own
for some `Y'`.  The point is that each application of `shorten` adds left multiples of one row of
`D·B` to the surviving rows, and such a row is a left combination of rows of `B`, so the surviving
`A`-block stays of the form `A + Y·B`. -/
theorem drop_rows (h : IsStableRange1 R) {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    ∀ (m : ℕ) (Y : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin m) (Fin n) R),
      Generates R (Sum.elim (fun i : Fin m => (D * B) i) fun i : Fin n => (A + Y * B) i) →
      ∃ Y' : Matrix (Fin n) (Fin n) R, Generates R fun i : Fin n => (A + Y' * B) i := by
  intro m
  induction m with
  | zero =>
    intro Y D hgen
    refine ⟨Y, hgen.of_mem_span ?_⟩
    rintro (i | i)
    · exact i.elim0
    · exact mem_span_range _ i
  | succ m ih =>
    intro Y D hgen
    have hgen' : Generates R (consOpt ((D * B) 0)
        (Sum.elim (fun i : Fin m => (D * B) i.succ) fun i : Fin n => (A + Y * B) i)) := by
      refine hgen.of_mem_span ?_
      rintro (i | i)
      · induction i using Fin.cases with
        | zero => exact mem_span_range _ none
        | succ i' => exact mem_span_range _ (some (Sum.inl i'))
      · exact mem_span_range _ (some (Sum.inr i))
    have hcard : n ≤ Fintype.card (Fin m ⊕ Fin n) := by simp
    obtain ⟨v, hv⟩ := shortenOpt h n hcard ((D * B) 0)
      (Sum.elim (fun i : Fin m => (D * B) i.succ) fun i : Fin n => (A + Y * B) i) hgen'
    refine ih (Y + Matrix.of fun i p => v (Sum.inr i) * D 0 p)
      (Matrix.of fun i p => D i.succ p + v (Sum.inl i) * D 0 p) ?_
    convert hv using 1
    funext i
    rcases i with i | i
    · funext l
      simp only [Sum.elim_inl, Matrix.mul_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    · funext l
      simp only [Sum.elim_inr, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, add_mul, Finset.mul_sum, mul_assoc, add_assoc]

/-! ## The theorem -/

/-- **Stable range 1 passes to matrix rings** — the `sr(R) = 1` case of Vaserstein's
`sr(Mₙ(R)) = ⌈(sr(R) − 1)/n⌉ + 1` (Funct. Anal. Appl. **5** (1971), Theorem 3).

Given `X·A + B = 1` in `Mₙ(R)`, the `2n` rows of `⎡A⎤` generate the free left module `Rⁿ`
(the left inverse is `[X 1]`).  `drop_rows` deletes  `⎣B⎦` the `n` rows of `B` one at a time
using `shorten`, and what is left is the row family of `A + Y·B` for an explicit `Y`.  That family
generates `Rⁿ`, i.e. `A + Y·B` has a left inverse, and `Mₙ(R)` is Dedekind finite by
`Vaserstein.isStablyFiniteRing_of_isStableRange1`, so `A + Y·B` is a unit. -/
theorem isStableRange1_matrix (h : IsStableRange1 R) (n : ℕ) :
    IsStableRange1 (Matrix (Fin n) (Fin n) R) := by
  intro A B X hX
  have hgen : Generates R (Sum.elim
      (fun i : Fin n => ((1 : Matrix (Fin n) (Fin n) R) * B) i)
      fun i : Fin n => ((A + 0 * B : Matrix (Fin n) (Fin n) R) i)) := by
    refine generates_of_left_inv _
      (fun l => Sum.elim (fun i => if l = i then (1 : R) else 0) fun i => X l i) ?_
    intro l l'
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i : Fin n,
        (if l = i then (1 : R) else 0) * ((1 : Matrix (Fin n) (Fin n) R) * B) i l' = B l l' := by
      simp
    have h2 : ∑ i : Fin n, X l i * (A + 0 * B : Matrix (Fin n) (Fin n) R) i l'
        = (X * A) l l' := by
      simp [Matrix.mul_apply]
    rw [h1, h2, add_comm]
    have hXl := congrFun (congrFun hX l) l'
    simpa [Matrix.add_apply, Matrix.one_apply] using hXl
  obtain ⟨Y, hY⟩ := drop_rows h A B n 0 1 hgen
  obtain ⟨C, hC⟩ := exists_left_inv_of_generates (A + Y * B) hY
  have := Vaserstein.isStablyFiniteRing_of_isStableRange1 h
  exact ⟨Y, ⟨⟨A + Y * B, C, IsDedekindFiniteMonoid.mul_eq_one_symm hC, hC⟩, rfl⟩⟩

end VasersteinMatrix

end DartLean
