module

public import DartLean.Slop.Rings.R_205.OreDecomp
public import DartLean.Slop.Counterexamples.Issue204.Words
public import Mathlib.LinearAlgebra.FreeAlgebra

@[expose] public section

/-! # `R_205`, Cohn 1961 §6: the twisted basic products and their leading words

On `A = F⟨a, b₀, b₁, …⟩` (`OreDecomp.A`), Cohn (p. 544) interprets a basic bracketing `[u]` as an
element of `A` by induction: a letter is itself, and for `[u] = [[v][w]]`

  `[[v][w]] = [v][w] − [w][v]` if `w ≠ a`,  `[[v][w]] = [v]a − a[vS]` if `w = a`,

where `S` is the endomorphism `a ↦ −a`, `bᵢ ↦ bᵢ₊₁` (`OreDecomp.σA`) and `[vS] = [v]S` (Cohn writes
operators on the right; the products here are the ordinary products of `A`, *not* mirrored as in
`OreDecomp.c`). This is `interp`. `U` is the set of all basic products and `U₁ = U ∖ {a}`.

Main result (Cohn p. 545, "as in the case of commutators, cf. Širšov Lemma 3"):
`isTriang_interp` — if `[u]` is basic, then `u` occurs in `[u]` with coefficient `1`, and all other
words occurring in `[u]` have the same length as `u` and precede `u` (`IsTriang`).

Coefficients are read off through `wordBasis`, the basis of words of `A` indexed by `List Letter`.
-/

namespace DartLean.R_205.Grade

open DartLean.Lyndon DartLean.R_205

variable (F : Type*) [CommRing F]

/-! ### Words and coefficients -/

/-- `Letter` is `Option ℕ`. -/
def Letter.toOpt : Letter ≃ Option ℕ := Equiv.refl _

/-- Words over `Letter` are the elements of the free monoid on `Option ℕ`. -/
def wordEquiv : List Letter ≃ FreeMonoid (Option ℕ) := FreeMonoid.toListEquiv.symm

@[simp] theorem wordEquiv_append (u v : List Letter) :
    wordEquiv (u ++ v) = wordEquiv u * wordEquiv v := rfl

@[simp] theorem wordEquiv_nil : wordEquiv [] = 1 := rfl

@[simp] theorem wordEquiv_singleton (l : Letter) : wordEquiv [l] = FreeMonoid.of l.toOpt := rfl

theorem wordEquiv_cons (l : Letter) (w : List Letter) :
    wordEquiv (l :: w) = FreeMonoid.of l.toOpt * wordEquiv w := by
  rw [← wordEquiv_singleton, ← wordEquiv_append]; rfl

/-- The basis of words of `A`, indexed by `List Letter`. -/
noncomputable def wordBasis : Module.Basis (List Letter) F (A F) :=
  (FreeAlgebra.basisFreeMonoid F (Option ℕ)).reindex wordEquiv.symm

/-- The generator of `A` for a letter. -/
noncomputable def gen (l : Letter) : A F := FreeAlgebra.ι F l.toOpt

@[simp] theorem gen_a : gen F Letter.a = a F := rfl

@[simp] theorem gen_b (j : ℕ) : gen F (Letter.b j) = b F j := rfl

variable {F}

/-- The coefficient of the word `w` in `x`. -/
noncomputable def coeff (x : A F) (w : List Letter) : F := (wordBasis F).repr x w

theorem coeff_def (x : A F) (w : List Letter) :
    coeff x w = (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff (wordEquiv w) := rfl

@[simp] theorem coeff_add (x y : A F) (w : List Letter) : coeff (x + y) w = coeff x w + coeff y w :=
  by simp [coeff]

@[simp] theorem coeff_sub (x y : A F) (w : List Letter) : coeff (x - y) w = coeff x w - coeff y w :=
  by simp [coeff]

@[simp] theorem coeff_neg (x : A F) (w : List Letter) : coeff (-x) w = -coeff x w := by
  simp [coeff]

@[simp] theorem coeff_zero (w : List Letter) : coeff (0 : A F) w = 0 := by simp [coeff]

@[simp] theorem coeff_smul (c : F) (x : A F) (w : List Letter) : coeff (c • x) w = c * coeff x w :=
  by simp [coeff]

theorem exists_of_coeff_mul_ne_zero {x y : A F} {w : List Letter} (h : coeff (x * y) w ≠ 0) :
    ∃ w₁ w₂, w₁ ++ w₂ = w ∧ coeff x w₁ ≠ 0 ∧ coeff y w₂ ≠ 0 := by
  classical
  rw [coeff_def, map_mul] at h
  obtain ⟨m₁, h₁, m₂, h₂, he⟩ :=
    Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 h))
  refine ⟨wordEquiv.symm m₁, wordEquiv.symm m₂, ?_, ?_, ?_⟩
  · apply wordEquiv.injective
    simpa using he
  · rw [coeff_def]; simpa using Finsupp.mem_support_iff.1 h₁
  · rw [coeff_def]; simpa using Finsupp.mem_support_iff.1 h₂

theorem coeff_mul_append {x y : A F} {u u' : List Letter}
    (h : ∀ w₁ w₂, w₁ ++ w₂ = u ++ u' → coeff x w₁ ≠ 0 → coeff y w₂ ≠ 0 → w₁ = u ∧ w₂ = u') :
    coeff (x * y) (u ++ u') = coeff x u * coeff y u' := by
  rw [coeff_def, coeff_def, coeff_def, map_mul, wordEquiv_append]
  apply MonoidAlgebra.coeff_mul_mul_of_uniqueMul
  intro m₁ m₂ h₁ h₂ he
  have := h (wordEquiv.symm m₁) (wordEquiv.symm m₂)
    (by apply wordEquiv.injective; simpa using he)
    (by rw [coeff_def]; simpa using Finsupp.mem_support_iff.1 h₁)
    (by rw [coeff_def]; simpa using Finsupp.mem_support_iff.1 h₂)
  exact ⟨by rw [← this.1]; simp, by rw [← this.2]; simp⟩

theorem coeff_gen (l : Letter) (w : List Letter) :
    coeff (gen F l) w = if w = [l] then 1 else 0 := by
  classical
  rw [coeff_def, gen]
  simp only [FreeAlgebra.equivMonoidAlgebraFreeMonoid, AlgEquiv.ofAlgHom_apply,
    FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
  rw [← wordEquiv_singleton, Finsupp.single_apply, wordEquiv.injective.eq_iff]
  by_cases h : w = [l] <;> simp [h]

theorem coeff_one (w : List Letter) : coeff (1 : A F) w = if w = [] then 1 else 0 := by
  classical
  rw [coeff_def, map_one]
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, ← wordEquiv_nil, Finsupp.single_apply,
    wordEquiv.injective.eq_iff]
  by_cases h : w = [] <;> simp [h]

/-! ### Homogeneity -/

variable (F) in
/-- The elements of `A` all of whose words have length `n`. -/
def homog (n : ℕ) : Submodule F (A F) where
  carrier := {x | ∀ w, coeff x w ≠ 0 → w.length = n}
  add_mem' {x y} hx hy w h := by
    rw [coeff_add] at h
    by_cases h' : coeff x w = 0
    · rw [h', zero_add] at h; exact hy w h
    · exact hx w h'
  zero_mem' w h := by simp at h
  smul_mem' c x hx w h := by
    rw [coeff_smul] at h
    exact hx w (right_ne_zero_of_mul h)

theorem mem_homog {x : A F} {n : ℕ} : x ∈ homog F n ↔ ∀ w, coeff x w ≠ 0 → w.length = n :=
  Iff.rfl

theorem mul_mem_homog {x y : A F} {n m : ℕ} (hx : x ∈ homog F n) (hy : y ∈ homog F m) :
    x * y ∈ homog F (n + m) := by
  intro w h
  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := exists_of_coeff_mul_ne_zero h
  simp [hx w₁ h₁, hy w₂ h₂]

theorem gen_mem_homog (l : Letter) : gen F l ∈ homog F 1 := by
  intro w h
  rw [coeff_gen] at h
  split_ifs at h with hw
  · simp [hw]
  · exact absurd rfl h

theorem one_mem_homog : (1 : A F) ∈ homog F 0 := by
  intro w h
  rw [coeff_one] at h
  split_ifs at h with hw
  · simp [hw]
  · exact absurd rfl h

variable (F) in
/-- The element `x₁x₂⋯xₙ` of `A` spelled by a word. -/
noncomputable def ofWord (w : List Letter) : A F := (w.map (gen F)).prod

@[simp] theorem ofWord_nil : ofWord F [] = 1 := rfl

@[simp] theorem ofWord_cons (l : Letter) (w : List Letter) :
    ofWord F (l :: w) = gen F l * ofWord F w := by simp [ofWord]

theorem equiv_ofWord (w : List Letter) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (ofWord F w) = MonoidAlgebra.single (wordEquiv w) 1 := by
  induction w with
  | nil => simp [MonoidAlgebra.one_def]
  | cons l w ih =>
    rw [ofWord_cons, map_mul, ih, gen, wordEquiv_cons]
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]

theorem wordBasis_apply (w : List Letter) : wordBasis F w = ofWord F w := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [equiv_ofWord]
  simp [wordBasis, FreeAlgebra.basisFreeMonoid]

theorem σA_gen_mem_homog (l : Letter) : σA F (gen F l) ∈ homog F 1 := by
  change Option ℕ at l
  cases l with
  | none =>
    change σA F (a F) ∈ _
    rw [σA_a]
    exact Submodule.neg_mem _ (gen_mem_homog Letter.a)
  | some j =>
    change σA F (b F j) ∈ _
    rw [σA_b]
    exact gen_mem_homog (Letter.b (j + 1))

theorem σA_ofWord_mem_homog (w : List Letter) : σA F (ofWord F w) ∈ homog F w.length := by
  induction w with
  | nil => simpa using one_mem_homog
  | cons l w ih =>
    rw [ofWord_cons, map_mul, List.length_cons, Nat.add_comm]
    exact mul_mem_homog (σA_gen_mem_homog l) ih

/-- `S` preserves the length grading. -/
theorem σA_mem_homog {x : A F} {n : ℕ} (hx : x ∈ homog F n) : σA F x ∈ homog F n := by
  rw [← (wordBasis F).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [map_smul, wordBasis_apply]
  refine Submodule.smul_mem _ _ ?_
  have := hx w (Finsupp.mem_support_iff.1 hw)
  rw [← this]
  exact σA_ofWord_mem_homog w

/-! ### Leading words -/

/-- Cohn p. 545: the word `u` occurs in `x` with coefficient `1`, and every other word occurring
in `x` precedes `u` (it has the same length as `u`: all our elements are homogeneous). -/
def IsTriang (x : A F) (u : List Letter) : Prop :=
  coeff x u = 1 ∧ ∀ w, coeff x w ≠ 0 → w.length = u.length ∧ CohnLE w u

theorem isTriang_iff {x : A F} {u : List Letter} :
    IsTriang x u ↔ coeff x u = 1 ∧ ∀ w, coeff x w ≠ 0 → w.length = u.length ∧ u ≤ w := by
  simp only [IsTriang, cohnLE_iff]

theorem IsTriang.le {x : A F} {u w : List Letter} (h : IsTriang x u) (hw : coeff x w ≠ 0) :
    w.length = u.length ∧ u ≤ w :=
  (isTriang_iff.1 h).2 w hw

theorem IsTriang.mem_homog {x : A F} {u : List Letter} (h : IsTriang x u) :
    x ∈ homog F u.length := fun _ hw => (h.le hw).1

theorem isTriang_gen (l : Letter) : IsTriang (gen F l) [l] := by
  refine isTriang_iff.2 ⟨by simp [coeff_gen], fun w hw => ?_⟩
  rw [coeff_gen] at hw
  split_ifs at hw with h
  · simp [h]
  · exact absurd rfl hw

theorem isTriang_one : IsTriang (1 : A F) [] := by
  refine isTriang_iff.2 ⟨by simp [coeff_one], fun w hw => ?_⟩
  rw [coeff_one] at hw
  split_ifs at hw with h
  · simp [h]
  · exact absurd rfl hw

theorem IsTriang.mul {x y : A F} {u u' : List Letter} (hx : IsTriang x u) (hy : IsTriang y u') :
    IsTriang (x * y) (u ++ u') := by
  refine isTriang_iff.2 ⟨?_, fun w hw => ?_⟩
  · rw [coeff_mul_append, hx.1, hy.1, mul_one]
    intro w₁ w₂ he h₁ _
    exact List.append_inj he (hx.le h₁).1
  · obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := exists_of_coeff_mul_ne_zero hw
    obtain ⟨l₁, e₁⟩ := hx.le h₁
    obtain ⟨l₂, e₂⟩ := hy.le h₂
    exact ⟨by simp [l₁, l₂], append_le_append_of_length_eq l₁.symm e₁ e₂⟩

theorem IsTriang.sub {x y : A F} {u : List Letter} (hx : IsTriang x u)
    (hy : ∀ w, coeff y w ≠ 0 → w.length = u.length ∧ u < w) : IsTriang (x - y) u := by
  have hyu : coeff y u = 0 := by
    by_contra h
    exact lt_irrefl _ (hy u h).2
  refine isTriang_iff.2 ⟨by rw [coeff_sub, hx.1, hyu, sub_zero], fun w hw => ?_⟩
  rw [coeff_sub] at hw
  by_cases h : coeff x w = 0
  · rw [h, zero_sub, neg_ne_zero] at hw
    exact ⟨(hy w hw).1, (hy w hw).2.le⟩
  · exact hx.le h

/-- The commutator case of the leading-word lemma. -/
theorem IsTriang.commutator {x y : A F} {v w : List Letter} (hx : IsTriang x v)
    (hy : IsTriang y w) (hvw : v ++ w < w ++ v) : IsTriang (x * y - y * x) (v ++ w) := by
  refine (hx.mul hy).sub fun z hz => ?_
  obtain ⟨hl, hle⟩ := (hy.mul hx).le hz
  exact ⟨by simp [hl, Nat.add_comm], hvw.trans_le hle⟩

/-- The twisted case of the leading-word lemma: `[v]a − a[vS]` has leading word `va` when the
first letter of `v` is not `a`. -/
theorem IsTriang.twist {x : A F} {v : List Letter} (hx : IsTriang x v) {c : Letter}
    {r : List Letter} (hv : v = c :: r) (hc : c ≠ Letter.a) :
    IsTriang (x * a F - a F * σA F x) (v ++ [Letter.a]) := by
  refine (hx.mul (isTriang_gen Letter.a)).sub fun z hz => ?_
  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := exists_of_coeff_mul_ne_zero hz
  have hw₁ : w₁ = [Letter.a] := by
    rw [← gen_a, coeff_gen] at h₁
    split_ifs at h₁ with h
    · exact h
    · exact absurd rfl h₁
  subst hw₁
  have hl : w₂.length = v.length := σA_mem_homog hx.mem_homog w₂ h₂
  refine ⟨by simp [hl], ?_⟩
  rw [hv, List.cons_append, List.singleton_append, List.cons_lt_cons_iff]
  exact Or.inl (Letter.lt_a hc)

/-! ### Cohn's twisted basic products -/

variable (F) in
/-- Cohn's interpretation of a bracketing as an element of `A` (p. 544):
`[[v][w]] = [v][w] − [w][v]` if `w ≠ a` and `[[v][w]] = [v]a − a[vS]` if `w = a`. -/
noncomputable def interp : FreeMagma Letter → A F
  | .of l => gen F l
  | .mul s t => if t = FreeMagma.of Letter.a then interp s * a F - a F * σA F (interp s)
      else interp s * interp t - interp t * interp s

@[simp] theorem interp_of (l : Letter) : interp F (.of l) = gen F l := rfl

theorem interp_mul_a (s : FreeMagma Letter) :
    interp F (s * .of Letter.a) = interp F s * a F - a F * σA F (interp F s) := by
  change interp F (FreeMagma.mul s (.of Letter.a)) = _
  rw [interp]; simp

theorem interp_mul_of_ne {s t : FreeMagma Letter} (ht : t ≠ .of Letter.a) :
    interp F (s * t) = interp F s * interp F t - interp F t * interp F s := by
  change interp F (FreeMagma.mul s t) = _
  rw [interp]; simp [ht]

/-- **Cohn p. 545 (after Širšov, Lemma 3)**: if `[u]` is a basic product, then `u` occurs in `[u]`
with coefficient `1` and all other words occurring in `[u]` precede `u`. -/
theorem isTriang_interp : ∀ {t : FreeMagma Letter}, IsCohnBasic t → IsTriang (interp F t) (word t)
  | .of l, _ => isTriang_gen l
  | .mul s t, h => by
    obtain ⟨hreg, hs, ht, -⟩ := h
    have ihs : IsTriang (interp F s) (word s) := isTriang_interp hs
    change IsTriang (interp F (s * t)) (word (s * t))
    by_cases hta : t = .of Letter.a
    · subst hta
      rw [interp_mul_a, word_mul, word_of]
      obtain ⟨c, r, hcr⟩ := List.exists_cons_of_ne_nil (word_ne_nil s)
      refine ihs.twist hcr ?_
      have hl := isRegular_iff_isLyndon.1 hreg
      rw [word_of, hcr, List.cons_append] at hl
      obtain ⟨d, -, hd⟩ := hl.exists_gt_head (by simp)
      exact ne_of_lt (hd.trans_le (Letter.le_a d))
    · rw [interp_mul_of_ne hta, word_mul]
      exact ihs.commutator (isTriang_interp ht)
        ((isRegular_iff_isLyndon.1 hreg).2 (word s) (word t) (word_ne_nil _) (word_ne_nil _) rfl)

variable (F) in
/-- The basic product `[u] ∈ A` of a regular word `u`. -/
noncomputable def bp (u : RegWord) : A F := interp F u.tree

theorem isTriang_bp (u : RegWord) : IsTriang (bp F u) u.val := by
  have := isTriang_interp (F := F) u.isCohnBasic_tree
  rwa [RegWord.word_tree] at this

variable (F) in
/-- Cohn's `U`: the set of all (twisted) basic products. -/
def U : Set (A F) := {x | ∃ t, IsCohnBasic t ∧ interp F t = x}

variable (F) in
/-- Cohn's `U₁ = U ∖ {a}`. -/
noncomputable def U₁ : Set (A F) := U F \ {a F}

theorem U_eq_range : U F = Set.range (bp F) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨RegWord.ofBasic t ht, by rw [bp, RegWord.tree_ofBasic]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.tree, u.isCohnBasic_tree, rfl⟩

/-- The regular word `a`. -/
def RegWord.a : RegWord := ⟨[Letter.a], isRegular_singleton _⟩

theorem RegWord.tree_a : RegWord.a.tree = .of Letter.a := (RegWord.eq_tree (show IsCohnBasic (FreeMagma.of Letter.a) from trivial) rfl).symm

@[simp] theorem bp_a : bp F RegWord.a = a F := by rw [bp, RegWord.tree_a]; rfl

theorem a_mem_U : a F ∈ U F := ⟨.of Letter.a, trivial, rfl⟩

/-- A nonzero element has at most one leading word. -/
theorem IsTriang.unique [Nontrivial F] {x : A F} {u u' : List Letter} (h : IsTriang x u)
    (h' : IsTriang x u') : u = u' :=
  le_antisymm (h.le (by rw [h'.1]; exact one_ne_zero)).2 (h'.le (by rw [h.1]; exact one_ne_zero)).2

theorem bp_injective [Nontrivial F] : Function.Injective (bp F) := fun u v h =>
  RegWord.ext ((isTriang_bp u).unique (h ▸ isTriang_bp v))

theorem U₁_eq [Nontrivial F] : U₁ F = bp F '' {u | u ≠ RegWord.a} := by
  ext x
  simp only [U₁, U_eq_range, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨u, rfl⟩, hu⟩
    exact ⟨u, fun h => hu (by rw [h, bp_a]), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, fun h => hu (bp_injective (h.trans (bp_a (F := F)).symm))⟩

/-! ### Basic products ending in `a` -/

/-- If `[[v]a]` is basic then `v = bⱼ aⁱ`: the basic products whose last factor is `a` are exactly
the `[bⱼ aⁱ⁺¹]`. -/
theorem word_of_isCohnBasic_mul_a : ∀ {s : FreeMagma Letter}, IsCohnBasic (s * .of Letter.a) →
    ∃ j i, word s = Letter.b j :: List.replicate i Letter.a
  | .of l, h => by
    have hl := isRegular_iff_isLyndon.1 h.1
    simp only [word_of, List.singleton_append] at hl
    obtain ⟨d, hd, hld⟩ := hl.exists_gt_head (by simp)
    simp only [List.mem_singleton] at hd
    subst hd
    change Option ℕ at l
    cases l with
    | none => exact absurd hld (lt_irrefl _)
    | some j => exact ⟨j, 0, rfl⟩
  | .mul s₁ s₂, h => by
    obtain ⟨-, hs, -, h3⟩ := h
    have h3 := cohnLE_iff.1 (h3 s₁ s₂ rfl)
    simp only [word_of] at h3
    obtain ⟨c, r, hcr⟩ := List.exists_cons_of_ne_nil (word_ne_nil s₂)
    have hca : c = Letter.a := by
      rw [hcr] at h3
      rcases lt_or_eq_of_le h3 with h3 | h3
      · rw [List.cons_lt_cons_iff] at h3
        rcases h3 with h3 | ⟨h3, -⟩
        · exact absurd h3 (not_lt_of_ge (Letter.le_a c))
        · exact h3.symm
      · simp only [List.cons.injEq] at h3
        exact h3.1.symm
    have hr : r = [] := by
      by_contra hr
      have hl := (isCohnBasic_iff.1 hs.2.2.1).isLyndon
      rw [hcr, hca] at hl
      obtain ⟨d, -, hd⟩ := hl.exists_gt_head hr
      exact not_lt_of_ge (Letter.le_a d) hd
    subst hca hr
    have hs₂ : s₂ = .of Letter.a := by
      match s₂, hcr with
      | .of l, hcr => simp only [word_of, List.cons.injEq] at hcr; rw [hcr.1]
      | .mul t₁ t₂, hcr =>
        have := congrArg List.length hcr
        simp only [word_mul', List.length_append, List.length_singleton] at this
        have := word_ne_nil t₁; have := word_ne_nil t₂
        have : (word t₁).length ≠ 0 := by simpa using word_ne_nil t₁
        have : (word t₂).length ≠ 0 := by simpa using word_ne_nil t₂
        omega
    subst hs₂
    obtain ⟨j, i, hji⟩ := word_of_isCohnBasic_mul_a hs
    refine ⟨j, i + 1, ?_⟩
    change word s₁ ++ [Letter.a] = _
    rw [hji, List.replicate_succ', List.cons_append]

end DartLean.R_205.Grade
