module

public import DartLean.Slop.FreeAlgebra.CoproductWords
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # Coproducts of finite algebras over `k^ι` (`k` Noetherian) are left coherent

K. G. Choo, K. Y. Lam and E. Luft, *On free products of rings and the coherence property*,
Algebraic K-Theory II, Lecture Notes in Math. **342**, Springer (1973), 135–143, Thm. 2.1,
mirrored to left modules and run with Bergman's *homogeneous* bases over `R₀ = k^ι` instead of
augmentations (G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer. Math. Soc. **200**
(1974) 1–32, §4, §9).

Setting (`R_79.Str`): a `k`-algebra `T` with orthogonal idempotents `E i` (`Σ E i = 1`),
letters `lv x` from two factors `fac x : Bool`, and the alternating monomials
`lv x₁ ⋯ lv xₙ · E i` (`CoprodWords.Alph.Mono`) a `k`-basis; the factor `A l` is the `k`-span of
the `E`'s and the `l`-letters, assumed to be a subalgebra.

* `π l u` (`u` a monomial not ending in an `l`-letter): the "`u`-th coordinate" of `T` as a right
  `A l`-module, `π l u (t * a) = π l u t * a`, with `t = Σ_u bas u * π l u t`.  So `T` is free as
  a right `A l`-module in the homogeneous sense (CLL Lemma 3.2: syzygies of `A l`-rows are
  generated over `T` by syzygies over `A l`).
-/

namespace DartLean

namespace R_79

open CoprodWords

variable {ι X : Type*}

section Words

variable (α : Alph ι Bool X)

/-- The factor of the last letter of a word. -/
def lastFac (w : List X) : Option Bool := w.getLast?.map α.fac

theorem lastFac_nil : lastFac α ([] : List X) = none := rfl

theorem lastFac_concat (w : List X) (x : X) : lastFac α (w ++ [x]) = some (α.fac x) := by
  simp [lastFac]

theorem lastFac_cons_cons (y z : X) (w : List X) :
    lastFac α (y :: z :: w) = lastFac α (z :: w) := by
  simp [lastFac, List.getLast?_cons_cons]

theorem lastFac_singleton (y : X) : lastFac α [y] = some (α.fac y) := by
  simp [lastFac]

/-- Validity of a word with one letter appended. -/
theorem valid_append_singleton {x : X} {j : ι} :
    ∀ {w : List X}, α.Valid (w ++ [x]) j ↔
      α.Valid w (α.src x) ∧ α.tgt x = j ∧ lastFac α w ≠ some (α.fac x)
  | [] => by simp [Alph.valid_cons, lastFac]
  | [y] => by
      simp only [List.cons_append, List.nil_append, Alph.valid_cons, Alph.valid_nil,
        Alph.start_cons, Alph.start_nil, Alph.hd_cons, Alph.hd_nil, lastFac_singleton]
      constructor
      · rintro ⟨⟨-, h1, -⟩, h2, h3⟩
        exact ⟨⟨trivial, h2, by simp⟩, h1, fun h => h3 (by simp_all)⟩
      · rintro ⟨⟨-, h2, -⟩, h1, h3⟩
        exact ⟨⟨trivial, h1, by simp⟩, h2, fun h => h3 (by simp_all)⟩
  | y :: z :: w => by
      have ih := valid_append_singleton (x := x) (j := j) (w := z :: w)
      rw [List.cons_append, Alph.valid_cons, ih, Alph.valid_cons (w := z :: w),
        lastFac_cons_cons]
      simp only [List.cons_append, Alph.start_cons, Alph.hd_cons]
      tauto

variable {α}

/-- Append a letter to a monomial. -/
def snoc (u : α.Mono) (x : X) (h1 : u.val.2 = α.src x) (h2 : lastFac α u.val.1 ≠ some (α.fac x)) :
    α.Mono :=
  ⟨(u.val.1 ++ [x], α.tgt x), (valid_append_singleton α).2 ⟨h1 ▸ u.property, rfl, h2⟩⟩

/-- A monomial not ending in an `l`-letter. -/
def NE (l : Bool) (u : α.Mono) : Prop := lastFac α u.val.1 ≠ some l

theorem snoc_ne_of_NE {l : Bool} {u v : α.Mono} {x : X} (hx : α.fac x = l) (hv : NE l v) (h1 h2) :
    snoc u x h1 h2 ≠ v := by
  rintro rfl
  exact hv (by simp [snoc, lastFac_concat, hx])

theorem snoc_inj {u v : α.Mono} {x y : X} {h1 h2 h1' h2'}
    (h : snoc u x h1 h2 = snoc v y h1' h2') : u = v ∧ x = y := by
  have h' := congrArg (fun p : α.Mono => p.val) h
  simp only [snoc, Prod.mk.injEq] at h'
  obtain ⟨hw, -⟩ := h'
  have hxy : x = y := by simpa using congrArg List.getLast? hw
  subst hxy
  refine ⟨Subtype.ext (Prod.ext (List.append_cancel_right hw) ?_), rfl⟩
  rw [h1, h1']

/-- The strip of a final `l`-letter. -/
theorem exists_strip (l : Bool) (v : α.Mono) :
    NE l v ∨ ∃ (u : α.Mono) (x : X) (_ : α.fac x = l) (h1 : u.val.2 = α.src x)
      (h2 : lastFac α u.val.1 ≠ some (α.fac x)), v = snoc u x h1 h2 := by
  by_cases h : NE l v
  · exact Or.inl h
  right
  simp only [NE, ne_eq, not_not, lastFac, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hxl⟩ := h
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hx
  have hv := v.property
  rw [hys] at hv
  obtain ⟨hv1, hv2, hv3⟩ := (valid_append_singleton α).1 hv
  refine ⟨⟨(ys, α.src x), hv1⟩, x, hxl, rfl, hv3, ?_⟩
  apply Subtype.ext
  simp only [snoc]
  rw [Prod.ext_iff]
  exact ⟨hys, hv2.symm⟩

end Words

/-! ### The structure -/

variable [DecidableEq ι] [Fintype ι]

/-- A coproduct of two `k`-algebras over `k^ι` with Bergman's homogeneous monomial basis. -/
structure Str (α : Alph ι Bool X) (k T : Type*) [CommRing k] [Ring T] [Algebra k T] where
  /-- The idempotents of `R₀ = k^ι`. -/
  E : ι → T
  /-- The letters. -/
  lv : X → T
  /-- The monomial basis. -/
  bas : Module.Basis α.Mono k T
  bas_eq : ∀ u : α.Mono, bas u = (u.val.1.map lv).prod * E u.val.2
  E_mul_E : ∀ i j, E i * E j = if i = j then E i else 0
  E_mul_lv : ∀ i x, E i * lv x = if i = α.src x then lv x else 0
  lv_mul_E : ∀ x j, lv x * E j = if j = α.tgt x then lv x else 0
  sum_E : ∑ i, E i = 1
  /-- The factors. -/
  A : Bool → Subalgebra k T
  A_eq : ∀ l, Subalgebra.toSubmodule (A l) =
    Submodule.span k (Set.range E ∪ lv '' {x | α.fac x = l})

namespace Str

variable {α : Alph ι Bool X} {k T : Type*} [CommRing k] [Ring T] [Algebra k T] (S : Str α k T)

theorem E_mem (l : Bool) (i : ι) : S.E i ∈ S.A l := by
  change S.E i ∈ Subalgebra.toSubmodule (S.A l)
  rw [S.A_eq]
  exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem lv_mem {l : Bool} {x : X} (hx : α.fac x = l) : S.lv x ∈ S.A l := by
  change S.lv x ∈ Subalgebra.toSubmodule (S.A l)
  rw [S.A_eq]
  exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)

theorem bas_mul_E (u : α.Mono) (j : ι) : S.bas u * S.E j = if j = u.val.2 then S.bas u else 0 := by
  rw [S.bas_eq, mul_assoc, S.E_mul_E]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem bas_mul_lv (u : α.Mono) (x : X) (h : u.val.2 ≠ α.src x) : S.bas u * S.lv x = 0 := by
  rw [S.bas_eq, mul_assoc, S.E_mul_lv, ite_eq_right h, mul_zero]

theorem bas_snoc (u : α.Mono) (x : X) (h1 h2) : S.bas (snoc u x h1 h2) = S.bas u * S.lv x := by
  rw [S.bas_eq, S.bas_eq]
  simp only [snoc, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]
  rw [mul_assoc, S.lv_mul_E, ite_eq_left rfl, mul_assoc, S.E_mul_lv, ite_eq_left h1]

/-! ### Coordinates -/

open scoped Classical in
/-- The coefficient of the word `(w, i)` (zero if it is not a monomial). -/
noncomputable def coefL (w : List X) (i : ι) : T →ₗ[k] k :=
  if h : α.Valid w i then S.bas.coord ⟨(w, i), h⟩ else 0

open scoped Classical in
theorem coefL_bas (w : List X) (i : ι) (v : α.Mono) :
    S.coefL w i (S.bas v) = if v.val = (w, i) then 1 else 0 := by
  unfold coefL
  split_ifs with h h' h'
  · have hv : v = ⟨(w, i), h⟩ := Subtype.ext h'
    subst hv
    simp
  · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
    intro hv
    exact h' (by rw [hv])
  · exact absurd (h' ▸ v.property : α.Valid (w, i).1 (w, i).2) h
  · rfl

/-- The `u`-th coordinate of `T` as a right `A l`-module. -/
noncomputable def π [Fintype X] (l : Bool) (u : α.Mono) : T →ₗ[k] T :=
  (S.bas.coord u).smulRight (S.E u.val.2) +
    ∑ x ∈ Finset.univ.filter (fun x => α.fac x = l ∧ α.src x = u.val.2),
      (S.coefL (u.val.1 ++ [x]) (α.tgt x)).smulRight (S.lv x)

theorem π_apply [Fintype X] (l : Bool) (u : α.Mono) (t : T) :
    S.π l u t = S.bas.repr t u • S.E u.val.2 +
      ∑ x ∈ Finset.univ.filter (fun x => α.fac x = l ∧ α.src x = u.val.2),
        S.coefL (u.val.1 ++ [x]) (α.tgt x) t • S.lv x := by
  simp [π, LinearMap.sum_apply]

theorem π_mem [Fintype X] (l : Bool) (u : α.Mono) (t : T) : S.π l u t ∈ S.A l := by
  rw [π_apply]
  refine add_mem (Subalgebra.smul_mem _ (S.E_mem l _) _) (Subalgebra.sum_mem _ fun x hx => ?_)
  exact Subalgebra.smul_mem _ (S.lv_mem (Finset.mem_filter.1 hx).2.1) _

theorem π_bas_self [Fintype X] {l : Bool} {u : α.Mono} (_hu : NE l u) : S.π l u (S.bas u) = S.E u.val.2 := by
  rw [π_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul, add_eq_left]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [coefL_bas, ite_eq_right, zero_smul]
  intro h
  have := congrArg (fun p => p.1.length) h
  simp at this

theorem π_bas_of_NE [Fintype X] {l : Bool} {u v : α.Mono} (hv : NE l v) (huv : v ≠ u) :
    S.π l u (S.bas v) = 0 := by
  rw [π_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne huv.symm, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [coefL_bas, ite_eq_right, zero_smul]
  intro h
  apply hv
  rw [show v.val.1 = u.val.1 ++ [x] from congrArg Prod.fst h, lastFac_concat,
    (Finset.mem_filter.1 hx).2.1]

open scoped Classical in
theorem π_bas_snoc [Fintype X] {l : Bool} {u v : α.Mono} (hu : NE l u) {x : X} (hx : α.fac x = l) (h1 h2) :
    S.π l u (S.bas (snoc v x h1 h2)) = if v = u then S.lv x else 0 := by
  rw [π_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (snoc_ne_of_NE hx hu _ _).symm, zero_smul,
    zero_add]
  split_ifs with hvu
  · subst hvu
    rw [Finset.sum_eq_single x]
    · rw [coefL_bas, ite_eq_left (by rfl), one_smul]
    · intro y _ hyx
      rw [coefL_bas, ite_eq_right, zero_smul]
      intro h
      apply hyx
      have := congrArg (fun p => p.1.getLast?) h
      simpa [snoc] using this.symm
    · intro hx'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, h1.symm⟩) hx'
  · refine Finset.sum_eq_zero fun y hy => ?_
    rw [coefL_bas, ite_eq_right, zero_smul]
    intro h
    apply hvu
    have hw : v.val.1 ++ [x] = u.val.1 ++ [y] := congrArg Prod.fst h
    have hxy : x = y := by simpa using congrArg List.getLast? hw
    subst hxy
    exact Subtype.ext (Prod.ext (List.append_cancel_right hw)
      (by rw [h1, (Finset.mem_filter.1 hy).2.2]))

/-! ### `T` as a right `A l`-module -/

open scoped Classical in
theorem π_bas_mul [Fintype X] {l : Bool} {u v : α.Mono} (hu : NE l u) (hv : NE l v) {a : T}
    (ha : a ∈ S.A l) : S.π l v (S.bas u * a) = if u = v then S.E u.val.2 * a else 0 := by
  change a ∈ Subalgebra.toSubmodule (S.A l) at ha
  rw [S.A_eq] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨j, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [bas_mul_E, S.E_mul_E]
      by_cases hj : j = u.val.2
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases huv : u = v
        · subst huv; rw [ite_eq_left rfl, π_bas_self S hu]
        · rw [ite_eq_right huv, π_bas_of_NE S hu huv]
      · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), map_zero]
        split_ifs <;> rfl
    · have hx' : α.fac x = l := hx
      by_cases h1 : u.val.2 = α.src x
      · have h2 : lastFac α u.val.1 ≠ some (α.fac x) := by rw [hx']; exact hu
        rw [← bas_snoc S u x h1 h2, π_bas_snoc S hv hx', S.E_mul_lv, ite_eq_left h1]
      · rw [bas_mul_lv S u x h1, map_zero, S.E_mul_lv, ite_eq_right h1]
        split_ifs <;> rfl
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add, map_add, ha, hb]
    split_ifs <;> simp [mul_add]
  | smul c a _ ha =>
    rw [mul_smul_comm, map_smul, ha]
    split_ifs <;> simp

theorem exists_decomp (l : Bool) (w : α.Mono) :
    ∃ u : α.Mono, ∃ b : T, NE l u ∧ b ∈ S.A l ∧ S.E u.val.2 * b = b ∧ S.bas w = S.bas u * b := by
  rcases exists_strip l w with hw | ⟨u, x, hx, h1, h2, rfl⟩
  · refine ⟨w, S.E w.val.2, hw, S.E_mem l _, by rw [S.E_mul_E, ite_eq_left rfl], ?_⟩
    rw [bas_mul_E, ite_eq_left rfl]
  · refine ⟨u, S.lv x, fun h => ?_, S.lv_mem hx, by rw [S.E_mul_lv, ite_eq_left h1], bas_snoc S _ _ _ _⟩
    exact h2 (by rw [hx]; exact h)

/-- The monomial obtained by stripping a final `l`-letter. -/
noncomputable def strip (l : Bool) (w : α.Mono) : α.Mono := (S.exists_decomp l w).choose

/-- The stripped letter (or `E i`). -/
noncomputable def stripB (l : Bool) (w : α.Mono) : T := (S.exists_decomp l w).choose_spec.choose

theorem strip_spec (l : Bool) (w : α.Mono) :
    NE l (S.strip l w) ∧ S.stripB l w ∈ S.A l ∧ S.E (S.strip l w).val.2 * S.stripB l w =
      S.stripB l w ∧ S.bas w = S.bas (S.strip l w) * S.stripB l w :=
  (S.exists_decomp l w).choose_spec.choose_spec

open scoped Classical in
theorem π_bas [Fintype X] {l : Bool} {v : α.Mono} (hv : NE l v) (w : α.Mono) :
    S.π l v (S.bas w) = if S.strip l w = v then S.stripB l w else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := S.strip_spec l w
  rw [h4, π_bas_mul S h1 hv h2, h3]

/-- **`π l v` is right `A l`-linear.** -/
theorem π_mul [Fintype X] {l : Bool} {v : α.Mono} (hv : NE l v) (t : T) {a : T} (ha : a ∈ S.A l) :
    S.π l v (t * a) = S.π l v t * a := by
  have key : ∀ w, S.π l v (S.bas w * a) = S.π l v (S.bas w) * a := by
    intro w
    obtain ⟨h1, h2, h3, h4⟩ := S.strip_spec l w
    rw [h4, mul_assoc, π_bas_mul S h1 hv (Subalgebra.mul_mem _ h2 ha), π_bas_mul S h1 hv h2]
    split_ifs <;> simp [mul_assoc]
  have := S.bas.ext (f₁ := S.π l v ∘ₗ LinearMap.mulRight k a)
    (f₂ := LinearMap.mulRight k a ∘ₗ S.π l v) (fun w => by simpa using key w)
  simpa using LinearMap.congr_fun this t

/-- **Reconstruction**: `t = Σ_{v ∈ F} bas v * π l v t` once `F` contains the strips of the
support of `t`. -/
theorem sum_bas_mul_π [Fintype X] (l : Bool) (F : Finset α.Mono) (hF : ∀ v ∈ F, NE l v) (t : T)
    (ht : ∀ w ∈ (S.bas.repr t).support, S.strip l w ∈ F) :
    ∑ v ∈ F, S.bas v * S.π l v t = t := by
  have hbas : ∀ w, S.strip l w ∈ F → ∑ v ∈ F, S.bas v * S.π l v (S.bas w) = S.bas w := by
    intro w hw
    rw [Finset.sum_eq_single (S.strip l w)]
    · rw [π_bas S (hF _ hw), ite_eq_left rfl, ← (S.strip_spec l w).2.2.2]
    · intro v hvF hne
      rw [π_bas S (hF _ hvF), ite_eq_right (Ne.symm hne), mul_zero]
    · intro h; exact absurd hw h
  conv_rhs => rw [← S.bas.linearCombination_repr t]
  conv_lhs => rw [← S.bas.linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Finset.smul_sum, hbas w (ht w hw)]

/-! ### Choo–Lam–Luft Lemma 3.2: `A l`-rows -/

theorem A_fg [Finite X] (l : Bool) : (Subalgebra.toSubmodule (S.A l)).FG := by
  rw [S.A_eq]
  refine Submodule.fg_span ((Set.finite_range _).union ((Set.toFinite _).image _))

theorem isNoetherianRing_A [Finite X] [IsNoetherianRing k] (l : Bool) : IsNoetherianRing (S.A l) := by
  have : Module.Finite k (Subalgebra.toSubmodule (S.A l)) := Module.Finite.of_fg (S.A_fg l)
  have : Module.Finite k (S.A l) := this
  exact IsNoetherianRing.of_finite k (S.A l)

open scoped Classical in
/-- A finite set of monomials containing the `l`-strips of the supports of finitely many
elements. -/
noncomputable def cover (l : Bool) (Q : Finset T) : Finset α.Mono :=
  Q.biUnion fun t => (S.bas.repr t).support.image (S.strip l)

open scoped Classical in
theorem cover_NE (l : Bool) (Q : Finset T) : ∀ v ∈ S.cover l Q, NE l v := by
  intro v hv
  obtain ⟨t, -, hv⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
  exact (S.strip_spec l w).1

open scoped Classical in
theorem sum_cover [Fintype X] (l : Bool) (Q : Finset T) {t : T} (ht : t ∈ Q) :
    ∑ v ∈ S.cover l Q, S.bas v * S.π l v t = t :=
  S.sum_bas_mul_π l _ (S.cover_NE l Q) t fun _ hw =>
    Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ hw⟩

variable {J Ix : Type*}

open scoped Classical in
/-- Vector reconstruction. -/
theorem sum_cover_vec [Fintype X] [Fintype Ix] (l : Bool) (x : Ix → T) :
    ∑ v ∈ S.cover l (Finset.univ.image x), S.bas v • (fun i => S.π l v (x i)) = x := by
  classical
  funext i
  rw [Finset.sum_apply]
  exact S.sum_cover l _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem coe_mem_span_of_mem_span {l : Bool} {Z : Set (Ix → S.A l)} {y : Ix → S.A l}
    (hy : y ∈ Submodule.span (S.A l) Z) :
    (fun i => (y i : T)) ∈ Submodule.span T ((fun z : Ix → S.A l => fun i => (z i : T)) '' Z) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a y _ hy =>
    have : (fun i => ((a • y) i : T)) = (a : T) • fun i => (y i : T) := by
      funext i; simp
    rw [this]
    exact Submodule.smul_mem _ _ hy

/-- **Choo–Lam–Luft Lemma 3.2** (homogeneous form): the syzygies over `T` of finitely many
vectors with entries in a factor `A l` are finitely generated. -/
theorem fg_ker_of_mem_A [Finite X] [Fintype Ix] [IsNoetherianRing k] (l : Bool) (g : Ix → J → T)
    (hg : ∀ i j, g i j ∈ S.A l) : (LinearMap.ker (Fintype.linearCombination T g)).FG := by
  classical
  have := Fintype.ofFinite X
  have := S.isNoetherianRing_A l
  set g' : Ix → J → S.A l := fun i j => ⟨g i j, hg i j⟩
  obtain ⟨Z, hZ⟩ := (IsNoetherian.noetherian
    (LinearMap.ker (Fintype.linearCombination (S.A l) g')))
  set coe : (Ix → S.A l) → (Ix → T) := fun z i => (z i : T)
  have hcoe_ker : ∀ z ∈ LinearMap.ker (Fintype.linearCombination (S.A l) g'),
      coe z ∈ LinearMap.ker (Fintype.linearCombination T g) := by
    intro z hz
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hz ⊢
    funext j
    have := congrFun hz j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    simpa [coe, g'] using congrArg Subtype.val this
  refine ⟨Z.image coe, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (by simpa using hx)
    exact hcoe_ker z (hZ ▸ Submodule.subset_span hz)
  · intro x hx
    rw [← S.sum_cover_vec l x]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    have hvNE := S.cover_NE l _ v hv
    set y : Ix → S.A l := fun i => ⟨S.π l v (x i), S.π_mem l v (x i)⟩
    have hy : y ∈ LinearMap.ker (Fintype.linearCombination (S.A l) g') := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      funext j
      apply Subtype.ext
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hx
      have hxj := congrFun hx j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hxj ⊢
      simp only [y, g', AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
        ZeroMemClass.coe_zero]
      rw [← map_zero (S.π l v), ← hxj, map_sum]
      exact Finset.sum_congr rfl fun i _ => (S.π_mul hvNE _ (hg i j)).symm
    rw [← hZ] at hy
    have := S.coe_mem_span_of_mem_span hy
    rw [Finset.coe_image]
    exact this

/-! ### Choo–Lam–Luft Lemma 3.3 -/

/-- `R₀ = k^ι`, the `k`-span of the idempotents. -/
def R0 : Submodule k T := Submodule.span k (Set.range S.E)

theorem π_vec_mem_span [Fintype X] [Finite Ix] {l : Bool} (g : Ix → J → T) (hg : ∀ i j, g i j ∈ S.A l) {v : α.Mono}
    (hv : NE l v) {d : J → T} (hd : d ∈ Submodule.span T (Set.range g)) :
    (fun j => S.π l v (d j)) ∈ Submodule.span T (Set.range g) := by
  have := Fintype.ofFinite Ix
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun T).1 hd
  have : (fun j => S.π l v ((∑ i, c i • g i) j)) = ∑ i, S.π l v (c i) • g i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => S.π_mul hv _ (hg i j)
  rw [this]
  exact (Submodule.mem_span_range_iff_exists_fun T).2 ⟨_, rfl⟩

theorem coefL_eq_zero_of_len {t : T} {w : List X} {i : ι}
    (h : ∀ u ∈ (S.bas.repr t).support, u.len < w.length) : S.coefL w i t = 0 := by
  unfold coefL
  split_ifs with hv
  · rw [Module.Basis.coord_apply]
    by_contra hne
    have := h _ (Finsupp.mem_support_iff.2 hne)
    simp at this
  · rfl

/-- The top-monomial step of CLL Lemma 3.3. -/
theorem top_mem_span [Finite X] [Finite Ix] {l : Bool} (g : Ix → J → T) (hg : ∀ i j, g i j ∈ S.A l)
    (K : Set (J → T)) (M : Submodule T (J → T)) (hgM : Submodule.span T (Set.range g) ≤ M)
    (hK : ∀ v : J → T, (∀ j, v j ∈ S.R0) → v ∈ M → v ∈ Submodule.span T K)
    {d : J → T} (hd : d ∈ Submodule.span T (Set.range g)) {w : α.Mono} (hw : NE l w)
    (hmax : ∀ j, ∀ u ∈ (S.bas.repr (d j)).support, u.len ≤ w.len) :
    (fun j => S.bas.repr (d j) w • S.bas w) ∈ Submodule.span T K := by
  have := Fintype.ofFinite X
  have hπ : ∀ j, S.π l w (d j) = S.bas.repr (d j) w • S.E w.val.2 := by
    intro j
    rw [π_apply, add_eq_left]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [S.coefL_eq_zero_of_len (fun u hu => ?_), zero_smul]
    have := hmax j u hu
    simp only [List.length_append, List.length_singleton]
    change u.len < w.len + 1
    omega
  have hv : (fun j => S.π l w (d j)) ∈ Submodule.span T K := by
    refine hK _ (fun j => ?_) (hgM (S.π_vec_mem_span g hg hw hd))
    rw [hπ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have := Submodule.smul_mem _ (S.bas w) hv
  convert this using 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, hπ, mul_smul_comm, bas_mul_E, ite_true]

/-- **Choo–Lam–Luft Lemma 3.3** (homogeneous form). -/
theorem inf_le_span [Finite X] [Finite J] {Ia Ib : Type*} [Finite Ia] [Finite Ib] (gA : Ia → J → T)
    (gB : Ib → J → T) (hA : ∀ i j, gA i j ∈ S.A true) (hB : ∀ i j, gB i j ∈ S.A false)
    (K : Set (J → T)) (hKA : K ⊆ Submodule.span T (Set.range gA))
    (hKB : K ⊆ Submodule.span T (Set.range gB))
    (hK : ∀ v : J → T, (∀ j, v j ∈ S.R0) →
      v ∈ Submodule.span T (Set.range gA) ⊔ Submodule.span T (Set.range gB) →
      v ∈ Submodule.span T K) :
    Submodule.span T (Set.range gA) ⊓ Submodule.span T (Set.range gB) ≤
      Submodule.span T K := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite X
  set MA := Submodule.span T (Set.range gA)
  set MB := Submodule.span T (Set.range gB)
  have hKA' : Submodule.span T K ≤ MA := Submodule.span_le.2 hKA
  have hKB' : Submodule.span T K ≤ MB := Submodule.span_le.2 hKB
  suffices H : ∀ n, ∀ d ∈ MA ⊓ MB, ∑ j, (S.bas.repr (d j)).support.card = n →
      d ∈ Submodule.span T K from fun d hd => H _ d hd rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hd hn
  set Sup := Finset.univ.biUnion fun j => (S.bas.repr (d j)).support
  rcases Sup.eq_empty_or_nonempty with h0 | hne
  · have : d = 0 := by
      funext j
      have : (S.bas.repr (d j)).support = ∅ :=
        Finset.subset_empty.1 (h0 ▸ Finset.subset_biUnion_of_mem
          (fun j => (S.bas.repr (d j)).support) (Finset.mem_univ j))
      rw [Finsupp.support_eq_empty, map_eq_zero_iff _ S.bas.repr.injective] at this
      exact this
    rw [this]; exact zero_mem _
  obtain ⟨w, hwS, hwmax⟩ := Sup.exists_max_image (fun u => u.len) hne
  have hmax : ∀ j, ∀ u ∈ (S.bas.repr (d j)).support, u.len ≤ w.len := fun j u hu =>
    hwmax u (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hu⟩)
  set top : J → T := fun j => S.bas.repr (d j) w • S.bas w
  have htop : top ∈ Submodule.span T K := by
    by_cases hl : lastFac α w.val.1 = some true
    · have hw : NE false w := by
        change lastFac α w.val.1 ≠ some false; rw [hl]; simp
      exact S.top_mem_span gB hB K (MA ⊔ MB) le_sup_right hK hd.2 hw hmax
    · exact S.top_mem_span gA hA K (MA ⊔ MB) le_sup_left hK hd.1 hl hmax
  have hd' : d - top ∈ MA ⊓ MB :=
    sub_mem hd ⟨hKA' htop, hKB' htop⟩
  have hsupp : ∀ j, (S.bas.repr ((d - top) j)).support ⊆ (S.bas.repr (d j)).support.erase w := by
    intro j u hu
    have hu' := Finsupp.mem_support_iff.1 hu
    simp only [top, Pi.sub_apply, map_sub, map_smul, Module.Basis.repr_self,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hu'
    by_cases huw : u = w
    · subst huw; simp at hu'
    · rw [Finsupp.single_eq_of_ne huw] at hu'
      exact Finset.mem_erase.2 ⟨huw, Finsupp.mem_support_iff.2 (by simpa using hu')⟩
  obtain ⟨j0, -, hj0⟩ := Finset.mem_biUnion.1 hwS
  have hlt : ∑ j, (S.bas.repr ((d - top) j)).support.card < n := by
    rw [← hn]
    refine Finset.sum_lt_sum (fun j _ => (Finset.card_le_card (hsupp j)).trans
      (Finset.card_erase_le)) ⟨j0, Finset.mem_univ _, ?_⟩
    exact (Finset.card_le_card (hsupp j0)).trans_lt (Finset.card_erase_lt_of_mem hj0)
  have := ih _ hlt (d - top) hd' rfl
  simpa using add_mem this htop

/-! ### Choo–Lam–Luft §4: homogeneous rows give finitely presented submodules -/

theorem R0_le_A (l : Bool) : S.R0 ≤ Subalgebra.toSubmodule (S.A l) :=
  Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact S.E_mem l i)

/-- The `R₀`-vectors of a submodule of `Tᴶ` are spanned by finitely many of them. -/
theorem exists_R0_gens [Finite J] [IsNoetherianRing k] (M : Submodule T (J → T)) :
    ∃ SK : Finset (J → T), (SK : Set (J → T)) ⊆ M ∧ (∀ κ ∈ SK, ∀ j, κ j ∈ S.R0) ∧
      ∀ v : J → T, (∀ j, v j ∈ S.R0) → v ∈ M → v ∈ Submodule.span T (SK : Set (J → T)) := by
  classical
  set Rv : Submodule k (J → T) := ⨅ j, S.R0.comap (LinearMap.proj j)
  set K0 : Submodule k (J → T) := M.restrictScalars k ⊓ Rv
  set f : (J → ι → k) →ₗ[k] (J → T) :=
    LinearMap.pi fun j => Fintype.linearCombination k S.E ∘ₗ LinearMap.proj j
  have hRv : ∀ v, v ∈ Rv ↔ ∀ j, v j ∈ S.R0 := by
    intro v; simp [Rv, Submodule.mem_iInf]
  have hK0 : K0 ≤ LinearMap.range f := by
    intro v hv
    have h := (hRv v).1 hv.2
    choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (h j)
    exact ⟨c, by funext j; simp [f, Fintype.linearCombination_apply, hc]⟩
  have hfg : K0.FG := by
    rw [← Submodule.map_comap_eq_self hK0]
    exact (IsNoetherian.noetherian _).map _
  obtain ⟨SK, hSK⟩ := hfg
  have hmem : ∀ κ ∈ SK, κ ∈ K0 := fun κ hκ => hSK ▸ Submodule.subset_span hκ
  refine ⟨SK, fun κ hκ => (hmem κ hκ).1, fun κ hκ => (hRv κ).1 (hmem κ hκ).2, ?_⟩
  intro v hv hvM
  have : v ∈ K0 := ⟨hvM, (hRv v).2 hv⟩
  rw [← hSK] at this
  exact Submodule.span_le_restrictScalars k T _ this

/-- Extension by zero from the left summand. -/
def extL (Ia Ib : Type*) : (Ia → T) →ₗ[T] (Ia ⊕ Ib → T) :=
  LinearMap.pi fun s => Sum.rec (fun i => LinearMap.proj i) (fun _ => 0) s

/-- Extension by zero from the right summand. -/
def extR (Ia Ib : Type*) : (Ib → T) →ₗ[T] (Ia ⊕ Ib → T) :=
  LinearMap.pi fun s => Sum.rec (fun _ => 0) (fun i => LinearMap.proj i) s

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem extL_inl {Ia Ib : Type*} (y : Ia → T) (i : Ia) :
    extL (T := T) Ia Ib y (.inl i) = y i := rfl
omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem extL_inr {Ia Ib : Type*} (y : Ia → T) (i : Ib) :
    extL (T := T) Ia Ib y (.inr i) = 0 := rfl
omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem extR_inl {Ia Ib : Type*} (y : Ib → T) (i : Ia) :
    extR (T := T) Ia Ib y (.inl i) = 0 := rfl
omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem extR_inr {Ia Ib : Type*} (y : Ib → T) (i : Ib) :
    extR (T := T) Ia Ib y (.inr i) = y i := rfl

/-- **Choo–Lam–Luft Thm 2.1, homogeneous rows**: a submodule of `Tᴶ` spanned by finitely many
vectors, each with all entries in one factor, is finitely presented. -/
theorem finitePresentation_of_homog [Finite X] [Finite J] [IsNoetherianRing k] {I : Type*} [Finite I]
    (g : I → J → T) (lab : I → Bool) (hg : ∀ i j, g i j ∈ S.A (lab i)) :
    Module.FinitePresentation T (Submodule.span T (Set.range g)) := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite I
  have := Fintype.ofFinite X
  set M := Submodule.span T (Set.range g)
  obtain ⟨SK, hSKM, hSKR, hSK⟩ := S.exists_R0_gens M
  -- the two families
  set Ia := {i // lab i = true} ⊕ SK
  set Ib := {i // lab i = false} ⊕ SK
  set gA : Ia → J → T := Sum.elim (fun i => g i.val) (fun κ => κ.val)
  set gB : Ib → J → T := Sum.elim (fun i => g i.val) (fun κ => κ.val)
  have hR0 : ∀ l, ∀ κ ∈ SK, ∀ j, κ j ∈ S.A l := fun l κ hκ j => S.R0_le_A l (hSKR κ hκ j)
  have hA : ∀ i j, gA i j ∈ S.A true := by
    rintro (⟨i, hi⟩ | ⟨κ, hκ⟩) j
    · simpa [gA, hi] using hg i j
    · exact hR0 true κ hκ j
  have hB : ∀ i j, gB i j ∈ S.A false := by
    rintro (⟨i, hi⟩ | ⟨κ, hκ⟩) j
    · simpa [gB, hi] using hg i j
    · exact hR0 false κ hκ j
  set G : Ia ⊕ Ib → J → T := Sum.elim gA gB
  have hGM : ∀ s, G s ∈ M := by
    rintro ((⟨i, -⟩ | ⟨κ, hκ⟩) | (⟨i, -⟩ | ⟨κ, hκ⟩))
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact hSKM hκ
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact hSKM hκ
  have hspan : Submodule.span T (Set.range G) = M := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨s, rfl⟩; exact hGM s
    · rintro _ ⟨i, rfl⟩
      cases h : lab i
      · exact Submodule.subset_span ⟨.inr (.inl ⟨i, h⟩), rfl⟩
      · exact Submodule.subset_span ⟨.inl (.inl ⟨i, h⟩), rfl⟩
  set MA := Submodule.span T (Set.range gA)
  set MB := Submodule.span T (Set.range gB)
  have hMA : MA ≤ M := Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hGM (.inl s))
  have hMB : MB ≤ M := Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hGM (.inr s))
  have hcap : MA ⊓ MB ≤ Submodule.span T (SK : Set (J → T)) :=
    S.inf_le_span gA gB hA hB _
      (fun κ hκ => Submodule.subset_span ⟨.inr ⟨κ, hκ⟩, rfl⟩)
      (fun κ hκ => Submodule.subset_span ⟨.inr ⟨κ, hκ⟩, rfl⟩)
      (fun v hv hvM => hSK v hv (sup_le hMA hMB hvM))
  -- the presentation
  set Φ := Fintype.linearCombination T G
  set ζ : SK → (Ia ⊕ Ib → T) := fun κ =>
    extL Ia Ib (Pi.single (.inr κ) 1) - extR Ia Ib (Pi.single (.inr κ) 1)
  set N : Submodule T (Ia ⊕ Ib → T) :=
    (LinearMap.ker (Fintype.linearCombination T gA)).map (extL Ia Ib) ⊔
      (LinearMap.ker (Fintype.linearCombination T gB)).map (extR Ia Ib) ⊔
      Submodule.span T (Set.range ζ)
  have hΦ : ∀ x, Φ x = Fintype.linearCombination T gA (fun i => x (.inl i)) +
      Fintype.linearCombination T gB (fun i => x (.inr i)) := by
    intro x
    simp [Φ, G, Fintype.linearCombination_apply, Fintype.sum_sum_type]
  have hker : LinearMap.ker Φ = N := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, hΦ] at hx
      set y : Ia → T := fun i => x (.inl i)
      set z : Ib → T := fun i => x (.inr i)
      set d := Fintype.linearCombination T gA y
      have hdA : d ∈ MA :=
        (Submodule.mem_span_range_iff_exists_fun T).2 ⟨y, by simp [d, Fintype.linearCombination_apply]⟩
      have hdB : d ∈ MB := by
        have : d = -Fintype.linearCombination T gB z := eq_neg_of_add_eq_zero_left hx
        rw [this]
        exact neg_mem ((Submodule.mem_span_range_iff_exists_fun T).2
          ⟨z, by simp [Fintype.linearCombination_apply]⟩)
      have hd := hcap ⟨hdA, hdB⟩
      rw [Submodule.mem_span_finset] at hd
      obtain ⟨w, -, hw⟩ := hd
      set wA : Ia → T := Sum.elim 0 (fun κ => w κ.val)
      set wB : Ib → T := Sum.elim 0 (fun κ => w κ.val)
      have hwA : Fintype.linearCombination T gA wA = d := by
        rw [← hw, Fintype.linearCombination_apply, Fintype.sum_sum_type]
        simpa [wA, gA] using (Finset.sum_coe_sort SK fun κ => w κ • κ)
      have hwB : Fintype.linearCombination T gB wB = d := by
        rw [← hw, Fintype.linearCombination_apply, Fintype.sum_sum_type]
        simpa [wB, gB] using (Finset.sum_coe_sort SK fun κ => w κ • κ)
      have h1 : y - wA ∈ LinearMap.ker (Fintype.linearCombination T gA) := by
        rw [LinearMap.mem_ker, map_sub, hwA, sub_self]
      have h2 : z + wB ∈ LinearMap.ker (Fintype.linearCombination T gB) := by
        rw [LinearMap.mem_ker, map_add, hwB]
        rw [add_comm]; exact hx
      have h3 : ∑ κ : SK, w κ.val • ζ κ ∈ Submodule.span T (Set.range ζ) :=
        Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, rfl⟩)
      have hζA : ∀ κ : SK, (∑ κ' : SK, w κ'.val • ζ κ') (.inl (.inr κ)) = w κ.val := by
        intro κ
        rw [Finset.sum_apply, Finset.sum_eq_single κ]
        · simp [ζ]
        · intro b _ hb
          have hne : (Sum.inr κ : Ia) ≠ Sum.inr b := fun e => hb (Sum.inr_injective e).symm
          simp [ζ, Pi.single_eq_of_ne hne]
        · simp
      have hζB : ∀ κ : SK, (∑ κ' : SK, w κ'.val • ζ κ') (.inr (.inr κ)) = -w κ.val := by
        intro κ
        rw [Finset.sum_apply, Finset.sum_eq_single κ]
        · simp [ζ]
        · intro b _ hb
          have hne : (Sum.inr κ : Ib) ≠ Sum.inr b := fun e => hb (Sum.inr_injective e).symm
          simp [ζ, Pi.single_eq_of_ne hne]
        · simp
      have hx' : x = extL Ia Ib (y - wA) + extR Ia Ib (z + wB) + ∑ κ : SK, w κ.val • ζ κ := by
        funext s
        rcases s with (i | κ) | (i | κ)
        · simp [y, wA, ζ, Finset.sum_apply]
        · rw [Pi.add_apply, hζA]
          simp [y, wA]
        · simp [z, wB, ζ, Finset.sum_apply]
        · rw [Pi.add_apply, hζB]
          simp [z, wB]
      rw [hx']
      exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_map_of_mem h1))) (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_map_of_mem h2)))) (Submodule.mem_sup_right h3)
    · refine sup_le (sup_le ?_ ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        rw [LinearMap.mem_ker, hΦ]
        change Fintype.linearCombination T gA y + Fintype.linearCombination T gB 0 = 0
        rw [map_zero, add_zero]; exact hy
      · rintro _ ⟨y, hy, rfl⟩
        rw [LinearMap.mem_ker, hΦ]
        change Fintype.linearCombination T gA 0 + Fintype.linearCombination T gB y = 0
        rw [map_zero, zero_add]; exact hy
      · rw [Submodule.span_le]
        rintro _ ⟨κ, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ]
        simp only [Pi.sub_apply, extL_inl, Pi.single_apply, extR_inl, sub_zero,
          Fintype.linearCombination_apply, ite_smul, one_smul, zero_smul, extL_inr, extR_inr,
          zero_sub, neg_smul, Finset.sum_neg_distrib, gA, ζ, gB]
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
  have hNfg : N.FG :=
    ((S.fg_ker_of_mem_A true gA hA).map _ |>.sup ((S.fg_ker_of_mem_A false gB hB).map _)).sup
      (Submodule.fg_span (Set.finite_range ζ))
  have hsurj : Function.Surjective (Φ.codRestrict M fun x => by
      rw [← hspan, Fintype.linearCombination_apply]
      exact (Submodule.mem_span_range_iff_exists_fun T).2 ⟨_, rfl⟩) := by
    rintro ⟨m, hm⟩
    rw [← hspan] at hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T).1 hm
    exact ⟨c, Subtype.ext (by simp [Φ, Fintype.linearCombination_apply, hc])⟩
  refine Module.finitePresentation_of_free_of_surjective _ hsurj ?_
  rw [LinearMap.ker_codRestrict, hker]
  exact hNfg

end Str

/-! ### Higman's linearization trick -/

section Higman

variable {T : Type*} [Ring T] {I J : Type*}

/-- The transvection `x ↦ x + x(none) • h` of `T^{Option J}`. -/
def transv (h : Option J → T) : (Option J → T) →ₗ[T] (Option J → T) where
  toFun x := x + x none • h
  map_add' x y := by
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
    abel
  map_smul' c x := by
    funext o
    simp [mul_add, mul_assoc]

/-- The transvection as a linear equivalence (`h none = 0`). -/
def transvEquiv (h : Option J → T) (h0 : h none = 0) : (Option J → T) ≃ₗ[T] (Option J → T) :=
  LinearEquiv.ofLinearMap (transv h) (transv (-h))
    (by
      ext x o
      simp [transv, h0])
    (by
      ext x o
      simp [transv, h0])

/-- The extended family: `(tᵢ, sᵢ)` and `(1, -h)`. -/
def extFam (s : I → J → T) (t : I → T) (h : J → T) : Option I → Option J → T
  | none => fun o => o.elim 1 fun j => -h j
  | some i => fun o => o.elim (t i) (s i)

/-- **Higman's trick**: `span {sᵢ + tᵢ • h}` is finitely presented once the extended family
`(tᵢ, sᵢ), (1, -h)` in `T^{Option J}` spans a finitely presented submodule. -/
theorem finitePresentation_of_extFam (s : I → J → T) (t : I → T) (h : J → T)
    (H : Module.FinitePresentation T (Submodule.span T (Set.range (extFam s t h)))) :
    Module.FinitePresentation T (Submodule.span T (Set.range fun i => s i + t i • h)) := by
  classical
  set hh : Option J → T := fun o => o.elim 0 h
  set e := transvEquiv hh rfl
  set P := Submodule.span T (Set.range (extFam s t h))
  set P' := P.map (e : (Option J → T) →ₗ[T] (Option J → T))
  have hP' : Module.FinitePresentation T P' :=
    Module.FinitePresentation.of_equiv (e.submoduleMap P)
  set π0 : (Option J → T) →ₗ[T] (J → T) := LinearMap.funLeft T T Option.some
  have he_none : e (extFam s t h none) = Pi.single none 1 := by
    funext o
    cases o <;> simp [e, transvEquiv, transv, extFam, hh]
  have he_some : ∀ i, π0 (e (extFam s t h (some i))) = s i + t i • h := by
    intro i; funext j
    simp [π0, e, transvEquiv, transv, extFam, hh]
  have hsingle : Pi.single none 1 ∈ P' :=
    he_none ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨none, rfl⟩)
  set f := π0.submoduleMap P'
  have hker : LinearMap.ker f = Submodule.span T {⟨Pi.single none 1, hsingle⟩} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx' : ∀ j, (x : Option J → T) (some j) = 0 := fun j => by
        have := congrArg (fun y : ↥(P'.map π0) => (y : J → T) j) hx
        simpa [f, π0] using this
      rw [Submodule.mem_span_singleton]
      refine ⟨(x : Option J → T) none, Subtype.ext ?_⟩
      funext o
      cases o <;> simp [hx']
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      apply Subtype.ext
      funext j
      simp [f, π0]
  have hQ : Module.FinitePresentation T (P'.map π0) :=
    Module.finitePresentation_of_surjective f (π0.submoduleMap_surjective P')
      (hker ▸ Submodule.fg_span_singleton _)
  have heq : P'.map π0 = Submodule.span T (Set.range fun i => s i + t i • h) := by
    simp only [P', P, Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none =>
        simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, he_none]
        rw [SetLike.mem_coe, show π0 (Pi.single none 1) = 0 from by funext j; simp [π0]]
        exact zero_mem _
      | some i =>
        simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, he_some]
        exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨some i, by simp [he_some]⟩
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofEq _ _ heq)

end Higman

/-! ### Linearization and the main theorem -/

namespace Str

variable {α : Alph ι Bool X} {k T : Type*} [CommRing k] [Ring T] [Algebra k T] (S : Str α k T)

/-- Support of an element. -/
noncomputable def supp (t : T) : Finset α.Mono := (S.bas.repr t).support

theorem expand (t : T) : ∑ u ∈ S.supp t, S.bas.repr t u • S.bas u = t := by
  conv_rhs => rw [← S.bas.linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

theorem supp_sum_subset (F : Finset α.Mono) (c : α.Mono → k) :
    S.supp (∑ u ∈ F, c u • S.bas u) ⊆ F := by
  classical
  intro v hv
  by_contra hvF
  apply Finsupp.mem_support_iff.1 hv
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun u hu => by
    rw [Finsupp.single_eq_of_ne (fun h : v = u => hvF (by rw [h]; exact hu)), mul_zero]

theorem bas_nil (i : ι) : S.bas ⟨([], i), trivial⟩ = S.E i := by
  rw [S.bas_eq]; simp

theorem bas_single (x : X) (h) : S.bas ⟨([x], α.tgt x), h⟩ = S.lv x := by
  rw [S.bas_eq]; simp [S.lv_mul_E]

theorem bas_cons_tail {u : α.Mono} {x : X} {w : List X} (hu : u.val.1 = x :: w) :
    S.bas u = S.lv x * S.bas u.tail := by
  rw [S.bas_eq, S.bas_eq]
  simp [Alph.Mono.tail, hu, mul_assoc]

/-- A monomial of length `≤ 1` lies in the factor of its letter. -/
theorem bas_mem_A {u : α.Mono} {l : Bool} (hlen : u.len ≤ 1)
    (hfac : u.val.1 = [] ∨ α.hd u.val.1 = some l) : S.bas u ∈ S.A l := by
  obtain ⟨⟨w, i⟩, hv⟩ := u
  rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
  · rw [bas_nil]; exact S.E_mem l i
  · have hi : i = α.tgt x := by
      have := ((α.valid_cons).1 hv).2.1; simpa using this.symm
    subst hi
    rw [bas_single]
    rcases hfac with h | h
    · simp at h
    · exact S.lv_mem (by simpa using h)
  · change (x :: y :: w).length ≤ 1 at hlen
    simp at hlen

/-- The measure `Σ len²` of the support. -/
noncomputable def ν (t : T) : ℕ := ∑ u ∈ S.supp t, u.len ^ 2

theorem ν_le {t : T} {F : Finset α.Mono} (h : S.supp t ⊆ F) : S.ν t ≤ ∑ u ∈ F, u.len ^ 2 :=
  Finset.sum_le_sum_of_subset h

theorem ν_zero : S.ν 0 = 0 := by simp [ν, supp]

theorem ν_neg (t : T) : S.ν (-t) = S.ν t := by simp [ν, supp]

theorem ν_eq_zero {t : T} (h : ∀ u ∈ S.supp t, u.len = 0) : S.ν t = 0 :=
  Finset.sum_eq_zero fun u hu => by rw [h u hu]; rfl

theorem supp_one : ∀ u ∈ S.supp 1, u.len = 0 := by
  classical
  set nilM : ι → α.Mono := fun i => ⟨([], i), trivial⟩
  have hinj : Function.Injective nilM := fun a b h => by
    have := congrArg (fun p : α.Mono => p.val.2) h
    exact this
  have h1 : (1 : T) = ∑ v ∈ Finset.univ.image nilM, (1 : k) • S.bas v := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp [nilM, bas_nil, S.sum_E]
  intro u hu
  rw [h1] at hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (S.supp_sum_subset _ _ hu)
  rfl

theorem ν_one : S.ν 1 = 0 := S.ν_eq_zero S.supp_one

theorem ν_smul_bas_le (c : k) (v : α.Mono) : S.ν (c • S.bas v) ≤ v.len ^ 2 := by
  classical
  have := S.ν_le (t := c • S.bas v) (F := {v}) (by
    have h := S.supp_sum_subset {v} (fun _ => c)
    simpa using h)
  simpa using this

theorem ν_sub {t : T} {u : α.Mono} (hu : u ∈ S.supp t) :
    S.ν (t - S.bas.repr t u • S.bas u) + u.len ^ 2 = S.ν t := by
  classical
  have hs : S.supp (t - S.bas.repr t u • S.bas u) = (S.supp t).erase u := by
    ext v
    simp only [supp, Finsupp.mem_support_iff, map_sub, map_smul, Module.Basis.repr_self,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mem_erase]
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [Finsupp.single_eq_of_ne hvu]; simp [hvu]
  rw [ν, hs, Finset.sum_erase_add _ _ hu]
  rfl

/-- Entries of a vector all of whose monomials have length `≤ 1`. -/
def Short (t : T) : Prop := ∀ u ∈ S.supp t, u.len ≤ 1

theorem short_of_supp {t t' : T} (h : S.supp t ⊆ S.supp t') (ht : S.Short t') : S.Short t :=
  fun u hu => ht u (h hu)

theorem short_one : S.Short 1 := fun u hu => by rw [S.supp_one u hu]; omega

theorem short_zero : S.Short 0 := by simp [Short, supp]

open scoped Classical in
/-- **Stage B**: rows of short entries. -/
theorem finitePresentation_of_short [Finite X] [IsNoetherianRing k] :
    ∀ (n : ℕ) {I J : Type} [Fintype I] [Fintype J] (g : I → J → T),
      (∀ i j, S.Short (g i j)) →
      (Finset.univ.filter fun i => ¬ (∀ j, g i j ∈ S.A true) ∧
        ¬ (∀ j, g i j ∈ S.A false)).card = n →
      Module.FinitePresentation T (Submodule.span T (Set.range g)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro I J _ _ g _ hn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
    refine S.finitePresentation_of_homog g (fun i => decide (∀ j, g i j ∈ S.A true)) ?_
    intro i j
    by_cases h : ∀ j, g i j ∈ S.A true
    · rw [decide_eq_true h]; exact h j
    · rw [decide_eq_false h]
      have := hn (Finset.mem_univ i)
      exact (not_not.1 (not_and.1 this h)) j
  | succ n ih =>
    intro I J _ _ g hshort hn
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ Finset.univ.filter fun i => ¬ (∀ j, g i j ∈ S.A true) ∧
        ¬ (∀ j, g i j ∈ S.A false) := Finset.card_pos.1 (by omega)
    -- split row `i0`
    set P : α.Mono → Prop := fun u => u.len = 1 ∧ α.hd u.val.1 = some false
    set a : J → T := fun j =>
      ∑ u ∈ (S.supp (g i0 j)).filter (fun u => ¬ P u), S.bas.repr (g i0 j) u • S.bas u
    set b : J → T := fun j =>
      ∑ u ∈ (S.supp (g i0 j)).filter P, S.bas.repr (g i0 j) u • S.bas u
    have hab : ∀ j, a j + b j = g i0 j := fun j => by
      simp only [a, b]
      rw [add_comm, Finset.sum_filter_add_sum_filter_not, S.expand]
    have ha_supp : ∀ j, S.supp (a j) ⊆ S.supp (g i0 j) := fun j =>
      (S.supp_sum_subset _ _).trans (Finset.filter_subset _ _)
    have hb_supp : ∀ j, S.supp (b j) ⊆ S.supp (g i0 j) := fun j =>
      (S.supp_sum_subset _ _).trans (Finset.filter_subset _ _)
    have ha_mem : ∀ j, a j ∈ S.A true := fun j => by
      refine Subalgebra.sum_mem _ fun u hu => Subalgebra.smul_mem _ ?_ _
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      have hlen := hshort i0 j u hu1
      refine S.bas_mem_A hlen ?_
      obtain ⟨⟨w, i⟩, hv⟩ := u
      rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
      · exact Or.inl rfl
      · right
        cases hx : α.fac x
        · exact absurd ⟨rfl, by simp [hx]⟩ hu2
        · simp [hx]
      · change (x :: y :: w).length ≤ 1 at hlen
        simp at hlen
    have hb_mem : ∀ j, b j ∈ S.A false := fun j => by
      refine Subalgebra.sum_mem _ fun u hu => Subalgebra.smul_mem _ ?_ _
      obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.1 hu
      exact S.bas_mem_A (hshort i0 j u hu1) (Or.inr hu3)
    set s : I → J → T := fun i => if i = i0 then a else g i
    set t : I → T := fun i => if i = i0 then 1 else 0
    have hg : (fun i => s i + t i • b) = g := by
      funext i j
      by_cases hi : i = i0
      · subst hi; simp [s, t, hab]
      · simp [s, t, hi]
    rw [← hg]
    apply finitePresentation_of_extFam
    refine ih (extFam s t b) ?_ ?_
    · rintro (_ | i) (_ | j)
      · exact S.short_one
      · exact S.short_of_supp (by simpa [extFam, supp] using hb_supp j) (hshort i0 j)
      · by_cases hi : i = i0
        · simpa [extFam, t, hi] using S.short_one
        · simpa [extFam, t, hi] using S.short_zero
      · by_cases hi : i = i0
        · simp only [extFam, Option.elim_some, s, hi, ite_true]
          exact S.short_of_supp (ha_supp j) (hshort i0 j)
        · simp only [extFam, Option.elim_some, s, hi, ite_false]
          exact hshort i j
    · -- one fewer mixed row
      have hcard : (Finset.univ.filter fun o => ¬ (∀ j, extFam s t b o j ∈ S.A true) ∧
          ¬ (∀ j, extFam s t b o j ∈ S.A false)) =
          ((Finset.univ.filter fun i => ¬ (∀ j, g i j ∈ S.A true) ∧
            ¬ (∀ j, g i j ∈ S.A false)).erase i0).map Function.Embedding.some := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_erase, Function.Embedding.some_apply]
        cases o with
        | none =>
          simp only [reduceCtorEq, and_false, exists_false, iff_false, not_and, not_not]
          intro _
          rintro (_ | j)
          · exact Subalgebra.one_mem _
          · simpa [extFam] using neg_mem (hb_mem j)
        | some i =>
          simp only [Option.some.injEq, exists_eq_right]
          by_cases hi : i = i0
          · subst hi
            simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_not]
            intro h
            exfalso
            apply h
            rintro (_ | j)
            · simp [extFam, t]
            · simp [extFam, s, ha_mem j]
          · have e1 : ∀ l, (∀ o, extFam s t b (some i) o ∈ S.A l) ↔ ∀ j, g i j ∈ S.A l := by
              intro l
              constructor
              · intro h j; simpa [extFam, s, hi] using h (some j)
              · rintro h (_ | j)
                · simp [extFam, t, hi]
                · simpa [extFam, s, hi] using h j
            rw [e1, e1]
            simp [hi]
      rw [hcard, Finset.card_map, Finset.card_erase_of_mem hi0, hn]
      rfl

theorem short_of_ν {t : T} (h : S.ν t = 0) : S.Short t := by
  intro u hu
  have := (Finset.sum_eq_zero_iff.1 h) u hu
  have : u.len = 0 := by simpa using this
  omega

/-- **Stage A**: arbitrary rows, by induction on `Σ len²`. -/
theorem finitePresentation_all [Finite X] [IsNoetherianRing k] :
    ∀ (n : ℕ) {I J : Type} [Fintype I] [Fintype J] (g : I → J → T),
      ∑ i, ∑ j, S.ν (g i j) ≤ n →
      Module.FinitePresentation T (Submodule.span T (Set.range g)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro I J _ _ g hn
    refine S.finitePresentation_of_short _ g (fun i j => S.short_of_ν ?_) rfl
    have h0 : ∑ i, ∑ j, S.ν (g i j) = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _))) j
      (Finset.mem_univ _)
  | succ n ih =>
    intro I J _ _ g hn
    by_cases hsh : ∀ i j, S.Short (g i j)
    · exact S.finitePresentation_of_short _ g hsh rfl
    simp only [Short, not_forall, not_le] at hsh
    obtain ⟨i0, j0, u, hu, hlen⟩ := hsh
    obtain ⟨x, w, hxw⟩ : ∃ x w, u.val.1 = x :: w :=
      List.exists_cons_of_length_pos (by change 0 < u.len; omega)
    have hlen_tail : u.tail.len + 1 = u.len := by
      simp only [Alph.Mono.len, Alph.Mono.tail, hxw, List.tail_cons, List.length_cons]
    set c := S.bas.repr (g i0 j0) u
    set h : J → T := Pi.single j0 (c • S.bas u.tail)
    set t : I → T := fun i => if i = i0 then S.lv x else 0
    set s : I → J → T := fun i => g i - t i • h
    have hg : (fun i => s i + t i • h) = g := by funext i; simp [s]
    have hs : ∀ i j, s i j = if i = i0 ∧ j = j0 then g i0 j0 - c • S.bas u else g i j := by
      intro i j
      by_cases hi : i = i0
      · subst hi
        by_cases hj : j = j0
        · subst hj
          simp [s, t, h, S.bas_cons_tail hxw]
        · simp [s, t, h, hj]
      · simp [s, t, hi]
    rw [← hg]
    apply finitePresentation_of_extFam
    refine ih (extFam s t h) ?_
    -- the measure drops
    set L := u.len
    set μ := ∑ i, ∑ j, S.ν (g i j)
    have hA3 : (∑ i, ∑ j, S.ν (s i j)) + L ^ 2 = μ := by
      have key : ∀ i j, S.ν (s i j) + (if i = i0 ∧ j = j0 then L ^ 2 else 0) = S.ν (g i j) := by
        intro i j
        rw [hs]
        by_cases hij : i = i0 ∧ j = j0
        · obtain ⟨rfl, rfl⟩ := hij
          simp only [and_self, ite_true]
          exact S.ν_sub hu
        · simp [hij]
      simp only [μ, ← key, Finset.sum_add_distrib]
      congr 1
      simp [ite_and, Finset.sum_ite_eq']
    have hA1 : ∑ j, S.ν (-h j) ≤ (L - 1) ^ 2 := by
      have : ∀ j, S.ν (-h j) = if j = j0 then S.ν (c • S.bas u.tail) else 0 := by
        intro j
        rw [S.ν_neg]
        by_cases hj : j = j0
        · subst hj; simp [h]
        · simp [h, hj, S.ν_zero]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have := S.ν_smul_bas_le c u.tail
      rw [show L - 1 = u.tail.len by omega]
      exact this
    have hA2 : ∑ i, S.ν (t i) ≤ 1 := by
      have : ∀ i, S.ν (t i) = if i = i0 then S.ν (S.lv x) else 0 := by
        intro i
        by_cases hi : i = i0
        · subst hi; simp [t]
        · simp [t, hi, S.ν_zero]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hv : α.Valid [x] (α.tgt x) := (α.valid_cons).2 ⟨trivial, rfl, by simp⟩
      have := S.ν_smul_bas_le 1 ⟨([x], α.tgt x), hv⟩
      rw [one_smul, bas_single] at this
      exact this.trans_eq rfl
    have hsum : ∑ o, ∑ o', S.ν (extFam s t h o o') =
        S.ν 1 + ∑ j, S.ν (-h j) + (∑ i, S.ν (t i) + ∑ i, ∑ j, S.ν (s i j)) := by
      simp only [Fintype.sum_option, extFam, Option.elim_none, Option.elim_some,
        Finset.sum_add_distrib]
      ring
    rw [hsum, S.ν_one]
    obtain ⟨m, hm⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    have hL1 : (L - 1) ^ 2 + 3 ≤ L ^ 2 := by
      rw [hm, show m + 2 - 1 = m + 1 by omega]; nlinarith
    omega

include S in
/-- **The coproduct is left coherent** (Choo–Lam–Luft Thm 2.1, homogeneous form): every
finitely generated left ideal of `T` is finitely presented. -/
theorem P_87_left [Finite X] [IsNoetherianRing k] : P_87.left T := by
  classical
  intro I hI
  obtain ⟨G, rfl⟩ := hI
  set g : Fin G.card → Unit → T := fun i _ => (G.equivFin.symm i : T)
  have hfp := S.finitePresentation_all _ g le_rfl
  set e : (Unit → T) ≃ₗ[T] T := LinearEquiv.funUnique Unit T T
  have heq : (Submodule.span T (Set.range g)).map (e : (Unit → T) →ₗ[T] T) =
      Submodule.span T (G : Set T) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      simp [e, g]
    · intro hy
      exact ⟨G.equivFin ⟨y, hy⟩, by simp [e, g]⟩
  exact Module.FinitePresentation.of_equiv
    ((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ heq))

end Str

end R_79

end DartLean
