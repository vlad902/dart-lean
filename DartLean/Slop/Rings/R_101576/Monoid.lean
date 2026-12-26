module

public import DartLean.Slop.Framework.CountableClosure
public import DartLean.Slop.SkewMonoidField.TheoremS

@[expose] public section

/-! # The monoid `M_free` of R_101576

* `X = ℕ × ℕ` with `X_n = {x | x.1 < n}`; `Big = S₀^big` = injective self-maps of `X` with image in
  some `X_n`. No element of `Big` is onto, so `1 ∉ Big`.
* `demands`: the countably many `∀∃` demands over finite sets — products, (M2) left quotients,
  (M3) common left identities, (M4) colour families. The (M4) family for `(m, E)` is explicit:
  `typ w = {n ∈ E | w ∈ (n ∘ m)(X)}` (the atom of `w`, coarsened to the `m_i m(X)` coordinates,
  which is all the `ColourFamilies` axiom uses), colourings `c : 𝒫(E) → Fin (#E + 1)`, and
  `b_c w = G (c (typ w)) w` with `G k (i, j) = (0, ⟨k, ⟨i, j⟩⟩)` (`Nat.pair`): the maps `G k` are
  injections into disjoint pieces of `X₁`.
* `SeedParam`: a countable seed `Σ ⊆ S₀^big` (R_101576 is a family in `Σ`; the base field is the field
  construction's parameter). `S p` is the demand closure of the seed, `Mfree p = S p ∪ {1}`.
* Instances on `Mfree p`: `Admissible`, `ColourFamilies` (via `ColourFamilies.of_indexed`),
  `Countable`, and the action on `X` (`MulAction`, `FaithfulSMul`, `IsLeftCancelSMul`) used by the
  seed field `k(X)`.

Here the type of a point (rather than its full atom in the `m_i(X)`, `m_i m(X)`) records only
membership in the `m_i m(X)`. The counting is the same: `b_c n` depends exactly on
`c` restricted to the types met by `n(X)`, and for the maximiser `n₀` of `#types(n₀ m(X))` the
point `n₀ x₀` with `x₀ ∉ m(X)` has a type not met by `n₀ m(X)`.

**Prior art.** `S₀^big` is a subsemigroup of the Baer–Levi semigroup on `X` (injective self-maps
whose image has infinite complement): R. Baer, F. Levi, *Vollständige irreduzibele Systeme von
Gruppenaxiomen*, Sitzungsber. Heidelberger Akad. Wiss., Math.-Naturwiss. Kl. 1932, 2. Abh., 3–12
(Zbl 0004.33805, JFM 58.0122.04); see A. H. Clifford, G. B. Preston, *The Algebraic Theory of
Semigroups*, Vol. II, Math. Surveys 7, AMS 1967, Thm 8.2. With maps composed left to right (as
there) it is right simple, right cancellative and idempotent-free; composed right to left (as here)
it is left simple and left cancellative; (M2) and left cancellation of `Mfree p` are these classical properties for the
countable closure. The (M3) and (M4) demands are new to this construction.
-/

namespace DartLean

namespace R_101576

open SkewMonoidField

/-- The underlying set `X = ℕ × ℕ`; `X_n = {x | x.1 < n}`. -/
abbrev X : Type := ℕ × ℕ

/-- `S₀^big`: injective self-maps of `X` with image in some `X_n`. -/
def Big : Set (Function.End X) := {f | Function.Injective f ∧ ∃ n, ∀ x, (f x).1 < n}

theorem mul_apply (f g : Function.End X) (x : X) : (f * g) x = f (g x) := rfl

theorem one_apply (x : X) : (1 : Function.End X) x = x := rfl

theorem big_mul {f g : Function.End X} (hf : f ∈ Big) (hg : g ∈ Big) : f * g ∈ Big := by
  obtain ⟨hfi, n, hn⟩ := hf
  exact ⟨hfi.comp hg.1, n, fun x => hn (g x)⟩

theorem not_surjective_of_big {f : Function.End X} (hf : f ∈ Big) : ¬ Function.Surjective f := by
  obtain ⟨-, n, hn⟩ := hf
  intro h
  obtain ⟨x, hx⟩ := h (n, 0)
  have := hn x
  rw [hx] at this
  exact lt_irrefl _ this

theorem ne_one_of_big {f : Function.End X} (hf : f ∈ Big) : f ≠ 1 := by
  rintro rfl
  exact not_surjective_of_big hf fun x => ⟨x, rfl⟩

theorem exists_bound_list (l : List (Function.End X)) (hl : ∀ a ∈ l, a ∈ Big) :
    ∃ k, ∀ a ∈ l, ∀ x, (a x).1 < k := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    obtain ⟨-, j, hj⟩ := hl a List.mem_cons_self
    refine ⟨max k j, fun b hb x => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact lt_of_lt_of_le (hj x) (le_max_right k j)
    · exact lt_of_lt_of_le (hk b hb x) (le_max_left k j)

/-- (M2) witness: `n = m' m⁻¹` on `m(X)`, and `X ∖ m(X) ↪ X_{k+1} ∖ X_k` where
`m'(X) ⊆ X_k`. -/
theorem exists_mul_eq_of_big {m m' : Function.End X} (hm : m ∈ Big) (hm' : m' ∈ Big) :
    ∃ n, n ∈ Big ∧ n * m = m' := by
  classical
  obtain ⟨k, hk⟩ := hm'.2
  let n : Function.End X := fun y =>
    if h : ∃ x, m x = y then m' h.choose else (k, Nat.pair y.1 y.2)
  have hnm : ∀ x, n (m x) = m' x := fun x => by
    have h : ∃ x', m x' = m x := ⟨x, rfl⟩
    simp only [n, h, dite_true]
    exact congrArg m' (hm.1 h.choose_spec)
  have hnout : ∀ y, (¬ ∃ x, m x = y) → n y = (k, Nat.pair y.1 y.2) := fun y h => by
    simp only [n, h, dite_false]
  refine ⟨n, ⟨?_, k + 1, fun y => ?_⟩, funext hnm⟩
  · intro y y' hyy
    by_cases h : ∃ x, m x = y <;> by_cases h' : ∃ x, m x = y'
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨x', rfl⟩ := h'
      rw [hnm, hnm] at hyy
      rw [hm'.1 hyy]
    · obtain ⟨x, rfl⟩ := h
      rw [hnm, hnout y' h'] at hyy
      have := hk x
      rw [hyy] at this
      exact absurd this (lt_irrefl k)
    · obtain ⟨x', rfl⟩ := h'
      rw [hnm, hnout y h] at hyy
      have := hk x'
      rw [← hyy] at this
      exact absurd this (lt_irrefl k)
    · rw [hnout y h, hnout y' h', Prod.mk.injEq] at hyy
      replace hyy := hyy.2
      have := Nat.pair_eq_pair.mp hyy
      exact Prod.ext this.1 this.2
  · simp only [n]
    split_ifs
    · exact Nat.lt_succ_of_lt (hk _)
    · exact Nat.lt_succ_self k

/-- (M3) witness: `e = id` on `X_k ⊇ ⋃ m(X)`, and `X ∖ X_k ↪ X_{k+1} ∖ X_k`. -/
theorem exists_common_of_big (l : List (Function.End X)) (hl : ∀ a ∈ l, a ∈ Big) :
    ∃ e, e ∈ Big ∧ ∀ a ∈ l, e * a = a := by
  obtain ⟨k, hk⟩ := exists_bound_list l hl
  let e : Function.End X := fun y => if y.1 < k then y else (k, Nat.pair y.1 y.2)
  refine ⟨e, ⟨?_, k + 1, fun y => ?_⟩, fun a ha => funext fun x => ?_⟩
  · intro y y' hyy
    by_cases h : y.1 < k <;> by_cases h' : y'.1 < k <;> simp only [e, h, h', ite_true,
      ite_false] at hyy
    · exact hyy
    · rw [hyy] at h; exact absurd h (lt_irrefl k)
    · rw [← hyy] at h'; exact absurd h' (lt_irrefl k)
    · simp only [Prod.mk.injEq, true_and] at hyy
      have := Nat.pair_eq_pair.mp hyy
      exact Prod.ext this.1 this.2
  · simp only [e]
    split_ifs with h
    · exact Nat.lt_succ_of_lt h
    · exact Nat.lt_succ_self k
  · change e (a x) = a x
    simp only [e, hk a ha x, ite_true]

/-! ### The colour maps -/

/-- `G k` : the `k`-th of a jointly injective family of injections `X → X₁` with pairwise
disjoint images. -/
def G (k : ℕ) (x : X) : X := (0, Nat.pair k (Nat.pair x.1 x.2))

theorem G_eq_G {k k' : ℕ} {x x' : X} (h : G k x = G k' x') : k = k' ∧ x = x' := by
  simp only [G, Prod.mk.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.mp h2
  exact ⟨h1, Prod.ext h3 h4⟩

/-- The colour map `b_c w = G (c (typ w)) w`. -/
def colourMap {Θ : Type*} (typ : X → Θ) (c : Θ → ℕ) : Function.End X := fun w => G (c (typ w)) w

theorem colourMap_mem_big {Θ : Type*} (typ : X → Θ) (c : Θ → ℕ) : colourMap typ c ∈ Big :=
  ⟨fun _ _ h => (G_eq_G h).2, 1, fun _ => Nat.zero_lt_one⟩

theorem colourMap_mul_eq_iff {Θ : Type*} (typ : X → Θ) (c c' : Θ → ℕ) (f f' : Function.End X) :
    colourMap typ c * f = colourMap typ c' * f' ↔ f = f' ∧ ∀ x, c (typ (f x)) = c' (typ (f x)) := by
  constructor
  · intro h
    have h' : ∀ x, G (c (typ (f x))) (f x) = G (c' (typ (f' x))) (f' x) := fun x => congrFun h x
    have hff : f = f' := funext fun x => (G_eq_G (h' x)).2
    subst hff
    exact ⟨rfl, fun x => (G_eq_G (h' x)).1⟩
  · rintro ⟨rfl, h⟩
    exact funext fun x => by simp only [mul_apply, colourMap, h x]

open Classical in
/-- The type of a point `w` relative to `(m, E)`: the `n ∈ E` with `w ∈ (n m)(X)`. -/
noncomputable def typ (m : Function.End X) (E : Finset (Function.End X)) (w : X) : E.powerset :=
  ⟨E.filter fun n => ∃ x, (n * m) x = w, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem mem_typ {m : Function.End X} {E : Finset (Function.End X)} {w : X}
    {n : Function.End X} (hn : n ∈ E) : n ∈ (typ m E w).val ↔ ∃ x, n (m x) = w := by
  classical
  simp only [typ, Finset.mem_filter, hn, true_and]
  rfl

/-- The (M4) colour family for `(m, E)` with `#E + 1` colours. -/
noncomputable def colourFamily (m : Function.End X) (E : Finset (Function.End X)) :
    Set (Function.End X) :=
  Set.range fun c : E.powerset → Fin (E.card + 1) => colourMap (typ m E) fun θ => (c θ : ℕ)

/-! ### The demands -/

open Classical in
/-- A chosen witness of `p`, if any. -/
noncomputable def pick {α : Type*} (p : α → Prop) : Set α :=
  if h : ∃ x, p x then {h.choose} else ∅

theorem pick_subset {α : Type*} (p : α → Prop) : pick p ⊆ {x | p x} := by
  unfold pick
  split_ifs with h
  · rintro x rfl; exact h.choose_spec
  · exact Set.empty_subset _

theorem exists_mem_pick {α : Type*} {p : α → Prop} (h : ∃ x, p x) : ∃ x ∈ pick p, p x := by
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact ⟨_, rfl, h.choose_spec⟩

theorem pick_countable {α : Type*} (p : α → Prop) : (pick p).Countable := by
  unfold pick
  split_ifs
  · exact Set.countable_singleton _
  · exact Set.countable_empty

/-- All demands on a finite set `F`: products, (M2) left quotients, an (M3) common left
identity, and the (M4) colour families for `(m, E)` with `m ∈ F`, `E ⊆ F`. -/
noncomputable def demands (F : Finset (Function.End X)) : Set (Function.End X) :=
  (⋃ (a : F) (b : F), {a.val * b.val}) ∪ (⋃ (a : F) (b : F), pick fun n => n ∈ Big ∧ n * a.val = b.val) ∪
    pick (fun e => e ∈ Big ∧ ∀ a ∈ F, e * a = a) ∪
    ⋃ (m : F) (E : F.powerset), colourFamily m.val E.val

theorem demands_countable (F : Finset (Function.End X)) : (demands F).Countable := by
  unfold demands
  refine ((Set.Countable.union ?_ ?_).union (pick_countable _)).union ?_
  · exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _
  · exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => pick_countable _
  · exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_range _

theorem demands_subset_big (F : Finset (Function.End X)) (hF : ∀ a ∈ F, a ∈ Big) :
    demands F ⊆ Big := by
  unfold demands
  refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_
  · refine Set.iUnion_subset fun a => Set.iUnion_subset fun b => ?_
    rintro _ rfl
    exact big_mul (hF a.val a.property) (hF b.val b.property)
  · exact Set.iUnion_subset fun a => Set.iUnion_subset fun b => fun x hx => (pick_subset _ hx).1
  · exact fun x hx => (pick_subset _ hx).1
  · refine Set.iUnion_subset fun m => Set.iUnion_subset fun E => ?_
    rintro _ ⟨c, rfl⟩
    exact colourMap_mem_big _ _

/-! ### The parameter and the monoid -/

/-- The parameter of the family R_101576: a countable seed `Σ ⊆ S₀^big`. -/
structure SeedParam where
  /-- The seed `Σ`. -/
  seed : Set (Function.End X)
  countable : seed.Countable
  subset_big : seed ⊆ Big

/-- `S₀`: the countable closure of the seed under the demands. -/
noncomputable def S (p : SeedParam) : Set (Function.End X) := CountableClosure.closure p.seed demands

theorem S_subset_big (p : SeedParam) : S p ⊆ Big := by
  refine Set.iUnion_subset fun k => ?_
  induction k with
  | zero => exact p.subset_big
  | succ k ih =>
    refine Set.union_subset ih (Set.iUnion₂_subset fun F hF => demands_subset_big F fun a ha =>
      ih (hF ha))

theorem S_countable (p : SeedParam) : (S p).Countable :=
  CountableClosure.countable_closure p.countable demands_countable

theorem seed_subset_S (p : SeedParam) : p.seed ⊆ S p := CountableClosure.subset_closure

theorem demands_subset_S (p : SeedParam) {F : Finset (Function.End X)} (hF : ∀ a ∈ F, a ∈ S p) :
    demands F ⊆ S p :=
  CountableClosure.witness_subset_closure F hF

theorem mul_mem_S (p : SeedParam) {a b : Function.End X} (ha : a ∈ S p) (hb : b ∈ S p) :
    a * b ∈ S p := by
  classical
  have hab : a ∈ ({a, b} : Finset _) := by simp
  have hba : b ∈ ({a, b} : Finset _) := by simp
  refine demands_subset_S p (F := {a, b}) (by simp [ha, hb]) ?_
  unfold demands
  exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨⟨a, hab⟩, ⟨b, hba⟩, rfl⟩)))

/-- **`M_free = S₀ ∪ {1}`** as a submonoid of `Function.End X`. -/
noncomputable def Mfree (p : SeedParam) : Submonoid (Function.End X) where
  carrier := insert 1 (S p)
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ha
    · rwa [one_mul]
    rcases hb with rfl | hb
    · rw [mul_one]; exact Or.inr ha
    exact Or.inr (mul_mem_S p ha hb)
  one_mem' := Set.mem_insert _ _

variable {p : SeedParam}

theorem mem_Mfree {f : Function.End X} : f ∈ Mfree p ↔ f = 1 ∨ f ∈ S p := Iff.rfl

theorem seed_subset_Mfree (p : SeedParam) : p.seed ⊆ Mfree p := fun _ h =>
  Or.inr (seed_subset_S p h)

theorem val_mem_S {a : Mfree p} (ha : a ≠ 1) : (a : Function.End X) ∈ S p := by
  rcases a.property with h | h
  · exact absurd (Subtype.ext h) ha
  · exact h

theorem val_mem_big {a : Mfree p} (ha : a ≠ 1) : (a : Function.End X) ∈ Big :=
  S_subset_big p (val_mem_S ha)

theorem val_injective (a : Mfree p) : Function.Injective (a : Function.End X) := by
  rcases a.property with h | h
  · rw [h]; exact Function.injective_id
  · exact (S_subset_big p h).1

/-! ### Instances -/

instance (p : SeedParam) : Countable (Mfree p) := by
  have : ((Mfree p : Set (Function.End X))).Countable := (S_countable p).insert 1
  exact this.to_subtype

instance (p : SeedParam) : IsLeftCancelSMul (Mfree p) X :=
  ⟨fun a _ _ h => val_injective a h⟩

instance (p : SeedParam) : S0Ideal (Mfree p) where
  eq_one_of_mul_eq_one_left {a b} h := by
    by_contra ha
    have h' : (a : Function.End X) * b = 1 := congrArg Subtype.val h
    exact not_surjective_of_big (val_mem_big ha)
      (Function.Surjective.of_comp (g := (b : Function.End X)) fun y => ⟨y, congrFun h' y⟩)

instance (p : SeedParam) : LeftSimpleS0 (Mfree p) where
  exists_mul_eq {m m'} hm hm' := by
    classical
    obtain ⟨n, hn, hn1, hn2⟩ := exists_mem_pick (exists_mul_eq_of_big (val_mem_big hm)
      (val_mem_big hm'))
    have h1 : m.val ∈ ({m.val, m'.val} : Finset _) := by simp
    have h2 : m'.val ∈ ({m.val, m'.val} : Finset _) := by simp
    have : n ∈ S p := demands_subset_S p (F := {m.val, m'.val})
      (by simp [val_mem_S hm, val_mem_S hm']) (by
      unfold demands
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨_, h1⟩, ⟨_, h2⟩, hn⟩))))
    exact ⟨⟨n, Or.inr this⟩, Subtype.ext hn2⟩

instance (p : SeedParam) : CommonLeftIdentity (Mfree p) where
  exists_common E hE := by
    set F := E.map (Function.Embedding.subtype _) with hF
    have hlS : ∀ a ∈ F, a ∈ S p := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact val_mem_S (hE b hb)
    obtain ⟨e, he, he1, he2⟩ := exists_mem_pick (exists_common_of_big F.toList fun a ha =>
      S_subset_big p (hlS a (Finset.mem_toList.mp ha)))
    replace he : e ∈ pick fun e => e ∈ Big ∧ ∀ a ∈ F, e * a = a := by
      simpa only [Finset.mem_toList] using he
    have heS : e ∈ S p := demands_subset_S p hlS (by unfold demands; exact Or.inl (Or.inr he))
    refine ⟨⟨e, Or.inr heS⟩, fun h => ne_one_of_big he1 (congrArg Subtype.val h), fun m hm => ?_⟩
    exact Subtype.ext (he2 m.val (Finset.mem_toList.mpr (Finset.mem_map_of_mem _ hm)))

instance (p : SeedParam) : IsLeftCancelMul (Mfree p) :=
  ⟨fun a _ _ h => Subtype.ext (funext fun x => val_injective a (congrFun (congrArg Subtype.val h)
    x))⟩

instance (p : SeedParam) : Admissible (Mfree p) where

/-! ### Colour families -/

/-- If `u` is determined by `v` on `s`, adjoining `u` to `v` does not change the image size. -/
theorem card_image_pair_eq {ι γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (s : Finset ι)
    (u : ι → γ) (v : ι → δ) (h : ∀ c ∈ s, ∀ c' ∈ s, v c = v c' → u c = u c') :
    (s.image fun c => (u c, v c)).card = (s.image v).card := by
  rw [show s.image v = (s.image fun c => (u c, v c)).image Prod.snd by
    rw [Finset.image_image]; rfl]
  refine (Finset.card_image_of_injOn ?_).symm
  intro a ha a' ha' haa
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp ha'
  have hv : v c = v c' := haa
  exact Prod.ext (h c hc c' hc' hv) hv

/-- Two maps inducing the same equivalence relation on `s` have images of the same size. -/
theorem card_image_eq_of_iff {ι α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset ι)
    (g₁ : ι → α) (g₂ : ι → β) (h : ∀ c ∈ s, ∀ c' ∈ s, g₁ c = g₁ c' ↔ g₂ c = g₂ c') :
    (s.image g₁).card = (s.image g₂).card := by
  rw [← card_image_pair_eq s g₂ g₁ fun c hc c' hc' e => (h c hc c' hc').mp e,
    ← card_image_pair_eq s g₁ g₂ fun c hc c' hc' e => (h c hc c' hc').mpr e,
    show (s.image fun c => (g₂ c, g₁ c)) = (s.image fun c => (g₁ c, g₂ c)).image Prod.swap by
      rw [Finset.image_image]; rfl]
  exact Finset.card_image_of_injective _ Prod.swap_injective

open Classical in
/-- The types met by `f(X)`. -/
noncomputable def met (m : Function.End X) (E : Finset (Function.End X)) (f : Function.End X) :
    Finset E.powerset :=
  Finset.univ.filter fun θ => ∃ x, typ m E (f x) = θ

theorem mem_met {m : Function.End X} {E : Finset (Function.End X)} {f : Function.End X}
    {θ : E.powerset} : θ ∈ met m E f ↔ ∃ x, typ m E (f x) = θ := by
  classical
  simp only [met, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `T_{i₁} ⊊ T′_{i₁}`: `n(m(X))` meets strictly fewer types than `n(X)`. -/
theorem met_mul_ssubset {m n : Function.End X} {E : Finset (Function.End X)} (hn : n ∈ E)
    (hni : Function.Injective n) (hm : ¬ Function.Surjective m) :
    met m E (n * m) ⊂ met m E n := by
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨x₀, hx₀⟩ := not_forall.mp hm
    refine ⟨typ m E (n x₀), mem_met.mpr ⟨x₀, rfl⟩, fun hθ => ?_⟩
    obtain ⟨y, hy⟩ := mem_met.mp hθ
    have h1 : n ∈ (typ m E (n (m y))).val := (mem_typ hn).mpr ⟨y, rfl⟩
    change n ∈ (typ m E ((n * m) y)).val at h1
    rw [hy, mem_typ hn] at h1
    obtain ⟨z, hz⟩ := h1
    exact hx₀ ⟨z, hni hz⟩
  · intro θ hθ
    obtain ⟨x, rfl⟩ := mem_met.mp hθ
    exact mem_met.mpr ⟨m x, rfl⟩

section Colour

variable (p : SeedParam) (m : Function.End X) (E : Finset (Function.End X))
  (h : colourFamily m E ⊆ S p)

/-- The colour map `b_c` as an element of `Mfree p` (it lies in `S₀` by (M4)). -/
noncomputable def colourElt (c : E.powerset → Fin (E.card + 1)) : Mfree p :=
  ⟨colourMap (typ m E) fun θ => (c θ : ℕ), Or.inr (h ⟨c, rfl⟩)⟩

/-- `b_c f = b_{c'} f'` iff `f = f'` and `c = c'` on the types met by `f(X)`. -/
theorem colourElt_mul_eq_iff (c c' : E.powerset → Fin (E.card + 1)) (f f' : Mfree p) :
    colourElt p m E h c * f = colourElt p m E h c' * f' ↔
      f = f' ∧ ∀ x, c (typ m E ((f : Function.End X) x)) = c' (typ m E ((f : Function.End X) x)) := by
  rw [Subtype.ext_iff, Submonoid.coe_mul, Submonoid.coe_mul]
  refine (colourMap_mul_eq_iff (typ m E) (fun θ => (c θ : ℕ)) (fun θ => (c' θ : ℕ)) _ _).trans ?_
  rw [← Subtype.ext_iff]
  simp only [Fin.val_inj]

open Classical in
/-- `#{b_c f : c} = K ^ #(types met by f(X))`, `K = #E + 1`. -/
theorem card_image_colourElt_mul [DecidableEq (Mfree p)] (f : Mfree p) :
    (Finset.univ.image fun c => colourElt p m E h c * f).card =
      (E.card + 1) ^ (met m E f).card := by
  rw [card_image_eq_of_iff Finset.univ _ (fun c (θ : met m E f) => c θ.val)]
  · rw [Finset.image_univ_of_surjective, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
    intro d
    refine ⟨fun θ => if hθ : θ ∈ met m E f then d ⟨θ, hθ⟩ else 0, funext fun θ => ?_⟩
    simp only [θ.property, dite_true]
  · intro c _ c' _
    rw [colourElt_mul_eq_iff]
    simp only [true_and]
    constructor
    · intro H
      funext θ
      obtain ⟨x, hx⟩ := mem_met.mp θ.property
      rw [← hx]
      exact H x
    · intro H x
      exact congrFun H ⟨typ m E ((f : Function.End X) x), mem_met.mpr ⟨x, rfl⟩⟩

end Colour

/-- **(M4) colour families** (`ColourFamilies`) for `Mfree p`: `b_c` for
`c : 𝒫(E) → Fin (#E + 1)`, `n₀ ∈ E` maximising `#(types met by n₀ m(X))`. -/
instance (p : SeedParam) : ColourFamilies (Mfree p) := by
  refine ColourFamilies.of_indexed fun m hm E hE hE1 => ?_
  classical
  set E' : Finset (Function.End X) := E.map (Function.Embedding.subtype _) with hE'
  have hsub : colourFamily m.val E' ⊆ S p := by
    have := demands_subset_S p (F := insert m.val E') (by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact val_mem_S hm
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        exact val_mem_S (hE1 b hb))
    intro x hx
    refine this ?_
    unfold demands
    exact (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨m.val, Finset.mem_insert_self _ _⟩,
      ⟨E', Finset.mem_powerset.mpr (Finset.subset_insert _ _)⟩, hx⟩))
  obtain ⟨n₀, hn₀E, hmax⟩ := Finset.exists_max_image E
    (fun n => (met m.val E' ((n * m : Mfree p) : Function.End X)).card) hE
  refine ⟨E'.powerset → Fin (E'.card + 1), inferInstance, colourElt p m.val E' hsub, n₀, hn₀E,
    fun c c' n _ hcc => ((colourElt_mul_eq_iff p m.val E' hsub c c' n n₀).mp hcc).1, ?_⟩
  have hK : E'.card = E.card := Finset.card_map _
  set b := colourElt p m.val E' hsub
  set τ := (met m.val E' ((n₀ * m : Mfree p) : Function.End X)).card
  have hlt : τ < (met m.val E' n₀).card :=
    Finset.card_lt_card (met_mul_ssubset (Finset.mem_map_of_mem _ hn₀E) (val_injective n₀)
      (not_surjective_of_big (val_mem_big hm)))
  have key : ((Finset.univ ×ˢ E).image fun q => b q.1 * q.2 * m).card <
      (Finset.univ.image fun c => b c * n₀).card := calc
    ((Finset.univ ×ˢ E).image fun q => b q.1 * q.2 * m).card
      ≤ (E.biUnion fun n => Finset.univ.image fun c => b c * (n * m)).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨⟨c, n⟩, hq, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_product] at hq
        exact Finset.mem_biUnion.mpr ⟨n, hq.2, Finset.mem_image.mpr ⟨c, Finset.mem_univ _,
          (mul_assoc _ _ _).symm⟩⟩
    _ ≤ ∑ n ∈ E, (Finset.univ.image fun c => b c * (n * m)).card := Finset.card_biUnion_le
    _ = ∑ n ∈ E, (E'.card + 1) ^ (met m.val E' ((n * m : Mfree p) : Function.End X)).card :=
        Finset.sum_congr rfl fun n _ => card_image_colourElt_mul p m.val E' hsub (n * m)
    _ ≤ ∑ _n ∈ E, (E'.card + 1) ^ τ :=
        Finset.sum_le_sum fun n hn => Nat.pow_le_pow_right (Nat.succ_pos _) (hmax n hn)
    _ = E.card * (E'.card + 1) ^ τ := by rw [Finset.sum_const, smul_eq_mul]
    _ < (E'.card + 1) * (E'.card + 1) ^ τ :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (E'.card + 1) ^ (τ + 1) := by ring
    _ ≤ (E'.card + 1) ^ (met m.val E' n₀).card := Nat.pow_le_pow_right (Nat.succ_pos _) hlt
    _ = (Finset.univ.image fun c => b c * n₀).card :=
        (card_image_colourElt_mul p m.val E' hsub n₀).symm
  convert key using 3

end R_101576

end DartLean
