module

public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.Distributive.DistributiveUniform
public import DartLean.Slop.Distributive.DistributiveOre
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.RingProperties.P_67.Def


@[expose] public section

universe u

namespace DartLean

/-! # Left distributive rings: uniformity, the Ore condition and Bezout

Shared API for rules about distributive rings (`P_104`), stated **left-handed** (left ideals,
Mathlib's `Ideal R`); the right-handed DaRT versions are obtained by applying them to `Rᵐᵒᵖ`.
The source throughout is A. A. Tuganbaev, *Semidistributive Modules and Rings*, Mathematics and
Its Applications 449, Kluwer (1998) (DaRT `PUB_000003`), whose statements are right-handed.

## Elementary tools (any left distributive ring)

* `exists_stephenson`: Stephenson's criterion in element form,
  `α u = c v ∧ (1 - α) v = d u` (Tuganbaev 1.17; wraps `T_224.stephenson`).
* `mul_eq_zero_of_disjoint_span_mul`: `Rw ∩ R(wr) = 0 ⟹ wr = 0`.
* `disjointCompl hd L`: the largest left ideal disjoint from `L`,
  `{x | Rx ∩ L = 0}` (a left ideal because the lattice is distributive), with
  `le_disjointCompl_iff`, `disjoint_disjointCompl`, and `disjointCompl_isTwoSided`: it is
  **two-sided** (the elementwise content of Tuganbaev 4.37(1): closed left ideals are ideals).
* `exists_mul_eq_mul_ne_zero_of_P_105_left` / `_right`: uniformity in element form.
* `exists_mem_not_mem_of_not_le`: a subgroup is not a union of two proper subgroups.
* `mul_mem_of_distrib`: a left ideal `L` with `y ∈ L ∧ y c ∈ L ⟹ y c² ∈ L` satisfies `L c ⊆ L`.
* `mem_span_singleton_of_forall_isMaximal`: `z ∈ Rw` once every maximal left ideal `M` misses some
  `g` with `gz ∈ Rw` (local–global principle for the colon left ideal `(Rw : z)`).

## Rules (left-handed)

* `P_105_left_of_P_105_right`: left distributive ∧ right uniform ⟹ left uniform
  (Tuganbaev 5.30(5), `B = 0`).
* `P_94_left_of_P_105_right`: left distributive ∧ right uniform ⟹ left Ore
  (Tuganbaev 9.36, via 9.32).  The non-regular elements are the union of the two additive
  subgroups `{x | l(x) ≠ 0}` and `{x | r(x) ≠ 0}`, neither of which contains the Ore colon
  left ideal `D = {y | y a ∈ R s}`.
* `P_105_left_of_P_178`: left distributive ∧ subdirectly irreducible ⟹ left uniform
  (Tuganbaev 5.30(3), `B = 0`).
* `P_72_left_of_P_72_right`, `mul_self_eq_zero` lemmas: left distributive ∧ Rickart (either side)
  ⟹ reduced, and both Rickart conditions coincide.
* `P_94_left_of_P_72_left`: left distributive ∧ left Rickart ⟹ left Ore (Tuganbaev 7.20).
* `P_67_left_of_P_31`: left distributive ∧ `R/J(R)` von Neumann regular ⟹ left Bezout
  (Tuganbaev 9.58(1)).
-/

namespace DistributiveHelpers

variable {R : Type u} [Ring R]

/-! ### Stephenson's criterion and disjoint cyclic left ideals -/

/-- **Stephenson's criterion**, element form (Tuganbaev 1998, 1.17, left-handed): in a left
distributive ring, for all `u v` there is `α` with `α u ∈ R v` and `(1 - α) v ∈ R u`. -/
theorem exists_stephenson (hd : P_104.left R) (u v : R) :
    ∃ α c d : R, α * u = c * v ∧ (1 - α) * v = d * u := by
  obtain ⟨σ, h1, h2⟩ := T_224.stephenson hd u v
  obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
  exact ⟨σ, c, d, hc.symm, hd'.symm⟩

/-- In a left distributive ring, if `L` is a left ideal and `c ∈ R` with
`y ∈ L ∧ y c ∈ L ⟹ y c² ∈ L`, then `L c ⊆ L`. -/
theorem mul_mem_of_distrib (hD : P_104.left R) (L : Ideal R) (c : R)
    (h : ∀ y ∈ L, y * c ∈ L → y * c * c ∈ L) : ∀ y ∈ L, y * c ∈ L := by
  let ρ : R →ₗ[R] R := LinearMap.toSpanSingleton R R c
  have hρ : ∀ y, ρ y = y * c := fun y => rfl
  let W : Ideal R := L ⊓ Submodule.comap ρ L
  have hW : ∀ y, y ∈ W ↔ y ∈ L ∧ y * c ∈ L := fun y => by
    simp [W, hρ]
  have hWc : ∀ y ∈ W, y * c ∈ W := fun y hy => by
    rw [hW] at hy ⊢; exact ⟨hy.2, h y hy.1 hy.2⟩
  let σ : R →ₗ[R] R := LinearMap.id + ρ
  have hσ : ∀ y, σ y = y + y * c := fun y => rfl
  let G : Ideal R := Submodule.map σ L ⊔ W
  let K : Ideal R := Submodule.map ρ L ⊔ W
  have hLG : L ⊓ G ≤ W := by
    rintro g ⟨hgL, hgG⟩
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hgG
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp ha
    have hwL : w ∈ L := ((hW w).mp hw).1
    have hyc : y * c ∈ L := by
      have : y * c = (σ y + w) - y - w := by
        rw [hσ]; abel
      rw [this]; exact L.sub_mem (L.sub_mem hgL hy) hwL
    have hyW : y ∈ W := (hW y).mpr ⟨hy, hyc⟩
    rw [hσ]
    exact W.add_mem (W.add_mem hyW (hWc y hyW)) hw
  have hLK : L ⊓ K ≤ W := by
    rintro z ⟨hzL, hzK⟩
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hzK
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp ha
    have hwL : w ∈ L := ((hW w).mp hw).1
    have hyc : y * c ∈ L := by
      have : y * c = (ρ y + w) - w := by rw [hρ]; abel
      rw [this]; exact L.sub_mem hzL hwL
    have hyW : y ∈ W := (hW y).mpr ⟨hy, hyc⟩
    rw [hρ]
    exact W.add_mem (hWc y hyW) hw
  have hLGK : L ≤ G ⊔ K := by
    intro y hy
    have h1 : σ y ∈ G :=
      Submodule.mem_sup_left (Submodule.mem_map_of_mem hy)
    have h2 : ρ (-y) ∈ K := Submodule.mem_sup_left (Submodule.mem_map_of_mem (L.neg_mem hy))
    have : y = σ y + ρ (-y) := by rw [hσ, hρ, neg_mul]; abel
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  have hLW : L ≤ W := by
    have : L ≤ L ⊓ (G ⊔ K) := le_inf le_rfl hLGK
    rw [hD L G K] at this
    exact this.trans (sup_le hLG hLK)
  intro y hy
  exact ((hW y).mp (hLW hy)).2

/-- In a left distributive ring, `Rw ∩ R(wr) = 0` forces `wr = 0`. -/
theorem mul_eq_zero_of_disjoint_span_mul (hd : P_104.left R) {w r : R}
    (h : Disjoint (Ideal.span {w} : Ideal R) (Ideal.span {w * r})) : w * r = 0 := by
  obtain ⟨t, ht1, ht2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd h
  have : w * r = t * (w * r) := by
    rw [sub_mul, one_mul, sub_eq_zero] at ht2; exact ht2
  rw [this, ← mul_assoc, ht1, zero_mul]

/-- The largest left ideal disjoint from `L` in a left distributive ring:
`{x | Rx ∩ L = 0}`.  Closure under addition is distributivity:
`L ∩ (Rx + Ry) = (L ∩ Rx) + (L ∩ Ry)`. -/
def disjointCompl (hd : P_104.left R) (L : Ideal R) : Ideal R where
  carrier := {x | Disjoint (Ideal.span {x} : Ideal R) L}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hle : (Ideal.span {x + y} : Ideal R) ≤ Ideal.span {x} ⊔ Ideal.span {y} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl)
    refine Disjoint.mono_left hle (disjoint_iff.mpr ?_)
    have hdist := hd L (Ideal.span {x}) (Ideal.span {y})
    rw [inf_comm, hdist, inf_comm L, inf_comm L, (hx : Disjoint _ L).eq_bot,
      (hy : Disjoint _ L).eq_bot, bot_sup_eq]
  smul_mem' c x hx := by
    refine Disjoint.mono_left ?_ (hx : Disjoint _ L)
    rw [Ideal.span_le, Set.singleton_subset_iff, smul_eq_mul]
    exact Ideal.mul_mem_left _ c (Ideal.subset_span rfl)

theorem mem_disjointCompl {hd : P_104.left R} {L : Ideal R} {x : R} :
    x ∈ disjointCompl hd L ↔ Disjoint (Ideal.span {x} : Ideal R) L := Iff.rfl

/-- `disjointCompl hd L` is disjoint from `L`. -/
theorem disjoint_disjointCompl (hd : P_104.left R) (L : Ideal R) :
    Disjoint (disjointCompl hd L) L := by
  rw [Submodule.disjoint_def]
  intro z hz hzL
  exact (Submodule.disjoint_def.mp (mem_disjointCompl.mp hz)) z (Ideal.subset_span rfl) hzL

/-- `disjointCompl hd L` contains every left ideal disjoint from `L`. -/
theorem le_disjointCompl_iff (hd : P_104.left R) {K L : Ideal R} :
    K ≤ disjointCompl hd L ↔ Disjoint K L :=
  ⟨fun h => (disjoint_disjointCompl hd L).mono_left h, fun h _ hx =>
    h.mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩

/-- **`disjointCompl hd L` is a two-sided ideal** (elementwise form of Tuganbaev 4.37(1)): if
`Rx ∩ L = 0` and `z = c x r ∈ L`, then `w = c x` has `Rw ∩ R(wr) ⊆ Rx ∩ L = 0`, so `z = wr = 0`. -/
theorem disjointCompl_isTwoSided (hd : P_104.left R) (L : Ideal R) :
    (disjointCompl hd L).IsTwoSided := by
  refine ⟨fun {x} r hx => ?_⟩
  rw [mem_disjointCompl, Submodule.disjoint_def]
  intro z hz hzL
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [← mul_assoc] at hzL ⊢
  apply mul_eq_zero_of_disjoint_span_mul hd
  refine Disjoint.mono ?_ ?_ (mem_disjointCompl.mp hx)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ c (Ideal.subset_span rfl)
  · rwa [Ideal.span_le, Set.singleton_subset_iff]

/-! ### Uniformity in element form -/

/-- Left uniformity, element form: nonzero `x, y` have a common nonzero left multiple. -/
theorem exists_mul_eq_mul_ne_zero_of_P_105_left (h : P_105.left R) {x y : R} (hx : x ≠ 0)
    (hy : y ≠ 0) : ∃ a b : R, a * x = b * y ∧ a * x ≠ 0 := by
  obtain ⟨-, h⟩ := h
  have hx' : (Ideal.span {x} : Ideal R) ≠ ⊥ := by simpa using hx
  have hy' : (Ideal.span {y} : Ideal R) ≠ ⊥ := by simpa using hy
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h _ _ hx' hy')
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz.1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz.2
  exact ⟨a, b, ha.trans hb.symm, ha ▸ hz0⟩

/-- Right uniformity, element form: nonzero `x, y` have a common nonzero right multiple. -/
theorem exists_mul_eq_mul_ne_zero_of_P_105_right (h : P_105.right R) {x y : R} (hx : x ≠ 0)
    (hy : y ≠ 0) : ∃ a b : R, x * a = y * b ∧ x * a ≠ 0 := by
  obtain ⟨a, b, hab, hne⟩ := exists_mul_eq_mul_ne_zero_of_P_105_left (R := Rᵐᵒᵖ) h
    (x := MulOpposite.op x) (y := MulOpposite.op y) (by simpa using hx) (by simpa using hy)
  refine ⟨a.unop, b.unop, ?_, ?_⟩
  · apply MulOpposite.op_injective; simpa using hab
  · intro h0; apply hne; apply MulOpposite.unop_injective; simpa using h0

/-- A ring that is uniform on either side is nontrivial. -/
theorem nontrivial_of_P_105_right (h : P_105.right R) : Nontrivial R := by
  obtain ⟨a, b, hab⟩ := h.1.exists_pair_ne
  exact ⟨⟨a.unop, b.unop, fun e => hab (MulOpposite.unop_injective e)⟩⟩

/-! ### Uniformity rules -/

/-- **Tuganbaev 1998, 5.30(5) with `B = 0` (left-handed): a left distributive right uniform ring
is left uniform.**  If `Ru ∩ Rv = 0` with `u, v ≠ 0`, Stephenson gives `t u = 0`, `(1 - t) v = 0`;
right uniformity gives `u a = v b ≠ 0`, but `v b = t v b = t u a = 0`. -/
theorem P_105_left_of_P_105_right (hd : P_104.left R) (hr : P_105.right R) : P_105.left R := by
  refine ⟨nontrivial_of_P_105_right hr, fun I J hI hJ hIJ => ?_⟩
  obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨v, hvJ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hdisj : Disjoint (Ideal.span {u} : Ideal R) (Ideal.span {v}) :=
    (disjoint_iff.mpr hIJ).mono ((Ideal.span_singleton_le_iff_mem _).mpr huI)
      ((Ideal.span_singleton_le_iff_mem _).mpr hvJ)
  obtain ⟨t, ht1, ht2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd hdisj
  obtain ⟨a, b, hab, hne⟩ := exists_mul_eq_mul_ne_zero_of_P_105_right hr hu0 hv0
  have hv : v = t * v := by rw [sub_mul, one_mul, sub_eq_zero] at ht2; exact ht2
  apply hne
  calc u * a = v * b := hab
    _ = t * (v * b) := by rw [← mul_assoc, ← hv]
    _ = t * (u * a) := by rw [hab]
    _ = 0 := by rw [← mul_assoc, ht1, zero_mul]

/-- **Tuganbaev 1998, 5.30(3) with `B = 0` (left-handed): a left distributive subdirectly
irreducible ring is left uniform.**  If `I ∩ J = 0` with `I, J ≠ 0`, then `A = disjointCompl J`
and `B = disjointCompl A` are nonzero two-sided ideals (`I ≤ A`, `J ≤ B`) with `A ∩ B = 0`, so
the monolith lies in `A ∩ B = 0`.  Only "any two nonzero ideals meet" is used. -/
theorem P_105_left_of_P_178 (hd : P_104.left R) (h178 : P_178 R) : P_105.left R := by
  obtain ⟨H, hH, hmin⟩ := h178
  obtain ⟨x, hxH, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hH (by ext x; simp only [TwoSidedIdeal.mem_bot]; exact ⟨hc x, fun h => h ▸ H.zero_mem⟩)
  refine ⟨⟨⟨x, 0, hx0⟩⟩, fun I J hI hJ hIJ => ?_⟩
  set A := disjointCompl hd J with hA
  set B := disjointCompl hd A with hB
  have : A.IsTwoSided := disjointCompl_isTwoSided hd J
  have : B.IsTwoSided := disjointCompl_isTwoSided hd A
  have hne : ∀ (K : Ideal R) [K.IsTwoSided], K ≠ ⊥ → K.toTwoSided ≠ ⊥ := by
    intro K _ hK hc
    apply hK
    rw [eq_bot_iff]
    intro y hy
    have : y ∈ K.toTwoSided := Ideal.mem_toTwoSided.mpr hy
    rw [hc, TwoSidedIdeal.mem_bot] at this
    exact (Submodule.mem_bot R).mpr this
  have hIA : I ≤ A := (le_disjointCompl_iff hd).mpr (disjoint_iff.mpr hIJ)
  have hJB : J ≤ B := (le_disjointCompl_iff hd).mpr (disjoint_disjointCompl hd J).symm
  have hxA : x ∈ A := Ideal.mem_toTwoSided.mp
    (hmin _ (hne A fun h => hI (le_bot_iff.mp (h ▸ hIA))) hxH)
  have hxB : x ∈ B := Ideal.mem_toTwoSided.mp
    (hmin _ (hne B fun h => hJ (le_bot_iff.mp (h ▸ hJB))) hxH)
  exact hx0 ((Submodule.disjoint_def.mp (disjoint_disjointCompl hd A)) x hxB hxA)

/-! ### The Ore condition from uniformity (Tuganbaev 9.36) -/

/-- An additive group is not the union of two subgroups neither of which contains `D`. -/
theorem exists_mem_not_mem_of_not_le {G : Type*} [AddGroup G] {D P₁ P₂ : AddSubgroup G}
    (h₁ : ¬ D ≤ P₁) (h₂ : ¬ D ≤ P₂) : ∃ y ∈ D, y ∉ P₁ ∧ y ∉ P₂ := by
  obtain ⟨d₁, hd₁, hd₁P⟩ := Set.not_subset.mp h₁
  obtain ⟨d₂, hd₂, hd₂P⟩ := Set.not_subset.mp h₂
  by_cases h12 : d₁ ∈ P₂
  · by_cases h21 : d₂ ∈ P₁
    · refine ⟨d₁ + d₂, D.add_mem hd₁ hd₂, fun h => hd₁P ?_, fun h => hd₂P ?_⟩
      · have := P₁.sub_mem h h21; rwa [add_sub_cancel_right] at this
      · have := P₂.add_mem (P₂.neg_mem h12) h; rwa [neg_add_cancel_left] at this
    · exact ⟨d₂, hd₂, h21, hd₂P⟩
  · exact ⟨d₁, hd₁, hd₁P, h12⟩

/-- The Ore colon left ideal `D = {y | y a ∈ R s}` is contained in no additive subgroup `P` that
is closed under right multiplication, satisfies `β s ∈ P ⟹ β ∈ P` and omits `1`: Stephenson's
`α a ∈ R s`, `(1 - α) s = q a` put `α, q ∈ D`, and `q ∈ P` would give `1 - α ∈ P`. -/
theorem not_le_of_stephenson (hd : P_104.left R) (a s : R) (P : AddSubgroup R)
    (hmul : ∀ x ∈ P, ∀ r : R, x * r ∈ P) (hcancel : ∀ β : R, β * s ∈ P → β ∈ P)
    (h1 : (1 : R) ∉ P) :
    ¬ (Submodule.comap (LinearMap.mulRight R a) (Ideal.span {s})).toAddSubgroup ≤ P := by
  intro hle
  obtain ⟨α, c, q, hc, hq⟩ := exists_stephenson hd a s
  have hmemD : ∀ y : R, y * a ∈ (Ideal.span {s} : Ideal R) → y ∈ P := fun y hy => hle hy
  have hα : α ∈ P := hmemD α (hc ▸ Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self s))
  have hqa : q * a ∈ P := hmul q (hmemD q (by
    rw [← hq]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s))) a
  rw [← hq] at hqa
  exact h1 (by simpa using P.add_mem (hcancel _ hqa) hα)

/-- **Tuganbaev 1998, 9.36 (left-handed): a left distributive right uniform ring is left Ore.**
(Tuganbaev: a right distributive left uniform ring is a right order in a right distributive ring,
proved via 9.32.)  The ring is also left uniform (`P_105_left_of_P_105_right`); then
`P₁ = {x | l(x) ≠ 0}` and `P₂ = {x | r(x) ≠ 0}` are additive subgroups (uniformity on each side),
closed under right multiplication, whose union is the set of non-regular elements, and
`not_le_of_stephenson` + `exists_mem_not_mem_of_not_le` produce a regular element of `D`. -/
theorem P_94_left_of_P_105_right (hd : P_104.left R) (hr : P_105.right R) : P_94.left R := by
  have hl := P_105_left_of_P_105_right hd hr
  have := hl.1
  let P₁ : AddSubgroup R :=
    { carrier := {x | ∃ t ≠ 0, t * x = 0}
      zero_mem' := ⟨1, one_ne_zero, mul_zero 1⟩
      add_mem' := by
        rintro x y ⟨t, ht0, ht⟩ ⟨t', ht0', ht'⟩
        obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero_of_P_105_left hl ht0 ht0'
        refine ⟨p * t, hne, ?_⟩
        rw [mul_add, mul_assoc, ht, mul_zero, zero_add, hpq, mul_assoc, ht', mul_zero]
      neg_mem' := by
        rintro x ⟨t, ht0, ht⟩
        exact ⟨t, ht0, by rw [mul_neg, ht, neg_zero]⟩ }
  let P₂ : AddSubgroup R :=
    { carrier := {x | ∃ t ≠ 0, x * t = 0}
      zero_mem' := ⟨1, one_ne_zero, zero_mul 1⟩
      add_mem' := by
        rintro x y ⟨t, ht0, ht⟩ ⟨t', ht0', ht'⟩
        obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero_of_P_105_right hr ht0 ht0'
        refine ⟨t * p, hne, ?_⟩
        rw [add_mul, ← mul_assoc, ht, zero_mul, zero_add, hpq, ← mul_assoc, ht', zero_mul]
      neg_mem' := by
        rintro x ⟨t, ht0, ht⟩
        exact ⟨t, ht0, by rw [neg_mul, ht, neg_zero]⟩ }
  have hP₁ : ∀ x, x ∈ P₁ ↔ ∃ t ≠ 0, t * x = 0 := fun _ => Iff.rfl
  have hP₂ : ∀ x, x ∈ P₂ ↔ ∃ t ≠ 0, x * t = 0 := fun _ => Iff.rfl
  refine SerialOre.P_94_left_of_forall_exists fun a s hs => ?_
  rw [mem_nonZeroDivisors_iff] at hs
  have h₁ : ¬ (Submodule.comap (LinearMap.mulRight R a) (Ideal.span {s})).toAddSubgroup ≤ P₁ := by
    refine not_le_of_stephenson hd a s P₁ ?_ ?_ ?_
    · rintro x ⟨t, ht0, ht⟩ r
      exact ⟨t, ht0, by rw [← mul_assoc, ht, zero_mul]⟩
    · rintro β ⟨t, ht0, ht⟩
      exact ⟨t, ht0, hs.2 _ (by rw [mul_assoc]; exact ht)⟩
    · rintro ⟨t, ht0, ht⟩
      exact ht0 (by simpa using ht)
  have h₂ : ¬ (Submodule.comap (LinearMap.mulRight R a) (Ideal.span {s})).toAddSubgroup ≤ P₂ := by
    refine not_le_of_stephenson hd a s P₂ ?_ ?_ ?_
    · rintro x ⟨t, ht0, ht⟩ r
      by_cases hr0 : r = 0
      · exact ⟨1, one_ne_zero, by simp [hr0]⟩
      obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero_of_P_105_right hr ht0 hr0
      refine ⟨q, fun hq => hne (by rw [hpq, hq, mul_zero]), ?_⟩
      rw [mul_assoc, ← hpq, ← mul_assoc, ht, zero_mul]
    · rintro β ⟨t, ht0, ht⟩
      exact ⟨s * t, fun h => ht0 (hs.1 _ h), by rw [← mul_assoc]; exact ht⟩
    · rintro ⟨t, ht0, ht⟩
      exact ht0 (by simpa using ht)
  obtain ⟨y, hyD, hy₁, hy₂⟩ := exists_mem_not_mem_of_not_le h₁ h₂
  have hyD' : y * a ∈ (Ideal.span {s} : Ideal R) := hyD
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hyD'
  refine ⟨y, mem_nonZeroDivisors_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩, r', hr'.symm⟩
  · by_contra hz0; exact hy₂ ((hP₂ y).mpr ⟨z, hz0, hz⟩)
  · by_contra hz0; exact hy₁ ((hP₁ y).mpr ⟨z, hz0, hz⟩)

/-! ### Rickart rings (Tuganbaev 7.20) -/

/-- Idempotents of a left distributive ring are central (Tuganbaev 5.14(1)); re-export of
`isCentral_of_isIdempotentElem_of_distrib`. -/
theorem idem_comm (hd : P_104.left R) {e : R} (he : IsIdempotentElem e) (z : R) :
    e * z = z * e :=
  isCentral_of_isIdempotentElem_of_distrib hd he z

/-- Left distributive ∧ left Rickart: `x² = 0 ⟹ x = 0`.  With `l(x) = Re`: `x ∈ Re` gives
`x = xe`, `e ∈ l(x)` gives `ex = 0`, and `e` is central. -/
theorem eq_zero_of_mul_self_of_P_72_left (hd : P_104.left R) (h72 : P_72.left R) {x : R}
    (hx : x * x = 0) : x = 0 := by
  obtain ⟨e, he, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 x
  have hmem : ∀ r : R, r * x = 0 ↔ r ∈ Ideal.span {e} := fun r => by
    rw [← hann, mem_leftAnnihilator_singleton]
  have hex : e * x = 0 := (hmem e).mpr (Ideal.mem_span_singleton_self e)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((hmem x).mp hx)
  calc x = c * e * e := by rw [mul_assoc, he.eq, hc]
    _ = x * e := by rw [hc]
    _ = e * x := (idem_comm hd he x).symm
    _ = 0 := hex

/-- Left distributive ∧ right Rickart: `x² = 0 ⟹ x = 0`. -/
theorem eq_zero_of_mul_self_of_P_72_right (hd : P_104.left R) (h72 : P_72.right R) {x : R}
    (hx : x * x = 0) : x = 0 := by
  obtain ⟨e, he, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 (MulOpposite.op x)
  have hmem : ∀ r : R, x * r = 0 ↔ MulOpposite.op r ∈ Ideal.span {e} := fun r => by
    rw [← hann, mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
  have hxe : x * e.unop = 0 := by
    have := (hmem e.unop).mpr (by simp)
    exact this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((hmem x).mp hx)
  have he' : IsIdempotentElem e.unop := by
    unfold IsIdempotentElem; rw [← MulOpposite.unop_mul, he.eq]
  have hxu : x = e.unop * x := by
    have := congrArg MulOpposite.unop hc
    rw [MulOpposite.unop_mul, MulOpposite.unop_op] at this
    rw [← this, ← mul_assoc, he'.eq]
  calc x = e.unop * x := hxu
    _ = x * e.unop := idem_comm hd he' x
    _ = 0 := hxe

/-- A ring with `x² = 0 ⟹ x = 0` is reversible: `ab = 0 ⟹ ba = 0`. -/
theorem mul_eq_zero_comm_of_mul_self {S : Type*} [Ring S]
    (h : ∀ x : S, x * x = 0 → x = 0) {a b : S} (hab : a * b = 0) : b * a = 0 :=
  h _ (by rw [mul_assoc, ← mul_assoc a, hab, zero_mul, mul_zero])

/-- **Left distributive ∧ right Rickart ⟹ left Rickart.**  The ring is reduced, hence reversible,
so `l(x) = r(x) = eR = Re` (`e` central). -/
theorem P_72_left_of_P_72_right (hd : P_104.left R) (h72 : P_72.right R) : P_72.left R := by
  rw [P_72_left_iff_exists_isIdempotentElem]
  intro x
  have hrev : ∀ {a b : R}, a * b = 0 → b * a = 0 := fun hab =>
    mul_eq_zero_comm_of_mul_self (fun _ => eq_zero_of_mul_self_of_P_72_right hd h72) hab
  obtain ⟨e, he, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 (MulOpposite.op x)
  have he' : IsIdempotentElem e.unop := by
    unfold IsIdempotentElem; rw [← MulOpposite.unop_mul, he.eq]
  refine ⟨e.unop, he', ?_⟩
  ext r
  rw [mem_leftAnnihilator_singleton, Ideal.mem_span_singleton']
  have hmem : ∀ r : R, x * r = 0 ↔ MulOpposite.op r ∈ Ideal.span {e} := fun r => by
    rw [← hann, mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff]
  constructor
  · intro hr
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((hmem r).mp (hrev hr))
    refine ⟨c.unop, ?_⟩
    have := congrArg MulOpposite.unop hc
    rw [MulOpposite.unop_mul, MulOpposite.unop_op] at this
    rw [← this, idem_comm hd he']
  · rintro ⟨c, rfl⟩
    apply hrev
    have hxe : x * e.unop = 0 :=
      (hmem e.unop).mpr (by simp)
    rw [← idem_comm hd he' c, ← mul_assoc, hxe, zero_mul]

/-- **Tuganbaev 1998, Theorem 7.20 (1)⟹(4) (left-handed): a left distributive left Rickart ring
is left Ore.**  Let `s` be regular and `a ∈ R`.  Stephenson gives `σ a = h s`, `(1 - σ) s = g a`;
write `l(σ) = Re` with `e` a central idempotent.  Then `u = σ + e g` satisfies
`u a = (h + e) s`, and `u` is regular: `t u = 0` gives (multiplying by `e`) `t e g = 0`, hence
`t σ = 0`, `t = t e`, and `t e s = t e g a = 0`, so `t = 0`; right regularity follows from
reversibility (the ring is reduced). -/
theorem P_94_left_of_P_72_left (hd : P_104.left R) (h72 : P_72.left R) : P_94.left R := by
  have hrev : ∀ {a b : R}, a * b = 0 → b * a = 0 := fun hab =>
    mul_eq_zero_comm_of_mul_self (fun _ => eq_zero_of_mul_self_of_P_72_left hd h72) hab
  refine SerialOre.P_94_left_of_forall_exists fun a s hs => ?_
  rw [mem_nonZeroDivisors_iff] at hs
  obtain ⟨σ, h, g, h1, h2⟩ := exists_stephenson hd a s
  obtain ⟨e, he, hann⟩ := P_72_left_iff_exists_isIdempotentElem.mp h72 σ
  have hmem : ∀ r : R, r * σ = 0 ↔ r ∈ Ideal.span {e} := fun r => by
    rw [← hann, mem_leftAnnihilator_singleton]
  have heσ : e * σ = 0 := (hmem e).mpr (Ideal.mem_span_singleton_self e)
  have hσe : σ * e = 0 := by rw [← idem_comm hd he σ]; exact heσ
  have hes : e * s = e * g * a := by
    rw [mul_assoc, ← h2, ← mul_assoc, mul_sub, mul_one, heσ, sub_zero]
  have hleft : ∀ t : R, t * (σ + e * g) = 0 → t = 0 := by
    intro t ht
    have hteg : t * e * g = 0 := by
      have := congrArg (· * e) ht
      simp only [mul_add, add_mul, zero_mul] at this
      rwa [mul_assoc t σ e, hσe, mul_zero, zero_add, mul_assoc t (e * g) e, mul_assoc e g e,
        ← idem_comm hd he g, ← mul_assoc e e g, he.eq, ← mul_assoc] at this
    have htσ : t * σ = 0 := by
      rw [mul_add, ← mul_assoc, hteg, add_zero] at ht; exact ht
    have hte : t * e = 0 := hs.2 _ (by rw [mul_assoc, hes, ← mul_assoc, ← mul_assoc, hteg,
      zero_mul])
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ((hmem t).mp htσ)
    rw [mul_assoc, he.eq] at hte; exact hte
  refine ⟨σ + e * g, mem_nonZeroDivisors_iff.mpr ⟨fun t ht => hleft t (hrev ht), hleft⟩,
    h + e, ?_⟩
  rw [add_mul, h1, add_mul, ← hes]

/-! ### Bezout (Tuganbaev 9.58(1)) -/

/-- Local–global principle for membership in a principal left ideal: if every maximal left ideal
`M` misses some `g` with `g z ∈ R w`, then `z ∈ R w` (the colon left ideal `(Rw : z)` lies in no
maximal left ideal). -/
theorem mem_span_singleton_of_forall_isMaximal {z w : R}
    (h : ∀ M : Ideal R, M.IsMaximal → ∃ g ∉ M, ∃ r : R, g * z = r * w) :
    z ∈ (Ideal.span {w} : Ideal R) := by
  set Q : Ideal R := Submodule.comap (LinearMap.mulRight R z) (Ideal.span {w})
  have hQ : ∀ g, g ∈ Q ↔ g * z ∈ (Ideal.span {w} : Ideal R) := fun g => Iff.rfl
  by_contra hz
  have hQtop : Q ≠ ⊤ := fun hQ' => hz (by simpa using (hQ 1).mp (hQ' ▸ Submodule.mem_top))
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQtop
  obtain ⟨g, hgM, r, hr⟩ := h M hM
  exact hgM (hQM ((hQ g).mpr (hr ▸ Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self w))))

/-- A ring in which every two-generated left ideal is principal is left Bezout. -/
theorem isBezout_of_span_pair {S : Type*} [Ring S]
    (h : ∀ x y : S, ∃ z : S, Ideal.span {x} ⊔ Ideal.span {y} = Ideal.span {z}) : IsBezout S :=
  ⟨fun I hI => Submodule.fg_induction (motive := fun (I : Submodule S S) _ => I.IsPrincipal)
    (fun x => ⟨⟨x, rfl⟩⟩)
    (fun _ _ _ _ ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ => by
      obtain ⟨z, hz⟩ := h x y
      exact ⟨⟨z, by rw [hx, hy]; exact hz⟩⟩) I hI⟩

/-- Some `x` inverts `ε` modulo the Jacobson radical from the left and right: `ε x ε - ε ∈ J`. -/
theorem exists_mul_mul_sub_mem_jacobson (h31 : P_31 R) (ε : R) :
    ∃ x : R, ε * x * ε - ε ∈ Ring.jacobson R := by
  obtain ⟨y, hy⟩ := h31 (Ideal.Quotient.mk (Ring.jacobson R) ε)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x, (Ideal.Quotient.eq_zero_iff_mem).mp ?_⟩
  rw [map_sub, map_mul, map_mul, ← hy, sub_self]

/-- **The pair step of Tuganbaev 1998, 9.58(1) (left-handed).**  In a left distributive ring
with `R/J(R)` von Neumann regular, `R x₁ + R x₂ = R y` for `y = e x₂ + (1 - e) x₁`, where
`ε x₁ = c x₂`, `(1 - ε) x₂ = d x₁` (Stephenson) and `e = ε x` with `ε x ε ≡ ε (mod J)`.  At a
maximal left ideal `M` (two-sided, completely prime, with the local Ore property `SatData`):
if `ε ∉ M` then `1 - e ∈ M`, and if `ε ∈ M` then `e ∈ M`; in either case two Ore steps produce
`g ∉ M` with `g xᵢ ∈ R y`. -/
theorem exists_span_pair_eq (hd : P_104.left R) (h31 : P_31 R) (x₁ x₂ : R) :
    ∃ y : R, Ideal.span {x₁} ⊔ Ideal.span {x₂} = Ideal.span {y} := by
  obtain ⟨ε, c, d, hc, hd'⟩ := exists_stephenson hd x₁ x₂
  obtain ⟨x, hx⟩ := exists_mul_mul_sub_mem_jacobson h31 ε
  set e := ε * x with he_def
  set y := e * x₂ + (1 - e) * x₁ with hy_def
  have key : ∀ M : Ideal R, M.IsMaximal →
      (∃ g ∉ M, ∃ r : R, g * x₁ = r * y) ∧ (∃ g ∉ M, ∃ r : R, g * x₂ = r * y) := by
    intro M hM
    have sat := DistributiveArmendariz.satData hd hM
    have hJ : Ring.jacobson R ≤ M := by have := hM; exact Ring.jacobson_le_of_isMaximal M
    have hp : ∀ {a b : R}, a * b ∈ M → a ∉ M → b ∈ M := fun {a b} hab ha => by
      by_contra hb; exact sat.mul ha hb hab
    have hp' : ∀ {a b : R}, a * b ∈ M → b ∉ M → a ∈ M := fun {a b} hab hb => by
      by_contra ha; exact sat.mul ha hb hab
    have hsub1 : ∀ {a : R}, a ∈ M → 1 - a ∉ M := fun {a} ha h1 =>
      sat.one (by simpa using M.add_mem h1 ha)
    by_cases hε : ε ∈ M
    · have he : e ∈ M := sat.two ε hε x
      have h1ε : 1 - ε ∉ M := hsub1 hε
      have h1e : 1 - e ∉ M := hsub1 he
      obtain ⟨u, r, hu, hur⟩ := sat.ore e (1 - ε) h1ε
      have hr : r ∈ M := hp' (hur ▸ M.mul_mem_left u he) h1ε
      set g := r * d + u * (1 - e) with hg_def
      have hg : g ∉ M := fun hgM => sat.mul hu h1e (by
        have := M.sub_mem hgM (sat.two r hr d)
        rwa [hg_def, add_sub_cancel_left] at this)
      have hgx : g * x₁ = u * y := by
        calc g * x₁ = r * (d * x₁) + u * (1 - e) * x₁ := by rw [hg_def, add_mul, mul_assoc]
          _ = r * ((1 - ε) * x₂) + u * (1 - e) * x₁ := by rw [hd']
          _ = u * e * x₂ + u * (1 - e) * x₁ := by rw [← mul_assoc r, ← hur]
          _ = u * y := by rw [hy_def]; noncomm_ring
      obtain ⟨v, w, hv, hvw⟩ := sat.ore d g hg
      refine ⟨⟨g, hg, u, hgx⟩, ⟨v * (1 - ε), sat.mul hv h1ε, w * u, ?_⟩⟩
      rw [mul_assoc, hd', ← mul_assoc, hvw, mul_assoc, hgx, mul_assoc]
    · have hex : (ε * x - 1) * ε ∈ M := hJ (by
        have : (ε * x - 1) * ε = ε * x * ε - ε := by noncomm_ring
        rw [this]; exact hx)
      have h1e : 1 - e ∈ M := by
        have := M.neg_mem (hp' hex hε); rwa [neg_sub] at this
      have he : e ∉ M := fun heM => sat.one (by simpa using M.add_mem h1e heM)
      obtain ⟨u, r, hu, hur⟩ := sat.ore (1 - e) ε hε
      have hr : r ∈ M := hp' (hur ▸ M.mul_mem_left u h1e) hε
      set g := u * e + r * c with hg_def
      have hg : g ∉ M := fun hgM => sat.mul hu he (by
        have := M.sub_mem hgM (sat.two r hr c)
        rwa [hg_def, add_sub_cancel_right] at this)
      have hgx : g * x₂ = u * y := by
        calc g * x₂ = u * e * x₂ + r * (c * x₂) := by rw [hg_def, add_mul, mul_assoc r]
          _ = u * e * x₂ + r * (ε * x₁) := by rw [hc]
          _ = u * e * x₂ + u * (1 - e) * x₁ := by rw [← mul_assoc r, ← hur]
          _ = u * y := by rw [hy_def]; noncomm_ring
      obtain ⟨v, w, hv, hvw⟩ := sat.ore c g hg
      refine ⟨⟨v * ε, sat.mul hv hε, w * u, ?_⟩, ⟨g, hg, u, hgx⟩⟩
      rw [mul_assoc, hc, ← mul_assoc, hvw, mul_assoc, hgx, mul_assoc]
  have h1 : x₁ ∈ (Ideal.span {y} : Ideal R) :=
    mem_span_singleton_of_forall_isMaximal fun M hM => (key M hM).1
  have h2 : x₂ ∈ (Ideal.span {y} : Ideal R) :=
    mem_span_singleton_of_forall_isMaximal fun M hM => (key M hM).2
  refine ⟨y, le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h1)
    ((Ideal.span_singleton_le_iff_mem _).mpr h2)) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
    (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_left (Ideal.mul_mem_left _ _
    (Ideal.mem_span_singleton_self _)))

/-- **Tuganbaev 1998, 9.58(1) "⟹" (Bezout half, left-handed): a left distributive ring with
`R/J(R)` von Neumann regular is left Bezout.** -/
theorem P_67_left_of_P_31 (hd : P_104.left R) (h31 : P_31 R) : P_67.left R :=
  isBezout_of_span_pair (exists_span_pair_eq hd h31)

end DistributiveHelpers

end DartLean
