module

public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.Annihilators.Annihilator
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

/-! # Opposite comparison in a local right chain stalk without a polynomial identity

Let `S` be a local ring whose principal right ideals form a chain and in which every
homomorphism from a two-generator left ideal to `S` is a right multiplication
(`ExtendsPair`). Let `N` be a two-sided ideal with `S ⧸ N` a domain, put
`W = ℓ(N)` and `H = r(N)`. Assume `W ≠ 0`, `W ⊆ H`, `W` is faithful (`r(W) ⊆ N`), and
`H` is divisible by every element outside `N`. Then principal left ideals of `S`
are comparable.

The argument:
* the colon trick: for `u, v` and a right ideal `I` with `r(I) ≠ 0`, some `b ∉ I`
  satisfies `b (v - t u) = 0` or `b (u - t v) = 0`;
* `S ⧸ N` is left Ore (by pair extension), hence left chain;
* `H` absorbs into `S x` for every `x ∉ H`, split by torsion of `H` over `S ⧸ N`:
  no torsion (direct colon), torsion outside `W` (colon modulo `r(ℓ(W))`), or
  torsion inside `W`, which forces `H = W` (a nonzero map from `H ⧸ (H ∩ S x)` to `H`
  and a second pair extension).

Separately, nilpotent elements kill `W` from the left (a double annihilator argument
that needs only the right chain condition).

The first part of the file sets up the right annihilator `rightAnnIdeal N` as a module over
`S ⧸ N` and compares two of its elements under `ExtendsPair`.
-/


namespace DartLean.PIDistribSI

/-! ## Annihilator layers over a quotient -/

section AnnihilatorLayers

open MulOpposite

variable {R : Type*} [Ring R]

theorem compare_right (h : P_76.right R) (a b : R) :
    (∃ q, a = b * q) ∨ ∃ q, b = a * q := by
  rcases h (Ideal.span {op a}) (Ideal.span {op b}) with hab | hba
  · left
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hab (Ideal.mem_span_singleton_self _))
    exact ⟨q.unop, (congrArg unop hq).symm⟩
  · right
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hba (Ideal.mem_span_singleton_self _))
    exact ⟨q.unop, (congrArg unop hq).symm⟩

/-- The right annihilator of a two-sided ideal, viewed as a left module. -/
def rightAnnIdeal (N : TwoSidedIdeal R) : Ideal R where
  carrier := {x | ∀ n ∈ N, n * x = 0}
  add_mem' {x y} hx hy := fun n hn => by rw [mul_add, hx n hn, hy n hn, zero_add]
  zero_mem' := fun n _ => mul_zero n
  smul_mem' r x hx := fun n hn => by
    change n * (r * x) = 0
    rw [← mul_assoc, hx _ (N.mul_mem_right _ _ hn)]

section Quotient

variable (N : TwoSidedIdeal R)

theorem rightAnn_torsion : Module.IsTorsionBySet R (rightAnnIdeal N) N.asIdeal :=
  fun x n => Subtype.ext (x.property _ (TwoSidedIdeal.mem_asIdeal.mp n.property))

abbrev AnnQuotient := R ⧸ N.asIdeal

abbrev annMk : R →+* AnnQuotient N := Ideal.Quotient.mk _

noncomputable instance : Module (AnnQuotient N) (rightAnnIdeal N) := (rightAnn_torsion N).module

theorem annMk_smul (x : R) (y : rightAnnIdeal N) :
    ((annMk N x • y : rightAnnIdeal N) : R) = x * y := by
  rw [Module.IsTorsionBySet.mk_smul (rightAnn_torsion N)]
  rfl

theorem annMk_eq_zero {x : R} : annMk N x = 0 ↔ x ∈ N :=
  Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal

end Quotient

end AnnihilatorLayers

/-! ## Comparison of the annihilator layer and left principal ideals in a stalk -/

section StalkComparison

open MulOpposite

variable {S : Type*} [Ring S]

/-- Every compatible pair of values on two left generators extends by a single
right multiplier. -/
def ExtendsPair (S : Type*) [Ring S] : Prop :=
  ∀ x y u v : S, (∀ a b : S, a * x + b * y = 0 → a * u + b * v = 0) →
    ∃ z, x * z = u ∧ y * z = v

theorem uniform_of_extendsPair [IsLocalRing S] (hext : ExtendsPair S)
    {x y : S} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ a b : S, a * x = b * y ∧ a * x ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨z, hxz, hyz⟩ := hext x y x 0 fun a b hab => by
    rw [mul_zero, add_zero]
    exact hn a (-b) (by rw [neg_mul, ← eq_neg_of_add_eq_zero_left hab])
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self z with hu | hu
  · exact hy (hu.mul_left_eq_zero.mp hyz)
  · exact hx (hu.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, hxz, sub_self]))

theorem compare_rightAnnIdeal_of_divisible [IsLocalRing S] (N : TwoSidedIdeal S)
    (hleft : P_76.left (AnnQuotient N)) (hright : P_76.right S)
    (hext : ExtendsPair S)
    (hdiv : ∀ a : S, a ∉ N → ∀ w : rightAnnIdeal N, ∃ z : rightAnnIdeal N, a * z.val = w.val)
    (x y : rightAnnIdeal N) : (∃ a : S, x.val = a * y.val) ∨ ∃ a : S, y.val = a * x.val := by
  classical
  have cmp (a b : S) : (∃ t : S, annMk N a = annMk N (t * b)) ∨
      ∃ t : S, annMk N b = annMk N (t * a) := by
    rcases hleft (Ideal.span {annMk N a}) (Ideal.span {annMk N b}) with h | h
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact Or.inl ⟨t, by rw [map_mul, ht]⟩
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact Or.inr ⟨t, by rw [map_mul, ht]⟩
  have scalar_eq {a b : S} (hab : annMk N a = annMk N b) (z : rightAnnIdeal N) :
      a * z.val = b * z.val := by
    rw [← annMk_smul N a z, ← annMk_smul N b z, hab]
  have cyclic (a b : S) (z : rightAnnIdeal N) :
      (∃ c : S, a * z.val = c * (b * z.val)) ∨ ∃ c : S, b * z.val = c * (a * z.val) :=
    (cmp a b).imp
      (fun ⟨c, hc⟩ => ⟨c, (scalar_eq hc z).trans (mul_assoc _ _ _)⟩)
      (fun ⟨c, hc⟩ => ⟨c, (scalar_eq hc z).trans (mul_assoc _ _ _)⟩)
  by_cases htor : ∃ (b : S) (n : rightAnnIdeal N), b ∉ N ∧ n.val ≠ 0 ∧ b * n.val = 0
  · obtain ⟨b, n, hb, hn, hbn⟩ := htor
    by_contra H
    obtain ⟨X, hX⟩ := hdiv b hb x
    obtain ⟨Y, hY⟩ := hdiv b hb y
    have Hx : ¬ ∃ t : S, x.val = t * Y.val := by
      rintro ⟨t, ht⟩
      exact H (by simpa only [← hY, ht] using cyclic t b Y)
    have Hy : ¬ ∃ t : S, y.val = t * X.val := by
      rintro ⟨t, ht⟩
      exact H (by simpa only [← hX, ht] using cyclic b t X)
    have sep (U V : rightAnnIdeal N) (hs : ¬ ∃ t : S, b * V.val = t * U.val) :
        ∃ c : S, U.val * c = 0 ∧ V.val * c = n.val := by
      apply hext U.val V.val 0 n.val
      intro r s hrel
      rw [mul_zero, zero_add]
      rcases cmp s b with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [scalar_eq ht n, mul_assoc, hbn, mul_zero]
      · exfalso
        apply hs
        refine ⟨t * (-r), ?_⟩
        have Heq : s * V.val = (-r) * U.val := by
          rw [neg_mul, eq_neg_of_add_eq_zero_right hrel]
        rw [scalar_eq ht V, mul_assoc, Heq, mul_assoc]
    obtain ⟨f, hfX, hfY⟩ := sep X Y (by rw [hY]; exact Hy)
    obtain ⟨g, hgY, hgX⟩ := sep Y X (by rw [hX]; exact Hx)
    rcases compare_right hright f g with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hn (by rw [← hfY, ht, ← mul_assoc, hgY, zero_mul])
    · exact hn (by rw [← hgX, ht, ← mul_assoc, hfX, zero_mul])
  · have hfree (b : S) (n : rightAnnIdeal N) (hb : b ∉ N) (hn : b * n.val = 0) : n.val = 0 :=
      by_contra fun hn' => htor ⟨b, n, hb, hn', hn⟩
    by_cases hx : x.val = 0
    · exact Or.inl ⟨0, hx.trans (zero_mul _).symm⟩
    by_cases hy : y.val = 0
    · exact Or.inr ⟨0, hy.trans (zero_mul _).symm⟩
    obtain ⟨a, b, hab, hne⟩ := uniform_of_extendsPair hext hx hy
    have ha : a ∉ N := fun h => hne (x.property a h)
    have hb : b ∉ N := fun h => hne (hab.trans (y.property b h))
    rcases compare_right hright a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine Or.inr ⟨c, (sub_eq_zero.mp (hfree b (c • x - y) hb ?_)).symm⟩
      change b * (c * x.val - y.val) = 0
      rw [mul_sub, ← mul_assoc, hab, sub_self]
    · refine Or.inl ⟨c, sub_eq_zero.mp (hfree a (x - c • y) ha ?_)⟩
      change a * (x.val - c * y.val) = 0
      rw [mul_sub, ← mul_assoc, hab, sub_self]

end StalkComparison

/-! ## Opposite comparison of principal left ideals -/

section StalkLeftChain

open MulOpposite

variable {S : Type*} [Ring S]

theorem rightAnn_le_or (hright : P_76.right S) (x y : S) :
    (∀ z, x * z = 0 → y * z = 0) ∨ ∀ z, y * z = 0 → x * z = 0 := by
  rcases hright (leftAnnihilator {op x}) (leftAnnihilator {op y}) with h | h
  · exact Or.inl fun z hz => congrArg unop
      (mem_leftAnnihilator_singleton.mp (h (mem_leftAnnihilator_singleton.mpr (unop_injective hz))))
  · exact Or.inr fun z hz => congrArg unop
      (mem_leftAnnihilator_singleton.mp (h (mem_leftAnnihilator_singleton.mpr (unop_injective hz))))

/-- The colon trick: if a right-closed set `I` has a nonzero right annihilator, then
for every pair `u, v` some `b ∉ I` cancels a difference `v - t u` or `u - t v`. -/
theorem exists_colon_cancel (hright : P_76.right S) (hext : ExtendsPair S) (I : Set S)
    (hI : ∀ b ∈ I, ∀ q : S, b * q ∈ I) {y₀ : S} (hy₀ : y₀ ≠ 0) (hIy : ∀ b ∈ I, b * y₀ = 0)
    (u v : S) : ∃ b ∉ I, ∃ t : S, b * (v - t * u) = 0 ∨ b * (u - t * v) = 0 := by
  have key (x y : S) (hxy : ∀ z, x * z = 0 → y * z = 0) :
      ∃ b ∉ I, ∃ t : S, b * (y - t * x) = 0 ∨ b * (x - t * y) = 0 := by
    by_contra H
    obtain ⟨z, hzy, hzx⟩ := hext y x y₀ 0 fun a b hab => by
      rw [mul_zero, add_zero]
      by_cases ha : a ∈ I
      · exact hIy a ha
      exfalso
      have hab' : a * y = -b * x := by rw [neg_mul, eq_neg_of_add_eq_zero_left hab]
      rcases compare_right hright (-b) a with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact H ⟨a, ha, t, Or.inl (by rw [mul_sub, ← mul_assoc, ← ht, hab', sub_self])⟩
      · have hb : -b ∉ I := fun hb => ha (ht ▸ hI _ hb t)
        exact H ⟨-b, hb, t, Or.inr (by rw [mul_sub, ← mul_assoc, ← ht, ← hab', sub_self])⟩
    exact hy₀ (hzy.symm.trans (hxy z hzx))
  rcases rightAnn_le_or hright u v with h | h
  · exact key u v h
  · obtain ⟨b, hb, t, ht⟩ := key v u h
    exact ⟨b, hb, t, ht.symm⟩

variable (N : TwoSidedIdeal S)

theorem mem_of_mul_mem_of_isDomain [IsDomain (AnnQuotient N)] {a b : S} (hab : a * b ∈ N) :
    a ∈ N ∨ b ∈ N := by
  have hz : annMk N a * annMk N b = 0 := by rw [← map_mul, annMk_eq_zero]; exact hab
  exact (mul_eq_zero.mp hz).imp (annMk_eq_zero N).mp (annMk_eq_zero N).mp

theorem exists_mem_eq_mul_of_notMem [IsDomain (AnnQuotient N)] (hright : P_76.right S)
    {b : S} (hb : b ∉ N) {n : S} (hn : n ∈ N) : ∃ z ∈ N, n = b * z := by
  rcases compare_right hright n b with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact ⟨z, ((mem_of_mul_mem_of_isDomain N (hz ▸ hn)).resolve_left hb), hz⟩
  · exact (hb (hz ▸ N.mul_mem_right _ _ hn)).elim

/-- A nilpotent element kills the left annihilator of `N` from the left. -/
theorem nilpotent_mul_of_mem_annL [IsDomain (AnnQuotient N)] (hright : P_76.right S)
    {n k : S} (hn : IsNilpotent n) (hk : ∀ m ∈ N, k * m = 0) : n * k = 0 := by
  classical
  let W : S → Prop := fun z => ∀ m ∈ N, z * m = 0
  have hWr (z q : S) (hz : W z) : W (z * q) := fun m hm => by
    rw [mul_assoc, hz _ (N.mul_mem_left _ _ hm)]
  have hnN : n ∈ N := by
    have : IsNilpotent (annMk N n) := hn.map (annMk N)
    exact (annMk_eq_zero N).mp this.eq_zero
  by_cases h1 : W 1
  · rw [show n = 0 by simpa using h1 n hnN, zero_mul]
  obtain ⟨m, hm⟩ := hn
  have hex : ∃ i, W (n ^ (i + 1)) := ⟨m, by
    rw [pow_succ, hm, zero_mul]; intro _ _; exact zero_mul _⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, W (n ^ (i + 1)) ∧ ∀ j < i, ¬ W (n ^ (j + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hti : ¬ W (n ^ i) := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0, pow_zero]; exact h1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hmin j (by omega)
  rcases compare_right hright (n ^ i) k with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact (hti (hq ▸ hWr k q hk)).elim
  · by_cases hqN : q ∈ N
    · rw [hq, ← mul_assoc, ← pow_succ']
      exact hi q hqN
    · refine (hti fun m' hm' => ?_).elim
      obtain ⟨l, hl, rfl⟩ := exists_mem_eq_mul_of_notMem N hright hqN hm'
      rw [← mul_assoc, ← hq, hk l hl]

/-- PI-free opposite comparison in a local right chain stalk with a faithful annihilator layer. -/
theorem compare_left_of_faithful_layer [IsLocalRing S] [IsDomain (AnnQuotient N)]
    (hright : P_76.right S) (hext : ExtendsPair S)
    (hHdiv : ∀ a : S, a ∉ N → ∀ w : rightAnnIdeal N, ∃ z : rightAnnIdeal N, a * z.val = w.val)
    (hWH : ∀ k : S, (∀ n ∈ N, k * n = 0) → k ∈ rightAnnIdeal N)
    (hfaith : ∀ s : S, (∀ k : S, (∀ n ∈ N, k * n = 0) → k * s = 0) → s ∈ N)
    {w : S} (hwW : ∀ n ∈ N, w * n = 0) (hw : w ≠ 0) (u v : S) :
    (∃ b : S, u = b * v) ∨ ∃ b : S, v = b * u := by
  classical
  let H := rightAnnIdeal N
  have hwH : w ∈ H := hWH w hwW
  have hprime {a b : S} (hab : a * b ∈ N) : a ∈ N ∨ b ∈ N := mem_of_mul_mem_of_isDomain N hab
  have hker (a y : S) (ha : a ∉ N) (hy : a * y = 0) : y ∈ H := by
    obtain ⟨t, ht⟩ := hHdiv a ha ⟨w, hwH⟩
    rcases compare_right hright y t.val with ⟨b, hb⟩ | ⟨b, hb⟩
    · rw [hb]
      intro n hn
      rw [← mul_assoc, t.property n hn, zero_mul]
    · exact (hw (by
        change a * t.val = w at ht
        rw [← ht, hb, ← mul_assoc, hy, zero_mul])).elim
  -- `S ⧸ N` is left Ore, hence (being right chain) left chain.
  have hBcmp (a c : S) : (∃ e, a - e * c ∈ N) ∨ ∃ e, c - e * a ∈ N := by
    by_cases ha : a ∈ N
    · exact Or.inl ⟨0, by simpa using ha⟩
    by_cases hc : c ∈ N
    · exact Or.inr ⟨0, by simpa using hc⟩
    by_cases hore : ∃ s t : S, s * a - t * c ∈ N ∧ s * a ∉ N
    · obtain ⟨s, t, hst, hsa⟩ := hore
      have hs : s ∉ N := fun h => hsa (N.mul_mem_right _ _ h)
      have hta : t * c ∉ N := fun h => hsa (by simpa using N.add_mem hst h)
      have ht : t ∉ N := fun h => hta (N.mul_mem_right _ _ h)
      rcases compare_right hright t s with ⟨e, he⟩ | ⟨e, he⟩
      · refine Or.inl ⟨e, (hprime (a := s) ?_).resolve_left hs⟩
        rw [mul_sub, ← mul_assoc, ← he]
        exact hst
      · refine Or.inr ⟨e, (hprime (a := t) ?_).resolve_left ht⟩
        rw [mul_sub, ← mul_assoc, ← he]
        simpa using N.neg_mem hst
    · exfalso
      have hore' (s t : S) (hst : s * a - t * c ∈ N) : s * a ∈ N := by
        by_contra h
        exact hore ⟨s, t, hst, h⟩
      obtain ⟨z, hz1, hz2⟩ := hext a c w 0 fun s t hst => by
        rw [mul_zero, add_zero]
        have : s * a ∈ N := hore' s (-t) (by rw [neg_mul, sub_neg_eq_add, hst]; exact N.zero_mem)
        exact hwH s ((hprime this).resolve_right ha)
      obtain ⟨z', hz1', hz2'⟩ := hext a c 0 w fun s t hst => by
        rw [mul_zero, zero_add]
        have h1 : (-s) * a ∈ N := hore' (-s) t (by
          rw [neg_mul, ← neg_add', hst, neg_zero]; exact N.zero_mem)
        have h2 : t * c ∈ N := by
          rw [eq_neg_of_add_eq_zero_right hst, ← neg_mul]; exact h1
        exact hwH t ((hprime h2).resolve_right hc)
      rcases compare_right hright z z' with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact hw (by rw [← hz1, hq, ← mul_assoc, hz1', zero_mul])
      · exact hw (by rw [← hz2', hq, ← mul_assoc, hz2, zero_mul])
  have hleftq : P_76.left (AnnQuotient N) := by
    intro I J
    by_contra hIJ
    rw [not_or, not_le_iff_exists_mem_notMem, not_le_iff_exists_mem_notMem] at hIJ
    obtain ⟨⟨a, haI, haJ⟩, ⟨c, hcJ, hcI⟩⟩ := hIJ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rcases hBcmp a c with ⟨e, he⟩ | ⟨e, he⟩
    · apply haJ
      have : annMk N a = annMk N e * annMk N c := by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, annMk_eq_zero]; exact he
      change annMk N a ∈ J
      rw [this]
      exact J.mul_mem_left _ hcJ
    · apply hcI
      have : annMk N c = annMk N e * annMk N a := by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, annMk_eq_zero]; exact he
      change annMk N c ∈ I
      rw [this]
      exact I.mul_mem_left _ haI
  have hcmp := compare_rightAnnIdeal_of_divisible N hleftq hright hext hHdiv
  have hNset : ∀ b ∈ (N : Set S), ∀ q : S, b * q ∈ (N : Set S) :=
    fun b hb q => N.mul_mem_right _ _ hb
  have hNw : ∀ b ∈ (N : Set S), b * w = 0 := fun b hb => hwH b hb
  -- Absorption: `H ⊆ S x` for every `x ∉ H`.
  have absorb (x : S) (hx : x ∉ H) (k : S) (hk : k ∈ H) : ∃ q, k = q * x := by
    by_cases hA : ∃ c m : S, c ∉ N ∧ m ∈ H ∧ (¬ ∀ n ∈ N, m * n = 0) ∧ c * m = 0
    · -- A torsion element outside `W`: compare modulo `r(ℓ(W))`.
      obtain ⟨c, m, hc, hmH, hmW, hcm⟩ := hA
      let I : Set S := {b | ∀ z : S, (∀ n ∈ N, z * n = 0) → b * z = 0}
      have hcI : c ∈ I := by
        intro z hz
        rcases compare_right hright m z with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact (hmW fun n hn => by rw [hq, mul_assoc, hz _ (N.mul_mem_left _ _ hn)]).elim
        · rw [hq, ← mul_assoc, hcm, zero_mul]
      have hIq : ∀ b ∈ I, ∀ q : S, b * q ∈ I := fun b hb q z hz => by
        rw [mul_assoc]
        exact hb _ fun n hn => by rw [mul_assoc, hz n hn, mul_zero]
      have hstep (b y : S) (hb : b ∉ I) (hy : b * y = 0) : ∀ i ∈ I, i * y = 0 := by
        intro i hi
        by_contra hiy
        apply hb
        intro z hz
        rcases compare_right hright z y with ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [hq, ← mul_assoc, hy, zero_mul]
        · exact (hiy (by rw [hq, ← mul_assoc, hi z hz, zero_mul])).elim
      have hNI : ∀ n ∈ N, n ∈ I := fun n hn z hz => (hWH z hz) n hn
      obtain ⟨k', hk'⟩ := hHdiv c hc ⟨k, hk⟩
      obtain ⟨b, hb, t, hbt⟩ :=
        exists_colon_cancel hright hext I hIq hw (fun b hb => hb w hwW) x k'.val
      rcases hbt with hbt | hbt
      · have h1 := hstep b _ hb hbt c hcI
        refine ⟨c * t, ?_⟩
        rw [mul_sub, sub_eq_zero] at h1
        change c * k'.val = k at hk'
        rw [← hk', h1, mul_assoc]
      · exfalso
        apply hx
        have h1 := hstep b _ hb hbt
        have h2 : x - t * k'.val ∈ H := fun n hn => h1 n (hNI n hn)
        simpa using H.add_mem h2 (H.mul_mem_left t k'.property)
    have hT (c m : S) (hc : c ∉ N) (hm : m ∈ H) (hcm : c * m = 0) : ∀ n ∈ N, m * n = 0 := by
      by_contra h
      exact hA ⟨c, m, hc, hm, h, hcm⟩
    by_cases hT0 : ∃ c m : S, c ∉ N ∧ m ∈ H ∧ m ≠ 0 ∧ c * m = 0
    · -- Torsion exists, and lies in `W`: then `H = W`.
      obtain ⟨u, z₀, hu, hz₀H, hz₀, huz⟩ := hT0
      have hHW (m : S) (hm : m ∈ H) : ∀ n ∈ N, m * n = 0 := by
        by_contra hmW
        rcases hcmp ⟨m, hm⟩ ⟨z₀, hz₀H⟩ with ⟨a, ha⟩ | ⟨a, ha⟩
        · change m = a * z₀ at ha
          exact hmW fun n hn => by rw [ha, mul_assoc, hT u z₀ hu hz₀H huz n hn, mul_zero]
        · change z₀ = a * m at ha
          have hua : u * a ∈ N := by
            by_contra h
            exact hmW (hT _ m h hm (by rw [mul_assoc, ← ha]; exact huz))
          exact hz₀ (by rw [ha]; exact hm a ((hprime hua).resolve_left hu))
      by_contra hkx
      let M'' : S → Prop := fun m => m ∈ H ∧ ∃ q, m = q * x
      have hkM : ¬ M'' k := fun ⟨_, hq⟩ => hkx hq
      have hMl (e m : S) (hm : M'' m) : M'' (e * m) := by
        obtain ⟨hmH, q, hq⟩ := hm
        exact ⟨H.mul_mem_left e hmH, e * q, by rw [hq, mul_assoc]⟩
      -- Step 1: a nonzero map `H ⧸ (H ∩ S x) → H`, i.e. some `s ∉ N` killing `H ∩ S x`.
      have hs : ∃ s, s ∉ N ∧ ∀ m, M'' m → m * s = 0 := by
        by_contra hs
        have hs' (s : S) (h : ∀ m, M'' m → m * s = 0) : s ∈ N := by
          by_contra h'
          exact hs ⟨s, h', h⟩
        have huH (y : S) (hy : y ∈ H) : M'' (u * y) := by
          by_cases hyM : M'' y
          · exact hMl u y hyM
          by_contra huy
          have hL : ∃ a, M'' (a * y) ∧ a * z₀ ≠ 0 := by
            by_contra hL
            have hL' (a : S) (ha : M'' (a * y)) : a * z₀ = 0 := by
              by_contra h
              exact hL ⟨a, ha, h⟩
            obtain ⟨s, hys, -⟩ := hext y 0 z₀ 0 fun a b hab => by
              rw [mul_zero, add_zero] at hab ⊢
              exact hL' a (by rw [hab]; exact ⟨H.zero_mem, 0, (zero_mul _).symm⟩)
            have hsN : s ∈ N := hs' s fun m hm => by
              obtain ⟨hmH, q, hq⟩ := hm
              rcases hcmp ⟨m, hmH⟩ ⟨y, hy⟩ with ⟨a, ha⟩ | ⟨a, ha⟩
              · change m = a * y at ha
                rw [ha, mul_assoc, hys]
                exact hL' a (by rw [← ha]; exact ⟨hmH, q, hq⟩)
              · change y = a * m at ha
                exact (hyM ⟨hy, a * q, by rw [ha, hq, mul_assoc]⟩).elim
            exact hz₀ (by rw [← hys]; exact hHW y hy s hsN)
          obtain ⟨a, haM, haz⟩ := hL
          rcases hBcmp a u with ⟨e, he⟩ | ⟨e, he⟩
          · apply haz
            have h1 : (a - e * u) * z₀ = 0 := hz₀H _ he
            rwa [sub_mul, mul_assoc, huz, mul_zero, sub_zero] at h1
          · apply huy
            have h1 : (u - e * a) * y = 0 := hy _ he
            rw [sub_mul, sub_eq_zero, mul_assoc] at h1
            rw [h1]
            exact hMl e _ haM
        obtain ⟨k', hk'⟩ := hHdiv u hu ⟨k, hk⟩
        change u * k'.val = k at hk'
        exact hkM (hk' ▸ huH k'.val k'.property)
      obtain ⟨s, hsN, hMs⟩ := hs
      -- Step 2: a second pair extension puts `x` into `ℓ(N) = W ⊆ H`.
      obtain ⟨y', hy'W, hy's⟩ : ∃ y', (∀ n ∈ N, y' * n = 0) ∧ y' * s ≠ 0 := by
        by_contra h
        exact hsN (hfaith s fun k hk => by
          by_contra h'
          exact h ⟨k, hk, h'⟩)
      obtain ⟨d, hxd, hyd⟩ := hext x y' 0 (y' * s) fun a b hab => by
        rw [mul_zero, zero_add, ← mul_assoc]
        apply hMs
        refine ⟨H.mul_mem_left b (hWH y' hy'W), -a, ?_⟩
        rw [neg_mul, eq_neg_of_add_eq_zero_right hab]
      have hdN : d ∉ N := fun hd => hy's (by rw [← hyd]; exact hy'W d hd)
      apply hx
      apply hWH
      intro n hn
      obtain ⟨l, -, hl⟩ := exists_mem_eq_mul_of_notMem N hright hdN hn
      rw [hl, ← mul_assoc, hxd, zero_mul]
    · -- No torsion: the colon trick cancels directly.
      have hfree (c m : S) (hc : c ∉ N) (hcm : c * m = 0) : m = 0 := by
        by_contra hm
        exact hT0 ⟨c, m, hc, hker c m hc hcm, hm, hcm⟩
      obtain ⟨b, hb, t, hbt⟩ := exists_colon_cancel hright hext N hNset hw hNw x k
      rcases hbt with hbt | hbt
      · exact ⟨t, sub_eq_zero.mp (hfree b _ hb hbt)⟩
      · exfalso
        apply hx
        have h2 : x - t * k ∈ H := hker b _ hb hbt
        simpa using H.add_mem h2 (H.mul_mem_left t hk)
  obtain ⟨b, hb, t, hbt⟩ := exists_colon_cancel hright hext N hNset hw hNw u v
  rcases hbt with h | h
  · have hh := hker b _ hb h
    by_cases hu : u ∈ H
    · have hv : v ∈ H := by simpa using H.add_mem hh (H.mul_mem_left t hu)
      exact hcmp ⟨u, hu⟩ ⟨v, hv⟩
    · obtain ⟨q, hq⟩ := absorb u hu _ hh
      exact Or.inr ⟨q + t, by rw [add_mul, ← hq, sub_add_cancel]⟩
  · have hh := hker b _ hb h
    by_cases hv : v ∈ H
    · have hu : u ∈ H := by simpa using H.add_mem hh (H.mul_mem_left t hv)
      exact hcmp ⟨u, hu⟩ ⟨v, hv⟩
    · obtain ⟨q, hq⟩ := absorb v hv _ hh
      exact Or.inl ⟨q + t, by rw [add_mul, ← hq, sub_add_cancel]⟩

end StalkLeftChain

end DartLean.PIDistribSI
