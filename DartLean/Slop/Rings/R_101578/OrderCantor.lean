module

public import Mathlib.Order.Ideal

@[expose] public section

/-! # Cantor's back-and-forth theorem for coloured orders

A colouring `c : α → K` of a linear order is *colour-dense* (`ColourDense c`) if for every colour
`k` and finite sets `lo < hi` there is a point of colour `k` strictly between them (this contains
density, no endpoints, nonemptiness, and density of each colour class). Two countable colour-dense
orders with colourings by the same `K` are isomorphic by a colour-preserving order isomorphism
(`exists_colourIso`). This is Mathlib's `Order.iso_of_countable_dense` with colours carried
through the partial isomorphisms.
-/

namespace DartLean

namespace R_101578

open Order

variable {α β K : Type*} [LinearOrder α] [LinearOrder β]

/-- Every colour occurs strictly between any two finite sets `lo < hi`. -/
def ColourDense (c : α → K) : Prop :=
  ∀ (k : K) (lo hi : Finset α), (∀ x ∈ lo, ∀ y ∈ hi, x < y) →
    ∃ z, c z = k ∧ (∀ x ∈ lo, x < z) ∧ ∀ y ∈ hi, z < y

/-- Finite colour-preserving partial order isomorphisms. -/
def ColourPartialIso (c : α → K) (d : β → K) : Type _ :=
  { f : Finset (α × β) //
    (∀ p ∈ f, ∀ q ∈ f, cmp p.1 q.1 = cmp p.2 q.2) ∧ ∀ p ∈ f, d p.2 = c p.1 }

namespace ColourPartialIso

variable {c : α → K} {d : β → K}

instance : Preorder (ColourPartialIso c d) := Subtype.preorder _

instance : Inhabited (ColourPartialIso c d) :=
  ⟨⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩

theorem exists_across (hd : ColourDense d) (f : ColourPartialIso c d) (a : α) :
    ∃ b : β, d b = c a ∧ ∀ p ∈ f.val, cmp p.1 a = cmp p.2 b := by
  classical
  by_cases h : ∃ b, (a, b) ∈ f.val
  · obtain ⟨b, hb⟩ := h
    exact ⟨b, f.prop.2 _ hb, fun p hp => f.prop.1 _ hp _ hb⟩
  have hsep : ∀ x ∈ {p ∈ f.val | p.1 < a}.image Prod.snd,
      ∀ y ∈ {p ∈ f.val | a < p.1}.image Prod.snd, x < y := by
    intro x hx y hy
    rw [Finset.mem_image] at hx hy
    obtain ⟨p, hp1, rfl⟩ := hx
    obtain ⟨q, hq1, rfl⟩ := hy
    rw [Finset.mem_filter] at hp1 hq1
    rw [← lt_iff_lt_of_cmp_eq_cmp (f.prop.1 _ hp1.1 _ hq1.1)]
    exact lt_trans hp1.2 hq1.2
  obtain ⟨b, hbc, hlo, hhi⟩ := hd (c a) _ _ hsep
  refine ⟨b, hbc, ?_⟩
  rintro ⟨p1, p2⟩ hp
  have : p1 ≠ a := fun he => h ⟨p2, he ▸ hp⟩
  rcases lt_or_gt_of_ne this with hl | hr
  · have : p1 < a ∧ p2 < b :=
      ⟨hl, hlo _ (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨hp, hl⟩, rfl⟩)⟩
    rw [← cmp_eq_lt_iff, ← cmp_eq_lt_iff] at this
    exact this.1.trans this.2.symm
  · have : a < p1 ∧ b < p2 :=
      ⟨hr, hhi _ (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨hp, hr⟩, rfl⟩)⟩
    rw [← cmp_eq_gt_iff, ← cmp_eq_gt_iff] at this
    exact this.1.trans this.2.symm

/-- Swap the two sides. -/
protected def comm (f : ColourPartialIso c d) : ColourPartialIso d c :=
  ⟨f.val.image (Equiv.prodComm _ _), by
    refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
    · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      exact (f.prop.1 _ hp' _ hq').symm
    · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      exact (f.prop.2 _ hp').symm⟩

theorem mem_comm {f : ColourPartialIso c d} {a : α} {b : β} :
    (b, a) ∈ f.comm.val ↔ (a, b) ∈ f.val := by
  simp only [ColourPartialIso.comm, Finset.mem_image, Equiv.prodComm_apply, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨a', b', h, h1, h2⟩ => h1 ▸ h2 ▸ h, fun h => ⟨a, b, h, rfl, rfl⟩⟩

variable (d) in
/-- Partial isomorphisms defined at `a`. -/
def definedAtLeft (hd : ColourDense d) (a : α) : Cofinal (ColourPartialIso c d) where
  carrier := {f | ∃ b : β, (a, b) ∈ f.val}
  isCofinal f := by
    classical
    obtain ⟨b, hbc, a_b⟩ := exists_across hd f a
    refine ⟨⟨insert (a, b) f.val, fun p hp q hq => ?_, fun p hp => ?_⟩,
      ⟨b, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩
    · rw [Finset.mem_insert] at hp hq
      rcases hp with (rfl | pf) <;> rcases hq with (rfl | qf)
      · simp only [cmp_self_eq_eq]
      · rw [cmp_eq_cmp_symm]
        exact a_b _ qf
      · exact a_b _ pf
      · exact f.prop.1 _ pf _ qf
    · rw [Finset.mem_insert] at hp
      rcases hp with rfl | pf
      · exact hbc
      · exact f.prop.2 _ pf

variable (c) in
/-- Partial isomorphisms defined at `b`. -/
def definedAtRight (hc : ColourDense c) (b : β) : Cofinal (ColourPartialIso c d) where
  carrier := {f | ∃ a, (a, b) ∈ f.val}
  isCofinal f := by
    obtain ⟨f', ⟨a, ha⟩, hl⟩ := (definedAtLeft c hc b).isCofinal f.comm
    refine ⟨f'.comm, ⟨a, mem_comm.mpr ha⟩, ?_⟩
    intro p hp
    have : (p.2, p.1) ∈ f'.val := hl (mem_comm.mpr hp)
    exact mem_comm.mpr this

end ColourPartialIso

open ColourPartialIso

/-- **Coloured Cantor theorem.** Two countable colour-dense linear orders with colourings by the
same set of colours are isomorphic by a colour-preserving order isomorphism. -/
theorem exists_colourIso [Countable α] [Countable β] {c : α → K} {d : β → K}
    (hc : ColourDense c) (hd : ColourDense d) : ∃ e : α ≃o β, ∀ a, d (e a) = c a := by
  cases nonempty_encodable α
  cases nonempty_encodable β
  let to_cofinal : α ⊕ β → Cofinal (ColourPartialIso c d) := fun p =>
    Sum.recOn p (definedAtLeft d hd) (definedAtRight c hc)
  let our_ideal : Ideal (ColourPartialIso c d) := idealOfCofinals default to_cofinal
  have hF : ∀ a, ∃ b, ∃ f ∈ our_ideal, (a, b) ∈ f.val := fun a => by
    obtain ⟨f, ⟨b, hb⟩, hf⟩ := cofinal_meets_idealOfCofinals _ to_cofinal (Sum.inl a)
    exact ⟨b, f, hf, hb⟩
  have hG : ∀ b, ∃ a, ∃ f ∈ our_ideal, (a, b) ∈ f.val := fun b => by
    obtain ⟨f, ⟨a, ha⟩, hf⟩ := cofinal_meets_idealOfCofinals _ to_cofinal (Sum.inr b)
    exact ⟨a, f, hf, ha⟩
  choose F hF using hF
  choose G hG using hG
  refine ⟨OrderIso.ofCmpEqCmp F G fun a b => ?_, fun a => ?_⟩
  · obtain ⟨f, hf, ha⟩ := hF a
    obtain ⟨g, hg, hb⟩ := hG b
    obtain ⟨m, _, fm, gm⟩ := our_ideal.directed _ hf _ hg
    exact m.prop.1 (a, _) (fm ha) (_, b) (gm hb)
  · obtain ⟨f, _, ha⟩ := hF a
    exact f.prop.2 _ ha

end R_101578

end DartLean
