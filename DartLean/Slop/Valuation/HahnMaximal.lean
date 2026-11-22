module

public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.Completion.LinearCompact
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-!
# Hahn-series valuation rings are maximal valuation rings

This file proves **Kaplansky maximality** for the canonical valuation subring of a Hahn-series
field, in the congruence form used by `DartLean/Slop/RingProperties/P_167/Def.lean`.

## Main results

* `Torch.IsUniserial.of_surjective`, `Torch.IsMaximalCongruence.quotient` and
  `Torch.IsMaximalValuationRing.isAlmostMaximal` — a maximal valuation ring is an almost maximal
  valuation ring (general, for any commutative ring).
* `Torch.IsUniserial.of_preValuationRing` — any commutative (pre)valuation ring is uniserial.
* `HahnMaximal.isMaximalValuationRing` — for `Γ` a linearly ordered abelian group and `k` a
  field, any valuation subring `O` of `HahnSeries Γ k` whose members are exactly the series of
  nonnegative valuation is a **maximal valuation ring**.

## The proof

Write `v = HahnSeries.order`.  For an ideal `J` of `O` put
`ordSet J = {γ | ∃ f ∈ J, f ≠ 0 ∧ v f = γ}`.

1. `ordSet J` is **upward closed** (multiply by the monomial `t^(δ-γ)`, which lies in `O`), and
   `f ∈ J ↔ f = 0 ∨ v f ∈ ordSet J` (if `g ∈ J` has `v g = v f` then `f/g` has valuation `0`,
   hence lies in `O`, and `f = (f/g)·g`).  Consequently `ordSet (J₁ ⊔ J₂) ⊆ ordSet J₁ ∪ ordSet J₂`.
2. Uniseriality is free: `O` is a valuation ring.
3. Given `r : ι → O` and `J : ι → Ideal O` with `r i - r j ∈ J i ⊔ J j`, the solution is built
   **coefficientwise**: `x γ = (r i).coeff γ` for any `i` with `γ ∉ ordSet (J i)`, and `0` if no
   such `i` exists.  Step 1 makes this well defined, and — because `γ ∉ ordSet (J i)` forces
   `δ ∉ ordSet (J i)` for every `δ ≤ γ` — `x` agrees with a *single* `r i` on the whole down-set
   `{δ ≤ γ}`.  That is what makes the support of `x` well-ordered, and it also gives `x ∈ O` and
   `x - r i ∈ J i`.

## References

The statement is originally W. Krull, *Allgemeine Bewertungstheorie*, J. Reine Angew. Math. **167**
(1932), 160–196, p. 191 ("any field of formal power series is maximal in its natural valuation"),
as recorded in the introduction of I. Kaplansky, *Maximal fields with valuations*, Duke Math. J.
**9** (1942), 303–321.  Kaplansky's route is
via pseudo-convergent sequences (his Theorem 4 characterises maximality that way); the
congruence/linear-compactness route used here is much shorter to formalize.

"Maximal" in Krull/Kaplansky's sense (no proper immediate extension) is equivalent to the
congruence form proved here — equivalently, to linear compactness of the valuation ring; see
`Torch.isMaximalValuationRing_iff` for the bridge to `DartLean.IsLinearlyCompact` / `P_170`.
-/

noncomputable section

universe u v

namespace DartLean

namespace Torch

/-! ### General transfer lemmas -/

section Quotient

variable {A : Type u} [CommRing A]

/-- Uniseriality passes to any surjective image, in particular to quotients. -/
theorem IsUniserial.of_surjective {B : Type v} [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (h : IsUniserial A) : IsUniserial B := by
  intro I J
  rcases h (I.comap f) (J.comap f) with hle | hle
  · exact Or.inl ((Ideal.comap_le_comap_iff_of_surjective f hf I J).mp hle)
  · exact Or.inr ((Ideal.comap_le_comap_iff_of_surjective f hf J I).mp hle)

/-- The congruence property passes to quotients: a system of congruences over `A ⧸ I` lifts to
a system over `A` (take any lifts of the residues, and comap the ideals). -/
theorem IsMaximalCongruence.quotient (h : IsMaximalCongruence A) (I : Ideal A) :
    IsMaximalCongruence (A ⧸ I) := by
  classical
  intro ι r J hpair
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  choose R hR using fun i => hsurj (r i)
  have hker : ∀ i, RingHom.ker (Ideal.Quotient.mk I) ≤ (J i).comap (Ideal.Quotient.mk I) := by
    intro i x hx
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact (J i).zero_mem
  have hcomap_sup : ∀ i j, (J i ⊔ J j).comap (Ideal.Quotient.mk I) =
      (J i).comap (Ideal.Quotient.mk I) ⊔ (J j).comap (Ideal.Quotient.mk I) := by
    intro i j
    have h1 : (((J i).comap (Ideal.Quotient.mk I) ⊔
        (J j).comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I)) = J i ⊔ J j := by
      rw [Ideal.map_sup, Ideal.map_comap_of_surjective _ hsurj,
        Ideal.map_comap_of_surjective _ hsurj]
    rw [← h1, Ideal.comap_map_of_surjective _ hsurj]
    exact sup_eq_left.mpr (le_trans (hker i) le_sup_left)
  have hpair' : ∀ i j, R i - R j ∈
      (J i).comap (Ideal.Quotient.mk I) ⊔ (J j).comap (Ideal.Quotient.mk I) := by
    intro i j
    rw [← hcomap_sup i j, Ideal.mem_comap, map_sub, hR i, hR j]
    exact hpair i j
  obtain ⟨x, hx⟩ := h ι R (fun i => (J i).comap (Ideal.Quotient.mk I)) hpair'
  refine ⟨Ideal.Quotient.mk I x, fun i => ?_⟩
  have hxi := hx i
  rw [Ideal.mem_comap, map_sub, hR i] at hxi
  exact hxi

/-- **A maximal valuation ring is an almost maximal valuation ring.** -/
theorem IsMaximalValuationRing.isAlmostMaximal (h : IsMaximalValuationRing A) :
    IsAlmostMaximalValuationRing A :=
  ⟨h.1, fun I _ => ⟨IsUniserial.of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective h.1, h.2.quotient I⟩⟩

end Quotient

/-- Any commutative (pre)valuation ring is uniserial: its ideals are totally ordered. -/
theorem IsUniserial.of_preValuationRing (A : Type u) [CommRing A] [PreValuationRing A] :
    IsUniserial A := fun I J => (ValuationRing.le_total_ideal (A := A)).total I J

/-! ### Relation to linear compactness (`P_170`)

`IsMaximalCongruence` and `IsLinearlyCompact` differ only in the solubility hypothesis they
impose: *pairwise* versus *finite*.  Finite solubility trivially implies pairwise solubility, so
`IsMaximalCongruence` is the stronger property; and for a **uniserial** ring the two hypotheses
coincide, because a finite family of ideals has a smallest member. -/

section LinearlyCompact

variable {A : Type u} [CommRing A]

/-- In a uniserial ring, a nonempty finite family of ideals has a smallest member. -/
theorem IsUniserial.exists_min (h : IsUniserial A) {ι : Type*} (I : ι → Ideal A)
    {s : Finset ι} (hs : s.Nonempty) : ∃ i₀ ∈ s, ∀ i ∈ s, I i₀ ≤ I i := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs (by simp)
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, by simp, by simp⟩
    obtain ⟨i₀, hi₀, hmin⟩ := ih ht
    rcases h (I a) (I i₀) with hle | hle
    · refine ⟨a, Finset.mem_insert_self _ _, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact le_trans hle (hmin i hi)
    · refine ⟨i₀, Finset.mem_insert_of_mem hi₀, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hle
      · exact hmin i hi

/-- A maximal-congruence ring is linearly compact (`P_170.left`): a finitely soluble system is
in particular pairwise soluble. -/
theorem IsMaximalCongruence.isLinearlyCompact (h : IsMaximalCongruence A) :
    IsLinearlyCompact A A := by
  classical
  intro ι I c hfin
  refine h ι c I (fun i j => ?_)
  obtain ⟨x, hx⟩ := hfin (insert i ({j} : Finset ι))
  have h1 : x - c i ∈ I i := hx i (Finset.mem_insert_self _ _)
  have h2 : x - c j ∈ I j := hx j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hrw : c i - c j = -(x - c i) + (x - c j) := by ring
  rw [hrw]
  exact Submodule.add_mem_sup (neg_mem h1) h2

/-- Conversely, a **uniserial** linearly compact ring has the maximal-congruence property: a
pairwise soluble system is finitely soluble, because a finite subfamily of ideals has a smallest
member and its residue solves the whole subfamily. -/
theorem IsLinearlyCompact.isMaximalCongruence (hu : IsUniserial A) (h : IsLinearlyCompact A A) :
    IsMaximalCongruence A := by
  intro ι r J hpair
  refine h ι J r (fun s => ?_)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  obtain ⟨i₀, hi₀, hmin⟩ := hu.exists_min J hs
  refine ⟨r i₀, fun i hi => ?_⟩
  have hs' := hpair i₀ i
  rwa [sup_eq_right.mpr (hmin i hi)] at hs'

/-- **`PROP_000164` = uniserial + linearly compact.**  This is the bridge between `P_167`'s
maximal-valuation-ring machinery and `P_170` (`IsLinearlyCompact`). -/
theorem isMaximalValuationRing_iff :
    IsMaximalValuationRing A ↔ IsUniserial A ∧ IsLinearlyCompact A A :=
  ⟨fun h => ⟨h.1, h.2.isLinearlyCompact⟩, fun h => ⟨h.1, IsLinearlyCompact.isMaximalCongruence h.1 h.2⟩⟩

end LinearlyCompact

end Torch

/-! ### Maximality of the Hahn-series valuation ring -/

namespace HahnMaximal

open HahnSeries

variable {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {k : Type v} [Field k]
variable {O : ValuationSubring (HahnSeries Γ k)}

/-- `order` is additive on nonzero Hahn series over a field. -/
theorem order_mul' {x y : HahnSeries Γ k} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).order = x.order + y.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx) (HahnSeries.leadingCoeff_ne_zero.mpr hy))

variable (O) in
/-- The set of orders of the nonzero elements of an ideal `J` of `O`. -/
def ordSet (J : Ideal O) : Set Γ :=
  {γ | ∃ f : O, f ∈ J ∧ (f : HahnSeries Γ k) ≠ 0 ∧ (f : HahnSeries Γ k).order = γ}

theorem mem_ordSet_of_mem {J : Ideal O} {f : O} (hf : f ∈ J)
    (hf0 : (f : HahnSeries Γ k) ≠ 0) : (f : HahnSeries Γ k).order ∈ ordSet O J :=
  ⟨f, hf, hf0, rfl⟩

variable (hO : ∀ f : HahnSeries Γ k, f ∈ O ↔ 0 ≤ HahnSeries.addVal Γ k f)

include hO

/-- Membership in `O`, phrased with `order` instead of `orderTop`. -/
theorem mem_iff_order {f : HahnSeries Γ k} (hf : f ≠ 0) : f ∈ O ↔ (0 : Γ) ≤ f.order := by
  rw [hO f, HahnSeries.addVal_apply_of_ne hf]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- **`ordSet J` is upward closed.** -/
theorem ordSet_upward {J : Ideal O} {γ δ : Γ} (hγ : γ ∈ ordSet O J) (hδ : γ ≤ δ) :
    δ ∈ ordSet O J := by
  obtain ⟨f, hfJ, hf0, hford⟩ := hγ
  have hone : (1 : k) ≠ 0 := one_ne_zero
  have ht0 : (HahnSeries.single (δ - γ) (1 : k)) ≠ 0 := HahnSeries.single_ne_zero hone
  have htO : (HahnSeries.single (δ - γ) (1 : k)) ∈ O := by
    rw [mem_iff_order hO ht0, HahnSeries.order_single hone, sub_nonneg]
    exact hδ
  refine ⟨⟨_, htO⟩ * f, Ideal.mul_mem_left _ _ hfJ, ?_, ?_⟩
  · rw [MulMemClass.coe_mul]
    exact mul_ne_zero ht0 hf0
  · rw [MulMemClass.coe_mul, order_mul' ht0 hf0, HahnSeries.order_single hone, hford,
      sub_add_cancel]

/-- **An ideal of `O` is determined by its order set.** -/
theorem mem_ideal_iff {J : Ideal O} (f : O) :
    f ∈ J ↔ (f : HahnSeries Γ k) = 0 ∨ (f : HahnSeries Γ k).order ∈ ordSet O J := by
  constructor
  · intro hf
    rcases eq_or_ne (f : HahnSeries Γ k) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mem_ordSet_of_mem hf h)
  · intro h
    rcases eq_or_ne (f : HahnSeries Γ k) 0 with h0 | h0
    · have : f = 0 := Subtype.ext (by simpa using h0)
      rw [this]; exact J.zero_mem
    rcases h with h | h
    · exact absurd h h0
    obtain ⟨g, hgJ, hg0, hgord⟩ := h
    have hq0 : (f : HahnSeries Γ k) * (g : HahnSeries Γ k)⁻¹ ≠ 0 :=
      mul_ne_zero h0 (inv_ne_zero hg0)
    have hqg : (f : HahnSeries Γ k) * (g : HahnSeries Γ k)⁻¹ * (g : HahnSeries Γ k) =
        (f : HahnSeries Γ k) := inv_mul_cancel_right₀ hg0 _
    have hqord : ((f : HahnSeries Γ k) * (g : HahnSeries Γ k)⁻¹).order = 0 := by
      have h1 : (f : HahnSeries Γ k).order =
          ((f : HahnSeries Γ k) * (g : HahnSeries Γ k)⁻¹).order + (g : HahnSeries Γ k).order := by
        rw [← order_mul' hq0 hg0, hqg]
      rw [hgord] at h1
      have h2 : ((f : HahnSeries Γ k) * (g : HahnSeries Γ k)⁻¹).order +
          (f : HahnSeries Γ k).order = 0 + (f : HahnSeries Γ k).order := by
        rw [zero_add, ← h1]
      exact add_right_cancel h2
    have hqO : (f : HahnSeries Γ k) * (g : HahnSeries Γ k)⁻¹ ∈ O := by
      rw [mem_iff_order hO hq0, hqord]
    have hfeq : f = ⟨_, hqO⟩ * g := Subtype.ext (by rw [MulMemClass.coe_mul]; exact hqg.symm)
    rw [hfeq]
    exact Ideal.mul_mem_left _ _ hgJ

/-- The order set of a sum of ideals is contained in the union of the order sets. -/
theorem ordSet_sup_subset {J₁ J₂ : Ideal O} :
    ordSet O (J₁ ⊔ J₂) ⊆ ordSet O J₁ ∪ ordSet O J₂ := by
  rintro γ ⟨f, hfJ, hf0, rfl⟩
  rw [Submodule.mem_sup] at hfJ
  obtain ⟨a, ha, b, hb, hab⟩ := hfJ
  have hcoe : (f : HahnSeries Γ k) = (a : HahnSeries Γ k) + (b : HahnSeries Γ k) := by
    rw [← hab]; push_cast; ring
  rcases eq_or_ne (a : HahnSeries Γ k) 0 with ha0 | ha0
  · right
    have heq : (f : HahnSeries Γ k) = (b : HahnSeries Γ k) := by rw [hcoe, ha0, zero_add]
    rw [heq]
    exact mem_ordSet_of_mem hb (heq ▸ hf0)
  rcases eq_or_ne (b : HahnSeries Γ k) 0 with hb0 | hb0
  · left
    have heq : (f : HahnSeries Γ k) = (a : HahnSeries Γ k) := by rw [hcoe, hb0, add_zero]
    rw [heq]
    exact mem_ordSet_of_mem ha (heq ▸ hf0)
  have hmin : min (a : HahnSeries Γ k).order (b : HahnSeries Γ k).order ≤
      (f : HahnSeries Γ k).order := by
    rw [hcoe]
    exact HahnSeries.min_order_le_order_add (by rw [← hcoe]; exact hf0)
  rcases min_cases (a : HahnSeries Γ k).order (b : HahnSeries Γ k).order with ⟨he, _⟩ | ⟨he, _⟩
  · left
    exact ordSet_upward hO (mem_ordSet_of_mem ha ha0) (he ▸ hmin)
  · right
    exact ordSet_upward hO (mem_ordSet_of_mem hb hb0) (he ▸ hmin)

/-- **The well-definedness computation.**  If `γ` avoids the order sets of both `J₁` and `J₂`
and `a - b ∈ J₁ ⊔ J₂`, then `a` and `b` have the same `γ`-coefficient. -/
theorem coeff_eq_of_notMem {J₁ J₂ : Ideal O} {a b : O} (h : a - b ∈ J₁ ⊔ J₂)
    {γ : Γ} (h1 : γ ∉ ordSet O J₁) (h2 : γ ∉ ordSet O J₂) :
    (a : HahnSeries Γ k).coeff γ = (b : HahnSeries Γ k).coeff γ := by
  by_contra hne
  have hcoe : ((a - b : O) : HahnSeries Γ k) =
      (a : HahnSeries Γ k) - (b : HahnSeries Γ k) := by push_cast; ring
  have hdc : ((a - b : O) : HahnSeries Γ k).coeff γ ≠ 0 := by
    rw [hcoe, HahnSeries.coeff_sub]
    exact sub_ne_zero.mpr hne
  have hd0 : ((a - b : O) : HahnSeries Γ k) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hdc
  have hdle : ((a - b : O) : HahnSeries Γ k).order ≤ γ :=
    HahnSeries.order_le_of_coeff_ne_zero hdc
  rcases ordSet_sup_subset hO (mem_ordSet_of_mem h hd0) with hm | hm
  · exact h1 (ordSet_upward hO hm hdle)
  · exact h2 (ordSet_upward hO hm hdle)

/-- **Kaplansky maximality, congruence half.**  Every pairwise soluble system of congruences
over `O` has a simultaneous solution. -/
theorem isMaximalCongruence : Torch.IsMaximalCongruence O := by
  classical
  intro ι r J hpair
  -- The coefficient function of the solution, built pointwise.
  have key : ∀ γ : Γ, ∃ a : k,
      (∀ i, γ ∉ ordSet O (J i) → a = ((r i : O) : HahnSeries Γ k).coeff γ) ∧
      ((∀ i, γ ∈ ordSet O (J i)) → a = 0) := by
    intro γ
    by_cases h : ∃ i, γ ∉ ordSet O (J i)
    · obtain ⟨i₀, hi₀⟩ := h
      refine ⟨((r i₀ : O) : HahnSeries Γ k).coeff γ, fun i hi => ?_, fun hall => ?_⟩
      · exact coeff_eq_of_notMem hO (hpair i₀ i) hi₀ hi
      · exact absurd (hall i₀) hi₀
    · push Not at h
      exact ⟨0, fun i hi => absurd (h i) hi, fun _ => rfl⟩
  choose c hc1 hc2 using key
  have hc_ne : ∀ γ : Γ, c γ ≠ 0 → ∃ i, γ ∉ ordSet O (J i) := by
    intro γ hγ
    by_contra hcon
    push Not at hcon
    exact hγ (hc2 γ hcon)
  -- The support of `c` is well-ordered.
  have hsupp : (Function.support c).IsPWO := by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    obtain ⟨i, hi⟩ := hc_ne (f 0) (hmem 0)
    have hsub : ∀ n, f n ∈ ((r i : O) : HahnSeries Γ k).support := by
      intro n
      have hle : f n ≤ f 0 := hf.antitone (Nat.zero_le n)
      have hnot : f n ∉ ordSet O (J i) := fun hm => hi (ordSet_upward hO hm hle)
      rw [HahnSeries.mem_support, ← hc1 (f n) i hnot]
      exact hmem n
    exact Set.isWF_iff_no_descending_seq.mp
      ((r i : O) : HahnSeries Γ k).isWF_support f hf hsub
  set x : HahnSeries Γ k := ⟨c, hsupp⟩ with hxdef
  have hxc : ∀ γ : Γ, x.coeff γ = c γ := fun _ => rfl
  -- `x` lies in `O`.
  have hxO : x ∈ O := by
    rcases eq_or_ne x 0 with h | h
    · rw [h]; exact O.zero_mem
    rw [mem_iff_order hO h]
    have hcoeff : x.coeff x.order ≠ 0 := by
      rw [ne_eq, HahnSeries.coeff_order_eq_zero]; exact h
    obtain ⟨i, hi⟩ := hc_ne x.order (by rw [← hxc]; exact hcoeff)
    have hri : ((r i : O) : HahnSeries Γ k).coeff x.order ≠ 0 := by
      rw [← hc1 x.order i hi, ← hxc]; exact hcoeff
    exact le_trans
      ((mem_iff_order hO (HahnSeries.ne_zero_of_coeff_ne_zero hri)).mp (r i).property)
      (HahnSeries.order_le_of_coeff_ne_zero hri)
  refine ⟨⟨x, hxO⟩, fun i => ?_⟩
  rw [mem_ideal_iff hO]
  rcases eq_or_ne ((⟨x, hxO⟩ - r i : O) : HahnSeries Γ k) 0 with h | h
  · exact Or.inl h
  refine Or.inr ?_
  by_contra hcon
  apply h
  rw [← HahnSeries.coeff_order_eq_zero]
  have hcoe : ((⟨x, hxO⟩ - r i : O) : HahnSeries Γ k) =
      x - ((r i : O) : HahnSeries Γ k) := by push_cast; ring
  rw [hcoe, HahnSeries.coeff_sub, hxc, hc1 _ i (by rwa [hcoe] at hcon), sub_self]

/-- **Kaplansky maximality.**  The canonical valuation subring of a Hahn-series field over a
linearly ordered abelian group is a maximal valuation ring. -/
theorem isMaximalValuationRing : Torch.IsMaximalValuationRing O :=
  ⟨Torch.IsUniserial.of_preValuationRing O, isMaximalCongruence hO⟩

/-- Consequently it is an almost maximal valuation ring. -/
theorem isAlmostMaximalValuationRing : Torch.IsAlmostMaximalValuationRing O :=
  (isMaximalValuationRing hO).isAlmostMaximal

end HahnMaximal

end DartLean
