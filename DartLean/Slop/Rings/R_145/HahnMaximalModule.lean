module

public import DartLean.Slop.Valuation.HahnMaximal

@[expose] public section

/-!
# The Hahn field is a maximal (linearly compact) module over its valuation ring

`DartLean/Slop/Valuation/HahnMaximal.lean` proves that every pairwise soluble system of congruences
`x ≡ rᵢ (mod Jᵢ)` over the valuation subring `O ⊆ HahnSeries Γ k` is soluble.  Shores–Wiegand's
torch ring needs the same statement one step up: for the *field* `F = HahnSeries Γ k` regarded as
an `O`-**module**, with the `Jᵢ` arbitrary `O`-submodules of `F` (fractional ideals, not
necessarily contained in `O`).

The proof is the one in `HahnMaximal.lean` verbatim — an `O`-submodule of `F` is still determined
by its upward-closed set of orders, and the solution is still assembled coefficientwise — and is
in fact *shorter*, because the solution no longer has to be shown to lie in `O`.

* `Torch.IsModuleMaximalCongruence` — the module form of `Torch.IsMaximalCongruence`.
* `Torch.IsModuleMaximalCongruence.quotient` — it passes to quotient modules.  Applied to
  `F ⧸ O` this is exactly the input Shores–Wiegand (3.13) needs: "the solvability of the system
  now follows from the maximality of `R_ℳ`".
* `R_145.isModuleMaximalCongruence`.
-/

noncomputable section

universe u v

namespace DartLean

namespace Torch

/-- The module analogue of `IsMaximalCongruence`: every pairwise soluble system of congruences
`x ≡ r i (mod P i)`, with the `P i` submodules of `N`, has a simultaneous solution. -/
def IsModuleMaximalCongruence (V : Type u) (N : Type u) [CommRing V] [AddCommGroup N]
    [Module V N] : Prop :=
  ∀ (ι : Type u) (r : ι → N) (P : ι → Submodule V N),
    (∀ i j, r i - r j ∈ P i ⊔ P j) → ∃ x : N, ∀ i, x - r i ∈ P i

namespace IsModuleMaximalCongruence

variable {V N : Type u} [CommRing V] [AddCommGroup N] [Module V N]

/-- Comap along a quotient map turns a supremum into a supremum, since both sides contain the
kernel. -/
theorem comap_mkQ_sup (P₀ : Submodule V N) (P Q : Submodule V (N ⧸ P₀)) :
    Submodule.comap P₀.mkQ P ⊔ Submodule.comap P₀.mkQ Q =
      Submodule.comap P₀.mkQ (P ⊔ Q) := by
  refine le_antisymm (sup_le (Submodule.comap_mono le_sup_left)
    (Submodule.comap_mono le_sup_right)) ?_
  intro x hx
  rw [Submodule.mem_comap, Submodule.mem_sup] at hx
  obtain ⟨p, hp, q, hq, hpq⟩ := hx
  obtain ⟨u, rfl⟩ := P₀.mkQ_surjective p
  obtain ⟨v, rfl⟩ := P₀.mkQ_surjective q
  have hz : P₀.mkQ (x - u - v) = 0 := by
    rw [map_sub, map_sub, ← hpq]; abel
  have h1 : u ∈ Submodule.comap P₀.mkQ P := hp
  have h2 : v ∈ Submodule.comap P₀.mkQ Q := hq
  have h3 : x - u - v ∈ Submodule.comap P₀.mkQ P := by
    rw [Submodule.mem_comap, hz]
    exact P.zero_mem
  have hxeq : x = (u + (x - u - v)) + v := by abel
  rw [hxeq]
  exact Submodule.add_mem_sup (Submodule.add_mem _ h1 h3) h2

/-- The module maximal-congruence property passes to quotients. -/
theorem quotient (h : IsModuleMaximalCongruence V N) (P₀ : Submodule V N) :
    IsModuleMaximalCongruence V (N ⧸ P₀) := by
  classical
  intro ι r P hpair
  choose s hs using fun i => P₀.mkQ_surjective (r i)
  have hpair' : ∀ i j,
      s i - s j ∈ Submodule.comap P₀.mkQ (P i) ⊔ Submodule.comap P₀.mkQ (P j) := by
    intro i j
    rw [comap_mkQ_sup, Submodule.mem_comap, map_sub, hs i, hs j]
    exact hpair i j
  obtain ⟨x, hx⟩ := h ι s (fun i => Submodule.comap P₀.mkQ (P i)) hpair'
  refine ⟨P₀.mkQ x, fun i => ?_⟩
  have hxi := hx i
  rw [Submodule.mem_comap, map_sub, hs i] at hxi
  exact hxi

end IsModuleMaximalCongruence

end Torch

namespace R_145

open HahnSeries

variable {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {k : Type v} [Field k]
variable {O : ValuationSubring (HahnSeries Γ k)}

variable (O) in
/-- The set of orders of the nonzero elements of an `O`-submodule of the Hahn field. -/
def ordSetM (P : Submodule O (HahnSeries Γ k)) : Set Γ :=
  {γ | ∃ f : HahnSeries Γ k, f ∈ P ∧ f ≠ 0 ∧ f.order = γ}

theorem mem_ordSetM_of_mem {P : Submodule O (HahnSeries Γ k)} {f : HahnSeries Γ k}
    (hf : f ∈ P) (hf0 : f ≠ 0) : f.order ∈ ordSetM O P := ⟨f, hf, hf0, rfl⟩

theorem smul_coe (o : O) (f : HahnSeries Γ k) : (o • f : HahnSeries Γ k) = (o : HahnSeries Γ k) * f :=
  rfl

variable (hO : ∀ f : HahnSeries Γ k, f ∈ O ↔ 0 ≤ HahnSeries.addVal Γ k f)

include hO

/-- **`ordSetM P` is upward closed** — multiply by the monomial `t^(δ-γ) ∈ O`. -/
theorem ordSetM_upward {P : Submodule O (HahnSeries Γ k)} {γ δ : Γ}
    (hγ : γ ∈ ordSetM O P) (hδ : γ ≤ δ) : δ ∈ ordSetM O P := by
  obtain ⟨f, hfP, hf0, hford⟩ := hγ
  have hone : (1 : k) ≠ 0 := one_ne_zero
  have ht0 : (HahnSeries.single (δ - γ) (1 : k)) ≠ 0 := HahnSeries.single_ne_zero hone
  have htO : (HahnSeries.single (δ - γ) (1 : k)) ∈ O := by
    rw [HahnMaximal.mem_iff_order hO ht0, HahnSeries.order_single hone, sub_nonneg]
    exact hδ
  refine ⟨(HahnSeries.single (δ - γ) (1 : k)) * f, ?_, mul_ne_zero ht0 hf0, ?_⟩
  · have := P.smul_mem (⟨_, htO⟩ : O) hfP
    rwa [smul_coe] at this
  · rw [HahnMaximal.order_mul' ht0 hf0, HahnSeries.order_single hone, hford, sub_add_cancel]

/-- **An `O`-submodule of the Hahn field is determined by its order set.** -/
theorem mem_submodule_iff {P : Submodule O (HahnSeries Γ k)} (f : HahnSeries Γ k) :
    f ∈ P ↔ f = 0 ∨ f.order ∈ ordSetM O P := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mem_ordSetM_of_mem hf h)
  · intro h
    rcases eq_or_ne f 0 with h0 | h0
    · rw [h0]; exact P.zero_mem
    rcases h with h | h
    · exact absurd h h0
    obtain ⟨g, hgP, hg0, hgord⟩ := h
    have hq0 : f * g⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hg0)
    have hqg : f * g⁻¹ * g = f := inv_mul_cancel_right₀ hg0 _
    have hqord : (f * g⁻¹).order = 0 := by
      have h1 : f.order = (f * g⁻¹).order + g.order := by
        rw [← HahnMaximal.order_mul' hq0 hg0, hqg]
      rw [hgord] at h1
      have h2 : (f * g⁻¹).order + f.order = 0 + f.order := by rw [zero_add, ← h1]
      exact add_right_cancel h2
    have hqO : f * g⁻¹ ∈ O := by rw [HahnMaximal.mem_iff_order hO hq0, hqord]
    have := P.smul_mem (⟨_, hqO⟩ : O) hgP
    rw [smul_coe] at this
    rwa [hqg] at this

/-- The order set of a sum is contained in the union of the order sets. -/
theorem ordSetM_sup_subset {P₁ P₂ : Submodule O (HahnSeries Γ k)} :
    ordSetM O (P₁ ⊔ P₂) ⊆ ordSetM O P₁ ∪ ordSetM O P₂ := by
  rintro γ ⟨f, hfP, hf0, rfl⟩
  rw [Submodule.mem_sup] at hfP
  obtain ⟨a, ha, b, hb, hab⟩ := hfP
  rcases eq_or_ne a 0 with ha0 | ha0
  · right
    have heq : f = b := by rw [← hab, ha0, zero_add]
    rw [heq]
    exact mem_ordSetM_of_mem hb (heq ▸ hf0)
  rcases eq_or_ne b 0 with hb0 | hb0
  · left
    have heq : f = a := by rw [← hab, hb0, add_zero]
    rw [heq]
    exact mem_ordSetM_of_mem ha (heq ▸ hf0)
  have hmin : min a.order b.order ≤ f.order := by
    rw [← hab]
    exact HahnSeries.min_order_le_order_add (by rw [hab]; exact hf0)
  rcases min_cases a.order b.order with ⟨he, _⟩ | ⟨he, _⟩
  · left
    exact ordSetM_upward hO (mem_ordSetM_of_mem ha ha0) (he ▸ hmin)
  · right
    exact ordSetM_upward hO (mem_ordSetM_of_mem hb hb0) (he ▸ hmin)

/-- **The well-definedness computation.** -/
theorem coeffM_eq_of_notMem {P₁ P₂ : Submodule O (HahnSeries Γ k)} {a b : HahnSeries Γ k}
    (h : a - b ∈ P₁ ⊔ P₂) {γ : Γ} (h1 : γ ∉ ordSetM O P₁) (h2 : γ ∉ ordSetM O P₂) :
    a.coeff γ = b.coeff γ := by
  by_contra hne
  have hdc : (a - b).coeff γ ≠ 0 := by
    rw [HahnSeries.coeff_sub]
    exact sub_ne_zero.mpr hne
  have hd0 : a - b ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hdc
  have hdle : (a - b).order ≤ γ := HahnSeries.order_le_of_coeff_ne_zero hdc
  rcases ordSetM_sup_subset hO (mem_ordSetM_of_mem h hd0) with hm | hm
  · exact h1 (ordSetM_upward hO hm hdle)
  · exact h2 (ordSetM_upward hO hm hdle)

/-- **The Hahn field is a maximal `O`-module**: every pairwise soluble system of congruences
`x ≡ rᵢ (mod Pᵢ)` with `Pᵢ` arbitrary `O`-submodules of `F` has a solution. -/
theorem isModuleMaximalCongruence :
    Torch.IsModuleMaximalCongruence O (HahnSeries Γ k) := by
  classical
  intro ι r P hpair
  have key : ∀ γ : Γ, ∃ a : k,
      (∀ i, γ ∉ ordSetM O (P i) → a = (r i).coeff γ) ∧
      ((∀ i, γ ∈ ordSetM O (P i)) → a = 0) := by
    intro γ
    by_cases h : ∃ i, γ ∉ ordSetM O (P i)
    · obtain ⟨i₀, hi₀⟩ := h
      refine ⟨(r i₀).coeff γ, fun i hi => ?_, fun hall => ?_⟩
      · exact coeffM_eq_of_notMem hO (hpair i₀ i) hi₀ hi
      · exact absurd (hall i₀) hi₀
    · push Not at h
      exact ⟨0, fun i hi => absurd (h i) hi, fun _ => rfl⟩
  choose c hc1 hc2 using key
  have hc_ne : ∀ γ : Γ, c γ ≠ 0 → ∃ i, γ ∉ ordSetM O (P i) := by
    intro γ hγ
    by_contra hcon
    push Not at hcon
    exact hγ (hc2 γ hcon)
  have hsupp : (Function.support c).IsPWO := by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    obtain ⟨i, hi⟩ := hc_ne (f 0) (hmem 0)
    have hsub : ∀ n, f n ∈ (r i).support := by
      intro n
      have hle : f n ≤ f 0 := hf.antitone (Nat.zero_le n)
      have hnot : f n ∉ ordSetM O (P i) := fun hm => hi (ordSetM_upward hO hm hle)
      rw [HahnSeries.mem_support, ← hc1 (f n) i hnot]
      exact hmem n
    exact Set.isWF_iff_no_descending_seq.mp (r i).isWF_support f hf hsub
  set x : HahnSeries Γ k := ⟨c, hsupp⟩ with hxdef
  have hxc : ∀ γ : Γ, x.coeff γ = c γ := fun _ => rfl
  refine ⟨x, fun i => ?_⟩
  rw [mem_submodule_iff hO]
  rcases eq_or_ne (x - r i) 0 with h | h
  · exact Or.inl h
  refine Or.inr ?_
  by_contra hcon
  apply h
  rw [← HahnSeries.coeff_order_eq_zero, HahnSeries.coeff_sub, hxc,
    hc1 _ i hcon, sub_self]

end R_145

end DartLean
