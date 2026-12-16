module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Dimension.KrullDeviation
public import DartLean.Slop.RingTheorems.T_214
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Generator bounds for left ideals of simple Noetherian rings -/

universe u

namespace DartLean.KrullDev

/-- An interval is trivial or has deviation strictly below the given ordinal. -/
def Small {P : Type u} [PartialOrder P] (α : Ordinal.{u}) (A B : P) : Prop :=
  B ≤ A ∨ ∃ β < α, KLE β A B

theorem Small.sub {P : Type u} [PartialOrder P] {α : Ordinal.{u}} {A B C D : P}
    (h : Small α A B) (hAC : A ≤ C) (hDB : D ≤ B) : Small α C D := by
  rcases h with h | ⟨β, hβ, h⟩
  · exact Or.inl (hDB.trans (h.trans hAC))
  · exact Or.inr ⟨β, hβ, h.sub hAC hDB⟩

theorem Small.extend {P : Type u} [Lattice P] [IsModularLattice P] {α : Ordinal.{u}}
    {A B C : P} (h₁ : Small α A B) (h₂ : Small α B C) (hAB : A ≤ B) (hBC : B ≤ C) :
    Small α A C := by
  rcases h₁ with h₁ | ⟨β, hβ, h₁⟩
  · exact h₂.sub h₁ le_rfl
  rcases h₂ with h₂ | ⟨γ, hγ, h₂⟩
  · exact (Or.inr ⟨β, hβ, h₁.sub le_rfl h₂⟩)
  · exact Or.inr ⟨max β γ, max_lt hβ hγ,
      KLE.extend _ _ _ _ hAB hBC (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

theorem Small.sup_left {P : Type u} [Lattice P] [IsModularLattice P] {α : Ordinal.{u}}
    {C B : P} (h : Small α (C ⊓ B) B) : Small α C (C ⊔ B) := by
  rcases h with h | ⟨β, hβ, h⟩
  · exact Or.inl (sup_le le_rfl (h.trans inf_le_left))
  · obtain ⟨he, hm⟩ := emb_lower (b := B) (le_sup_left : C ≤ C ⊔ B)
    rw [inf_eq_right.mpr le_sup_right] at he hm
    exact Or.inr ⟨β, hβ,
      KLE.of_embedding (fun t ↦ t ⊓ B) β C (C ⊔ B) (C ⊓ B) B he hm h⟩

private theorem exists_small_factors {P : Type u} [PartialOrder P] {α : Ordinal.{u}}
    {A I : P} (h : KLE α A I) (hAI : A < I) :
    ∃ B, A < B ∧ B ≤ I ∧ ∀ U, A < U → U ≤ B → Small α U B := by
  let S := Set.Ioc A I
  let rel : S → S → Prop := fun X Y ↦ X.val < Y.val ∧ ¬ Small α X.val Y.val
  have hwf : WellFounded rel := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := KLE_iff.mp h (fun n ↦ (f n).val)
      (antitone_nat_of_succ_le fun i ↦ (hf i).1.le)
      (fun i ↦ ⟨(f i).property.1.le, (f i).property.2⟩)
    rcases hn n le_rfl with h | ⟨β, hβ, h⟩
    · exact (hf n).2 (Or.inl h)
    · exact (hf n).2 (Or.inr ⟨β, hβ, h⟩)
  obtain ⟨B, _, hB⟩ := hwf.has_min (Set.univ : Set S) ⟨⟨I, hAI, le_rfl⟩, trivial⟩
  refine ⟨B.val, B.property.1, B.property.2, fun U hAU hUB ↦ ?_⟩
  by_cases h : B.val ≤ U
  · exact Or.inl h
  · by_contra hn
    exact hB ⟨U, hAU, hUB.trans B.property.2⟩ trivial ⟨lt_of_le_not_ge hUB h, hn⟩

section Compression

variable {R : Type u} [Ring R] [IsSimpleRing R]

private theorem exists_mul_not_mem {A B : Ideal R} (hAB : A < B)
    {s : R} (hs : s ≠ 0) : ∃ y ∈ B, s * y ∉ A := by
  by_contra! h
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {r | ∀ b ∈ B, r * b ∈ A}
    (fun b _ ↦ by rw [zero_mul]; exact A.zero_mem)
    (fun hx hy b hb ↦ by rw [add_mul]; exact A.add_mem (hx b hb) (hy b hb))
    (fun hx b hb ↦ by rw [neg_mul]; exact A.neg_mem (hx b hb))
    (fun {x y} hy b hb ↦ by rw [mul_assoc]; exact A.mul_mem_left x (hy b hb))
    (fun {x y} hx b hb ↦ by rw [mul_assoc]; exact hx _ (B.mul_mem_left y hb))
  have mem_J (r : R) : r ∈ J ↔ ∀ b ∈ B, r * b ∈ A := by
    change (∀ b ∈ B, (r - 0) * b ∈ A) ↔ _
    rw [sub_zero]
  have h1 := (mem_J 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hs ((mem_J s).mpr h))
  exact hAB.not_ge fun b hb ↦ by simpa only [one_mul] using h1 b hb

variable [IsNoetherian R R]

/-- Adjoin a right multiple of a right-regular element to strictly lower the deviation.
Every element of the upper ideal must have a nonzero left multiplier into the lower ideal. -/
theorem exists_mul_generator_small {d : Ordinal.{u}} {A I : Ideal R} {c : R}
    (hc : ∀ s : R, s ≠ 0 → s * c ≠ 0)
    (hAI : A ≤ I) (hd : KLE d A I)
    (hAn : ∀ x ∈ I, ∃ s : R, s ≠ 0 ∧ s * x ∈ A) :
    ∃ z : R, c * z ∈ I ∧ Small d (A ⊔ Ideal.span {c * z}) I := by
  induction A using WellFoundedGT.induction with
  | _ A ih =>
    by_cases hsmall : Small d A I
    · exact ⟨0, by simp, hsmall.sub le_sup_left le_rfl⟩
    have hlt : A < I := lt_of_le_not_ge hAI (fun h ↦ hsmall (Or.inl h))
    obtain ⟨B, hAB, hBI, hB⟩ := exists_small_factors hd hlt
    obtain ⟨v, hv, hvsmall⟩ := ih B hAB hBI (hd.sub hAB.le le_rfl)
      (fun t ht ↦ by
        obtain ⟨s, hs, hst⟩ := hAn t ht
        exact ⟨s, hs, hAB.le hst⟩)
    let x := c * v
    have hx : x ∈ I := hv
    have hxsmall : Small d (B ⊔ Ideal.span {x}) I := hvsmall
    obtain ⟨s, hs, hsx⟩ := hAn x hx
    obtain ⟨w, hw, hsw⟩ := exists_mul_not_mem hAB (hc s hs)
    let y := c * w
    have hy : y ∈ B := B.mul_mem_left c hw
    have hsy : s * y ∉ A := by simpa only [y, mul_assoc] using hsw
    let C : Ideal R := A ⊔ Ideal.span {x + y}
    have hszC : s * (x + y) ∈ C :=
      C.mul_mem_left s (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have hszB : s * (x + y) ∈ B := by
      rw [mul_add]
      exact B.add_mem (hAB.le hsx) (B.mul_mem_left s hy)
    have hszA : s * (x + y) ∉ A := by
      rw [mul_add]
      intro h
      exact hsy ((A.add_mem_iff_right hsx).mp h)
    have hACB : A < C ⊓ B :=
      lt_of_le_not_ge (le_inf le_sup_left hAB.le) fun h ↦ hszA (h ⟨hszC, hszB⟩)
    have hjoin : C ⊔ B = B ⊔ Ideal.span {x} := by
      refine le_antisymm (sup_le (sup_le (hAB.le.trans le_sup_left) ?_) le_sup_left)
        (sup_le le_sup_right ?_)
      · refine Ideal.span_le.mpr ?_
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        exact Submodule.add_mem _ (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
          (Submodule.mem_sup_left hy)
      · refine Ideal.span_le.mpr ?_
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        have hz : x + y ∈ C ⊔ B := Submodule.mem_sup_left (Submodule.mem_sup_right
          (Ideal.subset_span (Set.mem_singleton _)))
        change x ∈ C ⊔ B
        simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hz (Submodule.mem_sup_right hy)
    refine ⟨v + w, ?_⟩
    rw [mul_add]
    refine ⟨I.add_mem hx (hBI hy), ?_⟩
    have hfirst := (hB (C ⊓ B) hACB inf_le_right).sup_left
    change Small d C I
    rw [← hjoin] at hxsmall
    exact hfirst.extend hxsmall le_sup_left
      (hjoin ▸ sup_le hBI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))

/-- Adjoining a single generator strictly lowers the deviation of the interval when every
element of the upper ideal has a nonzero left multiplier sending it into the lower ideal. -/
theorem exists_generator_small {d : Ordinal.{u}} {A I : Ideal R}
    (hAI : A ≤ I) (hd : KLE d A I)
    (hAn : ∀ x ∈ I, ∃ s : R, s ≠ 0 ∧ s * x ∈ A) :
    ∃ z ∈ I, Small d (A ⊔ Ideal.span {z}) I := by
  simpa only [one_mul] using
    exists_mul_generator_small (c := 1) (fun s hs ↦ by rwa [mul_one]) hAI hd hAn

/-- An interval of deviation strictly below the finite ordinal `k` requires at most `k`
generators under the left annihilation hypothesis. They can all be taken to be right multiples
of a prescribed right-regular element. -/
theorem exists_mul_generators_modulo (k : ℕ) {A I : Ideal R} {c : R}
    (hc : ∀ s : R, s ≠ 0 → s * c ≠ 0) (hAI : A ≤ I)
    (hd : Small (k : Ordinal.{u}) A I)
    (hAn : ∀ x ∈ I, ∃ s : R, s ≠ 0 ∧ s * x ∈ A) :
    ∃ v : Fin k → R, A ⊔ Ideal.span (Set.range fun i ↦ c * v i) = I := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rcases hd with h | ⟨β, hβ, _⟩
    · simp [Set.range_eq_empty, le_antisymm hAI h]
    · simp at hβ
  | succ k ih =>
    have hk : KLE (k : Ordinal.{u}) A I := by
      rcases hd with h | ⟨β, hβ, h⟩
      · exact KLE_of_le h
      · exact h.mono (Order.lt_add_one_iff.mp (by simpa only [Nat.cast_add_one] using hβ))
    obtain ⟨z, hz, hzsmall⟩ := exists_mul_generator_small hc hAI hk hAn
    obtain ⟨v, hv⟩ := ih (sup_le hAI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)))
      hzsmall (fun t ht ↦ by
        obtain ⟨s, hs, hst⟩ := hAn t ht
        exact ⟨s, hs, Submodule.mem_sup_left hst⟩)
    have hcons : (fun i ↦ c * Fin.cons (α := fun _ ↦ R) z v i) =
        Fin.cons (α := fun _ ↦ R) (c * z) (fun i ↦ c * v i) := by
      funext i
      cases i using Fin.cases <;> simp
    exact ⟨Fin.cons z v, by
      rw [hcons, Fin.range_cons, ← Set.singleton_union, Ideal.span_union, ← sup_assoc, hv]⟩

/-- An interval of deviation strictly below the finite ordinal `k` requires at most `k`
generators under the same left annihilation hypothesis. -/
theorem exists_generators_modulo (k : ℕ) {A I : Ideal R} (hAI : A ≤ I)
    (hd : Small (k : Ordinal.{u}) A I)
    (hAn : ∀ x ∈ I, ∃ s : R, s ≠ 0 ∧ s * x ∈ A) :
    ∃ v : Fin k → R, A ⊔ Ideal.span (Set.range v) = I := by
  simpa only [one_mul] using
    exists_mul_generators_modulo k (c := 1) (fun s hs ↦ by rwa [mul_one]) hAI hd hAn

end Compression

/-! ## Principal ideals and the generator bound -/

variable {R : Type u} [Ring R]

/-- A left ideal contains a principal left ideal whose quotient has smaller deviation than
the ring. Each element of the ideal has a nonzero left multiplier taking it into the seed. -/
theorem exists_principal_seed [IsSimpleRing R] [IsNoetherianRing R]
    {n : Ordinal.{u}} (hn : KLE n (⊥ : Ideal R) ⊤) (I : Ideal R) :
    ∃ a ∈ I, Small n (Ideal.span {a}) I ∧
      ∀ x ∈ I, ∃ s : R, s ≠ 0 ∧ s * x ∈ Ideal.span {a} := by
  obtain ⟨C, hdis, hess⟩ := exists_disjoint_sup_essential I
  have hsemi (a : R) (ha : ∀ r : R, a * r * a = 0) : a = 0 :=
    (T_214Aux.prime_of_isSimpleRing a a ha).elim id id
  obtain ⟨c, hc, hreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsemi inferInstance hess
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
  let A : Ideal R := Ideal.span {a}
  let φ := LinearMap.mulRight R (a + b)
  have hcAC : a + b ∈ A ⊔ C :=
    Submodule.mem_sup.mpr ⟨a, Ideal.subset_span (by simp), b, hb, rfl⟩
  have hrange : LinearMap.range φ ≤ A ⊔ C := by
    rintro z ⟨t, rfl⟩
    exact (A ⊔ C).smul_mem t hcAC
  have hmap : (⊤ : Submodule R R).map φ ≤ A ⊔ C := by
    rw [Submodule.map_top]
    exact hrange
  refine ⟨a, ha, ?_, ?_⟩
  · have hAI : A ≤ I := Ideal.span_le.mpr (by simpa using ha)
    have hinf : I ⊓ C = ⊥ := disjoint_iff.mp hdis
    have hemb := emb_upper (x := A) (y := I) (b := C)
    rw [hinf, sup_bot_eq] at hemb
    rcases KLE.small_of_injective φ (Goldie.injective_mulRight hreg.2) le_top hn with h | ⟨β, hβ, hk⟩
    · exact Or.inl ((hemb.1 I A hAI le_rfl le_rfl hAI).mp
        (sup_le (le_top.trans (h.trans hmap)) le_sup_right))
    · exact Or.inr ⟨β, hβ, KLE.of_embedding (fun X ↦ X ⊔ C) β A I _ ⊤ hemb.1
        (fun X hAX hXI ↦ ⟨hmap.trans (hemb.2 X hAX hXI).1, le_top⟩) hk⟩
  · intro x hxI
    by_cases hx : x = 0
    · exact ⟨1, one_ne_zero, by simp [hx]⟩
    have hdim := hasFiniteUniformDimension_of_wellFoundedGT
      (Goldie.wellFoundedGT_submodule_of_isNoetherianRing (R := R) inferInstance)
    have hE := Goldie.isEssential_range_mulRight hdim hreg.2
    obtain ⟨s, hsx, hmem⟩ :=
      exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hE) Submodule.mem_top hx
    obtain ⟨t, ht⟩ := hmem
    change t * (a + b) = s * x at ht
    have htb : t * b ∈ I ⊓ C := by
      refine ⟨?_, C.smul_mem t hb⟩
      have hta : t * a ∈ I := I.smul_mem t ha
      have hsum : t * (a + b) ∈ I := ht ▸ I.smul_mem s hxI
      rw [mul_add] at hsum
      simpa using I.sub_mem hsum hta
    have htb0 : t * b = 0 := by
      rwa [disjoint_iff.mp hdis, Submodule.mem_bot] at htb
    refine ⟨s, fun hs ↦ hsx (by simp [hs]), ?_⟩
    rw [← ht, mul_add, htb0, add_zero]
    exact A.smul_mem t (Ideal.subset_span (by simp))

variable [IsSimpleRing R] [IsNoetherianRing R]

/-- Every left ideal in a simple left Noetherian ring of left Gabriel–Rentschler Krull
dimension at most `n` is generated by at most `n + 1` elements. -/
theorem exists_ideal_generators_of_KLE {n : ℕ}
    (h : KLE (n : Ordinal.{u}) (⊥ : Ideal R) ⊤) (I : Ideal R) :
    ∃ a : Fin (n + 1) → R, Ideal.span (Set.range a) = I := by
  obtain ⟨a, ha, hsmall, hann⟩ := exists_principal_seed h I
  obtain ⟨v, hv⟩ := exists_generators_modulo n
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)) hsmall hann
  exact ⟨Fin.cons a v, by rw [Fin.range_cons, ← Set.singleton_union, Ideal.span_union, hv]⟩

end DartLean.KrullDev
