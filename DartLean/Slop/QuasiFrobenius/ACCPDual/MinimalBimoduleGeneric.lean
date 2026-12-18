module

public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Finsupp.Span

@[expose] public section

/-! # A functional that sees every nonzero invariant submodule

Let `E` be a semisimple isotypic module of type `T`, and let `L` be a monoid of endomorphisms of
`E` that can *cut*: for every submodule `X` and `y ∉ X` some `f ∈ L` kills `X` but not `y`.
Then some nonzero `L`-invariant submodule `B` carries `f ∈ L` whose image `f B` is simple-like
(every nonzero `f c` generates it) and that is nonzero on every nonzero `L`-invariant `C ≤ B`.

The proof takes `B` of least *atom rank* (least number of simple submodules summing to `B`),
builds by transfinite recursion an independent family of simple submodules meeting every nonzero
invariant `C ≤ B`, and cuts by the kernel of a functional that is nonzero on each of them.
Applied to `R` acting on a homogeneous component of the right socle of a right dual ring, this is
part B of `T_102089`. -/

universe u

namespace DartLean

namespace ACCPDual

namespace MinimalBimodule

open Cardinal

section Lattice

variable {α : Type*} [CompleteLattice α] [IsModularLattice α] [IsCompactlyGenerated α]

/-- Every set of atoms contains an independent subset with the same supremum. -/
theorem exists_sSupIndep_subset (s : Set α) (hs : ∀ a ∈ s, IsAtom a) :
    ∃ t ⊆ s, sSupIndep t ∧ sSup t = sSup s := by
  obtain ⟨t, ht⟩ := zorn_subset {t : Set α | t ⊆ s ∧ sSupIndep t} fun c hc1 hc2 =>
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun x hx => (hc1 hx).1,
      iSupIndep_sUnion_of_directed hc2.directedOn fun x hx => (hc1 hx).2⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
  obtain ⟨⟨hts, hti⟩, hmax⟩ := ht
  refine ⟨t, hts, hti, le_antisymm (sSup_le_sSup hts) (sSup_le fun a ha => ?_)⟩
  by_contra hle
  have hdis : Disjoint a (sSup t) := disjoint_iff.mpr <|
    ((hs a ha).le_iff.mp inf_le_left).resolve_right fun h => hle (inf_eq_left.mp h)
  have hat : a ∉ t := fun h => hle (le_sSup h)
  have hins : sSupIndep (insert a t) := by
    intro x hx
    rcases hx with rfl | hx
    · refine hdis.mono_right (sSup_le_sSup fun y hy => ?_)
      rcases hy with ⟨rfl | hy, hyx⟩
      · exact absurd rfl hyx
      · exact hy
    · have hax : a ∉ ({x} : Set α) := fun h => hat (Set.mem_singleton_iff.mp h ▸ hx)
      rw [Set.insert_sdiff_of_notMem _ hax, sSup_insert, sup_comm]
      refine (hti hx).disjoint_sup_right_of_disjoint_sup_left ?_
      exact (hdis.mono_right (sup_le (le_sSup hx) (sSup_le_sSup Set.sdiff_subset))).symm
  exact hat (hmax ⟨Set.insert_subset ha hts, hins⟩ (Set.subset_insert a t) (Set.mem_insert a t))

end Lattice

variable {S E : Type u} [Ring S] [AddCommGroup E] [Module S E]

/-- In an independent family, an element of the supremum lying in every "co-summand"
`sSup (t \ {W})` is zero. -/
theorem eq_zero_of_forall_mem_sSup_diff {t : Set (Submodule S E)} (ht : sSupIndep t) {c : E}
    (hc : c ∈ sSup t) (hW : ∀ W ∈ t, c ∈ sSup (t \ {W})) : c = 0 := by
  classical
  obtain ⟨F, hFt, hcF⟩ := Submodule.mem_sSup_iff_exists_finset.mp hc
  induction F using Finset.induction_on with
  | empty => simpa using hcF
  | insert W F hWF ih =>
    have hWt : W ∈ t := hFt (Finset.mem_insert_self _ _)
    refine ih (fun x hx => hFt (Finset.mem_insert_of_mem hx)) ?_
    rw [Finset.iSup_insert] at hcF
    have hle : (⨆ i ∈ F, i) ≤ sSup (t \ {W}) := iSup₂_le fun i hi =>
      le_sSup ⟨hFt (Finset.mem_insert_of_mem hi), fun h => hWF (Set.mem_singleton_iff.mp h ▸ hi)⟩
    have heq : (W ⊔ ⨆ i ∈ F, i) ⊓ sSup (t \ {W}) = ⨆ i ∈ F, i := by
      rw [sup_comm, sup_inf_assoc_of_le _ hle, (ht hWt).eq_bot, sup_bot_eq]
    rw [← heq]
    exact Submodule.mem_inf.mpr ⟨hcF, hW W hWt⟩

/-- If `W` is an atom and `c ∈ W ⊔ A` lies outside `A`, then `W ⊔ A = A + c S`. -/
theorem exists_eq_add_smul {W A : Submodule S E} (hW : IsAtom W) {b c : E} (hb : b ∈ W ⊔ A)
    (hc : c ∈ W ⊔ A) (hcA : c ∉ A) : ∃ a ∈ A, ∃ s : S, b = a + s • c := by
  have hWX : W ≤ A ⊔ Submodule.span S {c} := by
    rcases hW.le_iff.mp (inf_le_left : W ⊓ (A ⊔ Submodule.span S {c}) ≤ W) with h | h
    · exfalso
      apply hcA
      have heq : (A ⊔ W) ⊓ (A ⊔ Submodule.span S {c}) = A := by
        rw [sup_inf_assoc_of_le _ le_sup_left, h, sup_bot_eq]
      rw [← heq]
      exact Submodule.mem_inf.mpr ⟨by rwa [sup_comm], Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self c)⟩
    · exact inf_eq_left.mp h
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp (sup_le hWX le_sup_left hb)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a, ha, s, rfl⟩

/-- The image of an atom is an atom or `⊥`. -/
theorem isAtom_map {W : Submodule S E} (hW : IsAtom W) (f : E →ₗ[S] E) (h : W.map f ≠ ⊥) :
    IsAtom (W.map f) := by
  refine ⟨h, fun X hX => ?_⟩
  rcases hW.le_iff.mp (inf_le_left : W ⊓ X.comap f ≤ W) with h0 | h1
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hX.le hx
    have hw' : w ∈ W ⊓ X.comap f := ⟨hw, hx⟩
    rw [h0, Submodule.mem_bot] at hw'
    simp [hw']
  · exact absurd (Submodule.map_le_iff_le_comap.mpr (inf_eq_left.mp h1)) (not_le_of_gt hX)

/-- The least number of atoms with supremum `Y`. -/
noncomputable def atomRank (Y : Submodule S E) : Cardinal.{u} :=
  sInf {c | ∃ s : Set (Submodule S E), (∀ W ∈ s, IsAtom W) ∧ sSup s = Y ∧ #s = c}

theorem exists_atomRank [IsSemisimpleModule S E] (Y : Submodule S E) :
    ∃ s : Set (Submodule S E), (∀ W ∈ s, IsAtom W) ∧ sSup s = Y ∧ #s = atomRank Y := by
  have hne : ({c | ∃ s : Set (Submodule S E), (∀ W ∈ s, IsAtom W) ∧ sSup s = Y ∧ #s = c} :
      Set Cardinal.{u}).Nonempty :=
    ⟨_, {W | IsAtom W ∧ W ≤ Y}, fun _ h => h.1, sSup_atoms_le_eq Y, rfl⟩
  exact csInf_mem hne

/-- Atom rank is monotone, measured against any family of atoms (and `⊥`s). -/
theorem atomRank_le [IsSemisimpleModule S E] {Y : Submodule S E} {s : Set (Submodule S E)}
    (hY : Y ≤ sSup s) (hs : ∀ W ∈ s, W = ⊥ ∨ IsAtom W) : atomRank Y ≤ #s := by
  obtain ⟨Z, hYZ⟩ := exists_isCompl Y
  let f : E →ₗ[S] E := Y.subtype ∘ₗ Y.projectionOnto Z hYZ
  have hfY : ∀ y ∈ Y, f y = y := fun y hy => by
    simp only [f, LinearMap.comp_apply]
    rw [show y = ((⟨y, hy⟩ : Y) : E) from rfl, Submodule.projectionOnto_apply_left]
    rfl
  have hrange : ∀ x, f x ∈ Y := fun x => (Y.projectionOnto Z hYZ x).property
  let s' : Set (Submodule S E) := {X | X ∈ Submodule.map f '' s ∧ X ≠ ⊥}
  have hs'Y : sSup s' = Y := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨⟨W, -, rfl⟩, -⟩
      rintro _ ⟨x, -, rfl⟩
      exact hrange x
    · intro y hy
      have hy' : y ∈ (sSup s).map f := ⟨y, hY hy, hfY y hy⟩
      refine (Submodule.map_le_iff_le_comap.mpr ?_) hy'
      refine sSup_le fun W hW => Submodule.map_le_iff_le_comap.mp ?_
      by_cases h : W.map f = ⊥
      · rw [h]; exact bot_le
      · exact le_sSup ⟨⟨W, hW, rfl⟩, h⟩
  have hmem : #s' ∈ {c | ∃ s : Set (Submodule S E), (∀ W ∈ s, IsAtom W) ∧ sSup s = Y ∧ #s = c} := by
    refine ⟨s', ?_, hs'Y, rfl⟩
    rintro _ ⟨⟨W, hW, rfl⟩, hX⟩
    rcases hs W hW with rfl | hA
    · exact absurd (Submodule.map_bot f) hX
    · exact isAtom_map hA f hX
  refine (csInf_le' hmem).trans ?_
  exact (Cardinal.mk_le_mk_of_subset (show s' ⊆ Submodule.map f '' s from fun _ h => h.1)).trans
    Cardinal.mk_image_le

/-- **Transfinite choice.** If each `G j` (indexed by the initial ordinal of `κ`) has atom rank at
least `κ`, there are independent simple `V j ≤ G j`. -/
theorem exists_indep_atoms [IsSemisimpleModule S E] {κ : Cardinal.{u}}
    (G : κ.ord.ToType → Submodule S E) (hG : ∀ j, κ ≤ atomRank (G j)) :
    ∃ V : κ.ord.ToType → Submodule S E, (∀ j, IsAtom (V j) ∧ V j ≤ G j) ∧ iSupIndep V := by
  classical
  let J := κ.ord.ToType
  let step : J → Submodule S E → Submodule S E := fun j P =>
    if h : ∃ W, IsAtom W ∧ W ≤ G j ∧ Disjoint W P then h.choose else ⊥
  obtain ⟨V, hV⟩ : ∃ V : J → Submodule S E, ∀ j, V j = step j (⨆ i : Set.Iio j, V i) :=
    ⟨_, fun j => (wellFounded_lt (α := J)).fix_eq
      (fun j rec => step j (⨆ i : Set.Iio j, rec i i.property)) j⟩
  have hbot : ∀ j, V j = ⊥ ∨ IsAtom (V j) := by
    intro j
    rw [hV j]
    simp only [step]
    split_ifs with h
    · exact Or.inr h.choose_spec.1
    · exact Or.inl rfl
  have hex : ∀ j, ∃ W, IsAtom W ∧ W ≤ G j ∧ Disjoint W (⨆ i : Set.Iio j, V i) := by
    intro j
    have hnle : ¬ G j ≤ ⨆ i : Set.Iio j, V i := by
      intro hle
      have h1 := atomRank_le (Y := G j) (s := Set.range fun i : Set.Iio j => V i) (by rwa [sSup_range])
        (by rintro _ ⟨i, rfl⟩; exact hbot i)
      have h2 : #(Set.range fun i : Set.Iio j => V i) < κ := by
        refine Cardinal.mk_range_le.trans_lt ?_
        have := Cardinal.mk_Iio_lt j (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        rwa [Cardinal.mk_ord_toType] at this
      exact absurd (hG j) (not_le.mpr (h1.trans_lt h2))
    obtain ⟨W, ⟨hWa, hWG⟩, hWP⟩ : ∃ W, (IsAtom W ∧ W ≤ G j) ∧ ¬ W ≤ ⨆ i : Set.Iio j, V i := by
      by_contra hc
      push Not at hc
      exact hnle ((sSup_atoms_le_eq (G j)).symm ▸ sSup_le fun W hW => hc W ⟨hW.1, hW.2⟩)
    exact ⟨W, hWa, hWG, disjoint_iff.mpr
      ((hWa.le_iff.mp inf_le_left).resolve_right fun h => hWP (inf_eq_left.mp h))⟩
  have hspec : ∀ j, IsAtom (V j) ∧ V j ≤ G j ∧ Disjoint (V j) (⨆ i : Set.Iio j, V i) := by
    intro j
    have h := (hex j).choose_spec
    have hj : V j = (hex j).choose := by
      rw [hV j]
      simp only [step]
      split_ifs with h'
      · rfl
      · exact absurd (hex j) h'
    rw [hj]
    exact h
  refine ⟨V, fun j => ⟨(hspec j).1, (hspec j).2.1⟩, ?_⟩
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero V).mpr fun s => ?_
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro v hv hsum
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha] at hsum
    have hmem : ∑ i ∈ s, v i ∈ ⨆ i : Set.Iio a, V i := Submodule.sum_mem _ fun i hi =>
      Submodule.mem_iSup_of_mem (⟨i, hlt i hi⟩ : Set.Iio a) (hv i (Finset.mem_insert_of_mem hi))
    have hva : v a = 0 := by
      have h1 : v a ∈ V a := hv a (Finset.mem_insert_self _ _)
      have h2 : v a ∈ ⨆ i : Set.Iio a, V i := by
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact neg_mem hmem
      exact (Submodule.disjoint_def.mp (hspec a).2.2) _ h1 h2
    rw [hva, zero_add] at hsum
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hva
    · exact ih v (fun i hi => hv i (Finset.mem_insert_of_mem hi)) hsum i hi

variable {T : Type u} [AddCommGroup T] [Module S T]

/-- A functional on a semisimple isotypic module, nonzero on each member of an independent
family of simple submodules. -/
theorem exists_functional [IsSemisimpleModule S E] (hiso : IsIsotypicOfType S E T) {ι : Type u}
    (V : ι → Submodule S E) (hV : ∀ i, IsAtom (V i)) (hind : iSupIndep V) :
    ∃ ψ : E →ₗ[S] T, ∀ i, ∀ v ∈ V i, v ≠ 0 → ψ v ≠ 0 := by
  classical
  have e : ∀ i, V i ≃ₗ[S] T := fun i =>
    haveI := isSimpleModule_iff_isAtom.mpr (hV i)
    (hiso (V i)).some
  obtain ⟨ψ, hψ⟩ := IsSemisimpleModule.extension_property
    (DFinsupp.lsum ℕ fun i => (V i).subtype) hind.dfinsupp_lsum_injective
    (DFinsupp.lsum ℕ fun i => (e i).toLinearMap)
  refine ⟨ψ, fun i v hv hv0 => ?_⟩
  have h := LinearMap.congr_fun hψ (DFinsupp.single i ⟨v, hv⟩)
  simp only [LinearMap.comp_apply, DFinsupp.lsum_single, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap] at h
  rw [h]
  intro h0
  exact hv0 (by simpa using congrArg Subtype.val ((e i).map_eq_zero_iff.mp h0))

/-- `X` is invariant under every endomorphism in `L`. -/
def IsLInv (L : Submonoid (Module.End S E)) (X : Submodule S E) : Prop :=
  ∀ f ∈ L, ∀ x ∈ X, f x ∈ X

/-- The smallest `L`-invariant submodule containing `Y`. -/
def lClosure (L : Submonoid (Module.End S E)) (Y : Submodule S E) : Submodule S E :=
  Submodule.span S {z | ∃ f ∈ L, ∃ y ∈ Y, f y = z}

theorem isLInv_lClosure (L : Submonoid (Module.End S E)) (Y : Submodule S E) :
    IsLInv L (lClosure L Y) := by
  intro f hf x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, hg, y, hy, rfl⟩ := hz
    exact Submodule.subset_span ⟨f * g, L.mul_mem hf hg, y, hy, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul s x _ hx => rw [map_smul]; exact Submodule.smul_mem _ s hx

theorem le_lClosure (L : Submonoid (Module.End S E)) (Y : Submodule S E) : Y ≤ lClosure L Y :=
  fun y hy => Submodule.subset_span ⟨1, L.one_mem, y, hy, rfl⟩

theorem lClosure_le {L : Submonoid (Module.End S E)} {Y C : Submodule S E} (hC : IsLInv L C)
    (h : Y ≤ C) : lClosure L Y ≤ C :=
  Submodule.span_le.mpr fun _ ⟨f, hf, y, hy, hfy⟩ => hfy ▸ hC f hf y (h hy)

/-- **Hitting family.** For an independent decomposition `t` of an invariant `B`, cutting by each
co-summand gives nonzero invariant `G W ≤ B`, one of which lies in each nonzero invariant
`C ≤ B`. -/
theorem exists_hitting (L : Submonoid (Module.End S E))
    (hcut : ∀ (X : Submodule S E) (y : E), y ∉ X → ∃ f ∈ L, (∀ x ∈ X, f x = 0) ∧ f y ≠ 0)
    {B : Submodule S E} (hB : IsLInv L B) {t : Set (Submodule S E)} (ht : sSupIndep t)
    (htB : sSup t = B) (hta : ∀ W ∈ t, IsAtom W) :
    ∃ G : Submodule S E → Submodule S E, (∀ W ∈ t, IsLInv L (G W) ∧ G W ≠ ⊥ ∧ G W ≤ B) ∧
      ∀ C, IsLInv L C → C ≠ ⊥ → C ≤ B → ∃ W ∈ t, G W ≤ C := by
  classical
  have key : ∀ W, ∃ f : Module.End S E, W ∈ t →
      f ∈ L ∧ (∀ x ∈ sSup (t \ {W}), f x = 0) ∧ ∃ y ∈ W, f y ≠ 0 := by
    intro W
    by_cases hW : W ∈ t
    · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hta W hW).1
      have hyA : y ∉ sSup (t \ {W}) := fun h => hy0 ((Submodule.disjoint_def.mp (ht hW)) y hy h)
      obtain ⟨f, hfL, hf0, hfy⟩ := hcut _ y hyA
      exact ⟨f, fun _ => ⟨hfL, hf0, y, hy, hfy⟩⟩
    · exact ⟨1, fun h => absurd h hW⟩
  choose F hF using key
  have hBW : ∀ W ∈ t, W ⊔ sSup (t \ {W}) = B := fun W hW => by
    rw [← htB, ← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hW]
  refine ⟨fun W => lClosure L (B.map (F W)), fun W hW => ⟨isLInv_lClosure _ _, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, -, y, hy, hy0⟩ := hF W hW
    intro h
    have hyB : y ∈ B := htB ▸ le_sSup hW hy
    have : F W y ∈ lClosure L (B.map (F W)) := le_lClosure _ _ ⟨y, hyB, rfl⟩
    have h' : lClosure L (B.map (F W)) = ⊥ := h
    rw [h', Submodule.mem_bot] at this
    exact hy0 this
  · exact lClosure_le hB (Submodule.map_le_iff_le_comap.mpr fun b hb => hB _ (hF W hW).1 b hb)
  · intro C hC hC0 hCB
    obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC0
    have hcB : c ∈ B := hCB hcC
    obtain ⟨W, hW, hcW⟩ : ∃ W ∈ t, c ∉ sSup (t \ {W}) := by
      by_contra h
      push Not at h
      exact hc0 (eq_zero_of_forall_mem_sSup_diff ht (htB ▸ hcB) h)
    refine ⟨W, hW, lClosure_le hC ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨hfL, hf0, -⟩ := hF W hW
    obtain ⟨a, ha, s, rfl⟩ := exists_eq_add_smul (hta W hW) (hBW W hW ▸ hb) (hBW W hW ▸ hcB) hcW
    simp only [map_add, map_smul, hf0 a ha, zero_add]
    exact C.smul_mem s (hC _ hfL c hcC)

/-- **Main generic result.** A nonzero invariant `B` and a cutter `f ∈ L` that is nonzero on
every nonzero invariant `C ≤ B`, and whose image `f B` is generated by any nonzero `f c`. -/
theorem exists_generic [IsSemisimpleModule S E] [IsSimpleModule S T]
    (hiso : IsIsotypicOfType S E T) (L : Submonoid (Module.End S E))
    (hcut : ∀ (X : Submodule S E) (y : E), y ∉ X → ∃ f ∈ L, (∀ x ∈ X, f x = 0) ∧ f y ≠ 0)
    [Nontrivial E] :
    ∃ B : Submodule S E, IsLInv L B ∧ B ≠ ⊥ ∧ ∃ f ∈ L,
      (∀ C : Submodule S E, IsLInv L C → C ≠ ⊥ → C ≤ B → ∃ c ∈ C, f c ≠ 0) ∧
      (∀ b ∈ B, ∀ c ∈ B, f c ≠ 0 → ∃ s : S, f b = s • f c) := by
  classical
  let 𝓑 : Set (Submodule S E) := {X | IsLInv L X ∧ X ≠ ⊥}
  have htop : ⊤ ∈ 𝓑 := ⟨fun _ _ _ _ => trivial, top_ne_bot⟩
  obtain ⟨B, hB𝓑, hBmin⟩ : ∃ B ∈ 𝓑, ∀ C ∈ 𝓑, atomRank B ≤ atomRank C := by
    obtain ⟨B, hB, hBeq⟩ := csInf_mem (s := atomRank '' 𝓑) ⟨_, ⊤, htop, rfl⟩
    exact ⟨B, hB, fun C hC => hBeq ▸ csInf_le' ⟨C, hC, rfl⟩⟩
  obtain ⟨s, hsa, hsB, hs⟩ := exists_atomRank B
  obtain ⟨t, hts, ht, htB⟩ := exists_sSupIndep_subset s hsa
  rw [hsB] at htB
  have hta : ∀ W ∈ t, IsAtom W := fun W hW => hsa W (hts hW)
  obtain ⟨G, hG, hhit⟩ := exists_hitting L hcut hB𝓑.1 ht htB hta
  have htne : t.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    exact hB𝓑.2 (by rw [← htB, sSup_empty])
  have hle : #t ≤ #(atomRank B).ord.ToType := by
    rw [Cardinal.mk_ord_toType, ← hs]
    exact Cardinal.mk_le_mk_of_subset hts
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hle
  have : Nonempty t := htne.to_subtype
  let g : (atomRank B).ord.ToType → t := Function.invFun emb
  have hg : Function.Surjective g := Function.invFun_surjective emb.injective
  obtain ⟨V, hV, hind⟩ := exists_indep_atoms (fun j => G (g j))
    (fun j => hBmin _ ⟨(hG _ (g j).property).1, (hG _ (g j).property).2.1⟩)
  obtain ⟨ψ, hψ⟩ := exists_functional hiso V (fun j => (hV j).1) hind
  have hC : ∀ C, IsLInv L C → C ≠ ⊥ → C ≤ B → ∃ v ∈ C, ψ v ≠ 0 := by
    intro C hC hC0 hCB
    obtain ⟨W, hWt, hWC⟩ := hhit C hC hC0 hCB
    obtain ⟨j, hj⟩ := hg ⟨W, hWt⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hV j).1.1
    have hvG : v ∈ G W := by
      have := (hV j).2 hv
      rwa [hj] at this
    exact ⟨v, hWC hvG, hψ j v hv hv0⟩
  obtain ⟨y, hyB, hy⟩ := hC B hB𝓑.1 hB𝓑.2 le_rfl
  obtain ⟨f, hfL, hfA, hfy⟩ :=
    hcut (B ⊓ LinearMap.ker ψ) y (fun h => hy (LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2))
  have key : ∀ b ∈ B, ∀ c ∈ B, ψ c ≠ 0 → ∃ s : S, f b = s • f c := by
    intro b hb c hc hc0
    obtain ⟨s, hs⟩ := IsSimpleModule.toSpanSingleton_surjective S hc0 (ψ b)
    refine ⟨s, ?_⟩
    have hmem : b - s • c ∈ B ⊓ LinearMap.ker ψ :=
      Submodule.mem_inf.mpr ⟨sub_mem hb (B.smul_mem s hc), by
        rw [LinearMap.mem_ker, map_sub, map_smul, ← hs, LinearMap.toSpanSingleton_apply, sub_self]⟩
    have h0 := hfA _ hmem
    rwa [map_sub, map_smul, sub_eq_zero] at h0
  have hfne : ∀ c ∈ B, f c ≠ 0 → ψ c ≠ 0 := fun c hc hfc hψc =>
    hfc (hfA c (Submodule.mem_inf.mpr ⟨hc, hψc⟩))
  refine ⟨B, hB𝓑.1, hB𝓑.2, f, hfL, fun C hC' hC0 hCB => ?_,
    fun b hb c hc hfc => key b hb c hc (hfne c hc hfc)⟩
  obtain ⟨v, hvC, hv⟩ := hC C hC' hC0 hCB
  refine ⟨v, hvC, fun hfv => hfy ?_⟩
  obtain ⟨s, hs⟩ := key y hyB v (hCB hvC) hv
  rw [hs, hfv, smul_zero]

end MinimalBimodule

end ACCPDual

end DartLean
