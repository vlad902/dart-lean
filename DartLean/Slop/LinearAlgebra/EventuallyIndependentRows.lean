module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Eventually independent rows over division rings

Assign each label a row of width `2 ^ (n + 1)` at stage `n`. For every finite
set of labels and every sufficiently large stage, a column can extract any
chosen row in the set by pairing to one with it and to zero with the others.

Binary labels use distinct prefix positions. Over an infinite division ring,
separate coefficient streams by finite prefixes and choose rows in general
position, keeping the order of multiplication in the pairing.
-/

namespace DartLean

open Cardinal

universe u

variable {D : Type u} [DivisionRing D]

private theorem avoid_linear_equations (n : ℕ) {I : Type u} (hI : #I < #D)
    (f : I → (Fin n → D) →ₗ[D] D) (hf : ∀ i, f i ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  classical
  induction n generalizing I with
  | zero =>
    refine ⟨0, fun i => (hf i ?_).elim⟩
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  | succ n ih =>
    let tail : (Fin n → D) →ₗ[D] (Fin (n + 1) → D) :=
      { toFun := fun x => Fin.cons 0 x
        map_add' := fun x y => by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp
        map_smul' := fun a x => by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp }
    let head : Fin (n + 1) → D := Fin.cons 1 0
    have split (t : D) (x : Fin n → D) : Fin.cons t x = t • head + tail x := by
      ext j
      refine Fin.cases ?_ (fun _ => ?_) j <;> simp [head, tail]
    let a (i : I) := f i head
    have eq (i : I) (t : D) (x : Fin n → D) :
        f i (Fin.cons t x) = t * a i + f i (tail x) := by
      rw [split, map_add, map_smul]
      rfl
    have hsmall : #({i : I // a i = 0}) < #D := mk_subtype_le _ |>.trans_lt hI
    obtain ⟨x, hx⟩ := ih hsmall (fun i => (f i).comp tail) (fun i hi => by
      apply hf i
      apply LinearMap.ext
      intro y
      rw [← Fin.cons_self_tail (q := y), eq, i.property, mul_zero, zero_add]
      exact DFunLike.congr_fun hi _)
    let bad (i : I) := -(f i (tail x)) * (a i)⁻¹
    have hb : #(Set.range bad) < #D := mk_range_le.trans_lt hI
    have hb' : (Set.range bad) ≠ Set.univ := fun h =>
      hb.not_ge (by rw [h, mk_univ])
    obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp hb'
    refine ⟨Fin.cons t x, fun i hi => ?_⟩
    rw [eq] at hi
    by_cases ha : a i = 0
    · exact hx ⟨i, ha⟩ (by simpa [ha] using hi)
    · apply ht
      refine ⟨i, ?_⟩
      have hh := congrArg (· * (a i)⁻¹) (eq_neg_of_add_eq_zero_left hi)
      simpa [mul_assoc, ha, bad] using hh.symm

private theorem avoid_proper_subspaces (n : ℕ) {I : Type u} (hI : #I < #D)
    (S : I → Submodule D (Fin n → D)) (hS : ∀ i, S i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ S i := by
  classical
  choose v hv using fun i => (Set.ne_univ_iff_exists_notMem _).mp
    (show (S i : Set (Fin n → D)) ≠ Set.univ from fun h => hS i (SetLike.coe_injective h))
  choose f hf hker using fun i => Submodule.exists_le_ker_of_notMem (hv i)
  obtain ⟨x, hx⟩ := avoid_linear_equations n hI f (fun i h => hf i (by simp [h]))
  exact ⟨x, fun i hi => hx i (hker i hi)⟩

private theorem finset_subset_of_sUnion_chain {A : Type u} {C : Set (Set A)}
    (hC : IsChain (· ⊆ ·) C) (hCn : C.Nonempty) (s : Finset A)
    (hs : (s : Set A) ⊆ ⋃₀ C) : ∃ t ∈ C, (s : Set A) ⊆ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert x s hx ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨t, ht, hst⟩ := ih hs.2
    obtain ⟨b, hb, hxb⟩ := hs.1
    rcases hC.total ht hb with h | h
    · exact ⟨b, hb, by simpa only [Finset.coe_insert] using Set.insert_subset_iff.mpr ⟨hxb, hst.trans h⟩⟩
    · exact ⟨t, ht, by simpa only [Finset.coe_insert] using Set.insert_subset_iff.mpr ⟨h hxb, hst⟩⟩

/-- An infinite division ring admits a family of as many vectors as scalars in each positive
finite dimension, with every subset of size at most the dimension linearly independent. -/
theorem exists_general_position_rows [Infinite D] {n : ℕ} (hn : 1 < n) :
    ∃ g : D ↪ (Fin n → D), ∀ s : Finset D, s.card ≤ n → LinearIndepOn D g (s : Set D) := by
  classical
  let V := Fin n → D
  let good (S : Set V) := ∀ t : Finset V, (t : Set V) ⊆ S → t.card ≤ n →
    LinearIndepOn D id (t : Set V)
  obtain ⟨S, hS, hmax⟩ := zorn_subset {S | good S} (fun C hCg hC => by
    refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro t ht hn'
    by_cases hCn : C.Nonempty
    · obtain ⟨s, hs, hts⟩ := finset_subset_of_sUnion_chain hC hCn t ht
      exact hCg hs t hts hn'
    · have hC0 := Set.not_nonempty_iff_eq_empty.mp hCn
      have ht0 : t = ∅ := by simpa [hC0] using ht
      simp [ht0])
  have hcard : #D ≤ #S := by
    by_contra! hsmall
    let I := {t : Finset S // t.card < n}
    have hI : #I < #D := (mk_subtype_le _).trans_lt (by
      cases finite_or_infinite S with
      | inl h =>
        let _ := Fintype.ofFinite S
        exact (mk_lt_aleph0 (α := Finset S)).trans_le (aleph0_le_mk D)
      | inr h => rwa [mk_finset_of_infinite])
    let pieces (t : I) : Finset V := t.val.map ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨v, hv⟩ := avoid_proper_subspaces n hI
      (fun t => Submodule.span D (pieces t : Set V)) (fun t => by
        apply ne_of_lt
        apply span_lt_top_of_card_lt_finrank
        rw [show (pieces t : Set V).toFinset = pieces t by simp, Module.finrank_pi]
        simpa [pieces] using t.property)
    have hAvoid (t : Finset V) (ht : (t : Set V) ⊆ S) (htn : t.card < n) :
        v ∉ Submodule.span D (t : Set V) := by
      let t' := t.subtype (· ∈ S)
      have ht' : t'.map ⟨Subtype.val, Subtype.val_injective⟩ = t := by
        ext x
        simpa [t'] using (fun hx : x ∈ t => ht hx)
      have htc : t'.card < n := by rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩), ht']; exact htn
      simpa only [pieces, ht'] using hv ⟨t', htc⟩
    have hvS : v ∉ S := fun h => hAvoid {v} (by simpa using h)
      (by simpa using hn)
      (Submodule.subset_span (by simp))
    have hg : good (insert v S) := by
      intro t ht htn
      by_cases hvt : v ∈ t
      · have ht' : (↑(t.erase v) : Set V) ⊆ S := by
          intro x hx
          have hx' := Finset.mem_erase.mp hx
          exact (Set.mem_insert_iff.mp (ht hx'.2)).resolve_left hx'.1
        have hc : (t.erase v).card < n := (Finset.card_erase_lt_of_mem hvt).trans_le htn
        have hli := hS (t.erase v) ht' hc.le
        have hin := (linearIndepOn_insert (by simp : v ∉ (↑(t.erase v) : Set V))).mpr
          ⟨hli, by simpa using hAvoid _ ht' hc⟩
        simpa only [← Finset.coe_insert, Finset.insert_erase hvt] using hin
      · exact hS t (fun x hx => (Set.mem_insert_iff.mp (ht hx)).resolve_left
          (fun h => hvt (h ▸ hx))) htn
    exact hvS (hmax hg (Set.subset_insert _ _) (by simp))
  obtain ⟨g⟩ := hcard
  let g' : D ↪ V := g.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨g', fun s hs => ?_⟩
  have hm : (↑(s.map g') : Set V) ⊆ S := by
    rw [Finset.coe_map]
    rintro _ ⟨x, _, rfl⟩
    exact (g x).property
  have hh := hS (s.map g') hm (by simpa using hs)
  rw [Finset.coe_map] at hh
  exact hh.linearIndependent.comp (fun x : (s : Set D) =>
    ⟨g' x, ⟨x, x.property, rfl⟩⟩) (fun _ _ h =>
      Subtype.ext (g'.injective (congrArg (fun y : (g' '' ↑s : Set V) => (y : V)) h)))


private theorem exists_prefix_injOn {A : Type*} (s : Finset (ℕ → A)) :
    ∃ N, ∀ n ≥ N, Set.InjOn (fun x : ℕ → A => fun i : Fin (n + 1) => x i) ↑s := by
  classical
  have hw (x y : ℕ → A) : ∃ k, x ≠ y → x k ≠ y k := by
    by_cases h : x = y
    · exact ⟨0, fun h' => (h' h).elim⟩
    · exact ⟨(Function.ne_iff.mp h).choose, fun _ => (Function.ne_iff.mp h).choose_spec⟩
  choose k hk using hw
  refine ⟨(s.product s).sup (fun p => k p.1 p.2), fun n hn x hx y hy he => ?_⟩
  by_contra hne
  have hkn : k x y ≤ n := (Finset.le_sup (f := fun p => k p.1 p.2)
    (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)).trans hn
  exact hk x y hne (congrFun he ⟨k x y, Nat.lt_succ_of_le hkn⟩)

private theorem extract_independent_row {I : Type*} [DecidableEq I] {m : ℕ}
    (c : I → Fin m → D) (hc : LinearIndependent D c) (l : I) :
    ∃ coeff : Fin m → D, ∀ x, ∑ i, c x i * coeff i = if x = l then 1 else 0 := by
  classical
  let L := Finsupp.linearCombination D c
  obtain ⟨G, hG⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hc)
  let F := (Finsupp.lapply l).comp G
  refine ⟨fun i => F (Pi.single i 1), fun x => ?_⟩
  have h₁ : ∑ i, c x i • (Pi.single i 1 : Fin m → D) = c x := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · simp
  have h₂ : G (c x) = Finsupp.single x 1 := by
    simpa [L] using DFunLike.congr_fun hG (Finsupp.single x 1)
  have he : F (c x) = if x = l then 1 else 0 := by
    simp [F, h₂, Finsupp.single_apply, eq_comm]
  rw [← h₁, map_sum] at he
  simpa only [map_smul, smul_eq_mul] using he

/-- Prefixes of streams over an infinite division ring select eventually independent rows. -/
theorem exists_stream_coefficient_rows [Infinite D] [DecidableEq (ℕ → D)] :
    ∃ c : (ℕ → D) → (n : ℕ) → Fin (2 ^ (n + 1)) → D,
      ∀ (s : Finset (ℕ → D)) (l : ℕ → D), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (2 ^ (n + 1)) → D,
        ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0 := by
  classical
  have hwidth (n : ℕ) : 1 < 2 ^ (n + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos n
    omega
  choose g hg using fun n => exists_general_position_rows (D := D) (hwidth n)
  have hList : #(List D) ≤ #D := (mk_list_eq_mk D).le
  obtain ⟨code⟩ := hList
  let enc (n : ℕ) (x : ℕ → D) := code (List.ofFn fun i : Fin (n + 1) => x i)
  refine ⟨fun x n => g n (enc n x), fun s l hl => ?_⟩
  obtain ⟨N, hN⟩ := exists_prefix_injOn s
  refine ⟨max N s.card, fun n hn => ?_⟩
  have hi : Set.InjOn (enc n) (s : Set (ℕ → D)) := fun x hx y hy he =>
    hN n ((le_max_left _ _).trans hn) hx hy
      (List.ofFn_injective (code.injective he))
  have hs : (s.image (enc n)).card ≤ 2 ^ (n + 1) :=
    Finset.card_image_le.trans (((le_max_right _ _).trans hn).trans
      ((Nat.lt_two_pow_self (n := n)).le.trans (by simp [pow_succ])))
  have hie := hg n (s.image (enc n)) hs
  rw [Finset.coe_image] at hie
  have hlin : LinearIndependent D (fun x : (s : Set (ℕ → D)) => g n (enc n x)) :=
    hie.linearIndependent.comp (fun x : (s : Set (ℕ → D)) =>
      ⟨enc n x, ⟨x, x.property, rfl⟩⟩) (fun x y h =>
        Subtype.ext (hi x.property y.property (congrArg Subtype.val h)))
  obtain ⟨coeff, hcoeff⟩ := extract_independent_row _ hlin ⟨l, hl⟩
  exact ⟨coeff, fun x hx => by simpa using hcoeff ⟨x, hx⟩⟩

/-- Binary stream prefixes select distinct standard basis rows eventually on each finite set. -/
theorem exists_binary_coefficient_rows [DecidableEq (ℕ → Bool)] :
    ∃ c : (ℕ → Bool) → (n : ℕ) → Fin (2 ^ (n + 1)) → D,
      ∀ (s : Finset (ℕ → Bool)) (l : ℕ → Bool), l ∈ s → ∃ N, ∀ n ≥ N,
      ∃ coeff : Fin (2 ^ (n + 1)) → D,
        ∀ x ∈ s, ∑ i, c x n i * coeff i = if x = l then 1 else 0 := by
  classical
  let enc (n : ℕ) : (Fin (n + 1) → Bool) ≃ Fin (2 ^ (n + 1)) :=
    Fintype.equivOfCardEq (by simp)
  let idx (n : ℕ) (x : ℕ → Bool) := enc n (fun i => x i)
  refine ⟨fun x n i => if i = idx n x then 1 else 0, fun s l hl => ?_⟩
  obtain ⟨N, hN⟩ := exists_prefix_injOn s
  refine ⟨N, fun n hn => ⟨fun i => if i = idx n l then 1 else 0, fun x hx => ?_⟩⟩
  rw [Finset.sum_eq_single (idx n x)]
  · simp only [↓reduceIte, one_mul]
    congr 1
    exact propext ⟨fun h => hN n hn hx hl ((enc n).injective h), congrArg (idx n)⟩
  · intro j _ hj
    simp [hj]
  · simp

end DartLean
