module

public import DartLean.Slop.Modules.CountablyGeneratedModule
public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.Injectivity.Essential
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Order.Zorn

@[expose] public section

section

namespace DartLean

/-! # Kaplansky's Lemma 1: a countably generated ideal of a regular ring is projective

I. Kaplansky, *On the dimension of modules and algebras X: A right hereditary ring which is not
left hereditary*, Nagoya Math. J. **13** (1958), 85–88, Lemma 1:

> Let `R` be a regular ring.  Then every countably generated right ideal `I` in `R` is projective.

(Stated here, as everywhere in this repo, for **left** ideals; apply it to `Rᵐᵒᵖ` for the right-hand
version.)  `DartLean.projective_of_countable_of_vonNeumannRegular`
(`DartLean/Slop/Regular/VonNeumannRegular.lean`, DART's `LOG_000574`) is the special case in which the *ring* is
countable; the only use countability was put to there was to enumerate the ideal, and enumerating a
countable **generating set** does just as well — if `x = ∑ rₘ aₘ` is a finite combination of
generators and `aₘ * eₙ = aₘ` for `m ≤ n`, then `x * eₙ = x`.  The proof below is that one, with
the enumeration weakened. -/

universe u

variable {R : Type u} [Ring R]

/-- **Kaplansky's Lemma 1.**  In a von Neumann regular ring, a left ideal admitting a countable
family of generators `a : ℕ → R` is projective. -/
theorem projective_of_span_range_of_vonNeumannRegular
    (hreg : IsVonNeumannRegular R) (I : Ideal R) (a : ℕ → R)
    (hmemI : ∀ n, a n ∈ I) (hspan : Submodule.span R (Set.range a) = I) :
    Module.Projective R I := by
  classical
  -- an idempotent generator for any finitely generated left ideal
  have hfg : ∀ (b : R) (n : ℕ),
      (Ideal.span {b} ⊔ Ideal.span {a (n + 1)} : Ideal R).FG :=
    fun b n => (Submodule.fg_span_singleton b).sup (Submodule.fg_span_singleton _)
  have hgen : ∀ (b : R) (n : ℕ),
      ∃ g ∈ (Ideal.span {b} ⊔ Ideal.span {a (n + 1)} : Ideal R),
        ∀ x ∈ (Ideal.span {b} ⊔ Ideal.span {a (n + 1)} : Ideal R), x * g = x :=
    fun b n => exists_idempotent_gen_of_vonNeumannRegular hreg _ (hfg b n)
  choose g hgmem hggen using hgen
  obtain ⟨e0, he0mem, he0gen⟩ :=
    exists_idempotent_gen_of_vonNeumannRegular hreg (Ideal.span {a 0})
      (Submodule.fg_span_singleton _)
  obtain ⟨e, he0, hesucc⟩ : ∃ e : ℕ → R, e 0 = e0 ∧
      ∀ n, e (n + 1) = e n + g (e n) n - g (e n) n * e n :=
    ⟨fun n => Nat.rec e0 (fun n b => b + g b n - g b n * b) n, rfl, fun _ => rfl⟩
  set J : ℕ → Ideal R :=
    fun n => Ideal.span {e n} ⊔ Ideal.span {a (n + 1)} with hJdef
  have hJ_mem_left : ∀ n, e n ∈ J n := fun n =>
    Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hJ_mem_right : ∀ n, a (n + 1) ∈ J n := fun n =>
    Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hgJ : ∀ n, g (e n) n ∈ J n := fun n => hgmem (e n) n
  have hgfix : ∀ n, ∀ x ∈ J n, x * g (e n) n = x := fun n => hggen (e n) n
  have hfixsucc : ∀ n, ∀ x ∈ J n, x * e (n + 1) = x := by
    intro n x hx
    have hxg : x * g (e n) n = x := hgfix n x hx
    rw [hesucc n]
    calc x * (e n + g (e n) n - g (e n) n * e n)
        = x * e n + x * g (e n) n - x * g (e n) n * e n := by noncomm_ring
      _ = x := by rw [hxg]; abel
  have hefix : ∀ n, e n * g (e n) n = e n := fun n => hgfix n _ (hJ_mem_left n)
  have hinv : ∀ n, e n * e n = e n ∧ e n ∈ I ∧ ∀ m ≤ n, a m * e n = a m := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · rw [he0]; exact he0gen e0 he0mem
        · rw [he0]
          have : (Ideal.span {a 0} : Ideal R) ≤ I := by
            rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmemI 0
          exact this he0mem
        · intro m hm
          obtain rfl : m = 0 := Nat.le_zero.mp hm
          rw [he0]
          exact he0gen _ (Ideal.mem_span_singleton_self _)
    | succ n ih =>
        obtain ⟨hidem, hmemI', hfix⟩ := ih
        have hJle : J n ≤ I := by
          refine sup_le ?_ ?_
          · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmemI'
          · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmemI (n + 1)
        refine ⟨?_, ?_, ?_⟩
        · have h1 : e n * e (n + 1) = e n := hfixsucc n _ (hJ_mem_left n)
          have h2 : g (e n) n * e (n + 1) = g (e n) n := hfixsucc n _ (hgJ n)
          calc e (n + 1) * e (n + 1)
              = (e n + g (e n) n - g (e n) n * e n) * e (n + 1) := by rw [hesucc n]
            _ = e n * e (n + 1) + g (e n) n * e (n + 1)
                  - g (e n) n * (e n * e (n + 1)) := by noncomm_ring
            _ = e n + g (e n) n - g (e n) n * e n := by rw [h1, h2]
            _ = e (n + 1) := (hesucc n).symm
        · rw [hesucc n]
          exact I.sub_mem (I.add_mem hmemI' (hJle (hgJ n)))
            (by simpa [smul_eq_mul] using I.smul_mem (g (e n) n) hmemI')
        · intro m hm
          refine hfixsucc n _ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hm) with hlt | rfl
          · refine Submodule.mem_sup_left ?_
            rw [← hfix m (Nat.lt_succ_iff.mp hlt)]
            exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
          · exact hJ_mem_right n
  have hmono : ∀ n m, n ≤ m → e n * e m = e n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact (hinv n).1
    | succ m hm ih =>
        have hge : e m * e (m + 1) = e m := hfixsucc m _ (hJ_mem_left m)
        rw [← ih, mul_assoc, hge, ih]
  refine projective_of_idempotent_chain I e (fun n => (hinv n).1) (fun n => (hinv n).2.1) ?_ ?_ ?_
  · intro n
    have hidem := (hinv n).1
    have h : e n * g (e n) n = e n := hefix n
    calc e (n + 1) * e n = (e n + g (e n) n - g (e n) n * e n) * e n := by rw [hesucc n]
      _ = e n * e n + g (e n) n * e n - g (e n) n * (e n * e n) := by noncomm_ring
      _ = e n := by rw [hidem]; abel
  · exact fun n => hfixsucc n _ (hJ_mem_left n)
  · -- every element of `I` is fixed on the right by some `e n`
    intro x hx
    have hstab : ∀ (y : R) (n : ℕ), y * e n = y → ∀ m, n ≤ m → y * e m = y := by
      intro y n hy m hnm
      calc y * e m = y * e n * e m := by rw [hy]
        _ = y * (e n * e m) := by rw [mul_assoc]
        _ = y := by rw [hmono n m hnm, hy]
    let S : Submodule R R :=
      { carrier := {y : R | ∃ n, y * e n = y}
        add_mem' := by
          rintro y z ⟨n, hn⟩ ⟨m, hm⟩
          exact ⟨max n m, by
            rw [add_mul, hstab y n hn _ (le_max_left n m), hstab z m hm _ (le_max_right n m)]⟩
        zero_mem' := ⟨0, by rw [zero_mul]⟩
        smul_mem' := by
          rintro r y ⟨n, hn⟩
          exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn]⟩ }
    have hsub : I ≤ S := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact ⟨n, (hinv n).2.2 n le_rfl⟩
    exact hsub hx

/-- **Kaplansky's Lemma 1**, in the `IsCountablyGenerated` packaging. -/
theorem projective_of_isCountablyGenerated_of_vonNeumannRegular
    (hreg : IsVonNeumannRegular R) (I : Ideal R) (hI : IsCountablyGenerated R I) :
    Module.Projective R I := by
  classical
  obtain ⟨s, hs, hspan⟩ := (isCountablyGenerated_submodule_iff I).mp hI
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine projective_of_span_range_of_vonNeumannRegular hreg I (fun _ => 0) (fun _ => I.zero_mem)
      ?_
    rw [← hspan]
    simp
  · obtain ⟨f, hf⟩ := hs.exists_eq_range hne
    refine projective_of_span_range_of_vonNeumannRegular hreg I f (fun n => ?_) (by rw [← hf, hspan])
    have : f n ∈ s := by rw [hf]; exact ⟨n, rfl⟩
    rw [← hspan]
    exact Submodule.subset_span this

/-- **Kaplansky's Lemmas 1 + 3 + 4 combined**: a von Neumann regular ring all of whose left ideals
are countably generated is left hereditary. -/
theorem forall_projective_of_vonNeumannRegular_of_countablyGeneratedSubmodules
    (hreg : IsVonNeumannRegular R) (hcg : CountablyGeneratedSubmodules R R) (I : Ideal R) :
    Module.Projective R I :=
  projective_of_isCountablyGenerated_of_vonNeumannRegular hreg I
    ((isCountablyGenerated_submodule_iff I).mpr (hcg I))

/-! ## The right-handed form

`Ideal Aᵐᵒᵖ` is the lattice of right ideals of `A`, and `Submodule Aᵐᵒᵖ A` is the same lattice
presented on the underlying type of `A`; `opLinearEquiv` identifies them. -/

/-- `A`, as a right `A`-module, is `Aᵐᵒᵖ`-linearly isomorphic to `Aᵐᵒᵖ`. -/
def opLinearEquiv (A : Type u) [Ring A] : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl

theorem isVonNeumannRegular_op {A : Type u} [Ring A] (h : IsVonNeumannRegular A) :
    IsVonNeumannRegular Aᵐᵒᵖ := by
  intro x
  obtain ⟨y, hy⟩ := h x.unop
  refine ⟨MulOpposite.op y, ?_⟩
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
  rw [← mul_assoc]
  exact hy

/-- **Kaplansky's Lemma 1, right-handed.**  A von Neumann regular ring all of whose *right* ideals
are countably generated is right hereditary. -/
theorem forall_ideal_projective_op {A : Type u} [Ring A] (hreg : IsVonNeumannRegular A)
    (hcg : CountablyGeneratedSubmodules Aᵐᵒᵖ A) (I : Ideal Aᵐᵒᵖ) :
    Module.Projective Aᵐᵒᵖ I :=
  forall_projective_of_vonNeumannRegular_of_countablyGeneratedSubmodules
    (isVonNeumannRegular_op hreg)
    (hcg.of_surjective (opLinearEquiv A).toLinearMap (opLinearEquiv A).surjective) I

end DartLean

end

section

/-! # Projective ideals in regular rings decompose into cyclic ideals

The support of a projective splitting gives countably generated increments, as in Kaplansky's
decomposition theorem. In a regular ring each countably generated ideal splits into cyclic ideals
by successively complementing the preceding finitely generated ideal. See Goodearl,
*Von Neumann Regular Rings*, Proposition 2.6 and the preceding paragraph.
-/

namespace DartLean
namespace HereditaryFI

variable {R : Type*} [Ring R]

private noncomputable local instance {ι : Type*} : AddCommGroup (ι →₀ R) :=
  Finsupp.instAddCommGroup

private theorem indep_union {A B : Set (Ideal R)} (hA : sSupIndep A) (hB : sSupIndep B)
    (hAB : Disjoint (sSup A) (sSup B)) : sSupIndep (A ∪ B) := by
  intro I hI
  rw [show (A ∪ B) \ {I} = (A \ {I}) ∪ (B \ {I}) by ext J; simp [or_and_right],
    sSup_union]
  rcases hI with hI | hI
  · exact (show Disjoint I (sSup (A \ {I})) from hA hI).disjoint_sup_right_of_disjoint_sup_left
      (hAB.mono (sup_le (le_sSup hI) (sSup_le_sSup Set.sdiff_subset))
        (sSup_le_sSup Set.sdiff_subset))
  · rw [sup_comm]
    exact (show Disjoint I (sSup (B \ {I})) from hB hI).disjoint_sup_right_of_disjoint_sup_left
      (hAB.symm.mono (sup_le (le_sSup hI) (sSup_le_sSup Set.sdiff_subset))
        (sSup_le_sSup Set.sdiff_subset))

private theorem exists_cyclic_decomposition_countable (hreg : IsVonNeumannRegular R)
    (I : Ideal R) (hI : IsCountablyGenerated R I) :
    ∃ B : Set (Ideal R), sSupIndep B ∧ (∀ J ∈ B, J.IsPrincipal) ∧ sSup B = I := by
  classical
  obtain ⟨s, hs, hspan⟩ := (isCountablyGenerated_submodule_iff I).mp hI
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simpa using hspan⟩
  obtain ⟨a, ha⟩ := hs.exists_eq_range hne
  let J (n : ℕ) : Ideal R := Ideal.span (a '' (↑(Finset.range n) : Set ℕ))
  have Jmono : Monotone J := fun _ _ h => Ideal.span_mono
    (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono h)))
  have Jsucc (n) : J (n + 1) = J n ⊔ Ideal.span {a n} := by
    have hr : (↑(Finset.range (n + 1)) : Set ℕ) = insert n ↑(Finset.range n) := by
      ext k
      simp only [Finset.mem_coe, Finset.mem_range, Set.mem_insert_iff]
      omega
    change Ideal.span (a '' (↑(Finset.range (n + 1)) : Set ℕ)) = _
    rw [hr, Set.image_insert_eq, Ideal.span_insert, sup_comm]
  have J0 : J 0 = ⊥ := by simp [J]
  have Jsup : ⨆ n, J n = I := by
    rw [← hspan, ha]
    apply le_antisymm
    · exact iSup_le fun n => Ideal.span_mono (Set.image_subset_range _ _)
    · apply Ideal.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_iSup_of_mem (n + 1) (Ideal.subset_span ⟨n, by simp, rfl⟩)
  choose e he hE using fun n => exists_isIdempotentElem_span_eq_of_fg hreg (J n)
    (Submodule.fg_def.mpr ⟨a '' (↑(Finset.range n) : Set ℕ),
      (Finset.range n).finite_toSet.image _, rfl⟩)
  let d (n : ℕ) := a n - a n * e n
  let D (n : ℕ) : Ideal R := Ideal.span {d n}
  have dmem (n : ℕ) : d n ∈ J (n + 1) := by
    apply Submodule.sub_mem
    · rw [Jsucc]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    · apply Jmono n.le_succ
      rw [hE n]
      exact Ideal.mem_span_singleton'.mpr ⟨a n, rfl⟩
  have Dle (n : ℕ) : D n ≤ J (n + 1) := (Ideal.span_singleton_le_iff_mem _).mpr (dmem n)
  have sup_eq (n : ℕ) : J n ⊔ D n = J (n + 1) := by
    refine le_antisymm (sup_le (Jmono n.le_succ) (Dle n)) ?_
    rw [Jsucc]
    apply sup_le le_sup_left
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h₁ : a n * e n ∈ J n := by
      rw [hE n]
      exact Ideal.mem_span_singleton'.mpr ⟨a n, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, h₁, _, Ideal.mem_span_singleton_self (d n), by simp [d]⟩
  have hdis (n : ℕ) : Disjoint (D n) (J n) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have hkill : d n * e n = 0 := by
      change (a n - a n * e n) * e n = 0
      rw [sub_mul, mul_assoc, (he n).eq, sub_self]
    have hx0 : x * e n = 0 := by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [mul_assoc, hkill, mul_zero]
    rw [hE n] at hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rwa [mul_assoc, (he n).eq] at hx0
  have hind : iSupIndep D := iSupIndep_nat_of_disjoint_sup_range D fun n =>
    (hdis n).mono_right (Finset.sup_le fun k hk => (Dle k).trans (Jmono (by simpa using hk)))
  have hsup : ⨆ n, D n = I := by
    rw [← Jsup]
    refine le_antisymm (iSup_le fun n => (Dle n).trans (le_iSup J (n + 1))) ?_
    apply iSup_le
    intro n
    induction n with
    | zero => rw [J0]; exact bot_le
    | succ n ih => rw [← sup_eq n]; exact sup_le ih (le_iSup D n)
  exact ⟨Set.range D, hind.sSupIndep_range, by rintro _ ⟨n, rfl⟩; exact ⟨d n, rfl⟩,
    by simpa only [sSup_range] using hsup⟩

/-- A projective left ideal of a regular ring is an internal direct sum of principal ideals. -/
theorem exists_cyclic_decomposition (hreg : IsVonNeumannRegular R)
    (L : Ideal R) (hproj : Module.Projective R L) :
    ∃ B : Set (Ideal R), sSupIndep B ∧ (∀ J ∈ B, J.IsPrincipal) ∧ sSup B = L := by
  classical
  obtain ⟨sectionMap, hs⟩ := Module.projective_def.mp hproj
  let closed (s : Set L) := ∀ i ∈ s, ↑(sectionMap i).support ⊆ s
  let K (s : Set L) : Ideal R := Ideal.span (Subtype.val '' s)
  have Kmono : Monotone K := fun _ _ h => Ideal.span_mono (Set.image_mono h)
  have Kle (s : Set L) : K s ≤ L := Ideal.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  have range_proj (s : Set L) (hclosed : closed s) :
      ∃ p : L →ₗ[R] R, (∀ x, p x ∈ K s) ∧ ∀ x : L, (x : R) ∈ K s → p x = x := by
    let f (i : L) : R := if i ∈ s then i else 0
    let p : L →ₗ[R] R := (Finsupp.linearCombination R f).comp sectionMap
    have hf (i : L) : f i ∈ K s := by
      by_cases hi : i ∈ s
      · change (if i ∈ s then (i : R) else 0) ∈ K s
        split_ifs
        exact Ideal.subset_span ⟨i, hi, rfl⟩
      · simp [f, hi]
    have hp (x : L) : p x ∈ K s := by
      change Finsupp.linearCombination R f (sectionMap x) ∈ K s
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun i _ => (K s).smul_mem _ (hf i)
    refine ⟨p, hp, ?_⟩
    have hfix (i : L) (hi : i ∈ s) : p i = i := by
      have hh := congrArg Subtype.val (hs i)
      change ((Finsupp.linearCombination R (id : L → L) (sectionMap i) : L) : R) = i at hh
      rw [← hh]
      simp only [p, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Submodule.coe_sum, Submodule.coe_smul, id_eq]
      exact Finset.sum_congr rfl fun j hj => by rw [show f j = j by simp [f, hclosed i hi hj]]
    have hker : K s ≤ (LinearMap.ker (p - L.subtype)).map L.subtype := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hfix i hi)), rfl⟩
    intro x hx
    obtain ⟨y, hy, heq⟩ := hker hx
    obtain rfl : y = x := Subtype.ext heq
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
  have grow (s : Set L) (hs : closed s) (x : L) :
      ∃ t : Set L, t.Countable ∧ x ∈ t ∧ closed (s ∪ t) := by
    let T : ℕ → Set L := Nat.rec {x} fun _ u => u ∪ ⋃ i ∈ u, ↑(sectionMap i).support
    have hcount (n : ℕ) : (T n).Countable := by
      induction n with
      | zero => exact Set.countable_singleton _
      | succ n ih =>
        exact ih.union (ih.biUnion fun i _ => (sectionMap i).support.finite_toSet.countable)
    refine ⟨⋃ n, T n, Set.countable_iUnion hcount, Set.mem_iUnion.2 ⟨0, rfl⟩, ?_⟩
    intro i hi j hj
    rcases hi with hi | hi
    · exact Or.inl (hs i hi hj)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hi
      exact Or.inr (Set.mem_iUnion.2 ⟨n + 1,
        Or.inr (Set.mem_iUnion₂.2 ⟨i, hn, hj⟩)⟩)
  let eligible : Set (Set L × Set (Ideal R)) :=
    {q | closed q.1 ∧ sSupIndep q.2 ∧ (∀ J ∈ q.2, J.IsPrincipal) ∧ sSup q.2 = K q.1}
  obtain ⟨⟨s, B⟩, ⟨hsClosed, hBInd, hBPrin, hBsup⟩, hmax⟩ := zorn_le₀ eligible (by
    intro c hc hchain
    let s' := ⋃ q : c, q.val.1
    let B' := ⋃ q : c, q.val.2
    have hdir : Directed (· ⊆ ·) fun q : c => q.val.2 := fun q q' =>
      (hchain.directedOn.directed_val q q').imp fun _ h => ⟨h.1.2, h.2.2⟩
    refine ⟨(s', B'), ⟨?_, sSupIndep_iUnion_of_directed hdir (fun q => (hc q.property).2.1),
      ?_, ?_⟩, ?_⟩
    · intro i hi j hj
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨q, (hc q.property).1 i hq hj⟩
    · intro J hJ
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hJ
      exact (hc q.property).2.2.1 J hq
    · apply le_antisymm
      · apply sSup_le
        intro J hJ
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hJ
        exact (le_sSup hq).trans ((hc q.property).2.2.2 ▸
          Kmono (Set.subset_iUnion (fun q : c => q.val.1) q))
      · apply Ideal.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hi
        have hmem : (i : R) ∈ K q.val.1 := Ideal.subset_span ⟨i, hq, rfl⟩
        rw [← (hc q.property).2.2.2] at hmem
        exact sSup_le_sSup (Set.subset_iUnion (fun q : c => q.val.2) q) hmem
    · intro q hq
      exact ⟨Set.subset_iUnion (fun q : c => q.val.1) ⟨q, hq⟩,
        Set.subset_iUnion (fun q : c => q.val.2) ⟨q, hq⟩⟩)
  refine ⟨B, hBInd, hBPrin, hBsup.trans (le_antisymm (Kle s) ?_)⟩
  intro x hx
  by_contra hnot
  obtain ⟨t, ht, hxt, hst⟩ := grow s hsClosed ⟨x, hx⟩
  obtain ⟨p, hp, hpfix⟩ := range_proj s hsClosed
  let q : L →ₗ[R] R := L.subtype - p
  let D : Ideal R := Ideal.span (q '' t)
  have hDle : D ≤ K (s ∪ t) := by
    apply Ideal.span_le.mpr
    rintro z ⟨i, hi, rfl⟩
    exact (K (s ∪ t)).sub_mem (Ideal.subset_span ⟨i, Or.inr hi, rfl⟩)
      (Kmono Set.subset_union_left (hp i))
  have hDdis : Disjoint (K s) D := by
    have hker : D ≤ (LinearMap.ker p).map L.subtype := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      let pi : L := ⟨p i, Kle s (hp i)⟩
      refine ⟨i - pi, LinearMap.mem_ker.mpr ?_, rfl⟩
      exact (map_sub p i pi).trans (sub_eq_zero.mpr (hpfix pi (hp i)).symm)
    apply Submodule.disjoint_def.mpr
    intro y hy hyD
    obtain ⟨i, hi, rfl⟩ := hker hyD
    exact (hpfix i hy).symm.trans (LinearMap.mem_ker.mp hi)
  have hsup : K s ⊔ D = K (s ∪ t) := by
    refine le_antisymm (sup_le (Kmono Set.subset_union_left) hDle) ?_
    apply Ideal.span_le.mpr
    rintro z ⟨i, hi | hi, rfl⟩
    · exact Submodule.mem_sup_left (Ideal.subset_span ⟨i, hi, rfl⟩)
    · exact Submodule.mem_sup.mpr ⟨p i, hp i, q i, Ideal.subset_span ⟨i, hi, rfl⟩,
        by change p i + ((i : R) - p i) = i; abel⟩
  have hcg : IsCountablyGenerated R D :=
    (isCountablyGenerated_submodule_iff D).mpr ⟨q '' t, ht.image q, rfl⟩
  obtain ⟨E, hEInd, hEPrin, hEsup⟩ := exists_cyclic_decomposition_countable hreg D hcg
  have hnew : (s ∪ t, B ∪ E) ∈ eligible := by
    refine ⟨hst, indep_union hBInd hEInd (hBsup ▸ hEsup ▸ hDdis), ?_, ?_⟩
    · intro J hJ
      exact hJ.elim (hBPrin J) (hEPrin J)
    · rw [sSup_union, hBsup, hEsup, hsup]
  have hle : (s ∪ t, B ∪ E) ≤ (s, B) := hmax hnew ⟨Set.subset_union_left, Set.subset_union_left⟩
  exact hnot (Ideal.subset_span ⟨⟨x, hx⟩, hle.1 (Or.inr hxt), rfl⟩)

end HereditaryFI
end DartLean

end
