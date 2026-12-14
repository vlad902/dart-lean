module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.RingTheorems.T_100078
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

namespace DartLean

/-! # Semiprime linearly compact rings have ACC on annihilators

In a nonzero uniform singular ideal, use a separating family of annihilator cuts of
least cardinality. Transfinite refinement of congruences gives a single multiplier
that preserves nonzero products on every cut. A second recursion constructs elements
in successively deeper cuts whose cosets separate them from the spans of earlier
elements. The resulting partial sums cannot have a limit in their span, contradicting
linear compactness. No published source for this implication is known.
-/

namespace SemiprimeLinearCompact

open scoped Cardinal Ordinal

universe u

variable {R : Type u} [Ring R]

private def cut (U : Ideal R) (F : Set U) : Ideal R :=
  U ⊓ leftAnnihilator (Subtype.val '' F)

private theorem mem_cut {U : Ideal R} {F : Set U} {a : R} :
    a ∈ cut U F ↔ a ∈ U ∧ ∀ f ∈ F, a * (f : R) = 0 := by
  constructor
  · intro ha
    exact ⟨ha.1, fun f hf => ha.2 (f : R) (Set.mem_image_of_mem Subtype.val hf)⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb => ?_⟩
    obtain ⟨f, hf, heq⟩ := hb
    rw [← heq]
    exact h f hf

private theorem exists_mul_ne_zero (hR : P_11 R) {U W : Ideal R}
    (hU : IsUniformSubmodule U) (hWU : W ≤ U) (hW : W ≠ ⊥)
    {x : R} (hx : x ∈ U) (hx0 : x ≠ 0) : ∃ w ∈ W, x * w ≠ 0 := by
  by_contra! h
  have hspan : Ideal.span {x} ≤ U := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hspan0 : Ideal.span {x} ≠ (⊥ : Ideal R) := by
    simpa [Ideal.span_singleton_eq_bot] using hx0
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hU.2 W (Ideal.span {x}) hWU hspan hW hspan0)
  have hzW : z ∈ W := hz.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz.2
  exact hz0 (hR z fun a => by
    calc
      z * a * z = r * (x * (a * z)) := by
        nth_rw 1 [← hr]
        rw [mul_assoc, mul_assoc]
      _ = 0 := by rw [h _ (W.mul_mem_left a hzW), mul_zero])

private theorem cut_finite_ne_bot {U : Ideal R} (hU : U ≠ ⊥)
    (hs : U ≤ (singularIdeal R).asIdeal) {F : Set U} (hF : F.Finite) : cut U F ≠ ⊥ := by
  classical
  have key (s : Finset U) : cut U (s : Set U) ≠ ⊥ := by
    induction s using Finset.induction with
    | empty =>
      have : cut U (∅ : Set U) = U := by ext a; simp [mem_cut]
      simpa only [Finset.coe_empty, this] using hU
    | insert f s hf ih =>
      have he := mem_singularIdeal.mp (hs f.property) (cut U (s : Set U)) ih
      convert he using 1
      ext a
      simp only [mem_cut, Finset.coe_insert, Set.forall_mem_insert, Submodule.mem_inf,
        mem_leftAnnihilator_singleton]
      tauto
  simpa using key hF.toFinset

/-- Least size of a family of elements whose common annihilator inside `U` is zero. -/
private theorem exists_separatingFamily (hR : P_11 R) {U : Ideal R}
    (hU : IsUniformSubmodule U) (hs : U ≤ (singularIdeal R).asIdeal) :
    ∃ (F : Set U), cut U F = ⊥ ∧ Cardinal.aleph0 ≤ #F ∧
      ∀ G : Set U, #G < #F → cut U G ≠ ⊥ := by
  classical
  have huniv : cut U Set.univ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr ?_
    obtain ⟨hxU, hzero⟩ := mem_cut.mp hx
    by_contra hx0
    obtain ⟨w, hw, hw0⟩ := exists_mul_ne_zero hR hU le_rfl hU.ne_bot hxU hx0
    exact hw0 (hzero ⟨w, hw⟩ trivial)
  let sizes : Set Cardinal.{u} := {c | ∃ F : Set U, cut U F = ⊥ ∧ c = #F}
  have hsize : sizes.Nonempty := ⟨#(Set.univ : Set U), Set.univ, huniv, rfl⟩
  obtain ⟨F, hF, hcard⟩ := csInf_mem hsize
  refine ⟨F, hF, ?_, fun G hG hzero => ?_⟩
  · by_contra! hfin
    have := Cardinal.lt_aleph0_iff_finite.mp hfin
    exact cut_finite_ne_bot hU.ne_bot hs (Set.toFinite F) hF
  · exact hG.not_ge (hcard ▸ csInf_le (OrderBot.bddBelow sizes) ⟨G, hzero, rfl⟩)

/-- Use a sequence of nested linear congruences to avoid all the prescribed zero products. -/
private theorem exists_mul_avoiding (hR : P_11 R) (hLC : IsLinearlyCompact R R)
    {U : Ideal R} (hU : IsUniformSubmodule U) {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (hsmall : ∀ i : ι, ∀ p : Set.Iio i → U, cut U (Set.range p) ≠ ⊥)
    (v : ι → U) (hv : ∀ i, (v i : R) ≠ 0) : ∃ t : U, ∀ i, (v i : R) * t ≠ 0 := by
  classical
  let K (p : U) : Submodule R U := Submodule.comap U.subtype (leftAnnihilator {(p : R)})
  have memK {p a b : U} : a - b ∈ K p ↔ ((a : R) - b) * p = 0 := by
    exact mem_leftAnnihilator_singleton
  let admissible (i : ι) (previous : Set.Iio i → U × U) (c : U × U) :=
    (∀ j, c.1 - (previous j).1 ∈ K (previous j).2) ∧
      (v i : R) * c.1 * c.2 ≠ 0
  have extend (i : ι) (previous : Set.Iio i → U × U)
      (b : U) (hb : ∀ j, b - (previous j).1 ∈ K (previous j).2) :
      ∃ c, admissible i previous c := by
    let W := cut U (Set.range fun j => (previous j).2)
    obtain ⟨w, hw, hvw⟩ := exists_mul_ne_zero hR hU (inf_le_left : W ≤ U)
      (hsmall i fun j => (previous j).2) (v i).property (hv i)
    let wU : U := ⟨w, (mem_cut.mp hw).1⟩
    have hwK : ∀ j, wU ∈ K (previous j).2 := fun j =>
      mem_leftAnnihilator_singleton.mpr ((mem_cut.mp hw).2 _ ⟨j, rfl⟩)
    have hex : ∃ a : U, (∀ j, a - (previous j).1 ∈ K (previous j).2) ∧ (v i : R) * a ≠ 0 := by
      by_cases h : (v i : R) * b = 0
      · refine ⟨b + wU, fun j => ?_, ?_⟩
        · rw [show b + wU - (previous j).1 = (b - (previous j).1) + wU by abel]
          exact (K _).add_mem (hb j) (hwK j)
        · change (v i : R) * ((b : R) + w) ≠ 0
          simpa [mul_add, h] using hvw
      · exact ⟨b, hb, h⟩
    obtain ⟨a, ha, hva⟩ := hex
    obtain ⟨p, hp, hp0⟩ := exists_mul_ne_zero hR hU le_rfl hU.ne_bot
      (U.mul_mem_left (v i : R) a.property) hva
    exact ⟨(a, ⟨p, hp⟩), ha, hp0⟩
  let pick (i : ι) (previous : ∀ j, j < i → U × U) : U × U :=
    if h : ∃ c, admissible i (fun j => previous j j.property) c then h.choose else (0, 0)
  let c : ι → U × U := wellFounded_lt.fix pick
  have hc (i : ι) : c i = pick i (fun j _ => c j) := WellFounded.fix_eq _ _ _
  have fit (i : ι) : admissible i (fun j => c j) (c i) := by
    refine wellFounded_lt.induction (C := fun i => admissible i (fun j => c j) (c i)) i ?_
    intro i ih
    have hfin (s : Finset (Set.Iio i)) :
        ∃ b : U, ∀ j ∈ s, b - (c j).1 ∈ K (c j).2 := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, by simp⟩
      let j := s.max' hs
      refine ⟨(c j).1, fun k hk => ?_⟩
      have hkj : k ≤ j := Finset.le_max' s k hk
      rcases hkj.eq_or_lt with heq | hlt
      · rw [heq, sub_self]
        exact (K _).zero_mem
      · exact (ih j j.property).1 ⟨k, hlt⟩
    obtain ⟨b, hb⟩ := (hLC.of_le U).system (fun j : Set.Iio i => K (c j).2)
      (fun j => (c j).1) hfin
    have he := extend i (fun j => c j) b hb
    rw [hc]
    simpa only [pick, dite_eq_left he] using he.choose_spec
  obtain ⟨a, ha⟩ := (hLC.of_le U).system (fun i => K (c i).2) (fun i => (c i).1)
    (fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, by simp⟩
      let j := s.max' hs
      refine ⟨(c j).1, fun k hk => ?_⟩
      have hkj : k ≤ j := Finset.le_max' s k hk
      rcases hkj.eq_or_lt with heq | hlt
      · rw [heq, sub_self]
        exact (K _).zero_mem
      · exact (fit j).1 ⟨k, hlt⟩)
  refine ⟨a, fun i h => (fit i).2 ?_⟩
  have hh : (a : R) * (c i).2 = ((c i).1 : R) * (c i).2 :=
    sub_eq_zero.mp (by simpa only [sub_mul] using memK.mp (ha i))
  rw [mul_assoc, ← hh, ← mul_assoc, h, zero_mul]

/-- An antitone separating family of submodules stays separating modulo any submodule. -/
private theorem exists_notMem_sup (hLC : IsLinearlyCompact R R)
    {ι : Type*} [LinearOrder ι] [Nonempty ι] (L : ι → Ideal R) (hL : Antitone L)
    (hsep : ∀ a : R, (∀ i, a ∈ L i) → a = 0) (N : Ideal R) {x : R} (hx : x ∉ N) :
    ∃ i, x ∉ N ⊔ L i := by
  by_contra! h
  have hex (i : ι) : ∃ n : N, x - (n : R) ∈ L i := by
    obtain ⟨n, hn, a, ha, heq⟩ := Submodule.mem_sup.mp (h i)
    exact ⟨⟨n, hn⟩, by simpa [← heq] using ha⟩
  choose n hn using hex
  obtain ⟨z, hz⟩ := (hLC.of_le N).of_directed
    (fun i => Submodule.comap N.subtype (L i)) n
    (fun i j => by
      have step (i k : ι) (hik : i ≤ k) :
          n k - n i ∈ Submodule.comap N.subtype (L i) ∧
            Submodule.comap N.subtype (L k) ≤ Submodule.comap N.subtype (L i) := by
        refine ⟨?_, Submodule.comap_mono (hL hik)⟩
        change (n k : R) - (n i : R) ∈ L i
        rw [show (n k : R) - (n i : R) = (x - (n i : R)) - (x - (n k : R)) by abel]
        exact (L i).sub_mem (hn i) (hL hik (hn k))
      exact ⟨max i j, step i _ (le_max_left ..), step j _ (le_max_right ..)⟩)
  have heq : x - (z : R) = 0 := hsep _ fun i => by
    have hz' : (z : R) - (n i : R) ∈ L i := hz i
    rw [show x - (z : R) = (x - (n i : R)) - ((z : R) - (n i : R)) by abel]
    exact (L i).sub_mem (hn i) hz'
  exact hx (sub_eq_zero.mp heq ▸ z.property)

/-- One finite stage of the sequence of partial sums, with a multiplier killing its span
and still acting nontrivially on every cut. -/
private structure SumStage {ι : Type*} (U : Ideal R) (L : ι → Ideal R) where
  index : ι
  span : Ideal R
  center : span
  multiplier : R
  kills : span ≤ leftAnnihilator {multiplier}
  image_mem : ∀ i, ∀ x ∈ L i, x * multiplier ∈ U
  image_ne : ∀ i, ∃ x ∈ L i, x * multiplier ≠ 0

private theorem singular_not_uniform (hR : P_11 R) (hLC : IsLinearlyCompact R R)
    {U : Ideal R} (hU : IsUniformSubmodule U) (hs : U ≤ (singularIdeal R).asIdeal) : False := by
  classical
  obtain ⟨F, hF, hinf, hmin⟩ := exists_separatingFamily hR hU hs
  let ι := (#F).ord.ToType
  have hcard : #ι = #F := Cardinal.mk_ord_toType _
  have hord : (Cardinal.ord #ι) = typeLT ι := by
    rw [hcard]
    exact (Ordinal.type_toType _).symm
  have : Nonempty ι := Cardinal.mk_ne_zero_iff.mp
    (hcard ▸ (Cardinal.aleph0_pos.trans_le hinf).ne')
  let e : ι ≃ F := Classical.choice (Cardinal.eq.mp hcard)
  let f : ι → U := fun i => e i
  have hsmall (i : ι) (p : Set.Iio i → U) : cut U (Set.range p) ≠ ⊥ := by
    apply hmin
    exact lt_of_le_of_lt Cardinal.mk_range_le ((Cardinal.mk_Iio_lt i hord).trans_eq hcard)
  let L (i : ι) := cut U (Set.range fun j : Set.Iic i => f j)
  have hL0 (i : ι) : L i ≠ ⊥ := by
    apply hmin
    exact lt_of_le_of_lt Cardinal.mk_range_le
      ((Cardinal.mk_Iic_lt i hord (hcard ▸ hinf)).trans_eq hcard)
  have hLU (i : ι) : L i ≤ U := inf_le_left
  have hL : Antitone L := by
    intro i j hij x hx
    refine mem_cut.mpr ⟨hLU j hx, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (mem_cut.mp hx).2 _ ⟨⟨k, k.property.trans hij⟩, rfl⟩
  have hsep (x : R) (hx : ∀ i, x ∈ L i) : x = 0 := by
    have : x ∈ cut U F := by
      refine mem_cut.mpr ⟨hLU (Classical.arbitrary ι) (hx _), fun z hz => ?_⟩
      let i := e.symm ⟨z, hz⟩
      have hfi : f i = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      rw [← hfi]
      exact (mem_cut.mp (hx i)).2 _ ⟨⟨i, Set.mem_Iic.mpr le_rfl⟩, rfl⟩
    simpa [hF] using this
  have step (a : SumStage U L) : ∃ b : SumStage U L,
      a.span ≤ b.span ∧ a.index ≤ b.index ∧
        (b.center : R) - (a.center : R) ∈ L a.index ∧
        (b.center : R) - (a.center : R) ∉ a.span ⊔ L b.index := by
    choose w hw hw0 using a.image_ne
    let v (i : ι) : U :=
      ⟨w i * a.multiplier, a.image_mem i _ (hw i)⟩
    obtain ⟨t, ht⟩ := exists_mul_avoiding hR hLC hU hsmall v hw0
    let map := LinearMap.mulRight R a.multiplier
    have himage : Submodule.map map (L a.index) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨map (w a.index), Submodule.mem_map_of_mem (hw a.index), hw0 a.index⟩
    have hess := mem_singularIdeal.mp (hs t.property) _ himage
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hess
    obtain ⟨x, hx, hmap⟩ := Submodule.mem_map.mp hz.2
    have hxz : x * a.multiplier = z := hmap
    have hkill : x * (a.multiplier * (t : R)) = 0 := by
      rw [← mul_assoc, hxz]
      exact mem_leftAnnihilator_singleton.mp hz.1
    have hxN : x ∉ a.span := fun hxN => hz0 (hxz ▸ mem_leftAnnihilator_singleton.mp (a.kills hxN))
    obtain ⟨j, hj⟩ := exists_notMem_sup hLC L hL hsep a.span hxN
    let S := a.span ⊔ Ideal.span {x}
    have hcenter : (a.center : R) + x ∈ S :=
      S.add_mem ((le_sup_left : a.span ≤ S) a.center.property)
        ((le_sup_right : Ideal.span {x} ≤ S) (Ideal.subset_span (by simp)))
    let b : SumStage U L := {
      index := max a.index j
      span := S
      center := ⟨_, hcenter⟩
      multiplier := a.multiplier * (t : R)
      kills := sup_le
        (fun r hr => mem_leftAnnihilator_singleton.mpr (by
          rw [← mul_assoc, mem_leftAnnihilator_singleton.mp (a.kills hr), zero_mul]))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_leftAnnihilator_singleton.mpr hkill)))
      image_mem := fun _ r _ => by rw [← mul_assoc]; exact U.mul_mem_left _ t.property
      image_ne := fun i => ⟨w i, hw i, by rw [← mul_assoc]; exact ht i⟩ }
    refine ⟨b, le_sup_left, le_max_left .., ?_, ?_⟩
    · change (a.center : R) + x - (a.center : R) ∈ L a.index
      simpa only [add_sub_cancel_left] using hx
    · change (a.center : R) + x - (a.center : R) ∉ a.span ⊔ L (max a.index j)
      rw [add_sub_cancel_left]
      exact fun hx => hj ((sup_le_sup_left (hL (le_max_right ..)) _) hx)
  choose next hnext using step
  let initial : SumStage U L := {
    index := Classical.arbitrary ι
    span := ⊥
    center := 0
    multiplier := 1
    kills := bot_le
    image_mem := fun i x hx => by simpa using hLU i hx
    image_ne := fun i => by simpa using Submodule.exists_mem_ne_zero_of_ne_bot (hL0 i) }
  let a : ℕ → SumStage U L := fun n => Nat.rec initial (fun _ s => next s) n
  have hstep (n : ℕ) := hnext (a n)
  have hmono : Monotone (fun n => (a n).span) := monotone_nat_of_le_succ fun n => (hstep n).1
  have hanti : Antitone (fun n => L (a n).index) :=
    hL.comp_monotone (monotone_nat_of_le_succ fun n => (hstep n).2.1)
  have hdiff (m n : ℕ) (hmn : m ≤ n) :
      ((a n).center : R) - ((a m).center : R) ∈ L (a m).index := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have h := (L (a m).index).add_mem (hanti hmn (hstep n).2.2.1) ih
      simpa only [sub_add_sub_cancel] using h
  let N := ⨆ n, (a n).span
  let c (n : ℕ) : N := ⟨_, le_iSup (fun n => (a n).span) n (a n).center.property⟩
  obtain ⟨z, hz⟩ := (hLC.of_le N).of_directed (fun n => Submodule.comap N.subtype (L (a n).index)) c
    (fun m n => ⟨max m n, ⟨hdiff m _ (le_max_left ..), Submodule.comap_mono (hanti (le_max_left ..))⟩,
      ⟨hdiff n _ (le_max_right ..), Submodule.comap_mono (hanti (le_max_right ..))⟩⟩)
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp z.property
  have hzn : (z : R) - ((a n).center : R) ∈ (a n).span := (a n).span.sub_mem hn (a n).center.property
  have hzn' : (z : R) - ((a (n + 1)).center : R) ∈ L (a (n + 1)).index := hz (n + 1)
  apply (hstep n).2.2.2
  rw [show ((a (n + 1)).center : R) - (a n).center =
      ((z : R) - (a n).center) - ((z : R) - (a (n + 1)).center) by abel]
  exact sub_mem
    ((le_sup_left : (a n).span ≤ (a n).span ⊔ L (a (n + 1)).index) hzn)
    ((le_sup_right : L (a (n + 1)).index ≤ (a n).span ⊔ L (a (n + 1)).index) hzn')

/-- The singular ideal vanishes in a semiprime left linearly compact ring. -/
private theorem nonsingular (hR : P_11 R) (hLC : P_170.left R) : P_73.left R := by
  apply isLeftNonsingular_iff_singularIdeal_eq_bot.mpr
  by_contra h
  let S := (singularIdeal R).asIdeal
  have hS : S ≠ ⊥ := by
    intro hbot
    apply h
    ext x
    change x ∈ S ↔ x ∈ (⊥ : Ideal R)
    rw [hbot]
  obtain ⟨_, E, _, hE, hEss⟩ := exists_isUniformSum_udim (T_520 hLC)
  obtain ⟨U, hUle, hU⟩ := hE.exists_isUniformSubmodule (V := E ⊓ S) inf_le_left (hEss S hS)
  exact singular_not_uniform hR hLC hU (hUle.trans inf_le_right)

end SemiprimeLinearCompact

/-- A semiprime left linearly compact ring satisfies ACC on left annihilators. -/
@[dart_ring_theorem]
theorem T_102138 {R : Type u} [Ring R] : P_11 R ∧ P_170.left R → P_89.left R := by
  rintro ⟨hR, hLC⟩
  exact (T_100078_left ⟨SemiprimeLinearCompact.nonsingular hR hLC, T_520 hLC⟩).1

/-- A semiprime right linearly compact ring satisfies ACC on right annihilators. -/
theorem T_102138_mirror {R : Type u} [Ring R] : P_11 R ∧ P_170.right R → P_89.right R :=
  fun ⟨hR, hLC⟩ => T_102138 (R := Rᵐᵒᵖ) ⟨P_11.symmetric hR, hLC⟩

end DartLean
