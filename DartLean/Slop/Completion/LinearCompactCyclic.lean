module

public import DartLean.Slop.Completion.LinearCompact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.RingTheory.Jacobson.Basic
public import TauCeti.RingTheory.SimpleModule.Socle

@[expose] public section

/-! # Linear compactness from compact cyclic submodules

If a finitely solvable system of cosets has no solution, compactness of finite
spans constructs a sequence in which no term belongs to the span of the others.
-/

namespace DartLean.T102199

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private theorem compact_sup {A B : Submodule R M} (hA : IsLinearlyCompact R A)
    (hB : IsLinearlyCompact R B) :
    IsLinearlyCompact R (A ⊔ B : Submodule R M) := by
  let f := A.subtype.coprod B.subtype
  have hf : LinearMap.range f = A ⊔ B := by simp [f, LinearMap.range_coprod]
  rw [← hf]
  exact (hA.prod hB).of_surjective f.rangeRestrict fun ⟨_, x, hx⟩ =>
    ⟨x, Subtype.ext hx⟩

/-- If all cyclic submodules are linearly compact, failure of linear compactness
produces an infinite irredundant set of generators of a submodule. -/
theorem exists_irredundant_of_not_linearlyCompact
    (hcyclic : ∀ x : M, IsLinearlyCompact R (Submodule.span R {x}))
    (hM : ¬ IsLinearlyCompact R M) :
    ∃ a : ℕ → M, ∀ n, a n ∉ Submodule.span R (a '' {i | i ≠ n}) := by
  classical
  unfold IsLinearlyCompact at hM
  push Not at hM
  obtain ⟨ι, N, c, hfin, hnone⟩ := hM
  choose x hx using hfin
  let P (s : Finset ι) := ⨅ i ∈ s, N i
  have hP (s : Finset ι) (z : M) : z ∈ P s ↔ ∀ i ∈ s, z ∈ N i := by
    simp [P, Submodule.mem_iInf]
  have hmono {s t : Finset ι} (h : s ⊆ t) : P t ≤ P s :=
    fun z hz => (hP s z).mpr fun i hi => (hP t z).mp hz i (h hi)
  have hcenter {s t : Finset ι} (h : s ⊆ t) : x t - x s ∈ P s :=
    (hP s _).mpr fun i hi => by
      rw [show x t - x s = (x t - c i) - (x s - c i) by abel]
      exact sub_mem (hx t i (h hi)) (hx s i hi)
  have hcompact (s : Finset M) : IsLinearlyCompact R (Submodule.span R (s : Set M)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Submodule.span_empty]
      exact IsLinearlyCompact.of_subsingleton
    | insert y s _ ih =>
      rw [Finset.coe_insert, Submodule.span_insert]
      exact compact_sup (hcyclic y) ih
  have next (s : Finset ι) (t : Finset M) :
      ∃ s' : Finset ι, s ⊆ s' ∧
        x s' - x s ∉ Submodule.span R (t : Set M) ⊔ P s' := by
    let A := Submodule.span R (t : Set M)
    by_contra! h
    have hchoices (v : Finset ι) : ∃ a : A, (a : M) - (x (s ∪ v) - x s) ∈ P (s ∪ v) := by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h (s ∪ v) Finset.subset_union_left)
      refine ⟨⟨a, ha⟩, ?_⟩
      rw [← hab, show a - (a + b) = -b by abel]
      exact neg_mem hb
    choose a ha using hchoices
    have hcong (v : Finset ι) (i : ι) (hi : i ∈ s ∪ v) :
        x s + (a v : M) - c i ∈ N i := by
      rw [show x s + (a v : M) - c i =
        ((a v : M) - (x (s ∪ v) - x s)) + (x (s ∪ v) - c i) by abel]
      exact add_mem ((hP _ _).mp (ha v) i hi) (hx _ i hi)
    obtain ⟨b, hb⟩ := (hcompact t).system
      (fun v => (P (s ∪ v)).comap A.subtype) a (by
        intro V
        refine ⟨a (V.sup id), fun v hv => (hP _ _).mpr fun i hi => ?_⟩
        have hi' := Finset.union_subset_union_right (Finset.le_sup (f := id) hv) hi
        change (a (V.sup id) : M) - (a v : M) ∈ N i
        rw [show (a (V.sup id) : M) - (a v : M) =
          (x s + (a (V.sup id) : M) - c i) - (x s + (a v : M) - c i) by abel]
        exact sub_mem (hcong _ i hi') (hcong _ i hi))
    obtain ⟨i, hi'⟩ := hnone (x s + (b : M))
    apply hi'
    have hi : i ∈ s ∪ ({i} : Finset ι) := by simp
    rw [show x s + (b : M) - c i =
      ((b : M) - (a {i} : M)) + (x s + (a {i} : M) - c i) by abel]
    exact add_mem ((hP _ _).mp (hb {i}) i hi) (hcong _ i hi)
  choose step hstep hnew using next
  let q : ℕ → Finset ι × Finset M := Nat.rec (∅, ∅) fun _ q =>
    let s' := step q.1 q.2
    (s', insert (x s' - x q.1) q.2)
  let d (n : ℕ) := x (q (n + 1)).1 - x (q n).1
  have hq (n : ℕ) : (q n).1 ⊆ (q (n + 1)).1 := hstep _ _
  have hqmono : Monotone fun n => (q n).1 := monotone_nat_of_le_succ hq
  have hseen {m n : ℕ} (hmn : m < n) : d m ∈ (q n).2 := by
    induction n with
    | zero => omega
    | succ n ih =>
      change d m ∈ insert (d n) (q n).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self _ _
  refine ⟨d, fun n hn => hnew (q n).1 (q n).2 ?_⟩
  refine (Submodule.span_le.mpr ?_) hn
  rintro _ ⟨m, hm, rfl⟩
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact Submodule.mem_sup_left (Submodule.subset_span (hseen hlt))
  · exact Submodule.mem_sup_right
      (hmono (hqmono (Nat.succ_le_of_lt hgt)) (hcenter (hq m)))

/-- If every submodule has finitely generated radical top, an infinite
sequence cannot be irredundant. -/
theorem exists_redundant_of_finite_radical_top
    (hfinite : ∀ C : Submodule R M, Module.Finite R (C ⧸
      (Ring.jacobson R) • (⊤ : Submodule R C))) (d : ℕ → M) :
    ∃ n, d n ∈ Submodule.span R (d '' {i | i ≠ n}) := by
  let C := Submodule.span R (Set.range d)
  let J := Ring.jacobson R
  let D : Submodule R C := J • ⊤
  let v (n : ℕ) : C := ⟨d n, Submodule.subset_span (Set.mem_range_self n)⟩
  let z (n : ℕ) : C ⧸ D := D.mkQ (v n)
  have hv : Submodule.span R (Set.range v) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff C (fun n => (v n).property)).mpr rfl
  have hz : Submodule.span R (Set.range z) = ⊤ := by
    rw [show Set.range z = D.mkQ '' Set.range v by
      rw [← Set.range_comp]; rfl, ← Submodule.map_span, hv, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr D.mkQ_surjective
  let A : ℕ →o Submodule R (C ⧸ D) :=
    ⟨fun n => Submodule.span R (z '' Set.Iio n),
      fun _ _ h => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
  have hA : iSup A = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hz, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact le_iSup A (n + 1) (Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩)
  have hfg : (⊤ : Submodule R (C ⧸ D)).FG := (hfinite C).fg_top
  obtain ⟨n, hn⟩ := hfg.stabilizes_of_iSup_eq A hA
  let S := Submodule.span R (d '' {i | i ≠ n})
  let S' := Submodule.span R (v '' {i | i ≠ n})
  have hmap : S'.map D.mkQ = Submodule.span R (z '' {i | i ≠ n}) := by
    rw [Submodule.map_span, Set.image_image]
  have hzn : z n ∈ S'.map D.mkQ := by
    rw [hmap]
    apply Submodule.span_mono
      (Set.image_mono (show Set.Iio n ⊆ {i : ℕ | i ≠ n} from fun i hi => ne_of_lt hi))
    change z n ∈ A n
    rw [← hn]
    exact Submodule.mem_top
  obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.mp hzn
  have hyS : (y : M) ∈ S := by
    have hS : S'.map C.subtype = S := by
      rw [Submodule.map_span, Set.image_image]
      rfl
    exact hS ▸ Submodule.mem_map_of_mem hy
  have hdD : v n - y ∈ D := by
    rw [← D.ker_mkQ, LinearMap.mem_ker, map_sub, hyz, sub_self]
  have hsub : d n - (y : M) ∈ J • C :=
    (Submodule.mem_smul_top_iff J C (v n - y)).mp hdD
  have hC : C ≤ S ⊔ Submodule.span R {d n} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases h : i = n
    · subst i
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (d n))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, h, rfl⟩)
  have hJC : J • C ≤ S ⊔ J • Submodule.span R {d n} := by
    apply Submodule.smul_le.mpr
    intro r hr b hb
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp (hC hb)
    rw [smul_add]
    exact Submodule.add_mem_sup (S.smul_mem r ha) (Submodule.smul_mem_smul hr hc)
  have hdn : d n ∈ S ⊔ J • Submodule.span R {d n} := by
    have hmem : (y : M) + (d n - (y : M)) ∈ S ⊔ J • Submodule.span R {d n} :=
      add_mem (Submodule.mem_sup_left hyS) (hJC hsub)
    rwa [add_sub_cancel] at hmem
  obtain ⟨a, ha, b, hb, heq⟩ := Submodule.mem_sup.mp hdn
  obtain ⟨r, hr, rfl⟩ := Submodule.mem_smul_span_singleton.mp hb
  have hmem : (1 - r) • d n ∈ S := by
    have hdiff : d n - r • d n = a := (eq_sub_of_add_eq heq).symm
    rwa [sub_smul, one_smul, hdiff]
  obtain ⟨s, hs⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hr).exists_left_inv
  refine ⟨n, ?_⟩
  have := S.smul_mem s hmem
  rwa [← mul_smul, hs, one_smul] at this

/-- The radical top of any module over a ring with semisimple Jacobson quotient
is semisimple. -/
theorem isSemisimpleModule_radical_top
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (C : Submodule R M) : IsSemisimpleModule R (C ⧸ Ring.jacobson R • (⊤ : Submodule R C)) := by
  let D : Submodule R C := Ring.jacobson R • ⊤
  have hT : Module.IsTorsionBySet R (C ⧸ D) (Ring.jacobson R : Set R) := by
    rintro x ⟨r, hr⟩
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change r • (Submodule.Quotient.mk x : C ⧸ D) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := hT.module
  exact hT.isSemisimpleModule_iff.mp inferInstance

/-- Over a ring with semisimple Jacobson quotient, compact cyclic submodules and
finite generation of all semisimple subquotients imply linear compactness. -/
theorem linearlyCompact_of_cyclic_of_finite_semisimple_sections
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (hcyclic : ∀ x : M, IsLinearlyCompact R (Submodule.span R {x}))
    (hfinite : ∀ (C : Submodule R M) (D : Submodule R C),
      IsSemisimpleModule R (C ⧸ D) → Module.Finite R (C ⧸ D)) :
    IsLinearlyCompact R M := by
  by_contra hn
  obtain ⟨d, hd⟩ := exists_irredundant_of_not_linearlyCompact hcyclic hn
  obtain ⟨n, hn⟩ := exists_redundant_of_finite_radical_top
    (fun C => hfinite C _ (isSemisimpleModule_radical_top C)) d
  exact hd n hn

end DartLean.T102199
