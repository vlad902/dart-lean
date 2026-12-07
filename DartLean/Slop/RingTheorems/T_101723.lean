module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.Socle.VRing
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingTheorems.T_100661
public import DartLean.Slop.RingTheorems.T_101413
public import DartLean.Slop.RingTheorems.T_121
public import DartLean.Slop.RingTheorems.T_150

@[expose] public section

/-! # Countable left dual max rings with finitely generated socle

Camillo, *Modules whose quotients have finite Goldie dimension*, Pacific J. Math. 69 (1977),
pp. 337–338, selects maps to simple quotients vanishing on successive finite sets of elements
of a non-finitely-generated module. Here finitely many simple classes let us choose the
same simple target, and countability lets us sum the maps pointwise with finite support.
The resulting uncountably many maps contradict the countability imposed by left duality.
For the converse, Faith–Menal, *A counterexample to a conjecture of Johns* (1992),
Theorem 2.3, uses the semisimple socle to show that the Jacobson quotient of a Johns ring
is a V-ring. The argument here cuts the quotient by a submodule maximal among those
avoiding a point and embeds its cyclic submodules into the socle. The nilpotent radical
then lifts the left max property. The sources give these ingredients, and the literature
search found no statement of the equivalence.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

open scoped BigOperators

/-- A countable module with countably many maps into `T` has a finite set on which every
nonzero map into `T` is nonzero somewhere. -/
private theorem exists_finite_detection {M T : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] [Countable M] [Countable (M →ₗ[R] T)] :
    ∃ F : Finset M, ∀ f : M →ₗ[R] T, (∀ x ∈ F, f x = 0) → f = 0 := by
  classical
  by_contra! h
  obtain ⟨enum, hen⟩ := exists_surjective_nat M
  choose index hindex using hen
  choose g hg hgne using fun n => h ((Finset.range n).image enum)
  have hvanish (n : ℕ) (x : M) (hx : index x < n) : g n x = 0 :=
    hg n x (Finset.mem_image.mpr ⟨index x, Finset.mem_range.mpr hx, hindex x⟩)
  have hnz (n : ℕ) : ∃ x : M, g n x ≠ 0 := by
    by_contra! hz
    exact hgne n (LinearMap.ext fun x => by simpa using hz x)
  choose x hx using hnz
  let k : ℕ → ℕ := Nat.rec 0 fun _ kn => max kn (index (x kn)) + 1
  have hk : StrictMono k :=
    strictMono_nat_of_lt_succ fun n => Nat.lt_succ_of_le (le_max_left _ _)
  have hkle (n : ℕ) : n ≤ k n := hk.id_le n
  let f (n : ℕ) := g (k n)
  have htail (j i : ℕ) (hji : j < i) : f i (x (k j)) = 0 :=
    hvanish _ _ ((Nat.lt_succ_of_le (le_max_right (k j) _)).trans_le
      (hk.monotone (Nat.succ_le_of_lt hji)))
  have hfinite (y : M) : (Function.support fun i => f i y).Finite :=
    (Set.finite_le_nat (index y)).subset fun i hi => by
      change i ≤ index y
      exact le_of_not_gt fun hlt => hi (hvanish _ _ (hlt.trans_le (hkle i)))
  let coord : M →ₗ[R] (ℕ →₀ T) :=
    { toFun := fun y => Finsupp.ofSupportFinite _ (hfinite y)
      map_add' := fun a b => Finsupp.ext fun i => (f i).map_add a b
      map_smul' := fun r a => Finsupp.ext fun i => (f i).map_smul r a }
  let term (S : Set ℕ) (i : ℕ) : T →ₗ[R] T := if i ∈ S then LinearMap.id else 0
  let encode (S : Set ℕ) : M →ₗ[R] T := ((Finsupp.lsum ℕ) (term S)).comp coord
  have heval (S : Set ℕ) (n : ℕ) :
      encode S (x (k n)) = ∑ i ∈ Finset.range (n + 1), term S i (f i (x (k n))) := by
    change ((Finsupp.lsum ℕ) (term S)) (coord (x (k n))) = _
    rw [Finsupp.lsum_apply, Finsupp.sum_of_support_subset]
    · rfl
    · intro i hi
      have hne := Finsupp.mem_support_iff.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt fun hlt => hne (htail n i hlt)))
    · intro i _
      exact (term S i).map_zero
  have hinj : Function.Injective encode := by
    intro S S' he
    ext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have heq := LinearMap.congr_fun he (x (k n))
      rw [heval, heval, Finset.sum_range_succ, Finset.sum_range_succ] at heq
      have hprefix :
          (∑ i ∈ Finset.range n, term S i (f i (x (k n)))) =
            ∑ i ∈ Finset.range n, term S' i (f i (x (k n))) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [term, ih i (Finset.mem_range.mp hi)]
      rw [hprefix, add_right_inj] at heq
      by_cases hS : n ∈ S <;> by_cases hS' : n ∈ S'
      · exact iff_of_true hS hS'
      · exact (hx (k n) (by simpa [term, f, hS, hS'] using heq)).elim
      · exact (hx (k n) (by simpa [term, f, hS, hS'] using heq.symm)).elim
      · exact iff_of_false hS hS'
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Set ℕ)
  obtain ⟨n, hn⟩ := henumerate {i | i ∉ enumerate i}
  have hdiag : n ∈ enumerate n ↔ n ∉ enumerate n := by
    nth_rw 1 [hn]
    rfl
  exact not_iff_self hdiag.symm

private theorem fg_of_max_of_left_dual [Countable R] (hd : P_91.left R)
    (hmax : P_148.left R) [Finite (SimpleClass R)] (I : Ideal R) : I.FG := by
  classical
  let W (c : SimpleClass R) := R ⧸ c.rep
  have (c : SimpleClass R) : IsSimpleModule R (W c) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp c.rep_isMaximal)
  have hdetect (c : SimpleClass R) :
      ∃ F : Finset I, ∀ f : I →ₗ[R] W c, (∀ x ∈ F, f x = 0) → f = 0 := by
    have := countable_linearMap_ideal_of_left_dual hd I (W := W c)
    exact exists_finite_detection
  choose F hF using hdetect
  cases nonempty_fintype (SimpleClass R)
  let G : Finset I := Finset.univ.biUnion F
  let N := Submodule.span R (G : Set I)
  have htop : N = ⊤ := by
    by_contra hne
    obtain ⟨K, hK⟩ := hmax (I ⧸ N) (Submodule.Quotient.nontrivial_iff.mpr hne)
    have hsimple := isSimpleModule_iff_isCoatom.mpr hK
    obtain ⟨c, ⟨e⟩⟩ := CSKasch.exists_isOfClass hsimple
    let f : I →ₗ[R] W c := e.toLinearMap.comp (K.mkQ.comp N.mkQ)
    have hsurj : Function.Surjective f :=
      e.surjective.comp (K.mkQ_surjective.comp N.mkQ_surjective)
    have hf : f = 0 := hF c f (fun x hx => by
      have hxN : x ∈ N := Submodule.subset_span (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hx⟩)
      change e (K.mkQ (N.mkQ x)) = 0
      have hx0 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hxN
      rw [hx0, map_zero, map_zero])
    have : Nontrivial (W c) := IsSimpleModule.nontrivial R (W c)
    obtain ⟨y, hy⟩ := exists_ne (0 : W c)
    obtain ⟨z, rfl⟩ := hsurj y
    exact hy (LinearMap.congr_fun hf z)
  have hfg : N.FG := ⟨G, rfl⟩
  have himage : N.map I.subtype = I := by rw [htop, Submodule.map_top, I.range_subtype]
  exact himage ▸ hfg.map I.subtype

/-- The left Johns ring criterion for left max, via the semisimple socle argument of
Faith–Menal, *A counterexample to a conjecture of Johns*, Theorem 2.3. -/
private theorem max_of_left_dual_of_noetherian [IsNoetherianRing R]
    (hd : P_91.left R) : P_148.left R := by
  have hdual := isLeftDualRing_iff.mp hd
  have hj := isNilpotent_jacobson_of_johns hdual
  apply MarkovMaxPI.P_148_left_of_quotient_jacobson _ (T_150 hj).1
  let J := Ring.jacobson R
  intro M _ _ hM
  let : Nontrivial M := hM
  let π := Ideal.Quotient.mk J
  let : Module R M := Module.compHom M π
  let ord := compHomSubmoduleOrderIsoOfSurjective π Ideal.Quotient.mk_surjective M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨N, hxN, hN⟩ := exists_maximal_notMem (R := R) hx
  let Q := M ⧸ N
  let q : Q := N.mkQ x
  have hq : q ≠ 0 := fun h => hxN ((Submodule.Quotient.mk_eq_zero N).mp h)
  have hmem (D : Submodule R Q) (hD : D ≠ ⊥) : q ∈ D := by
    have hle : N ≤ D.comap N.mkQ := fun y hy => by
      change N.mkQ y ∈ D
      rw [show N.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hy]
      exact D.zero_mem
    have hne : N ≠ D.comap N.mkQ := fun he => hD (by
      rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective D, ← he]
      apply (Submodule.eq_bot_iff _).mpr
      rintro _ ⟨m, hm, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero N).mpr hm)
    exact hN _ (lt_of_le_of_ne hle hne)
  have hJ (r : R) (hr : r ∈ J) (z : Q) : r • z = 0 := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective z
    have hrm : r • m = 0 := by
      change π r • m = 0
      rw [show π r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
    rw [← map_smul, hrm, map_zero]
  let S : Submodule R Q := Submodule.span R {q}
  have hS (y : Q) (hy : y ≠ 0) : y ∈ S := by
    let f := LinearMap.toSpanSingleton R Q y
    let D := LinearMap.range f
    have hyD : y ∈ D := ⟨1, one_smul R y⟩
    have hD : D ≠ ⊥ := fun h => hy (by simpa [h] using hyD)
    obtain ⟨a, ha⟩ := hmem D hD
    have haK : a ∉ LinearMap.ker f := fun h => hq (ha.symm.trans h)
    obtain ⟨b, hb, hab⟩ :
        ∃ b : R, (∀ r ∈ LinearMap.ker f, r * b = 0) ∧ a * b ≠ 0 := by
      by_contra! h
      exact haK (hdual.mem_of_forall _ h)
    have hbS : b ∈ Ring.socle R := by
      rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hdual]
      exact fun r hr => hb r (hJ r hr y)
    let g : R →ₗ[R] Ring.socle R :=
      LinearMap.toSpanSingleton R (Ring.socle R) ⟨b, hbS⟩
    have hfg : LinearMap.ker f ≤ LinearMap.ker g := fun r hr => Subtype.ext (hb r hr)
    let p : D →ₗ[R] Ring.socle R :=
      ((LinearMap.ker f).liftQ g hfg).comp f.quotKerEquivRange.symm.toLinearMap
    let qD : D := ⟨q, hmem D hD⟩
    have hqD : p qD ≠ 0 := by
      have hqa : f.quotKerEquivRange ((LinearMap.ker f).mkQ a) = qD := Subtype.ext ha
      intro hzero
      rw [← hqa] at hzero
      have hga : g a = 0 := by
        simpa only [p, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
          Submodule.mkQ_apply, Submodule.liftQ_apply] using hzero
      exact hab (congrArg Subtype.val hga)
    have hqD_mem (K : Submodule R D) (hK : K ≠ ⊥) : qD ∈ K := by
      have hmap : K.map D.subtype ≠ ⊥ := by
        intro he
        exact hK (Submodule.map_injective_of_injective D.subtype_injective (by simpa using he))
      obtain ⟨z, hz, hzq⟩ := hmem (K.map D.subtype) hmap
      exact (show z = qD from Subtype.ext hzq) ▸ hz
    have hpinj : Function.Injective p := LinearMap.ker_eq_bot.mp
      (not_not.mp fun hker => hqD (hqD_mem p.ker hker))
    have : IsSemisimpleModule R D := IsSemisimpleModule.of_injective p hpinj
    obtain ⟨C, hcompl⟩ := exists_isCompl (S.comap D.subtype)
    have hC : C = ⊥ := by
      by_contra hne
      have hqS : qD ∈ S.comap D.subtype := Submodule.mem_span_singleton_self q
      have hqbot : qD ∈ (⊥ : Submodule R D) :=
        (disjoint_iff.mp hcompl.disjoint) ▸
          (show qD ∈ S.comap D.subtype ⊓ C from ⟨hqS, hqD_mem C hne⟩)
      exact hq (congrArg Subtype.val ((Submodule.mem_bot R).mp hqbot))
    have htop : S.comap D.subtype = ⊤ := eq_top_of_isCompl_bot (hC ▸ hcompl)
    exact show (⟨y, hyD⟩ : D) ∈ S.comap D.subtype from htop ▸ Submodule.mem_top
  have hsimple : IsSimpleModule R Q := by
    have : Nontrivial Q := ⟨⟨q, 0, hq⟩⟩
    have : IsSimpleOrder (Submodule R Q) := by
      refine ⟨fun D => (eq_or_ne D ⊥).imp_right fun hD => ?_⟩
      apply top_le_iff.mp
      intro y _
      rcases eq_or_ne y 0 with rfl | hy
      · exact D.zero_mem
      · exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem D hD))) (hS y hy)
    exact ⟨⟩
  exact ⟨ord N, (ord.isCoatom_iff N).mpr (isSimpleModule_iff_isCoatom.mp hsimple)⟩

/-- For countable left dual rings, left Noetherian is equivalent to left max with finitely
generated left socle. -/
@[dart_ring_theorem]
theorem T_101723 :
    P_149 R ∧ P_91.left R ∧ P_99.left R ∧ P_148.left R ↔
      P_149 R ∧ P_91.left R ∧ P_64.left R := by
  constructor
  · rintro ⟨hc, hd, hs, hm⟩
    have : Countable R := hc
    have := CogenFGSocle.finite_simpleClass_of_p81_of_fg_socle (T_121 hd) hs
    exact ⟨hc, hd, isNoetherian_def.mpr (fg_of_max_of_left_dual hd hm)⟩
  · rintro ⟨hc, hd, hn⟩
    have : IsNoetherianRing R := hn
    exact ⟨hc, hd, isNoetherian_def.mp hn (Ring.socle R), max_of_left_dual_of_noetherian hd⟩

/-- The right-handed form. -/
theorem T_101723_mirror :
    P_149 R ∧ P_91.right R ∧ P_99.right R ∧ P_148.right R ↔
      P_149 R ∧ P_91.right R ∧ P_64.right R := by
  have eq := T_101723 (R := Rᵐᵒᵖ)
  exact ⟨fun ⟨hc, hd, hs, hm⟩ => ⟨hc, hd, (eq.mp ⟨P_149.symmetric hc, hd, hs, hm⟩).2.2⟩,
    fun ⟨hc, hd, hn⟩ => ⟨hc, hd, (eq.mpr ⟨P_149.symmetric hc, hd, hn⟩).2.2⟩⟩

end DartLean
