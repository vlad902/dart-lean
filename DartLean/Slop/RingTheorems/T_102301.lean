module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.Regular.GoodearlPrimitive
public import DartLean.Slop.Regular.PiRegular
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

/-! # Simple-injectivity and ACC on principal left ideals give a finitely generated socle

An essential cyclic extension of a simple left ideal in an indecomposable summand has a proper
self-embedding whenever the summand contains a second independent copy of the simple. Infinitely
many independent copies then embed copies of this extension. Simple-injectivity lets one realize
the transition relations of their direct limit by a map into the regular module, contradicting
ACC on cyclic left ideals. No published source for this implication is known; the proof is this
project's own.
-/

namespace DartLean.SimpleInjectiveACCP

open LinearMap
open scoped BigOperators

universe u

variable {R : Type u} [Ring R]

private theorem extend_along_simple {M : Type*} [AddCommGroup M] [Module R M]
    (hsi : P_107.left R) (S : Ideal R) (hS : IsSimpleModule R S) (q : R →ₗ[R] M)
    (hi : Function.Injective (q.comp S.subtype)) :
    ∃ g : R →ₗ[R] R, (∀ s : S, g s = s) ∧ ker q ≤ ker g := by
  let e := LinearEquiv.ofInjective (q.comp S.subtype) hi
  let L : Ideal R := (range (q.comp S.subtype)).comap q
  let a : L →ₗ[R] range (q.comp S.subtype) := (q.domRestrict L).codRestrict _ fun x => x.property
  let b := e.symm.toLinearMap.comp a
  let f := S.subtype.comp b
  have hb (s : S) : b ⟨s, ⟨s, rfl⟩⟩ = s := e.symm_apply_apply s
  have hf : range f = S := by
    refine le_antisymm (fun _ ⟨x, hx⟩ => hx ▸ (b x).property) fun x hx => ?_
    exact ⟨⟨x, ⟨⟨x, hx⟩, rfl⟩⟩, congrArg Subtype.val (hb ⟨x, hx⟩)⟩
  obtain ⟨g, hg⟩ := hsi L f (hf.symm ▸ hS)
  refine ⟨g, fun s => (hg s ⟨s, rfl⟩).trans (congrArg Subtype.val (hb s)), ?_⟩
  intro x hx
  have hq : q x = 0 := hx
  have hxL : x ∈ L := show q x ∈ range (q.comp S.subtype) from hq.symm ▸ zero_mem _
  have ha : a ⟨x, hxL⟩ = 0 := Subtype.ext hq
  change g x = 0
  rw [hg x hxL]
  change ((e.symm (a ⟨x, hxL⟩) : S) : R) = 0
  rw [ha, map_zero]
  rfl

private def transition {D : Type*} [AddCommGroup D] [Module R D] (v : Module.End R D)
    (i j : ℕ) (_ : i ≤ j) : D →ₗ[R] D := v ^ (j - i)

private instance transition_system {D : Type*} [AddCommGroup D] [Module R D]
    (v : Module.End R D) : DirectedSystem (fun _ : ℕ => D) fun i j h => ⇑(transition v i j h) where
  map_self := by intro i x; simp [transition]
  map_map := by
    intro k j i hij hjk x
    change ((v ^ (k - j) * v ^ (j - i)) : Module.End R D) x = _
    rw [← pow_add]
    congr 2
    omega

private theorem forbidden_chain (hacc : P_88.left R) (hsi : P_107.left R)
    {D : Type u} [AddCommGroup D] [Module R D] (d : D)
    (hd : ∀ x : D, ∃ r : R, r • d = x)
    (v : Module.End R D) (hv : Function.Injective v) (hv' : ¬ Function.Surjective v)
    (S : Submodule R D) (hS : IsSimpleModule R S) (hess : IsEssential S)
    (hfix : ∀ s : S, v s = s) (j : ℕ → D →ₗ[R] R)
    (hJ : Function.Injective (Finsupp.lsum ℕ j)) : False := by
  classical
  let A := Finsupp.lsum ℕ j
  let B := Module.DirectLimit (fun _ : ℕ => D) (transition v)
  let t (i : ℕ) : D →ₗ[R] B := Module.DirectLimit.of R ℕ (fun _ : ℕ => D) (transition v) i
  have ht (i : ℕ) : Function.Injective (t i) := by
    intro x y he
    obtain ⟨k, _, hk⟩ := Module.DirectLimit.exists_eq_of_of_eq he
    have hinj (n : ℕ) : Function.Injective ((v ^ n : Module.End R D) : D → D) := by
      induction n with
      | zero => exact fun _ _ h => h
      | succ n ih =>
        rw [pow_succ]
        exact ih.comp hv
    exact hinj (k - i) hk
  let F : (ℕ →₀ D) →ₗ[R] B := Finsupp.lsum ℕ t
  let a := LinearEquiv.ofInjective A hJ
  let q : range A →ₗ[R] B := F.comp a.symm.toLinearMap
  let S₀ := range ((j 0).comp S.subtype)
  have hj (n : ℕ) : Function.Injective (j n) := by
    intro x y he
    exact Finsupp.single_injective (a := n) (hJ (by simpa using he))
  have hs₀ : IsSimpleModule R S₀ :=
    IsSimpleModule.congr (LinearEquiv.ofInjective ((j 0).comp S.subtype) ((hj 0).comp (show Function.Injective S.subtype from S.subtype_injective))).symm
  -- In the quotient by the relations, the first copy of the simple is still embedded.
  let L := (ker q).map (range A).subtype
  let p := L.mkQ
  have hq (n : ℕ) (x : D) : q ⟨j n x, ⟨Finsupp.single n x, by simp [A]⟩⟩ = t n x := by
    have he : a (Finsupp.single n x) = ⟨j n x, ⟨Finsupp.single n x, by simp [A]⟩⟩ := by
      apply Subtype.ext
      simp [a, A]
    simp [q, ← he, F]
  have hp : Function.Injective (p.comp S₀.subtype) := by
    rw [← ker_eq_bot]
    refine le_antisymm (fun s hs => ?_) bot_le
    obtain ⟨x, hx⟩ := s.property
    have hsL : (s : R) ∈ L := Submodule.Quotient.mk_eq_zero L |>.mp hs
    obtain ⟨y, hy, hy'⟩ := hsL
    have hyx : y = ⟨j 0 x, ⟨Finsupp.single 0 x, by simp [A]⟩⟩ :=
      Subtype.ext (hy'.trans hx.symm)
    have hz : t 0 x = 0 := (hq 0 x).symm.trans (hyx ▸ hy)
    have xx : (x : D) = 0 := ht 0 (hz.trans (map_zero _).symm)
    exact (Submodule.mem_bot R).2 (Subtype.ext (by simp only [← hx, comp_apply, Submodule.subtype_apply, xx, map_zero, Submodule.coe_zero]))
  obtain ⟨g, hg, hk⟩ := extend_along_simple hsi S₀ hs₀ p hp
  let H (n : ℕ) := g.comp (j n)
  have hrel (n : ℕ) (x : D) : H (n + 1) (v x) = H n x := by
    let x₀ : range A := ⟨j n x, ⟨Finsupp.single n x, by simp [A]⟩⟩
    let x₁ : range A := ⟨j (n + 1) (v x), ⟨Finsupp.single (n + 1) (v x), by simp [A]⟩⟩
    have h₁ : t (n + 1) (v x) = t n x := by
      simpa [t, transition] using
        (Module.DirectLimit.of_f (R := R) (f := transition v) (hij := Nat.le_succ n) (x := x))
    have hq0 : x₁ - x₀ ∈ ker q := by
      rw [mem_ker, map_sub, hq (n + 1), hq n, h₁, sub_self]
    have hL : (x₁ - x₀ : range A).val ∈ L := ⟨_, hq0, rfl⟩
    have hg0 : g (j (n + 1) (v x) - j n x) = 0 :=
      hk (Submodule.Quotient.mk_eq_zero L |>.mpr hL)
    exact sub_eq_zero.mp (by simpa [H, map_sub] using hg0)
  have hH (n : ℕ) (s : S) : H n s = j 0 s := by
    induction n with
    | zero => exact hg ⟨j 0 s, ⟨s, rfl⟩⟩
    | succ n ih => rw [← hfix s, hrel, ih, hfix]
  have hHi (n : ℕ) : Function.Injective (H n) := by
    rw [← ker_eq_bot]
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (hess _ hn)
    exact hx0 (hj 0 (by rw [← hH n ⟨x, hx.1⟩, show H n x = 0 from hx.2, map_zero]))
  have hprin (n : ℕ) : (range (H n)).IsPrincipal := by
    refine ⟨H n d, le_antisymm ?_ (Submodule.span_le.2 (by simp))⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := hd x
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let I (n : ℕ) : {I : Ideal R // I.IsPrincipal} := ⟨range (H n), hprin n⟩
  have hincr (n : ℕ) : I n < I (n + 1) := by
    change range (H n) < range (H (n + 1))
    refine lt_of_le_of_ne (fun _ ⟨x, hx⟩ => ⟨v x, (hrel n x).trans hx⟩) fun he => ?_
    apply hv'
    intro x
    have hx : H (n + 1) x ∈ range (H n) := he.symm ▸ mem_range_self _ _
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hHi (n + 1) ((hrel n y).trans hy)⟩
  let : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  exact not_strictMono_of_wellFoundedGT I (strictMono_nat_of_lt_succ hincr)

private theorem injective_lsum_of_essential {D : Type*} [AddCommGroup D] [Module R D]
    (S : Submodule R D) (hess : IsEssential S) (j : ℕ → D →ₗ[R] R)
    (hj : ∀ i, Function.Injective (j i))
    (hind : iSupIndep fun i => range ((j i).comp S.subtype)) :
    Function.Injective (Finsupp.lsum ℕ j) := by
  classical
  rw [← ker_eq_bot]
  by_contra hn
  have he := GoodearlPrimitive.isEssential_finsupp (ι := ℕ) hess
  obtain ⟨x, ⟨⟨y, rfl⟩, hz⟩, hx⟩ := (Submodule.ne_bot_iff _).1 (he _ hn)
  have hsum : ∑ i ∈ y.support, j i (y i) = 0 := by
    change Finsupp.lsum ℕ j (Finsupp.mapRange.linearMap S.subtype y) = 0 at hz
    rw [Finsupp.lsum_apply] at hz
    change (Finsupp.mapRange S.subtype (map_zero _) y).sum (fun i a => j i a) = 0 at hz
    rw [Finsupp.sum_mapRange_index] at hz
    · exact hz
    · simp
  apply hx
  have hy : y = 0 := by
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ y.support
    · have hzi := eq_zero_of_sum_eq_zero_of_iSupIndep hind
        (fun i _ => show j i (y i) ∈ range ((j i).comp S.subtype) from ⟨y i, rfl⟩) hsum hi
      exact Subtype.ext (hj i (hzi.trans (map_zero _).symm))
    · exact Finsupp.notMem_support_iff.mp hi
  rw [hy, map_zero]

private theorem forbidden_repeated_simples (hacc : P_88.left R) (hsi : P_107.left R)
    {P : Ideal R} (e : R) (he : e ∈ P) (r : R →ₗ[R] P)
    (hr : ∀ x : P, r x = x) (hgen : ∀ x : P, ∃ a : R, a • (⟨e, he⟩ : P) = x)
    (hP : TauCeti.IsIndecomposableModule R P) (S : ℕ → Ideal R)
    (hSP : ∀ n, S n ≤ P) (hS : ∀ n, IsSimpleModule R (S n))
    (hind : iSupIndep S) (iso : ∀ n, S 0 ≃ₗ[R] S n) : False := by
  classical
  let k₀ : S 0 →ₗ[R] P := Submodule.inclusion (hSP 0)
  let T := range k₀
  obtain ⟨K, hK⟩ := exists_maximal_disjoint T
  have hk₀ : Function.Injective k₀ := Submodule.inclusion_injective _
  let q := K.mkQ.comp r
  have hq : Function.Injective (q.comp (S 0).subtype) := by
    rw [← ker_eq_bot]
    refine le_antisymm (fun s hs => ?_) bot_le
    have hr' : r s = k₀ s := hr (k₀ s)
    have hmem : k₀ s ∈ K := (Submodule.Quotient.mk_eq_zero K).1 (by simpa [q, hr'] using hs)
    have hz : k₀ s = 0 := hK.1.le_bot ⟨mem_range_self _ _, hmem⟩
    exact (Submodule.mem_bot R).2 (hk₀ (hz.trans (map_zero _).symm))
  obtain ⟨g, hg, hgK⟩ := extend_along_simple hsi (S 0) (hS 0) q hq
  let f : P →ₗ[R] P := r.comp (g.comp P.subtype)
  have hf (s : S 0) : f (k₀ s) = k₀ s := by
    change r (g s) = k₀ s
    rw [hg s]
    exact hr (k₀ s)
  have hker : ker f = K := by
    have hle : K ≤ ker f := by
      intro x hx
      have hqx : (x : R) ∈ ker q := by
        change K.mkQ (r x) = 0
        rw [hr x]
        exact (Submodule.Quotient.mk_eq_zero K).2 hx
      change r (g x) = 0
      rw [show g x = 0 from hgK hqx, map_zero]
    refine le_antisymm (hK.2 ?_ hle) hle
    change Disjoint T (ker f)
    rw [disjoint_iff_inf_le]
    rintro _ ⟨⟨s, rfl⟩, hs⟩
    simpa [mem_ker, hf] using hs
  let D := range f
  let d₀ : S 0 →ₗ[R] D := k₀.codRestrict D fun s => ⟨k₀ s, hf s⟩
  let U := range d₀
  have hd₀ : Function.Injective d₀ := fun x y h => hk₀ (congrArg Subtype.val h)
  let f' := f.rangeRestrict
  have hess : IsEssential U := by
    intro N hN hn
    have hdis : Disjoint T (N.comap f') := by
      rw [disjoint_iff_inf_le]
      rintro _ ⟨⟨s, rfl⟩, hs⟩
      have heq : f' (k₀ s) = d₀ s := Subtype.ext (hf s)
      have hs' : d₀ s ∈ N := heq ▸ hs
      have hz : d₀ s = 0 := by
        have hm : d₀ s ∈ U ⊓ N := ⟨mem_range_self _ _, hs'⟩
        simpa [hn] using hm
      exact congrArg Subtype.val hz
    have hKN : K ≤ N.comap f' := fun x hx => by
      have hz : f' x = 0 := Subtype.ext (show x ∈ ker f from hker.symm ▸ hx)
      simp [Submodule.mem_comap, hz]
    have hNK := hK.2 hdis hKN
    apply hN
    refine le_bot_iff.mp fun y hy => ?_
    obtain ⟨x, rfl⟩ := f.surjective_rangeRestrict y
    exact Subtype.ext (show x ∈ ker f from hker.symm ▸ hNK hy)
  have hU : IsSimpleModule R U := by
    have := hS 0
    exact IsSimpleModule.congr (LinearEquiv.ofInjective d₀ hd₀).symm
  let v : Module.End R D := f'.comp D.subtype
  have hfix (s : U) : v s = s := by
    obtain ⟨x, hx⟩ := s.property
    rw [← hx]
    exact Subtype.ext (hf x)
  have injective_of_fixed_simple (j : D →ₗ[R] R)
      (hj : Function.Injective (j.comp U.subtype)) : Function.Injective j := by
    rw [← ker_eq_bot]
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (hess _ hn)
    have hh : (j.comp U.subtype) ⟨x, hx.1⟩ = (j.comp U.subtype) 0 := by
      rw [map_zero]
      exact hx.2
    exact hx0 (congrArg Subtype.val (hj hh))
  have hv : Function.Injective v := by
    have hi : Function.Injective ((P.subtype.comp D.subtype).comp v) := by
      apply injective_of_fixed_simple
      intro x y he'
      apply Subtype.ext
      apply Subtype.ext
      simpa [hfix] using he'
    exact fun x y h => hi (congrArg (fun z : D => (z.val : R)) h)
  have hv' : ¬ Function.Surjective v := by
    intro hv'
    let inv := (LinearEquiv.ofBijective v ⟨hv, hv'⟩).symm
    let re : P →ₗ[R] D := inv.toLinearMap.comp f'
    have hret (x : D) : re x = x := inv.apply_symm_apply x
    let p : Module.End R P := D.subtype.comp re
    have hp : IsIdempotentElem p := by
      apply LinearMap.ext
      intro x
      change ((re (re x : D) : D) : P) = re x
      rw [hret]
    rcases hP.eq_zero_or_eq_one_of_isIdempotentElem hp with h0 | h1
    · have hs : IsSimpleModule R (S 0) := hS 0
      have := IsSimpleModule.nontrivial R ↥(S 0)
      obtain ⟨s, hs0⟩ := exists_ne (0 : S 0)
      have heq := LinearMap.congr_fun h0 (d₀ s : D).val
      change ((re (d₀ s : D) : D) : P) = 0 at heq
      rw [hret] at heq
      exact hs0 (hk₀ (heq.trans (map_zero _).symm))
    · have hD : D = ⊤ := by
        refine eq_top_iff.mpr fun x _ => ?_
        have hx := LinearMap.congr_fun h1 x
        change ((re x : D) : P) = x at hx
        exact hx ▸ (re x).property
      obtain ⟨s, hs, hs0⟩ := Submodule.ne_bot_iff (S 1) |>.mp
        (isSimpleModule_iff_isAtom.mp (hS 1)).1
      have hsP : s ∈ P := hSP 1 hs
      have hsD : (⟨s, hsP⟩ : P) ∈ D := by rw [hD]; trivial
      let W : Submodule R D := Submodule.comap (P.subtype.comp D.subtype) (S 1)
      have hW : W ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨⟨⟨s, hsP⟩, hsD⟩, hs,
        fun h => hs0 (congrArg (fun z : D => (z.val : R)) h)⟩
      obtain ⟨y, ⟨⟨x, rfl⟩, hy⟩, hy0⟩ := (Submodule.ne_bot_iff _).1 (hess W hW)
      have hdis : Disjoint (S 0) (S 1) := hind.pairwiseDisjoint (by decide : 0 ≠ 1)
      have hz : (x : R) = 0 := hdis.le_bot ⟨x.property, hy⟩
      exact hy0 (by rw [show x = 0 from Subtype.ext hz, map_zero])
  choose G hG using fun n => extends_of_isSimpleModule hsi (hS 0)
    ((S n).subtype.comp (iso n).toLinearMap)
  let j (n : ℕ) : D →ₗ[R] R := (G n).comp (P.subtype.comp D.subtype)
  have hjs (n : ℕ) (s : S 0) : j n (d₀ s) = iso n s :=
    (hG n s s.property)
  have hj (n : ℕ) : Function.Injective (j n) := by
    apply injective_of_fixed_simple
    intro x y he'
    obtain ⟨s, hs⟩ := x.property
    obtain ⟨t, ht⟩ := y.property
    apply Subtype.ext
    change j n x.val = j n y.val at he'
    rw [← hs, ← ht, hjs, hjs] at he'
    rw [← hs, ← ht, (iso n).injective (Subtype.ext he')]
  have hjrange (n : ℕ) : range ((j n).comp U.subtype) = S n := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      change j n (d₀ x) ∈ S n
      rw [hjs]
      exact (iso n x).property
    · intro x hx
      obtain ⟨y, hy⟩ := (iso n).surjective ⟨x, hx⟩
      exact ⟨⟨d₀ y, mem_range_self _ _⟩, (hjs n y).trans (congrArg Subtype.val hy)⟩
  have hJ := injective_lsum_of_essential U hess j hj (by simpa only [hjrange] using hind)
  refine forbidden_chain hacc hsi (f' ⟨e, he⟩) ?_ v hv hv' U hU hess hfix j hJ
  intro x
  obtain ⟨y, rfl⟩ := f.surjective_rangeRestrict x
  obtain ⟨a, rfl⟩ := hgen y
  exact ⟨a, (map_smul _ _ _).symm⟩

private theorem finite_distinct_simple_classes (hacc : P_88.left R)
    (S : ℕ → Ideal R) (hS : ∀ i, IsSimpleModule R (S i))
    (hind : iSupIndep S)
    (hne : Pairwise fun i j => ¬ Nonempty (S i ≃ₗ[R] S j)) : False := by
  classical
  have simple (i : ℕ) : IsSimpleModule R (S i) := hS i
  have nx (i : ℕ) : ∃ x : S i, x ≠ 0 := by
    have := simple i
    have := IsSimpleModule.nontrivial R ↥(S i)
    exact exists_ne 0
  choose x hx using nx
  let C (n : ℕ) : Ideal R := (Finset.range n).sup S
  have hC (n : ℕ) : (C n).IsPrincipal := by
    let a : R := ∑ i ∈ Finset.range n, (x i : R)
    have hle (i : ℕ) (hi : i < n) : S i ≤ C n :=
      Finset.le_sup (f := S) (Finset.mem_range.mpr hi)
    have ha : a ∈ C n := Submodule.sum_mem _ fun i hi => hle i (Finset.mem_range.mp hi) (x i).property
    let A : Submodule R (C n) := Submodule.span R {⟨a, ha⟩}
    have hA : A = ⊤ := by
      by_contra hA
      have : Module.Finite R (C n) := Module.Finite.iff_fg.2
        (Submodule.fg_finset_sup _ _ fun i _ => fg_of_isSimpleModule _ (hS i))
      obtain ⟨K, hK, hAK⟩ := (eq_top_or_exists_le_coatom A).resolve_left hA
      have := (isSimpleModule_iff_isCoatom (R := R) (m := K)).2 hK
      let F (i : ℕ) (hi : i ∈ Finset.range n) : S i →ₗ[R] (C n ⧸ K) :=
        K.mkQ.comp (Submodule.inclusion (hle i (Finset.mem_range.mp hi)))
      have H : ∃ i : Finset.range n, F i i.property ≠ 0 := by
        by_contra! h
        have hzero : K.mkQ = 0 := by
          apply LinearMap.ext
          intro z
          change K.mkQ z = 0
          have hz := z.property
          change (z : R) ∈ (Finset.range n).sup S at hz
          rw [Finset.sup_eq_iSup] at hz
          have hle' : (⨆ i ∈ Finset.range n, S i) ≤ K.map (C n).subtype := by
            refine iSup₂_le fun i hi y hy => ?_
            let yy : C n := ⟨y, hle i (Finset.mem_range.mp hi) hy⟩
            have hyy : K.mkQ yy = 0 := LinearMap.congr_fun (h ⟨i, hi⟩) ⟨y, hy⟩
            exact ⟨yy, (Submodule.Quotient.mk_eq_zero K).1 hyy, rfl⟩
          obtain ⟨w, hw, hwz⟩ := hle' hz
          exact (Submodule.Quotient.mk_eq_zero K).2 (Subtype.ext hwz ▸ hw)
        apply hK.ne_top
        rw [← Submodule.ker_mkQ K, hzero, LinearMap.ker_zero]
      obtain ⟨i, hi⟩ := H
      have heq (j : Finset.range n) (hj : j ≠ i) : F j j.property = 0 := by
        by_contra hnj
        exact hne (fun he : (j : ℕ) = i => hj (Subtype.ext he))
          ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hnj)).trans
            (LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)).symm⟩
      have hsum : (∑ j : Finset.range n, F j j.property (x j)) = 0 := by
        have hrep : (∑ j : Finset.range n, Submodule.inclusion (hle j (Finset.mem_range.mp j.property)) (x j)) =
            (⟨a, ha⟩ : C n) := by
          apply Subtype.ext
          change (C n).subtype (∑ j : Finset.range n, _) = a
          rw [map_sum]
          exact Finset.sum_attach (Finset.range n) (fun j => (x j : R))
        rw [← show K.mkQ _ = (∑ j : Finset.range n, F j j.property (x j)) from map_sum _ _ _, hrep]
        exact (Submodule.Quotient.mk_eq_zero K).2 (hAK (Submodule.mem_span_singleton_self _))
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [heq j hj]; rfl) (by simp)] at hsum
      exact hx i ((LinearMap.injective_of_ne_zero hi) (hsum.trans (map_zero _).symm))
    refine ⟨a, le_antisymm ?_ (Submodule.span_le.2 (Set.singleton_subset_iff.2 ha))⟩
    intro z hz
    have hz' : (⟨z, hz⟩ : C n) ∈ A := by rw [hA]; trivial
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz'
    exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val hr⟩
  let I (n : ℕ) : {I : Ideal R // I.IsPrincipal} := ⟨C n, hC n⟩
  have hlt (n : ℕ) : I n < I (n + 1) := by
    change C n < C (n + 1)
    have hstep : C (n + 1) = S n ⊔ C n := by simp [C, Finset.range_add_one, Finset.sup_insert]
    rw [hstep]
    refine lt_of_le_of_ne le_sup_right fun he => ?_
    have hd : Disjoint (S n) (C n) := (hind n).mono_right <| Finset.sup_le fun i hi =>
      le_iSup_of_le i (le_iSup_of_le (ne_of_lt (Finset.mem_range.mp hi)) le_rfl)
    exact (isSimpleModule_iff_isAtom.mp (hS n)).1
      (le_bot_iff.mp fun y hy => hd.le_bot ⟨hy, he.symm ▸ ((le_sup_left : S n ≤ S n ⊔ C n) hy)⟩)
  let : WellFoundedGT {I : Ideal R // I.IsPrincipal} := hacc
  exact not_strictMono_of_wellFoundedGT I (strictMono_nat_of_lt_succ hlt)

private theorem repeated_simple_subfamily (hacc : P_88.left R)
    (S : ℕ → Ideal R) (hS : ∀ i, IsSimpleModule R (S i)) (hind : iSupIndep S) :
    ∃ σ : ℕ ↪ ℕ, ∀ n, Nonempty (S (σ 0) ≃ₗ[R] S (σ n)) := by
  classical
  let s : Setoid ℕ := {
    r := fun i j => Nonempty (S i ≃ₗ[R] S j)
    iseqv := ⟨fun i => ⟨LinearEquiv.refl R (S i)⟩,
      fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩ }
  let q : ℕ → Quotient s := Quotient.mk s
  have hf : Finite (Quotient s) := by
    by_contra h
    have : Infinite (Quotient s) := not_finite_iff_infinite.mp h
    let τ := Infinite.natEmbedding (Quotient s)
    let σ (n : ℕ) := (Quotient.exists_rep (τ n)).choose
    have hσ (n : ℕ) : q (σ n) = τ n := (Quotient.exists_rep (τ n)).choose_spec
    have hi : Function.Injective σ := fun a b he => τ.injective (by rw [← hσ a, he, hσ b])
    apply finite_distinct_simple_classes hacc (S ∘ σ) (fun n => hS _) (hind.comp hi)
    intro a b hab he
    exact hab (τ.injective (by rw [← hσ a, ← hσ b]; exact Quotient.sound he))
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber q
  let σ : ℕ ↪ q ⁻¹' {c} := (Set.infinite_coe_iff.mp hc).natEmbedding _
  refine ⟨σ.trans (Function.Embedding.subtype _), fun n => ?_⟩
  exact Quotient.exact ((σ 0).property.trans (σ n).property.symm)

private theorem fg_socle_of_primitive (hacc : P_88.left R) (hsi : P_107.left R)
    {e : R} (he : TauCeti.IsPrimitiveIdempotent e) :
    (TauCeti.socle R (Ideal.span {e} : Ideal R)).FG := by
  classical
  let P : Ideal R := Ideal.span {e}
  let U := TauCeti.socle R P
  obtain ⟨s, hsind, hsup, hsimp⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R U
  have hfin : s.Finite := by
    by_contra hi
    have hi' : s.Infinite := hi
    let f : ℕ ↪ s := hi'.natEmbedding _
    let a (n : ℕ) : Submodule R U := f n
    have ha : iSupIndep a := ((sSupIndep_iff s).mp hsind).comp f.injective
    let ι := P.subtype.comp U.subtype
    have hι : Function.Injective ι := P.subtype_injective.comp U.subtype_injective
    let S (n : ℕ) : Ideal R := (a n).map ι
    have hS (n : ℕ) : IsSimpleModule R (S n) := by
      have : IsSimpleModule R ↥(a n) := hsimp _ (f n).property
      change IsSimpleModule R ↥((a n).map ι)
      exact ((a n).equivMapOfInjective ι hι).isSimpleModule_iff.mp ‹_›
    have hSle (n : ℕ) : S n ≤ P := fun _ ⟨x, _, hh⟩ => hh ▸ (x.val : P).property
    have hind : iSupIndep S := LinearMap.iSupIndep_map _ hι ha
    obtain ⟨σ, hσ⟩ := repeated_simple_subfamily hacc S hS hind
    let r : R →ₗ[R] P := (LinearMap.mulRight R e).codRestrict P fun x =>
      Ideal.mem_span_singleton'.2 ⟨x, rfl⟩
    have hgen (x : P) : ∃ a : R, a • (⟨e, Ideal.subset_span (by simp)⟩ : P) = x := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 x.property
      exact ⟨a, Subtype.ext ha⟩
    have hr (x : P) : r x = x := by
      obtain ⟨a, rfl⟩ := hgen x
      apply Subtype.ext
      change (a * e) * e = a * e
      rw [mul_assoc, he.isIdempotentElem.eq]
    exact forbidden_repeated_simples hacc hsi e (Ideal.subset_span (by simp)) r hr hgen
      he.isIndecomposableModule (S ∘ σ) (fun _ => hSle _) (fun _ => hS _) (hind.comp σ.injective)
      (fun n => (hσ n).some)
  have : Module.Finite R U := by
    refine Module.finite_def.mpr ?_
    rw [← hsup, sSup_eq_iSup']
    have : Finite s := hfin
    exact Submodule.fg_iSup _ fun p => fg_of_isSimpleModule _ (hsimp p p.property)
  exact Module.Finite.iff_fg.mp this

theorem fg_socle (hacc : P_88.left R) (hsi : P_107.left R) : (Ring.socle R).FG := by
  classical
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one (T_117_of_left hacc)
  let P (e : R) : Ideal R := Ideal.span {e}
  let U (e : R) : Ideal R := (TauCeti.socle R (P e)).map (P e).subtype
  have hU (e : R) : U e ≤ Ring.socle R := map_socle_le (P e).subtype
  have hEq : l.toFinset.sup U = Ring.socle R := by
    refine le_antisymm (Finset.sup_le fun e _ => hU e) fun x hx => ?_
    have hx' : x = (l.map (fun e => x * e)).sum := by
      change x = (l.map (x • ·)).sum
      rw [← List.smul_sum, hsum, smul_eq_mul, mul_one]
    rw [hx']
    refine (l.toFinset.sup U).toAddSubmonoid.list_sum_mem ?_
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    let r : R →ₗ[R] P e := (LinearMap.mulRight R e).codRestrict _ fun a =>
      Ideal.mem_span_singleton'.2 ⟨a, rfl⟩
    have hxr : r x ∈ TauCeti.socle R (P e) := map_socle_le r (Submodule.mem_map_of_mem hx)
    exact (Finset.le_sup (f := U) (List.mem_toFinset.mpr he)) ⟨r x, hxr, rfl⟩
  rw [← hEq]
  exact Submodule.fg_finset_sup _ _ fun e he =>
    (fg_socle_of_primitive hacc hsi (hprim e (List.mem_toFinset.mp he))).map _

end DartLean.SimpleInjectiveACCP

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_102301 : P_88.left R ∧ P_107.left R → P_99.left R :=
  fun ⟨hacc, hsi⟩ => SimpleInjectiveACCP.fg_socle hacc hsi

theorem T_102301_right : P_88.right R ∧ P_107.right R → P_99.right R :=
  T_102301 (R := Rᵐᵒᵖ)

end DartLean
