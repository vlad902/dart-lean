module

public import DartLean.Slop.Rings.R_133.Def
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Aesop.BuiltinRules

@[expose] public section

namespace DartLean

universe u

/-! # `R_133`: universal property, the canonical representation, and faithfulness

`R_133 prm = K₀[M]` for the polycyclic monoid `M` on `X`.  This file provides

* `R_133.lift`: the universal property — a pair of families `a, b : X → A` in a `K`-algebra with
  `b x * a x = 1` and `b x * a y = 0` (`x ≠ y`) induces `R_133 prm →ₐ[K] A`;
* `R_133.S`: the Cuntz–Krieger system of the one-vertex graph with edge set `X` inside `R_133`;
* `R_133.rep`: the canonical representation on the free `K`-module on words (`x` prepends `x`,
  `x*` deletes a leading `x`), and **`R_133.rep_injective`** — it is faithful (the `p q*` basis
  theorem, via `CohnPath.span_basisFam_eq_top` and the linear independence of the monomials);
* `R_133.rep_commute_app`: every element "commutes with appending a word starting with a fresh
  letter" (only finitely many letters occur in an element).
-/

namespace R_133

open CohnPath

variable (prm : R_133.Param.{u})

noncomputable instance instAlgebra : Algebra prm.K (R_133 prm) :=
  inferInstanceAs (Algebra prm.K (MonoidAlgebra prm.K (Mon prm) ⧸ I prm))

/-- The quotient map `K[M] → K₀[M]`. -/
noncomputable def proj : MonoidAlgebra prm.K (Mon prm) →ₐ[prm.K] R_133 prm :=
  Ideal.Quotient.mkₐ prm.K (I prm)

theorem proj_surjective : Function.Surjective (proj prm) :=
  Ideal.Quotient.mkₐ_surjective prm.K (I prm)

/-- The image of a monoid element. -/
noncomputable def ofM (m : Mon prm) : R_133 prm := proj prm (MonoidAlgebra.single m 1)

theorem ofM_mul (m n : Mon prm) : ofM prm (m * n) = ofM prm m * ofM prm n := by
  rw [ofM, ofM, ofM, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

theorem ofM_one : ofM prm 1 = 1 := by
  rw [ofM, ← MonoidAlgebra.one_def, map_one]

theorem ofM_zeroElt : ofM prm (zeroElt prm) = 0 := by
  rw [ofM, proj, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The letter `x` in `R_133`. -/
noncomputable def gE (x : prm.X) : R_133 prm := ofM prm (mk prm (gen prm x))

/-- The letter `x*` in `R_133`. -/
noncomputable def gS (x : prm.X) : R_133 prm := ofM prm (mk prm (genStar prm x))

theorem gS_mul_gE_self (x : prm.X) : gS prm x * gE prm x = 1 := by
  rw [gS, gE, ← ofM_mul, ← mk_mul, ← ofM_one prm, ← mk_one prm]
  congr 1
  exact (Con.eq _).mpr (ConGen.Rel.of _ _ (Rel.same x))

theorem gS_mul_gE_of_ne {x y : prm.X} (h : x ≠ y) : gS prm x * gE prm y = 0 := by
  rw [gS, gE, ← ofM_mul, ← mk_mul, ← ofM_zeroElt prm, zeroElt]
  congr 1
  exact (Con.eq _).mpr (ConGen.Rel.of _ _ (Rel.diff x y h))

/-! ### The universal property -/

section Lift

variable {prm} {A : Type*} [Ring A] (a b : prm.X → A)

/-- The word map `W → A`. -/
noncomputable def wHom : W prm →*₀ A :=
  WithZero.lift' (FreeMonoid.lift (Sum.elim a b))

theorem wHom_gen (x : prm.X) : wHom a b (gen prm x) = a x := by
  simp [wHom, gen]

theorem wHom_genStar (x : prm.X) : wHom a b (genStar prm x) = b x := by
  simp [wHom, genStar]

variable (hsame : ∀ x, b x * a x = 1) (hdiff : ∀ x y, x ≠ y → b x * a y = 0)

include hsame hdiff in
theorem conGen_le_ker : conGen (Rel prm) ≤ Con.ker (wHom a b).toMonoidHom := by
  rw [Con.conGen_le]
  rintro v w (⟨x⟩ | ⟨x, y, hxy⟩)
  · refine (Con.ker_rel _).mpr ?_
    simpa [wHom, gen, genStar] using hsame x
  · refine (Con.ker_rel _).mpr ?_
    simpa [wHom, gen, genStar] using hdiff x y hxy

variable [Algebra prm.K A]

/-- The induced monoid map `M → A`. -/
noncomputable def monHom : Mon prm →* A :=
  (conGen (Rel prm)).lift (wHom a b).toMonoidHom (conGen_le_ker a b hsame hdiff)

omit [Algebra prm.K A] in
theorem monHom_mk (w : W prm) : monHom a b hsame hdiff (mk prm w) = wHom a b w := rfl

/-- **The universal property of `R_133`.** -/
noncomputable def lift : R_133 prm →ₐ[prm.K] A :=
  Ideal.Quotient.liftₐ (I prm) (MonoidAlgebra.lift prm.K A (Mon prm) (monHom a b hsame hdiff))
    (by
      intro z hz
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [map_mul, zeroBasis, MonoidAlgebra.lift_single, zeroElt, monHom_mk]
      simp)

theorem lift_ofM (m : Mon prm) :
    lift a b hsame hdiff (ofM prm m) = monHom a b hsame hdiff m := by
  change (MonoidAlgebra.lift prm.K A (Mon prm) (monHom a b hsame hdiff))
    (MonoidAlgebra.single m 1) = _
  simp

theorem lift_gE (x : prm.X) : lift a b hsame hdiff (gE prm x) = a x := by
  rw [gE, lift_ofM, monHom_mk, wHom_gen]

theorem lift_gS (x : prm.X) : lift a b hsame hdiff (gS prm x) = b x := by
  rw [gS, lift_ofM, monHom_mk, wHom_genStar]

end Lift

/-! ### Generation -/

/-- The one-vertex source/range map. -/
abbrev sr : prm.X → Unit := fun _ => ()

theorem ofM_mem_adjoin (s : Set (R_133 prm)) (hE : ∀ x, gE prm x ∈ s) (hS : ∀ x, gS prm x ∈ s)
    (m : Mon prm) : ofM prm m ∈ Algebra.adjoin prm.K s := by
  obtain ⟨w, rfl⟩ := mk_surjective prm m
  induction w using WithZero.recZeroCoe with
  | zero =>
      rw [show mk prm 0 = zeroElt prm from rfl, ofM_zeroElt]
      exact Subalgebra.zero_mem _
  | coe w =>
      induction w using FreeMonoid.inductionOn' with
      | one => rw [WithZero.coe_one, mk_one, ofM_one]; exact Subalgebra.one_mem _
      | of_mul g w ih =>
          rw [WithZero.coe_mul, mk_mul, ofM_mul]
          refine Subalgebra.mul_mem _ ?_ ih
          rcases g with x | x
          · exact Algebra.subset_adjoin (hE x)
          · exact Algebra.subset_adjoin (hS x)

theorem adjoin_eq_top (s : Set (R_133 prm)) (hE : ∀ x, gE prm x ∈ s) (hS : ∀ x, gS prm x ∈ s) :
    Algebra.adjoin prm.K s = ⊤ := by
  refine eq_top_iff.mpr fun r _ => ?_
  obtain ⟨z, rfl⟩ := proj_surjective prm r
  induction z using MonoidAlgebra.induction_on with
  | of m => exact ofM_mem_adjoin prm s hE hS m
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ (hf trivial) (hg trivial)
  | smul c f hf => rw [map_smul]; exact Subalgebra.smul_mem _ (hf trivial) c

/-! ### The Cuntz–Krieger system and the canonical representation -/

/-- The Cuntz–Krieger system of the one-vertex graph with edge set `X`, inside `R_133`. -/
noncomputable def S : CKSys (R_133 prm) (sr prm) (sr prm) where
  pv _ := 1
  pe := gE prm
  ps := gS prm
  v_same _ := one_mul 1
  v_diff v w h := absurd (Subsingleton.elim v w) h
  e1_src _ := one_mul _
  e1_rng _ := mul_one _
  e2_rng _ := one_mul _
  e2_src _ := mul_one _
  ck1_same x := gS_mul_gE_self prm x
  ck1_diff _ _ h := gS_mul_gE_of_ne prm h

theorem adjoin_S_eq_top :
    Algebra.adjoin prm.K (Set.range (S prm).pv ∪ Set.range (S prm).pe ∪ Set.range (S prm).ps)
      = ⊤ :=
  adjoin_eq_top prm _ (fun x => Or.inl (Or.inr ⟨x, rfl⟩)) (fun x => Or.inr ⟨x, rfl⟩)

open scoped Classical in
/-- The endomorphism ring of the free `K`-module on words. -/
abbrev End_ : Type u := Module.End prm.K (PMod prm.K Unit prm.X)

open scoped Classical in
theorem stdV_unit : stdV prm.K (Edg := prm.X) () = 1 := by
  refine end_ext fun x c => ?_
  obtain ⟨w, m⟩ := x
  rw [stdV_single]
  simp

open scoped Classical in
theorem std_same (x : prm.X) :
    stdS prm.K (sr prm) (sr prm) x * stdE prm.K (sr prm) (sr prm) x = 1 := by
  have h := (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).ck1_same x
  rwa [stdCK_ps, stdCK_pe, stdCK_pv, stdV_unit] at h

open scoped Classical in
theorem std_diff (x y : prm.X) (h : x ≠ y) :
    stdS prm.K (sr prm) (sr prm) x * stdE prm.K (sr prm) (sr prm) y = 0 := by
  have h' := (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).ck1_diff x y h
  rwa [stdCK_ps, stdCK_pe] at h'

open scoped Classical in
/-- **The canonical representation** of `R_133` on the free `K`-module on words. -/
noncomputable def rep : R_133 prm →ₐ[prm.K] End_ prm :=
  lift (stdE prm.K (sr prm) (sr prm)) (stdS prm.K (sr prm) (sr prm)) (std_same prm)
    (std_diff prm)

open scoped Classical in
theorem rep_gE (x : prm.X) : rep prm (gE prm x) = stdE prm.K (sr prm) (sr prm) x :=
  lift_gE _ _ _ _ x

open scoped Classical in
theorem rep_gS (x : prm.X) : rep prm (gS prm x) = stdS prm.K (sr prm) (sr prm) x :=
  lift_gS _ _ _ _ x

/-! ### Faithfulness -/

open scoped Classical in
theorem rep_pv (v : Unit) : rep prm ((S prm).pv v) = stdV prm.K v := by
  change rep prm 1 = _
  rw [map_one, stdV_unit]

open scoped Classical in
theorem rep_comp_basisFam :
    ⇑((rep prm).toLinearMap) ∘ (S prm).basisFam =
      CKSys.basisFam (stdCK : CKSys (End_ prm) (sr prm) (sr prm)) :=
  ckHom_comp_basisFam (S prm) (rep prm) (rep_pv prm) (rep_gE prm) (rep_gS prm)

open scoped Classical in
private theorem eval_sum' (z : Option (PairIdx (sr prm) (sr prm)) →₀ prm.K)
    (x y : Unit × List prm.X)
    (hz : (Finsupp.linearCombination prm.K
      (CKSys.basisFam (stdCK : CKSys (End_ prm) (sr prm) (sr prm))) z)
        (Finsupp.single x (1 : prm.K)) = 0) :
    (z.sum fun i a => a *
      ((stdCK : CKSys (End_ prm) (sr prm) (sr prm)).basisFam i
        (Finsupp.single x (1 : prm.K))) y) = 0 := by
  let ev : End_ prm →ₗ[prm.K] prm.K :=
    (FunLike.evalLinearMap prm.K (PMod prm.K Unit prm.X) y).comp (LinearMap.applyₗ (Finsupp.single x (1 : prm.K)))
  have h := Finsupp.apply_linearCombination prm.K ev
    (CKSys.basisFam (stdCK : CKSys (End_ prm) (sr prm) (sr prm))) z
  have hev : ∀ T : End_ prm, ev T = T (Finsupp.single x (1 : prm.K)) y := fun _ => rfl
  rw [hev, hz] at h
  rw [Finsupp.linearCombination_apply] at h
  simpa [hev, smul_eq_mul] using h.symm

open scoped Classical in
/-- Linear independence of the monomials `p q*` (without the redundant `1`) in the canonical
representation of the one-vertex graph. -/
theorem std_eq_zero (z : Option (PairIdx (sr prm) (sr prm)) →₀ prm.K) (hnone : z none = 0)
    (hz : Finsupp.linearCombination prm.K
      (CKSys.basisFam (stdCK : CKSys (End_ prm) (sr prm) (sr prm))) z = 0) :
    z = 0 := by
  by_contra hz0
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.2 hz0
  have hnone' : none ∉ z.support := by simp [Finsupp.mem_support_iff, hnone]
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image z.support
    (fun i => Option.elim i 0 (fun x => x.k.length)) ⟨i₁, hi₁⟩
  cases i₀ with
  | none => exact hnone' hi₀
  | some x₀ =>
      have h := eval_sum' prm z (x₀.u, x₀.k) (x₀.v, x₀.l) (by rw [hz]; rfl)
      rw [Finsupp.sum_eq_single (some x₀) ?_ ?_] at h
      · rw [stdCK_basisFam_some_single, ite_eq_left ⟨rfl, List.prefix_rfl⟩] at h
        rw [List.drop_length, List.append_nil, Finsupp.single_eq_same, mul_one] at h
        exact (Finsupp.mem_support_iff.1 hi₀) h
      · intro b hb hbne
        cases b with
        | none => exact absurd (Finsupp.mem_support_iff.2 hb) hnone'
        | some x =>
            rw [stdCK_basisFam_some_single]
            by_cases hc : x₀.u = x.u ∧ x.k <+: x₀.k
            · have hlen : x₀.k.length ≤ x.k.length :=
                hmin (some x) (Finsupp.mem_support_iff.2 hb)
              have hkk : x.k = x₀.k := hc.2.sublist.eq_of_length_le hlen
              have hxne : (x.v, x.l) ≠ (x₀.v, x₀.l) := by
                rintro hcc
                exact hbne (congrArg some (PairIdx.ext (congrArg Prod.fst hcc)
                  (congrArg Prod.snd hcc) hc.1.symm hkk))
              have hval : (if x₀.u = x.u ∧ x.k <+: x₀.k then
                  Finsupp.single (x.v, x.l ++ x₀.k.drop x.k.length) (1 : prm.K) else 0) =
                  Finsupp.single (x.v, x.l) 1 := by
                rw [ite_eq_left hc, hkk, List.drop_length, List.append_nil]
              rw [hval, Finsupp.single_apply, ite_eq_right (Ne.symm hxne), mul_zero]
            · rw [ite_eq_right hc]; simp
      · intro _; simp

/-- The trivial pair of paths `(ε, ε)`, whose monomial is `1`. -/
def idx₁ : PairIdx (sr prm) (sr prm) := ⟨(), [], (), [], trivial, trivial, rfl⟩

/-- Moving the coefficient of the redundant `1` onto the monomial `ε ε* = 1`. -/
theorem linearCombination_shift {M : Type*} [AddCommGroup M] [Module prm.K M]
    (f : Option (PairIdx (sr prm) (sr prm)) → M) (hf : f none = f (some (idx₁ prm)))
    (c : Option (PairIdx (sr prm) (sr prm)) →₀ prm.K) :
    Finsupp.linearCombination prm.K f (c.erase none + Finsupp.single (some (idx₁ prm)) (c none))
      = Finsupp.linearCombination prm.K f c := by
  conv_rhs => rw [← Finsupp.erase_add_single none c]
  rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hf]

open scoped Classical in
/-- **The canonical representation of `R_133` is faithful** (the `p q*` basis theorem). -/
theorem rep_injective : Function.Injective (rep prm) := by
  have key : ∀ a : R_133 prm, rep prm a = 0 → a = 0 := by
    intro a ha
    have hmem : a ∈ Submodule.span prm.K (Set.range (S prm).basisFam) := by
      rw [(S prm).span_basisFam_eq_top (adjoin_S_eq_top prm)]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    have hc' : Finsupp.linearCombination prm.K (S prm).basisFam c = a := by
      rw [Finsupp.linearCombination_apply]; exact hc
    set c' := c.erase none + Finsupp.single (some (idx₁ prm)) (c none) with hc'def
    have hS1 : (S prm).basisFam none = (S prm).basisFam (some (idx₁ prm)) := by
      change (1 : R_133 prm) = (1 : R_133 prm) * 1
      rw [mul_one]
    have hstd1 : (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).basisFam none =
        (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).basisFam (some (idx₁ prm)) := by
      change (1 : End_ prm) = stdV prm.K () * stdV prm.K ()
      rw [stdV_unit, mul_one]
    have ha' : Finsupp.linearCombination prm.K (S prm).basisFam c' = a := by
      rw [hc'def, linearCombination_shift prm _ hS1, hc']
    have h0 : Finsupp.linearCombination prm.K
        (CKSys.basisFam (stdCK : CKSys (End_ prm) (sr prm) (sr prm))) c' = 0 := by
      rw [← rep_comp_basisFam prm, ← Finsupp.apply_linearCombination prm.K (rep prm).toLinearMap,
        ha']
      exact ha
    have hn : c' none = 0 := by simp [hc'def]
    rw [← ha', std_eq_zero prm c' hn h0, map_zero]
  exact fun a b hab => sub_eq_zero.1 (key (a - b) (by rw [map_sub, hab, sub_self]))

/-! ### Appending a word on the right, and fresh letters -/

open scoped Classical in
/-- Right concatenation with the word `s`, on the free module on words. -/
noncomputable def app (s : List prm.X) : End_ prm :=
  Finsupp.lmapDomain prm.K prm.K (fun p : Unit × List prm.X => (p.1, p.2 ++ s))

open scoped Classical in
theorem app_single (s : List prm.X) (p : Unit × List prm.X) (c : prm.K) :
    app prm s (Finsupp.single p c) = Finsupp.single (p.1, p.2 ++ s) c := by
  simp [app, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

open scoped Classical in
/-- Every element of `R_133` involves only finitely many letters: it commutes with appending any
word that starts with a letter outside a finite set. -/
theorem rep_commute_app (a : R_133 prm) : ∃ F : Finset prm.X, ∀ y ∉ F, ∀ w : List prm.X,
    rep prm a * app prm (y :: w) = app prm (y :: w) * rep prm a := by
  have ha : a ∈ Algebra.adjoin prm.K (Set.range (gE prm) ∪ Set.range (gS prm)) := by
    rw [adjoin_eq_top prm _ (fun x => Or.inl ⟨x, rfl⟩) (fun x => Or.inr ⟨x, rfl⟩)]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
      rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · refine ⟨∅, fun y _ w => ?_⟩
        rw [rep_gE]
        refine end_ext fun p c => ?_
        obtain ⟨u, m⟩ := p
        simp [mul_apply_eq_comp, app_single]
      · refine ⟨{x}, fun y hy w => ?_⟩
        have hyx : y ≠ x := fun h => hy (by simp [h])
        rw [rep_gS]
        refine end_ext fun p c => ?_
        obtain ⟨u, m⟩ := p
        cases m with
        | nil => simp [mul_apply_eq_comp, app_single, hyx]
        | cons f m =>
            by_cases hf : f = x
            · simp [mul_apply_eq_comp, app_single, hf]
            · simp [mul_apply_eq_comp, app_single, hf]
  | algebraMap r =>
      refine ⟨∅, fun y _ w => ?_⟩
      rw [AlgHom.commutes]
      exact Algebra.commutes r _
  | add a b _ _ iha ihb =>
      obtain ⟨F₁, h₁⟩ := iha
      obtain ⟨F₂, h₂⟩ := ihb
      refine ⟨F₁ ∪ F₂, fun y hy w => ?_⟩
      rw [Finset.mem_union, not_or] at hy
      rw [map_add, add_mul, mul_add, h₁ y hy.1 w, h₂ y hy.2 w]
  | mul a b _ _ iha ihb =>
      obtain ⟨F₁, h₁⟩ := iha
      obtain ⟨F₂, h₂⟩ := ihb
      refine ⟨F₁ ∪ F₂, fun y hy w => ?_⟩
      rw [Finset.mem_union, not_or] at hy
      rw [map_mul, mul_assoc, h₂ y hy.2 w, ← mul_assoc, h₁ y hy.1 w, mul_assoc]

/-! ### Paths -/

theorem isPath (v : Unit) (l : List prm.X) : IsPath (sr prm) (sr prm) v l := by
  induction l generalizing v with
  | nil => trivial
  | cons e l ih => exact ⟨rfl, ih _⟩

open scoped Classical in
theorem rep_pth (l : List prm.X) :
    rep prm ((S prm).pth () l) = (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).pth () l :=
  ckHom_pth (S prm) (rep prm) (rep_pv prm) (rep_gE prm) () l

open scoped Classical in
theorem rep_pths (l : List prm.X) :
    rep prm ((S prm).pths () l) = (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).pths () l :=
  ckHom_pths (S prm) (rep prm) (rep_pv prm) (rep_gS prm) () l

theorem eq_of_prefix_append {nl q w : List prm.X} {y : prm.X} (hy : y ∉ nl)
    (hq : q.length ≤ nl.length) (h : nl <+: q ++ y :: w) : q = nl := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.mp ht with ⟨a', rfl, _⟩ | ⟨c', rfl, hc⟩
  · have : a'.length = 0 := by simp only [List.length_append] at hq; omega
    simp [List.length_eq_zero_iff.mp this]
  · cases c' with
    | nil => simp
    | cons c0 c' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        exact absurd (by simp [← hc.1]) hy

open scoped Classical in
/-- The ghost path `nl*` applied to `v · (y w)`, where `nl` is a longest word of `v` and `y` does
not occur in `nl`: only the `nl`-coefficient of `v` survives. -/
theorem pths_app_eq (v : PMod prm.K Unit prm.X) (nl w : List prm.X) (y : prm.X) (hy : y ∉ nl)
    (hlen : ∀ p ∈ v.support, p.2.length ≤ nl.length) :
    (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).pths () nl (app prm (y :: w) v)
      = Finsupp.single ((), y :: w) (v ((), nl)) := by
  have hsingle : ∀ p ∈ v.support,
      (stdCK : CKSys (End_ prm) (sr prm) (sr prm)).pths () nl
        (app prm (y :: w) (Finsupp.single p (v p)))
      = if p = ((), nl) then Finsupp.single ((), y :: w) (v p) else 0 := by
    intro p hp
    obtain ⟨u, q⟩ := p
    rw [app_single, stdCK_pths_single (isPath prm () nl)]
    by_cases hpre : nl <+: q ++ y :: w
    · have hq := eq_of_prefix_append prm hy (hlen _ hp) hpre
      subst hq
      simp
    · have hne : ¬ ((u, q) = ((), nl)) := by
        rintro h
        simp only [Prod.mk.injEq] at h
        exact hpre (h.2 ▸ List.prefix_append _ _)
      rw [ite_eq_right (fun h => hpre h.2), ite_eq_right hne]
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum_congr (g2 := fun p a =>
    if p = ((), nl) then Finsupp.single ((), y :: w) a else 0) hsingle, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, Finsupp.single_zero]

/-! ### The reduction to a scalar -/

open scoped Classical in
/-- **Every nonzero element of `R_133` can be multiplied, on both sides, to a nonzero scalar.**
With `v = a · m` (applied to the empty word) nonzero and `nl` a longest word occurring in `v`,
choose a letter `y` fresh for `a` and for `nl`; then `y* nl* a m y = v(nl)`. -/
theorem exists_mul_mul_eq_algebraMap {a : R_133 prm} (ha : a ≠ 0) :
    ∃ c : prm.K, c ≠ 0 ∧ ∃ l r : R_133 prm, l * a * r = algebraMap prm.K (R_133 prm) c := by
  have hrep : rep prm a ≠ 0 := fun h => ha (rep_injective prm (by rw [h, map_zero]))
  obtain ⟨⟨u, m⟩, hm⟩ : ∃ p : Unit × List prm.X, rep prm a (Finsupp.single p 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hrep (end_ext fun p c => ?_)
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hcon p, smul_zero,
      LinearMap.zero_apply]
  set v := rep prm a (Finsupp.single ((), m) 1) with hv
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image v.support (fun p => p.2.length)
    (Finsupp.support_nonempty_iff.mpr hm)
  obtain ⟨un, nl⟩ := n
  obtain ⟨F, hF⟩ := rep_commute_app prm a
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (F ∪ nl.toFinset)
  rw [Finset.mem_union, not_or, List.mem_toFinset] at hy
  refine ⟨v ((), nl), Finsupp.mem_support_iff.mp hn, gS prm y * (S prm).pths () nl,
    (S prm).pth () m * gE prm y, rep_injective prm ?_⟩
  rw [AlgHom.commutes]
  refine end_ext fun p d => ?_
  obtain ⟨w₀, w⟩ := p
  have h1 : rep prm ((S prm).pth () m * gE prm y) (Finsupp.single (w₀, w) d)
      = app prm (y :: w) (d • Finsupp.single ((), m) 1) := by
    rw [map_mul, rep_pth, rep_gE, mul_apply_eq_comp, stdE_single, ite_eq_left rfl,
      stdCK_pth_single (isPath prm () m), ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul, mul_one,
      app_single]
  have h2 : rep prm a (app prm (y :: w) (d • Finsupp.single ((), m) 1)) =
      d • app prm (y :: w) v := by
    rw [← mul_apply_eq_comp, hF y hy.1 w, mul_apply_eq_comp, map_smul, map_smul]
  have h3 := pths_app_eq prm v nl w y hy.2 (fun p hp => hnmax p hp)
  rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1,
    mul_apply_eq_comp, h2, rep_pths, rep_gS, map_smul, map_smul, h3, stdS_single_cons,
    ite_eq_left ⟨rfl, rfl⟩]
  simp [Algebra.algebraMap_eq_smul_one, Finsupp.smul_single, mul_comm]

end R_133

end DartLean
