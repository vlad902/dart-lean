module

public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_97.Meta
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.Injectivity.OrthogonalShift
public import DartLean.Slop.QuasiFrobenius.CogeneratorIndecomposable
public import DartLean.Slop.Injectivity.LocalSimpleInjectiveSocle
public import DartLean.Slop.RingTheorems.T_374
public import DartLean.Slop.RingTheorems.T_80

@[expose] public section

universe u

namespace DartLean

/-! # `T_100906` — Abelian ∧ two-sided self-injective ∧ T-nilpotent radical ⟹ nilpotent radical

**Proof.**  Let `R` be Abelian (idempotents central), self-injective on both sides, with `J = J(R)`
left T-nilpotent.  Call an idempotent `f` *good at `n`* if `f J ^ n = 0`.

1. *Core* (`AbelianSITNil.core`, left self-injectivity only).  There is no sequence of pairwise
   orthogonal idempotents `f k` with `f k J ^ (k + 1) ≠ 0` for all `k`.  Pick `a k 0, …, a k k ∈ J`
   with `f k · a k 0 ⋯ a k k ≠ 0`.  For each `i`, Baer's criterion (`exists_mul_eq_of_orthogonal`)
   gives `m` with `f n m = f n · a n i` for all `n ≥ i` (and `0` for `n < i`); cutting `m` down by
   the central idempotent `g` with `∑ R f n ≤ₑ R g` (left CS) puts it in the left singular ideal,
   i.e. in `J` (Utumi, `exists_mem_jacobson_mul_eq`).  Left T-nilpotence of the resulting
   sequence `y 0, y 1, …` gives `y 0 ⋯ y n = 0`, but `f n · y 0 ⋯ y n = f n · a n 0 ⋯ a n n ≠ 0`.
2. *Good idempotents are dense* (`exists_good_le`).  If `e ≠ 0` had no good idempotent below it,
   either the corner `e R e = R e` has only trivial idempotents — then it is a local (Osofsky:
   `isLocalRing_of_injective_of_trivial_idempotents`), two-sided self-injective
   (`PIRegularSI.injective_corner`), left T-nilpotent (`MP_7_P_97`), hence left perfect ring, so it
   is QF by `T_374` (mirrored) and its radical `e J` is nilpotent, so `e` is good — or `e` splits
   as a sum of two nonzero orthogonal idempotents, neither with a good idempotent below.  Iterating
   the split yields an orthogonal sequence contradicting step 1.
3. *Gluing* (`isNilpotent_jacobson`).  Take a maximal orthogonal family `M` of good idempotents
   (Zorn).  Step 1 bounds their indices by one `N` (otherwise one extracts an orthogonal sequence
   with `f k J ^ (k + 1) ≠ 0`).  Let `J ^ N ≤ₑ R h`, `h` a central idempotent (left CS).  For
   `f ∈ M`, `R h f ∩ J ^ N = 0` because `f J ^ N = 0`, so `h f = 0`; if `h ≠ 0`, step 2 gives a good
   `f' ≤ h`, orthogonal to `M`, contradicting maximality.  Hence `h = 0` and `J ^ N = 0`.

The side of T-nilpotence is free: `T_100906_right` is the mirror, obtained by passing to `Rᵐᵒᵖ`.
Both sides of self-injectivity are used (in step 2 only; steps 1 and 3 use left self-injectivity).
Without "Abelian", or with one-sided self-injectivity, the statement is not known (it would touch
Faith's conjecture on perfect self-injective rings).

**Citation.**  Uncited as a whole; it is this project's proof.  Its ingredients are Utumi's `Z(_R R) = J(R)` for
left self-injective rings, Osofsky's "self-injective with trivial idempotents ⟹ local", and
`T_374` (`LOG_000374`, one-sided perfect ∧ two-sided self-injective ⟹ QF, Osofsky 1966).
-/

namespace AbelianSITNil

variable {R : Type u} [Ring R]

/-! ### Products of radical elements -/

/-- Products of `n` radical elements lie in `J ^ n`. -/
theorem ofFn_prod_mem_pow {S : Type*} [Ring S] : ∀ (n : ℕ) (g : Fin n → S),
    (∀ j, g j ∈ Ring.jacobson S) → (List.ofFn g).prod ∈ Ring.jacobson S ^ n
  | 0, g, _ => by simp [Submodule.pow_zero, Ideal.one_eq_top]
  | n + 1, g, hg => by
    rw [List.ofFn_succ, List.prod_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hg 0) (ofFn_prod_mem_pow n _ fun j => hg j.succ)

/-- If `c` kills every product of `n` radical elements, it kills `J ^ n`. -/
theorem mul_eq_zero_of_mem_pow : ∀ (n : ℕ) (c : R),
    (∀ g : Fin n → R, (∀ j, g j ∈ Ring.jacobson R) → c * (List.ofFn g).prod = 0) →
    ∀ x ∈ Ring.jacobson R ^ n, c * x = 0
  | 0, c, h, x, _ => by
    have h0 := h Fin.elim0 (fun j => j.elim0)
    simp only [List.ofFn_zero, List.prod_nil, mul_one] at h0
    simp [h0]
  | n + 1, c, h, x, hx => by
    rw [Ideal.IsTwoSided.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [← mul_assoc]
      refine mul_eq_zero_of_mem_pow n (c * a) (fun g hg => ?_) b hb
      have h1 := h (Fin.cons a g) (fun j => Fin.cases ha hg j)
      simpa [List.ofFn_succ, mul_assoc] using h1
    · rw [mul_add, hx, hy, add_zero]

variable (hab : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
include hab

omit hab in
/-- Products in a corner: the value of a corner product of length `m` is `e` times the product of
the values. -/
theorem val_ofFn_prod {e : R} (he : IsIdempotentElem e) : ∀ (m : ℕ) (q : Fin m → he.Corner),
    ((List.ofFn q).prod).val = e * (List.ofFn fun j => (q j).val).prod
  | 0, q => by simp
  | m + 1, q => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    change (q 0).val * ((List.ofFn fun i => q i.succ).prod).val = _
    rw [val_ofFn_prod he m, ← mul_assoc, ← mul_assoc, Corner.val_mul he, Corner.mul_val he]

/-- For a central idempotent `e`, `e * ∏ g` only depends on the values `e * g j`. -/
theorem mul_ofFn_prod_congr {e : R} (he : IsIdempotentElem e) :
    ∀ (n : ℕ) (g g' : Fin n → R), (∀ j, e * g j = e * g' j) →
    e * (List.ofFn g).prod = e * (List.ofFn g').prod
  | 0, g, g', _ => by simp
  | n + 1, g, g', h => by
    have key : ∀ x l : R, e * (x * l) = e * x * (e * l) := fun x l => by
      calc e * (x * l) = e * e * x * l := by rw [he.eq, mul_assoc]
        _ = e * (e * x) * l := by rw [mul_assoc e e x]
        _ = e * (x * e) * l := by rw [hab e he x]
        _ = e * x * (e * l) := by noncomm_ring
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, key, key, h 0,
      mul_ofFn_prod_congr he n _ _ fun j => h j.succ]

/-! ### Good idempotents -/

omit hab in
/-- `f` is *good at `n`*: `f J ^ n = 0`. -/
def GoodAt (n : ℕ) (f : R) : Prop := ∀ x ∈ Ring.jacobson R ^ n, f * x = 0

omit hab in
theorem GoodAt.mono {m n : ℕ} (hmn : m ≤ n) {f : R} (h : GoodAt m f) : GoodAt n f :=
  fun x hx => h x (Ideal.pow_le_pow_right hmn hx)

/-- A nilpotent corner radical makes the (central) idempotent good. -/
theorem goodAt_of_corner {e : R} (he : IsIdempotentElem e) (n : ℕ)
    (hn : Ring.jacobson he.Corner ^ n = ⊥) : GoodAt n e := by
  refine mul_eq_zero_of_mem_pow n e fun g hg => ?_
  have hmem : ∀ j, e * g j ∈ Subsemigroup.corner e := fun j =>
    (Subsemigroup.mem_corner_iff he).mpr ⟨by rw [← mul_assoc, he.eq], by
      rw [mul_assoc, ← hab e he (g j), ← mul_assoc, he.eq]⟩
  let g' : Fin n → he.Corner := fun j => ⟨e * g j, hmem j⟩
  have hg'J : ∀ j, g' j ∈ Ring.jacobson he.Corner := fun j =>
    (mem_corner_jacobson_iff he).mpr (Ideal.mul_mem_left _ _ (hg j))
  have h0 := ofFn_prod_mem_pow n g' hg'J
  rw [hn, Ideal.mem_bot] at h0
  have h1 := congrArg Subtype.val h0
  rw [val_ofFn_prod he] at h1
  rw [mul_ofFn_prod_congr hab he n g (fun j => (g' j).val) fun j => by
    change e * g j = e * (e * g j)
    rw [← mul_assoc, he.eq]]
  exact h1

/-! ### Cutting a Baer solution down into the radical -/

/-- Over a left self-injective Abelian ring, prescribed radical values `c i ∈ f i J` on pairwise
orthogonal idempotents `f i` are realised by one element of `J`. -/
theorem exists_mem_jacobson_mul_eq (hinj : Module.Injective R R) {f c : ℕ → R}
    (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hc : ∀ i, f i * c i = c i) (hcJ : ∀ i, c i ∈ Ring.jacobson R) :
    ∃ y ∈ Ring.jacobson R, ∀ i, f i * y = c i := by
  classical
  obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal (Module.Baer.of_injective hinj) horth hc
  obtain ⟨D, ⟨D', hDD'⟩, hND⟩ := isCSRing_of_injective hinj (Ideal.span (Set.range f))
  obtain ⟨g, hg, hgD⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hDD'
  have hfg : ∀ i, f i * g = f i := fun i =>
    (hgD _).mp (hND.le (Ideal.subset_span ⟨i, rfl⟩))
  refine ⟨g * m, ?_, fun i => by rw [← mul_assoc, hfg, hm]⟩
  refine mem_jacobson_of_isEssential_leftAnnihilator hinj
    (isEssential_of_forall_exists_mul fun x hx => ?_)
  by_cases hx1 : x * (1 - g) = 0
  · have hxg : x * g = x := by
      rw [mul_sub, mul_one, sub_eq_zero] at hx1
      exact hx1.symm
    have hxD : x ∈ D := (hgD x).mpr hxg
    obtain ⟨r, hr0, hrN⟩ := exists_smul_mem_of_isEssentialIn hND hxD hx
    rw [smul_eq_mul] at hr0 hrN
    set z := r * x with hz
    have hzg : z * g = z := by rw [hz, mul_assoc, hxg]
    obtain ⟨b, hb⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hrN
    set w : R := ∑ i ∈ b.support, c i with hw
    have hwJ : w ∈ Ring.jacobson R := Ideal.sum_mem _ fun i _ => hcJ i
    have hfw : ∀ i ∈ b.support, f i * w = f i * m := fun i hi => by
      rw [hw, Finset.mul_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji => by
        rw [← hc j, ← mul_assoc, horth i j hji.symm, zero_mul], hc i, hm i]
    have hzw : z * m = z * w := by
      rw [← hb, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_eq_mul, mul_assoc, mul_assoc, hfw i hi]
    have hz0 : z ≠ 0 := hr0
    obtain ⟨s, hs0, hsw⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr (isEssential_leftAnnihilator_of_mem_jacobson hinj hwJ))
      (Submodule.mem_top) hz0
    rw [smul_eq_mul] at hs0 hsw
    refine ⟨s * r, by rwa [mul_assoc], ?_⟩
    rintro _ rfl
    have hsw' : s * z * w = 0 := hsw w rfl
    calc s * r * x * (g * m) = s * (z * g) * m := by rw [hz]; noncomm_ring
      _ = s * z * w := by rw [hzg, mul_assoc, hzw, ← mul_assoc]
      _ = 0 := hsw'
  · refine ⟨1 - g, ?_, ?_⟩
    · rwa [hab _ hg.one_sub]
    · rintro _ rfl
      rw [hab _ hg.one_sub x, mul_assoc, ← mul_assoc (1 - g), sub_mul, one_mul, hg.eq, sub_self,
        zero_mul, mul_zero]

/-! ### Step 1: no orthogonal sequence with growing corners -/

/-- **Core lemma.**  In a left self-injective Abelian ring with left T-nilpotent radical there is
no sequence of pairwise orthogonal idempotents `f k` with `f k J ^ (k + 1) ≠ 0`. -/
theorem core (hinj : Module.Injective R R) (htn : P_97.left R) {f : ℕ → R}
    (hf : ∀ i, IsIdempotentElem (f i)) (horth : ∀ i j, i ≠ j → f i * f j = 0)
    (hbad : ∀ k, ¬ GoodAt (k + 1) (f k)) : False := by
  classical
  have hex : ∀ k, ∃ a : Fin (k + 1) → R, (∀ j, a j ∈ Ring.jacobson R) ∧
      f k * (List.ofFn a).prod ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    exact hbad k (mul_eq_zero_of_mem_pow (k + 1) (f k) hcon)
  choose a haJ ha0 using hex
  let c : ℕ → ℕ → R := fun i n => if h : i < n + 1 then f n * a n ⟨i, h⟩ else 0
  have hy : ∀ i, ∃ y ∈ Ring.jacobson R, ∀ n, f n * y = c i n := fun i =>
    exists_mem_jacobson_mul_eq hab hinj horth (c := c i)
      (fun n => by
        simp only [c]
        split_ifs
        · rw [← mul_assoc, (hf n).eq]
        · rw [mul_zero])
      (fun n => by
        simp only [c]
        split_ifs
        · exact Ideal.mul_mem_left _ _ (haJ n _)
        · exact zero_mem _)
  choose y hyJ hyc using hy
  have htn' : ∀ g : ℕ → R, (∀ i, g i ∈ Ring.jacobson R) →
      ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => g i)).prod = 0 := htn
  obtain ⟨n, hn⟩ := htn' y hyJ
  apply ha0 n
  rw [← mul_ofFn_prod_congr hab (hf n) (n + 1) (fun j : Fin (n + 1) => y j) (a n) fun j => by
    have hj : (j : ℕ) < n + 1 := j.isLt
    rw [hyc]
    simp only [c, hj, ↓reduceDIte], hn, mul_zero]

/-! ### Step 2: good idempotents are dense -/

omit hab in
/-- No nonzero idempotent below `e` is good. -/
def NoGoodBelow (e : R) : Prop :=
  ∀ f : R, IsIdempotentElem f → f ≠ 0 → f * e = f → ∀ n, ¬ GoodAt n f

/-- An idempotent with no good idempotent below it splits. -/
theorem exists_split (hinjL : Module.Injective R R) (hinjR : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ)
    (htn : P_97.left R) {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (hng : NoGoodBelow e) :
    ∃ a : R, IsIdempotentElem a ∧ a ≠ 0 ∧ a ≠ e ∧ a * e = a := by
  by_contra hcon
  push Not at hcon
  have hcen : e ∈ Set.center R := Semigroup.mem_center_iff.mpr fun g => (hab e he g).symm
  have htriv : ∀ q : he.Corner, IsIdempotentElem q → q = 0 ∨ q = 1 := by
    intro q hq
    have hq' : IsIdempotentElem q.val := congrArg Subtype.val hq
    by_cases h0 : q.val = 0
    · exact Or.inl (Subtype.ext h0)
    · by_cases h1 : q.val = e
      · exact Or.inr (Subtype.ext h1)
      · exact absurd (Corner.val_mul he q) (hcon q.val hq' h0 h1)
  have : Nontrivial he.Corner := ⟨⟨1, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
  have hSL : Module.Injective he.Corner he.Corner := PIRegularSI.injective_corner he hcen hinjL
  have hloc : IsLocalRing he.Corner := isLocalRing_of_injective_of_trivial_idempotents hSL htriv
  have hss : IsSemisimpleRing (he.Corner ⧸ Ring.jacobson he.Corner) :=
    isSemisimpleRing_quotient_of_sum_local (l := [1])
      (by simp [LocalSimpleInjectiveSocle.isLocalIdempotent_one]) (by simp)
  have h82 : P_82.left he.Corner := ⟨inferInstance, MP_7_P_97 he htn⟩
  have hcen' : MulOpposite.op e ∈ Set.center Rᵐᵒᵖ := Semigroup.mem_center_iff.mpr fun g => by
    apply MulOpposite.unop_injective
    simp [hab e he g.unop]
  have hSR : P_80.right he.Corner :=
    P_80.well_defined (RingRelationMeta.cornerOp he).symm
      (PIRegularSI.injective_corner (RingRelationMeta.idemOp he) hcen' hinjR)
  have hQF : P_19 he.Corner :=
    (SymmetricRingProperty.symmetric_iff' he.Corner P_19).mpr
      (T_374 (R := he.Cornerᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op he.Corner).mp h82, hSR,
        RingProperty.right_op_of_left he.Corner hSL⟩)
  have hart : IsArtinianRing he.Corner := (T_80.mp hQF).1.1
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := he.Corner)
  rw [Submodule.zero_eq_bot] at hn
  exact hng e he he0 he.eq n (goodAt_of_corner hab he n hn)

/-- **Step 2.**  Below every nonzero idempotent there is a nonzero good idempotent. -/
theorem exists_good_le (hinjL : Module.Injective R R) (hinjR : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ)
    (htn : P_97.left R) {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * e = f ∧ ∃ n, GoodAt n f := by
  by_contra hcon
  have hng : NoGoodBelow e := fun f hf hf0 hfe n hn => hcon ⟨f, hf, hf0, hfe, n, hn⟩
  let T := {b : R // IsIdempotentElem b ∧ b ≠ 0 ∧ NoGoodBelow b}
  have hstep : ∀ t : T, ∃ p : R × T, IsIdempotentElem p.1 ∧ p.1 ≠ 0 ∧ p.1 * t.val = p.1 ∧
      p.2.val * t.val = p.2.val ∧ p.1 * p.2.val = 0 := by
    rintro ⟨b, hb, hb0, hbng⟩
    obtain ⟨a, ha, ha0, hab', hae⟩ := exists_split hab hinjL hinjR htn hb hb0 hbng
    have hba : b * a = a := by rw [hab a ha b] at hae; exact hae
    have hb' : IsIdempotentElem (b - a) := by
      change (b - a) * (b - a) = b - a
      rw [sub_mul, mul_sub, mul_sub, hb.eq, ha.eq, hae, hba]; abel
    have hb'b : (b - a) * b = b - a := by rw [sub_mul, hb.eq, hae]
    have hb'0 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab')
    have hb'ng : NoGoodBelow (b - a) := fun f hf hf0 hfe =>
      hbng f hf hf0 (by rw [← hfe, mul_assoc, hb'b])
    refine ⟨(a, ⟨b - a, hb', hb'0, hb'ng⟩), ha, ha0, hae, hb'b, ?_⟩
    change a * (b - a) = 0
    rw [mul_sub, hae, ha.eq, sub_self]
  choose step hstep using hstep
  let s : ℕ → T := fun n => Nat.rec ⟨e, he, he0, hng⟩ (fun _ t => (step t).2) n
  have hs_succ : ∀ k, s (k + 1) = (step (s k)).2 := fun k => rfl
  let a : ℕ → R := fun k => (step (s k)).1
  have ha : ∀ k, IsIdempotentElem (a k) := fun k => (hstep (s k)).1
  have hle : ∀ k j, k ≤ j → (s j).val * (s k).val = (s j).val := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact (s k).property.1.eq
    | succ j _ ih =>
      have h1 : (s (j + 1)).val * (s j).val = (s (j + 1)).val := by
        rw [hs_succ]; exact (hstep (s j)).2.2.2.1
      rw [← h1, mul_assoc, ih]
  have horth' : ∀ k j, k < j → a j * a k = 0 := by
    intro k j hkj
    have h1 : a j * (s (k + 1)).val = a j := by
      have := (hstep (s j)).2.2.1
      change a j * (s j).val = a j at this
      rw [← this, mul_assoc, hle (k + 1) j hkj]
    have h2 : a k * (s (k + 1)).val = 0 := by rw [hs_succ]; exact (hstep (s k)).2.2.2.2
    rw [← h1, mul_assoc, hab _ (s (k + 1)).property.1, h2, mul_zero]
  refine core hab hinjL htn (f := a) ha (fun i j hij => ?_) (fun k => ?_)
  · rcases lt_or_gt_of_ne hij with h | h
    · rw [hab _ (ha i)]; exact horth' i j h
    · exact horth' j i h
  · exact (s k).property.2.2 (a k) (ha k) (hstep (s k)).2.1 (hstep (s k)).2.2.1 (k + 1)

/-! ### Step 3: gluing -/

/-- **Abelian ∧ two-sided self-injective ∧ left T-nilpotent radical ⟹ nilpotent radical.** -/
theorem isNilpotent_jacobson (hinjL : Module.Injective R R) (hinjR : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ)
    (htn : P_97.left R) : IsNilpotent (Ring.jacobson R) := by
  classical
  let 𝒮 : Set (Set R) := {M | (∀ f ∈ M, IsIdempotentElem f ∧ f ≠ 0 ∧ ∃ n, GoodAt n f) ∧
    M.Pairwise fun a b => a * b = 0}
  obtain ⟨M, hM⟩ : ∃ M, Maximal (· ∈ 𝒮) M := by
    refine zorn_subset 𝒮 fun c hc hchain => ⟨⋃₀ c, ⟨fun f hf => ?_, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht, hft⟩ := Set.mem_sUnion.mp hf
      exact (hc ht).1 f hft
    · rintro x hx y hy hxy
      obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t', ht', hyt'⟩ := Set.mem_sUnion.mp hy
      rcases hchain.total ht ht' with h | h
      · exact (hc ht').2 (h hxt) hyt' hxy
      · exact (hc ht).2 hxt (h hyt') hxy
  have hbound : ∃ N, ∀ f ∈ M, GoodAt N f := by
    by_contra hcon
    push Not at hcon
    choose F hFM hFbad using hcon
    choose! ind hind using fun f (hf : f ∈ M) => (hM.1.1 f hf).2.2
    have hlt : ∀ N, N < ind (F N) := fun N => by
      by_contra h
      push Not at h
      exact hFbad N ((hind _ (hFM N)).mono h)
    let n : ℕ → ℕ := fun k => Nat.rec 1 (fun _ m => ind (F m)) k
    have hn_succ : ∀ k, n (k + 1) = ind (F (n k)) := fun k => rfl
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
      rw [hn_succ]; exact hlt _
    have hn_ge : ∀ k, k + 1 ≤ n k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn_mono (Nat.lt_succ_self k)))
    have hne : ∀ j k, j < k → F (n j) ≠ F (n k) := by
      intro j k hjk heq
      have h1 : GoodAt (n (j + 1)) (F (n j)) := by rw [hn_succ]; exact hind _ (hFM _)
      have h2 : GoodAt (n k) (F (n j)) := h1.mono (hn_mono.monotone (Nat.succ_le_of_lt hjk))
      exact hFbad (n k) (heq ▸ h2)
    refine core hab hinjL htn (f := fun k => F (n k)) (fun k => (hM.1.1 _ (hFM _)).1)
      (fun i j hij => ?_) (fun k h => hFbad (n k) (h.mono (hn_ge k)))
    rcases lt_or_gt_of_ne hij with h | h
    · exact hM.1.2 (hFM _) (hFM _) (hne _ _ h)
    · exact hM.1.2 (hFM _) (hFM _) (hne _ _ h).symm
  obtain ⟨N, hN⟩ := hbound
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot]
  obtain ⟨D, ⟨D', hDD'⟩, hKD⟩ := isCSRing_of_injective hinjL (Ring.jacobson R ^ N)
  obtain ⟨h, hh, hhD⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hDD'
  by_cases hh0 : h = 0
  · rw [eq_bot_iff]
    intro x hx
    have := (hhD x).mp (hKD.le hx)
    rw [hh0, mul_zero] at this
    exact (Ideal.mem_bot).mpr this.symm
  exfalso
  have horth : ∀ f ∈ M, h * f = 0 := by
    intro f hf
    by_contra hx
    have hfi := (hM.1.1 f hf).1
    have hxD : h * f ∈ D := (hhD _).mpr (by rw [mul_assoc, ← hab h hh f, ← mul_assoc, hh.eq])
    obtain ⟨r, hr0, hrK⟩ := exists_smul_mem_of_isEssentialIn hKD hxD hx
    rw [smul_eq_mul] at hr0 hrK
    apply hr0
    calc r * (h * f) = r * (h * f) * f := by rw [mul_assoc r, mul_assoc h, hfi.eq]
      _ = f * (r * (h * f)) := (hab f hfi _).symm
      _ = 0 := hN f hf _ hrK
  obtain ⟨f', hf', hf'0, hf'h, hgood⟩ := exists_good_le hab hinjL hinjR htn hh hh0
  have hf'b : ∀ b ∈ M, f' * b = 0 := fun b hb => by
    rw [← hf'h, mul_assoc, horth b hb, mul_zero]
  have hf'M : f' ∉ M := fun hm => hf'0 (by rw [← hf'b f' hm, hf'.eq])
  have hins : insert f' M ∈ 𝒮 := by
    refine ⟨fun f hf => ?_, ?_⟩
    · rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact ⟨hf', hf'0, hgood⟩
      · exact hM.1.1 f hf
    · refine Set.pairwise_insert.mpr ⟨hM.1.2, fun b hb _ => ⟨hf'b b hb, ?_⟩⟩
      rw [hab b (hM.1.1 b hb).1 f']
      exact hf'b b hb
  exact hf'M (hM.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _))

end AbelianSITNil

variable {R : Type u} [Ring R]

/-- **T_100906** (matching `T_100906/LOG.yaml`, side codes `0:40 ∧ 2:80 ∧ 3:80 ∧ 2:97 ⟹ 0:21`):
*Abelian ∧ self-injective on both sides ∧ left T-nilpotent radical ⟹ nilpotent radical.* -/
@[dart_ring_theorem]
theorem T_100906 : P_40 R ∧ P_80.left R ∧ P_80.right R ∧ P_97.left R → P_21 R := by
  rintro ⟨h40, hL, hR, htn⟩
  exact AbelianSITNil.isNilpotent_jacobson h40 hL hR htn

/-- **T_100906, mirror** (side codes `0:40 ∧ 2:80 ∧ 3:80 ∧ 3:97 ⟹ 0:21`), by passing to `Rᵐᵒᵖ`. -/
theorem T_100906_right : P_40 R ∧ P_80.left R ∧ P_80.right R ∧ P_97.right R → P_21 R := by
  rintro ⟨h40, hL, hR, htn⟩
  refine (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_100906 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_40).mp h40, hR,
      RingProperty.right_op_of_left R hL, htn⟩)

end DartLean
