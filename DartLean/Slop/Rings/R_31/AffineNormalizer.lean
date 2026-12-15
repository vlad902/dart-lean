module

public import DartLean.Slop.Rings.R_31.BergmanBumpGenerator
public import DartLean.Slop.Rings.R_31.Op
public import Mathlib.Data.List.Induction
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-! # Affine reflections normalizing Bergman's group

A reflection about a separating point cannot normalize Bergman's group. Compose it with
negation to obtain a translation. The cosine displacement and its translate agree at the
point, so separation makes the translation a period. The sine displacement then vanishes.
-/

namespace DartLean

open AnalyticTrans

/-- The forward half of spatial normalization, written without choosing an inverse. -/
def MapsBergman (h : ℝ → ℝ) : Prop :=
  ∀ f ∈ BergmanG, ∃ g ∈ BergmanG, ∀ x, h (f x) = g (h x)

theorem MapsBergman.comp {h k : ℝ → ℝ} (hh : MapsBergman h) (hk : MapsBergman k) :
    MapsBergman (h ∘ k) := by
  intro f hf
  obtain ⟨g, hg, he⟩ := hk f hf
  obtain ⟨u, hu, he'⟩ := hh g hg
  exact ⟨u, hu, fun x => by simp only [Function.comp_apply, he, he']⟩

theorem mapsBergman_neg : MapsBergman (fun x => -x) := by
  intro f hf
  exact ⟨_, negConj_mem_bergmanG hf, fun x => by simp⟩

theorem mapsBergman_of_mem {k : AnalyticTrans} (hk : k ∈ BergmanG) : MapsBergman k := by
  intro f hf
  exact ⟨_, mul_mem (mul_mem hk hf) (inv_mem hk), fun x => by simp⟩

theorem SeparatesAt.eq_of_apply_eq {p : ℝ} (hp : SeparatesAt p)
    {f g : AnalyticTrans} (hf : f ∈ BergmanG) (hg : g ∈ BergmanG) (h : f p = g p) :
    f = g := by
  by_contra hne
  exact hp f hf g hg hne h

theorem SeparatesAt.orbit {p : ℝ} (hp : SeparatesAt p) {k : AnalyticTrans}
    (hk : k ∈ BergmanG) : SeparatesAt (k p) := by
  intro f hf g hg hne he
  exact hne (mul_right_cancel (hp.eq_of_apply_eq (mul_mem hf hk) (mul_mem hg hk) he))

/-- Remove the constant term of the bump. -/
theorem exists_cos_mem_bergmanG :
    ∃ f ∈ BergmanG, ∀ x, f x = x + Real.cos (2 * Real.pi * x) / 7 := by
  refine ⟨_, mul_mem (shift_mem_bergmanG (-1 / 7)) bump_mem_bergmanG, fun x => ?_⟩
  simp only [mul_apply, shift_apply, bump_apply, bumpFun, Rat.cast_div, Rat.cast_neg,
    Rat.cast_one, Rat.cast_ofNat]
  ring

/-- Translate the cosine displacement by a quarter-period. -/
theorem exists_sin_mem_bergmanG :
    ∃ f ∈ BergmanG, ∀ x, f x = x + Real.sin (2 * Real.pi * x) / 7 := by
  obtain ⟨f, hf, he⟩ := exists_cos_mem_bergmanG
  have ht := shift_mem_bergmanG (1 / 4)
  refine ⟨_, mul_mem (mul_mem ht hf) (inv_mem ht), fun x => ?_⟩
  simp only [mul_apply, shift_inv, shift_apply, he, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [show 2 * Real.pi * (x + -(1 / 4)) = 2 * Real.pi * x - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]
  ring

theorem SeparatesAt.two_mul_ne_int {p : ℝ} (hp : SeparatesAt p) (n : ℤ) :
    2 * p ≠ n := by
  intro hn
  obtain ⟨f, hf, he⟩ := exists_sin_mem_bergmanG
  have hfix : f p = p := by
    rw [he, show 2 * Real.pi * p = n * Real.pi by rw [← hn]; ring, Real.sin_int_mul_pi]
    ring
  have hone := hp.eq_of_apply_eq hf BergmanG.one_mem hfix
  have h := he (1 / 4)
  rw [hone, one_apply, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two] at h
  norm_num at h

theorem not_separatesAt_of_mapsBergman_shift {p : ℝ} (ht : MapsBergman (shift (2 * p))) :
    ¬ SeparatesAt p := by
  intro hp
  obtain ⟨f, hf, he⟩ := exists_cos_mem_bergmanG
  obtain ⟨g, hg, hc⟩ := ht f hf
  have h := hc (-p)
  rw [shift_apply, shift_apply, show -p + 2 * p = p by ring, he, mul_neg, Real.cos_neg] at h
  have hfg := hp.eq_of_apply_eq hf hg (by rw [he, ← h]; ring)
  have heq := hc 0
  rw [← hfg, shift_apply, shift_apply, he, he, mul_zero, Real.cos_zero, zero_add, zero_add] at heq
  have hcos : Real.cos (2 * Real.pi * (2 * p)) = 1 := by linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
  exact hp.two_mul_ne_int n (mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    (hn.symm.trans (mul_comm _ _)))

/-- Every affine reflection mapping the group into itself fixes a nonseparating point. -/
theorem not_separatesAt_of_mapsBergman_reflection {a p : ℝ}
    (hh : MapsBergman (fun x => a - x)) (hfix : a - p = p) : ¬ SeparatesAt p := by
  apply not_separatesAt_of_mapsBergman_shift
  have he : ⇑(shift (2 * p)) = (fun x => a - x) ∘ (fun x => -x) := by
    funext x
    rw [shift_apply, Function.comp_apply]
    linarith
  rw [he]
  exact hh.comp mapsBergman_neg

/-- If a map is affine after left composition by a group element, then its square
is in the group. At a separating fixed point this forces an involution. -/
theorem SeparatesAt.involutive_of_affine_factor {p a : ℝ} (hp : SeparatesAt p)
    {h : ℝ → ℝ} (hh : MapsBergman h) (hfix : h p = p)
    {k : AnalyticTrans} (hk : k ∈ BergmanG) (ha : ∀ x, h x = k (a - x)) :
    Function.Involutive h := by
  obtain ⟨g, hg, he⟩ := hh k hk
  have hs (x : ℝ) : h (h x) = (g * k) x := by
    rw [ha x, he, ha, sub_sub_cancel, mul_apply]
  have hone := hp.eq_of_apply_eq (mul_mem hg hk) BergmanG.one_mem
    (by rw [← hs, hfix, hfix, one_apply])
  intro x
  rw [hs, hone, AnalyticTrans.one_apply]

/-- Conjugating a spatial normalizer into the affine group preserves the obstruction. -/
theorem not_separatesAt_of_conjugate_reflection {p a : ℝ} {h : ℝ → ℝ}
    (hh : MapsBergman h) (hfix : h p = p) {k : AnalyticTrans} (hk : k ∈ BergmanG)
    (ha : ∀ x, h (k x) = k (a - x)) : ¬ SeparatesAt p := by
  intro hp
  have he : ⇑(k⁻¹) ∘ h ∘ ⇑k = fun x => a - x := by
    funext x
    simp [ha]
  have hm := (mapsBergman_of_mem (inv_mem hk)).comp (hh.comp (mapsBergman_of_mem hk))
  rw [he] at hm
  refine not_separatesAt_of_mapsBergman_reflection hm ?_ (hp.orbit (inv_mem hk))
  apply k.injective
  rw [← ha, apply_inv_apply, hfix]

/-- A continuous map reversing the unit translation and sending each rational
translation to a translation must be an affine reflection. -/
theorem reflection_of_rat_shifts {h : ℝ → ℝ} (hc : Continuous h)
    (hu : ∀ x, h (x + 1) = h x - 1)
    (ht : ∀ q : ℚ, ∃ t : ℝ, ∀ x, h (x + q) = h x + t) :
    h = fun x => h 0 - x := by
  let d : ℚ →+ ℝ := {
    toFun q := h q - h 0
    map_zero' := by simp
    map_add' := by
      intro q r
      obtain ⟨t, he⟩ := ht r
      have h0 := he 0
      rw [zero_add] at h0
      rw [Rat.cast_add, he, h0]
      ring }
  have hd : d 1 = -1 := by
    change h ((1 : ℚ) : ℝ) - h 0 = -1
    simpa using sub_eq_iff_eq_add.mpr (show h (0 + 1) = -1 + h 0 by rw [hu]; ring)
  apply Rat.denseRange_cast.equalizer hc (continuous_const.sub continuous_id)
  funext q
  have he := map_ratCast_smul d ℚ ℝ q 1
  rw [smul_eq_mul, mul_one, Rat.cast_id, smul_eq_mul, hd] at he
  change h q - h 0 = (q : ℝ) * -1 at he
  change h q = h 0 - (q : ℝ)
  linarith

/-- If conjugating by a group element puts all rational translations back among
the translations, the conjugated map cannot fix a separating point. -/
theorem not_separatesAt_of_conjugate_rat_shifts {p : ℝ} {h : ℝ → ℝ}
    (hh : MapsBergman h) (hfix : h p = p) (hc : Continuous h)
    (hu : ∀ x, h (x + 1) = h x - 1) {k : AnalyticTrans} (hk : k ∈ BergmanG)
    (ht : ∀ q : ℚ, ∃ t : ℝ, ∀ x, h (k (x + q)) = k (k⁻¹ (h (k x)) + t)) :
    ¬ SeparatesAt p := by
  let u := ⇑(k⁻¹) ∘ h ∘ ⇑k
  have he : u = fun x => u 0 - x := by
    refine reflection_of_rat_shifts ((k⁻¹).continuous.comp (hc.comp k.continuous)) ?_ ?_
    · intro x
      simp only [u, Function.comp_apply, map_add_one, hu, map_sub_one]
    · intro q
      obtain ⟨t, hq⟩ := ht q
      exact ⟨t, fun x => by simp only [u, Function.comp_apply, hq, inv_apply_apply]⟩
  apply not_separatesAt_of_conjugate_reflection (a := u 0) hh hfix hk
  intro x
  rw [← show u x = u 0 - x from congrFun he x]
  simp [u]

namespace R_31

/-! ### Reflection of a free word

Use an arbitrary alphabet of signed letters. For the reflection `A x = a - x`,
`τ` sends a letter `f` to `A f⁻¹ A` and changes its sign. A word equal to its
reversed, transformed word has even length, and its first half conjugates the
corresponding reversing involution to `A`. Only the letters in the original word
need to belong to Bergman's group.
-/

variable {α : Type*} {a : ℝ} {e : α → AnalyticTrans} {τ : α → α}

private theorem reflected_prod (ht : ∀ i x, e (τ i) (a - e i x) = a - x)
    (w : List α) (x : ℝ) :
    (w.reverse.map (e ∘ τ)).prod (a - (w.map e).prod x) = a - x := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
      mul_apply, ht, ih]

private theorem conjugator_of_reflected_word (ht : ∀ i x, e (τ i) (a - e i x) = a - x)
    (hne : ∀ i, τ i ≠ i) (w : List α) (hw : ∀ i ∈ w, e i ∈ BergmanG)
    (hs : w.reverse.map τ = w) :
    ∃ k ∈ BergmanG, ∀ x, (w.map e).prod (a - k x) = k (a - x) := by
  induction w using List.bidirectionalRecOn with
  | H0 => exact ⟨1, BergmanG.one_mem, fun x => by simp⟩
  | H1 i => exact (hne i (by simpa using hs)).elim
  | Hn i w j ih =>
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.cons_append,
      List.nil_append, List.map_cons, List.map_append, List.map_nil, List.cons.injEq] at hs
    have hji : τ i = j := by
      have h := congrArg List.reverse hs.2
      simpa using (congrArg List.head? h)
    subst j
    obtain ⟨k, hk, he⟩ := ih (fun l hl => hw l (by simp [hl])) (List.append_cancel_right hs.2)
    refine ⟨_, mul_mem (hw i (by simp)) hk, fun x => ?_⟩
    simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
      List.prod_nil, mul_one, AnalyticTrans.mul_apply, ht, he]

/-- Reduction to uniqueness of the two indicated word representations. In the
enlarged Fourier alphabet this is the comparison of the reduced word for `h A`
with the reflected word for `A h⁻¹`. -/
theorem not_separatesAt_of_reflected_normal_form {p : ℝ} {h : ℝ → ℝ}
    (hh : MapsBergman h) (hfix : h p = p)
    (ht : ∀ i x, e (τ i) (a - e i x) = a - x) (hne : ∀ i, τ i ≠ i)
    (w : List α) (hw : ∀ i ∈ w, e i ∈ BergmanG)
    (ha : ∀ x, h x = (w.map e).prod (a - x))
    (hunique : ((w.reverse.map τ).map e).prod = (w.map e).prod → w.reverse.map τ = w) :
    ¬ SeparatesAt p := by
  intro hp
  have hm : (w.map e).prod ∈ BergmanG := by
    apply list_prod_mem
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact hw i hi
  have hinv := hp.involutive_of_affine_factor hh hfix hm ha
  have hs : w.reverse.map τ = w := by
    apply hunique
    rw [List.map_map]
    apply AnalyticTrans.ext
    intro x
    have he := reflected_prod ht w (a - h (a - x))
    rw [← ha, hinv, sub_sub_cancel, sub_sub_cancel, ha, sub_sub_cancel] at he
    exact he
  obtain ⟨k, hk, he⟩ := conjugator_of_reflected_word ht hne w hw hs
  exact not_separatesAt_of_conjugate_reflection hh hfix hk (fun x => (ha _).trans (he x)) hp

/-! ### Real Fourier letters and signed words -/

noncomputable section

/-- Zero constant coefficient, with arbitrary real coefficients in the positive
frequencies. This is stable under every real phase shift. -/
def CenteredFourier (f : AnalyticTrans) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → ℝ), ∀ x, f x = x +
    ∑ k : Fin n, (u k * Real.cos (2 * Real.pi * (k.succ : ℕ) * x) +
      v k * Real.sin (2 * Real.pi * (k.succ : ℕ) * x))

theorem CenteredFourier.shiftConj {f : AnalyticTrans} (hf : CenteredFourier f) (t : ℝ) :
    CenteredFourier (shift t * f * (shift t)⁻¹) := by
  obtain ⟨n, u, v, he⟩ := hf
  let d (k : Fin n) := 2 * Real.pi * (k.succ : ℕ) * t
  refine ⟨n, fun k => u k * Real.cos (d k) - v k * Real.sin (d k),
    fun k => u k * Real.sin (d k) + v k * Real.cos (d k), fun x => ?_⟩
  simp only [mul_apply, shift_inv, shift_apply, he, ← sub_eq_add_neg]
  rw [add_right_comm, sub_add_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_sub, Real.cos_sub, Real.sin_sub]
  dsimp [d]
  ring

theorem CenteredFourier.neg {f : AnalyticTrans} (hf : CenteredFourier f) :
    CenteredFourier (negConj f) := by
  obtain ⟨n, u, v, he⟩ := hf
  refine ⟨n, fun k => -u k, v, fun x => ?_⟩
  simp only [negConj_apply, he, mul_neg, Real.cos_neg, Real.sin_neg, neg_add, neg_neg,
    ← Finset.sum_neg_distrib, neg_mul]

/-- Index the alphabet by the transformations themselves, ignoring trailing zeros
and any other choices in a Fourier presentation. -/
def FourierLetter := {f : AnalyticTrans // CenteredFourier f ∧ f ≠ 1}

namespace FourierLetter

def eval (i : FourierLetter × Bool) : AnalyticTrans :=
  bif i.2 then i.1.val else i.1.val⁻¹

def reflect (a : ℝ) (i : FourierLetter) : FourierLetter :=
  ⟨shift a * negConj i.val * (shift a)⁻¹, i.property.1.neg.shiftConj a, by
    intro he
    apply i.property.2
    apply negConj_injective
    rw [negConj_one]
    exact mul_left_cancel (a := shift a) (by
      rw [mul_one, ← mul_inv_eq_one]
      exact he)⟩

theorem reflect_apply (a : ℝ) (i : FourierLetter) (x : ℝ) :
    (reflect a i).val x = a - i.val (a - x) := by
  simp only [reflect, mul_apply, shift_inv, shift_apply, negConj_apply]
  rw [show -(x + -a) = a - x by ring]
  ring

theorem reflect_involutive (a : ℝ) : Function.Involutive (reflect a) := by
  intro i
  apply Subtype.ext
  apply AnalyticTrans.ext
  intro x
  rw [reflect_apply, reflect_apply, sub_sub_cancel, sub_sub_cancel]

def twist (a : ℝ) (i : FourierLetter × Bool) : FourierLetter × Bool :=
  (reflect a i.1, !i.2)

theorem twist_ne (a : ℝ) (i : FourierLetter × Bool) : twist a i ≠ i := by
  intro he
  simpa [twist] using congrArg Prod.snd he

theorem eval_twist (a : ℝ) (i : FourierLetter × Bool) (x : ℝ) :
    eval (twist a i) (a - eval i x) = a - x := by
  rcases i with ⟨i, _ | _⟩
  · simp [eval, twist, reflect_apply]
  · apply (reflect a i).val.injective
    simp [eval, twist, reflect_apply]

theorem reduced_twist (a : ℝ) {w : List (FourierLetter × Bool)} (hw : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (w.reverse.map (twist a)) := by
  rw [FreeGroup.IsReduced, List.isChain_map, List.isChain_reverse]
  exact List.IsChain.imp (fun _ _ h e => congrArg Bool.not
    (h ((reflect_involutive a).injective e.symm)).symm) hw

/-- Analytic freeness input. Only exclusion of the identity is needed here. -/
def Free : Prop :=
  ∀ w : List (FourierLetter × Bool), FreeGroup.IsReduced w → (w.map eval).prod = 1 → w = []

theorem unique_word (hf : Free) {u v : List (FourierLetter × Bool)}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (he : (u.map eval).prod = (v.map eval).prod) : u = v := by
  classical
  have inj : Function.Injective (FreeGroup.lift (fun i : FourierLetter => i.val)) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply FreeGroup.toWord_eq_nil_iff.mp
    apply hf _ FreeGroup.isReduced_toWord
    change (FreeGroup.lift (fun i : FourierLetter => i.val)) (FreeGroup.mk g.toWord) = 1
    rwa [FreeGroup.mk_toWord]
  have h : FreeGroup.mk u = FreeGroup.mk v := inj he
  simpa only [hu.reduce_eq, hv.reduce_eq] using FreeGroup.reduce.sound h

/-! ### Collecting rational translations on the right -/

theorem split_generator {g : AnalyticTrans} (hg : g ∈ BergmanGen) :
    ∃ (q : ℚ) (f : AnalyticTrans), CenteredFourier f ∧ f ∈ BergmanG ∧ g = shift q * f := by
  have hm : g ∈ BergmanG := Subgroup.subset_closure hg
  obtain ⟨_, ⟨n, u, v, rfl⟩, he⟩ := hg
  refine ⟨u 0, (shift (u 0))⁻¹ * g, ?_, mul_mem (inv_mem (shift_mem_bergmanG _)) hm,
    (mul_inv_cancel_left _ _).symm⟩
  refine ⟨n, fun k => u k.succ, fun k => v k.succ, fun x => ?_⟩
  rw [mul_apply, shift_inv, shift_apply, he, fourierSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero,
    mul_one, add_zero]
  ring

private def Collected (g : AnalyticTrans) : Prop :=
  ∃ (w : List (FourierLetter × Bool)) (q : ℚ), (∀ i ∈ w, eval i ∈ BergmanG) ∧
    g = (w.map eval).prod * shift q

private theorem Collected.shift_right {g : AnalyticTrans} (hg : Collected g) (r : ℚ) :
    Collected (g * shift r) := by
  obtain ⟨w, q, hw, rfl⟩ := hg
  exact ⟨w, q + r, hw, by rw [mul_assoc, shift_mul_shift, Rat.cast_add]⟩

private theorem Collected.letter_right {g f : AnalyticTrans} (hg : Collected g)
    (hf : CenteredFourier f) (hm : f ∈ BergmanG) (b : Bool) :
    Collected (g * (bif b then f else f⁻¹)) := by
  by_cases he : f = 1
  · simpa [he] using hg
  obtain ⟨w, q, hw, rfl⟩ := hg
  let t := shift (q : ℝ)
  have ht : t ∈ BergmanG := shift_mem_bergmanG q
  let i : FourierLetter := ⟨t * f * t⁻¹, hf.shiftConj q, fun h => he
    (mul_left_cancel (a := t) (by rw [mul_one, ← mul_inv_eq_one]; exact h))⟩
  have hi : i.val ∈ BergmanG := mul_mem (mul_mem ht hm) (inv_mem ht)
  refine ⟨w ++ [(i, b)], q, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact hw _ hj
    · obtain rfl := List.mem_singleton.mp hj
      cases b
      · exact inv_mem hi
      · exact hi
  · cases b <;> simp [eval, i, t, mul_assoc]

private theorem collected_of_mem {g : AnalyticTrans} (hg : g ∈ BergmanG) :
    Collected g := by
  change g ∈ Subgroup.closure BergmanGen at hg
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨[], 0, by simp, by simp⟩
  | mul_right x _ y hy ih =>
    obtain ⟨q, f, hf, hm, rfl⟩ := split_generator hy
    rw [← mul_assoc]
    exact (ih.shift_right q).letter_right hf hm true
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨q, f, hf, hm, rfl⟩ := split_generator hy
    rw [mul_inv_rev, ← mul_assoc, shift_inv, ← Rat.cast_neg]
    exact (ih.letter_right hf hm false).shift_right (-q)

/-- The reduced word can be chosen entirely in the original group, even though
the alphabet used for comparison is larger. -/
theorem normal_form {g : AnalyticTrans} (hg : g ∈ BergmanG) :
    ∃ (w : List (FourierLetter × Bool)) (q : ℚ), FreeGroup.IsReduced w ∧
      (∀ i ∈ w, eval i ∈ BergmanG) ∧ g = (w.map eval).prod * shift q := by
  classical
  obtain ⟨w, q, hw, rfl⟩ := collected_of_mem hg
  refine ⟨FreeGroup.reduce w, q, FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem,
    fun i hi => hw i (FreeGroup.reduce.red.sublist.subset hi), ?_⟩
  congr 1
  exact congrArg (FreeGroup.lift (fun i : FourierLetter => i.val)) FreeGroup.reduce.self.symm

end FourierLetter

/-- Under freeness of the centered Fourier letters, a reversing normalizer
with an affine factor after left composition cannot fix a separating point. -/
theorem not_separatesAt_of_affine_factor (hf : FourierLetter.Free)
    {p a : ℝ} {h : ℝ → ℝ} (hh : MapsBergman h) (hfix : h p = p)
    {k : AnalyticTrans} (hk : k ∈ BergmanG) (ha : ∀ x, h x = k (a - x)) :
    ¬ SeparatesAt p := by
  obtain ⟨w, q, hr, hw, rfl⟩ := FourierLetter.normal_form hk
  refine not_separatesAt_of_reflected_normal_form hh hfix (FourierLetter.eval_twist (a + q))
    (FourierLetter.twist_ne _) w hw ?_
    (FourierLetter.unique_word hf (FourierLetter.reduced_twist _ hr) hr)
  intro x
  rw [ha, mul_apply, shift_apply, sub_add_eq_add_sub]

/-- It suffices that the images of rational translations under the normalizer
become translations in coordinates given by one element of Bergman's group. -/
theorem not_separatesAt_of_left_rat_shifts (hf : FourierLetter.Free)
    {p : ℝ} {h : ℝ → ℝ} (hh : MapsBergman h) (hfix : h p = p) (hc : Continuous h)
    (hu : ∀ x, h (x + 1) = h x - 1) {k : AnalyticTrans} (hk : k ∈ BergmanG)
    (ht : ∀ q : ℚ, ∃ t : ℝ, ∀ x, h (x + q) = k (k⁻¹ (h x) + t)) :
    ¬ SeparatesAt p := by
  let u := ⇑(k⁻¹) ∘ h
  have he : u = fun x => u 0 - x := by
    refine reflection_of_rat_shifts ((k⁻¹).continuous.comp hc) ?_ ?_
    · intro x
      simp only [u, Function.comp_apply, hu, map_sub_one]
    · intro q
      obtain ⟨t, hq⟩ := ht q
      exact ⟨t, fun x => by simp only [u, Function.comp_apply, hq, inv_apply_apply]⟩
  apply not_separatesAt_of_affine_factor hf hh hfix hk (a := u 0)
  intro x
  rw [← show u x = u 0 - x from congrFun he x]
  simp [u]

end

end R_31

end DartLean
