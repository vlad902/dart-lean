module

public import DartLean.Slop.Rings.R_31.AffineNormalizer

@[expose] public section

/-! # Bounded subgroups in the Fourier normal form

A subgroup with bounded word length is conjugate into the translations.
A longest word forces the first letter of every nonempty word. Conjugating
by that letter shortens all nonempty words, and preserves pure shifts.
-/

namespace DartLean.R_31.FourierLetter

open AnalyticTrans FreeGroup

noncomputable section

private abbrev Letter := FourierLetter × Bool
private abbrev value (w : List Letter) := (w.map eval).prod

private def phase (t : ℝ) (i : FourierLetter) : FourierLetter :=
  ⟨shift t * i.val * (shift t)⁻¹, i.property.1.shiftConj t, fun he =>
    i.property.2 (mul_left_cancel (a := shift t) (by rw [mul_one, ← mul_inv_eq_one]; exact he))⟩

private def turn (t : ℝ) (i : Letter) : Letter := (phase t i.1, i.2)

private theorem eval_turn (t : ℝ) (i : Letter) :
    eval (turn t i) = shift t * eval i * (shift t)⁻¹ := by
  rcases i with ⟨i, _ | _⟩ <;> simp [eval, turn, phase, mul_assoc]

private theorem reduced_turn (t : ℝ) {w : List Letter} (hw : IsReduced w) :
    IsReduced (w.map (turn t)) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  apply List.IsChain.imp _ hw
  intro i j h e
  apply h
  apply Subtype.ext
  exact mul_left_cancel (mul_right_cancel (congrArg Subtype.val
    (show phase t i.1 = phase t j.1 from e)))

private theorem value_turn (t : ℝ) (w : List Letter) :
    value (w.map (turn t)) = shift t * value w * (shift t)⁻¹ := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    simp only [value, List.map_cons, List.prod_cons, eval_turn] at ih ⊢
    rw [ih]
    group

/-- A translation would be fixed by all phase changes, so its first letter
would itself be a translation. Negation would invert that positive letter. -/
theorem empty_of_shift (hf : Free) {w : List (FourierLetter × Bool)} (hw : IsReduced w)
    {t : ℝ} (he : (w.map eval).prod = shift t) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w =>
    have h (s : ℝ) : phase s i.1 = i.1 := by
      have hh := unique_word hf (reduced_turn s hw) hw (by
        change value ((i :: w).map (turn s)) = value (i :: w)
        rw [value_turn, show value (i :: w) = shift t from he, shift_inv,
          shift_mul_shift, shift_mul_shift, add_comm s, add_neg_cancel_right])
      exact congrArg Prod.fst (List.cons.inj hh).1
    have hs (x : ℝ) : i.1.val x = i.1.val 0 + x := by
      calc
        _ = (phase x i.1).val x := by rw [h]
        _ = _ := by simp [phase, shift_inv]
    have hn : (reflect 0 i.1).val = i.1.val⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv]
      apply AnalyticTrans.ext
      intro x
      rw [AnalyticTrans.mul_apply, reflect_apply, hs (0 - _), hs x, one_apply]
      ring
    have hh := unique_word hf (IsReduced.singleton (a := (reflect 0 i.1, true)))
      (IsReduced.singleton (a := (i.1, false))) (by simpa [eval] using hn)
    simp at hh

/-- Uniqueness of the word including in the presence of trailing translations. -/
theorem unique_mod_shift (hf : Free) {u v : List (FourierLetter × Bool)}
    (hu : IsReduced u) (hv : IsReduced v) {s t : ℝ}
    (he : (u.map eval).prod * shift s = (v.map eval).prod * shift t) : u = v := by
  classical
  let g := (FreeGroup.mk v)⁻¹ * FreeGroup.mk u
  have hg : (g.toWord.map eval).prod = shift (t + -s) := by
    change (FreeGroup.lift (fun i : FourierLetter => i.val)) (FreeGroup.mk g.toWord) = _
    rw [mk_toWord]
    simp only [g, _root_.map_mul, _root_.map_inv]
    change (value v)⁻¹ * value u = _
    rw [← shift_mul_shift, ← shift_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      eq_mul_inv_iff_mul_eq]
    exact he
  have h := toWord_eq_nil_iff.mp (empty_of_shift hf isReduced_toWord hg)
  have e : FreeGroup.mk u = FreeGroup.mk v := (inv_mul_eq_one.mp h).symm
  simpa only [hu.reduce_eq, hv.reduce_eq] using FreeGroup.reduce.sound e


private theorem value_inv (w : List Letter) : value (invRev w) = (value w)⁻¹ := by
  change (lift (fun i : FourierLetter => i.val)) (FreeGroup.mk (invRev w)) = _
  rw [← inv_mk, _root_.map_inv]
  rfl

private theorem red_inv {w : List Letter} (h : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (invRev w) := by
  classical
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

private theorem red_join {i j : Letter} {u v : List Letter}
    (hu : FreeGroup.IsReduced (i :: u)) (hv : FreeGroup.IsReduced (j :: v)) (hne : i ≠ j) :
    FreeGroup.IsReduced (invRev (i :: u) ++ (j :: v)) := by
  have h := red_inv hu
  rw [invRev_cons] at h ⊢
  rw [List.append_assoc]
  apply List.isChain_append_cons_cons.mpr
  refine ⟨h, fun he => ?_, hv⟩
  change (!i.2) = j.2
  have : i.2 ≠ j.2 := fun e => hne (Prod.ext he e)
  exact Bool.not_eq_eq_eq_not.mpr (by grind)

private def Bound (S : AnalyticTrans → Prop) (n : ℕ) : Prop :=
  ∀ (w : List Letter) (q : ℝ), FreeGroup.IsReduced w → S (value w * shift q) → w.length ≤ n

private theorem common_head {S : AnalyticTrans → Prop} {n : ℕ} (hb : Bound S n)
    (hm : ∀ a b, S a → S b → S (a⁻¹ * b))
    {i j : Letter} {u v : List Letter} {s t : ℝ}
    (hu : FreeGroup.IsReduced (i :: u)) (hv : FreeGroup.IsReduced (j :: v))
    (hs : S (value (i :: u) * shift s)) (ht : S (value (j :: v) * shift t))
    (hl : (i :: u).length = n) : i = j := by
  by_contra hne
  have h := hm _ _ hs ht
  let w := invRev (i :: u) ++ (j :: v)
  have he : value w = (value (i :: u))⁻¹ * value (j :: v) := by
    rw [← value_inv]
    simp [w, value]
  have h' := hb _ (-s + t) (reduced_turn (-s) (red_join hu hv hne)) (by
    change S (value (w.map (turn (-s))) * _)
    rw [value_turn, he, ← shift_mul_shift, mul_assoc, inv_mul_cancel_left]
    simpa only [mul_inv_rev, shift_inv, mul_assoc] using h)
  rw [List.length_map, List.length_append, invRev_length, hl, List.length_cons] at h'
  omega

private theorem shorten {S : AnalyticTrans → Prop} {n : ℕ} (hb : Bound S (n+1))
    (hm : ∀ a b, S a → S b → S (a⁻¹ * b)) (ho : S 1)
    {i : Letter} {u : List Letter} {s : ℝ} (hu : FreeGroup.IsReduced (i :: u))
    (hs : S (value (i :: u) * shift s)) (hl : (i :: u).length = n+1)
    {w : List Letter} {t : ℝ} (hw : FreeGroup.IsReduced w) (ht : S (value w * shift t)) :
    ∃ v : List Letter, FreeGroup.IsReduced v ∧ v.length ≤ n ∧
      (eval i)⁻¹ * (value w * shift t) * eval i = value v * shift t := by
  have hi {a} (h : S a) : S a⁻¹ := by simpa using hm _ _ h ho
  cases w with
  | nil =>
    have h : S (value ((i :: u).map (turn t)) * shift (t + s)) := by
      rw [value_turn, ← shift_mul_shift, mul_assoc, inv_mul_cancel_left]
      simpa [value, mul_assoc] using hm _ _ (hi ht) hs
    have e := common_head hb hm hu (reduced_turn t hu) hs h hl
    have he := eval_turn t i
    rw [← e] at he
    refine ⟨[], IsReduced.nil, Nat.zero_le _, ?_⟩
    have he' := (eq_mul_inv_iff_mul_eq.mp he).symm
    simp [value, mul_assoc, he']
  | cons j w =>
    have hij := common_head hb hm hu hw hs ht hl
    subst j
    have hlen := hb _ _ hw ht
    have h : S (value ((invRev (i :: w)).map (turn (-t))) * shift (-t)) := by
      rw [value_turn, value_inv, mul_assoc, inv_mul_cancel]
      simpa [mul_inv_rev, shift_inv] using hi ht
    have hr := reduced_turn (-t) (red_inv hw)
    cases w using List.reverseRecOn with
    | nil =>
      have he := common_head hb hm hu hr hs h hl
      have hbad : i.2 = !i.2 := congrArg Prod.snd he
      simp at hbad
    | append_singleton w j =>
      have hr' : FreeGroup.IsReduced (i :: w) :=
        List.IsChain.left_of_append (l₂ := [j]) hw
      have hv : FreeGroup.IsReduced w := List.IsChain.tail hr'
      change S (value ((invRev ((i :: w) ++ [j])).map (turn (-t))) * shift (-t)) at h
      rw [invRev_append, List.map_append] at h
      change FreeGroup.IsReduced ((invRev ((i :: w) ++ [j])).map (turn (-t))) at hr
      rw [invRev_append, List.map_append] at hr
      have he := common_head hb hm hu hr hs h hl
      have hx : eval i = shift (-t) * (eval j)⁻¹ * (shift (-t))⁻¹ := by
        rw [he, eval_turn]
        rcases j with ⟨j, _ | _⟩ <;> simp [eval]
      have hy : shift t * eval i = (eval j)⁻¹ * shift t := by
        rw [hx, ← shift_inv]
        group
      refine ⟨w, hv, by simp at hlen; omega, ?_⟩
      simp [value, mul_assoc, hy]


private theorem conjugator (hf : Free) {n : ℕ} {S : AnalyticTrans → Prop}
    (hb : Bound S n) (hm : ∀ a b, S a → S b → S (a⁻¹ * b)) (ho : S 1)
    (hg : ∀ a, S a → a ∈ BergmanG) :
    ∃ k ∈ BergmanG, ∀ a, S a → ∃ t : ℝ, k⁻¹ * a * k = shift t := by
  induction n generalizing S with
  | zero =>
    refine ⟨1, BergmanG.one_mem, fun a ha => ?_⟩
    obtain ⟨w, q, hw, _, rfl⟩ := normal_form (hg a ha)
    have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hb _ _ hw ha))
    exact ⟨q, by simp [h]⟩
  | succ n ih =>
    by_cases h : Bound S n
    · exact ih h hm ho hg
    unfold Bound at h
    push Not at h
    obtain ⟨w, q, hw, hs, hl⟩ := h
    have he := Nat.le_antisymm (hb _ _ hw hs) hl
    cases w with
    | nil => simp at he
    | cons i w =>
      have hi : eval i ∈ BergmanG := by
        obtain ⟨v, t, hv, hmem, hv'⟩ := normal_form (hg _ hs)
        have eq := unique_mod_shift hf hw hv hv'
        exact hmem i (by rw [← eq]; simp)
      let T (a : AnalyticTrans) := S (eval i * a * (eval i)⁻¹)
      have ht : Bound T n := by
        intro u r hu h
        obtain ⟨v, t, hv, _, hv'⟩ := normal_form (hg _ h)
        unfold T at h
        rw [hv'] at h
        obtain ⟨z, hz, hlen, hz'⟩ := shorten hb hm ho hw hs he hv h
        rw [← hv'] at hz'
        simp [mul_assoc] at hz'
        rwa [unique_mod_shift hf hu hz hz']
      have htm : ∀ a b, T a → T b → T (a⁻¹ * b) := by
        intro a b ha hb'
        unfold T at *
        simpa [mul_assoc] using hm _ _ ha hb'
      have htg : ∀ a, T a → a ∈ BergmanG := by
        intro a ha
        unfold T at ha
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hi) (hg _ ha)) hi
      obtain ⟨k, hk, hk'⟩ := ih ht htm (by simpa [T] using ho) htg
      refine ⟨_, mul_mem hi hk, fun a ha => ?_⟩
      obtain ⟨t, ht'⟩ := hk' ((eval i)⁻¹ * a * eval i) (by simpa [T, mul_assoc] using ha)
      exact ⟨t, by simpa [mul_assoc] using ht'⟩

/-- Uniform bound on the number of signed letters before a trailing shift. -/
def LengthLE (g : AnalyticTrans) (n : ℕ) : Prop :=
  ∃ (w : List (FourierLetter × Bool)) (t : ℝ), FreeGroup.IsReduced w ∧
    w.length ≤ n ∧ g = (w.map eval).prod * shift t

/-- A bounded subgroup of Bergman's group is conjugate into the translations.
The conjugator itself belongs to Bergman's group. -/
theorem conjugator_of_bounded (hf : Free) {H : Subgroup AnalyticTrans} (hg : H ≤ BergmanG)
    {n : ℕ} (hb : ∀ g ∈ H, LengthLE g n) :
    ∃ k ∈ BergmanG, ∀ g ∈ H, ∃ t : ℝ, k⁻¹ * g * k = shift t := by
  refine conjugator hf (n := n) (S := fun g => g ∈ H) ?_
    (fun _ _ ha hb' => mul_mem (inv_mem ha) hb') H.one_mem (fun _ h => hg h)
  intro w t hw h
  obtain ⟨v, q, hv, hl, he⟩ := hb _ h
  rwa [unique_mod_shift hf hw hv he]


end

end DartLean.R_31.FourierLetter

namespace DartLean.R_31

open AnalyticTrans FourierLetter

/-- All transformations in the group intertwining a rational shift through `h`. -/
def ratShiftImages (h : ℝ → ℝ) : Subgroup AnalyticTrans where
  carrier := {g | g ∈ BergmanG ∧ ∃ q : ℚ, ∀ x, h (x + q) = g (h x)}
  one_mem' := ⟨BergmanG.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro g k ⟨hg, q, hq⟩ ⟨hk, r, hr⟩
    exact ⟨mul_mem hg hk, r + q, fun x => by rw [Rat.cast_add, ← add_assoc, hq, hr,
      AnalyticTrans.mul_apply]⟩
  inv_mem' := by
    rintro g ⟨hg, q, hq⟩
    refine ⟨inv_mem hg, -q, fun x => ?_⟩
    apply g.injective
    rw [apply_inv_apply, ← hq, Rat.cast_neg, neg_add_cancel_right]

/-- At a separating fixed point each intertwiner is unique. Thus it suffices to
bound one choice per rational shift. -/
theorem left_rat_shifts_of_bounded (hf : FourierLetter.Free) {h : ℝ → ℝ} {p : ℝ}
    (hp : SeparatesAt p) (hfix : h p = p) {n : ℕ}
    (hb : ∀ q : ℚ, ∃ g ∈ BergmanG, LengthLE g n ∧ ∀ x, h (x + q) = g (h x)) :
    ∃ k ∈ BergmanG, ∀ q : ℚ, ∃ t : ℝ, ∀ x, h (x + q) = k (k⁻¹ (h x) + t) := by
  have hle : ratShiftImages h ≤ BergmanG := fun _ hg => hg.1
  have hl : ∀ g ∈ ratShiftImages h, LengthLE g n := by
    rintro g ⟨hg, q, hq⟩
    obtain ⟨u, hu, hl, he⟩ := hb q
    have e := (hq p).symm.trans (he p)
    rw [hfix] at e
    rwa [hp.eq_of_apply_eq hg hu e]
  obtain ⟨k, hk, hs⟩ := conjugator_of_bounded hf hle hl
  refine ⟨k, hk, fun q => ?_⟩
  obtain ⟨g, hg, _, he⟩ := hb q
  obtain ⟨t, ht⟩ := hs g ⟨hg, q, he⟩
  refine ⟨t, fun x => ?_⟩
  rw [he, ← shift_apply, ← ht]
  simp

/-- Reduction to analytic freeness and a uniform bound for the images of
rational translations. -/
theorem not_separatesAt_of_bounded_rat_shifts (hf : FourierLetter.Free)
    {p : ℝ} {h : ℝ → ℝ} (hh : MapsBergman h) (hfix : h p = p) (hc : Continuous h)
    (hu : ∀ x, h (x + 1) = h x - 1) {n : ℕ}
    (hb : ∀ q : ℚ, ∃ g ∈ BergmanG, LengthLE g n ∧ ∀ x, h (x + q) = g (h x)) :
    ¬ SeparatesAt p := by
  intro hp
  obtain ⟨k, hk, ht⟩ := left_rat_shifts_of_bounded hf hp hfix hb
  exact not_separatesAt_of_left_rat_shifts hf hh hfix hc hu hk ht hp

end DartLean.R_31

#print axioms DartLean.R_31.not_separatesAt_of_bounded_rat_shifts
