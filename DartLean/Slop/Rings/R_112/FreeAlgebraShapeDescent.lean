module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraGcrd
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# A shape-preserving descent in a free algebra

Fix a letter `g` of the alphabet `σ` and split an element of the free algebra `K⟨σ⟩` in two
ways:

* by the **last** letter of its words: `Z = Z_b + Z_a` with `Z_a` supported on words ending in
  `g` and `Z_b` on the remaining words (those ending in another letter, and the empty word);
* by the **first** letter: `X = X_a + X_b` with `X_a` supported on words beginning with `g`.

The main theorem `FA.eq_zero_of_shapeRel` says that the only way the "mixed" relation

  `Z_b · X_a + Z · X_b = 0`

can hold with `X ≠ 0` is `Z_b = 0` (and then `X_b = 0` follows, because `K⟨σ⟩` is a domain —
see `FA.shapeRel_eq_zero`).

The proof is an infinite descent which keeps the shape.  Let `≺` be the degree-lexicographic
well-order on words, `A = lw Z`, `B = lw Z_b`.  Comparing leading words in
`Z_b · X_a = - Z · X_b` gives `B · lw X_a = A · lw X_b`; since `lw X_a` begins with `g` and
`lw X_b` does not, `B` is a *proper* prefix of `A`, say `A = B · s`, and then `s` both begins and
ends with `g`.  The **descent move** is

  `Z ↦ Z - Z_b · s·c`,   `X ↦ X + s·c · X_b`   (`c = lc Z / lc Z_b`),

which leaves `Z_b`, `X_b` and the relation unchanged — `Z_b · s·c` is supported on words ending
in `g`, and `s·c · X_b` on words beginning with `g` — while cancelling the leading word of `Z`.
As `≺` is a well-order and `Z_b ≠ 0` keeps `lw Z ⪰ B`, this cannot go on forever.

This is the free-algebra input needed for `DartLean/Slop/Rings/R_112/`: it is exactly the
statement that in `ℚ⟨a,b⟩/(a²)` a product `y·x` vanishes only when `y ∈ Ra` and `x ∈ aR`.
The bridge from `R_112` into this free algebra is `R_112.shapeRel_of_mul_eq_zero` in
`DartLean/Slop/Rings/R_112/FreeAlgebraBridge.lean`.
-/

namespace DartLean

namespace FA

open MonoidAlgebra Finsupp
open scoped Deglex

variable {K : Type} [Field K] {σ : Type}

/-! ## Words that begin or end with a fixed letter -/

/-- `EndsIn g w`: the word `w` is nonempty and its last letter is `g`. -/
def EndsIn (g : σ) (w : FreeMonoid σ) : Prop := ∃ u, w = u * FreeMonoid.of g

/-- `BeginsIn g w`: the word `w` is nonempty and its first letter is `g`. -/
def BeginsIn (g : σ) (w : FreeMonoid σ) : Prop := ∃ u, w = FreeMonoid.of g * u

theorem EndsIn.mul_left {g : σ} {w : FreeMonoid σ} (h : EndsIn g w) (v : FreeMonoid σ) :
    EndsIn g (v * w) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨v * u, (mul_assoc _ _ _).symm⟩

theorem BeginsIn.mul_right {g : σ} {w : FreeMonoid σ} (h : BeginsIn g w) (v : FreeMonoid σ) :
    BeginsIn g (w * v) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u * v, mul_assoc _ _ _⟩

theorem endsIn_iff_getLast {g : σ} {w : FreeMonoid σ} :
    EndsIn g w ↔ (FreeMonoid.toList w).getLast? = some g := by
  rw [List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨FreeMonoid.toList u, by simp⟩
  · rintro ⟨ys, h⟩
    exact ⟨FreeMonoid.ofList ys, FreeMonoid.ext (by simpa using h)⟩

theorem beginsIn_iff_head {g : σ} {w : FreeMonoid σ} :
    BeginsIn g w ↔ (FreeMonoid.toList w).head? = some g := by
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · intro h
    refine ⟨FreeMonoid.ofList (FreeMonoid.toList w).tail, FreeMonoid.ext ?_⟩
    have : (FreeMonoid.toList w) = g :: (FreeMonoid.toList w).tail := by
      cases hw : FreeMonoid.toList w with
      | nil => rw [hw] at h; simp at h
      | cons x xs =>
        rw [hw] at h
        simp only [List.head?_cons, Option.some.injEq] at h
        simp [h]
    simpa using this

instance instDecidableEndsIn [DecidableEq σ] (g : σ) : DecidablePred (EndsIn g) :=
  fun _ => decidable_of_iff _ endsIn_iff_getLast.symm

instance instDecidableBeginsIn [DecidableEq σ] (g : σ) : DecidablePred (BeginsIn g) :=
  fun _ => decidable_of_iff _ beginsIn_iff_head.symm

/-- **Levi's lemma** for the free monoid: if `B * α = A * β` then one of `A`, `B` is a prefix of
the other, with the matching cofactor on the other side. -/
theorem mul_eq_mul_cases {B α A β : FreeMonoid σ} (h : B * α = A * β) :
    (∃ s, A = B * s ∧ α = s * β) ∨ (∃ t, B = A * t ∧ β = t * α) := by
  have h' : FreeMonoid.toList B ++ FreeMonoid.toList α
      = FreeMonoid.toList A ++ FreeMonoid.toList β := by
    simpa using congrArg FreeMonoid.toList h
  rcases List.append_eq_append_iff.mp h' with ⟨s, hs1, hs2⟩ | ⟨t, ht1, ht2⟩
  · exact Or.inl ⟨FreeMonoid.ofList s, FreeMonoid.ext (by simpa using hs1),
      FreeMonoid.ext (by simpa using hs2)⟩
  · exact Or.inr ⟨FreeMonoid.ofList t, FreeMonoid.ext (by simpa using ht1),
      FreeMonoid.ext (by simpa using ht2)⟩

/-- A nonempty right factor of a word ending in `g` ends in `g`. -/
theorem EndsIn.of_mul_right {g : σ} {B s : FreeMonoid σ} (h : EndsIn g (B * s)) (hs : s ≠ 1) :
    EndsIn g s := by
  obtain ⟨u, hu⟩ := h
  rcases mul_eq_mul_cases hu with ⟨x, _, hx2⟩ | ⟨t, _, ht2⟩
  · exact ⟨x, hx2⟩
  · -- `FreeMonoid.of g = t * s` with `s ≠ 1` forces `t = 1`, `s = of g`
    have hlen : (FreeMonoid.of g : FreeMonoid σ).toList.length
        = t.toList.length + s.toList.length := by
      rw [ht2]; simp [FreeMonoid.toList_mul, List.length_append]
    have hslen : 1 ≤ s.toList.length := by
      rcases Nat.eq_zero_or_pos s.toList.length with h0 | h1
      · exact absurd (FreeMonoid.ext (List.length_eq_zero_iff.mp h0)) hs
      · exact h1
    have : t.toList.length = 0 := by
      simp only [FreeMonoid.toList_of, List.length_singleton] at hlen; omega
    have htt : t = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp this)
    exact ⟨1, by rw [ht2, htt, one_mul, one_mul]⟩

/-- A nonempty left factor of a word beginning with `g` begins with `g`. -/
theorem BeginsIn.of_mul_left {g : σ} {s β : FreeMonoid σ} (h : BeginsIn g (s * β)) (hs : s ≠ 1) :
    BeginsIn g s := by
  obtain ⟨u, hu⟩ := h
  rcases mul_eq_mul_cases hu.symm with ⟨x, hx1, _⟩ | ⟨t, ht1, ht2⟩
  · -- `s = of g * x`
    exact ⟨x, hx1⟩
  · -- `of g = s * t`, so `s = of g` (as `s ≠ 1`)
    have hlen : (FreeMonoid.of g : FreeMonoid σ).toList.length
        = s.toList.length + t.toList.length := by
      rw [ht1]; simp [FreeMonoid.toList_mul, List.length_append]
    have hslen : 1 ≤ s.toList.length := by
      rcases Nat.eq_zero_or_pos s.toList.length with h0 | h1
      · exact absurd (FreeMonoid.ext (List.length_eq_zero_iff.mp h0)) hs
      · exact h1
    have : t.toList.length = 0 := by
      simp only [FreeMonoid.toList_of, List.length_singleton] at hlen; omega
    have htt : t = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp this)
    exact ⟨1, by rw [ht1, htt, mul_one, mul_one]⟩

/-! ## Leading-word bookkeeping -/

section Deglex

variable [Fintype σ]

@[simp] theorem lw_neg (f : FA K σ) : lw (-f) = lw f := by
  have : (-f).coeff.support = f.coeff.support := by
    ext w; simp [MonoidAlgebra.coeff_neg]
  simp only [lw, this]

theorem lc_neg (f : FA K σ) : lc (-f) = - lc f := by
  simp [lc, lw_neg, MonoidAlgebra.coeff_neg]

theorem lc_mul {f g : FA K σ} (hf : f ≠ 0) (hg : g ≠ 0) : lc (f * g) = lc f * lc g := by
  rw [lc, lw_mul hf hg, coeff_mul_lw hf hg]

theorem lw_single {w : FreeMonoid σ} {c : K} (hc : c ≠ 0) :
    lw (single w c : FA K σ) = w := by
  have hs : (single w c : FA K σ).coeff.support = {w} := by
    simp [MonoidAlgebra.coeff_single, hc]
  simp only [lw, hs]
  simp

theorem lc_single {w : FreeMonoid σ} {c : K} (hc : c ≠ 0) :
    lc (single w c : FA K σ) = c := by
  rw [lc, lw_single hc, MonoidAlgebra.coeff_single]
  simp

omit [Fintype σ] in
theorem single_ne_zero' {w : FreeMonoid σ} {c : K} (hc : c ≠ 0) : (single w c : FA K σ) ≠ 0 := by
  intro h
  have hw : (single w c : FA K σ).coeff w = (0 : FA K σ).coeff w := by rw [h]
  rw [MonoidAlgebra.coeff_single] at hw
  simp only [Finsupp.single_eq_same, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hw
  exact hc hw

@[simp] theorem lw_zero : lw (0 : FA K σ) = 1 := by
  simp only [lw]
  rw [dite_eq_right]
  simp

/-- Subtracting an element with the same leading word and leading coefficient strictly lowers the
leading word (measured through the numeral `Deglex.val`, so that the `0` case is included). -/
theorem val_lw_sub_lt {f h : FA K σ} (hf : f ≠ 0) (hne1 : lw f ≠ 1)
    (hlw : lw h = lw f) (hlc : lc h = lc f) :
    Deglex.val (lw (f - h)) < Deglex.val (lw f) := by
  have hval1 : Deglex.val (lw f) ≠ 0 :=
    fun h0 => hne1 (Deglex.val_injective (by simpa using h0))
  by_cases hd : f - h = 0
  · rw [hd, lw_zero, Deglex.val_one]
    omega
  · have hh : h ≠ 0 := by
      intro h0
      exact lc_ne_zero hf (by rw [← hlc, h0]; simp [lc])
    have hhA : h.coeff (lw f) = lc f := by rw [← hlw, ← lc, hlc]
    have hcoeffA : (f - h).coeff (lw f) = 0 := by
      rw [MonoidAlgebra.coeff_sub]
      simp [hhA, lc]
    have hne : lw (f - h) ≠ lw f := by
      intro heq
      have hmem := lw_mem_support hd
      rw [heq, Finsupp.mem_support_iff] at hmem
      exact hmem hcoeffA
    have hle : lw (f - h) ≤ lw f := by
      have hmem := lw_mem_support hd
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub] at hmem
      by_cases hfw : f.coeff (lw (f - h)) = 0
      · have hne2 : h.coeff (lw (f - h)) ≠ 0 := fun h0 => hmem (by simp [hfw, h0])
        rw [← hlw]
        exact le_lw hh (Finsupp.mem_support_iff.mpr hne2)
      · exact le_lw hf (Finsupp.mem_support_iff.mpr hfw)
    exact Deglex.lt_iff.mp (lt_of_le_of_ne hle hne)

end Deglex

section Main

variable [Fintype σ]

/-! ## Supports of shaped products -/

omit [Fintype σ] in
theorem support_neg (f : FA K σ) : (-f).coeff.support = f.coeff.support := by
  ext w; simp [MonoidAlgebra.coeff_neg]

omit [Fintype σ] in
theorem mem_support_sub {x y : FA K σ} {w : FreeMonoid σ} (hw : w ∈ (x - y).coeff.support) :
    w ∈ x.coeff.support ∨ w ∈ y.coeff.support := by
  rw [sub_eq_add_neg] at hw
  rcases mem_support_add hw with h | h
  · exact Or.inl h
  · exact Or.inr (by rwa [support_neg] at h)

omit [Fintype σ] in
/-- Multiplying on the right by something supported on words ending in `g` gives something
supported on words ending in `g`. -/
theorem endsIn_of_mem_support_mul {g : σ} {f h : FA K σ}
    (hh : ∀ w ∈ h.coeff.support, EndsIn g w) {w : FreeMonoid σ}
    (hw : w ∈ (f * h).coeff.support) : EndsIn g w := by
  classical
  obtain ⟨u, _, v, hv, rfl⟩ :=
    Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset f h hw)
  exact (hh v hv).mul_left u

omit [Fintype σ] in
/-- Multiplying on the left by something supported on words beginning with `g` gives something
supported on words beginning with `g`. -/
theorem beginsIn_of_mem_support_mul {g : σ} {f h : FA K σ}
    (hf : ∀ w ∈ f.coeff.support, BeginsIn g w) {w : FreeMonoid σ}
    (hw : w ∈ (f * h).coeff.support) : BeginsIn g w := by
  classical
  obtain ⟨u, hu, v, _, rfl⟩ :=
    Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset f h hw)
  exact (hf u hu).mul_right v

omit [Fintype σ] in
/-- The two halves of the last-letter splitting have disjoint supports, so the `Z_b`-half is
visible inside `Z`. -/
theorem coeff_eq_of_not_endsIn {g : σ} {Z Zb Za : FA K σ} (hZ : Z = Zb + Za)
    (hZa : ∀ w ∈ Za.coeff.support, EndsIn g w) {w : FreeMonoid σ} (hw : ¬ EndsIn g w) :
    Z.coeff w = Zb.coeff w := by
  have : Za.coeff w = 0 := by
    by_contra hc
    exact hw (hZa w (Finsupp.mem_support_iff.mpr hc))
  simp [hZ, MonoidAlgebra.coeff_add, this]

omit [Fintype σ] in
theorem coeff_eq_of_not_beginsIn {g : σ} {X Xa Xb : FA K σ} (hX : X = Xa + Xb)
    (hXa : ∀ w ∈ Xa.coeff.support, BeginsIn g w) {w : FreeMonoid σ} (hw : ¬ BeginsIn g w) :
    X.coeff w = Xb.coeff w := by
  have : Xa.coeff w = 0 := by
    by_contra hc
    exact hw (hXa w (Finsupp.mem_support_iff.mpr hc))
  simp [hX, MonoidAlgebra.coeff_add, this]

/-! ## The descent -/

private theorem shapeRel_aux (g : σ) (n : ℕ) :
    ∀ Z Zb Za X Xa Xb : FA K σ, Deglex.val (lw Z) ≤ n →
      Z = Zb + Za → (∀ w ∈ Zb.coeff.support, ¬ EndsIn g w) →
      (∀ w ∈ Za.coeff.support, EndsIn g w) →
      X = Xa + Xb → (∀ w ∈ Xa.coeff.support, BeginsIn g w) →
      (∀ w ∈ Xb.coeff.support, ¬ BeginsIn g w) →
      Zb * Xa + Z * Xb = 0 → X ≠ 0 → Zb = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z Zb Za X Xa Xb hn hZ hZb hZa hX hXa hXb hrel hXne
  have hdom : IsDomain (FA K σ) := isDomain_fa
  have hcoeffZ : ∀ w, Z.coeff w = Zb.coeff w + Za.coeff w := by
    intro w; rw [hZ]; simp [MonoidAlgebra.coeff_add]
  by_contra hZb0
  -- the three nonvanishing facts
  have hXb0 : Xb ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hrel
    rcases mul_eq_zero.mp hrel with h | h
    · exact hZb0 h
    · exact hXne (by rw [hX, h, h0, add_zero])
  have hZ0 : Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hrel
    have hZaeq : Za = -Zb := by
      have h2 : Zb + Za = 0 := by rw [← hZ, h0]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h2
    obtain ⟨w, hw⟩ := support_nonempty hZb0
    exact hZb w hw (hZa w (by rw [hZaeq, support_neg]; exact hw))
  have hXa0 : Xa ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hrel
    rcases mul_eq_zero.mp hrel with h | h
    · exact hZ0 h
    · exact hXb0 h
  -- comparison of leading words
  have hlweq : lw Zb * lw Xa = lw Z * lw Xb := by
    have heq : Zb * Xa = -(Z * Xb) := eq_neg_of_add_eq_zero_left hrel
    have := congrArg lw heq
    rwa [lw_mul hZb0 hXa0, lw_neg, lw_mul hZ0 hXb0] at this
  have hlwXa : BeginsIn g (lw Xa) := hXa _ (lw_mem_support hXa0)
  have hlwXb : ¬ BeginsIn g (lw Xb) := hXb _ (lw_mem_support hXb0)
  have hne : lw Xa ≠ lw Xb := fun h => hlwXb (h ▸ hlwXa)
  have hBmem : lw Zb ∈ Z.coeff.support := by
    refine Finsupp.mem_support_iff.mpr ?_
    rw [coeff_eq_of_not_endsIn hZ hZa (hZb _ (lw_mem_support hZb0))]
    exact Finsupp.mem_support_iff.mp (lw_mem_support hZb0)
  have hlen : (lw Zb).toList.length ≤ (lw Z).toList.length :=
    Deglex.length_le_of_le (le_lw hZ0 hBmem)
  -- Levi's lemma on `lw Zb * lw Xa = lw Z * lw Xb`
  obtain ⟨s, hAs, hαs, hs1⟩ : ∃ s, lw Z = lw Zb * s ∧ lw Xa = s * lw Xb ∧ s ≠ 1 := by
    rcases mul_eq_mul_cases hlweq with ⟨s, hAs, hαs⟩ | ⟨t, hBt, hβt⟩
    · rcases eq_or_ne s 1 with rfl | hs
      · exact absurd (show lw Xa = lw Xb by rw [hαs, one_mul]) hne
      · exact ⟨s, hAs, hαs, hs⟩
    · have : t.toList.length = 0 := by
        have := congrArg (fun w : FreeMonoid σ => w.toList.length) hBt
        simp only [FreeMonoid.toList_mul, List.length_append] at this
        omega
      have ht : t = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp this)
      exact absurd (show lw Xa = lw Xb from
        (show lw Xb = lw Xa by rw [hβt, ht, one_mul]).symm) hne
  -- the leading word of `Z` ends in `g`, and so does `s`
  have hBlt : lw Zb < lw Z := by
    refine Deglex.val_lt_of_length_lt ?_
    have := congrArg (fun w : FreeMonoid σ => w.toList.length) hAs
    simp only [FreeMonoid.toList_mul, List.length_append] at this
    have : 1 ≤ s.toList.length := by
      rcases Nat.eq_zero_or_pos s.toList.length with h0 | h1
      · exact absurd (FreeMonoid.ext (List.length_eq_zero_iff.mp h0)) hs1
      · exact h1
    omega
  have hAends : EndsIn g (lw Z) := by
    have hnotZb : lw Z ∉ Zb.coeff.support := fun hc =>
      absurd (le_lw hZb0 hc) (not_le.mpr hBlt)
    refine hZa _ (Finsupp.mem_support_iff.mpr ?_)
    have h1 : Z.coeff (lw Z) ≠ 0 := Finsupp.mem_support_iff.mp (lw_mem_support hZ0)
    have h2 : Zb.coeff (lw Z) = 0 := by
      by_contra hc
      exact hnotZb (Finsupp.mem_support_iff.mpr hc)
    rw [hcoeffZ, h2, zero_add] at h1
    exact h1
  have hsEnds : EndsIn g s := (hAs ▸ hAends).of_mul_right hs1
  have hsBegins : BeginsIn g s := (hαs ▸ hlwXa).of_mul_left hs1
  -- the descent move
  set c : K := lc Z / lc Zb with hc
  have hcne : c ≠ 0 := div_ne_zero (lc_ne_zero hZ0) (lc_ne_zero hZb0)
  set S : FA K σ := single s c with hS
  have hSne : S ≠ 0 := single_ne_zero' hcne
  set D : FA K σ := Zb * S with hD
  have hDne : D ≠ 0 := mul_ne_zero hZb0 hSne
  have hlwD : lw D = lw Z := by rw [hD, lw_mul hZb0 hSne, lw_single hcne, ← hAs]
  have hlcD : lc D = lc Z := by
    rw [hD, lc_mul hZb0 hSne, lc_single hcne, hc, mul_div_cancel₀ _ (lc_ne_zero hZb0)]
  have hDends : ∀ w ∈ D.coeff.support, EndsIn g w := by
    intro w hw
    refine endsIn_of_mem_support_mul (h := S) (fun v hv => ?_) hw
    have : v = s := by
      have : (S : FA K σ).coeff.support = {s} := by
        rw [hS]; simp [MonoidAlgebra.coeff_single, hcne]
      simpa [this] using hv
    exact this ▸ hsEnds
  have hEbegins : ∀ w ∈ (S * Xb).coeff.support, BeginsIn g w := by
    intro w hw
    refine beginsIn_of_mem_support_mul (f := S) (fun v hv => ?_) hw
    have : v = s := by
      have : (S : FA K σ).coeff.support = {s} := by
        rw [hS]; simp [MonoidAlgebra.coeff_single, hcne]
      simpa [this] using hv
    exact this ▸ hsBegins
  refine hZb0 (ih (Deglex.val (lw (Z - D))) ?_ (Z - D) Zb (Za - D) (X + S * Xb)
      (Xa + S * Xb) Xb le_rfl ?_ hZb ?_ ?_ ?_ hXb ?_ ?_)
  · -- the measure drops
    have hne1 : lw Z ≠ 1 := by
      intro h1
      have := congrArg (fun w : FreeMonoid σ => w.toList.length) hAs
      simp only [FreeMonoid.toList_mul, List.length_append, h1, FreeMonoid.toList_one,
        List.length_nil] at this
      have : 1 ≤ s.toList.length := by
        rcases Nat.eq_zero_or_pos s.toList.length with h0 | hpos
        · exact absurd (FreeMonoid.ext (List.length_eq_zero_iff.mp h0)) hs1
        · exact hpos
      omega
    exact lt_of_lt_of_le (val_lw_sub_lt hZ0 hne1 hlwD hlcD) hn
  · rw [hZ]; abel
  · intro w hw
    rcases mem_support_sub hw with h | h
    · exact hZa w h
    · exact hDends w h
  · rw [hX]; abel
  · intro w hw
    rcases mem_support_add hw with h | h
    · exact hXa w h
    · exact hEbegins w h
  · rw [hD]
    have hexp : Zb * (Xa + S * Xb) + (Z - Zb * S) * Xb = Zb * Xa + Z * Xb := by noncomm_ring
    rw [hexp, hrel]
  · intro h0
    obtain ⟨w, hw⟩ := support_nonempty hXb0
    have hwb : ¬ BeginsIn g w := hXb w hw
    have : (X + S * Xb).coeff w = Xb.coeff w :=
      coeff_eq_of_not_beginsIn (X := X + S * Xb) (Xa := Xa + S * Xb) (Xb := Xb)
        (by rw [hX]; abel) (fun v hv => by
          rcases mem_support_add hv with h | h
          · exact hXa v h
          · exact hEbegins v h) hwb
    rw [h0] at this
    simp at this
    exact (Finsupp.mem_support_iff.mp hw) this.symm

omit [Fintype σ] in
/-- **The shape descent.**  In the free algebra `K⟨σ⟩`, split `Z = Z_b + Z_a` by the *last*
letter of its words (`Z_a` carries the words ending in `g`) and `X = X_a + X_b` by the *first*
letter (`X_a` carries the words beginning with `g`).  If `Z_b · X_a + Z · X_b = 0` and `X ≠ 0`
then `Z_b = 0`. -/
theorem eq_zero_of_shapeRel [Finite σ] (g : σ) {Z Zb Za X Xa Xb : FA K σ}
    (hZ : Z = Zb + Za) (hZb : ∀ w ∈ Zb.coeff.support, ¬ EndsIn g w)
    (hZa : ∀ w ∈ Za.coeff.support, EndsIn g w)
    (hX : X = Xa + Xb) (hXa : ∀ w ∈ Xa.coeff.support, BeginsIn g w)
    (hXb : ∀ w ∈ Xb.coeff.support, ¬ BeginsIn g w)
    (hrel : Zb * Xa + Z * Xb = 0) (hXne : X ≠ 0) : Zb = 0 :=
  haveI := Fintype.ofFinite σ
  shapeRel_aux g _ Z Zb Za X Xa Xb le_rfl hZ hZb hZa hX hXa hXb hrel hXne

omit [Fintype σ] in
/-- The full conclusion: the relation forces `Z ∈ K⟨σ⟩·g` **and** `X ∈ g·K⟨σ⟩`. -/
theorem shapeRel_eq_zero [Finite σ] (g : σ) {Z Zb Za X Xa Xb : FA K σ}
    (hZ : Z = Zb + Za) (hZb : ∀ w ∈ Zb.coeff.support, ¬ EndsIn g w)
    (hZa : ∀ w ∈ Za.coeff.support, EndsIn g w)
    (hX : X = Xa + Xb) (hXa : ∀ w ∈ Xa.coeff.support, BeginsIn g w)
    (hXb : ∀ w ∈ Xb.coeff.support, ¬ BeginsIn g w)
    (hrel : Zb * Xa + Z * Xb = 0) (hXne : X ≠ 0) (hZne : Z ≠ 0) : Zb = 0 ∧ Xb = 0 := by
  have := Fintype.ofFinite σ
  have hdom : IsDomain (FA K σ) := isDomain_fa
  have h1 : Zb = 0 := eq_zero_of_shapeRel g hZ hZb hZa hX hXa hXb hrel hXne
  refine ⟨h1, ?_⟩
  rw [h1, zero_mul, zero_add] at hrel
  rcases mul_eq_zero.mp hrel with h | h
  · exact absurd h hZne
  · exact h

end Main

end FA

end DartLean
