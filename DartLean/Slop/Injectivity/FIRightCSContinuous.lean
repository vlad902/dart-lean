module

public import DartLean.Slop.Injectivity.FIInjectiveIZero
public import DartLean.Slop.Injectivity.PInjectiveC2
public import DartLean.Slop.CSContinuous.GoldieCSSymmetry
public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Left FI-injective, right CS rings: semipotence and left continuity

Engines of `T_101331` and `T_101332`.  Throughout `R` is left FI-injective (`P_108.left`) and
right CS (`P_110.right`).

* `FIRightCS.exists_envelope` — right CS, elementwise: every right ideal `E` has an idempotent `f`
  with `E ⊆ f R` essential.
* `FIRightCS.exists_aligned` — for a nonempty directed family `S` of idempotents (in the order
  `e ≤ h ↔ h e = e = e h`) there is an idempotent upper bound `g` with `y g = 0` whenever
  `y e = 0` for all `e ∈ S`: take the right CS envelope `f R` of `⋃ e R`, correct it to
  `g = f + f b (1 - f)` with FI applied to the projection of `A(2f - 1) ⊕ R(1 - f)` onto
  `R(1 - f)` (`A = ⋃ R e`), and check `A` is essential in `R g` by FI again.
* `FIRightCS.isCSRing` — with `I₀` (`P_48`) every left ideal maximal disjoint from another is
  `R s`, `s² = s`: take (Zorn) a maximal idempotent `g` with `D g = 0`, `s = 1 - g`; if
  `D ⊊ R s`, FI gives `a ∈ s R s` with `D a = 0`, `a ∉ J`, `I₀` an idempotent `d ∈ a R`, and
  `g + d s` is a strictly larger idempotent killed by `D`.
* `FIRightCS.p48_of_rightSingular_le_jacobson` — `Z(R_R) ⊆ J` forces `I₀`: for `a ∉ J` take
  the regular shift `c ∈ a R`, `c ∉ J`, `c² x = c`, `z = c x`.  If `a R` has no nonzero
  idempotent, the right CS envelope of `(1 - z) R` is all of `R`, so `r(c) ⊇ (1 - z) R` is
  essential, i.e. `c ∈ Z(R_R) ⊆ J`.
* `FIRightCS.mem_jacobson_of_rightSingular_of_P_83_right` — right co-Hopfian ⟹ `Z(R_R) ⊆ J`
  (every `1 + r c` with `c ∈ Z(R_R)` has zero right annihilator, hence is a unit); hence
  `FIRightCS.p48_of_P_83_right`.
-/

namespace FIRightCS

variable {R : Type u} [Ring R]

/-- Right CS, elementwise. -/
theorem exists_envelope (hcs : P_110.right R) (E : Ideal Rᵐᵒᵖ) :
    ∃ f : R, IsIdempotentElem f ∧ (∀ y : R, op y ∈ E → f * y = y) ∧
      ∀ y : R, f * y = y → y ≠ 0 → ∃ t : R, y * t ≠ 0 ∧ op (y * t) ∈ E := by
  by_cases hE : E = ⊥
  · refine ⟨0, IsIdempotentElem.zero, fun y hy => ?_, fun y hy hy0 => absurd (by simpa using hy.symm) hy0⟩
    rw [hE, Submodule.mem_bot] at hy
    have : y = 0 := by simpa using congrArg unop hy
    simp [this]
  have h' : ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ →
      ∃ D : Ideal Rᵐᵒᵖ, (∃ D' : Ideal Rᵐᵒᵖ, IsCompl D D') ∧ IsEssentialIn I D := hcs
  obtain ⟨D, ⟨D', hc⟩, hle, hess⟩ := h' E hE
  obtain ⟨e, heD, hD⟩ := GoldieCS.exists_idem_of_isCompl hc
  have hmem : ∀ y : R, op y ∈ D ↔ e.unop * y = y := fun y => by
    rw [hD]
    constructor
    · intro h; simpa using congrArg unop h
    · intro h; apply unop_injective; simpa using h
  refine ⟨e.unop, ?_, fun y hy => (hmem y).mp (hle hy), fun y hy hy0 => ?_⟩
  · have := (hmem e.unop).mp (by simpa using heD)
    exact this
  · have hK : (Ideal.span {op y} : Ideal Rᵐᵒᵖ) ≤ D :=
      (Ideal.span_singleton_le_iff_mem _).mpr ((hmem y).mpr hy)
    have hK0 : (Ideal.span {op y} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hy0
    obtain ⟨z, ⟨hzE, hzK⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hK hK0)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hzK
    refine ⟨s.unop, fun h => hz0 ?_, by simpa using hzE⟩
    apply unop_injective
    simpa using h

/-- The order on idempotents: `e ≤ h` iff `h e = e = e h`. -/
def Below (e h : R) : Prop := h * e = e ∧ e * h = e

theorem Below.trans {a b c : R} (hab : Below a b) (hbc : Below b c) : Below a c :=
  ⟨by rw [← hab.1, ← mul_assoc, hbc.1], by rw [← hab.2, mul_assoc, hbc.2]⟩

/-- **Aligned envelope of a directed family of idempotents.** -/
theorem exists_aligned (hL : P_108.left R) (hcs : P_110.right R) (S : Set R)
    (hSne : S.Nonempty) (hSi : ∀ e ∈ S, IsIdempotentElem e)
    (hdir : ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∃ e ∈ S, Below e₁ e ∧ Below e₂ e) :
    ∃ g : R, IsIdempotentElem g ∧ (∀ e ∈ S, Below e g) ∧
      ∀ y : R, (∀ e ∈ S, y * e = 0) → y * g = 0 := by
  obtain ⟨e₀, he₀⟩ := hSne
  -- the left ideal `A = ⋃ R e`
  let A : Ideal R :=
    { carrier := {x | ∃ e ∈ S, x * e = x}
      add_mem' := by
        rintro x y ⟨e₁, h₁, hx⟩ ⟨e₂, h₂, hy⟩
        obtain ⟨e, he, hb₁, hb₂⟩ := hdir e₁ h₁ e₂ h₂
        refine ⟨e, he, ?_⟩
        have h1 : x * e = x := by
          calc x * e = x * e₁ * e := by rw [hx]
            _ = x := by rw [mul_assoc, hb₁.2, hx]
        have h2 : y * e = y := by
          calc y * e = y * e₂ * e := by rw [hy]
            _ = y := by rw [mul_assoc, hb₂.2, hy]
        rw [add_mul, h1, h2]
      zero_mem' := ⟨e₀, he₀, zero_mul _⟩
      smul_mem' := by
        rintro r x ⟨e, he, hx⟩
        exact ⟨e, he, by rw [smul_eq_mul, mul_assoc, hx]⟩ }
  have hA : ∀ x, x ∈ A ↔ ∃ e ∈ S, x * e = x := fun _ => Iff.rfl
  -- the right ideal `E = ⋃ e R`
  let E : Ideal Rᵐᵒᵖ :=
    { carrier := {z | ∃ e ∈ S, e * z.unop = z.unop}
      add_mem' := by
        rintro x y ⟨e₁, h₁, hx⟩ ⟨e₂, h₂, hy⟩
        obtain ⟨e, he, hb₁, hb₂⟩ := hdir e₁ h₁ e₂ h₂
        refine ⟨e, he, ?_⟩
        have h1 : e * x.unop = x.unop := by
          calc e * x.unop = e * (e₁ * x.unop) := by rw [hx]
            _ = x.unop := by rw [← mul_assoc, hb₁.1, hx]
        have h2 : e * y.unop = y.unop := by
          calc e * y.unop = e * (e₂ * y.unop) := by rw [hy]
            _ = y.unop := by rw [← mul_assoc, hb₂.1, hy]
        rw [unop_add, mul_add, h1, h2]
      zero_mem' := ⟨e₀, he₀, by simp⟩
      smul_mem' := by
        rintro r x ⟨e, he, hx⟩
        exact ⟨e, he, by rw [smul_eq_mul, unop_mul, ← mul_assoc, hx]⟩ }
  obtain ⟨f, hf, hfE, hfess⟩ := exists_envelope hcs E
  have hfe : ∀ e ∈ S, f * e = e := fun e he => hfE e ⟨e, he, (hSi e he).eq⟩
  have heA : ∀ e ∈ S, e ∈ A := fun e he => ⟨e, he, (hSi e he).eq⟩
  set q := 1 - f with hq
  have hqf : q * f = 0 := by rw [hq, sub_mul, one_mul, hf.eq, sub_self]
  have hfq : f * q = 0 := by rw [hq, mul_sub, mul_one, hf.eq, sub_self]
  have hqq : q * q = q := hf.one_sub.eq
  have hinj : ∀ x ∈ A, x * f = 0 → x = 0 := by
    rintro x ⟨e, he, hx⟩ h0
    rw [← hx, ← hfe e he, ← mul_assoc, h0, zero_mul]
  -- the graph-complement `M = A (f - q)`
  let M : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R (f - q)) A
  have hM : ∀ z ∈ M, ∃ x ∈ A, z = x * (f - q) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨x, hx, rfl⟩
  have hMq : Disjoint M (Ideal.span {q}) := by
    rw [Submodule.disjoint_def]
    intro z hzM hzq
    obtain ⟨x, hx, rfl⟩ := hM z hzM
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hzq
    have h1 : x * f = 0 := by
      have := congrArg (· * f) hr
      simp only [mul_assoc, hqf, mul_zero, sub_mul, hf.eq, sub_zero] at this
      exact this.symm
    rw [hinj x hx h1, zero_mul]
  obtain ⟨b, hbM, hbq⟩ := FIInjective.exists_mul_of_disjoint hL hMq (Submodule.fg_span_singleton q)
  have hqb : q * b = q := hbq q (Ideal.mem_span_singleton_self q)
  have hxfb : ∀ x ∈ A, x * f * b = x * q := by
    intro x hx
    have h1 := hbM (x * (f - q)) (Submodule.mem_map.mpr ⟨x, hx, by simp⟩)
    rw [mul_sub, sub_mul, sub_eq_zero, mul_assoc x q b, hqb] at h1
    exact h1
  set g := f + f * b * q with hg
  have hfg : f * g = g := by rw [hg, mul_add, ← mul_assoc, ← mul_assoc, hf.eq]
  have hgf : g * f = f := by rw [hg, add_mul, hf.eq, mul_assoc, hqf, mul_zero, add_zero]
  have hgi : IsIdempotentElem g := by
    change g * g = g
    conv_lhs => rw [hg, mul_add, hgf]
    rw [show g * (f * b * q) = g * f * b * q by simp only [mul_assoc], hgf]
  have hgy : ∀ y : R, g * y = y ↔ f * y = y := fun y =>
    ⟨fun h => by rw [← h, ← mul_assoc, hfg], fun h => by rw [← h, ← mul_assoc, hgf]⟩
  have hbelow : ∀ e ∈ S, Below e g := by
    intro e he
    refine ⟨(hgy e).mpr (hfe e he), ?_⟩
    rw [hg, mul_add, ← mul_assoc, ← mul_assoc, hxfb e (heA e he), mul_assoc, hqq, ← mul_add,
      hq, add_sub_cancel, mul_one]
  have hAg : ∀ x ∈ A, x * g = x := by
    rintro x ⟨e, he, hx⟩
    rw [← hx, mul_assoc, (hbelow e he).2]
  -- `A` is essential in `R g`
  have hess : ∀ y : R, y * g = y → y ≠ 0 → ∃ r : R, r * y ≠ 0 ∧ r * y ∈ A := by
    intro y hy hy0
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint (A ⊔ Ideal.span {1 - g}) (Ideal.span {y}) := by
      rw [Submodule.disjoint_def]
      intro z hz hzy
      obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hw
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hzy
      have hy1 : y * (1 - g) = 0 := by rw [mul_sub, mul_one, hy, sub_self]
      have ha1 : a * (1 - g) = 0 := by rw [mul_sub, mul_one, hAg a ha, sub_self]
      have hw0 : w = 0 := by
        have := congrArg (· * (1 - g)) hs
        rw [mul_assoc, hy1, mul_zero, add_mul, ha1, zero_add, ← hr, mul_assoc,
          hgi.one_sub.eq] at this
        rw [← hr]; exact this.symm
      rw [hw0, add_zero] at hs ⊢
      by_contra ha0
      exact hcon s (by rw [hs]; exact ha0) (hs ▸ ha)
    obtain ⟨t, htK, hty⟩ :=
      FIInjective.exists_mul_of_disjoint hL hdisj (Submodule.fg_span_singleton y)
    have hyt : y * t = y := hty y (Ideal.mem_span_singleton_self y)
    have ht1 : (1 - g) * t = 0 :=
      htK _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hgt : g * t = t := by rw [sub_mul, one_mul, sub_eq_zero] at ht1; exact ht1.symm
    have ht0 : t ≠ 0 := fun h => hy0 (by rw [← hyt, h, mul_zero])
    obtain ⟨u, hu0, e, he, hu⟩ := hfess t ((hgy t).mp hgt) ht0
    apply hu0
    rw [unop_op] at hu
    rw [← hu, ← mul_assoc, htK e (Submodule.mem_sup_left (heA e he)), zero_mul]
  refine ⟨g, hgi, hbelow, fun y hy => ?_⟩
  by_contra hyg
  obtain ⟨r, hr0, e, he, hre⟩ := hess (y * g) (by rw [mul_assoc, hgi.eq]) hyg
  apply hr0
  rw [← hre, mul_assoc, mul_assoc, (hbelow e he).1, hy e he, mul_zero]

/-- A nonzero idempotent in `a R` from `I₀` (stated for left ideals). -/
theorem exists_idem_mul (h48 : P_48 R) {a : R} (ha : a ∉ Ring.jacobson R) :
    ∃ d : R, IsIdempotentElem d ∧ (∃ t, d = a * t) ∧ d ≠ 0 := by
  have hI : ¬ (Ideal.span {a} : Ideal R) ≤ Ring.jacobson R := fun h =>
    ha (h (Ideal.mem_span_singleton_self a))
  obtain ⟨e, heI, he, he0⟩ := h48 _ hI
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp heI
  refine ⟨a * (r * a) * r, ?_, ⟨r * a * r, by simp only [mul_assoc]⟩, fun h0 => he0 ?_⟩
  · change a * (r * a) * r * (a * (r * a) * r) = a * (r * a) * r
    calc a * (r * a) * r * (a * (r * a) * r) = a * ((r * a) * (r * a) * (r * a)) * r := by
          simp only [mul_assoc]
      _ = a * (r * a) * r := by rw [he.eq, he.eq]
  · calc r * a = (r * a) * (r * a) * (r * a) := by rw [he.eq, he.eq]
      _ = r * (a * (r * a) * r) * a := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- **Splitting.** With `I₀`, a left ideal maximal disjoint from another is `R s`, `s² = s`. -/
theorem exists_eq_span (hL : P_108.left R) (hcs : P_110.right R) (h48 : P_48 R)
    {C D : Ideal R} (hD : Maximal (fun X : Ideal R => Disjoint C X) D) :
    ∃ s : R, IsIdempotentElem s ∧ D = Ideal.span {s} := by
  let α := {e : R // IsIdempotentElem e ∧ ∀ l ∈ D, l * e = 0}
  let rel : α → α → Prop := fun a b => Below a.val b.val
  have hbound : ∀ c : Set α, IsChain rel c → ∃ ub : α, ∀ a ∈ c, rel a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with hc0 | hcne
    · exact ⟨⟨0, IsIdempotentElem.zero, fun _ _ => mul_zero _⟩, by simp [hc0]⟩
    obtain ⟨g, hg, hbel, hann⟩ := exists_aligned hL hcs (Subtype.val '' c) (hcne.image _)
      (by rintro _ ⟨e, -, rfl⟩; exact e.property.1)
      (by
        rintro _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩
        have hrefl : ∀ e : α, Below e.val e.val := fun e => ⟨e.property.1.eq, e.property.1.eq⟩
        by_cases h12 : e₁ = e₂
        · subst h12; exact ⟨e₁.val, ⟨e₁, h₁, rfl⟩, hrefl e₁, hrefl e₁⟩
        rcases hc h₁ h₂ h12 with h | h
        · exact ⟨e₂.val, ⟨e₂, h₂, rfl⟩, h, hrefl e₂⟩
        · exact ⟨e₁.val, ⟨e₁, h₁, rfl⟩, hrefl e₁, h⟩)
    refine ⟨⟨g, hg, fun l hl => hann l ?_⟩, fun a ha => hbel a.val ⟨a, ha, rfl⟩⟩
    rintro _ ⟨e, -, rfl⟩
    exact e.property.2 l hl
  obtain ⟨⟨g, hg, hDg⟩, hmax⟩ :=
    exists_maximal_of_chains_bounded hbound (fun hab hbc => Below.trans hab hbc)
  set s := 1 - g with hs
  have hsi : IsIdempotentElem s := hg.one_sub
  have hDs : ∀ l ∈ D, l * s = l := fun l hl => by rw [hs, mul_sub, mul_one, hDg l hl, sub_zero]
  have hle : D ≤ Ideal.span {s} := fun l hl =>
    Ideal.mem_span_singleton'.mpr ⟨l, hDs l hl⟩
  refine ⟨s, hsi, le_antisymm hle ?_⟩
  by_contra hnle
  have hnd : ¬ Disjoint C (Ideal.span {s}) := fun h => hnle (hD.2 h hle)
  obtain ⟨x, hxC, hxs, hx0⟩ : ∃ x, x ∈ C ∧ x ∈ Ideal.span {s} ∧ x ≠ 0 := by
    rw [Submodule.disjoint_def] at hnd
    push Not at hnd
    exact hnd
  have hdisj : Disjoint D (Ideal.span {x}) :=
    hD.1.symm.mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hxC)
  obtain ⟨b, hbD, hbx⟩ := FIInjective.exists_mul_of_disjoint hL hdisj (Submodule.fg_span_singleton x)
  have hxb : x * b = x := hbx x (Ideal.mem_span_singleton_self x)
  have hxs' : x * s = x := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxs
    rw [mul_assoc, hsi.eq]
  set a := s * b * s with ha
  have hsa : s * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, hsi.eq]
  have hDa : ∀ l ∈ D, l * a = 0 := fun l hl => by
    rw [ha, ← mul_assoc, ← mul_assoc, hDs l hl, hbD l hl, zero_mul]
  have hxa : x * a = x := by rw [ha, ← mul_assoc, ← mul_assoc, hxs', hxb, hxs']
  have haJ : a ∉ Ring.jacobson R := by
    intro haJ
    have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp haJ (-1)
    apply hx0
    have : x * (1 + -1 * a) = 0 := by rw [mul_add, mul_one, neg_one_mul, mul_neg, hxa, add_neg_cancel]
    simpa using (hu.mul_left_eq_zero).mp this
  obtain ⟨d, hd, ⟨t, rfl⟩, hd0⟩ := exists_idem_mul h48 haJ
  have hsd : s * (a * t) = a * t := by rw [← mul_assoc, hsa]
  have hDd : ∀ l ∈ D, l * (a * t) = 0 := fun l hl => by rw [← mul_assoc, hDa l hl, zero_mul]
  set d := a * t with hdd
  have hgd : g * d = 0 := by
    rw [← hsd, ← mul_assoc, hs, mul_sub, mul_one, hg.eq, sub_self, zero_mul]
  have hsg : s * g = 0 := by rw [hs, sub_mul, one_mul, hg.eq, sub_self]
  have hds0 : d * s ≠ 0 := fun h => hd0 (by
    calc d = d * d := hd.eq.symm
      _ = d * s * d := by rw [mul_assoc d s d, hsd]
      _ = 0 := by rw [h, zero_mul])
  set h := g + d * s with hh
  have hhi : IsIdempotentElem h := by
    change (g + d * s) * (g + d * s) = g + d * s
    rw [add_mul, mul_add, mul_add, hg.eq, ← mul_assoc, hgd, zero_mul, mul_assoc, hsg, mul_zero,
      show d * s * (d * s) = d * (s * d) * s by simp only [mul_assoc], hsd, hd.eq]
    abel
  have hDh : ∀ l ∈ D, l * h = 0 := fun l hl => by
    rw [hh, mul_add, hDg l hl, ← mul_assoc, hDd l hl, zero_mul, add_zero]
  have hgh : Below g h := ⟨by rw [hh, add_mul, hg.eq, mul_assoc, hsg, mul_zero, add_zero],
    by rw [hh, mul_add, hg.eq, ← mul_assoc, hgd, zero_mul, add_zero]⟩
  have hhg := hmax ⟨h, hhi, hDh⟩ hgh
  apply hds0
  have h1 : g * h = h := hhg.1
  rw [hh, mul_add, hg.eq, ← mul_assoc, hgd, zero_mul, add_zero] at h1
  simpa using h1.symm

/-- **Left FI ∧ right CS ∧ `I₀` ⟹ left CS.** -/
theorem isCSRing (hL : P_108.left R) (hcs : P_110.right R) (h48 : P_48 R) : IsCSRing R := by
  intro N
  obtain ⟨C, hCmax⟩ := exists_maximal_disjoint (M := R) N
  obtain ⟨D, hND, hDmax⟩ := exists_maximal_disjoint_of_le (a := N) (b := C) hCmax.1.symm
  obtain ⟨s, hs, rfl⟩ := exists_eq_span hL hcs h48 hDmax
  refine ⟨Ideal.span {s}, ⟨Ideal.span {1 - s}, isCompl_span_singleton_idempotent hs⟩, ?_⟩
  exact isEssentialIn_of_disjoint_of_isEssential_sup
    (isEssential_sup_of_maximal_disjoint hCmax) hND hDmax.1

/-- **Left FI ∧ right CS ∧ `I₀` ⟹ left continuous.** -/
theorem p92_left (hL : P_108.left R) (hcs : P_110.right R) (h48 : P_48 R) : P_92.left R :=
  (p92_left_iff R).mpr ⟨isCSRing hL hcs h48, isC2Ring_of_P_95_left (T_160 hL)⟩

/-- **Left FI ∧ right CS ∧ `Z(R_R) ⊆ J` ⟹ `I₀`.**  The hypothesis `hZ` says that every *right
singular* element `c` (one whose right annihilator is essential: every `y ≠ 0` has `y t ≠ 0` with
`c y t = 0`) lies in the Jacobson radical. -/
theorem p48_of_rightSingular_le_jacobson (hL : P_108.left R) (hcs : P_110.right R)
    (hZ : ∀ c : R, (∀ y : R, y ≠ 0 → ∃ t, y * t ≠ 0 ∧ c * (y * t) = 0) →
      c ∈ Ring.jacobson R) :
    P_48 R := by
  refine FIIZero.p48_of_forall fun a ha => ?_
  by_contra hno
  push Not at hno
  obtain ⟨c, ⟨s, hcs'⟩, -, hcJ, hc1, -⟩ := FISemilocal.exists_shift_of_not_mem hL ha
  obtain ⟨x, hx⟩ := (P_95_iff R).mp (T_160 hL) (c * c) c fun y hy =>
    hc1 y (by rw [mul_assoc]; exact hy)
  have hcz : c * (c * x) = c := by rw [← mul_assoc, ← hx]
  set z := c * x with hz
  obtain ⟨f, hf, hfE, hfess⟩ := exists_envelope hcs (Ideal.span {op (1 - z)})
  have hf1 : f = 1 := by
    set k := 1 - f with hk
    have hki : IsIdempotentElem k := hf.one_sub
    have hkz : k * (1 - z) = 0 := by
      rw [hk, sub_mul, one_mul, hfE _ (Ideal.mem_span_singleton_self _), sub_self]
    have hkz' : k * z = k := by rw [mul_sub, mul_one, sub_eq_zero] at hkz; exact hkz.symm
    have hzk : IsIdempotentElem (z * k) := by
      change z * k * (z * k) = z * k
      rw [show z * k * (z * k) = z * (k * z) * k by simp only [mul_assoc], hkz', mul_assoc, hki.eq]
    have h0 := hno _ hzk ⟨s * x * k, by rw [hz, hcs']; simp only [mul_assoc]⟩
    have : k = 0 := by
      calc k = k * k := hki.eq.symm
        _ = k * z * k := by rw [hkz']
        _ = 0 := by rw [mul_assoc, h0, mul_zero]
    rw [hk, sub_eq_zero] at this
    exact this.symm
  refine hcJ (hZ c fun y hy0 => ?_)
  obtain ⟨t, ht0, hmem⟩ := hfess y (by rw [hf1, one_mul]) hy0
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  have hu' : y * t = (1 - z) * u.unop := by simpa using (congrArg unop hu).symm
  exact ⟨t, ht0, by rw [hu', ← mul_assoc, mul_sub, mul_one, hcz, sub_self, zero_mul]⟩

/-- **Right co-Hopfian ⟹ `Z(R_R) ⊆ J`**: if `r(c)` is essential, every `1 + r c` has zero right
annihilator (`(1 + r c) y = 0`, `y ≠ 0` ⟹ `y t = -r c y t = 0` for a suitable `y t ≠ 0`), hence is a
unit. -/
theorem mem_jacobson_of_rightSingular_of_P_83_right (h83 : P_83.right R) {c : R}
    (hc : ∀ y : R, y ≠ 0 → ∃ t, y * t ≠ 0 ∧ c * (y * t) = 0) : c ∈ Ring.jacobson R := by
  have hco : ∀ w : R, (∀ y : R, w * y = 0 → y = 0) → IsUnit w := fun w hw =>
    isUnit_op.mp (h83 (op w) fun y hy => unop_injective (hw y.unop (by simpa using congrArg unop hy)))
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun r => hco _ fun y hy => ?_
  by_contra hy0
  obtain ⟨t, ht0, hcy⟩ := hc y hy0
  apply ht0
  have : y = -(r * c * y) := by
    rw [add_mul, one_mul, add_eq_zero_iff_eq_neg] at hy; exact hy
  rw [this, neg_mul, neg_eq_zero, mul_assoc, mul_assoc, hcy, mul_zero]

/-- **Left FI ∧ right CS ∧ right co-Hopfian ⟹ `I₀`.** -/
theorem p48_of_P_83_right (hL : P_108.left R) (hcs : P_110.right R) (h83 : P_83.right R) :
    P_48 R :=
  p48_of_rightSingular_le_jacobson hL hcs fun _ hc =>
    mem_jacobson_of_rightSingular_of_P_83_right h83 hc

end FIRightCS

end DartLean
