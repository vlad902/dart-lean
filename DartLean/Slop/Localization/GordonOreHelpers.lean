module

public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.Matrix.CornerMorita

@[expose] public section

namespace DartLean

/-! # Gordon's theorem: left semihereditary + finite left uniform dimension ⟹ left Ore

Chatters–Hajarnavis, *Rings with Chain Conditions* (Pitman RNM 44, 1980), Theorem 8.13 (Gordon),
in the special case used by `T_100756`, read on the left.  The route avoids the prime radical:

* `hasFiniteUniformDimension_corner` — a corner `eRe` of a left semihereditary ring of finite left
  uniform dimension has finite left uniform dimension (`eq_zero_of_mem_span_inf` is the splitting
  argument behind it);
* `Tri.isLeftOreRing` — if `e R (1 - e) = 0` and both corners are left Ore, so is `R`
  (`Tri.mul_e_eq_zero` and `Tri.exists_mul_eq` are the torsion-freeness and divisibility of
  `(1-e)Re` over regular elements of `eRe`);
* `semiprime_of_forall_tri` — a left p.p. orthogonally finite ring with no proper idempotent `e`
  satisfying `e R (1 - e) = 0` is semiprime;
* `isLeftOreRing_of_orthBound` — the induction over corner rings on a bound for orthogonal
  families of idempotents (`OrthBoundUnder`), with Goldie's theorem as the base case.
-/

namespace GordonOre

universe u

variable {R : Type u} [Ring R]

/-! ## Bounds on orthogonal families of idempotents -/

/-- Every orthogonal family of nonzero idempotents lying in the corner `g R g` has at most `k`
members. -/
def OrthBoundUnder (g : R) (k : ℕ) : Prop :=
  ∀ (j : ℕ) (h : Fin j → R), OrthogonalIdempotents h → (∀ i, h i ≠ 0) →
    (∀ i, g * h i = h i ∧ h i * g = h i) → j ≤ k

theorem orthogonalIdempotents_cons {j : ℕ} {p : R} {h : Fin j → R} (hp : IsIdempotentElem p)
    (hh : OrthogonalIdempotents h) (h1 : ∀ i, p * h i = 0) (h2 : ∀ i, h i * p = 0) :
    OrthogonalIdempotents (Fin.cons p h : Fin (j + 1) → R) := by
  refine ⟨fun i => ?_, fun i i' hii' => ?_⟩
  · cases i using Fin.cases with
    | zero => simpa using hp
    | succ i => simpa using hh.idem i
  · cases i using Fin.cases with
    | zero =>
      cases i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa using h1 i'
    | succ i =>
      cases i' using Fin.cases with
      | zero => simpa using h2 i
      | succ i' => simpa using hh.ortho (fun h => hii' (by rw [h]))

/-- Splitting a nonzero idempotent `p` off `g` lowers the bound. -/
theorem OrthBoundUnder.sub {g p : R} {k : ℕ} (hb : OrthBoundUnder g (k + 1))
    (hg : IsIdempotentElem g) (hp : IsIdempotentElem p) (hp0 : p ≠ 0) (hgp : g * p = p)
    (hpg : p * g = p) : OrthBoundUnder (g - p) k := by
  intro j h hh h0 hsub
  have hpg' : p * (g - p) = 0 := by rw [mul_sub, hpg, hp.eq, sub_self]
  have hgp' : (g - p) * p = 0 := by rw [sub_mul, hgp, hp.eq, sub_self]
  have key := hb (j + 1) (Fin.cons p h) (orthogonalIdempotents_cons hp hh
    (fun i => by rw [← (hsub i).1, ← mul_assoc, hpg', zero_mul])
    (fun i => by rw [← (hsub i).2, mul_assoc, hgp', mul_zero]))
    (fun i => by
      cases i using Fin.cases with
      | zero => simpa using hp0
      | succ i => simpa using h0 i)
    (fun i => by
      cases i using Fin.cases with
      | zero => simpa using ⟨hgp, hpg⟩
      | succ i =>
        simp only [Fin.cons_succ]
        constructor
        · rw [← (hsub i).1, ← mul_assoc, mul_sub, hg.eq, hgp]
        · rw [← (hsub i).2, mul_assoc, sub_mul, hg.eq, hpg])
  omega

theorem OrthBoundUnder.eq_zero {g : R} (hb : OrthBoundUnder g 0) (hg : IsIdempotentElem g) :
    g = 0 := by
  by_contra h0
  have := hb 1 (fun _ => g) ⟨fun _ => hg, fun i i' hii' => absurd (Subsingleton.elim i i') hii'⟩
    (fun _ => h0) (fun _ => ⟨hg.eq, hg.eq⟩)
  omega

/-! ## The triangular step

Throughout, `e` and `f = 1 - e` are idempotents with `e R f = 0`, so that `R` is the
lower-triangular ring `[[eRe, 0], [fRe, fRf]]`. -/

/-- `e`, `f` are complementary idempotents with `e R f = 0`. -/
structure Tri (e f : R) : Prop where
  he : IsIdempotentElem e
  hf : IsIdempotentElem f
  ef : e * f = 0
  fe : f * e = 0
  sum : e + f = 1
  tri : ∀ r : R, e * r * f = 0

namespace Tri

variable {e f : R} (H : Tri e f)
include H

theorem e_mul (x : R) : e * x = e * x * e := by
  calc e * x = e * x * (e + f) := by rw [H.sum, mul_one]
    _ = e * x * e := by rw [mul_add, H.tri, add_zero]

theorem mul_f (x : R) : x * f = f * x * f := by
  calc x * f = (e + f) * x * f := by rw [H.sum, one_mul]
    _ = f * x * f := by rw [add_mul, add_mul, H.tri, zero_add]

theorem decomp (x : R) : x = e * x * e + f * x * e + f * x * f := by
  have : x = (e + f) * x * (e + f) := by rw [H.sum, one_mul, mul_one]
  conv_lhs => rw [this]
  rw [add_mul, add_mul, mul_add, mul_add, H.tri]
  abel

theorem split (x : R) : x = x * e + x * f := by rw [← mul_add, H.sum, mul_one]

theorem ef' (x : R) : e * (f * x) = 0 := by rw [← mul_assoc, H.ef, zero_mul]
theorem fe' (x : R) : f * (e * x) = 0 := by rw [← mul_assoc, H.fe, zero_mul]
theorem ee' (x : R) : e * (e * x) = e * x := by rw [← mul_assoc, H.he.eq]
theorem ff' (x : R) : f * (f * x) = f * x := by rw [← mul_assoc, H.hf.eq]
theorem tri' (r : R) : e * (r * f) = 0 := by rw [← mul_assoc, H.tri]
theorem tri'' (r x : R) : e * (r * (f * x)) = 0 := by
  rw [← mul_assoc r, ← mul_assoc, ← mul_assoc e r f, H.tri, zero_mul]

end Tri

/-- **(T2a)** If `γ ∈ eRe` is left cancellable in `eRe` then `l_R(γ) ⊆ R f`. -/
theorem Tri.mul_e_eq_zero {e f : R} (H : Tri e f) (hrick : IsLeftRickartRing R) {γ : R}
    (hγe : e * γ = γ) (hcanc : ∀ y, e * y = y → y * e = y → y * γ = 0 → y = 0) {y : R}
    (hy : y * γ = 0) : y * e = 0 := by
  obtain ⟨h, hh, hiff⟩ := hrick γ
  have hfγ : f * γ = 0 := by rw [← hγe, ← mul_assoc, H.fe, zero_mul]
  have hfh : f * h = f := (hiff _).mp hfγ
  have hhγ : h * γ = 0 := (hiff h).mpr hh.eq
  have hehe : e * h * e = 0 := by
    refine hcanc _ (by rw [← mul_assoc, ← mul_assoc, H.he.eq])
      (by rw [mul_assoc, H.he.eq]) ?_
    rw [mul_assoc, hγe, mul_assoc, hhγ, mul_zero]
  have hyh : y * h = y := (hiff y).mp hy
  have hsplit : h * e = e * h * e + f * h * e := by
    rw [← add_mul, ← add_mul, H.sum, one_mul]
  rw [← hyh, mul_assoc, hsplit, hehe, zero_add, hfh, H.fe, mul_zero]

/-- **(T2b)** If `γ ∈ eRe` is left cancellable in `eRe`, then `fRe = (fRe) γ`; proved for `g m`
with `g ≤ f` idempotent by induction on the orthogonal bound of `g`. -/
theorem Tri.exists_mul_eq {e f : R} (H : Tri e f) (hrick : IsLeftRickartRing R)
    (hF1 : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R) {γ : R}
    (hγe : e * γ = γ) (hγe' : γ * e = γ)
    (hcanc : ∀ y, e * y = y → y * e = y → y * γ = 0 → y = 0) :
    ∀ (k : ℕ) (g : R), IsIdempotentElem g → f * g = g → g * f = g → OrthBoundUnder g k →
      ∀ m : R, f * m = m → m * e = m → ∃ m' : R, f * m' = m' ∧ m' * e = m' ∧ g * m = m' * γ := by
  intro k
  induction k with
  | zero =>
    intro g hg _ _ hb m _ _
    refine ⟨0, by simp, by simp, ?_⟩
    rw [hb.eq_zero hg, zero_mul, zero_mul]
  | succ k ih =>
    intro g hg hfg hgf hb m hfm hme
    by_cases hg0 : g = 0
    · exact ⟨0, by simp, by simp, by rw [hg0, zero_mul, zero_mul]⟩
    have heg : e * g = 0 := by rw [← hfg, ← mul_assoc, H.ef, zero_mul]
    have hge : g * e = 0 := by rw [← hgf, mul_assoc, H.fe, mul_zero]
    have hem : e * m = 0 := by rw [← hfm, ← mul_assoc, H.ef, zero_mul]
    have hγf : γ * f = 0 := by rw [← hγe', mul_assoc, H.ef, mul_zero]
    have hmf : m * f = 0 := by rw [← hme, mul_assoc, H.ef, mul_zero]
    set b := γ + m + (f - g) with hb_def
    have hbg : b * g = 0 := by
      rw [hb_def, add_mul, add_mul, sub_mul, hfg, hg.eq, sub_self, add_zero,
        ← hγe', mul_assoc, heg, mul_zero, zero_add, ← hme, mul_assoc, heg, mul_zero]
    have hnot : ¬ ∀ x : R, x * b = 0 → x = 0 := fun hl =>
      hg0 ((mem_nonZeroDivisors_iff.mp (hF1 b hl)).1 g hbg)
    push Not at hnot
    obtain ⟨y, hyb, hy0⟩ := hnot
    obtain ⟨h, hh, hiff⟩ := hrick b
    have hhb : h * b = 0 := (hiff h).mpr hh.eq
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← (hiff y).mp hyb, mul_zero])
    -- `e h = 0`
    have heh : e * h = 0 := by
      have h1 : e * h * e * b = e * h * e * γ := by
        rw [hb_def, mul_add, mul_add, mul_sub, mul_assoc (e * h) e m, hem,
          mul_assoc (e * h) e f, H.ef, mul_assoc (e * h) e g, heg]
        simp
      have h2 : e * h * e * b = 0 := by rw [← H.e_mul h, mul_assoc, hhb, mul_zero]
      have h3 : e * h * e = 0 := hcanc _ (by rw [← mul_assoc, ← mul_assoc, H.he.eq])
        (by rw [mul_assoc, H.he.eq]) (h1 ▸ h2)
      rw [H.e_mul h, h3]
    have hfh : f * h = h :=
      calc f * h = e * h + f * h := by rw [heh, zero_add]
        _ = h := by rw [← add_mul, H.sum, one_mul]
    -- `h = h e + h f`, with `h e ∈ fRe` and `t = h f ∈ fRf`
    have hhfg : h * f = h * g := by
      have : h * b * f = 0 := by rw [hhb, zero_mul]
      rw [hb_def, mul_add, mul_add, add_mul, add_mul, mul_assoc h γ f, hγf, mul_assoc h m f, hmf,
        mul_zero, zero_add, zero_add, mul_assoc, sub_mul, H.hf.eq, hgf] at this
      rwa [mul_sub, sub_eq_zero] at this
    have hkey : h * e * γ + h * f * m = 0 := by
      have : h * b * e = 0 := by rw [hhb, zero_mul]
      rw [hb_def, mul_add, mul_add, add_mul, add_mul, mul_assoc h γ e, hγe', mul_assoc h m e, hme,
        mul_assoc h (f - g) e, sub_mul, H.fe, hge, sub_self, mul_zero, add_zero] at this
      rwa [mul_assoc h e γ, hγe, mul_assoc h f m, hfm]
    have hhfh : h * f * h = h := by
      have h1 : h * e * h = 0 :=
        calc h * e * h = h * e * (f * h) := by rw [hfh]
          _ = 0 := by rw [← mul_assoc, mul_assoc h e f, H.ef, mul_zero, zero_mul]
      calc h * f * h = h * e * h + h * f * h := by rw [h1, zero_add]
        _ = h := by rw [← add_mul, ← mul_add, H.sum, mul_one, hh.eq]
    have htg : h * f * g = h * f := by rw [mul_assoc, hfg, hhfg]
    have htt : h * f * (h * f) = h * f := by rw [← mul_assoc, hhfh]
    have htμ : h * f * (h * e) = h * e := by rw [← mul_assoc, hhfh]
    -- the idempotent `p = g t ≤ g`
    set p := g * (h * f) with hp_def
    have hpp : IsIdempotentElem p := by
      change g * (h * f) * (g * (h * f)) = g * (h * f)
      rw [mul_assoc, ← mul_assoc (h * f) g, htg, htt]
    have hgp : g * p = p := by rw [hp_def, ← mul_assoc, hg.eq]
    have hpg : p * g = p := by rw [hp_def, mul_assoc, htg]
    have hp0 : p ≠ 0 := by
      intro hp0
      have ht0 : h * f = 0 := by
        have : h * f = h * f * p := by rw [hp_def, ← mul_assoc, htg, htt]
        rw [this, hp0, mul_zero]
      apply hh0
      rw [H.split h, ← htμ, ht0, zero_mul, zero_add]
    -- `p m ∈ (fRe) γ`
    have hpm : p * m = (-(g * (h * e))) * γ := by
      rw [hp_def, mul_assoc, eq_neg_of_add_eq_zero_right hkey, neg_mul, mul_neg]
      simp only [mul_assoc]
    -- induction on `g - p`
    obtain ⟨m₂, hfm₂, hm₂e, hm₂⟩ := ih (g - p)
      (by
        change (g - p) * (g - p) = g - p
        rw [sub_mul, mul_sub, mul_sub, hg.eq, hgp, hpg, hpp.eq]; abel)
      (by rw [mul_sub, hfg, hp_def, ← mul_assoc, hfg])
      (by rw [sub_mul, hgf, hp_def, mul_assoc, mul_assoc, H.hf.eq])
      (hb.sub hg hpp hp0 hgp hpg) m hfm hme
    refine ⟨-(g * (h * e)) + m₂, ?_, ?_, ?_⟩
    · rw [mul_add, hfm₂, mul_neg, ← mul_assoc, hfg]
    · rw [add_mul, hm₂e, neg_mul, mul_assoc, mul_assoc, H.he.eq]
    · rw [add_mul, ← hpm, ← hm₂, ← add_mul, add_sub_cancel]

/-- `c` is regular inside the corner `eRe`. -/
def CornerReg (e c : R) : Prop :=
  e * c = c ∧ c * e = c ∧ (∀ y, e * y = y → y * e = y → y * c = 0 → y = 0) ∧
    (∀ y, e * y = y → y * e = y → c * y = 0 → y = 0)

/-- The left Ore condition inside the corner `eRe`. -/
def CornerOre (e : R) : Prop :=
  ∀ x c, e * x = x → x * e = x → CornerReg e c →
    ∃ u v, CornerReg e u ∧ e * v = v ∧ v * e = v ∧ u * x = v * c

/-- **(T2b)** at `g = f`: `fRe = (fRe) γ`. -/
theorem Tri.exists_mul_eq' {e f : R} (H : Tri e f) (hrick : IsLeftRickartRing R)
    (hF1 : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R) {k : ℕ}
    (hbf : OrthBoundUnder f k) {γ : R} (hγe : e * γ = γ) (hγe' : γ * e = γ)
    (hcanc : ∀ y, e * y = y → y * e = y → y * γ = 0 → y = 0) {m : R} (hfm : f * m = m)
    (hme : m * e = m) : ∃ m' : R, f * m' = m' ∧ m' * e = m' ∧ m = m' * γ := by
  obtain ⟨m', h1, h2, h3⟩ :=
    H.exists_mul_eq hrick hF1 hγe hγe' hcanc k f H.hf H.hf.eq H.hf.eq hbf m hfm hme
  exact ⟨m', h1, h2, by rw [← h3, hfm]⟩

/-- **The triangular step**: if both corners `eRe` and `fRf` are left Ore then so is `R`. -/
theorem Tri.isLeftOreRing {e f : R} (H : Tri e f) (hrick : IsLeftRickartRing R)
    (hF1 : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R) {k : ℕ}
    (hbf : OrthBoundUnder f k) (hA : CornerOre e) (hB : CornerOre f) : IsLeftOreRing R := by
  intro x c hc
  have hcl := (mem_nonZeroDivisors_iff.mp hc).1
  have hcr := (mem_nonZeroDivisors_iff.mp hc).2
  -- absorption rules
  have absE : ∀ y z, y * e = y → y * z = y * (e * z * e) := fun y z hy => by
    rw [← H.e_mul z, ← mul_assoc, hy]
  have absF : ∀ y z, y * f = y → y * z = y * (f * z * e) + y * (f * z * f) := fun y z hy => by
    rw [← mul_add, ← mul_add, H.sum, mul_one, ← mul_assoc, hy]
  -- `γ = e c e` is regular in `eRe`
  have hγ1 : e * (e * c * e) = e * c * e := by rw [← mul_assoc, ← mul_assoc, H.he.eq]
  have hγ2 : e * c * e * e = e * c * e := by rw [mul_assoc, H.he.eq]
  have hγl : ∀ y, e * y = y → y * e = y → y * (e * c * e) = 0 → y = 0 := fun y _ hye hy =>
    hcr y (by rw [absE y c hye, hy])
  have hγ : CornerReg e (e * c * e) := by
    refine ⟨hγ1, hγ2, hγl, fun z hez _ hz => ?_⟩
    have hreg : e * c * e + f ∈ nonZeroDivisors R := by
      refine hF1 _ fun y hy => ?_
      have h1 : y * (e * c * e) = 0 := by
        have := congrArg (· * e) hy
        simp only [add_mul, mul_add, mul_assoc, H.he.eq, H.fe, zero_mul, mul_zero, add_zero] at this
        simpa only [mul_assoc] using this
      have hye : y * e = 0 := H.mul_e_eq_zero hrick hγ1 hγl h1
      have hyf : y * f = 0 := by
        have := congrArg (· * f) hy
        simpa only [add_mul, mul_add, mul_assoc, H.hf.eq, H.ef, zero_mul, mul_zero, zero_add]
          using this
      rw [H.split y, hye, hyf, add_zero]
    have := (mem_nonZeroDivisors_iff.mp hreg).1 z
    apply this
    rw [add_mul, hz, zero_add, ← hez, ← mul_assoc, H.fe, zero_mul]
  have cE : ∀ z, e * (e * z * e) = e * z * e ∧ e * z * e * e = e * z * e := fun z =>
    ⟨by rw [← mul_assoc, ← mul_assoc, H.he.eq], by rw [mul_assoc, H.he.eq]⟩
  have cF : ∀ z, f * (f * z * f) = f * z * f ∧ f * z * f * f = f * z * f := fun z =>
    ⟨by rw [← mul_assoc, ← mul_assoc, H.hf.eq], by rw [mul_assoc, H.hf.eq]⟩
  -- (T2b) for `γ`
  have T2b : ∀ {m : R}, f * m = m → m * e = m → ∃ m' : R, f * m' = m' ∧ m' * e = m' ∧
      m = m' * (e * c * e) := fun hfm hme =>
    H.exists_mul_eq' hrick hF1 hbf hγ.1 hγ.2.1 hγ.2.2.1 hfm hme
  -- `δ = f c f` is regular in `fRf`
  have hδ : CornerReg f (f * c * f) := by
    refine ⟨(cF c).1, (cF c).2, fun y hfy hyf hy => ?_, fun z hfz _ hz => ?_⟩
    · obtain ⟨m, _, hme, hm⟩ := T2b (m := y * (f * c * e)) (by rw [← mul_assoc, hfy])
        (by rw [mul_assoc, mul_assoc, H.he.eq])
      have h1 : (y - m) * c = 0 := by
        rw [sub_mul, absF y c hyf, hy, add_zero, absE m c hme, ← hm, sub_self]
      have h2 : y = m := sub_eq_zero.mp (hcr _ h1)
      rw [← hyf, h2, ← hme, mul_assoc, H.ef, mul_zero]
    · apply hcl z
      rw [← hfz, ← mul_assoc, H.mul_f, hz]
  -- the Ore data in the two corners
  obtain ⟨d₁, y₁, hd₁, hey₁, hy₁e, h₁⟩ := hA (e * x * e) (e * c * e) (cE x).1 (cE x).2 hγ
  obtain ⟨d₃, y₃, hd₃, hfy₃, hy₃f, h₃⟩ := hB (f * x * f) (f * c * f) (cF x).1 (cF x).2 hδ
  obtain ⟨y₂, _, hy₂e, h₂⟩ := T2b (m := d₃ * (f * x * e) - y₃ * (f * c * e))
    (by rw [mul_sub, ← mul_assoc f d₃, ← mul_assoc f y₃, hd₃.1, hfy₃])
    (by simp only [sub_mul, mul_assoc, H.he.eq])
  refine ⟨d₁ + d₃, y₁ + y₂ + y₃, ?_, ?_⟩
  · have hd₃e : d₃ * e = 0 := by rw [← hd₃.2.1, mul_assoc, H.fe, mul_zero]
    have hd₁f : d₁ * f = 0 := by rw [← hd₁.2.1, mul_assoc, H.ef, mul_zero]
    refine hF1 _ fun y hy => ?_
    have ha : y * d₁ = 0 := by
      have := congrArg (· * e) hy
      simpa only [mul_add, add_mul, mul_assoc, hd₁.2.1, hd₃e, mul_zero, add_zero, zero_mul]
        using this
    have hb : y * d₃ = 0 := by
      have := congrArg (· * f) hy
      simpa only [mul_add, add_mul, mul_assoc, hd₃.2.1, hd₁f, mul_zero, zero_add, zero_mul]
        using this
    have hye : y * e = 0 := H.mul_e_eq_zero hrick hd₁.1 hd₁.2.2.1 ha
    have hfyf : f * y * f = 0 := hd₃.2.2.1 _ (cF y).1 (cF y).2
      (by rw [mul_assoc, hd₃.1, mul_assoc, hb, mul_zero])
    rw [H.split y, hye, H.mul_f, hfyf, add_zero]
  · calc (d₁ + d₃) * x = d₁ * (e * x * e) + (d₃ * (f * x * e) + d₃ * (f * x * f)) := by
          rw [add_mul, ← absE d₁ x hd₁.2.1, ← absF d₃ x hd₃.2.1]
      _ = y₁ * (e * c * e) + (y₂ * (e * c * e) + y₃ * (f * c * e) + y₃ * (f * c * f)) := by
          rw [h₁, h₃, ← h₂]; abel
      _ = (y₁ + y₂ + y₃) * c := by
          rw [add_mul, add_mul, absE y₁ c hy₁e, absE y₂ c hy₂e, absF y₃ c hy₃f]; abel

/-! ## Corner rings as types -/

section CornerType

variable {e : R} (he : IsIdempotentElem e)

/-- An element of `R` lying in `eRe`, as an element of the corner ring. -/
def toCorner (x : R) (h1 : e * x = x) (h2 : x * e = x) : he.Corner :=
  ⟨x, (Subsemigroup.mem_corner_iff he).mpr ⟨h1, h2⟩⟩

theorem cornerReg_of_mem {c : he.Corner} (hc : c ∈ nonZeroDivisors he.Corner) :
    CornerReg e c.val := by
  refine ⟨Corner.mul_val he c, Corner.val_mul he c, fun y h1 h2 hy => ?_, fun y h1 h2 hy => ?_⟩
  · have := (mem_nonZeroDivisors_iff.mp hc).2 (toCorner he y h1 h2) (Subtype.ext hy)
    exact congrArg Subtype.val this
  · have := (mem_nonZeroDivisors_iff.mp hc).1 (toCorner he y h1 h2) (Subtype.ext hy)
    exact congrArg Subtype.val this

theorem mem_of_cornerReg {c : R} (hc : CornerReg e c) :
    toCorner he c hc.1 hc.2.1 ∈ nonZeroDivisors he.Corner := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => Subtype.ext ?_, fun z hz => Subtype.ext ?_⟩
  · exact hc.2.2.2 z.val (Corner.mul_val he z) (Corner.val_mul he z) (congrArg Subtype.val hz)
  · exact hc.2.2.1 z.val (Corner.mul_val he z) (Corner.val_mul he z) (congrArg Subtype.val hz)

/-- The left Ore condition of the corner ring, read inside `R`. -/
theorem cornerOre_of_isLeftOreRing (h : IsLeftOreRing he.Corner) : CornerOre e := by
  intro x c hx1 hx2 hc
  obtain ⟨u, v, hu, huv⟩ := h (toCorner he x hx1 hx2) (toCorner he c hc.1 hc.2.1)
    (mem_of_cornerReg he hc)
  exact ⟨u.val, v.val, cornerReg_of_mem he hu, Corner.mul_val he v, Corner.val_mul he v,
    congrArg Subtype.val huv⟩

/-- An orthogonal bound passes to the corner `eRe` with one less, as long as `1 - e ≠ 0`. -/
theorem orthBound_corner {n : ℕ} (hb : OrthBoundUnder (1 : R) (n + 1)) (he1 : (1 : R) - e ≠ 0) :
    OrthBoundUnder (1 : he.Corner) n := by
  intro j h horth h0 _
  have key := hb (j + 1) (Fin.cons (1 - e) (fun i => (h i).val))
    (orthogonalIdempotents_cons he.one_sub
      ⟨fun i => congrArg Subtype.val (horth.idem i).eq,
        fun i i' hii' => congrArg Subtype.val (horth.ortho hii')⟩
      (fun i => by rw [sub_mul, one_mul, Corner.mul_val he, sub_self])
      (fun i => by rw [mul_sub, mul_one, Corner.val_mul he, sub_self]))
    (fun i => by
      cases i using Fin.cases with
      | zero => simpa using he1
      | succ i => simpa using fun hz => h0 i (Subtype.ext hz))
    (fun _ => ⟨one_mul _, mul_one _⟩)
  omega

end CornerType

/-! ## Finite uniform dimension passes to corners of left semihereditary rings -/

/-- **The splitting lemma.**  Let `P₁ = R G₁`, `P₂ = R G₂` be left ideals generated by elements of
`eR`, with `P₁ + P₂` projective, and suppose `e (P₁ ∩ P₂) = 0`.  Then `P₁ ∩ P₂ = 0`: the kernel
of `P₁ ⊕ P₂ ↠ P₁ + P₂` is a direct summand killed by `e`, hence a quotient of `P₁ ⊕ P₂` that is
killed on the generators. -/
theorem eq_zero_of_mem_span_inf {e : R} {G₁ G₂ : Set R}
    (hG₁ : ∀ g ∈ G₁, e * g = g) (hG₂ : ∀ g ∈ G₂, e * g = g)
    (hproj : Module.Projective R ↥(Submodule.span R G₁ ⊔ Submodule.span R G₂))
    (hdisj : ∀ x ∈ Submodule.span R G₁, x ∈ Submodule.span R G₂ → e * x = 0)
    {x : R} (hx₁ : x ∈ Submodule.span R G₁) (hx₂ : x ∈ Submodule.span R G₂) : x = 0 := by
  set P₁ := Submodule.span R G₁
  set P₂ := Submodule.span R G₂
  let φ : (↥P₁ × ↥P₂) →ₗ[R] ↥(P₁ ⊔ P₂) :=
    LinearMap.coprod (Submodule.inclusion le_sup_left) (Submodule.inclusion le_sup_right)
  have hφ : ∀ v, (φ v : R) = (v.1 : R) + v.2 := fun _ => rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext rfl⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hsurj
  let ρ : (↥P₁ × ↥P₂) →ₗ[R] (↥P₁ × ↥P₂) := LinearMap.id - σ ∘ₗ φ
  have hρ : ∀ v, ρ v = v - σ (φ v) := fun _ => rfl
  have hφρ : ∀ v, φ (ρ v) = 0 := fun v => by
    rw [hρ, map_sub, ← LinearMap.comp_apply φ σ, hσ, LinearMap.id_apply, sub_self]
  -- an element of the kernel of `φ` is killed by `e`
  have hker : ∀ w : ↥P₁ × ↥P₂, φ w = 0 → e • w = w → w = 0 := by
    intro w hw hew
    have hsum : (w.1 : R) + w.2 = 0 := by rw [← hφ, hw]; rfl
    have hneg : (w.1 : R) = -w.2 := eq_neg_of_add_eq_zero_left hsum
    have h1 : e * (w.1 : R) = 0 := hdisj _ w.1.property (by rw [hneg]; exact neg_mem w.2.property)
    have h1' : (w.1 : R) = 0 := by
      rw [← h1]; exact (congrArg (fun v : ↥P₁ × ↥P₂ => (v.1 : R)) hew).symm
    have h2' : (w.2 : R) = 0 := by rw [← neg_eq_zero, ← hneg, h1']
    exact Prod.ext (Subtype.ext h1') (Subtype.ext h2')
  have hgen₁ : ∀ a (ha : a ∈ P₁), ρ (⟨a, ha⟩, 0) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem g hg =>
      refine hker _ (hφρ _) ?_
      have hv : e • ((⟨g, Submodule.subset_span hg⟩, 0) : ↥P₁ × ↥P₂) =
          (⟨g, Submodule.subset_span hg⟩, 0) :=
        Prod.ext (Subtype.ext (hG₁ g hg)) (smul_zero e)
      rw [← map_smul, hv]
    | zero => exact (congrArg ρ (Prod.ext rfl rfl : ((⟨0, _⟩, 0) : ↥P₁ × ↥P₂) = 0)).trans (map_zero ρ)
    | add x y hx hy ihx ihy =>
      have : ((⟨x + y, add_mem hx hy⟩, 0) : ↥P₁ × ↥P₂) = (⟨x, hx⟩, 0) + (⟨y, hy⟩, 0) :=
        Prod.ext rfl (add_zero 0).symm
      rw [this, map_add, ihx, ihy, add_zero]
    | smul r x hx ihx =>
      have : ((⟨r • x, Submodule.smul_mem _ r hx⟩, 0) : ↥P₁ × ↥P₂) = r • (⟨x, hx⟩, 0) :=
        Prod.ext rfl (smul_zero r).symm
      rw [this, map_smul, ihx, smul_zero]
  have hgen₂ : ∀ b (hb : b ∈ P₂), ρ (0, ⟨b, hb⟩) = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem g hg =>
      refine hker _ (hφρ _) ?_
      have hv : e • ((0, ⟨g, Submodule.subset_span hg⟩) : ↥P₁ × ↥P₂) =
          (0, ⟨g, Submodule.subset_span hg⟩) :=
        Prod.ext (smul_zero e) (Subtype.ext (hG₂ g hg))
      rw [← map_smul, hv]
    | zero => exact (congrArg ρ (Prod.ext rfl rfl : ((0, ⟨0, _⟩) : ↥P₁ × ↥P₂) = 0)).trans (map_zero ρ)
    | add x y hx hy ihx ihy =>
      have : ((0, ⟨x + y, add_mem hx hy⟩) : ↥P₁ × ↥P₂) = (0, ⟨x, hx⟩) + (0, ⟨y, hy⟩) :=
        Prod.ext (add_zero 0).symm rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | smul r x hx ihx =>
      have : ((0, ⟨r • x, Submodule.smul_mem _ r hx⟩) : ↥P₁ × ↥P₂) = r • (0, ⟨x, hx⟩) :=
        Prod.ext (smul_zero r).symm rfl
      rw [this, map_smul, ihx, smul_zero]
  set v : ↥P₁ × ↥P₂ := (⟨x, hx₁⟩, ⟨-x, neg_mem hx₂⟩) with hv
  have hφv : φ v = 0 := Subtype.ext (by rw [hφ]; exact add_neg_cancel x)
  have hρv : ρ v = v := by rw [hρ, hφv, map_zero, sub_zero]
  have hsplit : v = (⟨x, hx₁⟩, 0) + (0, ⟨-x, neg_mem hx₂⟩) := Prod.ext (add_zero _).symm
    (zero_add _).symm
  have : v = 0 := by rw [← hρv, hsplit, map_add, hgen₁, hgen₂, add_zero]
  exact congrArg (fun w : ↥P₁ × ↥P₂ => (w.1 : R)) this

/-- `y ↦ e (s y) e` carries the left ideal of `R` generated by corner elements into the left
ideal of the corner they generate. -/
theorem proj_mul_mem_span {e : R} (he : IsIdempotentElem e) (G : Set he.Corner) {y : R}
    (hy : y ∈ Submodule.span R ((fun q : he.Corner => q.val) '' G)) :
    ∀ s : R, Corner.proj he (s * y) ∈ Submodule.span he.Corner G := by
  induction hy using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨q, hq, rfl⟩ := hg
    intro s
    have : Corner.proj he (s * q.val) = Corner.proj he s * q := Subtype.ext (by
      change e * (s * q.val) * e = e * s * e * q.val
      have key : ∀ z : R, e * z = z → z * e = z → e * (s * z) * e = e * s * e * z :=
        fun z h1 h2 => by rw [mul_assoc e s, mul_assoc, mul_assoc, h2, mul_assoc, mul_assoc, h1]
      exact key q.val (Corner.mul_val he q) (Corner.val_mul he q))
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hq)
  | zero => intro s; rw [mul_zero, Corner.proj_zero]; exact zero_mem _
  | add x y _ _ ihx ihy => intro s; rw [mul_add, Corner.proj_add]; exact add_mem (ihx s) (ihy s)
  | smul r x _ ihx => intro s; rw [smul_eq_mul, ← mul_assoc]; exact ihx (s * r)

/-- **Corners of left semihereditary rings of finite left uniform dimension have finite left
uniform dimension.**  If `eRe α₀, eRe α₁, …` were independent in `eRe`, the left ideals `R αᵢ`
would be independent in `R` by `eq_zero_of_mem_span_inf`. -/
theorem hasFiniteUniformDimension_corner (hsh : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (hdim : HasFiniteUniformDimension R R) {e : R} (he : IsIdempotentElem e) :
    HasFiniteUniformDimension he.Corner he.Corner := by
  rintro ⟨F, hne, hind⟩
  choose a haF ha0 using fun n => (Submodule.ne_bot_iff (F n)).mp (hne n)
  refine hdim ⟨fun n => Submodule.span R {(a n).val}, fun n hbot => ?_, fun i => ?_⟩
  · exact ha0 n (Subtype.ext (Submodule.span_singleton_eq_bot.mp hbot))
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  -- `x` lies in a finitely generated part of the sum of the others
  have hx₂' : x ∈ Submodule.span R ((fun q : he.Corner => q.val) '' (a '' {j | j ≠ i})) := by
    refine (iSup₂_le fun j hj => ?_ : (⨆ j, ⨆ (_ : j ≠ i),
      Submodule.span R {(a j).val}) ≤ _) hx₂
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨a j, ⟨j, hj, rfl⟩, rfl⟩
  obtain ⟨T, hTsub, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx₂'
  have hval : ∀ q : he.Corner, e * q.val = q.val := Corner.mul_val he
  refine eq_zero_of_mem_span_inf (e := e) (G₁ := {(a i).val}) (G₂ := (T : Set R))
    (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact hval _)
    (fun g hg => by obtain ⟨q, _, rfl⟩ := hTsub hg; exact hval q)
    (hsh _ ((Submodule.fg_span_singleton _).sup (Submodule.fg_span T.finite_toSet)))
    (fun y hy₁ hy₂ => ?_) hx₁ hxT
  -- `e y e` lies in `F i ⊓ ⨆_{j ≠ i} F j = 0`
  have hye : y * e = y := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    rw [smul_eq_mul, mul_assoc, Corner.val_mul he]
  have hp₁ : Corner.proj he (1 * y) ∈ F i := by
    have := proj_mul_mem_span he {a i} (by rwa [Set.image_singleton]) 1
    exact (Submodule.span_le.mpr (by simpa using haF i)) this
  have hp₂ : Corner.proj he (1 * y) ∈ ⨆ (j) (_ : j ≠ i), F j := by
    have := proj_mul_mem_span he (a '' {j | j ≠ i}) (Submodule.span_mono hTsub hy₂) 1
    refine (Submodule.span_le.mpr ?_) this
    rintro _ ⟨j, hj, rfl⟩
    exact (le_iSup₂ (f := fun j (_ : j ≠ i) => F j) j hj) (haF j)
  have h0 := (Submodule.disjoint_def.mp (hind i)) _ hp₁ hp₂
  have h0' : e * y * e = 0 := by simpa using congrArg Subtype.val h0
  rwa [mul_assoc, hye] at h0'

/-! ## Orthogonal bounds from finite uniform dimension -/

theorem hasIndepChain_of_orthogonalIdempotents :
    ∀ (j : ℕ) (h : Fin j → R), OrthogonalIdempotents h → (∀ i, h i ≠ 0) →
      HasIndepChain j (⨆ i, Submodule.span R {h i})
  | 0, _, _, _ => trivial
  | j + 1, h, horth, h0 => by
    refine ⟨Submodule.span R {h 0}, ⨆ i : Fin j, Submodule.span R {h i.succ}, ?_,
      le_iSup (fun i => Submodule.span R {h i}) 0,
      iSup_le fun i => le_iSup (fun i => Submodule.span R {h i}) i.succ, ?_, ?_⟩
    · exact fun hbot => h0 0 (Submodule.span_singleton_eq_bot.mp hbot)
    · rw [Submodule.disjoint_def]
      intro x hx₁ hx₂
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      have hle : (⨆ i : Fin j, Submodule.span R {h i.succ}) ≤ leftAnnihilator {h 0} :=
        iSup_le fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr
          (mem_leftAnnihilator_singleton.mpr (horth.ortho (Fin.succ_ne_zero i)))
      have h1 : r • h 0 * h 0 = 0 := mem_leftAnnihilator_singleton.mp (hle hx₂)
      rwa [smul_eq_mul, mul_assoc, (horth.idem 0).eq] at h1
    · exact hasIndepChain_of_orthogonalIdempotents j (fun i => h i.succ)
        ⟨fun i => horth.idem _, fun i i' hii' => horth.ortho ((Fin.succ_injective _).ne hii')⟩
        (fun i => h0 _)

theorem orthBound_of_hasFiniteUniformDimension (hdim : HasFiniteUniformDimension R R) :
    OrthBoundUnder (1 : R) (udim R R).toNat := fun j h horth h0 _ => by
  have := (hasIndepChain_le_udim ((hasIndepChain_of_orthogonalIdempotents j h horth h0).mono
    le_top)).trans (udim_eq_toNat hdim).le
  exact_mod_cast this

theorem OrthBoundUnder.of_one {k : ℕ} (hb : OrthBoundUnder (1 : R) k) (g : R) :
    OrthBoundUnder g k := fun j h horth h0 _ =>
  hb j h horth h0 fun _ => ⟨one_mul _, mul_one _⟩

/-! ## Left p.p. rings are left nonsingular -/

theorem isLeftNonsingular_of_isLeftRickartRing (hrick : IsLeftRickartRing R) :
    IsLeftNonsingular R := by
  intro x hx
  obtain ⟨e, he, hiff⟩ := hrick x
  by_cases he1 : (1 : R) - e = 0
  · have : (1 : R) * x = 0 := (hiff 1).mpr (by rw [← sub_eq_zero.mp he1, mul_one])
    rwa [one_mul] at this
  · exfalso
    refine hx (Submodule.span R {1 - e}) (fun hbot => he1 (Submodule.span_singleton_eq_bot.mp
      hbot)) (eq_bot_iff.mpr fun y ⟨hy₁, hy₂⟩ => ?_)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    have h1 : r • (1 - e) * e = r • (1 - e) :=
      (hiff _).mp (mem_leftAnnihilator_singleton.mp hy₁)
    rw [smul_eq_mul, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero] at h1
    rw [Submodule.mem_bot, smul_eq_mul, ← h1]

/-! ## The base case: no triangular idempotent ⟹ semiprime -/

theorem semiprime_of_forall_tri (hrick : IsLeftRickartRing R) (horth : OrthogonallyFinite R)
    (hno : ∀ g : R, IsIdempotentElem g → (∀ r, g * r * (1 - g) = 0) → g = 0 ∨ g = 1)
    (a : R) (ha : ∀ r : R, a * r * a = 0) : a = 0 := by
  set I : Set R := {y | ∀ s s' : R, y * s * a * s' = 0} with hI_def
  obtain ⟨e, he, hiff⟩ := isRightBaerRing_of_isLeftRickartRing hrick horth I
  have hI : ∀ y, y ∈ I ↔ y * e = 0 := by
    intro y
    constructor
    · intro hy
      exact (hiff e).mpr he.eq y hy
    · intro hy s s'
      have : e * (s * a * s') = s * a * s' := (hiff _).mp fun t ht => by
        rw [← mul_assoc, ← mul_assoc]; exact ht s s'
      rw [mul_assoc, mul_assoc, ← mul_assoc s, ← this, ← mul_assoc, hy, zero_mul]
  have hg : ∀ r, (1 - e) * r * (1 - (1 - e)) = 0 := by
    intro r
    rw [sub_sub_cancel, ← hI]
    intro s s'
    have : (1 - e) ∈ I := (hI _).mpr (by rw [sub_mul, one_mul, he.eq, sub_self])
    rw [mul_assoc (1 - e) r s]
    exact this (r * s) s'
  rcases hno (1 - e) he.one_sub hg with h | h
  · have he1 : e = 1 := (sub_eq_zero.mp h).symm
    have : a ∈ I := fun s s' => by rw [ha s, zero_mul]
    rw [hI, he1, mul_one] at this
    exact this
  · have he0 : e = 0 := by rw [sub_eq_self] at h; exact h
    have : (1 : R) ∈ I := (hI 1).mpr (by rw [he0, mul_zero])
    simpa using this 1 1

/-! ## Gordon's theorem -/

/-- One step: a left semihereditary ring of finite left uniform dimension is left Ore as soon as
the two corners of every proper triangular idempotent are. -/
theorem isLeftOreRing_of_corners (hsh : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (hdim : HasFiniteUniformDimension R R)
    (hcorner : ∀ e : R, (he : IsIdempotentElem e) → e ≠ 0 → e ≠ 1 → (∀ r, e * r * (1 - e) = 0) →
      IsLeftOreRing he.Corner ∧ IsLeftOreRing he.one_sub.Corner) :
    IsLeftOreRing R := by
  have hrick : IsLeftRickartRing R :=
    isLeftRickartRing_of_projective_span_singleton fun a => hsh _ (Submodule.fg_span_singleton a)
  have hns : IsLeftNonsingular R := isLeftNonsingular_of_isLeftRickartRing hrick
  have hF1 : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R := fun a ha =>
    Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns ha
  by_cases htri : ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 ∧ ∀ r, e * r * (1 - e) = 0
  · obtain ⟨e, he, he0, he1, hT⟩ := htri
    have H : Tri e (1 - e) := ⟨he, he.one_sub, by rw [mul_sub, mul_one, he.eq, sub_self],
      by rw [sub_mul, one_mul, he.eq, sub_self], by abel, hT⟩
    obtain ⟨hA, hB⟩ := hcorner e he he0 he1 hT
    exact H.isLeftOreRing hrick hF1 ((orthBound_of_hasFiniteUniformDimension hdim).of_one _)
      (cornerOre_of_isLeftOreRing he hA) (cornerOre_of_isLeftOreRing he.one_sub hB)
  · have hno : ∀ g : R, IsIdempotentElem g → (∀ r, g * r * (1 - g) = 0) → g = 0 ∨ g = 1 := by
      intro g hg hgt
      by_contra hc
      push Not at hc
      exact htri ⟨g, hg, hc.1, hc.2, hgt⟩
    exact isLeftOreRing_of_goldie
      (semiprime_of_forall_tri hrick (orthogonallyFinite_of_hasFiniteUniformDimension_self hdim) hno)
      (wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hdim hns) hdim

/-- **Gordon's theorem**, by induction on a bound for orthogonal families of idempotents. -/
theorem isLeftOreRing_of_orthBound : ∀ (n : ℕ) (S : Type u) [Ring S],
    (∀ I : Ideal S, I.FG → Module.Projective S I) → HasFiniteUniformDimension S S →
      OrthBoundUnder (1 : S) n → IsLeftOreRing S := by
  intro n
  induction n with
  | zero =>
    intro S _ hsh hdim hb
    exact isLeftOreRing_of_corners hsh hdim fun e he he0 _ _ =>
      absurd ((hb.of_one e).eq_zero he) he0
  | succ n ih =>
    intro S _ hsh hdim hb
    refine isLeftOreRing_of_corners hsh hdim fun e he he0 he1 _ => ⟨?_, ?_⟩
    · exact ih he.Corner (fun K hK => Corner.projective_corner_fg' he K hsh hK)
        (hasFiniteUniformDimension_corner hsh hdim he)
        (orthBound_corner he hb (sub_ne_zero.mpr (Ne.symm he1)))
    · exact ih he.one_sub.Corner (fun K hK => Corner.projective_corner_fg' he.one_sub K hsh hK)
        (hasFiniteUniformDimension_corner hsh hdim he.one_sub)
        (orthBound_corner he.one_sub hb (by rw [sub_sub_cancel]; exact he0))

/-- **Gordon's theorem** (Chatters–Hajarnavis, *Rings with Chain Conditions*, Thm 8.13, mirrored):
a left semihereditary ring of finite left uniform dimension satisfies the left Ore condition. -/
theorem isLeftOreRing_of_semihereditary (hsh : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (hdim : HasFiniteUniformDimension R R) : IsLeftOreRing R :=
  isLeftOreRing_of_orthBound _ R hsh hdim (orthBound_of_hasFiniteUniformDimension hdim)

end GordonOre

end DartLean
