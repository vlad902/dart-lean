module

public import DartLean.Slop.BaerStar.Equivalence
public import DartLean.Slop.BaerStar.Parallelogram
public import Mathlib.Order.Zorn

@[expose] public section

/-! # Generalized comparability from the parallelogram law (Berberian §13, Maeda–Holland)

Source: S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988), **13.1–13.10,
pp. 58–61** (S. Maeda and S. S. Holland, *Equivalence of projections in Baer \*-rings*, J. Algebra
39 (1976), Th. 2.1).  Throughout, `~` is \*-equivalence.

* `Unrelated e f` (13.7): no nonzero `e₀ ≤ e`, `f₀ ≤ f` with `e₀ ~ f₀`.
* `AxiomE A` (§10, axiom E): unrelated projections have `e A f = 0`.
* `axiomE_of_unrelated_mul_eq_zero` — **Lemma 13.8 (Maeda–Holland), (b) ⇒ (a)**: if unrelated
  projections are orthogonal, axiom E holds.  (The projection `e'` = sup of everything unrelated
  to `e` is central, via Maeda's unique-complement argument 3.9 (c) ⇒ (a).)
* `exists_orthogonal_exhaustion` — the core of **13.3**: for orthogonal `e, f` a maximal pair of
  orthogonal families of equivalent subprojections has sups `g ≤ e`, `h ≤ f` with `g ~ h`
  (axiom F), and a central `u` with `u (e - g) = 0 = (1 - u)(f - h)`.
* `hasGC_of_axiomH` — **Theorem 13.9 / Corollary 13.10**: a Baer \*-ring satisfying axiom H for
  `~*` has generalized comparability for `~*`.  `hasGC_of_srAxiom` — **13.12**.
-/

namespace DartLean

namespace BaerStar

/-- A maximal pairwise-compatible set of "good" elements (Zorn), in the form used for
exhaustion arguments: any good element compatible with all of `M` already lies in `M`. -/
theorem exists_maximal_pairwise {α : Type*} (G : α → Prop) (R : α → α → Prop) :
    ∃ M : Set α, (∀ x ∈ M, G x) ∧ M.Pairwise R ∧
      ∀ z, G z → (∀ y ∈ M, z ≠ y → R z y ∧ R y z) → z ∈ M := by
  obtain ⟨M, hM⟩ := zorn_subset {M : Set α | (∀ x ∈ M, G x) ∧ M.Pairwise R}
    fun c hc hchain => by
      refine ⟨⋃₀ c, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.1 hx
        exact (hc hs).1 x hxs
      · obtain ⟨s₁, hs₁, hx₁⟩ := Set.mem_sUnion.1 hx
        obtain ⟨s₂, hs₂, hy₂⟩ := Set.mem_sUnion.1 hy
        rcases hchain.total hs₁ hs₂ with h | h
        · exact (hc hs₂).2 (h hx₁) hy₂ hxy
        · exact (hc hs₁).2 hx₁ (h hy₂) hxy
  refine ⟨M, hM.1.1, hM.1.2, fun z hz hzM => ?_⟩
  have hmem : insert z M ∈ {M : Set α | (∀ x ∈ M, G x) ∧ M.Pairwise R} := by
    refine ⟨?_, (Set.pairwise_insert).2 ⟨hM.1.2, hzM⟩⟩
    rintro x (rfl | hx)
    exacts [hz, hM.1.1 x hx]
  exact hM.2 hmem (Set.subset_insert _ _) (Set.mem_insert _ _)

variable {A : Type*} [Ring A] [StarRing A]

/-- Berberian 13.7: `e, f` are **unrelated** if `e₀ ≤ e`, `f₀ ≤ f`, `e₀ ~ f₀` force `e₀ = 0`. -/
def Unrelated (e f : A) : Prop :=
  ∀ e₀ f₀ : A, IsStarProjection e₀ → IsStarProjection f₀ → e₀ ≤ₚ e → f₀ ≤ₚ f → SEquiv e₀ f₀ →
    e₀ = 0

/-- **Axiom E** (Berberian §10, 13.7) for \*-equivalence: unrelated projections satisfy
`e A f = 0` (equivalently: `e A f ≠ 0` ⇒ `e, f` have nonzero equivalent subprojections). -/
def AxiomE (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ e f : A, IsStarProjection e → IsStarProjection f → Unrelated e f → ∀ a, e * a * f = 0

section Unrelated

variable (hB : IsBaerStarRing A)
include hB

theorem Unrelated.symm {e f : A} (h : Unrelated e f) : Unrelated f e :=
  fun f₀ e₀ hf₀ he₀ hf₀f he₀e hfe => by
    have := h e₀ f₀ he₀ hf₀ he₀e hf₀f hfe.symm
    subst this
    exact hfe.eq_zero_left hB

omit hB in
theorem Unrelated.mono {e f e' f' : A} (h : Unrelated e f) (he' : e' ≤ₚ e) (hf' : f' ≤ₚ f) :
    Unrelated e' f' :=
  fun e₀ f₀ he₀ hf₀ h1 h2 h3 => h e₀ f₀ he₀ hf₀ (h1.trans he') (h2.trans hf') h3

/-- Unrelatedness is invariant under `~` (Berberian 13.8, via axiom C′). -/
theorem Unrelated.of_sequiv {p q e : A} (hq : IsStarProjection q) (h : Unrelated p e)
    (hpq : SEquiv p q) : Unrelated q e := fun q₀ e₀ hq₀ he₀ hq₀q he₀e hqe => by
  obtain ⟨p₀, hp₀, hp₀p, hq₀p₀, -⟩ := hpq.symm.exists_le hB hq hq₀ hq₀q
  have := h p₀ e₀ hp₀ he₀ hp₀p he₀e (hq₀p₀.symm.trans hB hp₀ hqe)
  subst this
  exact hq₀p₀.eq_zero_left hB

/-- The sup `e'` of all projections unrelated to `e` is itself unrelated to `e`, and
`e' e = 0` (Berberian 13.8, (b) ⇒ (c)). -/
theorem unrelated_sup (hb : ∀ e f : A, IsStarProjection e → IsStarProjection f → Unrelated e f →
      e * f = 0) {e e' : A} (he : IsStarProjection e)
    (he' : IsPSup {p | IsStarProjection p ∧ Unrelated p e} e') :
    Unrelated e' e ∧ e' * e = 0 := by
  have hP : ∀ p ∈ {p : A | IsStarProjection p ∧ Unrelated p e}, IsStarProjection p :=
    fun p hp => hp.1
  have hU : Unrelated e' e := fun e₀ f₀ he₀ hf₀ he₀e' hf₀e h => by
    refine he'.eq_zero_of_ple hB hP he₀e' fun p hp => ?_
    have h1 : Unrelated f₀ p := (hp.2.symm hB).mono (hf₀e) (ple_refl hp.1)
    have h2 : Unrelated e₀ p := h1.of_sequiv hB he₀ h.symm
    exact (mul_eq_zero_comm he₀ hp.1).1 (hb e₀ p he₀ hp.1 h2)
  exact ⟨hU, hb e' e he'.1 he hU⟩

/-- **Berberian 13.8 (Maeda–Holland), (b) ⇒ (a)**: if unrelated projections are always
orthogonal, then axiom E holds. -/
theorem axiomE_of_unrelated_mul_eq_zero
    (hb : ∀ e f : A, IsStarProjection e → IsStarProjection f → Unrelated e f → e * f = 0) :
    AxiomE A := by
  intro e f he hf hef a
  let S : A → Set A := fun e => {p | IsStarProjection p ∧ Unrelated p e}
  have hSP : ∀ e, ∀ p ∈ S e, IsStarProjection p := fun _ p hp => hp.1
  obtain ⟨e', he'⟩ := hB.exists_isPSup (S e) (hSP e)
  have he'p := he'.1
  obtain ⟨hU', he'e⟩ := unrelated_sup hB hb he he'
  obtain ⟨e'', he''⟩ := hB.exists_isPSup (S e') (hSP e')
  have he''p := he''.1
  obtain ⟨-, he''e'⟩ := unrelated_sup hB hb he'p he''
  have hfe' : f ≤ₚ e' := he'.2.1 f ⟨hf, hef.symm hB⟩
  have hee'' : e ≤ₚ e'' := he''.2.1 e ⟨he, hU'.symm hB⟩
  -- a projection `g` "complementary" to `e'` equals `e''`
  have hcompl : ∀ g : A, IsStarProjection g →
      (∀ p, IsStarProjection p → p ≤ₚ g → p ≤ₚ e' → p = 0) →
      (∀ p, IsStarProjection p → p * e' = 0 → p * g = 0 → p = 0) → g = e'' := by
    intro g hg hi hii
    have hgU : Unrelated g e' := fun g₀ e₀ hg₀ he₀ hg₀g he₀e' h => by
      have h1 : Unrelated e₀ e := hU'.mono he₀e' (ple_refl he)
      have h2 : Unrelated g₀ e := h1.of_sequiv hB hg₀ h.symm
      exact hi g₀ hg₀ hg₀g (he'.2.1 g₀ ⟨hg₀, h2⟩)
    have hge'' : g ≤ₚ e'' := he''.2.1 g ⟨hg, hgU⟩
    have hq := isStarProjection_sub hg he''p hge''
    have hge : g * e' = 0 := by
      rw [← PLE.mul_left hg he''p hge'', mul_assoc, he''e', mul_zero]
    have := hii (e'' - g) hq (by rw [sub_mul, he''e', hge, sub_self])
      (by rw [sub_mul, hge'', proj_mul_self hg, sub_self])
    exact (sub_eq_zero.1 this).symm
  have h1e' : 1 - e' = e'' := hcompl (1 - e') he'p.one_sub
    (fun p hp h1 h2 => by
      unfold PLE at h1 h2
      rw [← h1, sub_mul, one_mul, h2, sub_self])
    (fun p hp h1 h2 => by
      rw [mul_sub, mul_one, h1, sub_zero] at h2; exact h2)
  -- `e'` is central
  have hcen0 : ∀ x : A, e' * x = e' * x * e' := by
    intro x
    set b : A := e' + e' * x - e' * x * e' with hb_def
    have ee' := proj_mul_self he'p
    have heb : e' * b = b := by
      simp only [hb_def, mul_add, mul_sub, ← mul_assoc, ee']
    have hbe : b * e' = e' := by
      simp only [hb_def, add_mul, sub_mul, mul_assoc, ee']; abel
    have hbb : b * b = b := by
      calc b * b = b * (e' * b) := by rw [heb]
        _ = e' * b := by rw [← mul_assoc, hbe]
        _ = b := heb
    obtain ⟨g, hg, hT⟩ := hB {b}
    have hTb : ∀ y, b * y = 0 ↔ g * y = y := fun y => by rw [← hT y]; simp
    have hbg : b * g = 0 := (hTb g).2 (proj_mul_self hg)
    have hg_eq : g = e'' := hcompl g hg
      (fun p hp h1 h2 => by
        have hbp : b * p = 0 := by rw [← h1, ← mul_assoc, hbg, zero_mul]
        rw [← h2, ← mul_assoc, hbe] at hbp
        rw [← h2]; exact hbp)
      (fun p hp h1 h2 => by
        have hpb : p * b = 0 := by rw [← heb, ← mul_assoc, h1, zero_mul]
        have hg1 : g * (1 - b) = 1 - b := (hTb _).1 (by rw [mul_sub, mul_one, hbb, sub_self])
        have : p * (1 - b) = 0 := by rw [← hg1, ← mul_assoc, h2, zero_mul]
        rw [mul_sub, mul_one, hpb, sub_zero] at this; exact this)
    have : b * (1 - e') = 0 := by rw [h1e', ← hg_eq]; exact hbg
    rw [mul_sub, mul_one, hbe, sub_eq_zero] at this
    have h2 : e' * x - e' * x * e' = 0 := by
      have := congrArg (· - e') this
      simp only [hb_def, sub_self] at this
      rw [← this]; abel
    exact sub_eq_zero.1 h2
  have hcen : ∀ x : A, e' * x = x * e' := fun x => by
    have h1 := hcen0 x
    have h2 := congrArg star (hcen0 (star x))
    simp only [star_mul, proj_star he'p, star_star, mul_assoc] at h2
    rw [h1, h2, mul_assoc]
  have hee' : e * e' = 0 := by
    rw [← PLE.mul_left he he''p hee'', mul_assoc, he''e', mul_zero]
  calc e * a * f = e * a * (e' * f) := by rw [hfe']
    _ = e * e' * a * f := by rw [mul_assoc e a, ← mul_assoc a, ← hcen a]; simp only [mul_assoc]
    _ = 0 := by rw [hee', zero_mul, zero_mul]

/-- Axiom H makes unrelated projections orthogonal (Berberian 13.9, first paragraph). -/
theorem unrelated_mul_eq_zero_of_axiomH (hH : AxiomH A) {e f : A} (he : IsStarProjection e)
    (hf : IsStarProjection f) (h : Unrelated e f) : e * f = 0 := by
  obtain ⟨p, hp⟩ := hB.exists_isLP (e * f)
  obtain ⟨q, hq⟩ := hB.exists_isRP (e * f)
  have hpe : p ≤ₚ e := hp.le_of_mul_eq he (by rw [← mul_assoc, proj_mul_self he])
  have hqf : q ≤ₚ f := hq.le_of_mul_eq hf (by rw [mul_assoc, proj_mul_self hf])
  have hp0 : p = 0 := h p q hp.1 hq.1 hpe hqf (hH e f he hf p q hp hq)
  rw [← hp.mul_eq, hp0, zero_mul]

theorem axiomE_of_axiomH (hH : AxiomH A) : AxiomE A :=
  axiomE_of_unrelated_mul_eq_zero hB fun _ _ he hf h =>
    unrelated_mul_eq_zero_of_axiomH hB hH he hf h

end Unrelated

section Exhaustion

variable (hB : IsBaerStarRing A)
include hB

/-- **Berberian 13.3 (core)**: under axiom E, for orthogonal projections `e, f` there are
`g ≤ e`, `h ≤ f` with `g ~ h` and a central projection `u` with `u (e - g) = 0` and
`(1 - u)(f - h) = 0`. -/
theorem exists_orthogonal_exhaustion (hE : AxiomE A) {e f : A} (he : IsStarProjection e)
    (hf : IsStarProjection f) (hef : e * f = 0) :
    ∃ g h u : A, IsStarProjection g ∧ IsStarProjection h ∧ g ≤ₚ e ∧ h ≤ₚ f ∧ SEquiv g h ∧
      IsStarProjection u ∧ IsCentral u ∧ u * (e - g) = 0 ∧ (1 - u) * (f - h) = 0 := by
  obtain ⟨M, hMG, hMR, hMmax⟩ := exists_maximal_pairwise
    (fun z : A × A => IsStarProjection z.1 ∧ IsStarProjection z.2 ∧ z.1 ≤ₚ e ∧ z.2 ≤ₚ f ∧
      SEquiv z.1 z.2)
    (fun z y => z.1 * y.1 = 0 ∧ z.2 * y.2 = 0)
  let ea : M → A := fun i => i.val.1
  let fa : M → A := fun i => i.val.2
  have hea : ∀ i, IsStarProjection (ea i) := fun i => (hMG i.val i.property).1
  have hfa : ∀ i, IsStarProjection (fa i) := fun i => (hMG i.val i.property).2.1
  have heP : ∀ p ∈ Set.range ea, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hea i
  have hfP : ∀ p ∈ Set.range fa, IsStarProjection p := by rintro _ ⟨i, rfl⟩; exact hfa i
  obtain ⟨g, hg⟩ := hB.exists_isPSup _ heP
  obtain ⟨h, hh⟩ := hB.exists_isPSup _ hfP
  have hge : g ≤ₚ e := hg.2.2 e he (by rintro _ ⟨i, rfl⟩; exact (hMG i.val i.property).2.2.1)
  have hhf : h ≤ₚ f := hh.2.2 f hf (by rintro _ ⟨i, rfl⟩; exact (hMG i.val i.property).2.2.2.1)
  have hgh : g * h = 0 := by
    rw [← PLE.mul_left hg.1 he hge, ← hhf, mul_assoc, ← mul_assoc e, hef, zero_mul, mul_zero]
  have hne : ∀ i j : M, i ≠ j → (i : A × A) ≠ j := fun i j hij h => hij (Subtype.ext h)
  have hequiv : SEquiv g h := sequiv_of_isPSup_of_mul_eq_zero hB hea hfa
    (fun i j hij => (hMR i.property j.property (hne i j hij)).1) (fun i j hij => (hMR i.property j.property (hne i j hij)).2)
    (fun i => (hMG i.val i.property).2.2.2.2) hg hh hgh
  have heg := isStarProjection_sub hg.1 he hge
  have hfh := isStarProjection_sub hh.1 hf hhf
  -- `(e - g) A (f - h) = 0`, else `M` could be enlarged
  have hzero : ∀ a, (e - g) * a * (f - h) = 0 := by
    refine hE _ _ heg hfh fun e₀ f₀ he₀ hf₀ he₀le hf₀le h₀ => ?_
    by_contra hne0
    have he₀g : e₀ * g = 0 := PLE.mul_eq_zero he₀ heg he₀le (sub_mul_self_eq_zero hg.1 hge)
    have hf₀h : f₀ * h = 0 := PLE.mul_eq_zero hf₀ hfh hf₀le (sub_mul_self_eq_zero hh.1 hhf)
    have hmem : (e₀, f₀) ∈ M := hMmax _ ⟨he₀, hf₀, he₀le.trans (sub_ple he hge),
        hf₀le.trans (sub_ple hf hhf), h₀⟩ fun y hy _ => by
      have hy1 : y.1 ≤ₚ g := hg.2.1 _ ⟨⟨y, hy⟩, rfl⟩
      have hy2 : y.2 ≤ₚ h := hh.2.1 _ ⟨⟨y, hy⟩, rfl⟩
      have a1 : e₀ * y.1 = 0 := by rw [← hy1, ← mul_assoc, he₀g, zero_mul]
      have a2 : f₀ * y.2 = 0 := by rw [← hy2, ← mul_assoc, hf₀h, zero_mul]
      exact ⟨⟨a1, a2⟩, (mul_eq_zero_comm he₀ (hMG y hy).1).1 a1,
        (mul_eq_zero_comm hf₀ (hMG y hy).2.1).1 a2⟩
    have : e₀ ≤ₚ g := hg.2.1 _ ⟨⟨_, hmem⟩, rfl⟩
    exact hne0 (by rw [← PLE.mul_left he₀ hg.1 this, he₀g])
  obtain ⟨u, hu, huc, hu1, hu2⟩ := hB.exists_central_of_mul_mul_eq_zero hzero
  exact ⟨g, h, u, hg.1, hh.1, hge, hhf, hequiv, hu, huc, by rw [huc, hu2],
    by rw [sub_mul, one_mul, hu1, sub_self]⟩

/-- **Berberian 13.9 (Maeda–Holland) / 13.10**: a Baer \*-ring satisfying axiom H for `~*` has
generalized comparability for `~*`. -/
theorem hasGC_of_axiomH (hH : AxiomH A) : HasGC A := by
  have hE := axiomE_of_axiomH hB hH
  intro e f he hf
  obtain ⟨p, hp⟩ := hB.exists_isLP (e * f)
  obtain ⟨q, hq⟩ := hB.exists_isRP (e * f)
  have hpp := hp.1
  have hqp := hq.1
  have hpe : p ≤ₚ e := hp.le_of_mul_eq he (by rw [← mul_assoc, proj_mul_self he])
  have hqf : q ≤ₚ f := hq.le_of_mul_eq hf (by rw [mul_assoc, proj_mul_self hf])
  have hpq : SEquiv p q := hH e f he hf p q hp hq
  have he' := isStarProjection_sub hpp he hpe
  have hf' := isStarProjection_sub hqp hf hqf
  -- `(e - p)(f - q) = 0`
  have hpef : p * e * f = e * f := by rw [mul_assoc]; exact hp.mul_eq
  have heq : e * q = e * f := by rw [← hqf, ← mul_assoc, hq.2.1]
  have hpe' : p * e = p := PLE.mul_left hpp he hpe
  have horth : (e - p) * (f - q) = 0 := by
    have h1 : (e - p) * f = 0 := by rw [sub_mul, ← hpef, hpe', sub_self]
    rw [mul_sub, h1, ← hqf, ← mul_assoc, h1, zero_mul, sub_self]
  obtain ⟨g, h, u, hg, hh, hge, hhf, hgh, hu, huc, hu1, hu2⟩ :=
    exists_orthogonal_exhaustion hB hE he' hf' horth
  have hpg : p * g = 0 := PLE.mul_eq_zero' hge (mul_sub_self_eq_zero hpp he hpe)
  have hqh : q * h = 0 := PLE.mul_eq_zero' hhf (mul_sub_self_eq_zero hqp hf hqf)
  have he1 : SEquiv (p + g) (q + h) := hpq.add hB hpp hg hgh hpg hqh
  have he1p : IsStarProjection (p + g) := hpp.add hg hpg
  have hf1p : IsStarProjection (q + h) := hqp.add hh hqh
  have he1e : p + g ≤ₚ e := add_ple hpe (hge.trans (sub_ple he hpe))
  have hf1f : q + h ≤ₚ f := add_ple hqf (hhf.trans (sub_ple hf hqf))
  have hue : u * e = u * (p + g) := by
    have : e = (p + g) + (e - p - g) := by abel
    conv_lhs => rw [this]
    rw [mul_add, sub_sub, ← sub_sub, hu1, add_zero]
  have huf : (1 - u) * f = (1 - u) * (q + h) := by
    have : f = (q + h) + (f - q - h) := by abel
    conv_lhs => rw [this]
    rw [mul_add, hu2, add_zero]
  refine ⟨u, hu, huc, ?_, ?_⟩
  · rw [hue]
    exact ⟨u * (q + h), isStarProjection_central_mul hu huc hf1p,
      central_mul_ple_central_mul hu huc hf1f, he1.mul_central hu huc⟩
  · rw [huf]
    exact ⟨(1 - u) * (p + g), isStarProjection_central_mul hu.one_sub huc.one_sub he1p,
      central_mul_ple_central_mul hu.one_sub huc.one_sub he1e,
      he1.symm.mul_central hu.one_sub huc.one_sub⟩

/-- **Berberian 13.12**: a Baer \*-ring satisfying (SR) has GC for `~*`. -/
theorem hasGC_of_srAxiom (hSR : SRAxiom A) : HasGC A :=
  hasGC_of_axiomH hB (axiomH_of_srAxiom hB hSR)

end Exhaustion

end BaerStar

end DartLean
