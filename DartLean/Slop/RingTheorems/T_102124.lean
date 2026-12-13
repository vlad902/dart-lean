module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Divisibility.BezoutCompressibleHelpers
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingTheorems.T_102128

@[expose] public section

/-! # Left Bézout rings with ACC on right annihilators are compressible

In a quotient maximal among right-annihilator quotients in which an idempotent's trace
remains proper, every two-sided ideal with a nonzero right annihilator has a right identity
in the trace. A common identity for a finite essential subsum supplies a point whose left
annihilator misses their sum. Choose such a point with minimal left annihilator and
principalize its trace factorization. Varying the left factor forces this annihilator to
vanish. A trace containing a left-cancellable point contains one, so a proper trace must
instead have a central identity.

The argument was developed for the project. The held paper by Cho, Kim, Lim and Park
(1988), *Compressibility and annihilator conditions*, treats other annihilator conditions.
-/

namespace DartLean.BezoutAnnihilator

open T_120
open scoped Pointwise

variable {R : Type*} [Ring R]

private abbrev Trace (e : R) : Ideal R := Ideal.span (Set.range (e * ·))

private instance (e : R) : (Trace e).IsTwoSided :=
  ⟨fun r hx => mul_mem_span_range hx r⟩

private theorem mem_trace (e : R) (x : R) : e * x ∈ Trace e := Ideal.subset_span ⟨x, rfl⟩

private theorem self_mem_trace (e : R) : e ∈ Trace e := by simpa using mem_trace e 1

private theorem leftAnn_twoSided (I : Ideal R) : (leftAnnihilator (I : Set R)).IsTwoSided :=
  ⟨fun r ha y hy => by rw [mul_assoc]; exact ha _ (I.mul_mem_left r hy)⟩

private abbrev rightAnn (I : Ideal R) [I.IsTwoSided] : Ideal R := rightAnnihilatorIdeal I

private instance (I : Ideal R) [I.IsTwoSided] : (rightAnn I).IsTwoSided :=
  ⟨fun r ha x hx => by rw [← mul_assoc, ha _ hx, zero_mul]⟩

private theorem isTwoSided_of_rann {A : Ideal R} {X : Set R} (hA : (A : Set R) = rann X) :
    A.IsTwoSided := ⟨fun {a} r ha => by
  change a * r ∈ (A : Set R)
  change a ∈ (A : Set R) at ha
  rw [hA] at ha ⊢
  intro x hx
  rw [← mul_assoc, ha _ hx, zero_mul]⟩

private abbrev AccRann (R : Type*) [Ring R] : Prop :=
  ∀ f : ℕ → Set R, (∀ n, ∃ X : Set R, f n = rann X) →
    (∀ n, f n ⊆ f (n + 1)) → ∃ n, f (n + 1) ⊆ f n

private theorem accRann_iff : AccRann R ↔ P_89.right R := by
  constructor
  · intro h f hf hmono
    obtain ⟨n, hn⟩ := h (fun n => MulOpposite.op ⁻¹' f n) (fun n => by
      obtain ⟨X, hX⟩ := hf n
      exact ⟨MulOpposite.op ⁻¹' X, by rw [rann_op, hX]; rfl⟩)
      (fun n => Set.preimage_mono (hmono n))
    exact ⟨n, fun a ha => hn (show MulOpposite.unop a ∈ _ from ha)⟩
  · intro h f hf hmono
    obtain ⟨n, hn⟩ := h (fun n => MulOpposite.unop ⁻¹' f n) (fun n => by
      obtain ⟨X, hX⟩ := hf n
      exact ⟨MulOpposite.unop ⁻¹' X, (congrArg (fun Z => MulOpposite.unop ⁻¹' Z) hX).trans (lann_op X).symm⟩)
      (fun n => Set.preimage_mono (hmono n))
    exact ⟨n, fun a ha => hn (show MulOpposite.op a ∈ _ from ha)⟩

private theorem preimage_rann_quotient {H : Ideal R} [H.IsTwoSided] {B : Set R}
    (hH : (H : Set R) = rann B) (X : Set (R ⧸ H)) :
    Ideal.Quotient.mk H ⁻¹' rann X = rann (B * (Ideal.Quotient.mk H ⁻¹' X)) := by
  let q := Ideal.Quotient.mk H
  ext a
  change (∀ x ∈ X, x * q a = 0) ↔ ∀ z ∈ B * (q ⁻¹' X), z * a = 0
  constructor
  · intro ha z hz
    obtain ⟨b, hb, x, hx, rfl⟩ := Set.mem_mul.mp hz
    have hxa : x * a ∈ (H : Set R) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact ha _ hx)
    rw [hH] at hxa
    rw [mul_assoc]
    exact hxa _ hb
  · intro ha x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) x
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change r * a ∈ (H : Set R)
    rw [hH]
    intro b hb
    rw [← mul_assoc]
    exact ha _ (Set.mul_mem_mul hb hx)

private theorem acc_of_rightAnnihilator_quotient {H : Ideal R} [H.IsTwoSided] {B : Set R}
    (hH : (H : Set R) = rann B) (hacc : P_89.right R) : P_89.right (R ⧸ H) := by
  apply accRann_iff.mp
  intro f hf hmono
  let q := Ideal.Quotient.mk H
  obtain ⟨n, hn⟩ := accRann_iff.mpr hacc (fun n => q ⁻¹' f n) (fun n => by
    obtain ⟨X, hX⟩ := hf n
    exact ⟨B * (q ⁻¹' X), by rw [hX]; exact preimage_rann_quotient hH X⟩)
    (fun n => Set.preimage_mono (hmono n))
  refine ⟨n, fun a ha => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) a
  exact hn ha

private abbrev RightAnnPoset (R : Type*) [Ring R] :=
  {A : Ideal R // ∃ X : Set R, (A : Set R) = rann X}

private theorem wellFoundedGT_rightAnn (hacc : P_89.right R) : WellFoundedGT (RightAnnPoset R) :=
  wellFoundedGT_of_forall_exists_succ_le fun f => by
    obtain ⟨n, hn⟩ := accRann_iff.mpr hacc (fun n => ((f n : Ideal R) : Set R))
      (fun n => (f n).property) (fun n => f.monotone (Nat.le_succ n))
    exact ⟨n, hn⟩

private theorem wellFoundedLT_leftAnn (hdcc : P_90.left R) :
    WellFoundedLT (LeftAnnihilatorPoset R) := by
  change WellFoundedGT (LeftAnnihilatorPoset R)ᵒᵈ
  refine wellFoundedGT_of_forall_exists_succ_le fun f => ?_
  let g (n : ℕ) : LeftAnnihilatorPoset R := f n
  obtain ⟨n, hn⟩ := hdcc (fun n => ((g n : Ideal R) : Set R))
    (fun n => by obtain ⟨X, hX⟩ := (g n).property; exact ⟨X, by rw [hX]; rfl⟩)
    (fun n => f.monotone (Nat.le_succ n))
  exact ⟨n, hn⟩

private theorem center_of_left_identity [IsBezout R] [IsDedekindFiniteMonoid R]
    {T : Ideal R} [T.IsTwoSided] {t : R} (ht : t ∈ T)
    (hfix : ∀ x ∈ T, t * x = x) : t ∈ Set.center R := by
  have he : IsIdempotentElem t := hfix _ ht
  have hl (r : R) : (1 - t) * r * t = 0 := by
    rw [mul_assoc, sub_mul, one_mul, hfix _ (T.mul_mem_left r ht), sub_self]
  have hr (r : R) : t * r * (1 - t) = 0 :=
    BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite he (fun r => hl r ▸ zero_mem _) r
  exact Semigroup.mem_center_iff.mpr fun r => by
    have h₁ : r * t = t * (r * t) := (sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using hl r))
    have h₂ : t * r = t * (r * t) := (sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hr r))
    exact h₁.trans h₂.symm

private theorem center_of_right_identity [IsBezout R] [IsDedekindFiniteMonoid R]
    {T : Ideal R} [T.IsTwoSided] {t : R} (ht : t ∈ T)
    (hfix : ∀ x ∈ T, x * t = x) : t ∈ Set.center R := by
  have he : IsIdempotentElem t := hfix _ ht
  have hr (r : R) : t * r * (1 - t) = 0 := by
    rw [mul_sub, mul_one, hfix _ (T.mul_mem_right r ht), sub_self]
  have hl (r : R) : (1 - t) * r * t = 0 := by
    simpa [sub_sub_cancel] using
      BezoutSemiperfect.mul_one_sub_eq_zero_of_dedekindFinite he.one_sub
        (fun a => by rw [sub_sub_cancel, hr]; exact zero_mem _) r
  exact Semigroup.mem_center_iff.mpr fun r => by
    have h₁ : r * t = t * (r * t) := (sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using hl r))
    have h₂ : t * r = t * (r * t) := (sub_eq_zero.mp (by simpa [mul_sub, mul_assoc] using hr r))
    exact h₁.trans h₂.symm

private theorem map_trace {S : Type*} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (e : R) : Ideal.map f (Trace e) = Trace (f e) := by
  rw [Trace, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨f r, (map_mul f e r).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨r, rfl⟩ := hf r
    exact ⟨e * r, ⟨r, rfl⟩, map_mul f e r⟩

private theorem trace_factor [IsBezout R] {e x : R} (he : IsIdempotentElem e) (hx : x ∈ Trace e) :
    ∃ p ∈ Trace e, ∃ d ∈ Trace e, ∃ t ∈ Trace e, p * d = x ∧ t * d = d := by
  classical
  obtain ⟨s, a, ha⟩ := exists_sum_of_mem_span_range hx
  let L : Ideal R := Ideal.span (↑(s.image (e * ·)) : Set R)
  have hL : L ≤ Trace e := Ideal.span_mono (by simp)
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG L ⟨_, rfl⟩).principal
  change L = Ideal.span {d} at hd
  have hdL : d ∈ L := by rw [hd]; exact Ideal.subset_span (by simp)
  have hmem (i : ↥s) : e * (i : R) ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (Finset.mem_image.mpr ⟨i, i.property, rfl⟩)
  choose c hc using fun i => Ideal.mem_span_singleton'.mp (hmem i)
  let p := ∑ i : ↥s, a i * e * c i
  have hp : p ∈ Trace e :=
    Submodule.sum_mem _ fun i _ => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (mem_trace e _)
  have hpd : p * d = x := by
    dsimp [p]
    rw [Finset.sum_mul]
    calc
      (∑ i : ↥s, a i * e * c i * d) = ∑ i : ↥s, a i * e * (i : R) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc (a _ * e), hc, ← mul_assoc (a _ * e), mul_assoc (a _), he.eq]
      _ = x := (Finset.sum_attach s (fun i => a i * e * i)).trans ha
  have hdspan : d ∈ Submodule.span R (Set.range fun i : ↥s => e * (i : R)) := by
    convert hdL using 1
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, i.property, rfl⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hdspan
  let t := ∑ i ∈ g.support, g i * e * c i
  have ht : t ∈ Trace e :=
    Submodule.sum_mem _ fun i _ => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (mem_trace e _)
  have htd : t * d = d := by
    dsimp [t]
    rw [Finset.sum_mul]
    calc
      (∑ i ∈ g.support, g i * e * c i * d) = ∑ i ∈ g.support, g i • (e * (i : R)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc (g i * e), hc, ← mul_assoc (g i * e), mul_assoc (g i), he.eq, smul_eq_mul, mul_assoc]
      _ = d := hg
  exact ⟨p, hp, d, hL hdL, t, ht, hpd, htd⟩

private theorem trace_top_of_cancellable [IsBezout R] (hdcc : P_90.left R) {e x : R}
    (he : IsIdempotentElem e) (hx : x ∈ Trace e) (hreg : ∀ a : R, a * x = 0 → a = 0) :
    Trace e = ⊤ := by
  obtain ⟨p, _, d, _, t, ht, rfl, htd⟩ := trace_factor he hx
  have hpreg (a : R) (ha : a * p = 0) : a = 0 := by
    apply hreg
    rw [← mul_assoc, ha, zero_mul]
  have hdisj : Disjoint (Ideal.span {p}) (leftAnnihilator {d}) := by
    rw [Submodule.disjoint_def]
    intro a ha had
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [mem_leftAnnihilator_singleton, mul_assoc] at had
    rw [hreg _ had, zero_mul]
  have hdreg (a : R) (ha : a * d = 0) : a = 0 := by
    by_contra ha0
    have hne : leftAnnihilator ({d} : Set R) ≠ ⊥ := fun h =>
      ha0 ((Submodule.mem_bot R).mp (h ▸ (mem_leftAnnihilator_singleton.mpr ha)))
    apply lann_not_le hdcc hne hdisj
    intro b hb
    have hbp : b * p = 0 := hb _ (by simp)
    rw [hpreg b hbp]
    intro y _
    exact zero_mul y
  apply (Ideal.eq_top_iff_one _).mpr
  have ht1 := hdreg (t - 1) (by rw [sub_mul, one_mul, htd, sub_self])
  rwa [sub_eq_zero.mp ht1] at ht

private theorem trace_top_of_annihilator_complements [IsBezout R] (hacc : P_89.right R)
    {e : R} (he : IsIdempotentElem e) (hfaith : leftAnnihilator (Trace e : Set R) = ⊥)
    (hcompl : ∀ (J : Ideal R) [J.IsTwoSided], rightAnn J ≠ ⊥ → Trace e ⊔ rightAnn J = ⊤) :
    Trace e = ⊤ := by
  classical
  by_contra htproper
  let T := Trace e
  have hdcc : P_90.left R := T_120.mp hacc
  let : IsDedekindFiniteMonoid R := directlyFinite_of_dcc hdcc
  have hright : rightAnn T = ⊥ := by
    by_contra hne
    obtain ⟨t, ht, a, ha, hta⟩ := Submodule.mem_sup.mp
      ((Ideal.eq_top_iff_one _).mp (hcompl T hne))
    have hfix (x : R) (hx : x ∈ T) : x * t = x := by
      have h := congrArg (x * ·) hta
      rwa [mul_add, ha _ hx, add_zero, mul_one] at h
    have hc := Semigroup.mem_center_iff.mp (center_of_right_identity ht hfix)
    have hmem : 1 - t ∈ leftAnnihilator (T : Set R) := by
      intro x hx
      rw [sub_mul, one_mul, ← hc x, hfix _ hx, sub_self]
    rw [hfaith, Submodule.mem_bot] at hmem
    exact htproper ((Ideal.eq_top_iff_one _).mpr ((sub_eq_zero.mp hmem) ▸ ht))
  let D : Set R := {z | ∃ (J : Ideal R) (hJ : J.IsTwoSided),
    @rightAnn R _ J hJ ≠ ⊥ ∧ z ∈ J}
  let Y : Ideal R := Ideal.span D
  obtain ⟨F, hFD, hess⟩ := BezoutCompressible.exists_finset_isEssentialIn
    (finiteUniformDimension hdcc) D
  have hfixF (G : Finset R) (hGD : ↑G ⊆ D) :
      ∃ t ∈ T, ∀ z ∈ G, z * t = z := by
    induction G using Finset.induction_on with
    | empty => exact ⟨0, zero_mem T, by simp⟩
    | @insert z G hz ih =>
      have hzD : z ∈ D := hGD (Finset.mem_insert_self _ _)
      obtain ⟨J, hJ, hJne, hzJ⟩ := hzD
      let : J.IsTwoSided := hJ
      obtain ⟨u, hu, a, ha, hua⟩ := Submodule.mem_sup.mp
        ((Ideal.eq_top_iff_one _).mp (hcompl J hJne))
      have huJ (x : R) (hxJ : x ∈ J) : x * u = x := by
        have h := congrArg (x * ·) hua
        rwa [mul_add, ha _ hxJ, add_zero, mul_one] at h
      obtain ⟨t, ht, hfix⟩ := ih (fun x hx => hGD (Finset.mem_insert_of_mem hx))
      refine ⟨t + u - t * u, T.sub_mem (T.add_mem ht hu) (T.mul_mem_right _ ht), ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [mul_sub, mul_add, ← mul_assoc, huJ _ hzJ, huJ _ (J.mul_mem_right t hzJ), add_sub_cancel_left]
      · rw [mul_sub, mul_add, ← mul_assoc, hfix _ hx, add_sub_cancel_right]
  obtain ⟨x₀, hx₀, hfix⟩ := hfixF F hFD
  have hfixSpan (z : R) (hz : z ∈ Ideal.span (F : Set R)) : z * x₀ = z := by
    induction hz using Submodule.span_induction with
    | mem a ha => exact hfix a ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, ha, hb]
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc, hb]
  have hx₀disj : Disjoint (leftAnnihilator {x₀}) Y := by
    rw [disjoint_iff]
    by_contra hne
    have h := hess.2 (leftAnnihilator {x₀} ⊓ Y) inf_le_right hne
    apply h
    rw [← le_bot_iff]
    intro a ha
    rw [Submodule.mem_bot, ← hfixSpan a ha.1]
    exact mem_leftAnnihilator_singleton.mp ha.2.1
  let ann (x : R) : LeftAnnihilatorPoset R := ⟨leftAnnihilator {x}, {x}, rfl⟩
  let C : Set (LeftAnnihilatorPoset R) :=
    {A | ∃ x ∈ T, Disjoint (leftAnnihilator {x}) Y ∧ A = ann x}
  have hwf := wellFoundedLT_leftAnn hdcc
  obtain ⟨_, ⟨x, hx, hxdisj, rfl⟩, hmin⟩ :=
    (@wellFounded_lt _ _ hwf).has_min C ⟨ann x₀, x₀, hx₀, hx₀disj, rfl⟩
  obtain ⟨p, hp, d, hd, _, _, hpd, _⟩ := trace_factor he hx
  have heq (w : R) (hwT : w ∈ T) (hwd : w * d = 0) :
      leftAnnihilator {p + w} = leftAnnihilator {x} := by
    have hprod : (p + w) * d = x := by rw [add_mul, hpd, hwd, add_zero]
    have hle : leftAnnihilator {p + w} ≤ leftAnnihilator {x} :=
      hprod ▸ leftAnnihilator_singleton_le_mul_right (p + w) d
    exact eq_of_le_of_not_lt hle (hmin (ann (p + w))
      ⟨p + w, T.add_mem hp hwT, hxdisj.mono_left hle, rfl⟩)
  have hkill (a : R) (ha : a ∈ leftAnnihilator {x}) (w : R)
      (hw : w ∈ T ⊓ leftAnnihilator {d}) : a * w = 0 := by
    have ha₀ : a * (p + 0) = 0 := mem_leftAnnihilator_singleton.mp
      ((heq 0 (zero_mem _) (zero_mul d)).symm ▸ ha)
    have ha₁ : a * (p + w) = 0 := mem_leftAnnihilator_singleton.mp
      ((heq w hw.1 (mem_leftAnnihilator_singleton.mp hw.2)).symm ▸ ha)
    have hap : a * p = 0 := by simpa using ha₀
    simpa [mul_add, hap] using ha₁
  let L : Ideal R := (T ⊓ leftAnnihilator {d}) * ⊤
  have hL : L ≠ ⊥ := by
    have hl : leftAnnihilator ({d} : Set R) ≠ ⊥ := by
      intro h
      exact htproper (trace_top_of_cancellable hdcc he hd fun a ha =>
        (Submodule.mem_bot R).mp (h ▸ mem_leftAnnihilator_singleton.mpr ha))
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
    have hnot : v ∉ rightAnn T := by rw [hright, Submodule.mem_bot]; exact hv0
    change ¬ ∀ z ∈ T, z * v = 0 at hnot
    push Not at hnot
    obtain ⟨z, hz, hzv⟩ := hnot
    have hmem : z * v ∈ T ⊓ leftAnnihilator {d} :=
      ⟨T.mul_mem_right v hz, (leftAnnihilator {d}).mul_mem_left z hv⟩
    have hmem' : z * v ∈ L := by
      simpa using Ideal.mul_mem_mul hmem (show 1 ∈ (⊤ : Ideal R) from Submodule.mem_top)
    exact fun h => hzv ((Submodule.mem_bot R).mp (h ▸ hmem'))
  let H := leftAnnihilator (L : Set R)
  let : H.IsTwoSided := leftAnn_twoSided L
  have hHY : H ≤ Y := by
    intro a ha
    refine Ideal.subset_span ⟨H, inferInstance, ?_, ha⟩
    have hle : L ≤ rightAnn H := fun _ hz _ hb => hb _ hz
    exact fun h => hL (le_bot_iff.mp (h ▸ hle))
  have hxH : leftAnnihilator {x} ≤ H := by
    intro a ha z hz
    refine Submodule.mul_induction_on hz (fun r hr s _ => ?_) (fun u v hu hv => ?_)
    · rw [← mul_assoc, hkill a ha r hr, zero_mul]
    · rw [mul_add, hu, hv, add_zero]
  exact htproper (trace_top_of_cancellable hdcc he hx fun a ha =>
    (Submodule.disjoint_def.mp hxdisj) a (mem_leftAnnihilator_singleton.mpr ha)
      (hHY (hxH (mem_leftAnnihilator_singleton.mpr ha))))

private theorem trace_top_of_faithful [IsBezout R] (hacc : P_89.right R) {e : R}
    (he : IsIdempotentElem e) (hfaith : leftAnnihilator (Trace e : Set R) = ⊥) :
    Trace e = ⊤ := by
  by_contra htproper
  let C : Set (RightAnnPoset R) := {A | Trace e ⊔ (A : Ideal R) ≠ ⊤}
  have hbot : (⊥ : Ideal R) ∈ ({A : Ideal R | ∃ X : Set R, (A : Set R) = rann X}) := by
    refine ⟨{1}, ?_⟩
    ext x; simp [rann]
  have hwf := wellFoundedGT_rightAnn hacc
  obtain ⟨A, hA, hmax⟩ := (@wellFounded_gt _ _ hwf).has_min C
    ⟨⟨⊥, hbot⟩, by simpa [C] using htproper⟩
  let H : Ideal R := A
  change Trace e ⊔ H ≠ ⊤ at hA
  have hH : (H : Set R) = rann (lann (H : Set R)) := by
    obtain ⟨B, hB⟩ := A.property
    change (H : Set R) = rann B at hB
    rw [hB, rann_lann_rann]
  let : H.IsTwoSided := isTwoSided_of_rann hH
  let q := Ideal.Quotient.mk H
  let : IsBezout (R ⧸ H) := IsBezout.of_surjective q Ideal.Quotient.mk_surjective
  have hqacc := acc_of_rightAnnihilator_quotient hH hacc
  have hmap : (Trace e).map q = Trace (q e) :=
    map_trace q Ideal.Quotient.mk_surjective e
  have hker : Ideal.comap q (⊥ : Ideal (R ⧸ H)) = H := by
    ext a
    exact (Submodule.mem_bot (R ⧸ H)).trans Ideal.Quotient.eq_zero_iff_mem
  have hqfaith : leftAnnihilator (Trace (q e) : Set (R ⧸ H)) = ⊥ := by
    refine le_bot_iff.mp fun y hy => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) y
    apply (Submodule.mem_bot _).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change a ∈ (H : Set R)
    rw [hH]
    intro b hb
    have hba : b * a ∈ leftAnnihilator (Trace e : Set R) := by
      intro x hx
      have hqx : q x ∈ Trace (q e) := hmap ▸ Ideal.mem_map_of_mem q hx
      have hax : a * x ∈ (H : Set R) :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hy _ hqx)
      rw [hH] at hax
      rw [mul_assoc]
      exact hax _ hb
    rw [hfaith, Submodule.mem_bot] at hba
    exact hba
  have hqcompl (J : Ideal (R ⧸ H)) [J.IsTwoSided] (hJ : rightAnn J ≠ ⊥) :
      Trace (q e) ⊔ rightAnn J = ⊤ := by
    let K := Ideal.comap q (rightAnn J)
    have hK : (K : Set R) = rann (lann (H : Set R) * (q ⁻¹' (J : Set (R ⧸ H)))) :=
      preimage_rann_quotient hH _
    have hlt : H < K := by
      rw [← hker]
      exact (Ideal.orderEmbeddingOfSurjective q Ideal.Quotient.mk_surjective).strictMono
        (bot_lt_iff_ne_bot.mpr hJ)
    have htop : Trace e ⊔ K = ⊤ := by
      by_contra hne
      exact hmax (⟨K, _, hK⟩ : RightAnnPoset R) hne hlt
    have h := congrArg (Ideal.map q) htop
    change (Ideal.map q (Trace e ⊔ Ideal.comap q (rightAnn J))) = Ideal.map q ⊤ at h
    rwa [Ideal.map_sup, hmap, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective,
      Ideal.map_top] at h
  have hqtop := trace_top_of_annihilator_complements hqacc (he.map q) hqfaith hqcompl
  have hpre := congrArg (Ideal.comap q) hqtop
  rw [← hmap, Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, hker, Ideal.comap_top]
    at hpre
  exact hA hpre

private theorem trace_central_identity [IsBezout R] (hacc : P_89.right R) {e : R}
    (he : IsIdempotentElem e) : ∃ t ∈ Trace e, t ∈ Set.center R ∧ e * t = e := by
  let T := Trace e
  let H := leftAnnihilator (T : Set R)
  let : H.IsTwoSided := leftAnn_twoSided T
  have hdcc : P_90.left R := T_120.mp hacc
  let : IsDedekindFiniteMonoid R := directlyFinite_of_dcc hdcc
  let q := Ideal.Quotient.mk H
  let : IsBezout (R ⧸ H) := IsBezout.of_surjective q Ideal.Quotient.mk_surjective
  have hqdcc := dcc_of_leftAnnihilator_quotient (H := H) rfl hdcc
  have hmap : T.map q = Trace (q e) := map_trace q Ideal.Quotient.mk_surjective e
  have hqfaith : leftAnnihilator (Trace (q e) : Set (R ⧸ H)) = ⊥ := by
    refine le_bot_iff.mp fun y hy => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := H) y
    apply (Submodule.mem_bot _).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    obtain ⟨p, hp, d, hd, _, _, hpd, _⟩ := trace_factor he hx
    have hpq : q p ∈ Trace (q e) := hmap ▸ Ideal.mem_map_of_mem q hp
    have hap : a * p ∈ H :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hy _ hpq)
    rw [← hpd, ← mul_assoc]
    exact hap _ hd
  have htop : Trace (q e) = ⊤ := trace_top_of_faithful (T_120.mpr hqdcc) (he.map q) hqfaith
  obtain ⟨t, ht, htq⟩ := Ideal.mem_image_of_mem_map_of_surjective q Ideal.Quotient.mk_surjective
    (show (1 : R ⧸ H) ∈ T.map q by rw [hmap, htop]; exact Submodule.mem_top)
  have hHt : 1 - t ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, htq, sub_self])
  have hfix (x : R) (hx : x ∈ T) : t * x = x := by
    have h := hHt x hx
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hcen := center_of_left_identity ht hfix
  exact ⟨t, ht, hcen, (Semigroup.mem_center_iff.mp hcen e).trans (hfix e (self_mem_trace e))⟩

end DartLean.BezoutAnnihilator

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_102124 : P_89.right R ∧ P_67.left R → P_144 R := by
  rintro ⟨ha, hb⟩ e he
  let : IsBezout R := hb
  obtain ⟨t, ht, hc, h⟩ := BezoutAnnihilator.trace_central_identity ha he
  exact cornerCenter_eq_centerCorner_of_mem_span he hc h ht

theorem T_102124_mirror : P_89.left R ∧ P_67.right R → P_144 R := by
  rintro ⟨ha, hb⟩
  exact (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_102124 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp ha, hb⟩)

end DartLean
