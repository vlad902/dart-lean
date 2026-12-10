module

public import DartLean.Slop.FPF.FPFSocleDefectHelpers
public import DartLean.Slop.FPF.FPFNoetherianOre

@[expose] public section

universe u

namespace DartLean

/-! # Spreading and uniform left ideals -/

namespace FPFSelfInj

open FPFDefect

section Basic

variable {R : Type u} [Ring R]

/-- A nonzero idempotent is not left singular. -/
theorem eq_zero_of_isEssential_lann {g : R} (hg : IsIdempotentElem g)
    (h : IsEssential (lann g)) : g = 0 := by
  by_contra h0
  refine h (Submodule.span R {g}) (by simpa using h0) (eq_bot_iff.mpr fun r hr => ?_)
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr2
  have := mem_lann.mp hr1
  rw [smul_eq_mul, mul_assoc, hg.eq] at this
  simp [smul_eq_mul, this]

/-- Elementwise essentiality along an idempotent `g`: a left ideal containing `R (1 - g)` and
meeting every nonzero cyclic submodule of `R g` is essential. -/
theorem isEssential_of_idem {g : R} (hg : IsIdempotentElem g) {L : Ideal R}
    (h1 : ∀ t, t * g = 0 → t ∈ L)
    (h2 : ∀ w, w * g = w → w ≠ 0 → ∃ r, r * w ≠ 0 ∧ r * w ∈ L) : IsEssential L := by
  refine isEssential_of_forall_exists_mul fun x hx => ?_
  by_cases hxg : x * g = 0
  · exact ⟨1, by simpa using hx, by simpa using h1 x hxg⟩
  · obtain ⟨r, hr0, hrL⟩ := h2 (x * g) (by rw [mul_assoc, hg.eq]) hxg
    refine ⟨r, fun h => hr0 (by rw [← mul_assoc, h, zero_mul]), ?_⟩
    have : r * x = r * (x * g) + r * x * (1 - g) := by noncomm_ring
    rw [this]
    refine L.add_mem hrL (h1 _ ?_)
    rw [mul_assoc, sub_mul, one_mul, hg.eq, sub_self, mul_zero]

variable (hinj : Module.Injective R R)
include hinj

/-- Over a left self-injective ring every map from a left ideal to `R` is a right
multiplication. -/
theorem exists_mul_extend (L : Ideal R) (φ : L →ₗ[R] R) :
    ∃ c : R, ∀ w : L, φ w = (w : R) * c := by
  obtain ⟨φ', hφ'⟩ := Module.Baer.of_injective hinj L φ
  refine ⟨φ' 1, fun w => ?_⟩
  rw [← hφ' w w.property, ← smul_eq_mul, ← φ'.map_smul, smul_eq_mul, mul_one]

/-- An injective right multiplication on a left ideal `E` has a left inverse right
multiplication. -/
theorem exists_mul_inverse (E : Ideal R) (t : R) (h : ∀ w ∈ E, w * t = 0 → w = 0) :
    ∃ s : R, ∀ w ∈ E, w * t * s = w := by
  let f : E →ₗ[R] R := LinearMap.toSpanSingleton R R t ∘ₗ E.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun w hw => Subtype.ext ?_
    exact h w w.property (by simpa [f] using hw)
  let ψ : LinearMap.range f →ₗ[R] R :=
    E.subtype ∘ₗ (LinearEquiv.ofInjective f hf).symm.toLinearMap
  obtain ⟨s, hs⟩ := exists_mul_extend hinj _ ψ
  refine ⟨s, fun w hw => ?_⟩
  have := hs (LinearEquiv.ofInjective f hf ⟨w, hw⟩)
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, Submodule.subtype_apply, LinearEquiv.ofInjective_apply] at this
  rw [show w * t = f ⟨w, hw⟩ by simp [f]]
  exact this.symm

/-- **Spreading maps.**  Right multiplications by `a k` on an independent family of left ideals
`Z k` are realised by one right multiplication. -/
theorem exists_mul_of_iSupIndep (Z : ℕ → Ideal R) (hZ : iSupIndep Z) (a : ℕ → R) :
    ∃ c : R, ∀ k, ∀ w ∈ Z k, w * c = w * a k := by
  classical
  let G := DFinsupp.lsum ℕ (M := fun k => Z k) fun k => (Z k).subtype
  have hG : Function.Injective G := hZ.dfinsupp_lsum_injective
  let F := DFinsupp.lsum ℕ (M := fun k => Z k) fun k =>
    LinearMap.toSpanSingleton R R (a k) ∘ₗ (Z k).subtype
  let ψ : LinearMap.range G →ₗ[R] R := F ∘ₗ (LinearEquiv.ofInjective G hG).symm.toLinearMap
  obtain ⟨c, hc⟩ := exists_mul_extend hinj _ ψ
  refine ⟨c, fun k w hw => ?_⟩
  have := hc (LinearEquiv.ofInjective G hG (DFinsupp.single k ⟨w, hw⟩))
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofInjective_apply] at this
  simpa [F, G, DFinsupp.lsum_single] using this.symm

end Basic

section KeyLemma

variable {R : Type u} [Ring R]

/-- **The spreading criterion** (left-handed; no self-injectivity).  In a left FPF ring
let `g` be an idempotent and `E'` an essential left ideal such that every nonzero `z ∈ R g` has
a right multiple `z c ∉ E'`.  Then `g = 0`.

With `C` a complement of `l(R g R)`, the cyclic `R ⧸ E' ⊕ R ⧸ C` is faithful (a two-sided ideal
inside `E'` kills `g`), so `1 = ∑ s z₁ + s z₂` with `E' z₁ = 0`, `C z₂ = 0`; every `s z g` is left
singular, hence so is `g`. -/
theorem eq_zero_of_spread (hfpf : P_79.left R) {g : R} (hg : IsIdempotentElem g) {E' : Ideal R}
    (hE' : IsEssential E') (hsp : ∀ z, z * g = z → z ≠ 0 → ∃ c, z * c ∉ E') : g = 0 := by
  classical
  obtain ⟨C, hAC, hACess⟩ := exists_disjoint_sup_essential (annDefect g)
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf E' C (by
      intro r h1 h2
      have hrA : r ∈ annDefect g := by
        intro t
        by_contra hne
        obtain ⟨c, hc⟩ := hsp (r * t * g) (by rw [mul_assoc, hg.eq]) hne
        exact hc (by rw [show r * t * g * c = r * (t * g * c) by noncomm_ring]; exact h1 _)
      have := hAC.le_bot ⟨hrA, by simpa using h2 1⟩
      simpa using this)
  have hsumE : ∑ i, (s₁ i * (z₁ i * g) + s₂ i * (z₂ i * g)) = g := by
    calc ∑ i, (s₁ i * (z₁ i * g) + s₂ i * (z₂ i * g))
        = (∑ i, (s₁ i * z₁ i + s₂ i * z₂ i)) * g := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [add_mul, mul_assoc]
      _ = g := by rw [hsum, one_mul]
  have hess : IsEssential (lann g) := by
    rw [← hsumE]
    refine isEssential_lann_sum _ _ fun i _ => isEssential_lann_add
      (isEssential_lann_mul (IsEssential.mono (fun r hr => ?_) hE'))
      (isEssential_lann_mul (IsEssential.mono (sup_le (fun a ha => ?_) (fun c hc => ?_)) hACess))
    · rw [mem_lann, ← mul_assoc, hz₁ i r hr, zero_mul]
    · rw [mem_lann, ← mul_assoc]; exact ha (z₂ i)
    · rw [mem_lann, ← mul_assoc, hz₂ i c hc, zero_mul]
  exact eq_zero_of_isEssential_lann hg hess

end KeyLemma

section IndependentIdeals

variable {R : Type u} [Ring R]

/-- A nonzero left ideal with no uniform left ideal inside contains an infinite independent family
of nonzero left ideals (the recursion of `exists_isUniformSubmodule`, kept inside `A`). -/
theorem exists_iSupIndep_of_no_uniform {A : Ideal R} (hA : A ≠ ⊥)
    (hcon : ∀ U : Ideal R, U ≤ A → ¬ IsUniformSubmodule U) :
    ∃ f : ℕ → Ideal R, (∀ n, f n ≠ ⊥) ∧ (∀ n, f n ≤ A) ∧ iSupIndep f := by
  classical
  have key : ∀ S : Ideal R, ∃ KL : Ideal R × Ideal R,
      S ≤ A → S ≠ ⊥ → KL.1 ≤ S ∧ KL.2 ≤ S ∧ KL.1 ≠ ⊥ ∧ KL.2 ≠ ⊥ ∧ Disjoint KL.1 KL.2 := by
    intro S
    by_cases hS : S ≤ A ∧ S ≠ ⊥
    · have h' : ¬ ∀ K L : Ideal R, K ≤ S → L ≤ S → K ≠ ⊥ → L ≠ ⊥ → K ⊓ L ≠ ⊥ :=
        fun hall => hcon S hS.1 ⟨hS.2, hall⟩
      push Not at h'
      obtain ⟨K, L, hKS, hLS, hK0, hL0, hKL⟩ := h'
      exact ⟨(K, L), fun _ _ => ⟨hKS, hLS, hK0, hL0, disjoint_iff.mpr hKL⟩⟩
    · exact ⟨(⊥, ⊥), fun h1 h2 => absurd ⟨h1, h2⟩ hS⟩
  choose KL hKL using key
  set B : ℕ → Ideal R := fun n => Nat.rec A (fun _ S => (KL S).2) n with hB
  set f : ℕ → Ideal R := fun n => (KL (B n)).1 with hfdef
  have hgood : ∀ n, B n ≤ A ∧ B n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hA⟩
    | succ n ih =>
        obtain ⟨-, h2, -, h4, -⟩ := hKL (B n) ih.1 ih.2
        exact ⟨h2.trans ih.1, h4⟩
  have hstep : ∀ n, f n ≤ B n ∧ B (n + 1) ≤ B n ∧ f n ≠ ⊥ ∧ Disjoint (f n) (B (n + 1)) := by
    intro n
    obtain ⟨h1, h2, h3, -, h5⟩ := hKL (B n) (hgood n).1 (hgood n).2
    exact ⟨h1, h2, h3, h5⟩
  have hinv : ∀ n, Disjoint (B n) ((Finset.range n).sup f) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert, disjoint_iff, ← le_bot_iff]
        have hmod : (f n ⊔ (Finset.range n).sup f) ⊓ B n = f n := by
          rw [sup_inf_assoc_of_le _ (hstep n).1, disjoint_iff.mp ih.symm, sup_bot_eq]
        have h1 : B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f) ≤ f n := by
          calc B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f)
                ≤ B n ⊓ (f n ⊔ (Finset.range n).sup f) := inf_le_inf_right _ (hstep n).2.1
            _ = (f n ⊔ (Finset.range n).sup f) ⊓ B n := inf_comm ..
            _ = f n := hmod
        calc B (n + 1) ⊓ (f n ⊔ (Finset.range n).sup f) ≤ f n ⊓ B (n + 1) :=
              le_inf h1 inf_le_left
          _ = ⊥ := disjoint_iff.mp (hstep n).2.2.2
  exact ⟨f, fun n => (hstep n).2.2.1, fun n => (hstep n).1.trans (hgood n).1,
    iSupIndep_nat_of_disjoint_sup_range f fun n => (hinv n).mono_left (hstep n).1⟩

end IndependentIdeals

section Uniform

variable {R : Type u} [Ring R]

/-- **The corner of a uniform summand is local modulo singular elements.**  If `R g` is uniform
(`g` idempotent, `R` left self-injective), every `t ∈ g R g` is left singular or has a right
inverse in `g R g`. -/
theorem corner_local (hinj : Module.Injective R R) {g : R} (hg : IsIdempotentElem g)
    {E : Ideal R} (hE : ∀ r, r ∈ E ↔ r * g = r) (hU : IsUniformSubmodule E) {t : R}
    (htl : g * t = t) (htr : t * g = t) :
    IsEssential (lann t) ∨ ∃ s, g * s = s ∧ s * g = s ∧ t * s = g := by
  have hgE : g ∈ E := (hE g).mpr hg.eq
  by_cases hinjt : ∀ w ∈ E, w * t = 0 → w = 0
  · right
    obtain ⟨s₀, hs₀⟩ := exists_mul_inverse hinj E t hinjt
    refine ⟨g * s₀ * g, by simp only [← mul_assoc, hg.eq], by rw [mul_assoc, hg.eq], ?_⟩
    have := hs₀ g hgE
    rw [htl] at this
    rw [← mul_assoc, ← mul_assoc, htr, this, hg.eq]
  · left
    push Not at hinjt
    obtain ⟨w, hwE, hwt, hw0⟩ := hinjt
    refine isEssential_of_idem hg (fun t' ht' => ?_) fun w' hw' hw'0 => ?_
    · rw [mem_lann, ← htl, ← mul_assoc, ht', zero_mul]
    · have hw'E : w' ∈ E := (hE w').mpr hw'
      have hspan : ∀ v ∈ E, v ≠ 0 → Submodule.span R {v} ≤ E ∧ Submodule.span R {v} ≠ ⊥ :=
        fun v hv hv0 => ⟨(Submodule.span_singleton_le_iff_mem _ _).mpr hv, by simpa using hv0⟩
      obtain ⟨h1, h2⟩ := hspan w' hw'E hw'0
      obtain ⟨h3, h4⟩ := hspan w hwE hw0
      obtain ⟨v, ⟨hv1, hv2⟩, hv0⟩ := (Submodule.ne_bot_iff _).mp (hU.2 _ _ h1 h3 h2 h4)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.mp hv2
      refine ⟨r, by simpa using hv0, ?_⟩
      rw [mem_lann, ← smul_eq_mul r w', ← hr', smul_eq_mul, mul_assoc, hwt, mul_zero]

end Uniform

end FPFSelfInj

end DartLean
