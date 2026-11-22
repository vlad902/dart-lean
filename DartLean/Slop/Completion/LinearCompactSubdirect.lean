module

public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Nakayama
public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.RingTheorems.T_228

/-! # A linearly compact subdirectly irreducible commutative ring is self-injective (Anh)

W. Xue, *Rings with Morita Duality*, LNM 1523 (1992), §6, Propositions 6.1–6.7 (after P. N. Ánh,
*Morita duality for commutative rings*, Comm. Algebra 18 (1990)).  Let `R` be commutative, local,
linearly compact, with an element `h ≠ 0` generating the smallest nonzero ideal (`R` subdirectly
irreducible: every `y ≠ 0` has `t y = h`).  Then `R` is self-injective.

Everything is elementwise ("`r` kills `I`" is `∀ y ∈ I, r * y = 0`):

* `exists_mem_iInf_mul_ne_zero` — linear compactness + `h`: for a directed family `Aᵢ` with
  `a Aᵢ ≠ 0` for all `i`, also `a (⋂ Aᵢ) ≠ 0` (Xue 3.8/6.1).
* `exists_finset_of_kills` — if `Ann I ⊆ Ann a`, some finite `s ⊆ I` has `Ann s ⊆ Ann a`
  (Xue 6.4).
* `exists_mul_kills_maximalIdeal` — for a f.g. ideal `K` and `x K ≠ 0` there is `r` with
  `r x K ≠ 0 = r x 𝔪 K` (Xue 6.2).
* `exists_eq_ann` — if `Ann I ⊆ Ann a` there is `b ∈ I` with `Ann b = Ann a` (Xue 6.5; the
  dual-space argument of the source is replaced by two elementwise minimality arguments).
* `exists_eq_mul_of_ann_eq` — `Ann a = Ann b ⟹ a ∈ R b` (Xue 6.6, Zorn + linear compactness).
* `mem_of_kills` — double annihilator condition `Ann (Ann I) = I` (Xue 6.7).
* `injective_of_P_170` — double annihilator `⟹` Ikeda–Nakayama `⟹` maps on finitely generated
  ideals extend; linear compactness glues them (Baer).
-/

@[expose] public section

universe u

namespace DartLean

namespace LinearCompactSubdirect

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- A finite subfamily of a directed family of ideals has a common lower bound in the family. -/
theorem exists_le_of_finset {ι : Type*} [Nonempty ι] {A : ι → Ideal R}
    (hdir : ∀ i j, ∃ k, A k ≤ A i ∧ A k ≤ A j) (s : Finset ι) : ∃ k, ∀ i ∈ s, A k ≤ A i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert j s _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', h1, h2⟩ := hdir k j
    refine ⟨k', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h2
    · exact h1.trans (hk i hi)

/-- **Linear compactness + monolith** (Xue, Thm 3.8 / Prop 6.1): if `a Aᵢ ≠ 0` for every member of
a nonempty directed family of ideals, then `a (⋂ Aᵢ) ≠ 0`. -/
theorem exists_mem_iInf_mul_ne_zero (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) {ι : Type u} [Nonempty ι] (A : ι → Ideal R)
    (hdir : ∀ i j, ∃ k, A k ≤ A i ∧ A k ≤ A j) (a : R) (hA : ∀ i, ∃ x ∈ A i, a * x ≠ 0) :
    ∃ x, (∀ i, x ∈ A i) ∧ a * x ≠ 0 := by
  have : ∀ i, ∃ y ∈ A i, a * y = h := fun i => by
    obtain ⟨x, hx, hax⟩ := hA i
    obtain ⟨t, ht⟩ := hsi _ hax
    exact ⟨t * x, (A i).mul_mem_left t hx, by rw [← ht]; ring⟩
  choose y hyA hya using this
  let T : ι → Ideal R := fun i => A i ⊓ LinearMap.ker (LinearMap.mulLeft R a)
  obtain ⟨x, hx⟩ := hlc ι T y fun s => by
    obtain ⟨k, hk⟩ := exists_le_of_finset hdir s
    refine ⟨y k, fun i hi => ⟨(A i).sub_mem (hk i hi (hyA k)) (hyA i), ?_⟩⟩
    simp [mul_sub, hya]
  have hxA : ∀ i, x ∈ A i := fun i => by
    have := (A i).add_mem (hx i).1 (hyA i)
    rwa [sub_add_cancel] at this
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨x, hxA, ?_⟩
  have h2 : a * (x - y i) = 0 := LinearMap.mem_ker.1 (hx i).2
  rw [mul_sub, sub_eq_zero] at h2
  rw [h2, hya]
  exact hh

/-- **Xue, Prop 6.1**: `Ann (⋂ Aᵢ) = ⋃ Ann Aᵢ` for a nonempty directed family. -/
theorem exists_kills_of_kills_iInf (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) {ι : Type u} [Nonempty ι] (A : ι → Ideal R)
    (hdir : ∀ i j, ∃ k, A k ≤ A i ∧ A k ≤ A j) (x : R)
    (hx : ∀ y, (∀ i, y ∈ A i) → x * y = 0) : ∃ i, ∀ y ∈ A i, x * y = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨y, hy, hxy⟩ := exists_mem_iInf_mul_ne_zero hlc hh hsi A hdir x hne
  exact hxy (hx y hy)

/-- **Xue, Prop 6.4**: if `Ann I ⊆ Ann a`, then already `Ann s ⊆ Ann a` for a finite `s ⊆ I`. -/
theorem exists_finset_of_kills (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) (I : Ideal R) (a : R)
    (hIa : ∀ r, (∀ y ∈ I, r * y = 0) → r * a = 0) :
    ∃ s : Finset R, (↑s : Set R) ⊆ I ∧ ∀ r, (∀ y ∈ s, r * y = 0) → r * a = 0 := by
  classical
  by_contra hne
  push Not at hne
  let ι := {s : Finset R // (↑s : Set R) ⊆ I}
  have : Nonempty ι := ⟨⟨∅, by simp⟩⟩
  let A : ι → Ideal R := fun s => (Ideal.span (s.val : Set R)).annihilator
  have hmemA : ∀ s : ι, ∀ r, r ∈ A s ↔ ∀ y ∈ s.val, r * y = 0 := fun s r => by
    simp only [A, Submodule.mem_annihilator_span, smul_eq_mul, Subtype.forall, Finset.mem_coe]
  have hdir : ∀ i j, ∃ k, A k ≤ A i ∧ A k ≤ A j := fun i j => by
    refine ⟨⟨i.val ∪ j.val, by simpa using And.intro i.property j.property⟩, fun r hr => ?_, fun r hr => ?_⟩
    · rw [hmemA] at hr ⊢; exact fun y hy => hr y (Finset.mem_union_left _ hy)
    · rw [hmemA] at hr ⊢; exact fun y hy => hr y (Finset.mem_union_right _ hy)
  obtain ⟨x, hxA, hxa⟩ := exists_mem_iInf_mul_ne_zero hlc hh hsi A hdir a fun s => by
    obtain ⟨r, hr, hra⟩ := hne s.val s.property
    exact ⟨r, (hmemA s r).2 hr, by rwa [mul_comm]⟩
  refine hxa ?_
  rw [mul_comm]
  refine hIa x fun y hy => (hmemA ⟨{y}, by simpa using hy⟩ x).1 (hxA _) y (Finset.mem_singleton_self y)

/-- Killing the generators kills the span. -/
theorem kills_span {s : Set R} {r : R} (hr : ∀ y ∈ s, r * y = 0) :
    ∀ y ∈ Ideal.span s, r * y = 0 := fun y hy => by
  have : r ∈ (Ideal.span s).annihilator :=
    (Submodule.mem_annihilator_span s r).2 fun y => hr y y.property
  exact Submodule.mem_annihilator.1 this y hy

variable [IsLocalRing R]

/-- The maximal ideal kills the monolith generator. -/
theorem mul_eq_zero_of_mem {h : R} (hh : h ≠ 0) (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h)
    {m : R} (hm : m ∈ maximalIdeal R) : m * h = 0 := by
  by_contra hne
  obtain ⟨t, ht⟩ := hsi _ hne
  have hu : IsUnit (1 - t * m) :=
    isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).mul_mem_left t hm)
  exact hh (hu.mul_left_cancel (by rw [mul_zero, sub_mul, one_mul, mul_assoc, ht, sub_self]))

/-- An element `t` with `t c = h` for some `c` killed by `𝔪` is a unit. -/
theorem isUnit_of_mul_eq {h : R} (hh : h ≠ 0) {c t : R}
    (hc : ∀ m ∈ maximalIdeal R, m * c = 0) (ht : t * c = h) : IsUnit t := by
  by_contra hne
  exact hh (ht ▸ hc t ((mem_maximalIdeal t).2 hne))

/-- **The socle is `R h`**: an element killed by `𝔪` is a multiple of `h`. -/
theorem exists_eq_mul_of_kills {h : R} (hh : h ≠ 0) (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h)
    {c : R} (hc : ∀ m ∈ maximalIdeal R, m * c = 0) : ∃ l, c = l * h := by
  by_cases hc0 : c = 0
  · exact ⟨0, by simp [hc0]⟩
  obtain ⟨t, ht⟩ := hsi c hc0
  obtain ⟨v, hv⟩ := (isUnit_of_mul_eq hh hc ht).exists_left_inv
  exact ⟨v, by rw [← ht, ← mul_assoc, hv, one_mul]⟩

/-- **Xue, Prop 6.2**, for `x K` with `K = (s)`: if `x s ≠ 0` there is `r` with `r x 𝔪 s = 0` and
`r x s ≠ 0`. -/
theorem exists_mul_kills_finset {h : R} (hh : h ≠ 0) (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h)
    (x : R) (s : Finset R) (hx : ∃ y ∈ s, x * y ≠ 0) :
    ∃ r, (∀ m ∈ maximalIdeal R, ∀ y ∈ s, r * x * (m * y) = 0) ∧ ∃ y ∈ s, r * x * y ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s _ ih =>
    by_cases hs : ∃ y ∈ s, x * y ≠ 0
    · obtain ⟨r, hr, y0, hy0, hry0⟩ := ih hs
      by_cases hra : r * x * a = 0
      · refine ⟨r, fun m hm y hy => ?_, y0, Finset.mem_insert_of_mem hy0, hry0⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [mul_left_comm, hra, mul_zero]
        · exact hr m hm y hy
      · obtain ⟨t, ht⟩ := hsi _ hra
        refine ⟨t * r, fun m hm y hy => ?_, a, Finset.mem_insert_self _ _, ?_⟩
        · rcases Finset.mem_insert.1 hy with rfl | hy
          · rw [show t * r * x * (m * y) = m * (t * (r * x * y)) by ring, ht,
              mul_eq_zero_of_mem hh hsi hm]
          · rw [show t * r * x * (m * y) = t * (r * x * (m * y)) by ring, hr m hm y hy, mul_zero]
        · rw [show t * r * x * a = t * (r * x * a) by ring, ht]; exact hh
    · push Not at hs
      have hxa : x * a ≠ 0 := by
        obtain ⟨y, hy, hxy⟩ := hx
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hxy
        · exact absurd (hs y hy) hxy
      obtain ⟨t, ht⟩ := hsi _ hxa
      refine ⟨t, fun m hm y hy => ?_, a, Finset.mem_insert_self _ _, by rw [mul_assoc, ht]; exact hh⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [show t * x * (m * y) = m * (t * (x * y)) by ring, ht, mul_eq_zero_of_mem hh hsi hm]
      · rw [show t * x * (m * y) = t * m * (x * y) by ring, hs y hy, mul_zero]

/-- **Xue, Prop 6.2** for a finitely generated ideal `K`. -/
theorem exists_mul_kills_fg {h : R} (hh : h ≠ 0) (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h)
    {K : Ideal R} (hK : K.FG) (x : R) (hx : ∃ y ∈ K, x * y ≠ 0) :
    ∃ r, (∀ m ∈ maximalIdeal R, ∀ k ∈ K, r * x * (m * k) = 0) ∧ ∃ k ∈ K, r * x * k ≠ 0 := by
  obtain ⟨s, rfl⟩ := hK
  have hs : ∃ y ∈ s, x * y ≠ 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨y, hy, hxy⟩ := hx
    exact hxy (kills_span hne y hy)
  obtain ⟨r, hr, y0, hy0, hry0⟩ := exists_mul_kills_finset hh hsi x s hs
  refine ⟨r, fun m hm k hk => ?_, y0, Ideal.subset_span hy0, hry0⟩
  have := kills_span (r := r * x * m) (s := (s : Set R))
    (fun y hy => by rw [mul_assoc]; exact hr m hm y hy) k hk
  rw [← this]; ring

/-- **Xue, Prop 6.5**: if `Ann I ⊆ Ann a`, some `b ∈ I` has `Ann b = Ann a`.

Take `K ⊆ I` minimal with `Ann K ⊆ Ann a` (Zorn, chains by Prop 6.1); it is finitely generated
(Prop 6.4).  First `Ann a ⊆ Ann K`: otherwise Prop 6.2 gives `x ∈ Ann a ∩ Ann(𝔪K)` with
`x K ≠ 0`, and `K ∩ Ann x` is a smaller member (every `w` killing it is `≡ λ x` modulo `Ann K`,
since `x K` and `w v₀` lie in the simple socle `R h`).  Then for `x₀ ∈ Ann(𝔪K) \ Ann K` and
`b ∈ K` with `x₀ b = h`, the ideal `R b + 𝔪 K` is a member, so equals `K`, and Nakayama gives
`K = R b`. -/
theorem exists_eq_ann (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) (I : Ideal R) (a : R)
    (hIa : ∀ r, (∀ y ∈ I, r * y = 0) → r * a = 0) :
    ∃ b ∈ I, ∀ r, r * b = 0 ↔ r * a = 0 := by
  classical
  by_cases ha : a = 0
  · exact ⟨0, I.zero_mem, fun r => by simp [ha]⟩
  let F : Set (Ideal R) := {L | L ≤ I ∧ ∀ r, (∀ y ∈ L, r * y = 0) → r * a = 0}
  obtain ⟨K, -, hKmin⟩ := zorn_ge_nonempty₀ F (fun c hcF hc y hy => by
    refine ⟨sInf c, ⟨(sInf_le hy).trans (hcF hy).1, fun r hr => ?_⟩, fun z hz => sInf_le hz⟩
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨L, hrL⟩ := exists_kills_of_kills_iInf hlc hh hsi (fun L : c => (L : Ideal R))
      (fun i j => by
        rcases hc.total i.property j.property with hji | hij
        · exact ⟨j, hji, le_rfl⟩
        · exact ⟨i, le_rfl, hij⟩) r
      (fun z hz => hr z (Submodule.mem_sInf.2 fun L hL => hz ⟨L, hL⟩))
    exact (hcF L.property).2 r hrL) I ⟨le_rfl, hIa⟩
  have hKF : K ≤ I ∧ ∀ r, (∀ y ∈ K, r * y = 0) → r * a = 0 := hKmin.prop
  have hmin : ∀ L : Ideal R, L ≤ K → (∀ r, (∀ y ∈ L, r * y = 0) → r * a = 0) → K ≤ L :=
    fun L hLK hL => hKmin.2 ⟨hLK.trans hKF.1, hL⟩ hLK
  -- `K` is finitely generated
  obtain ⟨s, hsK, hs⟩ := exists_finset_of_kills hlc hh hsi K a hKF.2
  have hKs : K = Ideal.span (s : Set R) :=
    le_antisymm (hmin _ (Ideal.span_le.2 hsK) fun r hr => hs r fun y hy => hr y (Ideal.subset_span hy))
      (Ideal.span_le.2 hsK)
  have hKfg : K.FG := ⟨s, hKs.symm⟩
  -- Step C: `Ann a ⊆ Ann K`
  have hC : ∀ x1, x1 * a = 0 → ∀ k ∈ K, x1 * k = 0 := by
    intro x1 hx1
    by_contra hne
    push Not at hne
    obtain ⟨r, hrJ, k0, hk0K, hk0⟩ := exists_mul_kills_fg hh hsi hKfg x1 hne
    obtain ⟨t, ht⟩ := hsi _ hk0
    have hv0K : t * k0 ∈ K := K.mul_mem_left t hk0K
    have hxv0 : r * x1 * (t * k0) = h := by rw [← ht]; ring
    have hxa : r * x1 * a = 0 := by rw [mul_assoc, hx1, mul_zero]
    let P : Ideal R := K ⊓ LinearMap.ker (LinearMap.mulLeft R (r * x1))
    have hmemP : ∀ y, y ∈ P ↔ y ∈ K ∧ r * x1 * y = 0 := fun y => by
      simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mulLeft_apply]
    have hKP := hmin P inf_le_left fun w hw => by
      have hwJ : ∀ m ∈ maximalIdeal R, ∀ k ∈ K, w * (m * k) = 0 := fun m hm k hk =>
        hw _ ((hmemP _).2 ⟨K.mul_mem_left m hk, hrJ m hm k hk⟩)
      obtain ⟨l, hl⟩ := exists_eq_mul_of_kills hh hsi (c := w * (t * k0)) fun m hm => by
        rw [show m * (w * (t * k0)) = w * (m * (t * k0)) by ring]; exact hwJ m hm _ hv0K
      have hkill : ∀ k ∈ K, (w - l * (r * x1)) * k = 0 := fun k hk => by
        obtain ⟨μ, hμ⟩ := exists_eq_mul_of_kills hh hsi (c := r * x1 * k) fun m hm => by
          rw [show m * (r * x1 * k) = r * x1 * (m * k) by ring]; exact hrJ m hm k hk
        have hP' : k - μ * (t * k0) ∈ P := (hmemP _).2 ⟨K.sub_mem hk (K.mul_mem_left μ hv0K),
          by rw [mul_sub, hμ, show r * x1 * (μ * (t * k0)) = μ * (r * x1 * (t * k0)) by ring,
            hxv0, mul_comm, sub_self]⟩
        have h1 := hw _ hP'
        calc (w - l * (r * x1)) * k
            = w * (k - μ * (t * k0)) - l * (r * x1 * k) + l * μ * (r * x1 * (t * k0)) +
              μ * (w * (t * k0) - l * (r * x1 * (t * k0))) := by ring
          _ = 0 := by rw [h1, hl, hxv0, hμ]; ring
      have := hKF.2 _ hkill
      calc w * a = (w - l * (r * x1)) * a + l * (r * x1 * a) := by ring
        _ = 0 := by rw [this, hxa]; ring
    exact hk0 ((hmemP _).1 (hKP hk0K)).2
  -- Step D: `K = R b`
  have hK1 : ∃ k ∈ K, (1 : R) * k ≠ 0 := by
    by_contra hne
    push Not at hne
    exact ha (by simpa using hKF.2 1 hne)
  obtain ⟨r0, hr0J, k1, hk1K, hk1⟩ := exists_mul_kills_fg hh hsi hKfg 1 hK1
  obtain ⟨t, ht⟩ := hsi _ hk1
  have hbK : t * k1 ∈ K := K.mul_mem_left t hk1K
  have hx0b : r0 * 1 * (t * k1) = h := by rw [← ht]; ring
  have hx0a : r0 * 1 * a ≠ 0 := fun h0 => hh (hx0b ▸ hC _ h0 _ hbK)
  have hKL := hmin (Ideal.span {t * k1} ⊔ maximalIdeal R • K)
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hbK) Submodule.smul_le_right) fun w hw => by
      have hwb : w * (t * k1) = 0 :=
        hw _ (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
      have hwJ : ∀ m ∈ maximalIdeal R, ∀ k ∈ K, w * (m * k) = 0 := fun m hm k hk =>
        hw _ (Submodule.mem_sup_right (Submodule.smul_mem_smul hm hk))
      have hwaJ : ∀ m ∈ maximalIdeal R, m * (w * a) = 0 := fun m hm => by
        have := hKF.2 (w * m) fun k hk => by rw [mul_assoc]; exact hwJ m hm k hk
        rw [← this]; ring
      obtain ⟨l, hl⟩ := exists_eq_mul_of_kills hh hsi hwaJ
      obtain ⟨v, hv⟩ := hsi _ hx0a
      have hvu : IsUnit v := isUnit_of_mul_eq hh (c := r0 * 1 * a) (fun m hm => by
        have := hKF.2 (r0 * 1 * m) fun k hk => by rw [mul_assoc]; exact hr0J m hm k hk
        rw [← this]; ring) hv
      have h1 : (w - l * v * (r0 * 1)) * a = 0 := by
        rw [sub_mul, hl, ← hv]; ring
      have h2 := hC _ h1 _ hbK
      rw [sub_mul, hwb, mul_assoc, mul_assoc, hx0b, zero_sub, neg_eq_zero] at h2
      have h3 : v * (l * h) = v * 0 := by rw [mul_zero, ← h2]; ring
      rw [hl, hvu.mul_left_cancel h3]
  have hKb : K ≤ Ideal.span {t * k1} :=
    Submodule.le_of_le_smul_of_le_jacobson hKfg (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hKL
  refine ⟨t * k1, hKF.1 hbK, fun r => ⟨fun hrb => hKF.2 r fun k hk => ?_, fun hra => hC r hra _ hbK⟩⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (hKb hk)
  rw [mul_left_comm, hrb, mul_zero]

omit [IsLocalRing R] in
/-- A finite subfamily of a chain of ideals has an upper bound in the chain (or the subfamily is
empty). -/
theorem exists_ge_of_finset {c : Set (Ideal R)} (hc : IsChain (· ≤ ·) c) (y : c)
    (s : Finset c) : ∃ k : c, ∀ i ∈ s, (i : Ideal R) ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, by simp⟩
  | insert j s _ ih =>
    obtain ⟨k, hk⟩ := ih
    rcases hc.total k.property j.property with hkj | hjk
    · exact ⟨j, fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact le_rfl
        · exact (hk i hi).trans hkj⟩
    · exact ⟨k, fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hjk
        · exact hk i hi⟩

/-- **Xue, Prop 6.6**: `Ann a = Ann b ⟹ a ∈ R b`.

Among the ideals `Ann (a - r b)` take a maximal one above a starting one that is strictly bigger
than `Ann a` (Zorn; a chain `Ann (a - rᵢ b)` is bounded because the congruences
`r ≡ rᵢ (mod Ann (b Ann (a - rᵢ b)))` are finitely solvable).  If `c = a - r b ≠ 0`, Prop 6.5
applied to `R a` gives `s` with `Ann (s a) = Ann c`, `s ∈ 𝔪`; choosing `d'` with `c d' = h` and
`t (s a) d' = h`, the element `c - t s a = (1 - t s) a - r b` has a strictly bigger annihilator. -/
theorem exists_eq_mul_of_ann_eq (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) (a b : R) (hab : ∀ r, r * a = 0 ↔ r * b = 0) :
    ∃ r, a = r * b := by
  classical
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  let A : R → Ideal R := fun c => LinearMap.ker (LinearMap.mulLeft R c)
  have hmemA : ∀ c x, x ∈ A c ↔ c * x = 0 := fun c x => LinearMap.mem_ker
  let S : Set (Ideal R) := Set.range fun r => A (a - r * b)
  obtain ⟨d, hd⟩ := hsi a ha
  have hbd : d * b ≠ 0 := fun h0 => hh (by rw [← hd]; exact (hab d).2 h0)
  obtain ⟨t₁, ht₁⟩ := hsi _ hbd
  have hdA : d ∈ A (a - t₁ * b) := by
    rw [hmemA, sub_mul, mul_comm a, hd, mul_assoc, mul_comm b, ht₁, sub_self]
  obtain ⟨M, hM1, hMmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    choose ρ hρ using fun L : c => hcS L.property
    let T : c → Ideal R := fun L => Submodule.comap (LinearMap.mulRight R b)
      (L : Ideal R).annihilator
    have hmemT : ∀ L x, x ∈ T L ↔ ∀ z ∈ (L : Ideal R), x * b * z = 0 := fun L x => by
      simp only [T, Submodule.mem_comap, LinearMap.mulRight_apply, Submodule.mem_annihilator,
        smul_eq_mul]
    have hρL : ∀ (L : c), ∀ z ∈ (L : Ideal R), (a - ρ L * b) * z = 0 := fun L z hz => by
      rw [← hρ L] at hz; exact (hmemA _ _).1 hz
    obtain ⟨r, hr⟩ := hlc c T ρ fun s => by
      obtain ⟨k, hk⟩ := exists_ge_of_finset hc ⟨y, hy⟩ s
      refine ⟨ρ k, fun L hL => (hmemT _ _).2 fun z hz => ?_⟩
      have h1 := hρL L z hz
      have h2 := hρL k z (hk L hL hz)
      calc (ρ k - ρ L) * b * z = (a - ρ L * b) * z - (a - ρ k * b) * z := by ring
        _ = 0 := by rw [h1, h2, sub_zero]
    refine ⟨A (a - r * b), ⟨r, rfl⟩, fun L hL z hz => (hmemA _ _).2 ?_⟩
    have h1 := hρL ⟨L, hL⟩ z hz
    have h2 := (hmemT _ _).1 (hr ⟨L, hL⟩) z hz
    calc (a - r * b) * z = (a - ρ ⟨L, hL⟩ * b) * z - (r - ρ ⟨L, hL⟩) * b * z := by ring
      _ = 0 := by rw [h1, h2, sub_zero]) (A (a - t₁ * b)) ⟨t₁, rfl⟩
  obtain ⟨r, hrM⟩ := hMmax.prop
  replace hrM : M = A (a - r * b) := hrM.symm
  by_cases hc : a - r * b = 0
  · exact ⟨r, sub_eq_zero.1 hc⟩
  exfalso
  have hdM : (a - r * b) * d = 0 := (hmemA _ _).1 (hrM ▸ hM1 hdA :)
  -- Prop 6.5 for `R a` and `c = a - r b`
  obtain ⟨b', hb'a, hb'⟩ := exists_eq_ann hlc hh hsi (Ideal.span {a}) (a - r * b) fun x hx => by
    have hxa : x * a = 0 := hx a (Ideal.mem_span_singleton_self a)
    rw [mul_sub, hxa, mul_left_comm, (hab x).1 hxa, mul_zero, sub_zero]
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hb'a
  have hsJ : s ∈ maximalIdeal R := by
    by_contra hs
    obtain ⟨v, hv⟩ := ((notMem_maximalIdeal).1 hs).exists_left_inv
    have h1 : d * (s * a) = 0 := (hb' d).2 (by rw [mul_comm]; exact hdM)
    apply hh
    rw [← hd, show d * a = v * (d * (s * a)) by rw [mul_left_comm d, ← mul_assoc, hv, one_mul],
      h1, mul_zero]
  obtain ⟨d', hd'⟩ := hsi _ hc
  have hsad : d' * (s * a) ≠ 0 := fun h0 => hh (by rw [← hd']; exact (hb' d').1 h0)
  obtain ⟨t, ht⟩ := hsi _ hsad
  have hu : IsUnit (1 - t * s) :=
    isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).mul_mem_left t hsJ)
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hkey : a - v * r * b = v * ((a - r * b) - t * (s * a)) := by
    calc a - v * r * b = (v * (1 - t * s)) * a - v * r * b := by rw [hv, one_mul]
      _ = v * ((a - r * b) - t * (s * a)) := by ring
  have hle : M ≤ A (a - v * r * b) := fun x hx => by
    rw [hrM] at hx
    have hx1 : (a - r * b) * x = 0 := (hmemA _ _).1 hx
    have hx2 : x * (s * a) = 0 := (hb' x).2 (by rw [mul_comm]; exact hx1)
    rw [hmemA, hkey]
    calc v * ((a - r * b) - t * (s * a)) * x = v * ((a - r * b) * x - t * (x * (s * a))) := by ring
      _ = 0 := by rw [hx1, hx2]; ring
  have hd'A : d' ∈ A (a - v * r * b) := by
    rw [hmemA, hkey]
    calc v * ((a - r * b) - t * (s * a)) * d' = v * (d' * (a - r * b) - t * (d' * (s * a))) := by
          ring
      _ = 0 := by rw [hd', ht, sub_self, mul_zero]
  have hd'M : d' ∈ M := hMmax.2 ⟨v * r, rfl⟩ hle hd'A
  rw [hrM] at hd'M
  apply hh
  rw [← hd', mul_comm]
  exact (hmemA _ _).1 hd'M

/-- **Xue, Prop 6.7, double annihilator condition**: `Ann (Ann I) = I` for every ideal `I`. -/
theorem mem_of_kills (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) (I : Ideal R) (a : R)
    (hIa : ∀ r, (∀ y ∈ I, r * y = 0) → r * a = 0) : a ∈ I := by
  obtain ⟨b, hbI, hb⟩ := exists_eq_ann hlc hh hsi I a hIa
  obtain ⟨r, rfl⟩ := exists_eq_mul_of_ann_eq hlc hh hsi _ b fun x => (hb x).symm
  exact I.mul_mem_left r hbI

/-- **Xue, Prop 6.7 `(1) ⟹ (2)` (Ánh)**: a commutative local linearly compact ring with a monolith
generator `h` is self-injective.  Double annihilators give Ikeda–Nakayama
(`Ann (A ∩ B) = Ann A + Ann B`), hence extension of maps on finitely generated ideals; linear
compactness glues these (Baer). -/
theorem injective (hlc : P_170.left R) {h : R} (hh : h ≠ 0)
    (hsi : ∀ y : R, y ≠ 0 → ∃ t, t * y = h) : Module.Injective R R := by
  classical
  have DA := mem_of_kills hlc hh hsi
  -- Ikeda–Nakayama
  have hIN : ∀ A B : Ideal R, ∀ x, (∀ y ∈ A ⊓ B, x * y = 0) →
      ∃ q1 q2, x = q1 + q2 ∧ (∀ y ∈ A, q1 * y = 0) ∧ (∀ y ∈ B, q2 * y = 0) := by
    intro A B x hx
    have hmem : x ∈ A.annihilator ⊔ B.annihilator := DA _ x fun r hr => by
      have hrA : r ∈ A := DA A r fun q hq => by
        rw [mul_comm]
        exact hr q (Submodule.mem_sup_left (Submodule.mem_annihilator.2 fun y hy => hq y hy))
      have hrB : r ∈ B := DA B r fun q hq => by
        rw [mul_comm]
        exact hr q (Submodule.mem_sup_right (Submodule.mem_annihilator.2 fun y hy => hq y hy))
      rw [mul_comm]
      exact hx r ⟨hrA, hrB⟩
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := Submodule.mem_sup.1 hmem
    exact ⟨q1, q2, rfl, fun y hy => Submodule.mem_annihilator.1 hq1 y hy,
      fun y hy => Submodule.mem_annihilator.1 hq2 y hy⟩
  -- maps on finitely generated subideals are multiplications
  have hfin : ∀ (I : Ideal R) (g : I →ₗ[R] R) (s : Finset I),
      ∃ x : R, ∀ i ∈ s, x * (i : R) = g i := by
    intro I g s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert j s _ ih =>
      obtain ⟨x1, hx1⟩ := ih
      have hgj : g j ∈ Ideal.span {(j : R)} := DA _ _ fun r hr => by
        have hrj : r • j = 0 := Subtype.ext (by
          simpa using hr j (Ideal.mem_span_singleton_self _))
        rw [← smul_eq_mul, ← map_smul, hrj, map_zero]
      obtain ⟨x2, hx2⟩ := Ideal.mem_span_singleton'.1 hgj
      let D : Submodule R I := LinearMap.ker (g - (LinearMap.mulLeft R x1).comp I.subtype)
      have hsD : Submodule.span R (s : Set I) ≤ D := Submodule.span_le.2 fun i hi => by
        simp only [D, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply, hx1 i hi,
          sub_self]
      let A : Ideal R := (Submodule.span R (s : Set I)).map I.subtype
      obtain ⟨q1, q2, hq, hq1, hq2⟩ := hIN A (Ideal.span {(j : R)}) (x1 - x2) fun z hz => by
        obtain ⟨hzA, hzB⟩ := Submodule.mem_inf.1 hz
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hzA
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hzB
        have hyD : g y = x1 * y := by
          have := hsD hy
          simp only [D, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
            Submodule.subtype_apply, LinearMap.mulLeft_apply, sub_eq_zero] at this
          exact this
        have hyc : y = c • j := Subtype.ext (by simpa using hc.symm)
        have hgy : g y = x2 * y := by
          rw [hyc, map_smul, smul_eq_mul, ← hx2]
          simp only [Submodule.coe_smul, smul_eq_mul]
          ring
        simp only [Submodule.subtype_apply]
        rw [sub_mul, ← hyD, ← hgy, sub_self]
      refine ⟨x1 - q1, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have : x1 - q1 = x2 + q2 := by rw [sub_eq_iff_eq_add.1 hq]; ring
        rw [this, add_mul, hx2, hq2 _ (Ideal.mem_span_singleton_self _), add_zero]
      · rw [sub_mul, hx1 i hi, hq1 (i : R) (Submodule.mem_map_of_mem (Submodule.subset_span hi)),
          sub_zero]
  refine Module.Baer.injective fun I g => ?_
  choose c hc using fun i : I => hfin I g {i}
  have hc' : ∀ i : I, c i * (i : R) = g i := fun i => hc i i (Finset.mem_singleton_self i)
  let T : I → Ideal R := fun i => LinearMap.ker (LinearMap.mulRight R (i : R))
  obtain ⟨m, hm⟩ := hlc I T c fun s => by
    obtain ⟨x, hx⟩ := hfin I g s
    refine ⟨x, fun i hi => ?_⟩
    simp only [T, LinearMap.mem_ker, LinearMap.mulRight_apply, sub_mul, hx i hi, hc', sub_self]
  refine ⟨LinearMap.mulLeft R m, fun x hx => ?_⟩
  have := hm ⟨x, hx⟩
  simp only [T, LinearMap.mem_ker, LinearMap.mulRight_apply, sub_mul, sub_eq_zero, hc'] at this
  exact this

omit [IsLocalRing R] in
/-- A commutative subdirectly irreducible ring has a **monolith generator**: some `h ≠ 0` lies in
every nonzero ideal, i.e. `t y = h` is solvable for every `y ≠ 0`. -/
theorem exists_monolith (hsi : P_178 R) : ∃ h : R, h ≠ 0 ∧ ∀ y : R, y ≠ 0 → ∃ t, t * y = h := by
  obtain ⟨I, hI, hmin⟩ := hsi
  obtain ⟨h, hhI, hh⟩ : ∃ h ∈ I, h ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hI (TwoSidedIdeal.ext fun x => ⟨fun hx => hne x hx, fun hx => by
      rw [TwoSidedIdeal.mem_bot] at hx; rw [hx]; exact I.zero_mem⟩)
  refine ⟨h, hh, fun y hy => ?_⟩
  have hne : (Ideal.span {y}).toTwoSided ≠ ⊥ := by
    intro hc
    have hy' : y ∈ (Ideal.span {y}).toTwoSided :=
      Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton_self y)
    rw [hc, TwoSidedIdeal.mem_bot] at hy'
    exact hy hy'
  exact Ideal.mem_span_singleton'.1 (Ideal.mem_toTwoSided.mp (hmin _ hne hhI))

omit [IsLocalRing R] in
/-- A subdirectly irreducible commutative ring has only the trivial idempotents. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem (hsi : P_178 R) {e : R} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨h, hh, hgen⟩ := exists_monolith hsi
  by_contra hne
  push Not at hne
  obtain ⟨t, ht⟩ := hgen e hne.1
  obtain ⟨t', ht'⟩ := hgen (1 - e) (sub_ne_zero.2 (Ne.symm hne.2))
  apply hh
  calc h = t * e * e := by rw [mul_assoc, he.eq, ht]
    _ = t' * ((1 - e) * e) := by rw [ht, ← ht']; ring
    _ = 0 := by rw [sub_mul, one_mul, he.eq, sub_self, mul_zero]

omit [IsLocalRing R] in
/-- A linearly compact subdirectly irreducible commutative ring is local. -/
theorem isLocalRing_of_P_170 (hlc : P_170.left R) (hsi : P_178 R) : IsLocalRing R := by
  obtain ⟨h, hh, -⟩ := exists_monolith hsi
  have : Nontrivial R := ⟨⟨h, 0, hh⟩⟩
  exact T_228.isLocalRing_of ⟨⟨⟨mul_comm⟩⟩, fun e he _ => eq_zero_or_eq_one_of_isIdempotentElem hsi he,
    p25_of_isLinearlyCompact hlc⟩

omit [IsLocalRing R] in
/-- **Xue, Prop 6.7 `(1) ⟹ (2)`**: a linearly compact subdirectly irreducible commutative ring is
self-injective. -/
theorem injective_of_P_170_of_P_178 (hlc : P_170.left R) (hsi : P_178 R) :
    Module.Injective R R := by
  have := isLocalRing_of_P_170 hlc hsi
  obtain ⟨h, hh, hgen⟩ := exists_monolith hsi
  exact injective hlc hh hgen

end LinearCompactSubdirect

end DartLean
