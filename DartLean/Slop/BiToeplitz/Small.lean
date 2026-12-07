module

public import DartLean.Slop.BiToeplitz.Rings

@[expose] public section

/-! # The bi-Toeplitz model: bounded reach, the ideal of small families, and the symbol

Part of the proof that the bi-Toeplitz ring `Q` is von Neumann regular.

* `RegQ.HasReach b r` — eventually `deg (b_k f) < n + r` whenever `deg f < n`; every element of
  `Q` has bounded reach (`RegQ.boundedReach_of_mem_Q`);
* `RegQ.IsSmall b` — for some `d`, eventually `b_k` maps every `f` with `deg f + d < k` into
  polynomials of degree `< d` ("`b` is bottom-plus-top supported").  The small families form a
  two-sided ideal for multiplication by families of bounded reach; they contain `⊕_k End(V_k)`,
  `1 - m_g D_g`, `1 - D_g m_g` (`g ≠ 0`) and the commutators `D_c m_h - m_h D_c`;
* `RegQ.hasSym_of_mem_Q` — every `q ∈ Q` is congruent modulo small families to some
  `m_h D_g` with `g ≠ 0`;
* `RegQ.exists_small_sub_mul_mul` — hence for every `q ∈ Q` there is `x ∈ Q` with `q - q x q`
  small (the quotient of `Q` by the small families is a homomorphic image of `K(t)`).
-/

open Polynomial Filter

namespace DartLean

namespace BiToeplitz

namespace RegQ

variable {K : Type*} [Field K]

/-! ### Bounded reach -/

/-- `b` has reach `≤ r`: eventually, `deg f < n` implies `deg (b_k f) < n + r`. -/
def HasReach (b : B K) (r : ℕ) : Prop :=
  ∀ᶠ k in atTop, ∀ (n : ℕ) (f : V K k), (toPoly f).degree < n →
    (toPoly (b k f)).degree < ((n + r : ℕ) : WithBot ℕ)

/-- `b` has bounded reach. -/
def BoundedReach (b : B K) : Prop := ∃ r, HasReach b r

theorem HasReach.mono {b : B K} {r r' : ℕ} (h : HasReach b r) (hr : r ≤ r') : HasReach b r' :=
  Filter.Eventually.mono h fun _ hk n f hf =>
    (hk n f hf).trans_le (show ((n + r : ℕ) : WithBot ℕ) ≤ ((n + r' : ℕ) : WithBot ℕ) by
      exact_mod_cast (show n + r ≤ n + r' by omega))

theorem hasReach_of_eventually_eq {a b : B K} (h : HasReach a r) (he : ∀ᶠ k in atTop, a k = b k) :
    HasReach b r :=
  (h.and he).mono fun k hk n f hf => by rw [← hk.2]; exact hk.1 n f hf

theorem hasReach_of_mem_finSupp {z : B K} (hz : z ∈ finSupp K) : HasReach z 0 :=
  hz.mono fun k hk n f _ => by simp [hk]

theorem hasReach_zero : HasReach (0 : B K) 0 := hasReach_of_mem_finSupp (zero_mem _)

theorem hasReach_one : HasReach (1 : B K) 0 :=
  Eventually.of_forall fun k n f hf => by simpa using hf

theorem HasReach.add {a b : B K} {r s : ℕ} (ha : HasReach a r) (hb : HasReach b s) :
    HasReach (a + b) (max r s) := by
  filter_upwards [ha, hb] with k hk hk' n f hf
  have h1 := (hk n f hf).trans_le
    (show ((n + r : ℕ) : WithBot ℕ) ≤ ((n + max r s : ℕ) : WithBot ℕ) by
      exact_mod_cast (show n + r ≤ n + max r s by omega))
  have h2 := (hk' n f hf).trans_le
    (show ((n + s : ℕ) : WithBot ℕ) ≤ ((n + max r s : ℕ) : WithBot ℕ) by
      exact_mod_cast (show n + s ≤ n + max r s by omega))
  simp only [Pi.add_apply, LinearMap.add_apply, map_add]
  exact (degree_add_le _ _).trans_lt (max_lt h1 h2)

theorem HasReach.neg {a : B K} {r : ℕ} (ha : HasReach a r) : HasReach (-a) r :=
  Filter.Eventually.mono ha fun k hk n f hf => by simpa using hk n f hf

theorem HasReach.mul {a b : B K} {r s : ℕ} (ha : HasReach a r) (hb : HasReach b s) :
    HasReach (a * b) (s + r) := by
  filter_upwards [ha, hb] with k hk hk' n f hf
  have := hk (n + s) _ (hk' n f hf)
  simpa [Pi.mul_apply, mul_apply_eq_comp, add_assoc] using this

theorem degree_toPoly_lt_natDegree_succ {k : ℕ} (f : V K k) :
    (toPoly f).degree < (((toPoly f).natDegree + 1 : ℕ) : WithBot ℕ) :=
  degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)

theorem natDegree_le_of_degree_lt {p : K[X]} {n : ℕ} (h : p.degree < ((n + 1 : ℕ) : WithBot ℕ)) :
    p.natDegree ≤ n := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have := (natDegree_lt_iff_degree_lt hp).2 h
  omega

theorem natDegree_lt_of_degree_lt {p : K[X]} {n : ℕ} (h : p.degree < (n : WithBot ℕ)) (hn : 0 < n) :
    p.natDegree < n := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using hn
  exact (natDegree_lt_iff_degree_lt hp).2 h

theorem degree_lt_of_natDegree_lt {p : K[X]} {n : ℕ} (h : p.natDegree < n) :
    p.degree < (n : WithBot ℕ) :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

section Ops

variable (C : ChiData K)

theorem hasReach_mFam (g : K[X]) : HasReach (C.mFam g) g.natDegree := by
  refine Eventually.of_forall fun k n f hf => ?_
  rw [ChiData.mFam_apply, ChiData.toPoly_m]
  refine degree_modByMonic_le_left.trans_lt ?_
  rcases eq_or_ne (toPoly f) 0 with h0 | h0
  · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  have hn : (toPoly f).natDegree < n := (natDegree_lt_iff_degree_lt h0).2 hf
  refine degree_le_natDegree.trans_lt ?_
  have := natDegree_mul_le (p := g) (q := toPoly f)
  exact_mod_cast (by omega : (g * toPoly f).natDegree < n + g.natDegree)

theorem hasReach_DFam (g : K[X]) : HasReach (DFam g : B K) 0 :=
  Eventually.of_forall fun k n f hf => by
    rw [DFam_apply, toPoly_D, add_zero]; exact (degree_div_le _ _).trans_lt hf

theorem boundedReach_of_mem_A {a : B K} (ha : a ∈ C.A) : BoundedReach a := by
  refine C.A_induction (p := BoundedReach) (fun g => ⟨_, hasReach_mFam C g⟩)
    (fun g => ⟨_, hasReach_DFam g⟩) ⟨_, hasReach_zero⟩ ⟨_, hasReach_one⟩ ?_ ?_ ?_ ha
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩; exact ⟨_, hr.add hs⟩
  · rintro a ⟨r, hr⟩; exact ⟨_, hr.neg⟩
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩; exact ⟨_, hr.mul hs⟩

theorem boundedReach_of_mem_Q {q : B K} (hq : q ∈ C.Q) : BoundedReach q := by
  obtain ⟨a, ha, z, hz, rfl⟩ := C.mem_Q_iff_exists_add.1 hq
  obtain ⟨r, hr⟩ := boundedReach_of_mem_A C ha
  exact ⟨_, hr.add (hasReach_of_mem_finSupp hz)⟩

end Ops

/-! ### Small families -/

/-- `b` is **small**: for some `d`, eventually `deg f + d < k` implies `deg (b_k f) < d`. -/
def IsSmall (b : B K) : Prop :=
  ∃ d : ℕ, ∀ᶠ k in atTop, ∀ f : V K k, (toPoly f).natDegree + d < k →
    (toPoly (b k f)).degree < (d : WithBot ℕ)

theorem isSmall_iff_mono {b : B K} :
    IsSmall b ↔ ∃ d₀, ∀ d, d₀ ≤ d → ∀ᶠ k in atTop, ∀ f : V K k,
      (toPoly f).natDegree + d < k → (toPoly (b k f)).degree < (d : WithBot ℕ) := by
  constructor
  · rintro ⟨d₀, h⟩
    refine ⟨d₀, fun d hd => h.mono fun k hk f hf => ?_⟩
    exact (hk f (by omega)).trans_le (by exact_mod_cast hd)
  · rintro ⟨d₀, h⟩; exact ⟨d₀, h d₀ le_rfl⟩

theorem isSmall_of_mem_finSupp {z : B K} (hz : z ∈ finSupp K) : IsSmall z :=
  ⟨0, hz.mono fun k hk f _ => by simp [hk]⟩

theorem isSmall_zero : IsSmall (0 : B K) := isSmall_of_mem_finSupp (zero_mem _)

theorem IsSmall.add {a b : B K} (ha : IsSmall a) (hb : IsSmall b) : IsSmall (a + b) := by
  obtain ⟨d₁, h₁⟩ := isSmall_iff_mono.1 ha
  obtain ⟨d₂, h₂⟩ := isSmall_iff_mono.1 hb
  refine ⟨max d₁ d₂, ?_⟩
  filter_upwards [h₁ _ (le_max_left d₁ d₂), h₂ _ (le_max_right d₁ d₂)] with k hk hk' f hf
  simp only [Pi.add_apply, LinearMap.add_apply, map_add]
  exact (degree_add_le _ _).trans_lt (max_lt (hk f hf) (hk' f hf))

theorem IsSmall.neg {a : B K} (ha : IsSmall a) : IsSmall (-a) := by
  obtain ⟨d, h⟩ := ha
  exact ⟨d, h.mono fun k hk f hf => by simpa using hk f hf⟩

theorem IsSmall.sub {a b : B K} (ha : IsSmall a) (hb : IsSmall b) : IsSmall (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem IsSmall.of_eventually_eq {a b : B K} (ha : IsSmall a) (he : ∀ᶠ k in atTop, a k = b k) :
    IsSmall b := by
  obtain ⟨d, h⟩ := ha
  exact ⟨d, (h.and he).mono fun k hk f hf => by rw [← hk.2]; exact hk.1 f hf⟩

theorem IsSmall.mul_left {a r : B K} (ha : IsSmall a) (hr : BoundedReach r) : IsSmall (r * a) := by
  obtain ⟨d, h⟩ := ha
  obtain ⟨s, hs⟩ := hr
  refine ⟨d + s, ?_⟩
  filter_upwards [h, hs] with k hk hk' f hf
  exact hk' d _ (hk f (by omega))

theorem IsSmall.mul_right {a r : B K} (ha : IsSmall a) (hr : BoundedReach r) :
    IsSmall (a * r) := by
  obtain ⟨d, h⟩ := ha
  obtain ⟨s, hs⟩ := hr
  refine ⟨d + s, ?_⟩
  filter_upwards [h, hs] with k hk hk' f hf
  have h0 := hk' _ f (degree_toPoly_lt_natDegree_succ f)
  rw [show (toPoly f).natDegree + 1 + s = ((toPoly f).natDegree + s) + 1 by omega] at h0
  have h1 := natDegree_le_of_degree_lt h0
  exact (hk _ (by omega)).trans_le (by exact_mod_cast (by omega : d ≤ d + s))

/-! ### The three basic small families -/

section Basic

variable (C : ChiData K)

/-- `1 - m_g D_g` is `f ↦ f mod g`: small. -/
theorem isSmall_one_sub_m_D {g : K[X]} (hg : g ≠ 0) : IsSmall (1 - C.mFam g * DFam g) := by
  refine ⟨g.natDegree, Eventually.of_forall fun k f _ => ?_⟩
  have hdeg : (g * (toPoly f / g)).degree < k :=
    (degree_mul_div_le _ _).trans_lt (degree_toPoly_lt f)
  have e : toPoly (((1 : B K) - C.mFam g * DFam g) k f) = toPoly f % g := by
    simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, LinearMap.sub_apply, one_apply_eq_self,
      mul_apply_eq_comp, map_sub, ChiData.mFam_apply, DFam_apply]
    rw [C.toPoly_m_of_degree_lt (by rwa [toPoly_D]), toPoly_D]
    have := EuclideanDomain.div_add_mod (toPoly f) g
    linear_combination (-1 : K[X]) * this
  rw [e]
  exact (degree_mod_lt _ hg).trans_le degree_le_natDegree

/-- `1 - D_g m_g` vanishes on `deg f + deg g < k`: small. -/
theorem isSmall_one_sub_D_m {g : K[X]} (hg : g ≠ 0) : IsSmall (1 - DFam g * C.mFam g) := by
  refine ⟨g.natDegree, Eventually.of_forall fun k f hf => ?_⟩
  have hdeg : (g * toPoly f).degree < k := by
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := g) (q := toPoly f)
    exact_mod_cast (by omega : (g * toPoly f).natDegree < k)
  simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, LinearMap.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, ChiData.mFam_apply, DFam_apply, C.D_m_of_degree_lt hg hdeg, sub_self,
    map_zero, degree_zero]
  exact WithBot.bot_lt_coe _

/-- `deg ⌊h r / c⌋ < deg h` when `deg r < deg c`. -/
theorem natDegree_mul_mod_div_lt {h c r : K[X]} (hc : c ≠ 0) (hr : r.degree < c.degree)
    (hne : h * r / c ≠ 0) : (h * r / c).natDegree < h.natDegree := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hne
  have hh0 : h ≠ 0 := by rintro rfl; simp at hne
  have h1 : (c * (h * r / c)).natDegree ≤ (h * r).natDegree :=
    natDegree_le_natDegree (degree_mul_div_le _ _)
  rw [natDegree_mul hc hne, natDegree_mul hh0 hr0] at h1
  have h2 := natDegree_lt_natDegree hr0 hr
  omega

/-- The commutator `D_c m_h - m_h D_c` is small. -/
theorem isSmall_commutator (c h : K[X]) :
    IsSmall (DFam c * C.mFam h - C.mFam h * DFam c) := by
  refine ⟨h.natDegree, Eventually.of_forall fun k f hf => ?_⟩
  set F := toPoly f
  have hdeg : (h * F).degree < k := by
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := h) (q := F)
    exact_mod_cast (by omega : (h * F).natDegree < k)
  have hdeg' : (h * (F / c)).degree < k := by
    refine degree_le_natDegree.trans_lt ?_
    have := natDegree_mul_le (p := h) (q := F / c)
    have : (F / c).natDegree ≤ F.natDegree := natDegree_le_natDegree (degree_div_le _ _)
    exact_mod_cast (by omega : (h * (F / c)).natDegree < k)
  have e : toPoly ((DFam c * C.mFam h - C.mFam h * DFam c) k f) = h * (F % c) / c := by
    simp only [Pi.sub_apply, Pi.mul_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
      ChiData.mFam_apply, DFam_apply, toPoly_D]
    rw [C.toPoly_m_of_degree_lt hdeg, C.toPoly_m_of_degree_lt (by rwa [toPoly_D]), toPoly_D]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have := EuclideanDomain.div_add_mod F c
    rw [show h * F = c * (h * (F / c)) + h * (F % c) by linear_combination h * this.symm,
      Polynomial.add_div, mul_div_cancel_left₀ _ hc]
    ring
  rw [e]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne (h * (F % c) / c) 0 with h0 | h0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  exact degree_lt_of_natDegree_lt (natDegree_mul_mod_div_lt hc (degree_mod_lt _ hc) h0)

end Basic

/-! ### The symbol: every element of `Q` is `m_h D_g` modulo small families -/

theorem ring_add_aux {R : Type*} [Ring R] (q q' a a' m m' d d' : R) :
    q + q' - (a * m' * (d' * d) + a' * m * (d * d')) =
      (q - a * d) + (q' - a' * d') + a * (1 - m' * d') * d + a' * (1 - m * d) * d' := by
  noncomm_ring

theorem ring_neg_aux {R : Type*} [Ring R] (q a d : R) : -q - -a * d = -(q - a * d) := by
  noncomm_ring

theorem ring_mul_aux {R : Type*} [Ring R] (q q' a a' d d' : R) :
    q * q' - a * a' * (d * d') =
      (q - a * d) * q' + a * d * (q' - a' * d') + a * (d * a' - a' * d) * d' := by
  noncomm_ring

theorem ring_reg_aux {R : Type*} [Ring R] (q x y : R) :
    q - q * x * q = (q - y) - (q - y) * x * q - y * x * (q - y) + (y - y * x * y) := by
  noncomm_ring

theorem ring_field_aux {R : Type*} [Ring R] (a d m e : R) :
    a * d - a * d * (m * e) * (a * d) = a * (1 - d * m) * e * a * d + a * (1 - e * a) * d := by
  noncomm_ring

theorem IsSmall.mul_mul {a r s : B K} (ha : IsSmall a) (hr : BoundedReach r)
    (hs : BoundedReach s) : IsSmall (r * a * s) :=
  (ha.mul_left hr).mul_right hs

section Symbol

variable (C : ChiData K)

theorem br_m (g : K[X]) : BoundedReach (C.mFam g) := ⟨_, hasReach_mFam C g⟩

theorem br_D (g : K[X]) : BoundedReach (DFam g : B K) := ⟨_, hasReach_DFam g⟩

theorem BoundedReach.mul {a b : B K} (ha : BoundedReach a) (hb : BoundedReach b) :
    BoundedReach (a * b) := by
  obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb; exact ⟨_, hr.mul hs⟩

/-- `q` has a symbol `h / g`: `q ≡ m_h D_g` modulo small families. -/
def HasSym (q : B K) : Prop := ∃ h g : K[X], g ≠ 0 ∧ IsSmall (q - C.mFam h * DFam g)

theorem hasSym_of_mem_A {a : B K} (ha : a ∈ C.A) : HasSym C a := by
  suffices H : BoundedReach a ∧ HasSym C a from H.2
  refine C.A_induction (p := fun a => BoundedReach a ∧ HasSym C a)
    (fun g => ⟨br_m C g, g, 1, one_ne_zero, ?_⟩) (fun g => ⟨br_D g, ?_⟩)
    ⟨⟨_, hasReach_zero⟩, 0, 1, one_ne_zero, ?_⟩ ⟨⟨_, hasReach_one⟩, 1, 1, one_ne_zero, ?_⟩
    ?_ ?_ ?_ ha
  · simpa using isSmall_zero
  · rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, 1, one_ne_zero, by simpa using isSmall_zero⟩
    · exact ⟨1, g, hg, by simpa using isSmall_zero⟩
  · simpa using isSmall_zero
  · simpa using isSmall_zero
  · rintro q q' ⟨⟨r, hr⟩, h, g, hg, hq⟩ ⟨⟨r', hr'⟩, h', g', hg', hq'⟩
    refine ⟨⟨_, hr.add hr'⟩, h * g' + h' * g, g * g', mul_ne_zero hg hg', ?_⟩
    have e1 : DFam (g * g') = (DFam g' * DFam g : B K) := by rw [DFam_mul, mul_comm]
    have e2 : DFam (g * g') = (DFam g * DFam g' : B K) := by rw [DFam_mul]
    have e : C.mFam (h * g' + h' * g) * DFam (g * g') =
        C.mFam h * C.mFam g' * (DFam g' * DFam g) + C.mFam h' * C.mFam g * (DFam g * DFam g') := by
      rw [C.mFam_add, C.mFam_mul, C.mFam_mul, add_mul, ← e1, ← e2]
    rw [e, ring_add_aux]
    refine ((hq.add hq').add ?_).add ?_
    · exact (isSmall_one_sub_m_D C hg').mul_mul (br_m C h) (br_D g)
    · exact (isSmall_one_sub_m_D C hg).mul_mul (br_m C h') (br_D g')
  · rintro q ⟨⟨r, hr⟩, h, g, hg, hq⟩
    refine ⟨⟨_, hr.neg⟩, -h, g, hg, ?_⟩
    have e : -q - C.mFam (-h) * DFam g = -(q - C.mFam h * DFam g) := by
      rw [show C.mFam (-h) = -C.mFam h from map_neg C.mFamHom h]
      exact ring_neg_aux _ _ _
    rw [e]; exact hq.neg
  · rintro q q' ⟨hr, h, g, hg, hq⟩ ⟨hr', h', g', hg', hq'⟩
    refine ⟨hr.mul hr', h * h', g * g', mul_ne_zero hg hg', ?_⟩
    rw [C.mFam_mul, ← DFam_mul, ring_mul_aux]
    refine ((hq.mul_right hr').add (hq'.mul_left ((br_m C h).mul (br_D g)))).add ?_
    exact (isSmall_commutator C g h').mul_mul (br_m C h) (br_D g')

theorem hasSym_of_mem_Q {q : B K} (hq : q ∈ C.Q) : HasSym C q := by
  obtain ⟨a, ha, z, hz, rfl⟩ := C.mem_Q_iff_exists_add.1 hq
  obtain ⟨h, g, hg, hs⟩ := hasSym_of_mem_A C ha
  refine ⟨h, g, hg, ?_⟩
  rw [add_sub_right_comm]
  exact hs.add (isSmall_of_mem_finSupp hz)

/-- **Regularity modulo small families.**  For every `q ∈ Q` there is `x ∈ Q` with `q - q x q`
small. -/
theorem exists_small_sub_mul_mul {q : B K} (hq : q ∈ C.Q) :
    ∃ x ∈ C.Q, IsSmall (q - q * x * q) := by
  obtain ⟨h, g, hg, hs⟩ := hasSym_of_mem_Q C hq
  rcases eq_or_ne h 0 with rfl | hh
  · refine ⟨0, zero_mem _, ?_⟩
    rw [C.mFam_zero, zero_mul, sub_zero] at hs
    rwa [mul_zero, zero_mul, sub_zero]
  refine ⟨C.mFam g * DFam h, mul_mem (C.mFam_mem_Q g) (C.DFam_mem_Q h), ?_⟩
  have hqr := boundedReach_of_mem_Q C hq
  have hx := (br_m C g).mul (br_D h)
  have hY := (br_m C h).mul (br_D g)
  have key := ring_reg_aux q (C.mFam g * DFam h) (C.mFam h * DFam g)
  have key2 := ring_field_aux (C.mFam h) (DFam g) (C.mFam g) (DFam h)
  rw [key]
  refine ((hs.sub ((hs.mul_right hx).mul_right hqr)).sub (hs.mul_left (hY.mul hx))).add ?_
  rw [key2]
  refine IsSmall.add ?_ ?_
  · exact ((((isSmall_one_sub_D_m C hg).mul_left (br_m C h)).mul_right (br_D h)).mul_right
      (br_m C h)).mul_right (br_D g)
  · exact ((isSmall_one_sub_D_m C hh).mul_left (br_m C h)).mul_right (br_D g)

end Symbol

end RegQ

end BiToeplitz

end DartLean
