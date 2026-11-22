module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_191.Def
public import DartLean.Slop.Rings.R_190.Degree
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import DartLean.Slop.Rings.R_191.ClosureQ

@[expose] public section

namespace DartLean

variable {prm : R_191.Param}

/-! # Left ACCP of `RING_000191 = M₂(R_190)`, reduced to a closure statement

Write `S = R_190`,
`J = ker augQ_190` and `S² = Fin 2 → S` (row vectors), filtered by letter length through
`FD191 k = (F190 k)²`.

* **Row spaces.**  `M₂(S)·X` is the set of matrices whose rows lie in `S X₀ + S X₁`, so a
  strictly increasing chain of principal left ideals of `M₂(S)` gives a strictly increasing chain
  of 2-generated submodules of `S²`.
* **Residue split.**  Along such a chain the letter-length valuation `d` and the
  `ℚ(X)`-span of the degree-`d` leading parts (`lead191`, dimension `≤ 2`) stabilize.  If the
  leading space is 2-dimensional, an invertible-mod-`J` cofactor matrix gives `N_{n+1} ≤ N_n`.  If
  it is a line `ℚ(X)·ḡ`, then `N_n = S g + S h_n` for one fixed `g`, the steps
  `h_n = p g + q h_{n+1}` have `q ∈ J`, and `h₁ ∈ ⋂_k (S g + (F190 k)²)` but `h₁ ∉ S g`.
  For `d = 0`, `g` has a unit coordinate and a linear functional kills `S g`; for `d ≥ 1`,
  `g ∈ J²`, and this is exactly where the **closure statement** `Closure191` is needed.

So `P_88_left_R_191_of_closure : Closure191 → P_88.left R_191`.  `Closure191` is the closedness of
cyclic submodules `S g`, `g ∈ J²`, in the letter-length topology.
-/

/-- Row vectors over `R_190`. -/
abbrev V191 (prm : R_190.Param) : Type := Fin 2 → (R_190 prm)

/-- The letter-length filtration on `R_190²`: both coordinates in `F190 k`. -/
noncomputable def FD191 (prm : R_190.Param) (k : ℕ) : Submodule (R_190 prm) (V191 prm) :=
  Submodule.pi Set.univ (fun _ => F190 prm k)

theorem mem_FD191 (prm : R_190.Param) {k : ℕ} {x : V191 prm} : x ∈ FD191 prm k ↔ ∀ i, x i ∈ F190 prm k := by
  simp [FD191, Submodule.mem_pi]

theorem FD191_anti (prm : R_190.Param) {m n : ℕ} (h : m ≤ n) : FD191 prm n ≤ FD191 prm m := fun _ hx =>
  (mem_FD191 prm).mpr fun i => F190_anti prm h ((mem_FD191 prm).mp hx i)

theorem FD191_zero (prm : R_190.Param) : FD191 prm 0 = ⊤ := by
  ext x; simp [mem_FD191, F190_zero]

/-- `S g` is closed in the letter-length topology of `R_190²`. -/
def ClosedCyclic191 (g : V191 prm) : Prop :=
  ∀ h : V191 prm, (∀ k, ∃ s : (R_190 prm), h - s • g ∈ FD191 prm k) → ∃ s : (R_190 prm), h = s • g

/-- **The Closure Lemma**: every cyclic submodule `S g` of
`R_190²` with `g ∈ J²` is closed in the letter-length topology. -/
def Closure191 (prm : R_190.Param) : Prop :=
  ∀ g : V191 prm, (∀ i, augQ_190 prm (g i) = 0) → ClosedCyclic191 g

/-! ### Facts about `R_190` -/

theorem mem_F190_one_iff (prm : R_190.Param) {x : (R_190 prm)} : x ∈ F190 prm 1 ↔ augQ_190 prm x = 0 := by
  constructor
  · intro hx
    by_contra hne
    have h := (mem_DegSub190 prm).mp ((mem_F190 prm).mp hx) none
      (by rw [Finsupp.mem_support_iff, evL_190_none]; exact hne)
    simp [deg190] at h
  · intro hx
    have h1 : (1 : (R_190 prm)) ∈ F190 prm 0 := by rw [F190_zero]; trivial
    simpa using mul_mem_F190_succ hx h1

theorem augQ_inv_mul_190 {a a' : (R_190 prm)} (h : a' * a = 1) :
    augQ_190 prm a' * augQ_190 prm a = 1 := by
  rw [← map_mul, h, map_one]

/-- Row reduction over the local ring `R_190`, first-pivot case. -/
theorem mem_span_pair_of_det_aux_190 {M : Type*} [AddCommGroup M] [Module (R_190 prm) M] {v w : M}
    {a b c d : (R_190 prm)} (ha : augQ_190 prm a ≠ 0)
    (hdet : augQ_190 prm a * augQ_190 prm d - augQ_190 prm b * augQ_190 prm c ≠ 0) :
    v ∈ Submodule.span (R_190 prm) {a • v + b • w, c • v + d • w} ∧
      w ∈ Submodule.span (R_190 prm) {a • v + b • w, c • v + d • w} := by
  set P := Submodule.span (R_190 prm) {a • v + b • w, c • v + d • w}
  have hx : a • v + b • w ∈ P := Submodule.subset_span (by simp)
  have hy : c • v + d • w ∈ P := Submodule.subset_span (by simp)
  obtain ⟨ua, hua⟩ := isUnit_of_augQ_ne_zero_190 ha
  set a' : (R_190 prm) := ↑ua⁻¹
  have ha'a : a' * a = 1 := by rw [← hua]; exact ua.inv_mul
  set e : (R_190 prm) := d - c * a' * b
  have hae : augQ_190 prm e * augQ_190 prm a = augQ_190 prm a * augQ_190 prm d - augQ_190 prm b * augQ_190 prm c := by
    have h1 := augQ_inv_mul_190 ha'a
    simp only [e, map_sub, map_mul]
    linear_combination (-(augQ_190 prm c * augQ_190 prm b)) * h1
  have he : augQ_190 prm e ≠ 0 := by
    intro h0; apply hdet; rw [← hae, h0, zero_mul]
  obtain ⟨ue, hue⟩ := isUnit_of_augQ_ne_zero_190 he
  have hyx : c • v + d • w - (c * a') • (a • v + b • w) = e • w := by
    rw [smul_add, smul_smul, smul_smul, mul_assoc c a' a, ha'a, mul_one, sub_smul]
    abel
  have hw : w ∈ P := by
    have : w = (↑ue⁻¹ : (R_190 prm)) • (c • v + d • w - (c * a') • (a • v + b • w)) := by
      rw [hyx, ← hue, smul_smul, Units.inv_mul, one_smul]
    rw [this]
    exact P.smul_mem _ (P.sub_mem hy (P.smul_mem _ hx))
  refine ⟨?_, hw⟩
  have : v = a' • (a • v + b • w - b • w) := by
    rw [add_sub_cancel_right, smul_smul, ha'a, one_smul]
  rw [this]
  exact P.smul_mem _ (P.sub_mem hx (P.smul_mem _ hw))

/-- **Row reduction over the local ring `R_190`**: if `x = a v + b w`, `y = c v + d w` and the
residue determinant is nonzero, then `v, w ∈ S x + S y`. -/
theorem mem_span_pair_of_det_190 {M : Type*} [AddCommGroup M] [Module (R_190 prm) M] {v w : M}
    {a b c d : (R_190 prm)} (hdet : augQ_190 prm a * augQ_190 prm d - augQ_190 prm b * augQ_190 prm c ≠ 0) :
    v ∈ Submodule.span (R_190 prm) {a • v + b • w, c • v + d • w} ∧
      w ∈ Submodule.span (R_190 prm) {a • v + b • w, c • v + d • w} := by
  by_cases ha : augQ_190 prm a = 0
  · have hb : augQ_190 prm b ≠ 0 := by
      intro hb; apply hdet; rw [ha, hb]; ring
    have h := mem_span_pair_of_det_aux_190 (v := w) (w := v) (a := b) (b := a) (c := d) (d := c) hb
      (by rw [ha] at hdet ⊢; intro h; apply hdet; linear_combination -h)
    rw [add_comm (b • w), add_comm (d • w)] at h
    exact ⟨h.2, h.1⟩
  · exact mem_span_pair_of_det_aux_190 ha hdet

/-! ### Leading parts -/

/-- The degree-`d` leading part of a row vector, read off the normal form. -/
noncomputable def lead191 (d : ℕ) (x : V191 prm) : Fin 2 → W190 prm :=
  fun i => Finsupp.filter (fun ω => deg190 prm ω = d) (evL_190 prm (x i))

theorem lead191_add (d : ℕ) (x y : V191 prm) : lead191 d (x + y) = lead191 d x + lead191 d y := by
  funext i
  simp [lead191, map_add, Finsupp.filter_add]

theorem filter_eq_zero_of_mem_DegSub190 {d : ℕ} {w : W190 prm} (hw : w ∈ DegSub190 prm (d + 1)) :
    Finsupp.filter (fun ω => deg190 prm ω = d) w = 0 := by
  rw [Finsupp.filter_eq_zero_iff]
  intro ω hω
  by_contra hne
  have := (mem_DegSub190 prm).mp hw ω (Finsupp.mem_support_iff.mpr hne)
  omega

theorem lead191_smul {d : ℕ} {x : V191 prm} (hx : x ∈ FD191 prm d) (s : (R_190 prm)) :
    lead191 d (s • x) = augQ_190 prm s • lead191 d x := by
  funext i
  have hxi : evL_190 prm (x i) ∈ DegSub190 prm d := (mem_F190 prm).mp ((mem_FD191 prm).mp hx i)
  have hj : augQ_190 prm (s - ιR_190 prm (augQ_190 prm s)) = 0 := by
    rw [map_sub, augQ_190_ιR, sub_self]
  have hs : s = ιR_190 prm (augQ_190 prm s) + (s - ιR_190 prm (augQ_190 prm s)) := by abel
  simp only [lead191, Pi.smul_apply, smul_eq_mul]
  rw [evL_mul_190]
  conv_lhs => rw [hs]
  rw [map_add, LinearMap.add_apply, rhoR_190_ιR, scalOp190_apply, Finsupp.filter_add,
    filter_eq_zero_of_mem_DegSub190 (rhoR_190_mem_DegSub190_succ hj hxi), add_zero,
    Finsupp.filter_smul]

theorem lead191_eq_zero_of_mem {d : ℕ} {x : V191 prm} (hx : x ∈ FD191 prm (d + 1)) :
    lead191 d x = 0 := by
  funext i
  exact filter_eq_zero_of_mem_DegSub190 ((mem_F190 prm).mp ((mem_FD191 prm).mp hx i))

theorem lead191_ne_zero {d : ℕ} {x : V191 prm} (hx : x ∈ FD191 prm d) (hx' : x ∉ FD191 prm (d + 1)) :
    lead191 d x ≠ 0 := by
  intro h0
  apply hx'
  rw [mem_FD191]
  intro i
  rw [mem_F190, mem_DegSub190]
  intro ω hω
  have hd := (mem_DegSub190 prm).mp ((mem_F190 prm).mp ((mem_FD191 prm).mp hx i)) ω hω
  by_contra hlt
  have hω' : deg190 prm ω = d := by omega
  have := congrFun h0 i
  have h1 := congrArg (fun f : W190 prm => f ω) this
  simp only [lead191, Finsupp.filter_apply, hω', ite_true, Pi.zero_apply,
    Finsupp.coe_zero] at h1
  exact (Finsupp.mem_support_iff.mp hω) h1

theorem comb_smul_191 {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (x y : E)
    (α β γ δ s t : K) :
    s • (α • x + β • y) + t • (γ • x + δ • y) = (s * α + t * γ) • x + (s * β + t * δ) • y := by
  simp only [smul_add, smul_smul, add_smul]
  abel

/-! ### Antitone `ℕ`-valued sequences stabilize -/

/-! ### The tower argument -/

/-- In a strictly increasing chain `S g + S h_n`, each step is `h_n = p g + q h_{n+1}` with
`q ∈ J`. -/
theorem tower_step_191 {g : V191 prm} {h : ℕ → V191 prm}
    (hlt : ∀ n, Submodule.span (R_190 prm) {g, h n} < Submodule.span (R_190 prm) {g, h (n + 1)}) (n : ℕ) :
    ∃ p q : (R_190 prm), augQ_190 prm q = 0 ∧ h n = p • g + q • h (n + 1) := by
  have hmem : h n ∈ Submodule.span (R_190 prm) {g, h (n + 1)} :=
    (hlt n).le (Submodule.subset_span (by simp))
  obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hmem
  refine ⟨p, q, ?_, hpq.symm⟩
  by_contra hq
  obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 hq
  apply (hlt n).not_ge
  rw [Submodule.span_le]
  set P := Submodule.span (R_190 prm) {g, h n}
  have hg : g ∈ P := Submodule.subset_span (by simp)
  have hh : h n ∈ P := Submodule.subset_span (by simp)
  intro z hz
  rcases hz with rfl | hz
  · exact hg
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    have : h (n + 1) = (↑u⁻¹ : (R_190 prm)) • (h n - p • g) := by
      rw [← hpq, add_sub_cancel_left, smul_smul, Units.inv_mul, one_smul]
    rw [SetLike.mem_coe, this]
    exact P.smul_mem _ (P.sub_mem hh (P.smul_mem _ hg))

theorem tower_iter_191 {g : V191 prm} {h : ℕ → V191 prm}
    (hlt : ∀ n, Submodule.span (R_190 prm) {g, h n} < Submodule.span (R_190 prm) {g, h (n + 1)}) :
    ∀ k n, ∃ s r : (R_190 prm), r ∈ K190 prm k ∧ h n = s • g + r • h (n + k) := by
  intro k
  induction k with
  | zero =>
      intro n
      refine ⟨0, 1, ?_, by simp⟩
      rw [mem_K190]; intro r; rw [F190_zero]; trivial
  | succ k ih =>
      intro n
      obtain ⟨p, q, hq, hn⟩ := tower_step_191 hlt n
      obtain ⟨s, r, hr, hs⟩ := ih (n + 1)
      refine ⟨p + q * s, q * r, ?_, ?_⟩
      · rw [mem_K190] at hr ⊢
        intro t
        rw [mul_assoc]
        exact mul_mem_F190_succ hq (hr t)
      · rw [hn, hs, show n + 1 + k = n + (k + 1) by omega, smul_add, smul_smul, smul_smul,
          add_smul, add_assoc]

/-- **The tower argument.**  A strictly increasing chain `S g + S h_n` puts `h₁` in the closure
of `S g` (in the strong, `K190`-adic sense) without putting it in `S g`. -/
theorem tower_191 {g : V191 prm} {h : ℕ → V191 prm}
    (hlt : ∀ n, Submodule.span (R_190 prm) {g, h n} < Submodule.span (R_190 prm) {g, h (n + 1)}) :
    (∀ k, ∃ s r : (R_190 prm), ∃ m : V191 prm, r ∈ K190 prm k ∧ h 1 - s • g = r • m) ∧
      ¬ ∃ s : (R_190 prm), h 1 = s • g := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨s, r, hr, hs⟩ := tower_iter_191 hlt k 1
    exact ⟨s, r, h (1 + k), hr, by rw [hs, add_sub_cancel_left]⟩
  · rintro ⟨s, hs⟩
    apply (hlt 0).not_ge
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [SetLike.mem_coe, hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem smul_mem_FD191_of_mem_K190 {k : ℕ} {r : (R_190 prm)} (hr : r ∈ K190 prm k) (m : V191 prm) :
    r • m ∈ FD191 prm k :=
  (mem_FD191 prm).mpr fun i => ((mem_K190 prm).mp hr) (m i)

/-- A vector with a unit coordinate generates a `K190`-adically closed cyclic submodule: the
functional `x ↦ x j - x i u⁻¹ g j` kills `S g` exactly. -/
theorem closed_of_isUnit_191 {g : V191 prm} {i j : Fin 2} (hij : i ≠ j) (hu : IsUnit (g i))
    (h : V191 prm) (hcl : ∀ k, ∃ s r : (R_190 prm), ∃ m : V191 prm, r ∈ K190 prm k ∧ h - s • g = r • m) :
    ∃ s : (R_190 prm), h = s • g := by
  obtain ⟨u, hu⟩ := hu
  set c : (R_190 prm) := ↑u⁻¹ * g j
  have hφ : ∀ k, h j - h i * c ∈ F190 prm k := by
    intro k
    obtain ⟨s, r, m, hr, hm⟩ := hcl k
    have hi := congrFun hm i
    have hj := congrFun hm j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi hj
    have : h j - h i * c = r * (m j - m i * c) := by
      have hgi : g i * c = g j := by
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      have e1 : h i = s * g i + r * m i := by rw [← hi]; abel
      have e2 : h j = s * g j + r * m j := by rw [← hj]; abel
      rw [e1, e2, add_mul, mul_assoc s, hgi, mul_sub, mul_assoc r]
      abel
    rw [this]
    exact ((mem_K190 prm).mp hr) _
  have h0 := eq_zero_of_forall_mem_F190 hφ
  refine ⟨h i * ↑u⁻¹, ?_⟩
  funext l
  have hl : l = i ∨ l = j := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  rcases hl with rfl | rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc]
    exact (sub_eq_zero.mp h0)

/-! ### The residue split -/

section Split

variable (v w : ℕ → V191 prm)

/-- The chain of row spaces. -/
noncomputable abbrev N191 (n : ℕ) : Submodule (R_190 prm) (V191 prm) := Submodule.span (R_190 prm) {v n, w n}

/-- The leading space, a `ℚ(X)`-subspace of dimension `≤ 2`. -/
noncomputable abbrev Lsp191 (d n : ℕ) : Submodule (RatFunc ℚ) (Fin 2 → W190 prm) :=
  Submodule.span (RatFunc ℚ) (Set.range ![lead191 d (v n), lead191 d (w n)])

variable {v w}

theorem lead_mem_Lsp191 {d n : ℕ} (hd : N191 v w n ≤ FD191 prm d) {x : V191 prm}
    (hx : x ∈ N191 v w n) : lead191 d x ∈ Lsp191 v w d n := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  have hv : v n ∈ FD191 prm d := hd (Submodule.subset_span (by simp))
  have hw : w n ∈ FD191 prm d := hd (Submodule.subset_span (by simp))
  rw [lead191_add, lead191_smul hv, lead191_smul hw]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem Lsp191_mono {d : ℕ} (hmono : Monotone (N191 v w)) (hd : ∀ n, N191 v w n ≤ FD191 prm d) :
    Monotone (Lsp191 v w d) := by
  intro m n hmn
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact lead_mem_Lsp191 (hd n) (hmono hmn (Submodule.subset_span (by simp)))
  · exact lead_mem_Lsp191 (hd n) (hmono hmn (Submodule.subset_span (by simp)))

instance (d n : ℕ) : FiniteDimensional (RatFunc ℚ) (Lsp191 v w d n) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem finrank_Lsp191_le (d n : ℕ) : Module.finrank (RatFunc ℚ) (Lsp191 v w d n) ≤ 2 := by
  simpa [Set.finrank] using
    finrank_range_le_card (R := RatFunc ℚ) ![lead191 d (v n), lead191 d (w n)]

/-- In a `ℚ(X)`-space: an independent pair expressed in another pair has invertible cofactor
matrix. -/
theorem det_ne_zero_of_pair_191 {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {x y x' y' : E} {α β γ δ : K} (hli : ∀ s t : K, s • x + t • y = 0 → s = 0 ∧ t = 0)
    (hx : x = α • x' + β • y') (hy : y = γ • x' + δ • y') : α * δ - β * γ ≠ 0 := by
  intro h0
  have k1 := hli δ (-β) (by
    rw [hx, hy, comb_smul_191,
      show δ * α + -β * γ = 0 by linear_combination h0,
      show δ * β + -β * δ = 0 by ring, zero_smul, zero_smul, add_zero])
  have k2 := hli (-γ) α (by
    rw [hx, hy, comb_smul_191,
      show -γ * α + α * γ = 0 by ring,
      show -γ * β + α * δ = 0 by linear_combination h0, zero_smul, zero_smul, add_zero])
  have k3 := hli 1 0 (by
    rw [one_smul, zero_smul, add_zero, hx, k2.2, neg_eq_zero.mp k1.2, zero_smul, zero_smul,
      add_zero])
  exact one_ne_zero k3.1

/-- In a `ℚ(X)`-space: if `x ≠ 0`, `v = λ x`, `w = μ x` and `x = a v + b w`, then
`a λ + b μ = 1`. -/
theorem coeff_eq_one_of_line_191 {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {x v w : E} {lam mu a b : K} (hx0 : x ≠ 0) (hv : lam • x = v) (hw : mu • x = w)
    (hx : x = a • v + b • w) : a * lam + b * mu = 1 := by
  have hgL : (a * lam + b * mu) • x = (1 : K) • x := by
    rw [one_smul, add_smul, ← smul_smul, ← smul_smul, hv, hw, ← hx]
  exact smul_left_injective K hx0 hgL

theorem le_span_pair_191 {M : Type*} [AddCommGroup M] [Module (R_190 prm) M] {x y : M}
    {P : Submodule (R_190 prm) M} (hx : x ∈ P) (hy : y ∈ P) : Submodule.span (R_190 prm) {x, y} ≤ P := by
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · exact hx
  · rw [Set.mem_singleton_iff] at hz; subst hz; exact hy

/-- The 2-dimensional case: an invertible cofactor matrix gives `N₁ ≤ N₀`. -/
theorem no_chain_dim2_191 {d : ℕ} (hlt : ∀ n, N191 v w n < N191 v w (n + 1))
    (hd : ∀ n, N191 v w n ≤ FD191 prm d)
    (h2 : Module.finrank (RatFunc ℚ) (Lsp191 v w d 0) = 2) : False := by
  have hmono : Monotone (N191 v w) := monotone_nat_of_le_succ fun n => (hlt n).le
  have hvd : ∀ n, v n ∈ FD191 prm d := fun n => hd n (Submodule.subset_span (by simp))
  have hwd : ∀ n, w n ∈ FD191 prm d := fun n => hd n (Submodule.subset_span (by simp))
  have hli : LinearIndependent (RatFunc ℚ) ![lead191 d (v 0), lead191 d (w 0)] := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    simpa [Set.finrank] using h2.symm
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (hmono (Nat.zero_le 1) (Submodule.subset_span (by simp) : v 0 ∈ N191 v w 0))
  obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp
    (hmono (Nat.zero_le 1) (Submodule.subset_span (by simp) : w 0 ∈ N191 v w 0))
  have hLv : lead191 d (v 0) = augQ_190 prm a • lead191 d (v 1) + augQ_190 prm b • lead191 d (w 1) := by
    rw [← hab, lead191_add, lead191_smul (hvd 1), lead191_smul (hwd 1)]
  have hLw : lead191 d (w 0) = augQ_190 prm c • lead191 d (v 1) + augQ_190 prm e • lead191 d (w 1) := by
    rw [← hce, lead191_add, lead191_smul (hvd 1), lead191_smul (hwd 1)]
  have hdet := det_ne_zero_of_pair_191 hli hLv hLw
  obtain ⟨hv1, hw1⟩ := mem_span_pair_of_det_190 (v := v 1) (w := w 1) hdet
  rw [hab, hce] at hv1 hw1
  exact (hlt 0).not_ge (le_span_pair_191 hv1 hw1)

/-- The 1-dimensional case: `N_n = S g + S h_n` for a fixed `g`. -/
theorem gen_dim1_191 {d : ℕ} (hmono : Monotone (N191 v w)) (hd : ∀ n, N191 v w n ≤ FD191 prm d)
    {g : V191 prm} (hgN : g ∈ N191 v w 0) (hLg : lead191 d g ≠ 0)
    (hLsing : ∀ n, Lsp191 v w d n = Submodule.span (RatFunc ℚ) {lead191 d g}) (n : ℕ) :
    ∃ hn : V191 prm, N191 v w n = Submodule.span (R_190 prm) {g, hn} := by
  have hvd : v n ∈ FD191 prm d := hd n (Submodule.subset_span (by simp))
  have hwd : w n ∈ FD191 prm d := hd n (Submodule.subset_span (by simp))
  have hgn : g ∈ N191 v w n := hmono (Nat.zero_le n) hgN
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp hgn
  have hvL : lead191 d (v n) ∈ Submodule.span (RatFunc ℚ) {lead191 d g} := by
    rw [← hLsing n]; exact Submodule.subset_span ⟨0, rfl⟩
  have hwL : lead191 d (w n) ∈ Submodule.span (RatFunc ℚ) {lead191 d g} := by
    rw [← hLsing n]; exact Submodule.subset_span ⟨1, rfl⟩
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hvL
  obtain ⟨mu, hmu⟩ := Submodule.mem_span_singleton.mp hwL
  have hgL : lead191 d g = augQ_190 prm x • lead191 d (v n) + augQ_190 prm y • lead191 d (w n) := by
    conv_lhs => rw [← hxy]
    rw [lead191_add, lead191_smul hvd, lead191_smul hwd]
  have hone := coeff_eq_one_of_line_191 hLg hlam hmu hgL
  refine ⟨(-(ιR_190 prm) mu) • v n + ιR_190 prm lam • w n, le_antisymm ?_ ?_⟩
  · have hdet : augQ_190 prm x * augQ_190 prm (ιR_190 prm lam) - augQ_190 prm y * augQ_190 prm (-(ιR_190 prm) mu)
        ≠ 0 := by
      simp only [map_neg, augQ_190_ιR]
      rw [show augQ_190 prm x * lam - augQ_190 prm y * -mu = 1 by linear_combination hone]
      exact one_ne_zero
    obtain ⟨hv, hw⟩ := mem_span_pair_of_det_190 (v := v n) (w := w n) hdet
    rw [hxy] at hv hw
    exact le_span_pair_191 hv hw
  · exact le_span_pair_191 hgn
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- The tower case, closed by a unit coordinate (`d = 0`) or by `Closure191` (`d ≥ 1`). -/
theorem no_chain_tower_191 (hC : Closure191 prm) {d : ℕ} {g : V191 prm} (hg0 : g ∈ FD191 prm d)
    (hgd : g ∉ FD191 prm (d + 1)) {h : ℕ → V191 prm}
    (hlt : ∀ n, Submodule.span (R_190 prm) {g, h n} < Submodule.span (R_190 prm) {g, h (n + 1)}) :
    False := by
  obtain ⟨hcl, hnot⟩ := tower_191 hlt
  apply hnot
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · -- `d = 0`: `g` has a unit coordinate
    obtain ⟨i, hi⟩ : ∃ i, g i ∉ F190 prm 1 := by
      by_contra hcon; push Not at hcon; exact hgd ((mem_FD191 prm).mpr hcon)
    rw [mem_F190_one_iff] at hi
    have hu := isUnit_of_augQ_ne_zero_190 hi
    fin_cases i
    · exact closed_of_isUnit_191 (i := 0) (j := 1) (by decide) hu _ hcl
    · exact closed_of_isUnit_191 (i := 1) (j := 0) (by decide) hu _ hcl
  · -- `d ≥ 1`: `g ∈ J²`, the closure statement
    refine hC g (fun i => ?_) _ (fun k => ?_)
    · have hg1 : g ∈ FD191 prm 1 := FD191_anti prm hdpos hg0
      exact (mem_F190_one_iff prm).mp ((mem_FD191 prm).mp hg1 i)
    · obtain ⟨s, r, m, hr, hm⟩ := hcl k
      exact ⟨s, by rw [hm]; exact smul_mem_FD191_of_mem_K190 hr m⟩

/-- The core of the residue split, once the valuation `d` and the leading space are constant. -/
theorem no_chain_of_stable_191 (hC : Closure191 prm) {d : ℕ}
    (hlt : ∀ n, N191 v w n < N191 v w (n + 1))
    (hd : ∀ n, N191 v w n ≤ FD191 prm d) (hd' : ∀ n, ¬ N191 v w n ≤ FD191 prm (d + 1))
    (hL : ∀ n, Lsp191 v w d n = Lsp191 v w d 0) : False := by
  have hmono : Monotone (N191 v w) := monotone_nat_of_le_succ fun n => (hlt n).le
  obtain ⟨g, hgN, hgd⟩ : ∃ g ∈ N191 v w 0, g ∉ FD191 prm (d + 1) := by
    by_contra hcon
    push Not at hcon
    exact hd' 0 (fun z hz => hcon z hz)
  have hg0 : g ∈ FD191 prm d := hd 0 hgN
  have hLg : lead191 d g ≠ 0 := lead191_ne_zero hg0 hgd
  have hrank_pos : 0 < Module.finrank (RatFunc ℚ) (Lsp191 v w d 0) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have := lead_mem_Lsp191 (hd 0) hgN
    rw [hbot, Submodule.mem_bot] at this
    exact hLg this
  rcases (show Module.finrank (RatFunc ℚ) (Lsp191 v w d 0) = 2 ∨
      Module.finrank (RatFunc ℚ) (Lsp191 v w d 0) = 1 by
    have := finrank_Lsp191_le (v := v) (w := w) d 0; omega) with h2 | h1
  · exact no_chain_dim2_191 hlt hd h2
  · have hLsing : ∀ n, Lsp191 v w d n = Submodule.span (RatFunc ℚ) {lead191 d g} := by
      intro n
      rw [hL n]
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact lead_mem_Lsp191 (hd 0) hgN
      · rw [finrank_span_singleton hLg, h1]
    choose hseq hhseq using gen_dim1_191 hmono hd hgN hLg hLsing
    exact no_chain_tower_191 hC hg0 hgd (h := hseq)
      fun n => by rw [← hhseq, ← hhseq]; exact hlt n

end Split

/-- **No strictly increasing chain of 2-generated submodules of `R_190²`**, given the closure
statement. -/
theorem no_strict_chain_191 (hC : Closure191 prm) (v w : ℕ → V191 prm)
    (hlt : ∀ n, N191 v w n < N191 v w (n + 1)) : False := by
  have hmono : Monotone (N191 v w) := monotone_nat_of_le_succ fun n => (hlt n).le
  -- the valuation `d_n` of `N_{n+1}` (nonzero)
  have hex : ∀ n, ∃ k, ¬ N191 v w (n + 1) ≤ FD191 prm (k + 1) := by
    intro n
    have hne : N191 v w (n + 1) ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt bot_le (hlt n))
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hx0 (funext hcon)
    obtain ⟨k, hk⟩ : ∃ k, x i ∉ F190 prm k := by
      by_contra hcon; push Not at hcon; exact hi (eq_zero_of_forall_mem_F190 hcon)
    exact ⟨k, fun hle => hk (F190_anti prm (Nat.le_succ k) ((mem_FD191 prm).mp (hle hx) i))⟩
  classical
  let e : ℕ → ℕ := fun n => Nat.find (hex n)
  have he_spec : ∀ n, ¬ N191 v w (n + 1) ≤ FD191 prm (e n + 1) := fun n => Nat.find_spec (hex n)
  have he_le : ∀ n, N191 v w (n + 1) ≤ FD191 prm (e n) := by
    intro n
    rcases Nat.eq_zero_or_eq_succ_pred (e n) with h0 | hs
    · rw [h0, FD191_zero]; exact le_top
    · have := Nat.find_min (hex n) (show (e n).pred < e n by omega)
      push Not at this
      rw [hs]; exact this
  have he_anti : Antitone e := by
    refine antitone_nat_of_succ_le fun n => Nat.find_min' (hex (n + 1)) ?_
    intro hle
    exact he_spec n (le_trans (hmono (Nat.le_succ _)) hle)
  obtain ⟨n₀, hn₀⟩ := DartLean.exists_stable_of_antitone191 he_anti
  set d := e n₀
  -- shift so that the valuation is constant
  let v' : ℕ → V191 prm := fun n => v (n₀ + n + 1)
  let w' : ℕ → V191 prm := fun n => w (n₀ + n + 1)
  have hN' : ∀ n, N191 v' w' n = N191 v w (n₀ + n + 1) := fun n => rfl
  have hlt' : ∀ n, N191 v' w' n < N191 v' w' (n + 1) := fun n => by
    rw [hN', hN']; exact hlt _
  have hd : ∀ n, N191 v' w' n ≤ FD191 prm d := fun n => by
    rw [hN', ← hn₀ (n₀ + n) (by omega)]; exact he_le _
  have hd' : ∀ n, ¬ N191 v' w' n ≤ FD191 prm (d + 1) := fun n => by
    rw [hN', ← hn₀ (n₀ + n) (by omega)]; exact he_spec _
  -- the leading space stabilizes
  have hmono' : Monotone (N191 v' w') := monotone_nat_of_le_succ fun n => (hlt' n).le
  have hLmono := Lsp191_mono hmono' hd
  have hfa : Antitone fun n => 2 - Module.finrank (RatFunc ℚ) (Lsp191 v' w' d n) := by
    intro m n hmn
    have := Submodule.finrank_mono (hLmono hmn)
    beta_reduce
    omega
  obtain ⟨n₁, hn₁⟩ := DartLean.exists_stable_of_antitone191 hfa
  have hLeq : ∀ n, n₁ ≤ n → Lsp191 v' w' d n = Lsp191 v' w' d n₁ := by
    intro n hn
    symm
    apply Submodule.eq_of_le_of_finrank_eq (hLmono hn)
    have h1 := hn₁ n hn
    have h2 := finrank_Lsp191_le (v := v') (w := w') d n
    have h3 := finrank_Lsp191_le (v := v') (w := w') d n₁
    have h4 := Submodule.finrank_mono (hLmono hn)
    beta_reduce at h1
    omega
  exact no_chain_of_stable_191 hC (v := fun n => v' (n₁ + n)) (w := fun n => w' (n₁ + n))
    (fun n => hlt' (n₁ + n)) (fun n => hd _) (fun n => hd' _)
    (fun n => by
      change Lsp191 v' w' d (n₁ + n) = Lsp191 v' w' d (n₁ + 0)
      rw [hLeq _ (by omega), Nat.add_zero])

/-! ### From principal left ideals of `M₂(R_190)` to row spaces -/

theorem row_mul_191 (A B : Matrix (Fin 2) (Fin 2) (R_190 prm)) (i : Fin 2) :
    (A * B) i = A i 0 • B 0 + A i 1 • B 1 := by
  funext k
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Left ACCP of `M₂(R_190)`, assuming the closure statement.** -/
theorem P_88_left_R_191_of_closure (hC : Closure191 prm) : P_88.left (R_191 prm) := by
  change WellFoundedGT {I : Ideal (R_191 prm) // I.IsPrincipal}
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩
  rintro ⟨f, hf⟩
  choose X hX using fun n => (f n).property.principal
  let v : ℕ → V191 prm := fun n => (X n : Matrix (Fin 2) (Fin 2) (R_190 prm)) 0
  let w : ℕ → V191 prm := fun n => (X n : Matrix (Fin 2) (Fin 2) (R_190 prm)) 1
  refine no_strict_chain_191 hC v w fun n => ?_
  have hlt : (f n).val < (f (n + 1)).val := hf n
  rw [hX n, hX (n + 1)] at hlt
  refine lt_of_le_not_ge ?_ ?_
  · obtain ⟨A, hA⟩ := Submodule.mem_span_singleton.mp
      (hlt.le (Submodule.mem_span_singleton_self (X n)))
    have hA' : (show Matrix (Fin 2) (Fin 2) (R_190 prm) from A) *
        (show Matrix (Fin 2) (Fin 2) (R_190 prm) from X (n + 1)) = X n := hA
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | hz
    · change (X n : Matrix (Fin 2) (Fin 2) (R_190 prm)) 0 ∈ _
      rw [← hA', row_mul_191]
      exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
    · rw [Set.mem_singleton_iff] at hz; subst hz
      change (X n : Matrix (Fin 2) (Fin 2) (R_190 prm)) 1 ∈ _
      rw [← hA', row_mul_191]
      exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
  · intro hle
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hle (Submodule.subset_span (by simp) :
      v (n + 1) ∈ N191 v w (n + 1)))
    obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp (hle (Submodule.subset_span (by simp) :
      w (n + 1) ∈ N191 v w (n + 1)))
    apply hlt.not_ge
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Submodule.mem_span_singleton]
    refine ⟨(!![a, b; c, e] : Matrix (Fin 2) (Fin 2) (R_190 prm)), ?_⟩
    change (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) (R_190 prm)) *
      (show Matrix (Fin 2) (Fin 2) (R_190 prm) from X n) =
        (show Matrix (Fin 2) (Fin 2) (R_190 prm) from X (n + 1))
    funext i
    rw [row_mul_191]
    fin_cases i
    · simpa using hab
    · simpa using hce

end DartLean
