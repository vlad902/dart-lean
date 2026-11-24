module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Bases
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

/-! # Topological weight and real continuous functions on compact spaces -/

open Set Topology TopologicalSpace Cardinal

namespace DartLean

universe u

/-- The least cardinality of a base of the topology. -/
noncomputable def topologicalWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {c | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = c}

theorem topologicalWeight_le_mk_basis {X : Type u} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B) : topologicalWeight X ≤ #B :=
  csInf_le (OrderBot.bddBelow _) ⟨B, hB, rfl⟩

theorem exists_basis_mk_eq_topologicalWeight (X : Type u) [TopologicalSpace X] :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = topologicalWeight X := by
  change sInf {c | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = c} ∈ {c | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = c}
  apply csInf_mem
  refine ⟨_, {s : Set X | IsOpen s}, ?_, rfl⟩
  exact isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h)
    (fun _ U hx hU => ⟨U, hU, hx, Subset.rfl⟩)

/-- An infinite T₁ space cannot have a finite base. -/
theorem aleph0_le_topologicalWeight (X : Type u) [TopologicalSpace X] [T1Space X]
    [Infinite X] : ℵ₀ ≤ topologicalWeight X := by
  obtain ⟨B, hB, hcard⟩ := exists_basis_mk_eq_topologicalWeight X
  by_contra! h
  have : Finite B := lt_aleph0_iff_finite.1 (hcard ▸ h)
  let G (x : X) : Set B := {U | x ∈ U.val}
  have hG : Function.Injective G := by
    intro x y he
    by_contra hxy
    obtain ⟨U, hU, hxU, hsub⟩ :=
      hB.exists_subset_of_mem_open (u := {y}ᶜ) (by simpa using hxy)
        isClosed_singleton.isOpen_compl
    have hy : y ∈ U := show (⟨U, hU⟩ : B) ∈ G y by
      rw [← he]
      exact hxU
    simpa using hsub hy
  have : Finite X := Finite.of_injective G hG
  exact _root_.not_finite X

/-- A uniformly dense family supplies a base of strict superlevel sets. -/
theorem topologicalWeight_le_mk_dense_continuousMap {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D : Set C(X, ℝ)} (hD : Dense D) : topologicalWeight X ≤ #D := by
  let G (f : D) : Set X := {x | 1 / 2 < f.val x}
  apply (topologicalWeight_le_mk_basis (B := range G) ?_).trans (mk_range_le (f := G))
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨f, rfl⟩
    exact isOpen_lt continuous_const f.val.continuous
  · intro x U hx hU
    obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
      hU.isClosed_compl (isClosed_singleton (x := x))
      (Set.disjoint_singleton_right.mpr (by simpa using hx))
    obtain ⟨g, hg, hfg⟩ := hD.exists_dist_lt f (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨G ⟨g, hg⟩, mem_range_self _, ?_, ?_⟩
    · have h := (ContinuousMap.dist_apply_le_dist (f := f) (g := g) x).trans_lt hfg
      rw [show f x = 1 from hf1 (mem_singleton x), Real.dist_eq, abs_lt] at h
      change 1 / 2 < g x
      linarith [h.1, h.2]
    · intro y hy
      by_contra hyU
      have h := (ContinuousMap.dist_apply_le_dist (f := f) (g := g) y).trans_lt hfg
      rw [show f y = 0 from hf0 hyU, Real.dist_eq, abs_lt] at h
      change 1 / 2 < g y at hy
      linarith [h.1, h.2]

/-- Compactness gives a finite code at each precision, using basic opens and rational values. -/
theorem mk_continuousMap_real_le_topologicalWeight_power {X : Type u}
    [TopologicalSpace X] [CompactSpace X] (hX : ℵ₀ ≤ topologicalWeight X) :
    #C(X, ℝ) ≤ topologicalWeight X ^ ℵ₀ := by
  classical
  obtain ⟨B, hB, hcard⟩ := exists_basis_mk_eq_topologicalWeight X
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  let Good (f : C(X, ℝ)) (n : ℕ) (s : Finset (B × ℚ)) : Prop :=
    (∀ x : X, ∃ p ∈ s, x ∈ p.1.val) ∧
      ∀ p ∈ s, ∀ x ∈ p.1.val, dist (f x) (p.2 : ℝ) < ε n
  have hex (f : C(X, ℝ)) (n : ℕ) : ∃ s, Good f n s := by
    let A := {p : B × ℚ | ∀ x ∈ p.1.val, dist (f x) (p.2 : ℝ) < ε n}
    have hopen (p : A) : IsOpen p.val.1.val := hB.isOpen p.val.1.property
    have hcover : (univ : Set X) ⊆ ⋃ p : A, p.val.1.val := by
      intro x _
      have hε : 0 < ε n := by dsimp [ε]; positivity
      obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show f x - ε n < f x + ε n by linarith)
      have hx : x ∈ f ⁻¹' Metric.ball (q : ℝ) (ε n) := by
        change dist (f x) (q : ℝ) < ε n
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨U, hU, hxU, hsub⟩ :=
        hB.exists_subset_of_mem_open hx (Metric.isOpen_ball.preimage f.continuous)
      exact mem_iUnion.2 ⟨⟨(⟨U, hU⟩, q), fun y hy => hsub hy⟩, hxU⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
    refine ⟨t.image Subtype.val, ?_, ?_⟩
    · intro x
      have hx := ht (mem_univ x)
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      exact ⟨p.val, Finset.mem_image_of_mem _ hp, hxp⟩
    · intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp
      exact q.property
  choose code hcode using hex
  have hi : Function.Injective code := by
    intro f g h
    ext x
    apply dist_eq_zero.mp
    by_contra hd
    have hpos : 0 < dist (f x) (g x) / 2 := by
      exact div_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hd)) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨p, hp, hx⟩ := (hcode f n).1 x
    have hq : p ∈ code g n := congrFun h n ▸ hp
    have hfp := (hcode f n).2 p hp x hx
    have hgp := (hcode g n).2 p hq x hx
    have hh := dist_triangle_right (f x) (g x) (p.2 : ℝ)
    change ε n < _ at hn
    linarith
  have hBinf : ℵ₀ ≤ #B := hcard ▸ hX
  have : Infinite B := aleph0_le_mk_iff.1 hBinf
  have hrat : lift.{u} #ℚ = ℵ₀ := by
    have h : #ℚ = ℵ₀ := le_antisymm (mk_le_aleph0) (aleph0_le_mk ℚ)
    rw [h, lift_aleph0]
  apply (mk_le_of_injective hi).trans
  rw [mk_arrow, mk_finset_of_infinite, mk_prod, hrat, lift_uzero, lift_uzero,
    mul_aleph0_eq hBinf, mk_nat, lift_aleph0, hcard]

end DartLean

end

@[expose] public section

/-! # Cardinal bounds from dense sets in real Banach spaces -/

open Set Metric Filter Topology Cardinal

namespace DartLean

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dist_affine (a : E) (r : ℝ) (hr : 0 ≤ r) (x y : E) :
    dist (a + r • x) (a + r • y) = r * dist x y := by
  rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr]

/-- Disjoint balls inside the unit ball give disjoint children inside any ball, by rescaling. -/
private theorem mk_power_le_of_disjoint_balls [CompleteSpace E]
    {ι : Type u} (c : ι → E) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hr' : ∀ i, r i ≤ 1 / 2) (hc : ∀ i, ‖c i‖ + r i ≤ 1)
    (hd : Pairwise fun i j => r i + r j < dist (c i) (c j)) :
    #ι ^ ℵ₀ ≤ #E := by
  classical
  let b (f : ℕ → ι) (n : ℕ) : E × ℝ :=
    Nat.rec (0, 1) (fun k p => (p.1 + p.2 • c (f k), p.2 * r (f k))) n
  have hb f n : b f (n + 1) = ((b f n).1 + (b f n).2 • c (f n),
      (b f n).2 * r (f n)) := rfl
  have hp (f) (n) : 0 < (b f n).2 := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => exact mul_pos ih (hr _)
  have hsmall (f) (n) : (b f n).2 ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [hb, pow_succ]
      exact mul_le_mul ih (hr' _) (hr _).le (by positivity)
  let B (f) (n) := closedBall (b f n).1 (b f n).2
  have hanti (f) : Antitone (B f) := antitone_nat_of_succ_le fun n => by
    apply closedBall_subset_closedBall'
    rw [hb]
    change (b f n).2 * r (f n) + dist ((b f n).1 + (b f n).2 • c (f n)) (b f n).1 ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hp f n),
      ← mul_add]
    nlinarith [mul_le_mul_of_nonneg_left (hc (f n)) (hp f n).le]
  have hne (f) : (⋂ n, B f n).Nonempty := by
    apply nonempty_iInter_of_nonempty_biInter (fun _ => isClosed_closedBall)
      (fun _ => isBounded_closedBall)
    · intro N
      refine ⟨(b f N).1, mem_iInter.2 fun n => mem_iInter.2 fun hn => ?_⟩
      exact hanti f hn (mem_closedBall_self (hp f N).le)
    · have ht : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul 2
      exact squeeze_zero (fun _ => diam_nonneg)
        (fun n => (diam_closedBall (hp f n).le).trans (by linarith [hsmall f n])) ht
  let F (f : ℕ → ι) := (hne f).some
  have hinj : Function.Injective F := by
    intro f g hfg
    by_contra h
    let n := PiNat.firstDiff f g
    have hprefix : ∀ k ≤ n, b f k = b g k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have he : f k = g k := PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_succ_le hk)
        simp only [hb, ih (Nat.le_of_succ_le hk), he]
    have hdis : Disjoint (B f (n + 1)) (B g (n + 1)) := by
      apply closedBall_disjoint_closedBall
      change (b f n).2 * r (f n) + (b g n).2 * r (g n) <
        dist ((b f n).1 + (b f n).2 • c (f n)) ((b g n).1 + (b g n).2 • c (g n))
      rw [← hprefix n le_rfl, dist_affine _ _ (hp f n).le, ← mul_add]
      exact mul_lt_mul_of_pos_left (hd (PiNat.apply_firstDiff_ne h)) (hp f n)
    have hf : F f ∈ B f (n + 1) := mem_iInter.1 (hne f).some_mem (n + 1)
    have hg : F g ∈ B g (n + 1) := mem_iInter.1 (hne g).some_mem (n + 1)
    exact Set.disjoint_left.1 hdis hf (hfg.symm ▸ hg)
  simpa only [mk_arrow, lift_uzero, mk_nat, lift_aleph0] using mk_le_of_injective hinj

omit [NormedSpace ℝ E] in
private theorem exists_separated_cover (S : Set E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ S, A.Pairwise (fun x y => ε ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ A, dist x y < ε := by
  classical
  let P : Set (Set E) := {A | A ⊆ S ∧ A.Pairwise (fun x y => ε ≤ dist x y)}
  obtain ⟨A, hA⟩ := zorn_subset P fun C hC hchain => by
    refine ⟨⋃₀ C, ⟨sUnion_subset fun a ha => (hC ha).1, ?_⟩,
      fun a ha => subset_sUnion_of_mem ha⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, hxa⟩ := mem_sUnion.1 hx
    obtain ⟨b, hb, hyb⟩ := mem_sUnion.1 hy
    rcases hchain.total ha hb with hab | hba
    · exact (hC hb).2 (hab hxa) hyb hxy
    · exact (hC ha).2 hxa (hba hyb) hxy
  refine ⟨A, hA.prop.1, hA.prop.2, fun x hx => ?_⟩
  by_contra! h
  have hmem : insert x A ∈ P := by
    refine ⟨insert_subset hx hA.prop.1, ?_⟩
    intro a ha b hb hab
    by_cases hax : a = x
    · subst a
      exact h b ((mem_insert_iff.1 hb).resolve_left hab.symm)
    · have haA := (mem_insert_iff.1 ha).resolve_left hax
      by_cases hbx : b = x
      · subst b
        rw [dist_comm]
        exact h a haA
      · exact hA.prop.2 haA ((mem_insert_iff.1 hb).resolve_left hbx) hab
  have hxA : x ∈ A := hA.le_of_ge hmem (subset_insert x A) (mem_insert x A)
  exact hε.not_ge (by simpa using h x hxA)

/-- A nonzero real Banach space admits a dense set whose countable power has cardinality
at most that of the space. Separated nets at increasing radii and decreasing precisions
supply the dense set. Their disjoint neighborhoods are packed by scale in the unit ball. -/
theorem exists_dense_mk_power_le [CompleteSpace E] [Nontrivial E] :
    ∃ D : Set E, Dense D ∧ #D ^ ℵ₀ ≤ #E := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  have hε' (n) : ε n ≤ 1 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    simp
  choose A hA hsep hcover using
    fun n : ℕ => exists_separated_cover (closedBall (0 : E) (n + 1)) (hε n)
  let ι := Σ n : ℕ, A n
  let D : Set E := range (fun i : ι => i.2.val)
  refine ⟨D, Metric.dense_iff.2 fun x δ hδ => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ (1 / δ))
    have hx : x ∈ closedBall (0 : E) ((n : ℝ) + 1) := by
      rw [mem_closedBall, dist_zero_right]
      linarith [lt_of_le_of_lt (le_max_left _ _) hn]
    have hsmall : ε n < δ := by
      have hh := lt_of_le_of_lt (le_max_right ‖x‖ (1 / δ)) hn
      have h := (div_lt_iff₀ hδ).1 hh
      dsimp [ε]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨y, hy, hxy⟩ := hcover n x hx
    exact ⟨y, mem_ball'.2 (hxy.trans hsmall), ⟨(⟨n, ⟨y, hy⟩⟩ : ι), rfl⟩⟩
  · let t (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)
    let s (n : ℕ) : ℝ := t n / (16 * (n + 1))
    let a (n : ℕ) : E := t n • e
    let c (i : ι) : E := a i.1 + s i.1 • i.2.val
    let r (i : ι) : ℝ := s i.1 * ε i.1 / 3
    have ht (n) : 0 < t n := by dsimp [t]; positivity
    have ht' (n) : t n ≤ 1 / 2 := by
      simpa only [t, pow_one] using
        pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
          (show 1 ≤ n + 1 by omega)
    have hs (n) : 0 < s n := by dsimp [s]; positivity
    have hr (i) : 0 < r i := by dsimp [r]; positivity
    have hoff (i : ι) : dist (c i) (a i.1) + r i ≤ t i.1 / 8 := by
      have hnorm : ‖i.2.val‖ ≤ (i.1 : ℝ) + 1 := by
        simpa [dist_zero_right] using hA i.1 i.2.property
      have hprod : s i.1 * ((i.1 : ℝ) + 1) = t i.1 / 16 := by
        dsimp [s]
        field_simp
      have hsle : s i.1 ≤ t i.1 / 16 := by
        nlinarith [mul_nonneg (hs i.1).le (Nat.cast_nonneg (α := ℝ) i.1)]
      dsimp [c, r]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hs i.1)]
      have h₁ := mul_le_mul_of_nonneg_left hnorm (hs i.1).le
      have h₂ := mul_le_mul_of_nonneg_left (hε' i.1) (hs i.1).le
      calc
        _ ≤ s i.1 * ((i.1 : ℝ) + 1) + s i.1 / 3 :=
          add_le_add h₁ (div_le_div_of_nonneg_right (by simpa only [mul_one] using h₂)
            (by norm_num))
        _ ≤ _ := by rw [hprod]; linarith [hsle, ht i.1]
    have hrc (i : ι) : ‖c i‖ + r i ≤ 1 := by
      have ha : ‖a i.1‖ = t i.1 := by
        simp [a, norm_smul, Real.norm_eq_abs, abs_of_pos (ht _), he]
      have h := dist_triangle (c i) (a i.1) 0
      rw [dist_zero_right, dist_zero_right, ha] at h
      linarith [hoff i, ht' i.1]
    have hdis : Pairwise fun i j : ι => r i + r j < dist (c i) (c j) := by
      have hcross (i j : ι) (hij : i.1 < j.1) :
          r i + r j < dist (c i) (c j) := by
        have hpow : t j.1 ≤ t i.1 / 2 := by
          calc
            _ ≤ (1 / 2 : ℝ) ^ (i.1 + 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hij)
            _ = _ := by change _ = (1 / 2 : ℝ) ^ (i.1 + 1) / 2; rw [pow_succ]; ring
        have ha : dist (a i.1) (a j.1) = t i.1 - t j.1 := by
          rw [dist_eq_norm, show a i.1 - a j.1 = (t i.1 - t j.1) • e by
            simp only [a, sub_smul], norm_smul, he, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht i.1])]
        have h₁ := dist_triangle (a i.1) (c i) (a j.1)
        have h₂ := dist_triangle (c i) (c j) (a j.1)
        rw [ha, dist_comm (a i.1) (c i)] at h₁
        linarith [hoff i, hoff j, ht i.1]
      rintro ⟨n, x⟩ ⟨m, y⟩ hne
      rcases lt_trichotomy n m with h | rfl | h
      · exact hcross _ _ h
      · have hxy : x.val ≠ y.val := fun h => hne (congrArg (Sigma.mk n) (Subtype.ext h))
        have h := hsep n x.property y.property hxy
        change s n * ε n / 3 + s n * ε n / 3 <
          dist (a n + s n • x.val) (a n + s n • y.val)
        rw [dist_affine _ _ (hs n).le]
        nlinarith [mul_le_mul_of_nonneg_left h (hs n).le, mul_pos (hs n) (hε n)]
      · rw [add_comm, dist_comm]
        exact hcross _ _ h
    have hhalf (i : ι) : r i ≤ 1 / 2 := by
      linarith [hoff i, ht' i.1, dist_nonneg (x := c i) (y := a i.1)]
    exact (power_le_power_right (mk_range_le (f := fun i : ι => i.2.val))).trans
      (mk_power_le_of_disjoint_balls c r hr hhalf hrc hdis)

end DartLean

end

@[expose] public section

/-! # Cardinality of real continuous maps and Stone–Čech compactification -/

open Set Cardinal

namespace DartLean

universe u

/-- Passing to the Stone–Čech compactification preserves the cardinality of the space of
real-valued continuous maps. This only uses the universal property for compact Hausdorff
targets and density of the unit map, so the domain can be an arbitrary topological space. -/
theorem mk_continuousMap_real_stoneCech (X : Type u) [TopologicalSpace X] :
    #C(X, ℝ) = #C(StoneCech X, ℝ) := by
  apply le_antisymm
  · let e : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
    let b : ℝ → Icc (-1 : ℝ) 1 :=
      fun t => ⟨e t, Ioo_subset_Icc_self (e t).property⟩
    have hb : Continuous b := by
      apply Continuous.subtype_mk
      exact continuous_subtypeVal.comp e.continuous
    have hbi : Function.Injective b := fun _ _ h =>
      e.injective (Subtype.ext (congrArg (fun z : Icc (-1 : ℝ) 1 => z.val) h))
    let F (f : C(X, ℝ)) : C(StoneCech X, ℝ) :=
      ⟨fun y => (stoneCechExtend (hb.comp f.continuous) y).val,
        continuous_subtypeVal.comp (continuous_stoneCechExtend _)⟩
    apply mk_le_of_injective (f := F)
    intro f g h
    ext x
    apply hbi
    apply Subtype.ext
    have hx := congrArg (fun k : C(StoneCech X, ℝ) => k (stoneCechUnit x)) h
    simpa only [F, ContinuousMap.coe_mk, stoneCechExtend_stoneCechUnit, Function.comp_apply] using hx
  · let F (f : C(StoneCech X, ℝ)) : C(X, ℝ) :=
      ⟨f ∘ stoneCechUnit, f.continuous.comp continuous_stoneCechUnit⟩
    apply mk_le_of_injective (f := F)
    intro f g h
    ext y
    exact congrFun (stoneCech_hom_ext f.continuous g.continuous
      (congrArg (fun k : C(X, ℝ) => (k : X → ℝ)) h)) y

end DartLean

end
