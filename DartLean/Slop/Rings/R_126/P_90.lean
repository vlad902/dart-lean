module

public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingTheorems.T_273
public import DartLean.Slop.Rings.R_126.Def
public import DartLean.Slop.Rings.R_66.Noetherian

@[expose] public section

namespace DartLean

/-! # `RING_000126` lacks DCC on right annihilators

Write `T = Sᵐᵒᵖ` (`S = A₁(ℚ)`), so right ideals of `S` are left ideals of `T` and `N = S/M = T ⧸ M`
is a simple left `T`-module.  For a finite set `F ⊆ N` of `(1,2)`-entries, the right annihilator of
`{[[0, m], [0, 0]] : m ∈ F}` in `R = [[ℤ, N], [0, S]]` is `{r : r₂₂ ∈ ⋂_{m ∈ F} ann_S(m)}`.

* `⋂_{m ∈ F} ann(m) ≠ 0` (`R_126.exists_ne_zero_smul_eq_zero`): each `ann(m)` is nonzero because
  `M ≠ 0` (`Sᵐᵒᵖ` is not a division ring) and `T` is a left Noetherian domain, hence left Ore
  (via `linearIndependent_of_ne_common_left_multiple` from `T_273`), and the intersection is built
  one element at a time by left multiplication, using that `T` is a domain.
* A nonzero `t ∈ T` does not annihilate `N` (`R_126.exists_smul_ne_zero`): `{t | t T ⊆ M}` is a
  two-sided ideal missing `1`, hence `0` since `S` is simple.

So there is always a new `m` with `ann(F) ⊄ ann(m)`, and adding the `m`'s one at a time gives a
strictly descending chain of right annihilators.  This is the argument DART cites (via density, `N`
is infinite-dimensional over `End(N_S)`), made elementary.  -/

namespace R_126

local notation "T" => R_66op

instance : IsDomain T := by
  have := R_66_isDomain
  infer_instance

/-- Left Ore condition in the left Noetherian domain `T = Sᵐᵒᵖ`. -/
theorem exists_common_left_multiple {a b : T} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ p q : T, p * a = q * b ∧ q * b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hli := linearIndependent_of_ne_common_left_multiple ha hb hcon
  have : IsNoetherianRing T := R_66_isNoetherianRing_op
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

theorem one_notMem_M (prm : R_126.Param) : (1 : T) ∉ prm.M := fun h =>
  prm.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h)

/-- `M ≠ 0`: otherwise `T` would be a division ring, but `y ∈ S` has no right inverse. -/
theorem M_ne_bot (prm : R_126.Param) : prm.M ≠ ⊥ := by
  intro hM
  have hy : (MulOpposite.op R_66.y : T) ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : T => R_66.rep z.unop (1 : Polynomial ℚ)) h
    simp [R_66.Top] at h1
  have hspan : prm.M < Ideal.span {(MulOpposite.op R_66.y : T)} := by
    rw [hM, bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hy
  have htop := prm.isMaximal.out.2 _ hspan
  have h1 : (1 : T) ∈ Ideal.span {(MulOpposite.op R_66.y : T)} := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h1
  -- `q * op y = op (y * q.unop) = 1`
  have h2 : R_66.y * q.unop = 1 := by
    have := congrArg MulOpposite.unop hq
    simpa using this
  have h3 := congrArg (fun z : R_66 => (R_66.rep z (1 : Polynomial ℚ)).coeff 0) h2
  simp [map_mul, mul_apply_eq_comp, R_66.Top] at h3

/-- Every element of `N = T ⧸ M` is killed by a nonzero element of `T`. -/
theorem exists_ne_zero_smul_eq_zero_single (prm : R_126.Param) (z : R_126N prm) :
    ∃ p : T, p ≠ 0 ∧ p • z = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  by_cases hw : w = 0
  · exact ⟨1, one_ne_zero, by simp [hw]⟩
  obtain ⟨m, hmM, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (M_ne_bot prm)
  obtain ⟨p, q, hpq, hq⟩ := exists_common_left_multiple hw hm0
  refine ⟨p, fun hp => hq (by rw [← hpq, hp, zero_mul]), ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, hpq]
  exact prm.M.mul_mem_left q hmM

/-- A finite subset of `N` has a nonzero common annihilator in `T`. -/
theorem exists_ne_zero_smul_eq_zero (prm : R_126.Param) (F : Finset (R_126N prm)) :
    ∃ t : T, t ≠ 0 ∧ ∀ z ∈ F, t • z = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x F _ ih =>
    obtain ⟨t, ht0, ht⟩ := ih
    obtain ⟨p, hp0, hp⟩ := exists_ne_zero_smul_eq_zero_single prm (t • x)
    refine ⟨p * t, mul_ne_zero hp0 ht0, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [mul_smul, hp]
    · rw [mul_smul, ht z hz, smul_zero]

/-- A nonzero `t ∈ T` does not annihilate `N` (`S` is simple). -/
theorem exists_smul_ne_zero (prm : R_126.Param) {t : T} (ht : t ≠ 0) :
    ∃ z : R_126N prm, t • z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : IsSimpleRing R_66 := R_66_isSimpleRing
  let J : TwoSidedIdeal T := TwoSidedIdeal.mk' {s | ∀ w : T, s * w ∈ prm.M}
    (fun w => by simp)
    (fun hx hy w => by rw [add_mul]; exact prm.M.add_mem (hx w) (hy w))
    (fun hx w => by rw [neg_mul]; exact prm.M.neg_mem (hx w))
    (fun {x y} hy w => by rw [mul_assoc]; exact prm.M.mul_mem_left x (hy w))
    (fun {x y} hx w => by rw [mul_assoc]; exact hx (y * w))
  have htJ : t ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    intro w
    have := hcon (Submodule.Quotient.mk w)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at this
  have h1 := IsSimpleRing.one_mem_of_ne_zero_mem J ht htJ
  rw [TwoSidedIdeal.mem_mk'] at h1
  exact one_notMem_M prm (by simpa using h1 1)

/-- One step: for a finite `F ⊆ N`, a new `m` and a `t` killing `F` but not `m`. -/
theorem exists_step (prm : R_126.Param) (F : Finset (R_126N prm)) :
    ∃ p : R_126N prm × T, (∀ z ∈ F, p.2 • z = 0) ∧ p.2 • p.1 ≠ 0 := by
  obtain ⟨t, ht0, ht⟩ := exists_ne_zero_smul_eq_zero prm F
  obtain ⟨z, hz⟩ := exists_smul_ne_zero prm ht0
  exact ⟨(z, t), ht, hz⟩

/-- Right multiplication of a `(1,2)`-entry by a diagonal `(0, s)`, read in `Rᵐᵒᵖ`. -/
theorem op_inl_mul_op_inr (prm : R_126.Param) (s : R_66) (z : R_126N prm) :
    (MulOpposite.op (TrivSqZeroExt.inl ((0 : ℤ), s) : R_126 prm)) *
      MulOpposite.op (TrivSqZeroExt.inr z : R_126 prm) =
      MulOpposite.op (TrivSqZeroExt.inr ((MulOpposite.op s : T) • z) : R_126 prm) := by
  rw [← MulOpposite.op_mul]
  congr 1
  exact TrivSqZeroExt.inr_mul_inl _ _

end R_126

open R_126 in
/-- DART: `RING_000126` **lacks DCC on right annihilators** (`PROP_000090` on the right).
The right annihilators of `{[[0, m], [0, 0]] : m ∈ Fₖ}` for a growing sequence of finite sets
`Fₖ ⊆ S/M` descend strictly forever; see the section docstring above. -/
@[dart_ring_property]
theorem not_P_90_right_R_126 (prm : R_126.Param) : ¬ P_90.right (R_126 prm) := by
  classical
  intro h
  choose pick hpick using exists_step prm
  let g : ℕ → Finset (R_126N prm) := fun n => Nat.rec ∅ (fun _ F => insert (pick F).1 F) n
  have hg : ∀ n, g (n + 1) = insert (pick (g n)).1 (g n) := fun _ => rfl
  let X : ℕ → Set (R_126 prm)ᵐᵒᵖ := fun n =>
    (fun z => MulOpposite.op (TrivSqZeroExt.inr z : R_126 prm)) '' {z | z ∈ g n}
  let f : ℕ → Set (R_126 prm)ᵐᵒᵖ := fun n => {a | ∀ x ∈ X n, a * x = 0}
  have hXmono : ∀ n, X n ⊆ X (n + 1) := fun n => by
    refine Set.image_mono ?_
    rw [hg]
    exact fun z hz => Finset.mem_insert_of_mem hz
  obtain ⟨n, hn⟩ := h f (fun n => ⟨X n, rfl⟩) (fun n a ha x hx => ha x (hXmono n hx))
  set p := pick (g n)
  let a : (R_126 prm)ᵐᵒᵖ := MulOpposite.op (TrivSqZeroExt.inl ((0 : ℤ), p.2.unop))
  have key : ∀ z, a * (MulOpposite.op (TrivSqZeroExt.inr z : R_126 prm) : (R_126 prm)ᵐᵒᵖ) =
      (MulOpposite.op (TrivSqZeroExt.inr (p.2 • z) : R_126 prm) : (R_126 prm)ᵐᵒᵖ) := fun z =>
    (op_inl_mul_op_inr prm _ z).trans (by rw [MulOpposite.op_unop])
  have hmem : a ∈ f n := by
    rintro _ ⟨z, hz, rfl⟩
    rw [key, (hpick (g n)).1 z hz, TrivSqZeroExt.inr_zero, MulOpposite.op_zero]
  have hnot := hn hmem ((MulOpposite.op (TrivSqZeroExt.inr p.1 : R_126 prm)))
    ⟨p.1, by rw [Set.mem_ofPred_eq, hg]; exact Finset.mem_insert_self _ _, rfl⟩
  rw [key] at hnot
  apply (hpick (g n)).2
  have := congrArg (fun r : (R_126 prm)ᵐᵒᵖ => TrivSqZeroExt.snd r.unop) hnot
  simpa using this

end DartLean
