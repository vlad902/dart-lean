module

public import DartLean.Slop.CSContinuous.SemiperfectContinuous
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_179.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_101909` — right quasi-continuous ∧ left FPF ⟹ right mininjective

**Statement** (`T_101909/LOG.yaml`): *ring is quasi-continuous on the right AND ring is finitely
pseudo-Frobenius on the left ===> ring is mininjective on the right.*

Everything below is proved in the repo's left-handed convention (left quasi-continuous ∧ right
FPF ⟹ left mininjective, `T_101909_mirror`) and transported to DaRT's orientation through `Rᵐᵒᵖ`.
Let `T` be a minimal left ideal and `f : T → R` left `R`-linear; we show `f` is right
multiplication by some `c`, i.e. extends to `R`.

1. **Graph trick** (`exists_eq_mul_of_annSplit`).  A left quasi-continuous ring has the
   annihilator splitting property (Nicholson–Yousif, *Quasi-Frobenius Rings*, Thm. 6.31:
   disjoint left ideals `P`, `Q` admit `1 = b + c` with `P b = 0`, `Q c = 0`).  If `u, f : T → R`
   are linear, `f(T) ⊆ Q` and `(u - f)(T) ∩ Q = 0`, splitting `P = (u - f)(T)` against `Q`
   gives `f t = f t (b + c) = f t b = u t b`.
2. If `f t ∈ T` forces `t = 0`, take `u = id`, `Q = f(T)`: `f` is right multiplication.
   Otherwise (`T` simple) `f(T) ⊆ T`.
3. If some `t r ∉ T`, then `t ↦ t r` meets `T` only in `0`; take `u = (· * r)`, `Q = T`, so
   `f t = t r b`.
4. Otherwise `T` is a two-sided ideal and `f` is an element `δ` of the division ring
   `Δ = End(_R T)` (Schur).  Suppose `δ` is not right multiplication `ρ_c`.  Choose a `Δ`-basis
   `(e_j)` of `T` and let `K ⊆ T` be the right ideal of vectors whose coordinates all lie in
   `{ρ_r}` (a subring of `Δ`, since `ρ_r ρ_s = ρ_{sr}` in `Δ`).  Then:
   * `R/K` is a faithful cyclic right module: if `R r ⊆ K` with `r ≠ 0` then `R r = T ⊆ K`, but
     `δ e_j ∈ T` has coordinate `δ` at `j`;
   * every `x` with `x K = 0` kills each `e_j`, hence (being `Δ`-linear, `x (δ' v) = δ' (x v)`)
     kills `T`.
   Right FPF writes `1 = Σ x_i s_i` with `x_i K = 0` (the generator condition on `R/K`), so
   `t = Σ x_i (s_i t) = 0` for every `t ∈ T`, contradicting `T ≠ 0`.

The idea of step 4 (test module `R/K` over a basis of `T` as a module over `End(T)`) is this
project's own, and so is the rule.  No published source is known (Faith–Page's FPF monograph
treats FPF rings with extra hypotheses such as quasi-duo, cf. `T_101304`).
-/

namespace FPFQuasiContinuousMininjective

variable {S : Type u} [Ring S]

/-- **Graph trick under annihilator splitting.**  If `f(T) ⊆ Q` and `(u - f)(T)` meets `Q` only in
`0`, then `f` is `u` followed by right multiplication by a fixed element. -/
theorem exists_eq_mul_of_annSplit (h : IsAnnSplitRing S) {T Q : Ideal S} (u f : T →ₗ[S] S)
    (hfQ : ∀ t, f t ∈ Q) (hdisj : ∀ t, u t - f t ∈ Q → u t - f t = 0) :
    ∃ b : S, ∀ t, f t = u t * b := by
  obtain ⟨b, c, hb, hc, h1⟩ := h (LinearMap.range (u - f)) Q (by
    rw [Submodule.disjoint_def]
    rintro x ⟨t, rfl⟩ hx
    exact hdisj t hx)
  refine ⟨b, fun t => ?_⟩
  have h1' : (u t - f t) * b = 0 := hb _ ⟨t, rfl⟩
  have h2 : f t * c = 0 := hc _ (hfQ t)
  rw [sub_mul, sub_eq_zero] at h1'
  calc f t = f t * (b + c) := by rw [← h1, mul_one]
    _ = u t * b := by rw [mul_add, h2, add_zero, h1']

/-- For a minimal left ideal `T` and a linear `f : T → S`, the preimage of a left ideal `Q` is
either `0` or all of `T`. -/
theorem forall_or_forall_of_isAtom {T : Ideal S} (hT : IsAtom T) (f : T →ₗ[S] S) (Q : Ideal S) :
    (∀ t : T, f t ∈ Q → t = 0) ∨ (∀ t : T, f t ∈ Q) := by
  have hK : (Submodule.comap f Q).map T.subtype ≤ T := by
    rintro _ ⟨t, -, rfl⟩
    exact t.property
  rcases hT.le_iff.mp hK with hK' | hK'
  · left
    intro t ht
    have hmem : (t : S) ∈ (Submodule.comap f Q).map T.subtype := ⟨t, ht, rfl⟩
    rw [hK', Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · right
    intro t
    have hmem : (t : S) ∈ (Submodule.comap f Q).map T.subtype := by rw [hK']; exact t.property
    obtain ⟨t', ht', heq⟩ := hmem
    rwa [← Subtype.ext heq]

/-- Right multiplication by `r` as an endomorphism of a two-sided ideal `T`. -/
def rho {T : Ideal S} (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) (r : S) : Module.End S T where
  toFun t := ⟨t * r, hR t t.property r⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' s x := Subtype.ext (by simp [mul_assoc])

theorem rho_apply {T : Ideal S} (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) (r : S) (t : T) :
    ((rho hR r t : T) : S) = t * r := rfl

theorem rho_add {T : Ideal S} (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) (a b : S) :
    rho hR (a + b) = rho hR a + rho hR b := by
  ext t; simp [rho_apply, mul_add]

theorem rho_mul {T : Ideal S} (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) (a b : S) :
    rho hR b * rho hR a = rho hR (a * b) := by
  ext t; simp [rho_apply, mul_assoc]

theorem rho_zero {T : Ideal S} (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) : rho hR 0 = 0 := by
  ext t; simp [rho_apply]

theorem rho_one {T : Ideal S} (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) : rho hR 1 = 1 := by
  ext t; simp [rho_apply]

/-- In a right FPF ring, every endomorphism of a minimal left ideal `T` that is a two-sided
ideal is right multiplication by an element of the ring. -/
theorem exists_eq_rho_of_fpf (h79 : P_79.{u}.right S) {T : Ideal S} (hT : IsAtom T)
    (hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T) (δ : Module.End S T) : ∃ c : S, δ = rho hR c := by
  classical
  by_contra hδ
  push Not at hδ
  have : IsSimpleModule S T := isSimpleModule_iff_isAtom.mpr hT
  set b := Module.Basis.ofVectorSpace (Module.End S T) T with hb
  -- `good t`: every coordinate of `t` is a right multiplication.
  let good : T → Prop := fun t => ∀ j, ∃ r : S, b.repr t j = rho hR r
  have good_zero : good 0 := fun j => ⟨0, by simp [rho_zero]⟩
  have good_add : ∀ x y, good x → good y → good (x + y) := by
    intro x y hx hy j
    obtain ⟨r, hr⟩ := hx j
    obtain ⟨s, hs⟩ := hy j
    exact ⟨r + s, by rw [map_add, Finsupp.add_apply, hr, hs, rho_add]⟩
  have good_mul : ∀ x (s : S), good x → good (rho hR s x) := by
    intro x s hx j
    obtain ⟨r, hr⟩ := hx j
    refine ⟨r * s, ?_⟩
    have : rho hR s x = rho hR s • x := rfl
    rw [this, map_smul, Finsupp.smul_apply, hr, smul_eq_mul, rho_mul]
  have good_basis : ∀ i, good (b i) := by
    intro i j
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, (rho_one hR).symm⟩
    · exact ⟨0, (rho_zero hR).symm⟩
  -- The right ideal `K` of good vectors, as a left ideal of `Sᵐᵒᵖ`.
  let L : Ideal Sᵐᵒᵖ :=
    { carrier := {x | ∃ hx : x.unop ∈ T, good ⟨x.unop, hx⟩}
      add_mem' := by
        rintro x y ⟨hx, gx⟩ ⟨hy, gy⟩
        exact ⟨T.add_mem hx hy, good_add _ _ gx gy⟩
      zero_mem' := ⟨T.zero_mem, good_zero⟩
      smul_mem' := by
        rintro s x ⟨hx, gx⟩
        exact ⟨hR _ hx _, good_mul _ s.unop gx⟩ }
  have hT0 : ∃ t : T, t ≠ 0 := by
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.1
    exact ⟨⟨t, ht⟩, fun h => ht0 (congrArg Subtype.val h)⟩
  -- `δ` applied to a basis vector is not good.
  have hbad : ∃ t : T, ¬ good t := by
    obtain ⟨t, ht⟩ := hT0
    have : Nonempty (Module.Basis.ofVectorSpaceIndex (Module.End S T) T) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact ht (b.ext_elem fun i => isEmptyElim i)
    obtain ⟨j⟩ := this
    refine ⟨δ (b j), fun hg => ?_⟩
    obtain ⟨r, hr⟩ := hg j
    have : δ (b j) = δ • b j := rfl
    rw [this, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at hr
    exact hδ r hr
  -- `Sᵐᵒᵖ ⧸ L` is faithful.
  have hfaith : ∀ r : Sᵐᵒᵖ, (∀ s, r * s ∈ L) → (∀ s, r * s ∈ L) → r = 0 := by
    intro r hr _
    by_contra hr0
    obtain ⟨t, ht⟩ := hbad
    apply ht
    have hrT : r.unop ∈ T := by simpa using (hr 1).1
    have hspan : Ideal.span {r.unop} = T := by
      rcases hT.le_iff.mp ((Ideal.span_singleton_le_iff_mem T).mpr hrT) with h | h
      · exact absurd (Ideal.span_singleton_eq_bot.mp h) (fun h0 => hr0 (by simpa using h0))
      · exact h
    have htmem : (t : S) ∈ Ideal.span {r.unop} := hspan ▸ t.property
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp htmem
    obtain ⟨_, hg⟩ := hr (MulOpposite.op s)
    have : (⟨(r * MulOpposite.op s).unop, (hr (MulOpposite.op s)).1⟩ : T) = t :=
      Subtype.ext (by simpa using hs)
    rw [← this]
    exact hg
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful (R := Sᵐᵒᵖ) h79 L L hfaith
  -- Elements killing `K` kill `T`.
  have hkill : ∀ z : Sᵐᵒᵖ, (∀ l ∈ L, l * z = 0) → ∀ t : T, z.unop * (t : S) = 0 := by
    intro z hz t
    have hbj : ∀ j, z.unop * (b j : S) = 0 := by
      intro j
      have := hz (MulOpposite.op (b j : S)) ⟨(b j).property, good_basis j⟩
      simpa using congrArg MulOpposite.unop this
    have ht : t ∈ Submodule.span (Module.End S T) (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hbj j
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, hx, hy]
    | smul δ' x _ hx =>
      have : ((δ' • x : T) : S) = δ' x := rfl
      rw [this]
      have h0 : (z.unop • x : T) = 0 := Subtype.ext (by simpa using hx)
      have h1 := congrArg Subtype.val (δ'.map_smul z.unop x)
      rw [h0, map_zero] at h1
      simpa using h1.symm
  obtain ⟨t, ht⟩ := hT0
  apply ht
  have hsum' : ∑ i, ((z₁ i).unop * (s₁ i).unop + (z₂ i).unop * (s₂ i).unop) = 1 := by
    simpa using congrArg MulOpposite.unop hsum
  apply Subtype.ext
  change (t : S) = 0
  calc (t : S) = 1 * t := (one_mul _).symm
    _ = ∑ i, ((z₁ i).unop * ((s₁ i).unop * t) + (z₂ i).unop * ((s₂ i).unop * t)) := by
      rw [← hsum', Finset.sum_mul]
      simp [add_mul, mul_assoc]
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hkill _ (hz₁ i) ⟨_, T.mul_mem_left _ t.property⟩, hkill _ (hz₂ i) ⟨_, T.mul_mem_left _ t.property⟩,
        add_zero]

/-- **Core (left-handed).**  A left quasi-continuous (annihilator-splitting) right FPF ring is
left mininjective. -/
theorem p179_left_of_annSplit_of_fpf_right (h : IsAnnSplitRing S) (h79 : P_79.{u}.right S) :
    P_179.left S := by
  intro T hT f
  suffices hc : ∃ c : S, ∀ t : T, f t = (t : S) * c by
    obtain ⟨c, hc⟩ := hc
    exact ⟨LinearMap.toSpanSingleton S S c, fun x hx => by simp [hc ⟨x, hx⟩]⟩
  rcases forall_or_forall_of_isAtom hT f T with h1 | h1
  · -- `f(T) ∩ T = 0`: compare `f` with the inclusion.
    refine exists_eq_mul_of_annSplit h T.subtype f (Q := LinearMap.range f)
      (fun t => ⟨t, rfl⟩) (fun t ht => ?_)
    obtain ⟨s, hs⟩ := ht
    have hst : f (s + t) = (t : S) := by
      rw [map_add, hs]; simp
    have h0 : s + t = 0 := h1 _ (hst ▸ t.property)
    have ht0 : (t : S) = 0 := by rw [← hst, h0, map_zero]
    have : t = 0 := Subtype.ext ht0
    simp [this]
  · by_cases hR : ∀ t ∈ T, ∀ r : S, t * r ∈ T
    · obtain ⟨c, hc⟩ := exists_eq_rho_of_fpf h79 hT hR (f.codRestrict T h1)
      exact ⟨c, fun t => congrArg Subtype.val (LinearMap.congr_fun hc t)⟩
    · push Not at hR
      obtain ⟨t₀, ht₀, r, hr⟩ := hR
      let u : T →ₗ[S] S := (LinearMap.toSpanSingleton S S r).comp T.subtype
      have hu : ∀ t : T, u t = (t : S) * r := fun t => by simp [u]
      rcases forall_or_forall_of_isAtom hT u T with h2 | h2
      · obtain ⟨b, hb⟩ := exists_eq_mul_of_annSplit h u f h1 (fun t ht => by
          have hut : u t ∈ T := by simpa using T.add_mem ht (h1 t)
          rw [h2 t hut, map_zero, map_zero, sub_zero])
        exact ⟨r * b, fun t => by rw [hb t, hu, mul_assoc]⟩
      · exact absurd (by simpa [hu] using h2 ⟨t₀, ht₀⟩) hr

end FPFQuasiContinuousMininjective

open FPFQuasiContinuousMininjective

variable {R : Type u} [Ring R]

/-- **T_101909, left-handed mirror**: left quasi-continuous ∧ right FPF ⟹ left mininjective. -/
theorem T_101909_mirror : P_109.left R ∧ P_79.{u}.right R → P_179.left R :=
  fun ⟨h109, h79⟩ => p179_left_of_annSplit_of_fpf_right (isAnnSplitRing_of_p109 h109) h79

/-- **T_101909** (matching `T_101909/LOG.yaml`, side codes `3:109 ∧ 2:79 ⟹ 3:179`): *right
quasi-continuous ∧ left finitely pseudo-Frobenius ⟹ right mininjective.* -/
@[dart_ring_theorem]
theorem T_101909 : P_109.right R ∧ P_79.{u}.left R → P_179.right R :=
  fun ⟨h109, h79⟩ => T_101909_mirror (R := Rᵐᵒᵖ) ⟨h109, RingProperty.right_op_of_left R h79⟩

end DartLean
