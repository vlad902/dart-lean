module

public import DartLean.Slop.FPF.CommFPFQuotientInjective
public import DartLean.Slop.RingProperties.P_157.Def
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nakayama

@[expose] public section

universe u

namespace DartLean

namespace CommFPFHensel

open Polynomial CommFPFQuotientInjective

/-! # Hensel roots in commutative self-injective rings

For a commutative self-injective ring `S`:

* `isUnit_of_regular`: regular elements are units;
* `isUnit_add`: a unit plus a singular element (one with essential annihilator) is a unit;
* `exists_decomp`: every `q` splits along an idempotent `e` into a singular part `e q` and a
  part `(1 - e) q + e` that is a unit (the injective hull of `ann q`, realized inside `S`, is a
  summand `e S`);
* `injective_adjoinRoot`: `S[T]/(g)` is self-injective for `g` monic (the coefficient of
  `T^{n-1}` is a nondegenerate Frobenius functional; Baer's criterion);
* `exists_root`: a Hensel lemma along the singular elements: if `γ` is singular, `h` is monic
  and `h(y)` is a unit, then `g = (T - y) h + γ` has a root `u` with `u - y ∈ γ S`.
-/

section SelfInjective

variable {S : Type u} [CommRing S]

/-- In a self-injective ring every regular element is a unit. -/
theorem isUnit_of_regular (hS : Module.Injective S S) {c : S}
    (hc : ∀ y : S, y * c = 0 → y = 0) : IsUnit c := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton S S c) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hc y (by simpa using hy)
  obtain ⟨h, hh⟩ := hS.out _ hinj LinearMap.id
  have h1 : h c = 1 := by simpa using hh 1
  have : h c = c * h 1 := by
    rw [show c = c • (1 : S) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  exact IsUnit.of_mul_eq_one (h 1) (by rw [← this, h1])

/-- In a self-injective ring, a unit plus a singular element is a unit. -/
theorem isUnit_add (hS : Module.Injective S S) {v z : S} (hv : IsUnit v)
    (hz : IsEssential (ann (A := S) z)) : IsUnit (v + z) := by
  refine isUnit_of_regular hS fun y hy => ?_
  by_contra hy0
  obtain ⟨w, hw⟩ := hv.exists_left_inv
  obtain ⟨t, ht0, htz⟩ := exists_mul_ne_zero_mem hz hy0
  rw [mem_ann, smul_eq_mul] at htz
  apply ht0
  linear_combination w * t * hy - w * htz - t * y * hw

/-- The singular elements are closed under multiplication by ring elements. -/
theorem isEssential_ann_mul {z : S} (hz : IsEssential (ann (A := S) z)) (r : S) :
    IsEssential (ann (A := S) (z * r)) := by
  rw [mul_comm]; exact isEssential_ann_mul_left hz r

theorem isEssential_ann_neg {z : S} (hz : IsEssential (ann (A := S) z)) :
    IsEssential (ann (A := S) (-z)) := by
  simpa using isEssential_ann_mul hz (-1)

/-- A singular element lies in the Jacobson radical of a self-injective ring. -/
theorem mem_jacobson (hS : Module.Injective S S) {z : S} (hz : IsEssential (ann (A := S) z)) :
    z ∈ (⊥ : Ideal S).jacobson := by
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro r
  simpa [add_comm] using isUnit_add hS isUnit_one (isEssential_ann_mul hz r)

/-- **Idempotent splitting.**  For `q` in a commutative self-injective ring there is an idempotent
`e` with `e q` singular and `(1 - e) q + e` a unit. -/
theorem exists_decomp (hS : Module.Injective S S) (q : S) :
    ∃ e : S, e * e = e ∧ IsEssential (ann (A := S) (e * q)) ∧ IsUnit ((1 - e) * q + e) := by
  obtain ⟨E, hNE, -, ⟨E', hEE'⟩, -⟩ := exists_isCompl_isEssentialIn_of_injective hS (ann q)
  obtain ⟨e, he, e', he', hee'⟩ :=
    Submodule.mem_sup.mp (hEE'.sup_eq_top ▸ Submodule.mem_top (x := (1 : S)))
  -- every `x ∈ E` satisfies `x = x e`
  have hfix : ∀ x ∈ E, x * e = x := by
    intro x hx
    have h1 : x * e' ∈ E' := by simpa [smul_eq_mul, mul_comm] using E'.smul_mem x he'
    have h2 : x * e' ∈ E := by
      have : x * e' = x - e * x := by linear_combination x * hee'
      rw [this]; exact E.sub_mem hx (by simpa [smul_eq_mul] using E.smul_mem e hx)
    have h3 : x * e' = 0 := by
      have := hEE'.inf_eq_bot ▸ (Submodule.mem_inf.mpr ⟨h2, h1⟩)
      simpa using this
    linear_combination x * hee' - h3
  have hee : e * e = e := hfix e he
  refine ⟨e, hee, ?_, isUnit_of_regular hS fun t ht => ?_⟩
  · intro K hK
    obtain ⟨r, hrK, hr0⟩ := (Submodule.ne_bot_iff K).mp hK
    rw [Submodule.ne_bot_iff]
    by_cases h1 : (1 - e) * r = 0
    · have hrE : r ∈ E := by
        have : r = r * e := by linear_combination h1
        rw [this]; simpa [smul_eq_mul] using E.smul_mem r he
      have hspan : Submodule.span S {r} ≤ E := (Submodule.span_singleton_le_iff_mem _ _).mpr hrE
      have hne : Submodule.span S {r} ≠ ⊥ := by simpa [Submodule.span_singleton_eq_bot] using hr0
      obtain ⟨w, ⟨hwN, hwr⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hNE.2 _ hspan hne)
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hwr
      refine ⟨s • r, ⟨?_, K.smul_mem s hrK⟩, hw0⟩
      simp only [SetLike.mem_coe, mem_ann, smul_eq_mul] at hwN ⊢
      linear_combination e * hwN
    · refine ⟨(1 - e) * r, ⟨?_, by simpa [smul_eq_mul] using K.smul_mem (1 - e) hrK⟩, h1⟩
      simp only [SetLike.mem_coe, mem_ann, smul_eq_mul]
      linear_combination (-(r * q)) * hee
  · have hte : t * e = 0 := by linear_combination e * ht + (t * q - t) * hee
    have htq : t ∈ ann (A := S) q := by
      rw [mem_ann, smul_eq_mul]; linear_combination ht + q * hte - hte
    rw [← hfix t (hNE.1 htq), hte]

end SelfInjective

section Frobenius

variable {Q : Type u} [CommRing Q] {g : Q[X]} (hg : g.Monic)

/-- The `k`-th coordinate of `AdjoinRoot g` in the basis `1, θ, …, θ^{n-1}`. -/
noncomputable def co (k : ℕ) : AdjoinRoot g →ₗ[Q] Q :=
  (lcoeff Q k) ∘ₗ AdjoinRoot.modByMonicHom hg

theorem co_mk (k : ℕ) (p : Q[X]) : co hg k (AdjoinRoot.mk g p) = (p %ₘ g).coeff k := by
  simp [co, AdjoinRoot.modByMonicHom_mk]

theorem co_mk_of_degree_lt {p : Q[X]} (hp : p.degree < g.natDegree) (k : ℕ) :
    co hg k (AdjoinRoot.mk g p) = p.coeff k := by
  nontriviality Q
  rw [co_mk, (modByMonic_eq_self_iff hg).mpr (by rwa [degree_eq_natDegree hg.ne_zero])]

theorem co_smul_left (k : ℕ) (a : Q) (z : AdjoinRoot g) :
    co hg k (algebraMap Q (AdjoinRoot g) a * z) = a * co hg k z := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]


theorem eq_zero_of_co (hg1 : g ≠ 1) {z : AdjoinRoot g}
    (h : ∀ k < g.natDegree, co hg k z = 0) : z = 0 := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
  rw [← AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g p), AdjoinRoot.modByMonicHom_mk]
  have : p %ₘ g = 0 := by
    ext k
    by_cases hk : k < g.natDegree
    · simpa [co_mk] using h k hk
    · rw [coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_modByMonic_lt p hg hg1).trans_le (not_lt.mp hk))
  rw [this, map_zero]

theorem eq_sum_co (hg1 : g ≠ 1) (z : AdjoinRoot g) :
    z = ∑ k ∈ Finset.range g.natDegree, co hg k z • AdjoinRoot.root g ^ k := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
  conv_lhs => rw [← AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g p), AdjoinRoot.modByMonicHom_mk,
    ← AdjoinRoot.aeval_eq, aeval_eq_sum_range' (natDegree_modByMonic_lt p hg hg1)]
  simp [co_mk]

/-- Multiplication by `θ` in coordinates. -/
theorem co_root_mul (hn : 0 < g.natDegree) (k : ℕ) (z : AdjoinRoot g) :
    co hg k (AdjoinRoot.root g * z) =
      (if k = 0 then 0 else co hg (k - 1) z) - g.coeff k * co hg (g.natDegree - 1) z := by
  have hg1 : g ≠ 1 := by rintro rfl; simp at hn
  induction z using AdjoinRoot.induction_on with
  | ih p =>
  set n := g.natDegree
  set r := p %ₘ g
  have hr : r.natDegree < n := natDegree_modByMonic_lt p hg hg1
  have hmk : AdjoinRoot.mk g p = AdjoinRoot.mk g r := by
    rw [← AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g p), AdjoinRoot.modByMonicHom_mk]
  set c := r.coeff (n - 1)
  have h1 : AdjoinRoot.root g * AdjoinRoot.mk g p = AdjoinRoot.mk g (X * r - C c * g) := by
    rw [hmk, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, AdjoinRoot.mk_X]
  have hdeg : (X * r - C c * g).degree < (n : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hm
    · have h2 : (X * r).coeff n = c := by
        obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        simp only [c, hj, coeff_X_mul, Nat.add_sub_cancel]
      have hgn : g.coeff n = 1 := hg.coeff_natDegree
      rw [h2, hgn, mul_one, sub_self]
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero, sub_zero]
  have hrr : r %ₘ g = r := by
    nontriviality Q
    exact (modByMonic_eq_self_iff hg).mpr
      (degree_lt_degree hr)
  rw [h1, co_mk_of_degree_lt hg hdeg, coeff_sub, coeff_C_mul, hmk, co_mk, hrr]
  rcases k with _ | k
  · simp [c, n, mul_comm, co_mk, hrr]
  · simp only [coeff_X_mul, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero k), co_mk, hrr]
    ring

/-- `χ` is represented by `c` against the Frobenius functional `co (n - 1)`. -/
def IsRep (χ : AdjoinRoot g →ₗ[Q] Q) : Prop :=
  ∃ c : AdjoinRoot g, ∀ d, χ d = co hg (g.natDegree - 1) (c * d)

theorem isRep_co (hn : 0 < g.natDegree) : ∀ k < g.natDegree, IsRep hg (co hg k) := by
  have hdown : ∀ j, j < g.natDegree → IsRep hg (co hg (g.natDegree - 1 - j)) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨1, fun d => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ := ih (by omega)
      refine ⟨c * AdjoinRoot.root g +
        algebraMap Q _ (g.coeff (g.natDegree - 1 - j)), fun d => ?_⟩
      have h := co_root_mul hg hn (g.natDegree - 1 - j) d
      rw [ite_eq_right (by omega), show g.natDegree - 1 - j - 1 = g.natDegree - 1 - (j + 1) by omega,
        hc] at h
      rw [add_mul, map_add, co_smul_left, mul_assoc, h]
      ring
  intro k hk
  simpa [show g.natDegree - 1 - (g.natDegree - 1 - k) = k by omega] using
    hdown (g.natDegree - 1 - k) (by omega)

theorem isRep (hn : 0 < g.natDegree) (χ : AdjoinRoot g →ₗ[Q] Q) : IsRep hg χ := by
  have hg1 : g ≠ 1 := by rintro rfl; simp at hn
  have hc : ∀ k, ∃ c : AdjoinRoot g, k < g.natDegree →
      ∀ d, co hg k d = co hg (g.natDegree - 1) (c * d) := by
    intro k
    by_cases hk : k < g.natDegree
    · obtain ⟨c, hc⟩ := isRep_co hg hn k hk
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  refine ⟨∑ k ∈ Finset.range g.natDegree,
    algebraMap Q _ (χ (AdjoinRoot.root g ^ k)) * c k, fun d => ?_⟩
  conv_lhs => rw [eq_sum_co hg hg1 d]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, smul_eq_mul, hc k (Finset.mem_range.mp hk), mul_assoc, co_smul_left, mul_comm]

theorem eq_zero_of_forall_co (hn : 0 < g.natDegree) {z : AdjoinRoot g}
    (h : ∀ d, co hg (g.natDegree - 1) (z * d) = 0) : z = 0 := by
  have hg1 : g ≠ 1 := by rintro rfl; simp at hn
  refine eq_zero_of_co hg hg1 fun k hk => ?_
  obtain ⟨c, hc⟩ := isRep_co hg hn k hk
  rw [hc, mul_comm]
  exact h c

include hg in
/-- **`Q[T]/(g)` is self-injective** for a monic `g` of positive degree over a commutative
self-injective ring `Q` (it is a Frobenius `Q`-algebra). -/
theorem injective_adjoinRoot (hQ : Module.Injective Q Q) (hn : 0 < g.natDegree) :
    Module.Injective (AdjoinRoot g) (AdjoinRoot g) := by
  refine Module.Baer.injective fun I f => ?_
  let ι : I →ₗ[Q] AdjoinRoot g := I.subtype.restrictScalars Q
  let L : I →ₗ[Q] Q := co hg (g.natDegree - 1) ∘ₗ f.restrictScalars Q
  obtain ⟨χ, hχ⟩ := hQ.out ι Subtype.val_injective L
  obtain ⟨c, hc⟩ := isRep hg hn χ
  refine ⟨LinearMap.toSpanSingleton _ _ c, fun x hx => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, eq_comm, ← sub_eq_zero]
  refine eq_zero_of_forall_co hg hn fun d => ?_
  have hdx : d * x ∈ I := I.smul_mem d hx
  have h1 : f ⟨d * x, hdx⟩ = d * f ⟨x, hx⟩ := by
    rw [← smul_eq_mul (a := d) (b := f ⟨x, hx⟩), ← map_smul]; rfl
  have h2 := hχ ⟨d * x, hdx⟩
  simp only [ι, L, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    Submodule.coe_subtype, h1] at h2
  rw [hc] at h2
  rw [sub_mul, map_sub, mul_comm (f _) d, ← h2]
  ring_nf

end Frobenius

end CommFPFHensel

namespace CommFPFHensel

open Polynomial CommFPFQuotientInjective

section Hensel

variable {Q : Type u} [CommRing Q]

/-- **Hensel lemma along singular elements** of a commutative self-injective ring `Q`.  If `γ` is
singular (essential annihilator), `h` is monic and `h(y)` is a unit, then
`g = (T - y) h + γ` has a root `u` with `u - y ∈ γ Q`.

Proof: in the self-injective ring `C = Q[T]/(g)` split `q = θ - y` by an idempotent `e`
(`exists_decomp`).  On `e C` the element `q` is singular, so `h(θ)` is a unit there and
`e q ∈ γ · e C`; Nakayama (`γ ∈ J(Q)`) gives `e C = Q e`, so `θ e = u e`.  On `(1 - e) C` the
element `q` is a unit, which forces `ann_Q e = 0` (compare top coefficients); hence `g(u) = 0`. -/
theorem exists_root (hQ : Module.Injective Q Q) {y γ : Q} (hγ : IsEssential (ann (A := Q) γ))
    {h : Q[X]} (hh : h.Monic) (hhy : IsUnit (h.eval y)) :
    ∃ u c : Q, ((X - C y) * h + C γ).eval u = 0 ∧ u - y = γ * c := by
  rcases subsingleton_or_nontrivial Q with hQs | hQs
  · exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set g := (X - C y) * h + C γ with hgdef
  have hm : ((X - C y) * h).Monic := (monic_X_sub_C y).mul hh
  have hmdeg : ((X - C y) * h).natDegree = h.natDegree + 1 := by
    rw [(monic_X_sub_C y).natDegree_mul hh, natDegree_X_sub_C, add_comm]
  have hg : g.Monic := hm.add_of_left (by
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree hm.ne_zero, hmdeg]
    exact_mod_cast Nat.succ_pos _)
  have hgdeg : g.natDegree = h.natDegree + 1 := by rw [hgdef, natDegree_add_C, hmdeg]
  have hn : 0 < g.natDegree := by omega
  set θ := AdjoinRoot.root g
  let ι := algebraMap Q (AdjoinRoot g)
  have hC := injective_adjoinRoot hg hQ hn
  have hθ : aeval θ g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set H := aeval θ h
  set q := θ - ι y
  have hqh : q * H = -ι γ := by
    have : aeval θ g = q * H + ι γ := by
      simp [g, q, H, ι, aeval_C]
    rw [hθ] at this
    linear_combination -this
  obtain ⟨k₀, hk₀⟩ := (X_sub_C_dvd_sub_C_eval (a := y) (p := h))
  have hk : H = ι (h.eval y) + q * aeval θ k₀ := by
    have := congrArg (aeval θ) hk₀
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    simp only [H, q, ι]
    linear_combination this
  obtain ⟨e, hee, hZ, hU⟩ := exists_decomp hC q
  -- `e h(θ) + (1 - e)` is a unit
  have hbase : IsUnit (e * ι (h.eval y) + (1 - e)) := by
    obtain ⟨w, hw⟩ := hhy.exists_right_inv
    refine IsUnit.of_mul_eq_one (e * ι w + (1 - e)) ?_
    have hw' : ι (h.eval y) * ι w = 1 := by rw [← map_mul, hw, map_one]
    linear_combination e * e * hw' + (2 - ι (h.eval y) - ι w) * hee
  have hU1 : IsUnit (e * H + (1 - e)) := by
    have := isUnit_add hC hbase (isEssential_ann_mul hZ (aeval θ k₀))
    convert this using 1
    rw [hk]; ring
  obtain ⟨v, hv⟩ := hU1.exists_right_inv
  have heq : e * q = -(ι γ) * (e * v) := by
    linear_combination (-(e * q)) * hv + (e * v) * hqh + (q * H * v - q * v) * hee
  -- `e C ⊆ Q e + γ (e C)`
  have hspan : ∀ w : AdjoinRoot g, ∃ c : Q, ∃ z : AdjoinRoot g,
      e * w = ι c * e + ι γ * (e * z) := by
    intro w
    induction w using AdjoinRoot.induction_on with
    | ih p =>
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a, 0, by rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]; ring⟩
    | add p p' ihp ihp' =>
      obtain ⟨c, z, hcz⟩ := ihp
      obtain ⟨c', z', hcz'⟩ := ihp'
      exact ⟨c + c', z + z', by rw [map_add, mul_add, hcz, hcz', map_add]; ring⟩
    | monomial n a ih =>
      obtain ⟨c, z, hW⟩ := ih
      refine ⟨c * y, z * θ - ι c * v, ?_⟩
      have : AdjoinRoot.mk g (C a * X ^ (n + 1)) = AdjoinRoot.mk g (C a * X ^ n) * θ := by
        rw [pow_succ, ← mul_assoc, map_mul (AdjoinRoot.mk g), AdjoinRoot.mk_X]
      rw [this, show ι (c * y) = ι c * ι y from map_mul ι c y]
      simp only [q] at heq
      linear_combination θ * hW + ι c * heq
  have hfg : (LinearMap.range (LinearMap.mulLeft Q e)).FG := by
    have := (AdjoinRoot.powerBasis' hg).finite
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  have hJ : Ideal.span {γ} ≤ (⊥ : Ideal Q).jacobson :=
    (Ideal.span_singleton_le_iff_mem _).mpr (mem_jacobson hQ hγ)
  have hle : LinearMap.range (LinearMap.mulLeft Q e) ≤ Submodule.span Q {e} := by
    refine Submodule.le_of_le_smul_of_le_jacobson hfg (Ideal.jacobson_bot (R := Q) ▸ hJ) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨c, z, hcz⟩ := hspan w
    rw [LinearMap.mulLeft_apply, hcz]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, Algebra.smul_def c e⟩) ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self γ) ⟨z, rfl⟩
  have hmem : ∀ w : AdjoinRoot g, ∃ c : Q, e * w = ι c * e := by
    intro w
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle ⟨w, rfl⟩)
    rw [LinearMap.mulLeft_apply] at hc
    exact ⟨c, by rw [← hc, Algebra.smul_def]⟩
  obtain ⟨u, hu⟩ := hmem θ
  -- `ann_Q e = 0`
  have hann : ∀ a : Q, ι a * e = 0 → a = 0 := by
    intro a ha
    obtain ⟨r, hr⟩ := hU.exists_right_inv
    have h1e : (1 - e) * q * r = 1 - e := by
      linear_combination (1 - e) * hr - (q * r - r) * hee
    have hkey : ι a * H = ι γ * (ι a * (-(r * (1 - e)))) := by
      linear_combination H * ha - ι a * H * h1e + ι a * r * (1 - e) * hqh
    have hcoH : co hg (g.natDegree - 1) H = 1 := by
      rw [show H = AdjoinRoot.mk g h from AdjoinRoot.aeval_eq h, co_mk_of_degree_lt hg (by
        rw [degree_eq_natDegree hh.ne_zero, hgdeg]; exact_mod_cast Nat.lt_succ_self _),
        show g.natDegree - 1 = h.natDegree by omega, hh.coeff_natDegree]
    have := congrArg (co hg (g.natDegree - 1)) hkey
    rw [co_smul_left, ← mul_assoc, ← map_mul, co_smul_left, hcoH, mul_one] at this
    set t := co hg (g.natDegree - 1) (-(r * (1 - e)))
    have hunit : IsUnit (1 + -(γ * t)) :=
      isUnit_add hQ isUnit_one (isEssential_ann_neg (isEssential_ann_mul hγ t))
    have : a * (1 + -(γ * t)) = 0 := by linear_combination this
    exact (hunit.mul_left_eq_zero).mp this
  have hθe : θ * e = ι u * e := by rw [mul_comm, hu]
  have hev : ∀ p : Q[X], aeval θ p * e = ι (p.eval u) * e := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp [ι]
    | add p p' ihp ihp' => rw [map_add, add_mul, ihp, ihp', eval_add, map_add, add_mul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_assoc, hθe, mul_left_comm, ih]
      simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
      ring
  obtain ⟨c', hc'⟩ := hmem v
  refine ⟨u, -c', hann _ (by rw [← hev g, hθ, zero_mul]), sub_eq_zero.mp ?_⟩
  have h0 : ι (u - y - γ * -c') * e = 0 := by
    simp only [map_sub, map_mul, map_neg]
    simp only [q] at heq
    linear_combination -hu + heq - ι γ * hc'
  exact hann _ h0

end Hensel

end CommFPFHensel

namespace CommFPFHensel

open Polynomial CommFPFQuotientInjective

section FPF

variable {R : Type u} [CommRing R]

local notation "Qc" => FractionRing R

/-- The classical quotient ring is classical: its regular elements are units. -/
theorem isUnit_of_regular_fractionRing {x : Qc} (hx : ∀ y : Qc, y * x = 0 → y = 0) :
    IsUnit x := by
  obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hd : IsUnit (algebraMap R Qc d) := IsLocalization.map_units Qc d
  have hr : r ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff_right]
    intro t ht
    apply IsFractionRing.injective R Qc
    rw [map_zero]
    apply hx
    have : algebraMap R Qc t * x * algebraMap R Qc d = 0 := by
      rw [mul_assoc, hrd, ← map_mul, ht, map_zero]
    exact (hd.mul_left_eq_zero).mp this
  have hu : IsUnit (x * algebraMap R Qc d) := by
    rw [hrd]; exact IsLocalization.map_units Qc (⟨r, hr⟩ : nonZeroDivisors R)
  exact isUnit_of_mul_isUnit_left hu

/-- **The classical quotient ring of a commutative FPF ring is FPF.**  A f.g. faithful
`Q`-module `N` contains the f.g. faithful `R`-module `N₀` spanned by `Q`-generators, every element
of `N` has a regular multiple in `N₀`, and functionals `N₀ → R` extend to `N → Q`. -/
theorem P_79_left_fractionRing (h79 : P_79.left R) : P_79.left Qc := by
  intro N _ _ hfin hfa
  let ι := algebraMap R Qc
  let : Module R N := Module.compHom N ι
  have hsm : ∀ (r : R) (m : N), r • m = ι r • m := fun _ _ => rfl
  have : IsScalarTower R Qc N := ⟨fun r q m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N₀ : Submodule R N := Submodule.span R (s : Set N)
  have hall : ∀ m : N, m ∈ Submodule.span Qc (s : Set N) := fun m => hs ▸ Submodule.mem_top
  have hden : ∀ m : N, ∃ c : R, c ∈ nonZeroDivisors R ∧ c • m ∈ N₀ := by
    intro m
    induction hall m using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_mem _, by rw [one_smul]; exact Submodule.subset_span hx⟩
    | zero => exact ⟨1, one_mem _, by rw [smul_zero]; exact N₀.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨c', hc', hcy⟩ := hy
      refine ⟨c * c', mul_mem hc hc', ?_⟩
      rw [smul_add]
      refine N₀.add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact N₀.smul_mem _ hcx
      · rw [mul_smul]; exact N₀.smul_mem _ hcy
    | smul a x _ hx =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) a
      refine ⟨d * c, mul_mem d.property hc, ?_⟩
      have : ((d : R) * c) • (a • x) = r • (c • x) := by
        rw [hsm, hsm, hsm, smul_smul, smul_smul, map_mul]
        congr 1
        rw [← hrd]; ring
      rw [this]; exact N₀.smul_mem r hcx
  have hfin0 : Module.Finite R N₀ := Module.Finite.span_of_finite R s.finite_toSet
  have hfa0 : FaithfulSMul R N₀ := by
    refine ⟨fun {r₁ r₂} h => IsFractionRing.injective R Qc (hfa.eq_of_smul_eq_smul fun m => ?_)⟩
    induction hall m using Submodule.span_induction with
    | mem x hx =>
      have := congrArg Subtype.val (h ⟨x, Submodule.subset_span hx⟩)
      simpa [hsm] using this
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
    | smul a x _ hx => rw [smul_comm, hx, smul_comm]
  obtain ⟨n, F₀, hF₀⟩ := h79 N₀ hfin0 hfa0
  choose c hc hcm using hden
  have hU : ∀ d ∈ nonZeroDivisors R, IsUnit (ι d) := fun d hd =>
    IsLocalization.map_units Qc (⟨d, hd⟩ : nonZeroDivisors R)
  -- extension of a functional `φ₀ : N₀ → R` to `N → Q`
  have hext : ∀ φ₀ : N₀ →ₗ[R] R, ∃ φ : N →ₗ[Qc] Qc, ∀ x : N₀, φ x = ι (φ₀ x) := by
    intro φ₀
    let f : N → Qc := fun m => IsLocalization.mk' Qc (φ₀ ⟨c m • m, hcm m⟩)
      (⟨c m, hc m⟩ : nonZeroDivisors R)
    have key : ∀ (m : N) (d : R) (hd : d • m ∈ N₀), ι d * f m = ι (φ₀ ⟨d • m, hd⟩) := by
      intro m d hd
      apply (hU _ (hc m)).mul_left_cancel
      have hspec := IsLocalization.mk'_spec Qc (φ₀ ⟨c m • m, hcm m⟩)
        (⟨c m, hc m⟩ : nonZeroDivisors R)
      have h1 : d • (⟨c m • m, hcm m⟩ : N₀) = c m • (⟨d • m, hd⟩ : N₀) :=
        Subtype.ext (by simp only [SetLike.val_smul, smul_smul, mul_comm])
      have h2 := congrArg (fun z => ι (φ₀ z)) h1
      simp only [map_smul, smul_eq_mul, map_mul] at h2
      calc ι (c m) * (ι d * f m) = ι d * (f m * ι (c m)) := by ring
        _ = ι (c m) * ι (φ₀ ⟨d • m, hd⟩) := by rw [hspec, h2]
    have hcancel : ∀ (d : R), d ∈ nonZeroDivisors R → ∀ z z' : Qc, ι d * z = ι d * z' → z = z' :=
      fun d hd z z' h => (hU d hd).mul_left_cancel h
    refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun x => ?_⟩
    · intro m m'
      have hd := mul_mem (hc m) (hc m')
      apply hcancel _ hd
      have hm : (c m * c m') • m ∈ N₀ := by
        rw [mul_comm, mul_smul]; exact N₀.smul_mem _ (hcm m)
      have hm' : (c m * c m') • m' ∈ N₀ := by
        rw [mul_smul]; exact N₀.smul_mem _ (hcm m')
      have hmm : (c m * c m') • (m + m') ∈ N₀ := by rw [smul_add]; exact N₀.add_mem hm hm'
      rw [key _ _ hmm, mul_add, key _ _ hm, key _ _ hm', ← map_add, ← map_add]
      congr 2
      exact Subtype.ext (by simp [smul_add])
    · intro a m
      obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) a
      have hD := mul_mem d.property (hc m)
      apply hcancel _ hD
      have hDm : ((d : R) * c m) • (a • m) = r • (c m • m) := by
        rw [hsm, hsm, hsm, smul_smul, smul_smul, map_mul]
        congr 1
        rw [← hrd]; ring
      have hmem : ((d : R) * c m) • (a • m) ∈ N₀ := hDm ▸ N₀.smul_mem r (hcm m)
      have hm2 : ((d : R) * c m) • m ∈ N₀ := by
        rw [mul_smul]; exact N₀.smul_mem _ (hcm m)
      rw [key _ _ hmem, RingHom.id_apply, smul_eq_mul]
      have e1 : (⟨((d : R) * c m) • (a • m), hmem⟩ : N₀) = r • ⟨c m • m, hcm m⟩ :=
        Subtype.ext (by simp [hDm])
      rw [e1, map_smul, smul_eq_mul, map_mul]
      have := key m (c m) (hcm m)
      have hspec := IsLocalization.mk'_spec Qc (φ₀ ⟨c m • m, hcm m⟩)
        (⟨c m, hc m⟩ : nonZeroDivisors R)
      simp only [f] at *
      rw [← hspec, ← hrd, map_mul]
      ring
    · have h1 : (1 : R) • (x : N) ∈ N₀ := by rw [one_smul]; exact x.property
      have := key x 1 h1
      rw [map_one, one_mul] at this
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [this]
      congr 2
      exact Subtype.ext (one_smul _ _)
  choose φ hφ using fun i : Fin n => hext (F₀ ∘ₗ LinearMap.single R (fun _ => N₀) i)
  refine ⟨n, ∑ i, φ i ∘ₗ LinearMap.proj i, fun q => ?_⟩
  obtain ⟨v, hv⟩ := hF₀ 1
  refine ⟨q • fun i => (v i : N), ?_⟩
  rw [map_smul, smul_eq_mul]
  convert mul_one q
  rw [LinearMap.sum_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
  simp only [hφ]
  rw [← map_sum]
  have : ∑ i, (F₀ ∘ₗ LinearMap.single R (fun _ => N₀) i) (v i) = F₀ v := by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single]
    rw [← map_sum, Finset.univ_sum_single]
  rw [this, hv, map_one]

/-- **Faith–Pillay 2.14 (elementwise).**  In a commutative FPF ring `R`, every element of the
classical quotient ring integral over `R` lies in `R`.  `M = R[q]` is a f.g. faithful
`R`-submodule of `Q`; every functional `M → R` is multiplication by its value at `1`, so the FPF
test `1 = Σ fᵢ(vᵢ)` gives `q = Σ fᵢ(q vᵢ) ∈ R`. -/
theorem mem_range_of_isIntegral (h79 : P_79.left R) {q : Qc} (hq : IsIntegral R q) :
    ∃ r : R, algebraMap R Qc r = q := by
  let ι := algebraMap R Qc
  let A := Algebra.adjoin R {q}
  let M := Subalgebra.toSubmodule A
  have hfin : Module.Finite R M := Module.Finite.iff_fg.mpr hq.fg_adjoin_singleton
  have hfa : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} h => IsFractionRing.injective R Qc ?_⟩
    have := congrArg Subtype.val (h ⟨1, A.one_mem⟩)
    simpa [Algebra.smul_def] using this
  obtain ⟨n, F, hF⟩ := h79 M hfin hfa
  obtain ⟨v, hv⟩ := hF 1
  let one : M := ⟨1, A.one_mem⟩
  have key : ∀ i (m : M), ι (F (Pi.single i m)) = (m : Qc) * ι (F (Pi.single i one)) := by
    intro i m
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) (m : Qc)
    have hdm : (d : R) • m = r • one :=
      Subtype.ext (by simp [one, Algebra.smul_def, ← hrd, mul_comm])
    have h1 : (d : R) * F (Pi.single i m) = r * F (Pi.single i one) := by
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, hdm, Pi.single_smul, map_smul,
        smul_eq_mul]
    apply (IsLocalization.map_units Qc d).mul_left_cancel
    rw [← map_mul, h1, map_mul, ← hrd]
    ring
  have hqA : q ∈ A := Algebra.self_mem_adjoin_singleton R q
  let w : Fin n → M := fun i => ⟨q * v i, A.mul_mem hqA (v i).property⟩
  refine ⟨F w, ?_⟩
  have hsum : ∀ u : Fin n → M, ι (F u) = ∑ i, (u i : Qc) * ι (F (Pi.single i one)) := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => key i (u i)
  have h1 := hsum v
  rw [hv, map_one] at h1
  rw [hsum w, ← mul_one q, h1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring

/-- The classical quotient ring of a commutative FPF ring is self-injective (Faith–Pillay 2.21). -/
theorem injective_fractionRing (h79 : P_79.left R) : Module.Injective Qc Qc :=
  injective_of_classical_of_P_79 (fun _ hx => isUnit_of_regular_fractionRing hx)
    (P_79_left_fractionRing h79)

/-- The Hensel step: if `a y = b`, `w = 1 - x y` kills `a` and is singular in `Q`, then
`b = a u` for a unit `u` of `R`. -/
theorem exists_unit_of_singular (h79 : P_79.left R) {a b x y : R} (hy : a * y = b)
    (hwa : (1 - x * y) * a = 0)
    (hZ : IsEssential (ann (A := Qc) (algebraMap R Qc (1 - x * y)))) :
    ∃ u : R, IsUnit u ∧ a * u = b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  let ι := algebraMap R Qc
  have hι : Function.Injective ι := IsFractionRing.injective R Qc
  have hQ := injective_fractionRing h79
  set w := 1 - x * y with hw
  -- `y` is a unit of `Q`
  have hyU : IsUnit (ι y) := by
    have : IsUnit (1 + -ι w) := isUnit_add hQ isUnit_one (isEssential_ann_neg hZ)
    have h2 : 1 + -ι w = ι x * ι y := by rw [hw, map_sub, map_one, map_mul]; ring
    rw [h2] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨yi, hyi⟩ := hyU.exists_right_inv
  -- the idempotent `e₀` adjusting the quadratic factor
  obtain ⟨e, hee, heZ, heU⟩ := exists_decomp hQ (ι (y ^ 2 + x))
  obtain ⟨e₀, rfl⟩ := mem_range_of_isIntegral h79 (q := e)
    ⟨(X - C 1) * X, (monic_X_sub_C 1).mul monic_X, by
      simp [eval₂_mul]; linear_combination hee⟩
  let hR' : R[X] := X ^ 2 + (C e₀ * X + C x)
  have hRmon : hR'.Monic := (monic_X_pow 2).add_of_left (by
    refine (degree_linear_le).trans_lt ?_
    rw [degree_X_pow]; exact_mod_cast (by norm_num : 1 < 2))
  let h : Qc[X] := hR'.map ι
  have hmon : h.Monic := hRmon.map ι
  have hheval : h.eval (ι y) = ι y ^ 2 + ι e₀ * ι y + ι x := by
    simp [h, hR']; ring
  have hU2 : IsUnit ((1 - ι e₀) + ι e₀ * ι y) :=
    IsUnit.of_mul_eq_one ((1 - ι e₀) + ι e₀ * yi) (by
      have hee' : ι e₀ * ι e₀ = ι e₀ := hee
      linear_combination (ι e₀ * ι e₀) * hyi + (2 - yi - ι y) * hee')
  have hhy : IsUnit (h.eval (ι y)) := by
    have := isUnit_add hQ (heU.mul hU2) heZ
    convert this using 1
    rw [hheval, map_add, map_pow]
    linear_combination (-(ι y ^ 2 + ι x) + (ι y ^ 2 + ι x) * ι y + 1 - ι y) * hee
  obtain ⟨u, c, hu, huy⟩ := exists_root hQ (isEssential_ann_neg hZ) hmon hhy
  -- `u` is integral over `R`, hence in `R`
  let gR : R[X] := (X - C y) * hR' + C (-w)
  have hgmon : gR.Monic := by
    have hm : ((X - C y) * hR').Monic := (monic_X_sub_C y).mul hRmon
    refine hm.add_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree hm.ne_zero, (monic_X_sub_C y).natDegree_mul hRmon]
    exact_mod_cast Nat.pos_of_ne_zero (by simp)
  have hueval : (u - ι y) * (u ^ 2 + ι e₀ * u + ι x) - ι w = 0 := by
    have := hu
    simp only [h, hR', eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_map, eval₂_add,
      eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C] at this
    linear_combination this
  obtain ⟨u₀, rfl⟩ := mem_range_of_isIntegral h79 (q := u) ⟨gR, hgmon, by
    simp only [gR, hR', eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_X_pow, eval₂_neg, map_neg]
    linear_combination hueval⟩
  refine ⟨u₀, IsUnit.of_mul_eq_one (u₀ ^ 2 + (e₀ - y) * u₀ + (x - e₀ * y)) (hι ?_), hι ?_⟩
  · rw [map_one, map_mul]
    simp only [map_add, map_mul, map_pow, map_sub]
    rw [hw, map_sub, map_one, map_mul] at hueval
    linear_combination hueval
  · rw [← hy, map_mul, map_mul]
    have hwa' : ι w * ι a = 0 := by rw [← map_mul, hwa, map_zero]
    rw [sub_eq_iff_eq_add] at huy
    rw [huy]
    linear_combination (-c) * hwa'

/-- **Commutative FPF rings are UGP** (left form; sides agree for commutative rings).
Given `R a = R b`, write `b = a y`, `a = b x`, `w = 1 - x y` (so `w a = 0`).  An idempotent of
`Q = Q_cl(R)` (it lies in `R` by integrality) makes `w` singular in `Q`; then
`exists_unit_of_singular` applies. -/
theorem P_157_left_of_P_79_left (h79 : P_79.left R) : P_157.left R := by
  intro a b hab
  have hb : b ∈ {z : R | ∃ r : R, z = r * a} := hab ▸ ⟨1, (one_mul b).symm⟩
  have ha : a ∈ {z : R | ∃ r : R, z = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  obtain ⟨y, hy⟩ := hb
  obtain ⟨x, hx⟩ := ha
  let ι := algebraMap R Qc
  have hι : Function.Injective ι := IsFractionRing.injective R Qc
  have hQ := injective_fractionRing h79
  have hwa : (1 - x * y) * a = 0 := by linear_combination hx + x * hy
  obtain ⟨f, hff, hfZ, hfU⟩ := exists_decomp hQ (ι (1 - x * y))
  obtain ⟨f₀, rfl⟩ := mem_range_of_isIntegral h79 (q := f)
    ⟨(X - C 1) * X, (monic_X_sub_C 1).mul monic_X, by
      simp [eval₂_mul]; linear_combination hff⟩
  have hff' : ι f₀ * ι f₀ = ι f₀ := hff
  have hf₀ : f₀ * f₀ = f₀ := hι (by rw [map_mul, hff'])
  have h1a : (1 - f₀) * a = 0 := by
    apply hι
    have hwa' : ι (1 - x * y) * ι a = 0 := by rw [← map_mul, hwa, map_zero]
    have : ((1 - ι f₀) * ι (1 - x * y) + ι f₀) * ((1 - ι f₀) * ι a) = 0 := by
      linear_combination (1 - ι f₀) ^ 2 * hwa' - ι a * hff'
    rw [map_zero, map_mul, map_sub, map_one]
    exact (hfU.mul_right_eq_zero).mp this
  have hy' : a * (f₀ * y + (1 - f₀)) = b := by linear_combination (1 - y) * h1a - hy
  have hw' : 1 - (f₀ * x + (1 - f₀)) * (f₀ * y + (1 - f₀)) = f₀ * (1 - x * y) := by
    linear_combination (x + y - x * y - 1) * hf₀
  obtain ⟨u, hu, hau⟩ := exists_unit_of_singular h79 hy'
    (by rw [hw']; linear_combination f₀ * hwa) (by rw [hw', map_mul]; exact hfZ)
  refine ⟨↑hu.unit⁻¹, (hu.unit⁻¹).isUnit, ?_⟩
  rw [← hau, mul_comm a, ← mul_assoc, hu.val_inv_mul, one_mul]

end FPF

end CommFPFHensel

end DartLean
