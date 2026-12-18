module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.Injectivity.OrthogonalShift
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

/-! # An injective module with no maximal submodule

Let `Q` be a von Neumann regular, left self-injective ring with elements `x i`, `y i` (`i : ℕ`)
satisfying `x i * y j = δᵢⱼ`.  Then **an injective right `Q`-module containing `Q` has no maximal
submodule** (`not_isCoatom_of_injective`), so `Q` is not a right max ring
(`not_P_148_right_of_biorthogonal`).  Right `Q`-modules are modules over `Qᵐᵒᵖ`.

## Proof

* `rowSum x` is the graph of the partial right linear map `r ↦ ∑ᵢ x i * r` on `Q`: the pairs
  `(r, s)` such that `z * s = ∑_{i < n} z * x i * r` for all large `n`, for every `z` in an essential
  left ideal.  Since `Q` is left nonsingular, `s` is determined by `r`.
* Let `Q g` be an essential closure of `H = ⨁ Q (x i)`.  For every `q` with `q * g = q` there is
  `(r, s) ∈ rowSum x` with `s - q * r = 1` (`exists_mem_rowSum_sub_eq_one`).  Indeed
  `D = {z | z * q ∈ H}` is essential and is the union of an increasing sequence of principal left
  ideals `Q (p j)`.  Left self-injectivity gives `r₀` with `x i * r₀ = p i - p (i - 1)`, so that
  `(r₀, 1) ∈ rowSum x`, and right multiplication by `q * r₀` lowers the filtration of `D`.  Hence
  `1 - q * r₀` acts injectively on `D`, so it has a right inverse `W`; take `(r₀ * W, W)`.
* Let `E ⊇ Q` be an injective right module and `v ∈ E` with `v r = s` for all `(r, s) ∈ rowSum x`.
  If `f : E → S` is linear with `S` simple and `t = f 1 ≠ 0`, then `f v = t q'` for some `q'`; the
  previous step for `q = q' * g` gives `t = t (s - q r) = f (v (g r)) - t (q' g r) = 0`.  So every
  such `f` kills `1`, and by injectivity of `E` it kills `E`.
-/

namespace DartLean

universe u

namespace InjectiveNoMaximal

open MulOpposite

variable {Q : Type u} [Ring Q]

/-- In a left nonsingular ring an element killed by an essential left ideal is zero. -/
theorem eq_zero_of_isEssential (hns : IsLeftNonsingular Q) {D : Ideal Q}
    (hD : IsEssential D) {s : Q} (h : ∀ z ∈ D, z * s = 0) : s = 0 :=
  hns s (IsEssential.mono (fun z hz => mem_leftAnnihilator_singleton.mpr (h z hz)) hD)

/-- The graph of the partial right linear map `r ↦ ∑ᵢ x i * r`: pairs `(r, s)` such that on an
essential left ideal the partial sums of `∑ᵢ z * x i * r` are eventually equal to `z * s`. -/
def rowSum (x : ℕ → Q) : Submodule Qᵐᵒᵖ (Q × Q) where
  carrier := {p | ∃ D : Ideal Q, IsEssential D ∧
    ∀ z ∈ D, ∃ N, ∀ n ≥ N, z * p.2 = z * (∑ i ∈ Finset.range n, x i) * p.1}
  zero_mem' := ⟨⊤, fun K hK => by rwa [top_inf_eq], fun z _ => ⟨0, fun n _ => by simp⟩⟩
  add_mem' := by
    rintro a b ⟨D, hD, ha⟩ ⟨D', hD', hb⟩
    refine ⟨D ⊓ D', fun K hK => ?_, fun z hz => ?_⟩
    · rw [inf_assoc]
      exact hD _ (hD' K hK)
    · obtain ⟨N, hN⟩ := ha z hz.1
      obtain ⟨N', hN'⟩ := hb z hz.2
      refine ⟨max N N', fun n hn => ?_⟩
      rw [Prod.snd_add, Prod.fst_add, mul_add, mul_add, hN n (le_of_max_le_left hn),
        hN' n (le_of_max_le_right hn)]
  smul_mem' := by
    rintro c a ⟨D, hD, ha⟩
    refine ⟨D, hD, fun z hz => ?_⟩
    obtain ⟨N, hN⟩ := ha z hz
    refine ⟨N, fun n hn => ?_⟩
    change z * (a.2 * c.unop) = z * (∑ i ∈ Finset.range n, x i) * (a.1 * c.unop)
    rw [← mul_assoc, hN n hn, mul_assoc _ a.1]

theorem mem_rowSum {x : ℕ → Q} {p : Q × Q} : p ∈ rowSum x ↔ ∃ D : Ideal Q, IsEssential D ∧
    ∀ z ∈ D, ∃ N, ∀ n ≥ N, z * p.2 = z * (∑ i ∈ Finset.range n, x i) * p.1 := Iff.rfl

/-- `rowSum x` is single-valued. -/
theorem snd_eq_zero_of_mem_rowSum (hns : IsLeftNonsingular Q) {x : ℕ → Q} {p : Q × Q}
    (hp : p ∈ rowSum x) (h0 : p.1 = 0) : p.2 = 0 := by
  obtain ⟨D, hD, h⟩ := hp
  refine eq_zero_of_isEssential hns hD fun z hz => ?_
  obtain ⟨N, hN⟩ := h z hz
  rw [hN N le_rfl, h0, mul_zero]

/-- **Key claim.**  If `Q g` is an essential closure of `⨁ Q (x i)`, no `q ∈ Q g` imitates the
formal column `∑ x i`: some `(r, s)` in its graph has `s - q * r = 1`. -/
theorem exists_mem_rowSum_sub_eq_one (hreg : IsVonNeumannRegular Q)
    (hinj : Module.Injective Q Q) {x y : ℕ → Q}
    (hxy : ∀ i j, x i * y j = if i = j then 1 else 0) {g : Q}
    (hess : IsEssentialIn (Ideal.span (Set.range x)) (Ideal.span {g})) {q : Q}
    (hq : q * g = q) : ∃ p ∈ rowSum x, p.2 - q * p.1 = 1 := by
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  -- the partial diagonal idempotents
  set h : ℕ → Q := fun n => ∑ k ∈ Finset.range n, y k * x k with hh
  have hxh : ∀ i n, i < n → x i * h n = x i := fun i n hin => by
    simp only [hh, Finset.mul_sum, ← mul_assoc, hxy, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hin)]
  have hhh : ∀ j k, j ≤ k → h j * (1 - h k) = 0 := fun j k hjk => by
    change (∑ i ∈ Finset.range j, y i * x i) * (1 - h k) = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_assoc, mul_sub, mul_one, hxh i k ((Finset.mem_range.mp hi).trans_le hjk), sub_self,
      mul_zero]
  -- the filtration `U j = {z | z * a j = 0} = {z | z * q ∈ ⨁_{k < j} Q (x k)}`
  let a : ℕ → Q := fun j => q * (1 - h j)
  have hU : ∀ {z j}, z * a j = 0 → z * q = z * q * h j := fun {z j} hz => by
    have hz' : z * (q * (1 - h j)) = 0 := hz
    rwa [← mul_assoc, mul_sub, mul_one, sub_eq_zero] at hz'
  have hmono : ∀ {z j k}, j ≤ k → z * a j = 0 → z * a k = 0 := fun {z j k} hjk hz => by
    change z * (q * (1 - h k)) = 0
    rw [← mul_assoc, hU hz, mul_assoc, hhh j k hjk, mul_zero]
  choose t ht using fun j => hreg (a j)
  let p : ℕ → Q := fun j => 1 - a j * t j
  have hpa : ∀ j, p j * a j = 0 := fun j => by
    change (1 - a j * t j) * a j = 0
    rw [sub_mul, one_mul, ← ht j, sub_self]
  have hzp : ∀ {z j}, z * a j = 0 → z * p j = z := fun {z j} hz => by
    change z * (1 - a j * t j) = z
    rw [mul_sub, mul_one, ← mul_assoc, hz, zero_mul, sub_zero]
  -- the successive differences of the `p j`
  let e : ℕ → Q := fun i => p i - if i = 0 then 0 else p (i - 1)
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), e i = p n := fun n => by
    induction n with
    | zero => simp [e]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [e]
  have hea : ∀ {k j}, k ≤ j → e k * a j = 0 := fun {k j} hkj => by
    refine hmono hkj ?_
    change (p k - if k = 0 then 0 else p (k - 1)) * a k = 0
    split_ifs with hk
    · rw [sub_zero, hpa]
    · rw [sub_mul, hpa, hmono (Nat.sub_le k 1) (hpa (k - 1)), sub_zero]
  -- `r` with `x i * r = e i`
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, x i * r = e i := by
    obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal (Module.Baer.of_injective hinj)
      (h := fun i => y i * x i) (c := fun i => y i * e i)
      (fun i j hij => by
        rw [mul_assoc, ← mul_assoc (x i), hxy, ite_eq_right hij, zero_mul, mul_zero])
      (fun i => by rw [mul_assoc, ← mul_assoc (x i), hxy, ite_eq_left rfl, one_mul])
    refine ⟨m, fun i => ?_⟩
    have := congrArg (x i * ·) (hm i)
    simpa only [← mul_assoc, hxy, ite_true, one_mul] using this
  -- `D = {z | z * q ∈ H}` is essential and is the union of the `U j`
  let D : Ideal Q := Submodule.comap (LinearMap.toSpanSingleton Q Q q)
    (Ideal.span (Set.range x))
  have hmemD : ∀ {z}, z ∈ D ↔ z * q ∈ Ideal.span (Set.range x) := Iff.rfl
  have hDess : IsEssential D := by
    refine isEssential_of_forall_exists_smul fun z hz => ?_
    by_cases hzq : z * q = 0
    · exact ⟨1, by rwa [one_smul], by rw [one_smul, hmemD, hzq]; exact zero_mem _⟩
    · have hle : Ideal.span {z * q} ≤ Ideal.span {g} := by
        rw [Ideal.span_singleton_le_iff_mem, ← hq, ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp
        (hess.2 _ hle (by rwa [Ne, Ideal.span_singleton_eq_bot]))
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw.2
      refine ⟨c, fun h0 => hw0 ?_, ?_⟩
      · rw [← mul_assoc, ← smul_eq_mul c z, h0, zero_mul]
      · rw [hmemD, smul_eq_mul, mul_assoc]
        exact hw.1
  have hDU : ∀ z ∈ D, ∃ j, z * a j = 0 := fun z hz => by
    have key : ∀ w ∈ Ideal.span (Set.range x), ∃ j, ∀ k ≥ j, w * h k = w := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact ⟨i + 1, fun k hk => hxh i k hk⟩
      | zero => exact ⟨0, fun k _ => zero_mul _⟩
      | add v w _ _ hv hw =>
        obtain ⟨j, hj⟩ := hv
        obtain ⟨j', hj'⟩ := hw
        exact ⟨max j j', fun k hk => by
          rw [add_mul, hj k (le_of_max_le_left hk), hj' k (le_of_max_le_right hk)]⟩
      | smul c w _ hw =>
        obtain ⟨j, hj⟩ := hw
        exact ⟨j, fun k hk => by rw [smul_eq_mul, mul_assoc, hj k hk]⟩
    obtain ⟨j, hj⟩ := key _ (hmemD.mp hz)
    refine ⟨j, ?_⟩
    change z * (q * (1 - h j)) = 0
    rw [← mul_assoc, mul_sub, mul_one, hj j le_rfl, sub_self]
  have hr1 : ((r, 1) : Q × Q) ∈ rowSum x := by
    refine ⟨D, hDess, fun z hz => ?_⟩
    obtain ⟨j, hj⟩ := hDU z hz
    refine ⟨j + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only
    rw [mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun i _ => hr i, hsum, mul_one,
      hzp (hmono (by omega) hj)]
  -- right multiplication by `q * r` lowers the filtration, so it has no nonzero fixed point in `D`
  have hzqr : ∀ z j, z * a j = 0 → z * (q * r) = ∑ k ∈ Finset.range j, z * q * y k * e k :=
    fun z j hz => by
      rw [← mul_assoc, show z * q * r = z * q * h j * r by rw [← hU hz], hh]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hr k]
      simp only [mul_assoc]
  have hfix : ∀ j z, z * a j = 0 → z * (q * r) = z → z = 0 := by
    intro j
    induction j with
    | zero => intro z hz hzr; rw [← hzr, hzqr z 0 hz, Finset.sum_range_zero]
    | succ j ih =>
      intro z hz hzr
      refine ih z ?_ hzr
      rw [← hzr, hzqr z _ hz, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [mul_assoc, hea (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_zero]
  -- a right inverse of `1 - q * r`
  let φ : D →ₗ[Q] Q := (LinearMap.toSpanSingleton Q Q (1 - q * r)).comp D.subtype
  have hφ : ∀ z : D, φ z = z.val * (1 - q * r) := fun _ => rfl
  have hφinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun z hz => by
    obtain ⟨j, hj⟩ := hDU z.val z.property
    rw [hφ, mul_sub, mul_one, sub_eq_zero] at hz
    exact Subtype.ext (hfix j z.val hj hz.symm)
  obtain ⟨ψ, hψ⟩ := hinj.out φ hφinj D.subtype
  have hψ1 : ∀ z, ψ z = z * ψ 1 := fun z => by
    conv_lhs => rw [← mul_one z, ← smul_eq_mul, map_smul, smul_eq_mul]
  have hW : (1 - q * r) * ψ 1 = 1 := sub_eq_zero.mp <|
    eq_zero_of_isEssential hns hDess fun z hz => by
      have := hψ ⟨z, hz⟩
      rw [hψ1, hφ] at this
      rw [mul_sub, mul_one, ← mul_assoc, this]
      exact sub_self z
  refine ⟨op (ψ 1) • ((r, 1) : Q × Q), (rowSum x).smul_mem _ hr1, ?_⟩
  change 1 * ψ 1 - q * (r * ψ 1) = 1
  rw [← mul_assoc, ← sub_mul, hW]

/-- **Every injective right module containing `Q` has no maximal submodule**, for `Q` regular and
left self-injective with `x i * y j = δᵢⱼ` (`i, j : ℕ`). -/
theorem not_isCoatom_of_injective (hreg : IsVonNeumannRegular Q)
    (hinj : Module.Injective Q Q) {x y : ℕ → Q}
    (hxy : ∀ i j, x i * y j = if i = j then 1 else 0) {E : Type u} [AddCommGroup E]
    [Module Qᵐᵒᵖ E] (hE : Module.Injective Qᵐᵒᵖ E) {ι : Q →ₗ[Qᵐᵒᵖ] E}
    (hι : Function.Injective ι) (N : Submodule Qᵐᵒᵖ E) : ¬ IsCoatom N := by
  intro hN
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have : IsSimpleModule Qᵐᵒᵖ (E ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨g, hg, hess⟩ := exists_idem_isEssentialIn (isCSRing_of_injective hinj)
    (Ideal.span (Set.range x))
  have hxg : ∀ i, x i * g = x i := fun i =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hess.le (Ideal.subset_span ⟨i, rfl⟩))
  -- `v = ψ 1` satisfies `v r = s` for `(r, s) ∈ rowSum x`
  obtain ⟨ψ, hψ⟩ := hE.out ((LinearMap.fst Qᵐᵒᵖ Q Q).comp (rowSum x).subtype)
    ((injective_iff_map_eq_zero _).mpr fun p hp =>
      Subtype.ext (Prod.ext hp (snd_eq_zero_of_mem_rowSum hns p.property hp)))
    (ι.comp ((LinearMap.snd Qᵐᵒᵖ Q Q).comp (rowSum x).subtype))
  have hlin : ∀ (θ : Q →ₗ[Qᵐᵒᵖ] E) (r : Q), θ r = op r • θ 1 := fun θ r => by
    rw [← map_smul, op_smul_eq_mul, one_mul]
  -- every map to the simple module kills `1`
  have hone : ∀ f : E →ₗ[Qᵐᵒᵖ] E ⧸ N, f (ι 1) = 0 := fun f => by
    by_contra ht
    obtain ⟨c, hc⟩ := IsSimpleModule.toSpanSingleton_surjective Qᵐᵒᵖ ht (f (ψ 1))
    rw [LinearMap.toSpanSingleton_apply] at hc
    obtain ⟨⟨r, s⟩, ⟨D, hD, hrs⟩, h1⟩ := exists_mem_rowSum_sub_eq_one hreg hinj hxy hess
      (q := c.unop * g) (by rw [mul_assoc, hg.eq])
    have hmem : ((g * r, s) : Q × Q) ∈ rowSum x := ⟨D, hD, fun z hz => (hrs z hz).imp
      fun M hM n hn => by
        rw [hM n hn]
        change _ = z * (∑ i ∈ Finset.range n, x i) * (g * r)
        rw [← mul_assoc _ g r, mul_assoc z _ g, Finset.sum_mul,
          Finset.sum_congr rfl fun i _ => hxg i]⟩
    have h2 : ψ (g * r) = ι s := hψ ⟨_, hmem⟩
    rw [hlin ψ, hlin ι s] at h2
    have h3 := congrArg f h2
    rw [map_smul, map_smul, ← hc, smul_smul] at h3
    apply ht
    have h4 : (op s - op (g * r) * c) • f (ι 1) = 0 := by rw [sub_smul, h3, sub_self]
    have h5 : op s - op (g * r) * c = 1 := by
      apply unop_injective
      simpa [mul_assoc] using h1
    rwa [h5, one_smul] at h4
  -- hence it kills everything
  refine hN.1 (eq_top_iff.mpr fun w _ => ?_)
  let θ : Q →ₗ[Qᵐᵒᵖ] E :=
    { toFun := fun a => op a • w
      map_add' := fun a b => by rw [op_add, add_smul]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_smul]
        rfl }
  obtain ⟨σ, hσ⟩ := hE.out ι hι θ
  have h0 := hone (N.mkQ.comp σ)
  rw [LinearMap.comp_apply, hσ, show θ 1 = w from one_smul _ w] at h0
  exact (Submodule.Quotient.mk_eq_zero N).mp h0

/-- A nonzero von Neumann regular, left self-injective ring with elements `x i * y j = δᵢⱼ`
(`i, j : ℕ`) is not a right max ring. -/
theorem not_P_148_right_of_biorthogonal [Nontrivial Q] (hreg : IsVonNeumannRegular Q)
    (hinj : Module.Injective Q Q) {x y : ℕ → Q}
    (hxy : ∀ i j, x i * y j = if i = j then 1 else 0) : ¬ P_148.right Q := by
  intro hmax
  obtain ⟨E, _, _, ι, hι, hE⟩ := exists_injective_embedding (R := Qᵐᵒᵖ) Q
  obtain ⟨N, hN⟩ := hmax E hι.nontrivial
  exact not_isCoatom_of_injective hreg hinj hxy hE hι N hN

end InjectiveNoMaximal

end DartLean
