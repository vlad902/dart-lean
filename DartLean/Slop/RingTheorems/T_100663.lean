module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.Modules.FinitelyCogenerated


@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100663` — right principally injective ∧ right finitely cogenerated ⟹ left Kasch

**Citation** (`T_100663/CITE.yaml`): W. K. Nicholson, M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Lemma 8.1 (right finitely cogenerated ∧ `S_r ⊆ S_l` ∧
`Z_r ⊆ J` ⟹ left Kasch), with `S_r ⊆ S_l` and `Z_r ⊆ J` from right P-injectivity
(N–Y Theorem 2.21 and Proposition 5.10).

**Proof** (self-contained).
1. Right fcog: the right socle is essential and a finite sum `g₁R + ⋯ + gₙR` of minimal right
   ideals (compactness of the finitely generated socle of `Rᵐᵒᵖ`).  If `x gᵢ = 0` for all `i`,
   then `r(x)` contains the essential right socle, so `x ∈ Z_r ⊆ J` (right P-injectivity).
2. Right P-injectivity (`l r(a) = R a`) makes each `R gᵢ` a *minimal left* ideal: for
   `t gᵢ ≠ 0`, `r(t gᵢ) = r(gᵢ)` because `gᵢ R` is minimal, so `gᵢ ∈ R t gᵢ`.  Hence `J gᵢ = 0`
   and `J = l{g₁, …, gₙ}`.
3. `R ⧸ J ↪ ⨁ R gᵢ`, `r̄ ↦ (r gᵢ)`, so `R ⧸ J` is a semisimple left module.  For a maximal left
   ideal `m`, write `1̄ = ā + r̄₀` along `R ⧸ J = m ⧸ J ⊕ C`; then `r₀ ∉ J` and `m r₀ ⊆ J`; some
   `a = r₀ gᵢ ≠ 0`, and `m a ⊆ J gᵢ = 0`: `R ⧸ m ≅ R a`.
-/

namespace PInjFcogKasch

open ContKasch

variable {R : Type u} [Ring R]

/-- **Steps 2–3**, native form.  `hE1` is right P-injectivity, the `g i` generate minimal right
ideals, and `l{g i} ⊆ J`. -/
theorem exists_ann {ι : Type*} (s : Finset ι) (g : ι → R)
    (hE1 : ∀ a b : R, (∀ t, a * t = 0 → b * t = 0) → ∃ c, b = c * a)
    (hmin : ∀ i ∈ s, g i ≠ 0 ∧ ∀ t, g i * t ≠ 0 → ∃ u, g i * t * u = g i)
    (hJ : ∀ x, (∀ i ∈ s, x * g i = 0) → x ∈ Ring.jacobson R)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0 := by
  classical
  -- Step 2: each `R gᵢ` is minimal.
  have hmin' : ∀ i ∈ s, IsMinElt (g i) := by
    intro i hi
    refine ⟨(hmin i hi).1, fun t ht => ?_⟩
    obtain ⟨c, hc⟩ := hE1 (t * g i) (g i) fun x hx => by
      by_contra hne
      obtain ⟨u, hu⟩ := (hmin i hi).2 x hne
      apply ht
      rw [← hu]; simp only [← mul_assoc]; rw [hx, zero_mul]
    exact ⟨c, hc.symm⟩
  set J := Ring.jacobson R with hJdef
  -- Step 3: `R ⧸ J` is semisimple.
  let ψ : R →ₗ[R] (∀ i : s, Ideal.span {g i}) := LinearMap.pi fun i =>
    (LinearMap.toSpanSingleton R R (g i)).codRestrict _ fun r =>
      Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  have hker : LinearMap.ker ψ = J := by
    ext r
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      refine hJ r fun i hi => ?_
      have := congrArg (fun f => ((f ⟨i, hi⟩ : Ideal.span {g i}) : R)) h
      simpa [ψ] using this
    · intro hr
      funext i
      exact Subtype.ext (by simpa [ψ] using (hmin' i i.property).jac_mul hr)
  have : ∀ i : s, IsSimpleModule R (Ideal.span {g i}) := fun i =>
    isSimpleModule_iff_isAtom.mpr (hmin' i i.property).isAtom
  have hss : IsSemisimpleModule R (R ⧸ J) := by
    refine IsSemisimpleModule.of_injective (J.liftQ ψ hker.ge) ?_
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  -- the complement of `m ⧸ J`
  have hJm : J ≤ m := Ring.jacobson_le_of_isMaximal m
  obtain ⟨C, hC⟩ := exists_isCompl (Submodule.map J.mkQ m)
  have h1 : J.mkQ 1 ∈ Submodule.map J.mkQ m ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a', ha', c, hcC, hac⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r₀, rfl⟩ := J.mkQ_surjective c
  have hr₀ : r₀ ∉ J := by
    intro h
    have hc0 : J.mkQ r₀ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h
    rw [hc0, add_zero] at hac
    rw [hac, Submodule.mem_map] at ha'
    obtain ⟨y, hy, hy1⟩ := ha'
    have : 1 - y ∈ J := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      change J.mkQ 1 - J.mkQ y = 0
      rw [hy1, sub_self]
    apply hm.ne_top
    rw [Ideal.eq_top_iff_one]
    have := m.add_mem hy (hJm this)
    simpa using this
  have hmr : ∀ x ∈ m, x * r₀ ∈ J := by
    intro x hx
    have h1 : x • J.mkQ r₀ ∈ C := C.smul_mem x hcC
    have heq : x • J.mkQ r₀ = J.mkQ x - x • a' := by
      rw [eq_sub_iff_add_eq, ← smul_add, add_comm, hac, ← map_smul, smul_eq_mul, mul_one]
    have h2 : x • J.mkQ r₀ ∈ Submodule.map J.mkQ m := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_map_of_mem hx) (Submodule.smul_mem _ x ha')
    have h3 : x • J.mkQ r₀ ∈ Submodule.map J.mkQ m ⊓ C := ⟨h2, h1⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h3
    exact h3
  have : ∃ i ∈ s, r₀ * g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hr₀ (hJ r₀ hcon)
  obtain ⟨i, hi, hne⟩ := this
  exact ⟨r₀ * g i, hne, fun x hx => by rw [← mul_assoc]; exact (hmin' i hi).jac_mul (hmr x hx)⟩

/-- **Step 1** (in `A = Rᵐᵒᵖ`): a left finitely cogenerated, left P-injective ring has finitely
many minimal left ideals `A xₚ` whose sum contains the socle, and `l(z) ⊇ {xₚ}` forces
`z ∈ J`. -/
theorem exists_minimal_family {A : Type u} [Ring A] (hpi : P_95.left A) (hfc : P_103.left A) :
    ∃ (s : Finset {p : Ideal A // IsAtom p}) (x : {p : Ideal A // IsAtom p} → A),
      (∀ p, IsMinElt (x p)) ∧
      ∀ z : A, (∀ p ∈ s, x p * z = 0) → z ∈ Ring.jacobson A := by
  classical
  have hfg := fg_socle_of_P_103 hfc
  have hess : IsEssential (Ring.socle A) := essSocle_of_finitelyCogenerated hfc
  have hcpt := (Submodule.fg_iff_compact _).mp hfg
  have hle : Ring.socle A ≤ ⨆ p : {p : Ideal A // IsAtom p}, p.val := by
    rw [socle_eq_sSup_atoms, sSup_eq_iSup']; rfl
  obtain ⟨s, hs⟩ := hcpt.exists_finset_of_le_iSup _ hle
  have hx : ∀ p : {p : Ideal A // IsAtom p}, ∃ y ∈ p.val, y ≠ 0 := fun p =>
    Submodule.exists_mem_ne_zero_of_ne_bot p.property.1
  choose x hxp hx0 using hx
  refine ⟨s, x, fun p => isMinElt_of_isAtom p.property (hxp p) (hx0 p), fun z hz => ?_⟩
  refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi (hess.mono ?_)
  refine hs.trans (iSup₂_le fun p hp => ?_)
  intro y hy
  rw [mem_leftAnnihilator_singleton]
  have hspan : p.val = Ideal.span {x p} :=
    ((p.property.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr (hxp p))).resolve_left
      (fun h => hx0 p (Ideal.span_singleton_eq_bot.mp h))).symm
  rw [hspan] at hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [mul_assoc, hz p hp, mul_zero]

/-- **T_100663, core** (left Kasch from right P-injective + right fcog). -/
theorem P_81_left (hp : P_95.right R) (hfc : P_103.right R) : P_81.left R := by
  obtain ⟨s, x, hx, hJ⟩ := exists_minimal_family (A := Rᵐᵒᵖ) hp hfc
  refine p81_left_of_forall_isMaximal_ann fun m hm => exists_ann s (fun p => (x p).unop)
    (fun a b hab => ?_) (fun p _ => ⟨?_, fun t ht => ?_⟩) (fun z hz => ?_) m hm
  · obtain ⟨c, hc⟩ := (P_95_iff Rᵐᵒᵖ).mp hp (op a) (op b) fun y hy => by
      have : a * y.unop = 0 := by simpa using congrArg unop hy
      simpa using congrArg op (hab _ this)
    exact ⟨c.unop, by simpa using congrArg unop hc⟩
  · intro h0
    exact (hx p).1 (by simpa using congrArg op h0)
  · have hne : op t * x p ≠ 0 := by
      intro h0
      apply ht
      simpa using congrArg unop h0
    obtain ⟨u, hu⟩ := (hx p).2 (op t) hne
    refine ⟨u.unop, ?_⟩
    simpa [mul_assoc] using congrArg unop hu
  · rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    refine hJ (op z) fun p hp => ?_
    simpa using congrArg op (hz p hp)

end PInjFcogKasch

variable {R : Type u} [Ring R]

/-- **T_100663** (matching `T_100663/LOG.yaml`, side codes `3:95 ∧ 3:103 ⟹ 2:81`):
*right principally injective ∧ right finitely cogenerated ⟹ left Kasch.* -/
@[dart_ring_theorem]
theorem T_100663 : P_95.right R ∧ P_103.right R → P_81.left R :=
  fun ⟨hp, hfc⟩ => PInjFcogKasch.P_81_left hp hfc

/-- **T_100663, mirror** (`2:95 ∧ 2:103 ⟹ 3:81`). -/
theorem T_100663_mirror : P_95.left R ∧ P_103.left R → P_81.right R := fun ⟨hp, hfc⟩ =>
  T_100663 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hp, RingProperty.right_op_of_left R hfc⟩

end DartLean
