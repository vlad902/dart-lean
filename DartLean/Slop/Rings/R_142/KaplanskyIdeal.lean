module

public import DartLean.Slop.Rings.R_142.Counit
public import DartLean.Slop.Rings.R_93.RankOne
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic.ENatToNat
public import TauCeti.RingTheory.CohenMacaulay.Ring

@[expose] public section

namespace DartLean

open scoped TensorProduct

/-! # Kaplansky's non-projective left ideal of `RING_000142` (not left hereditary)

This is Kaplansky's theorem, *On the dimension of modules and algebras X: A right hereditary ring
which is not left hereditary*, Nagoya Math. J. **13** (1958), 85–88, final page.

Write `V = ℕ →₀ ℚ`, `C = Soc(End_ℚ V)` (the finite-rank endomorphisms), `B = R_93 = ℚ·1 ⊕ C` and
`A = R_142 = B ⊗_ℚ B`.  Kaplansky exhibits an explicit **left** ideal of `A` that is not
projective:

* `gElt i = 1 ⊗ eᵢ`, where `eᵢ ∈ C` is the `i`-th coordinate rank-one idempotent (`i : ℕ`);
* `f α ⊗ 1`, where `{f α}` is an **uncountable** family of rank-one idempotents of `C` whose left
  ideals `B · f α` are independent — such a family exists because the minimal left ideals of `B`
  correspond to the lines of the dual `V*`, and `V*` has uncountable dimension over `ℚ`.

If the left ideal `K` they generate were projective, a dual basis `{φ_j}` would exist.  Only
countably many of the `φ_α` can be nonzero on the countably many `gElt i`, so some index `β` has
`φ_β (gElt i) = 0` for **all** `i`.  Then:

1. `gElt i * φ_β (h β) = φ_β (gElt i * h β) = φ_β (h β * gElt i) = h β * φ_β (gElt i) = 0` for all
   `i`, and multiplying by `1 ⊗ eᵢ` for large `i` reads off the `B ⊗ ℚ`-component: the counit
   `A ↠ B`, `a ⊗ b ↦ a · toQ b`, kills `φ_β (h β)`.
2. Applying the counit to the dual-basis identity `h β = Σ φ_i(h β) gElt i + Σ φ_α (h β) h α`
   gives `f β = Σ_α tα · f α` with `t β = 0` by (1); independence of the `B f α` then forces
   `f β = 0`, which is false.
 -/

namespace R_93

/-! ## Coordinate idempotents of `R_93` and the "large `i` kills the socle" lemma -/

/-- The rank-one coordinate idempotent `eᵢ : x ↦ xᵢ · δᵢ`, as an element of `R_93`. -/
noncomputable def coordElt (i : ℕ) : R_93 :=
  rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) (Finsupp.single i (1 : ℚ))

theorem toEnd_coordElt_apply (i : ℕ) (v : ℕ →₀ ℚ) :
    R_93.toEnd (coordElt i) v = v i • Finsupp.single i (1 : ℚ) := rfl

theorem coordElt_ne_zero (i : ℕ) : coordElt i ≠ 0 := by
  intro h
  have h2 := congrArg (fun x : R_93 => R_93.toEnd x (Finsupp.single i (1 : ℚ))) h
  simp only [toEnd_coordElt_apply, Finsupp.single_eq_same, one_smul, map_zero,
    LinearMap.zero_apply] at h2
  exact one_ne_zero (Finsupp.single_eq_zero.mp h2)

/-- Every rank-one element lies in the socle, so the augmentation kills it. -/
theorem toQ_rankOneElt (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) :
    R_93.toQ (rankOneElt ψ w) = 0 := by
  refine R_93.toQ_eq_zero_of_mem ?_
  rw [toEnd_rankOneElt]
  refine mem_R_58S.mpr ((Submodule.fg_span_singleton w).of_le ?_)
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨ψ x, rfl⟩

theorem toQ_coordElt (i : ℕ) : R_93.toQ (coordElt i) = 0 := toQ_rankOneElt _ _

theorem rankOneElt_zero_left (w : ℕ →₀ ℚ) : rankOneElt 0 w = 0 := by
  refine R_93.toEnd_injective ?_
  rw [toEnd_rankOneElt, map_zero]
  ext v
  simp

/-- `eᵢ ∘ (ψ ⊗ w) = (wᵢ · ψ) ⊗ δᵢ`. -/
theorem coordElt_mul_rankOneElt (i : ℕ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) :
    coordElt i * rankOneElt ψ w = rankOneElt ((w i) • ψ) (Finsupp.single i (1 : ℚ)) := by
  refine R_93.toEnd_injective (LinearMap.ext fun v => ?_)
  rw [map_mul, mul_apply_eq_comp, toEnd_rankOneElt, toEnd_rankOneElt, toEnd_coordElt_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, smul_apply]
  rw [mul_comm]

/-- **The socle is killed by `eᵢ` for large `i`.** -/
theorem exists_coordElt_mul_eq_zero {z : R_93} (hz : R_93.toQ z = 0) :
    ∃ N : ℕ, ∀ i ≥ N, coordElt i * z = 0 := by
  have hmem : R_93.toEnd z ∈ R_58S := by
    have h := R_93.sub_scalarPart_mem z
    rwa [show R_93.scalarPart z = 0 from hz, map_zero, sub_zero] at h
  obtain ⟨n, ψ, w, rfl⟩ := exists_sum_rankOneElt hmem
  refine ⟨Finset.univ.sup fun j => ((w j).support.sup id) + 1, fun i hi => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hwi : (w j) i = 0 := by
    refine Finsupp.notMem_support_iff.mp fun hmem' => ?_
    have h1 : i ≤ (w j).support.sup id := Finset.le_sup (f := id) hmem'
    have h2 : ((w j).support.sup id) + 1 ≤ i :=
      le_trans (Finset.le_sup (f := fun j => ((w j).support.sup id) + 1) (Finset.mem_univ j)) hi
    omega
  rw [coordElt_mul_rankOneElt, hwi, zero_smul, rankOneElt_zero_left]

/-- **`eᵢ · x = (toQ x) · eᵢ` for large `i`**: the augmentation is read off by multiplying by a
coordinate idempotent far out. -/
theorem exists_coordElt_mul (x : R_93) :
    ∃ N : ℕ, ∀ i ≥ N, coordElt i * x = R_93.toQ x • coordElt i := by
  obtain ⟨N, hN⟩ := exists_coordElt_mul_eq_zero
    (z := x - algebraMap ℚ R_93 (R_93.toQ x)) (by simp)
  refine ⟨N, fun i hi => ?_⟩
  have h := hN i hi
  rw [mul_sub, sub_eq_zero] at h
  rw [h, ← Algebra.commutes, ← Algebra.smul_def]

end R_93

namespace R_142

/-! ## The generators `1 ⊗ eᵢ` and the counit -/

/-- `g i = 1 ⊗ eᵢ ∈ R_142`. -/
noncomputable def gElt (i : ℕ) : R_142 := (1 : R_93) ⊗ₜ[ℚ] R_93.coordElt i

theorem gElt_def (i : ℕ) : gElt i = (1 : R_93) ⊗ₜ[ℚ] R_93.coordElt i := rfl

theorem counit_tmul (a b : R_93) :
    R_142.counit (a ⊗ₜ[ℚ] b) = a * algebraMap ℚ R_93 (R_93.toQ b) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

theorem counit_gElt (i : ℕ) : R_142.counit (gElt i) = 0 := by
  rw [gElt, counit_tmul, R_93.toQ_coordElt, map_zero, mul_zero]

/-- `(1 ⊗ eᵢ) · x = counit x ⊗ eᵢ` for `i` large. -/
theorem exists_gElt_mul (x : R_142) :
    ∃ N : ℕ, ∀ i ≥ N, gElt i * x = R_142.counit x ⊗ₜ[ℚ] R_93.coordElt i := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      obtain ⟨N, hN⟩ := R_93.exists_coordElt_mul b
      refine ⟨N, fun i hi => ?_⟩
      rw [gElt, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hN i hi, counit_tmul,
        ← Algebra.commutes, ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
  | add x y hx hy =>
      obtain ⟨N₁, h₁⟩ := hx
      obtain ⟨N₂, h₂⟩ := hy
      refine ⟨max N₁ N₂, fun i hi => ?_⟩
      rw [mul_add, h₁ i (le_of_max_le_left hi), h₂ i (le_of_max_le_right hi), map_add,
        TensorProduct.add_tmul]

end R_142

namespace R_93

/-- The `ℚ`-linear functional `y ↦ (y · δ_N)_N` on `R_93`; it sends `coordElt N` to `1`. -/
noncomputable def evalCoord (N : ℕ) : R_93 →ₗ[ℚ] ℚ :=
  (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) N) ∘ₗ (LinearMap.applyₗ (Finsupp.single N (1 : ℚ))) ∘ₗ
    (R_93Sub.val : R_93Sub →ₐ[ℚ] Module.End ℚ (ℕ →₀ ℚ)).toLinearMap

theorem evalCoord_apply (N : ℕ) (y : R_93) :
    evalCoord N y = (R_93.toEnd y (Finsupp.single N (1 : ℚ))) N := rfl

theorem evalCoord_coordElt (N : ℕ) : evalCoord N (coordElt N) = 1 := by
  rw [evalCoord_apply, toEnd_coordElt_apply]
  simp

end R_93

namespace R_142

theorem counit_eq_zero_of_forall_gElt_mul {x : R_142} (h : ∀ i, gElt i * x = 0) :
    R_142.counit x = 0 := by
  obtain ⟨N, hN⟩ := exists_gElt_mul x
  have h0 : R_142.counit x ⊗ₜ[ℚ] R_93.coordElt N = (0 : R_142) := by
    rw [← hN N le_rfl, h N]
  have h1 := congrArg (fun z : TensorProduct ℚ R_93 R_93 =>
    (TensorProduct.rid ℚ R_93) (LinearMap.lTensor R_93 (R_93.evalCoord N) z)) h0
  simpa [R_93.evalCoord_coordElt] using h1

end R_142


/-! ## An uncountable linearly independent family in `V*` -/

theorem uncountable_natArrowRat : Uncountable (ℕ → ℚ) := by
  classical
  rw [← not_countable_iff]
  intro hc
  have hinj : Function.Injective (fun (S : Set ℕ) => (fun n => if n ∈ S then (1 : ℚ) else 0)) := by
    intro S T hST
    ext n
    have hn : (if n ∈ S then (1 : ℚ) else 0) = (if n ∈ T then (1 : ℚ) else 0) := congrFun hST n
    by_cases h1 : n ∈ S <;> by_cases h2 : n ∈ T <;> simp_all
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective g hg

theorem uncountable_dualV : Uncountable ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) := by
  have := uncountable_natArrowRat
  have hinj : Function.Injective (fun v : ℕ → ℚ => Finsupp.linearCombination ℚ v) := by
    intro v v' h
    funext n
    have h2 := congrArg (fun F : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ => F (Finsupp.single n (1 : ℚ))) h
    simpa using h2
  exact hinj.uncountable

/-- **The minimal left ideals of `R_93` come in uncountably many independent flavours.**
A basis of `V* = Dual ℚ (ℕ →₀ ℚ)` is uncountable, because `V*` itself is (it surjects the
continuum) while a countably-indexed basis over the countable field `ℚ` would make it countable. -/
theorem exists_uncountable_linearIndependent_dual :
    ∃ (Ω : Type) (_ : Uncountable Ω) (ψ : Ω → ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)), LinearIndependent ℚ ψ := by
  have := uncountable_dualV
  refine ⟨↥(Module.Basis.ofVectorSpaceIndex ℚ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)), ?_,
    ⇑(Module.Basis.ofVectorSpace ℚ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)),
    (Module.Basis.ofVectorSpace ℚ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)).linearIndependent⟩
  rw [← not_countable_iff]
  intro hc
  have hcw : Countable ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :=
    (Module.Basis.ofVectorSpace ℚ ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)).repr.injective.countable
  exact (not_countable_iff.mpr uncountable_dualV) hcw

namespace R_142

/-! ## Kaplansky's non-projective left ideal -/

/-- **Kaplansky's non-projective left ideal, for an arbitrary uncountable independent family.**
Given an *uncountable* index type `Ω` and a linearly independent family `ψ : Ω → V*` of
functionals on `V = ℕ →₀ ℚ`, the left ideal of `R_142` generated by `{1 ⊗ eᵢ}_{i ∈ ℕ}` together
with the rank-one elements `{h α}_{α ∈ Ω}` built from `ψ` is not projective.

Kaplansky's argument uses **only** that `Ω` is uncountable (the pigeonhole step "countably many
`φ` can be nonzero on countably many `g i`"), so the index family may be taken of any uncountable
cardinality — in particular of cardinality `ℵ₁`, which is what
`DartLean/Slop/Rings/R_142/ProjectiveDimension.lean` needs in order to bound the projective
dimension of the resulting ideal by `1`. -/
theorem exists_not_projective_span {Ω : Type} [hΩ : Uncountable Ω]
    (ψ : Ω → ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) (hψ : LinearIndependent ℚ ψ) :
    ∃ hh : Ω → R_142,
      ¬ Module.Projective R_142 (Ideal.span (Set.range (Sum.elim gElt hh))) := by
  classical
  -- normalised "dual vectors" for the independent family `ψ`
  have hexv : ∀ α : Ω, ∃ v : ℕ →₀ ℚ, ψ α v = 1 := by
    intro α
    have hne : ψ α ≠ 0 := hψ.ne_zero α
    obtain ⟨v, hv⟩ : ∃ v, ψ α v ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      exact hne (LinearMap.ext fun x => by simpa using hno x)
    exact ⟨(ψ α v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  choose w hw using hexv
  have hwne : ∀ α : Ω, w α ≠ 0 := by
    intro α h
    have h2 := hw α
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  -- the generators of Kaplansky's left ideal
  obtain ⟨hh, hhdef⟩ : ∃ hh : Ω → R_142,
      ∀ α, hh α = R_93.rankOneElt (ψ α) (w α) ⊗ₜ[ℚ] (1 : R_93) := ⟨_, fun _ => rfl⟩
  refine ⟨hh, ?_⟩
  intro hproj
  obtain ⟨gen, hgeneq, hgl, hgr⟩ : ∃ gen : ℕ ⊕ Ω → R_142, gen = Sum.elim gElt hh ∧
      (∀ i, gen (Sum.inl i) = gElt i) ∧ (∀ α, gen (Sum.inr α) = hh α) :=
    ⟨Sum.elim gElt hh, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Ideal R_142, K = Ideal.span (Set.range gen) := ⟨_, rfl⟩
  have : Module.Projective R_142 ↥K := by
    rw [hKdef, hgeneq]
    exact hproj
  have hgenK : ∀ j, gen j ∈ K := by
    intro j
    rw [hKdef]
    exact Ideal.subset_span ⟨j, rfl⟩
  -- the dual basis coming from projectivity of `K`
  obtain ⟨tot, htot⟩ : ∃ tot : ((ℕ ⊕ Ω) →₀ R_142) →ₗ[R_142] R_142,
      tot = Finsupp.linearCombination R_142 gen := ⟨_, rfl⟩
  have hmemK : ∀ c, tot c ∈ K := by
    intro c
    have hm : tot c ∈ LinearMap.range tot := LinearMap.mem_range_self _ _
    rw [htot, Finsupp.range_linearCombination] at hm
    rw [hKdef, htot, Ideal.span]
    exact hm
  have hsurj : Function.Surjective
      (LinearMap.codRestrict (K : Submodule R_142 R_142) tot hmemK) := by
    intro y
    obtain ⟨k, hk⟩ := y
    have hk' : k ∈ Ideal.span (Set.range gen) := hKdef ▸ hk
    rw [Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp] at hk'
    obtain ⟨d, hd⟩ := hk'
    refine ⟨d, Subtype.ext ?_⟩
    simpa [htot, Finsupp.linearCombination_apply] using hd
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property
    (LinearMap.codRestrict (K : Submodule R_142 R_142) tot hmemK) (LinearMap.id) hsurj
  have hσ' : ∀ k : ↥K, tot (σ k) = (k : R_142) := fun k =>
    congrArg Subtype.val (LinearMap.congr_fun hσ k)
  obtain ⟨gK, hgKval⟩ : ∃ gK : ℕ → ↥K, ∀ i, (gK i : R_142) = gElt i :=
    ⟨fun i => ⟨gen (Sum.inl i), hgenK _⟩, fun i => hgl i⟩
  obtain ⟨hEl, hElval⟩ : ∃ hEl : Ω → ↥K, ∀ α, (hEl α : R_142) = hh α :=
    ⟨fun α => ⟨gen (Sum.inr α), hgenK _⟩, fun α => hgr α⟩
  -- only countably many indices `α` are seen by the countably many `gK i`
  have hcount : {α : Ω | ∃ i : ℕ, (σ (gK i)) (Sum.inr α) ≠ 0}.Countable := by
    have hsub : {α : Ω | ∃ i : ℕ, (σ (gK i)) (Sum.inr α) ≠ 0}
        ⊆ ⋃ i : ℕ, (Sum.inr ⁻¹' ((σ (gK i)).support : Set (ℕ ⊕ Ω))) := by
      rintro α ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, Finsupp.mem_support_iff.mpr hi⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun i => ?_)
    exact (Set.Finite.preimage (Sum.inr_injective.injOn)
      ((σ (gK i)).support.finite_toSet)).countable
  obtain ⟨β, hβ⟩ : ∃ β : Ω, ∀ i : ℕ, (σ (gK i)) (Sum.inr β) = 0 := by
    by_contra hno
    simp only [not_exists, not_forall] at hno
    have huniv : (Set.univ : Set Ω) ⊆ {α : Ω | ∃ i : ℕ, (σ (gK i)) (Sum.inr α) ≠ 0} := by
      intro α _
      obtain ⟨i, hi⟩ := hno α
      exact ⟨i, hi⟩
    exact (not_countable_iff.mpr hΩ) (Set.countable_univ_iff.mp (Set.Countable.mono huniv hcount))
  -- Step (1): the counit kills the `β`-coefficient of `σ (h β)`
  have hcomm : ∀ i : ℕ, gElt i * hh β = hh β * gElt i := by
    intro i
    rw [hhdef, gElt_def, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
  have hgx0 : ∀ i, gElt i * (σ (hEl β)) (Sum.inr β) = 0 := by
    intro i
    have heq : (gElt i) • (hEl β) = (hh β) • (gK i) := by
      apply Subtype.ext
      change gElt i * ((hEl β : R_142)) = hh β * ((gK i : R_142))
      rw [hElval, hgKval]
      exact hcomm i
    have hap := congrArg (fun d : ((ℕ ⊕ Ω) →₀ R_142) => d (Sum.inr β)) (congrArg σ heq)
    simp only [map_smul, smul_apply, smul_eq_mul] at hap
    rw [hap, hβ i, mul_zero]
  have hcx0 : R_142.counit ((σ (hEl β)) (Sum.inr β)) = 0 :=
    counit_eq_zero_of_forall_gElt_mul hgx0
  -- Step (2): the dual-basis identity, pushed through the counit
  have hsum : ∑ j ∈ (σ (hEl β)).support, (σ (hEl β)) j * gen j = hh β := by
    have h1 := hσ' (hEl β)
    rw [htot, Finsupp.linearCombination_apply, Finsupp.sum] at h1
    simp only [smul_eq_mul] at h1
    rw [h1, hElval]
  -- Step (3): a vector separating `ψ β` from the finitely many other `ψ α` occurring
  obtain ⟨S, hSdef⟩ : ∃ S : Finset Ω,
      S = (σ (hEl β)).support.preimage Sum.inr (Sum.inr_injective.injOn) := ⟨_, rfl⟩
  have hnotmem : ψ β ∉ Submodule.span ℚ (Set.range (fun α : ↥(S.erase β) => ψ (α : Ω))) := by
    have himg : Set.range (fun α : ↥(S.erase β) => ψ (α : Ω)) = ψ '' ↑(S.erase β) :=
      (Set.image_eq_range ψ ↑(S.erase β)).symm
    rw [himg]
    exact hψ.notMem_span_image (by simp)
  obtain ⟨v, hv0, hvβ⟩ : ∃ v, (∀ α ∈ S.erase β, ψ α v = 0) ∧ ψ β v ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    refine hnotmem (mem_span_of_iInf_ker_le_ker (L := fun α : ↥(S.erase β) => ψ (α : Ω)) ?_)
    intro u hu
    rw [LinearMap.mem_ker]
    refine hno u fun α hα => ?_
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu ⟨α, hα⟩)
  -- the contradiction
  have hLHS : R_93.toEnd (R_142.counit (hh β)) v = ψ β v • w β := by
    rw [hhdef, counit_tmul, map_one, map_one, mul_one]
    simp [R_93.toEnd_rankOneElt]
  have hRHS : R_93.toEnd
      (R_142.counit (∑ j ∈ (σ (hEl β)).support, (σ (hEl β)) j * gen j)) v = 0 := by
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_mul, map_mul, mul_apply_eq_comp]
    cases j with
    | inl i =>
        rw [hgl i, counit_gElt, map_zero]
        simp
    | inr α =>
        by_cases hab : α = β
        · subst hab
          rw [hcx0, map_zero]
          simp
        · have hαS : α ∈ S.erase β := by
            refine Finset.mem_erase.mpr ⟨hab, ?_⟩
            rw [hSdef]
            exact Finset.mem_preimage.mpr hj
          rw [hgr α, hhdef, counit_tmul, map_one, map_one, mul_one]
          simp only [R_93.toEnd_rankOneElt, LinearMap.smulRight_apply, hv0 α hαS, zero_smul,
            map_zero]
  rw [hsum, hLHS] at hRHS
  exact smul_ne_zero hvβ (hwne β) hRHS

/-- **`R_142` has a left ideal that is not projective.** -/
theorem exists_not_projective_ideal : ∃ I : Ideal R_142, ¬ Module.Projective R_142 I := by
  obtain ⟨Ω, hΩ, ψ, hψ⟩ := exists_uncountable_linearIndependent_dual
  have := hΩ
  obtain ⟨hh, h⟩ := exists_not_projective_span ψ hψ
  exact ⟨_, h⟩

end R_142

end DartLean
