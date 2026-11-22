module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_93.Dimension
public import DartLean.Slop.Dimension.GlobalDimIdealQuotient
public import DartLean.Slop.Rings.R_142.RightHereditary
public import DartLean.Slop.Socle.R93Tensor
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

open scoped TensorProduct
open TensorProduct

/-! # `DIM_000004` for `RING_000142`: global dimension left `2`, right `1`

DART records `DIM_000004` left `2`, right `1` for `R_142 = R_93 ⊗_ℚ R_93` (left: `CITE_000544`,
Kaplansky, *On the dimension of modules and algebras X*, Nagoya Math. J. **13** (1958) 85–88).

* **Left, lower bound** (`two_le_globalDimension_R_142`): Kaplansky's left ideal is not projective.
* **Left, upper bound** (`R_142.globalDimension_R_142_le_two`). With `B = R_93 = ℚ·1 ⊕ C` (`C` the
  finite-rank operators on `V = ℕ →₀ ℚ`) and `A = R_142 = B ⊗_ℚ B`:
  * `R_142.augPair : A →ₐ[ℚ] B × B`, `b ⊗ b' ↦ (b·ε(b'), ε(b)·b')`, with `ε = R_93.toQ`.
  * Its kernel lies in a semisimple left ideal `R_142.socX`, the sum of the left ideals
    `A (r ⊗ r')` over the nonzero rank-one `r, r' ∈ C`; each is simple because `A (e₀ ⊗ e₀)` is
    (`R_142.exists_mul_mul_Pelt_zero_eq`) and `r ⊗ r'` is moved to `e₀ ⊗ e₀` by rank-one elements.
    Hence (`A` von Neumann regular) every left ideal inside the kernel is projective.
  * The image `R' = {(λ + c, λ + c')}` is left hereditary: its ideal `{ε = 0} = C × C` is a
    semisimple module and splits off every other left ideal, exactly as for `R_93`
    (`RegularSocleHereditary.forall_projective_of_semisimple_socle`).
  * `globalDimension_le_two_of_ideal_of_surjective` (`DartLean/Slop/Dimension/GlobalDimIdealQuotient.lean`) then gives
    `l.gl.dim A ≤ 2`.
* **Right** (`DartLean.R_142_globalDimension_op_eq`): `R_142` is right hereditary
  (`DartLean.P_70_right_R_142`, `RightHereditary.lean`) and not semisimple. -/

/-- **`2 ≤ l.gl.dim R_142`**: Kaplansky's left ideal is not projective. -/
theorem two_le_globalDimension_R_142 : (2 : WithBot ℕ∞) ≤ globalDimension.{0} R_142 := by
  obtain ⟨I, hI⟩ := R_142.exists_not_projective_ideal
  exact two_le_globalDimension_of_not_projective_ideal R_142 hI


namespace R_93

/-- The rank-one bookkeeping behind the simplicity of `A (r ⊗ r')`: for `r = φ ⊗ w` with `φ, w`
nonzero there are `f, p, q, m, n` with `r f = r`, `q p = f`, `p q = e₀`, `m p = r`, `n r = p`. -/
theorem exists_rankOne_data {φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ} {w : ℕ →₀ ℚ} (hφ : φ ≠ 0) (hw : w ≠ 0) :
    ∃ f p q m n : R_93, rankOneElt φ w * f = rankOneElt φ w ∧ q * p = f ∧
      p * q = coordElt 0 ∧ m * p = rankOneElt φ w ∧ n * rankOneElt φ w = p := by
  obtain ⟨u, hu⟩ := EndFinsupp.exists_apply_eq_one_of_ne_zero hφ
  obtain ⟨χ, hχ⟩ := EndFinsupp.exists_linearMap_apply_eq_one hw
  have h0 : (Finsupp.lapply 0 : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (Finsupp.single 0 1) = 1 := by simp
  refine ⟨rankOneElt φ u, rankOneElt φ (Finsupp.single 0 1),
    rankOneElt (Finsupp.lapply 0) u, rankOneElt (Finsupp.lapply 0) w,
    rankOneElt χ (Finsupp.single 0 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankOneElt_mul_rankOneElt, hu, one_smul]
  · rw [rankOneElt_mul_rankOneElt, h0, one_smul]
  · rw [rankOneElt_mul_rankOneElt, hu, one_smul, coordElt_eq]
  · rw [rankOneElt_mul_rankOneElt, h0, one_smul]
  · rw [rankOneElt_mul_rankOneElt, hχ, one_smul]

theorem rankOneElt_ne_zero {φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ} {w : ℕ →₀ ℚ} (hφ : φ ≠ 0) (hw : w ≠ 0) :
    rankOneElt φ w ≠ 0 := fun h =>
  EndFinsupp.smulRight_ne_zero hφ hw (by rw [← toEnd_rankOneElt, h, map_zero])

/-- An element with augmentation `0` is a finite sum of rank-one elements. -/
theorem exists_sum_rankOneElt_of_toQ {z : R_93} (hz : R_93.toQ z = 0) :
    ∃ (n : ℕ) (ψ : Fin n → ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) (w : Fin n → (ℕ →₀ ℚ)),
      z = ∑ i, rankOneElt (ψ i) (w i) :=
  exists_sum_rankOneElt (toQ_eq_zero_iff.mp hz)

end R_93

/-- **Generation of a minimal left ideal by transport.**  If `A E` is a minimal left ideal in the
strong sense `y E ≠ 0 ⟹ E ∈ A y E`, and `g` is linked to `E` by `g f = g`, `q p = f`, `p q = E`,
`m p = g`, `n g = p`, then `A g` is a minimal left ideal. -/
theorem isAtom_span_of_transport {R : Type*} [Ring R] {E g f p q m n : R} (hE0 : E ≠ 0)
    (hE : ∀ y : R, y * E ≠ 0 → ∃ d, d * y * E = E)
    (hgf : g * f = g) (hqp : q * p = f) (hpq : p * q = E) (hmp : m * p = g) (hng : n * g = p) :
    IsAtom (Ideal.span ({g} : Set R)) := by
  have hg0 : g ≠ 0 := by
    intro h
    apply hE0
    rw [← hpq, ← hng, h, mul_zero, zero_mul]
  refine isAtom_span_singleton hg0 fun z hz hz0 => ?_
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  set z := y * g with hzdef
  have hzf : z * f = z := by rw [hzdef, mul_assoc, hgf]
  have hzQE : z * q * E = z * q := by
    calc z * q * E = z * (q * p) * q := by rw [← hpq]; simp only [mul_assoc]
      _ = z * q := by rw [hqp, hzf]
  have hzq : z * q * E ≠ 0 := by
    rw [hzQE]
    intro h
    apply hz0
    rw [← hzf, ← hqp, ← mul_assoc, h, zero_mul]
  obtain ⟨d, hd⟩ := hE (z * q) hzq
  have hdz : d * z * q = E := by
    rw [← hd, mul_assoc d (z * q) E, hzQE]; simp only [hzdef, mul_assoc]
  have hpf : p * f = d * z := by
    calc p * f = (p * q) * p := by rw [← hqp, mul_assoc]
      _ = d * z * (q * p) := by rw [hpq, ← hdz, mul_assoc (d * z)]
      _ = d * z := by rw [hqp, mul_assoc, hzf]
  refine Ideal.mem_span_singleton'.mpr ⟨m * d, ?_⟩
  calc m * d * z = m * (p * f) := by rw [hpf, mul_assoc]
    _ = g := by rw [← mul_assoc, hmp, hgf]

namespace R_142

open R_93

/-! ## The two augmentations and the kernel of `A → B × B` -/

/-- `a ⊗ b ↦ ε(a) · b`, the mirror image of `R_142.counit`. -/
noncomputable def counitRight : R_142 →ₐ[ℚ] R_93 :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℚ R_93).comp R_93.toQ) (AlgHom.id ℚ R_93)
    (fun x y => Algebra.commutes (R_93.toQ x) y)

theorem counitRight_tmul (a b : R_93) :
    counitRight (a ⊗ₜ[ℚ] b) = algebraMap ℚ R_93 (R_93.toQ a) * b := rfl

/-- `A → B × B`, `b ⊗ b' ↦ (b·ε(b'), ε(b)·b')`. -/
noncomputable def augPair : R_142 →ₐ[ℚ] R_93 × R_93 := counit.prod counitRight

/-- The projection `s = id - ε` of `B = ℚ·1 ⊕ C` onto `C`. -/
noncomputable def sProj : R_93 →ₗ[ℚ] R_93 :=
  LinearMap.id - (Algebra.linearMap ℚ R_93) ∘ₗ R_93.toQ.toLinearMap

theorem sProj_apply (a : R_93) : sProj a = a - algebraMap ℚ R_93 (R_93.toQ a) := rfl

theorem toQ_sProj (a : R_93) : R_93.toQ (sProj a) = 0 := by
  rw [sProj_apply, map_sub, AlgHom.commutes]
  exact sub_self _

/-- `x - (s ⊗ s) x` only depends on `augPair x`. -/
theorem sub_map_sProj (x : R_93 ⊗[ℚ] R_93) :
    x - TensorProduct.map sProj sProj x =
      counit x ⊗ₜ[ℚ] (1 : R_93) + (1 : R_93) ⊗ₜ[ℚ] counitRight x
        - R_93.toQ (counit x) • ((1 : R_93) ⊗ₜ[ℚ] (1 : R_93)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [TensorProduct.map_tmul, sProj_apply, sProj_apply, counit_tmul, counitRight_tmul]
      simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
        map_smul, smul_eq_mul, tmul_sub, sub_tmul, smul_tmul', tmul_smul]
      simp only [← smul_tmul', smul_sub, mul_smul]
      module
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, add_tmul, tmul_add, add_smul]
      rw [show x + y - (TensorProduct.map sProj sProj x + TensorProduct.map sProj sProj y) =
        (x - TensorProduct.map sProj sProj x) + (y - TensorProduct.map sProj sProj y) by abel,
        hx, hy]
      abel

theorem eq_map_sProj_of_augPair_eq_zero {x : R_142} (hx : augPair x = 0) :
    x = TensorProduct.map sProj sProj x := by
  have h1 : counit x = 0 := congrArg Prod.fst hx
  have h2 : counitRight x = 0 := congrArg Prod.snd hx
  have := sub_map_sProj x
  rw [h1, h2, map_zero, zero_smul, zero_tmul, tmul_zero, add_zero, sub_zero] at this
  exact sub_eq_zero.mp this

/-! ## A semisimple left ideal containing `ker augPair` -/

/-- Quadruples `(φ, w, ψ, v)` of nonzero functionals and vectors. -/
def rkSet : Set (((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ) × ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ)) :=
  {q | q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0}

/-- The rank-one tensor `(φ ⊗ w) ⊗ (ψ ⊗ v)`. -/
noncomputable def rkGen (q : ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ) × ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ)) :
    R_142 :=
  rankOneElt q.1 q.2.1 ⊗ₜ[ℚ] rankOneElt q.2.2.1 q.2.2.2

/-- The left ideal of `A` generated by the rank-one tensors, inside `C ⊗ C`. -/
noncomputable def socX : Ideal R_142 := ⨆ q ∈ rkSet, Ideal.span {rkGen q}

/-- **`A (r ⊗ r')` is a minimal left ideal** for nonzero rank-one `r, r'`. -/
theorem isAtom_span_rkGen {q} (hq : q ∈ rkSet) : IsAtom (Ideal.span {rkGen q}) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨f, p, q', m, n, hf, hqp, hpq, hmp, hn⟩ := exists_rankOne_data h1 h2
  obtain ⟨f₂, p₂, q₂, m₂, n₂, hf₂, hqp₂, hpq₂, hmp₂, hn₂⟩ := exists_rankOne_data h3 h4
  refine isAtom_span_of_transport (E := Pelt 0 0) (f := f ⊗ₜ[ℚ] f₂) (p := p ⊗ₜ[ℚ] p₂)
    (q := q' ⊗ₜ[ℚ] q₂) (m := m ⊗ₜ[ℚ] m₂) (n := n ⊗ₜ[ℚ] n₂) (Pelt_ne_zero 0 0)
    (fun y hy => exists_mul_mul_Pelt_zero_eq hy) ?_ ?_ ?_ ?_ ?_
  · change (_ ⊗ₜ[ℚ] _) * (_ ⊗ₜ[ℚ] _) = (_ ⊗ₜ[ℚ] _ : R_93 ⊗[ℚ] R_93)
    rw [Algebra.TensorProduct.tmul_mul_tmul, hf, hf₂]
  · change (_ ⊗ₜ[ℚ] _) * (_ ⊗ₜ[ℚ] _) = (_ ⊗ₜ[ℚ] _ : R_93 ⊗[ℚ] R_93)
    rw [Algebra.TensorProduct.tmul_mul_tmul, hqp, hqp₂]
  · change (_ ⊗ₜ[ℚ] _) * (_ ⊗ₜ[ℚ] _) = (_ ⊗ₜ[ℚ] _ : R_93 ⊗[ℚ] R_93)
    rw [Algebra.TensorProduct.tmul_mul_tmul, hpq, hpq₂]
  · change (_ ⊗ₜ[ℚ] _) * (_ ⊗ₜ[ℚ] _) = (_ ⊗ₜ[ℚ] _ : R_93 ⊗[ℚ] R_93)
    rw [Algebra.TensorProduct.tmul_mul_tmul, hmp, hmp₂]
  · change (_ ⊗ₜ[ℚ] _) * (_ ⊗ₜ[ℚ] _) = (_ ⊗ₜ[ℚ] _ : R_93 ⊗[ℚ] R_93)
    rw [Algebra.TensorProduct.tmul_mul_tmul, hn, hn₂]

instance isSemisimpleModule_socX : IsSemisimpleModule R_142 socX :=
  isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun q hq => by
    have : IsSimpleModule R_142 (Ideal.span {rkGen q}) :=
      isSimpleModule_iff_isAtom.mpr (isAtom_span_rkGen hq)
    infer_instance

theorem rankOne_tmul_mem_socX (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ)
    (v : ℕ →₀ ℚ) : (rankOneElt φ w ⊗ₜ[ℚ] rankOneElt ψ v : R_142) ∈ socX := by
  by_cases h : (φ, w, ψ, v) ∈ rkSet
  · exact (le_biSup (fun q => Ideal.span {rkGen q}) h) (Ideal.mem_span_singleton_self _)
  · have h0 : (rankOneElt φ w ⊗ₜ[ℚ] rankOneElt ψ v : R_142) = 0 := by
      simp only [rkSet, Set.mem_ofPred_eq, not_and_or, not_not] at h
      rcases h with h | h | h | h <;> subst h <;>
        simp [← rankOneB_apply]
    rw [h0]
    exact zero_mem _

theorem tmul_mem_socX {a b : R_93} (ha : R_93.toQ a = 0) (hb : R_93.toQ b = 0) :
    (a ⊗ₜ[ℚ] b : R_142) ∈ socX := by
  obtain ⟨k, φ, w, rfl⟩ := exists_sum_rankOneElt_of_toQ ha
  obtain ⟨l, ψ, v, rfl⟩ := exists_sum_rankOneElt_of_toQ hb
  rw [sum_tmul]
  refine sum_mem fun i _ => ?_
  rw [tmul_sum]
  exact sum_mem fun j _ => rankOne_tmul_mem_socX _ _ _ _

theorem map_sProj_mem_socX (x : R_142) : TensorProduct.map sProj sProj x ∈ socX := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact tmul_mem_socX (toQ_sProj a) (toQ_sProj b)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem mem_socX_of_augPair_eq_zero {x : R_142} (hx : augPair x = 0) : x ∈ socX := by
  rw [eq_map_sProj_of_augPair_eq_zero hx]
  exact map_sProj_mem_socX x

/-! ## The image `R' = {(λ + c, λ + c')}` of `augPair` is left hereditary -/

/-- `R' = augPair(A) ⊆ B × B`; it is `A ⧸ ker augPair`. -/
abbrev Rp : Type := ↥augPair.range

/-- `A ↠ R'`. -/
noncomputable def toRp : R_142 →ₐ[ℚ] Rp := augPair.rangeRestrict

theorem toRp_surjective : Function.Surjective toRp := AlgHom.rangeRestrict_surjective _

theorem toRp_val (x : R_142) : ((toRp x : Rp) : R_93 × R_93) = (counit x, counitRight x) := rfl

theorem toRp_tmul_one_val (a : R_93) :
    ((toRp (a ⊗ₜ[ℚ] (1 : R_93)) : Rp) : R_93 × R_93) = (a, algebraMap ℚ R_93 (R_93.toQ a)) := by
  rw [toRp_val, counit_tmul, counitRight_tmul, map_one, map_one, mul_one, mul_one]

theorem toRp_one_tmul_val (b : R_93) :
    ((toRp ((1 : R_93) ⊗ₜ[ℚ] b) : Rp) : R_93 × R_93) = (algebraMap ℚ R_93 (R_93.toQ b), b) := by
  rw [toRp_val, counit_tmul, counitRight_tmul, map_one, map_one, one_mul, one_mul]

theorem toQ_counit_eq (x : R_142) : R_93.toQ (counit x) = R_93.toQ (counitRight x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
      rw [counit_tmul, counitRight_tmul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
      rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The augmentation `R' → ℚ`, `(λ + c, λ + c') ↦ λ`. -/
noncomputable def epsRp : Rp →+* ℚ :=
  ((R_93.toQ.comp (AlgHom.fst ℚ R_93 R_93)).comp augPair.range.val).toRingHom

theorem epsRp_apply (z : Rp) : epsRp z = R_93.toQ (z : R_93 × R_93).1 := rfl

theorem epsRp_eq_snd (z : Rp) : epsRp z = R_93.toQ (z : R_93 × R_93).2 := by
  obtain ⟨x, rfl⟩ := toRp_surjective z
  rw [epsRp_apply, toRp_val]
  exact toQ_counit_eq x

theorem isVonNeumannRegular_Rp : IsVonNeumannRegular Rp := by
  intro z
  obtain ⟨x, rfl⟩ := toRp_surjective z
  obtain ⟨y, hy⟩ := isVonNeumannRegular_R_142 x
  exact ⟨toRp y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-- The ideal `C × C = {ε = 0}` of `R'`. -/
noncomputable def socRp : Ideal Rp := RingHom.ker epsRp

/-- Generators of `socRp`: `(r, 0)` and `(0, r)` for nonzero rank-one `r`. -/
noncomputable def rpGen (b : Bool × ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ)) : Rp :=
  if b.1 then toRp (rankOneElt b.2.1 b.2.2 ⊗ₜ[ℚ] (1 : R_93))
  else toRp ((1 : R_93) ⊗ₜ[ℚ] rankOneElt b.2.1 b.2.2)

theorem exists_mul_rankOneElt_eq {φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ} {w : ℕ →₀ ℚ} (hφ : φ ≠ 0) (hw : w ≠ 0)
    {y : R_93} (hy : y * rankOneElt φ w ≠ 0) : ∃ d : R_93, d * (y * rankOneElt φ w) = rankOneElt φ w := by
  have hA : IsAtom (Ideal.span ({rankOneElt φ w} : Set R_93)) :=
    EndFinsupp.isAtom_span_smulRight_sub R_93.toEnd R_93.toEnd_injective smulRight_mem_range hφ hw
      rfl
  have h := eq_span_of_isAtom hA (Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self _)) hy
  have hmem : rankOneElt φ w ∈ Ideal.span ({y * rankOneElt φ w} : Set R_93) := by
    rw [h]; exact Ideal.mem_span_singleton_self _
  exact Ideal.mem_span_singleton'.mp hmem

theorem isAtom_span_rpGen {b : Bool × ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ)} (hφ : b.2.1 ≠ 0)
    (hw : b.2.2 ≠ 0) : IsAtom (Ideal.span {rpGen b}) := by
  obtain ⟨side, φ, w⟩ := b
  have hr : R_93.toQ (rankOneElt φ w) = 0 := toQ_rankOneElt φ w
  cases side with
  | true =>
      have hval : ((rpGen (true, φ, w) : Rp) : R_93 × R_93) = (rankOneElt φ w, 0) := by
        rw [show rpGen (true, φ, w) = toRp (rankOneElt φ w ⊗ₜ[ℚ] (1 : R_93)) from rfl,
          toRp_tmul_one_val, hr, map_zero]
      refine isAtom_span_singleton (fun h => ?_) fun z hz hz0 => ?_
      · have := congrArg (fun t : Rp => (t : R_93 × R_93).1) h
        simp only [hval] at this
        exact rankOneElt_ne_zero hφ hw this
      · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        have hzval : ((y * rpGen (true, φ, w) : Rp) : R_93 × R_93) =
            ((y : R_93 × R_93).1 * rankOneElt φ w, 0) := by
          rw [Subalgebra.coe_mul, hval, Prod.mk_mul_mk, mul_zero]
        have hne : (y : R_93 × R_93).1 * rankOneElt φ w ≠ 0 := by
          intro h0
          apply hz0
          apply Subtype.ext
          rw [hzval, h0]
          rfl
        obtain ⟨d, hd⟩ := exists_mul_rankOneElt_eq hφ hw hne
        refine Ideal.mem_span_singleton'.mpr ⟨toRp (d ⊗ₜ[ℚ] (1 : R_93)), Subtype.ext ?_⟩
        rw [Subalgebra.coe_mul, hzval, toRp_tmul_one_val, Prod.mk_mul_mk, mul_zero, hd, hval]
  | false =>
      have hval : ((rpGen (false, φ, w) : Rp) : R_93 × R_93) = (0, rankOneElt φ w) := by
        rw [show rpGen (false, φ, w) = toRp ((1 : R_93) ⊗ₜ[ℚ] rankOneElt φ w) from rfl,
          toRp_one_tmul_val, hr, map_zero]
      refine isAtom_span_singleton (fun h => ?_) fun z hz hz0 => ?_
      · have := congrArg (fun t : Rp => (t : R_93 × R_93).2) h
        simp only [hval] at this
        exact rankOneElt_ne_zero hφ hw this
      · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        have hzval : ((y * rpGen (false, φ, w) : Rp) : R_93 × R_93) =
            (0, (y : R_93 × R_93).2 * rankOneElt φ w) := by
          rw [Subalgebra.coe_mul, hval, Prod.mk_mul_mk, mul_zero]
        have hne : (y : R_93 × R_93).2 * rankOneElt φ w ≠ 0 := by
          intro h0
          apply hz0
          apply Subtype.ext
          rw [hzval, h0]
          rfl
        obtain ⟨d, hd⟩ := exists_mul_rankOneElt_eq hφ hw hne
        refine Ideal.mem_span_singleton'.mpr ⟨toRp ((1 : R_93) ⊗ₜ[ℚ] d), Subtype.ext ?_⟩
        rw [Subalgebra.coe_mul, hzval, toRp_one_tmul_val, Prod.mk_mul_mk, mul_zero, hd, hval]

/-- The index set of nonzero rank-one generators. -/
def rpSet : Set (Bool × ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ)) := {b | b.2.1 ≠ 0 ∧ b.2.2 ≠ 0}

/-- The semisimple ideal generated by the `(r, 0)` and `(0, r)`. -/
noncomputable def socRpX : Ideal Rp := ⨆ b ∈ rpSet, Ideal.span {rpGen b}

instance isSemisimpleModule_socRpX : IsSemisimpleModule Rp socRpX :=
  isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun b hb => by
    have : IsSimpleModule Rp (Ideal.span {rpGen b}) :=
      isSimpleModule_iff_isAtom.mpr (isAtom_span_rpGen hb.1 hb.2)
    infer_instance

theorem rpGen_mem_socRpX (b : Bool × ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) × (ℕ →₀ ℚ)) : rpGen b ∈ socRpX := by
  by_cases h : b ∈ rpSet
  · exact (le_biSup (fun b => Ideal.span {rpGen b}) h) (Ideal.mem_span_singleton_self _)
  · have h0 : rankOneElt b.2.1 b.2.2 = 0 := by
      simp only [rpSet, Set.mem_ofPred_eq, not_and_or, not_not] at h
      rcases h with h | h
      · rw [h, rankOneElt_zero_left]
      · rw [h, ← rankOneB_apply, map_zero]
    have : rpGen b = 0 := by
      unfold rpGen
      split_ifs <;> rw [h0] <;> simp
    rw [this]
    exact zero_mem _

theorem toRp_tmul_one_mem {a : R_93} (ha : R_93.toQ a = 0) :
    toRp (a ⊗ₜ[ℚ] (1 : R_93)) ∈ socRpX := by
  obtain ⟨k, φ, w, rfl⟩ := exists_sum_rankOneElt_of_toQ ha
  rw [sum_tmul, map_sum]
  exact sum_mem fun i _ => rpGen_mem_socRpX (true, φ i, w i)

theorem toRp_one_tmul_mem {b : R_93} (hb : R_93.toQ b = 0) :
    toRp ((1 : R_93) ⊗ₜ[ℚ] b) ∈ socRpX := by
  obtain ⟨k, φ, w, rfl⟩ := exists_sum_rankOneElt_of_toQ hb
  rw [tmul_sum, map_sum]
  exact sum_mem fun i _ => rpGen_mem_socRpX (false, φ i, w i)

theorem socRp_le_socRpX : socRp ≤ socRpX := by
  intro z hz
  have ha : R_93.toQ (z : R_93 × R_93).1 = 0 := hz
  have hb : R_93.toQ (z : R_93 × R_93).2 = 0 := by rw [← epsRp_eq_snd]; exact hz
  have hz' : z = toRp ((z : R_93 × R_93).1 ⊗ₜ[ℚ] (1 : R_93)) +
      toRp ((1 : R_93) ⊗ₜ[ℚ] (z : R_93 × R_93).2) := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, toRp_tmul_one_val, toRp_one_tmul_val, ha, hb, map_zero,
      Prod.mk_add_mk, add_zero, zero_add]
  rw [hz']
  exact add_mem (toRp_tmul_one_mem ha) (toRp_one_tmul_mem hb)

theorem socRpX_le_socRp : socRpX ≤ socRp := by
  refine iSup₂_le fun b _ => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  obtain ⟨side, φ, w⟩ := b
  change epsRp _ = 0
  cases side with
  | true =>
      rw [show rpGen (true, φ, w) = toRp (rankOneElt φ w ⊗ₜ[ℚ] (1 : R_93)) from rfl,
        epsRp_apply, toRp_tmul_one_val]
      exact toQ_rankOneElt φ w
  | false =>
      rw [show rpGen (false, φ, w) = toRp ((1 : R_93) ⊗ₜ[ℚ] rankOneElt φ w) from rfl,
        epsRp_eq_snd, toRp_one_tmul_val]
      exact toQ_rankOneElt φ w

theorem socRp_eq : socRp = socRpX := le_antisymm socRp_le_socRpX socRpX_le_socRp

/-- **`R'` is left hereditary.** -/
theorem Rp_hereditary (J : Ideal Rp) : Module.Projective Rp J := by
  refine RegularSocleHereditary.forall_projective_of_semisimple_socle isVonNeumannRegular_Rp
    socRpX (fun L hL => ?_) J
  rw [← socRp_eq] at hL
  obtain ⟨x, hxL, hxK⟩ := Set.not_subset.mp hL
  have hx0 : epsRp x ≠ 0 := hxK
  obtain ⟨y, hy⟩ := isVonNeumannRegular_Rp x
  have hyx : epsRp y * epsRp x = 1 := by
    have h1 := congrArg epsRp hy
    rw [map_mul, map_mul] at h1
    have h2 : epsRp x * (epsRp y * epsRp x - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hx0
    · linear_combination h
  refine ⟨y * x, L.mul_mem_left y hxL, ?_, fun l _ hl => ?_⟩
  · change y * x * (y * x) = y * x
    calc y * x * (y * x) = y * (x * y * x) := by simp only [mul_assoc]
      _ = y * x := by rw [← hy]
  · rw [← socRp_eq]
    change epsRp l = 0
    have h2 : l = l * (1 - y * x) := by rw [mul_sub, mul_one, hl, sub_zero]
    rw [h2, map_mul, map_sub, map_one, map_mul, hyx, sub_self, mul_zero]

/-! ## The upper bound -/

theorem le_socX_of_le_ker {L : Ideal R_142} (hL : L ≤ RingHom.ker (toRp : R_142 →+* Rp)) :
    L ≤ socX := fun x hx => by
  have h : toRp x = 0 := hL hx
  exact mem_socX_of_augPair_eq_zero (congrArg Subtype.val h)

theorem globalDimension_R_142_le_two : globalDimension.{0} R_142 ≤ 2 := by
  refine globalDimension_le_two_of_ideal_of_surjective (π := (toRp : R_142 →+* Rp))
    toRp_surjective (fun L hL => ?_) Rp_hereditary
  have hle := le_socX_of_le_ker hL
  have : IsSemisimpleModule R_142 L :=
    IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact RegularSocleHereditary.projective_of_isSemisimpleModule_ideal isVonNeumannRegular_R_142 L

end R_142

/-- **`RING_000142` has cardinality `𝔠`** (`DIM_000003`): `R_93 ⊗_ℚ R_93` is spanned by the pure
tensors, so `#R_142 ≤ max ℵ₀ (𝔠 · 𝔠) = 𝔠`, and `R_93 ↪ R_142` (`ℚ`-modules are flat) with
`#R_93 = 𝔠`. -/
@[dart_ring_fact]
theorem R_142_card_eq : Cardinal.mk R_142 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · refine (CardFam.mk_tensorProduct_le ℚ R_93 R_93).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, R_93_card_eq,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum,
      max_eq_right Cardinal.aleph0_le_continuum]
  · rw [← R_93_card_eq]
    exact Cardinal.mk_le_of_injective (Algebra.TensorProduct.includeLeft_injective (S := ℚ)
      (A := R_93) (B := R_93) (algebraMap ℚ R_93).injective)

/-- **`DIM_000001` for `RING_000142`: `2`.**  Every nonzero ideal of `A = B ⊗_ℚ B` contains `C ⊗ C`;
a prime containing `C ⊗ C` contains `B ⊗ C` or `C ⊗ B` (as `(e₀ ⊗ 1) A (1 ⊗ e₀) ⊆ C ⊗ C`); an ideal
strictly above either contains the maximal ideal `ker (ε ⊗ ε)`.  The primes are therefore
`0 ⊊ B ⊗ C, C ⊗ B ⊊ ker (ε ⊗ ε)` (`R_142.ringClassicalKrullDim_eq_two`). -/
@[dart_ring_fact]
theorem R_142_krullDim_eq : ringClassicalKrullDim R_142 = 2 :=
  R_142.ringClassicalKrullDim_eq_two

/-- **`DIM_000007` left for `RING_000142`: `3`.**  Loewy layers `0 ⊊ C ⊗ C ⊊ ker (ε ⊗ ε) ⊊ A`. -/
@[dart_ring_fact]
theorem R_142_loewyLength_eq : loewyLengthLeft R_142 = 3 :=
  R_142.loewyLengthLeft_eq_three

/-- **`DIM_000007` right for `RING_000142`: `3`.** -/
@[dart_ring_fact]
theorem R_142_loewyLength_op_eq : loewyLengthLeft R_142ᵐᵒᵖ = 3 :=
  R_142.loewyLengthRight_eq_three

/-- `DIM_000004` (global dimension) of `RING_000142` on the left. -/
@[dart_ring_fact]
theorem R_142_globalDimension_eq : globalDimension.{0} R_142 = 2 :=
  le_antisymm R_142.globalDimension_R_142_le_two two_le_globalDimension_R_142

/-- `DIM_000004` (global dimension) of `RING_000142` on the right. -/
@[dart_ring_fact]
theorem R_142_globalDimension_op_eq : globalDimension.{0} R_142ᵐᵒᵖ = 1 := by
  refine le_antisymm ((globalDimension_le_one_iff R_142ᵐᵒᵖ).mpr DartLean.P_70_right_R_142) ?_
  have hns : ¬ IsSemisimpleRing R_142ᵐᵒᵖ := by
    rw [isSemisimpleRing_mulOpposite_iff]
    obtain ⟨I, hI⟩ := R_142.exists_not_projective_ideal
    exact fun h => hI (Module.projective_of_isSemisimpleRing R_142 I)
  refine one_le_of_not_le_zero fun hle => hns ?_
  exact (globalDimension_eq_zero_iff R_142ᵐᵒᵖ).mp
    (le_antisymm hle (zero_le_globalDimension R_142ᵐᵒᵖ))

end DartLean
