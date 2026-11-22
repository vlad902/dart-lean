module

public import DartLean.Slop.FreeAlgebra.SkewHNN
public import DartLean.Slop.Rings.R_56.ExistentiallyClosed
public import Mathlib.Algebra.Central.Defs

@[expose] public section

/-! # An existentially closed skew field over `F` has centre `F`

**Theorem** (P. M. Cohn, *Skew Fields: Theory of General Division Rings*, CUP 1995, §6.5: the
centre of an existentially closed skew field over `k` is `k`). If `D` is existentially closed over
`F` (`DartLean.IsExistentiallyClosed`), then `D` is central over `F`.

Proof. Let `z ∈ D` be central with `z ∉ F`. Take the tensor ring `T = D_F⟨t⟩` on the
`D`-bimodule `D ⊗_F D` (`DartLean.SkewHNN.bimod` with `P = F`) and its universal field of
fractions `E ⊇ D` (`DartLean.TensorRing.hasUniversalFieldOfFractions`). In `D ⊗_F D` we have
`z ⊗ 1 ≠ 1 ⊗ z`, so `z t ≠ t z` in `E`. Hence the system `(z x₀ - x₀ z) x₁ = 1` has a solution
in `E`, so also in `D`, where it reads `0 · x₁ = 1`.
-/

namespace DartLean.R_56

universe u

open MulOpposite SkewHNN

section Ext

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]

/-- For `z ∉ F`, the free extension `E = D_F(t)` has `z t ≠ t z`. -/
theorem exists_ext_not_commute {z : D} (hz : z ∉ Set.range (algebraMap F D)) :
    ∃ (E : Type u) (_ : DivisionRing E) (_ : Algebra F E) (e : D →ₐ[F] E) (t : E),
      e z * t ≠ t * e z := by
  classical
  set i : F →+* D := algebraMap F D with hi
  set M := bimod i i with hM
  obtain ⟨E, _, ι, hι⟩ := TensorRing.hasUniversalFieldOfFractions M
  let φ : F →+* E := (ι.comp (TensorRing.lamT M)).comp (algebraMap F D)
  have hcentT : ∀ f (r : TensorRing.T M),
      Commute (TensorRing.lamT M (algebraMap F D f)) r := by
    intro f r
    refine TensorRing.commute_lamT M _ (fun β => ?_) (fun k => Algebra.commutes f k) r
    refine bimod_δ_of_eq_smul i i (p := f) ?_
    refine toK_injective _ ?_
    rw [toK_lmul, toK_smul, MulOpposite.unop_op]
    change algebraMap F D f * _ = _ * algebraMap F D f
    rw [Algebra.commutes]
  have hφ : ∀ f z, φ f * z = z * φ f := by
    intro f
    let S : Subfield E :=
      { Subring.centralizer ({φ f} : Set E) with
        inv_mem' := fun z hz => by
          have hz' : φ f * z = z * φ f :=
            (Subring.mem_centralizer_iff.1 hz (φ f) (Set.mem_singleton _))
          refine Subring.mem_centralizer_iff.2 fun g hg => ?_
          rw [Set.mem_singleton_iff.1 hg]
          exact (Commute.inv_right₀ hz') }
    have hS : S = ⊤ := hι.subfield_eq_top fun r => by
      refine Subring.mem_centralizer_iff.2 fun g hg => ?_
      rw [Set.mem_singleton_iff.1 hg]
      change ι (TensorRing.lamT M (algebraMap F D f)) * ι r = ι r * ι (TensorRing.lamT M _)
      rw [← map_mul, ← map_mul, (hcentT f r).eq]
    intro z
    have hz : z ∈ S := hS ▸ Subfield.mem_top z
    exact Subring.mem_centralizer_iff.1 hz (φ f) (Set.mem_singleton _)
  let _ : Algebra F E := φ.toAlgebra' hφ
  refine ⟨E, inferInstance, inferInstance,
    { ι.comp (TensorRing.lamT M) with commutes' := fun f => rfl },
    ι (TensorRing.preT M (idx1 i)), ?_⟩
  intro h
  change ι (TensorRing.lamT M z) * ι _ = ι _ * ι (TensorRing.lamT M z) at h
  rw [← map_mul, ← map_mul] at h
  have h' := congrArg (TensorRing.toV M) (hι.injective h)
  rw [TensorRing.lamT_mul_preT, map_finsuppSum, TensorRing.toV_preT_mul_lamT] at h'
  -- coordinates: `δ z idx1 = single idx1 z`
  have hδ : ∀ γ, M.δ z (idx1 i) γ = if γ = idx1 i then z else 0 := by
    intro γ
    have := congrArg (fun v => v [γ]) h'
    simp only [TensorRing.toV_preT_mul_lamT, Finsupp.sum_apply, Finsupp.single_apply,
      List.cons.injEq, and_true] at this
    rw [Finsupp.sum_ite_self_eq'] at this
    rw [this]
    simp only [eq_comm]
  apply hz
  set r := (basis i).repr (lmul i z (basis i (idx1 i))) with hr
  have hr' : r = Finsupp.single (idx1 i) (r (idx1 i)) := by
    ext γ
    by_cases hγ : γ = idx1 i
    · subst hγ; simp
    · simp only [Finsupp.single_apply, Ne.symm hγ, ↓reduceIte]
      have := hδ γ
      simp only [hγ, ↓reduceIte] at this
      rw [bimod_δ] at this
      rw [← hr] at this
      have h0 : unop (r γ) = 0 := by
        have hinj : Function.Injective i := (algebraMap F D).injective
        exact hinj (by rw [this, map_zero])
      exact congrArg op h0
  refine ⟨unop (r (idx1 i)), ?_⟩
  have hb : lmul i z (basis i (idx1 i)) = r (idx1 i) • basis i (idx1 i) := by
    have e1 : lmul i z (basis i (idx1 i)) = (basis i).repr.symm r := by
      rw [hr, LinearEquiv.symm_apply_apply]
    rw [e1]
    conv_lhs => rw [hr']
    rw [Module.Basis.repr_symm_single]
  have := congrArg (toK i) hb
  rw [toK_lmul, toK_smul, basis_idx1, toK_ofK, mul_one, one_mul] at this
  exact this.symm

end Ext

/-- **An existentially closed skew field over `F` has centre `F`** (Cohn, *Skew Fields*, §6.5). -/
theorem isCentral_of_isExistentiallyClosed {F D : Type u} [Field F] [DivisionRing D]
    [Algebra F D] (hec : IsExistentiallyClosed F D) : Algebra.IsCentral F D := by
  classical
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  rw [Algebra.mem_bot]
  by_contra hzF
  obtain ⟨E, _, _, e, t, ht⟩ := exists_ext_not_commute (F := F) hzF
  let V : Type u := D ⊕ Fin 2
  let X : V → FreeAlgebra F V := FreeAlgebra.ι F
  let p : FreeAlgebra F V :=
    (X (Sum.inl z) * X (Sum.inr 0) - X (Sum.inr 0) * X (Sum.inl z)) * X (Sum.inr 1) - 1
  obtain ⟨y, hy⟩ := hec 2 {p} ⟨E, inferInstance, inferInstance, e,
    ![t, (e z * t - t * e z)⁻¹], by
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      simp only [p, X, map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr ht), sub_self]⟩
  have := hy p (Finset.mem_singleton_self _)
  simp only [p, X, map_sub, map_mul, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
    Sum.elim_inr, id] at this
  rw [hz (y 0), sub_self, zero_mul, zero_sub, neg_eq_zero] at this
  exact one_ne_zero this

end DartLean.R_56
