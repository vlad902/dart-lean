module

public import DartLean.Slop.FreeAlgebra.TensorRing

@[expose] public section

/-!
# HNN extensions of skew fields

**Theorem** (P. M. Cohn, *Skew Fields: Theory of General Division Rings*, CUP 1995, Thm. 5.5.1,
first proof). Let `K` be a skew field and `i, j : P → K` two embeddings of a skew field `P`, all
over a central subfield `F`. Then `K` embeds, over `F`, in a skew field `E` containing an element
`t ≠ 0` with `i(p) t = t j(p)` for all `p ∈ P`, i.e. `t⁻¹ i(p) t = j(p)`.

Cohn's proof: take the `K`-bimodule `K ⊗_P K`. Its first factor is a right `P`-module via `i`
and its second a left `P`-module via `j`. With `t = 1 ⊗ 1` it satisfies `i(p) t = t j(p)`. The
tensor ring on it satisfies the weak algorithm, so it is a fir and has a universal field of
fractions `E`.

Here `K ⊗_P K` is presented as a `DartLean.RightFreeBimod`. Choose a right `P`-basis `(e_β)` of `K`
through `i` containing `e_{β₀} = 1` (`Basis.extend` over `Pᵐᵒᵖ`). Then `K ⊗_P K` is free as a right
`K`-module on `m_β = e_β ⊗ 1`, with `k · m_β = ∑_γ m_γ · j(coord_γ(k e_β))`, and `t = m_{β₀}`.
The ring is `DartLean.TensorRing.T`, and its universal field of fractions comes from
`DartLean.TensorRing.hasUniversalFieldOfFractions`.

`F` is central in `E` because the centralizer of `F` in `E` is a subfield containing the image of
the tensor ring, and the universal field of fractions is epic.
-/

namespace DartLean

universe u

namespace SkewHNN

open MulOpposite

variable {K P : Type u} [DivisionRing K] [DivisionRing P] (i : P →+* K)

/-- `K` as a right `P`-vector space through `i`, encoded as a left `Pᵐᵒᵖ`-module. -/
def RMod (_i : P →+* K) : Type u := K

instance : AddCommGroup (RMod i) := inferInstanceAs (AddCommGroup K)

/-- The identity `RMod i → K`. -/
def toK (x : RMod i) : K := x

/-- The identity `K → RMod i`. -/
def ofK (x : K) : RMod i := x

@[simp] theorem toK_ofK (x : K) : toK i (ofK i x) = x := rfl
@[simp] theorem ofK_toK (x : RMod i) : ofK i (toK i x) = x := rfl
@[simp] theorem toK_add (x y : RMod i) : toK i (x + y) = toK i x + toK i y := rfl
@[simp] theorem toK_zero : toK i (0 : RMod i) = 0 := rfl

theorem toK_injective : Function.Injective (toK i) := fun _ _ h => h

instance : Module Pᵐᵒᵖ (RMod i) where
  smul p x := ofK i (toK i x * i (unop p))
  one_smul x := by
    change ofK i (toK i x * i (unop 1)) = x
    rw [unop_one, map_one, mul_one, ofK_toK]
  mul_smul p q x := by
    change ofK i (toK i x * i (unop (p * q))) = ofK i (toK i x * i (unop q) * i (unop p))
    rw [unop_mul, map_mul, mul_assoc]
  smul_zero p := by
    change ofK i (0 * _) = 0
    rw [zero_mul]
    rfl
  smul_add p x y := by
    change ofK i ((toK i x + toK i y) * _) = ofK i (toK i x * _) + ofK i (toK i y * _)
    rw [add_mul]
    rfl
  add_smul p q x := by
    change ofK i (toK i x * i (unop (p + q))) = ofK i (toK i x * i (unop p)) + ofK i (toK i x * i (unop q))
    rw [unop_add, map_add, mul_add]
    rfl
  zero_smul x := by
    change ofK i (toK i x * i (unop 0)) = 0
    rw [unop_zero, map_zero, mul_zero]
    rfl

theorem toK_smul (p : Pᵐᵒᵖ) (x : RMod i) : toK i (p • x) = toK i x * i (unop p) := rfl

theorem linearIndepOn_one : LinearIndepOn Pᵐᵒᵖ id ({ofK i 1} : Set (RMod i)) :=
  LinearIndepOn.singleton (by
    change (1 : K) ≠ 0
    exact one_ne_zero)

/-- The index set of the right `P`-basis of `K`. -/
abbrev Idx : Type u := (linearIndepOn_one i).extend (Set.subset_univ _)

/-- A right `P`-basis of `K` through `i` containing `1`. -/
noncomputable def basis : Module.Basis (Idx i) Pᵐᵒᵖ (RMod i) := Module.Basis.extend _

/-- The basis index of `1`. -/
def idx1 : Idx i := ⟨ofK i 1, (linearIndepOn_one i).subset_extend _ (Set.mem_singleton _)⟩

theorem basis_apply (β : Idx i) : basis i β = (β : RMod i) := by
  rw [basis, Module.Basis.coe_extend]

theorem basis_idx1 : basis i (idx1 i) = ofK i 1 := by rw [basis_apply]; rfl

/-- Left multiplication by `k ∈ K` is right `P`-linear. -/
def lmul (k : K) : RMod i →ₗ[Pᵐᵒᵖ] RMod i where
  toFun x := ofK i (k * toK i x)
  map_add' x y := by
    change ofK i (k * (toK i x + toK i y)) = ofK i (k * toK i x) + ofK i (k * toK i y)
    rw [mul_add]
    rfl
  map_smul' p x := by
    change ofK i (k * (toK i x * i (unop p))) = ofK i (k * toK i x * i (unop p))
    rw [mul_assoc]

theorem toK_lmul (k : K) (x : RMod i) : toK i (lmul i k x) = k * toK i x := rfl

theorem unop_repr_lmul (k : K) (x : RMod i) (γ : Idx i) :
    unop ((basis i).repr (lmul i k x) γ) =
      ((basis i).repr x).sum fun d q => unop ((basis i).repr (lmul i k (basis i d)) γ) * unop q := by
  conv_lhs => rw [← (basis i).linearCombination_repr x, Finsupp.linearCombination_apply]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum, Finset.unop_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, unop_mul]

variable (j : P →+* K)

/-- The bimodule `K ⊗_P K` (first factor through `i`, second through `j`), free as a right
`K`-module on `m_β = e_β ⊗ 1`: `k · m_β = ∑_γ m_γ · j(coord_γ(k e_β))`. -/
noncomputable def bimod : RightFreeBimod K (Idx i) where
  δ k β := Finsupp.mapRange (fun q => j (unop q)) (by simp)
    ((basis i).repr (lmul i k (basis i β)))
  δ_add k k' β := by
    have : lmul i (k + k') = lmul i k + lmul i k' := by
      ext x
      refine toK_injective i ?_
      rw [LinearMap.add_apply, toK_add, toK_lmul, toK_lmul, toK_lmul, add_mul]
    rw [this, LinearMap.add_apply, map_add]
    exact Finsupp.mapRange_add (fun a b => by simp only [unop_add, map_add]) _ _
  δ_one β := by
    have : lmul i 1 (basis i β) = basis i β := toK_injective i (by rw [toK_lmul, one_mul])
    rw [this, Module.Basis.repr_self, Finsupp.mapRange_single, unop_one, map_one]
  δ_mul k k' β γ := by
    have hmul : lmul i (k * k') (basis i β) = lmul i k (lmul i k' (basis i β)) :=
      toK_injective i (by rw [toK_lmul, toK_lmul, toK_lmul, mul_assoc])
    rw [Finsupp.mapRange_apply, hmul, unop_repr_lmul, Finsupp.sum_mapRange_index (by simp),
      map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_mul, Finsupp.mapRange_apply]

theorem bimod_δ (k : K) (β : Idx i) (γ : Idx i) :
    (bimod i j).δ k β γ = j (unop ((basis i).repr (lmul i k (basis i β)) γ)) := rfl

theorem bimod_δ_of_eq_smul {k : K} {β : Idx i} {p : P}
    (h : lmul i k (basis i β) = op p • basis i β) :
    (bimod i j).δ k β = Finsupp.single β (j p) := by
  simp only [bimod]
  rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.mapRange_single, unop_op]

/-- `i(p) · m_{β₀} = m_{β₀} · j(p)`: the stable letter `t = m_{β₀}` conjugates `i` into `j`. -/
theorem bimod_δ_idx1 (p : P) : (bimod i j).δ (i p) (idx1 i) = Finsupp.single (idx1 i) (j p) := by
  refine bimod_δ_of_eq_smul i j (toK_injective i ?_)
  rw [basis_idx1, toK_lmul, toK_smul, toK_ofK, mul_one, one_mul, unop_op]

end SkewHNN

open SkewHNN in
/-- **HNN extensions of skew fields** (Cohn, *Skew Fields*, Thm. 5.5.1). Given embeddings
`i, j : P → K` of skew fields over a central subfield `F`, there are a skew field `E ⊇ K` over `F`
and `t ≠ 0` in `E` with `i(p) t = t j(p)`, i.e. `t⁻¹ i(p) t = j(p)`, for all `p ∈ P`. -/
theorem exists_hnn {F : Type u} [Field F] {K P : Type u} [DivisionRing K] [Algebra F K]
    [DivisionRing P] [Algebra F P] (i j : P →ₐ[F] K) :
    ∃ (E : Type u) (_ : DivisionRing E) (_ : Algebra F E) (e : K →ₐ[F] E) (t : E),
      t ≠ 0 ∧ ∀ p, e (i p) * t = t * e (j p) := by
  classical
  set M := bimod (i : P →+* K) (j : P →+* K) with hM
  obtain ⟨E, _, ι, hι⟩ := TensorRing.hasUniversalFieldOfFractions M
  let φ : F →+* E := (ι.comp (TensorRing.lamT M)).comp (algebraMap F K)
  have hcentT : ∀ f (r : TensorRing.T M),
      Commute (TensorRing.lamT M (algebraMap F K f)) r := by
    intro f r
    refine TensorRing.commute_lamT M _ (fun β => ?_) (fun k => Algebra.commutes f k) r
    refine bimod_δ_of_eq_smul (i : P →+* K) (j : P →+* K) (p := algebraMap F P f) ?_ |>.trans ?_
    · refine toK_injective _ ?_
      rw [toK_lmul, toK_smul, MulOpposite.unop_op]
      change algebraMap F K f * _ = _ * i (algebraMap F P f)
      rw [AlgHom.commutes, Algebra.commutes]
    · change Finsupp.single β (j (algebraMap F P f)) = _
      rw [AlgHom.commutes]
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
      change ι (TensorRing.lamT M (algebraMap F K f)) * ι r = ι r * ι (TensorRing.lamT M _)
      rw [← map_mul, ← map_mul, (hcentT f r).eq]
    intro z
    have hz : z ∈ S := hS ▸ Subfield.mem_top z
    exact Subring.mem_centralizer_iff.1 hz (φ f) (Set.mem_singleton _)
  let _ : Algebra F E := φ.toAlgebra' hφ
  refine ⟨E, inferInstance, inferInstance,
    { ι.comp (TensorRing.lamT M) with commutes' := fun f => rfl },
    ι (TensorRing.preT M (idx1 (i : P →+* K))), ?_, ?_⟩
  · intro h
    have h0 : TensorRing.preT M (idx1 (i : P →+* K)) = 0 :=
      hι.injective (h.trans (map_zero ι).symm)
    have := congrArg (TensorRing.toV M) h0
    rw [TensorRing.toV_preT, map_zero] at this
    exact one_ne_zero (Finsupp.single_eq_zero.1 this)
  · intro p
    change ι (TensorRing.lamT M (i p)) * ι _ = ι _ * ι (TensorRing.lamT M (j p))
    rw [← map_mul, ← map_mul, TensorRing.lamT_mul_preT]
    change ι ((M.δ ((i : P →+* K) p) (idx1 (i : P →+* K))).sum fun γ d =>
      TensorRing.preT M γ * TensorRing.lamT M d) = _
    have hδ : M.δ ((i : P →+* K) p) (idx1 (i : P →+* K)) = Finsupp.single _ ((j : P →+* K) p) :=
      bimod_δ_idx1 _ _ p
    rw [hδ, Finsupp.sum_single_index (by rw [map_zero, mul_zero])]
    rfl

end DartLean
