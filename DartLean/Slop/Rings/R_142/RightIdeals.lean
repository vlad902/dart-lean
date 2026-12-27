module

public import DartLean.Slop.Modules.CountablyGeneratedModule
public import DartLean.Slop.Modules.DualTensorSeparating
public import DartLean.Slop.Regular.EndVonNeumannRegular
public import DartLean.Slop.Regular.RightIdealSummand
public import DartLean.Slop.Rings.R_142.KaplanskyIdeal
public import DartLean.Slop.Rings.R_93.Structure

@[expose] public section

namespace DartLean

open scoped TensorProduct
open TensorProduct Module

/-! # The right ideals of `RING_000142` (Kaplansky's Lemmas 2, 3, 4)

Write `V = ℕ →₀ ℚ`, `C = Soc(End_ℚ V)` the finite-rank endomorphisms, `B = R_93 = ℚ·1 ⊕ C` and
`A = R_142 = B ⊗_ℚ B`.  This file proves the two inputs to Kaplansky's Lemma 1
(`DartLean/Slop/Regular/RegularCountablyGenerated.lean`) for `A`:

* `countablyGeneratedSubmodules_R_142` — every **right** ideal of `A` (i.e. every
  `Submodule R_142ᵐᵒᵖ R_142`) is countably generated;
* `isVonNeumannRegular_R_142` — `A` is von Neumann regular.

Both are read off a filtration of `A` by the two-sided ideals

  `0 ⊆ J = C ⊗ C ⊆ K = B ⊗ C ⊆ L = ker(ε ⊗ ε) ⊆ A`

whose four layers are, as right `A`-modules, **semisimple and countably generated**: `J` is the sum
of the countably many *simple* right ideals `(eᵢ ⊗ eⱼ)A`, `K/J` of the `(1 ⊗ eⱼ)A`, `L/K` of the
`(eᵢ ⊗ 1)A`, and `A/L ≅ ℚ` is simple.  Here `eᵢ = R_93.coordElt i` are the coordinate rank-one
idempotents.  Countable generation then propagates up the filtration by
`CountablyGeneratedBelow.step` (Kaplansky's Lemma 2), and regularity by the Brown–McCoy identity
`exists_mul_mul_eq_self_of_sub`.
-/

namespace R_93

/-! ## Rank-one elements of `R_93` -/

theorem toEnd_smul (c : ℚ) (x : R_93) : R_93.toEnd (c • x) = c • R_93.toEnd x := rfl

/-- `rankOneElt` is `ℚ`-bilinear in the functional and the vector. -/
noncomputable def rankOneB : ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) →ₗ[ℚ] R_93 where
  toFun φ :=
    { toFun := fun v => rankOneElt φ v
      map_add' := fun v w => by
        refine R_93.toEnd_injective ?_
        rw [map_add, toEnd_rankOneElt, toEnd_rankOneElt, toEnd_rankOneElt]
        exact LinearMap.ext fun x => by simp [smul_add]
      map_smul' := fun c v => by
        refine R_93.toEnd_injective ?_
        rw [RingHom.id_apply, toEnd_smul, toEnd_rankOneElt, toEnd_rankOneElt]
        exact LinearMap.ext fun x => by
          simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
          exact smul_comm (φ x) c v }
  map_add' := fun φ ψ => by
    refine LinearMap.ext fun v => R_93.toEnd_injective ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, toEnd_rankOneElt]
    exact LinearMap.ext fun x => by
      simp only [LinearMap.smulRight_apply, LinearMap.add_apply, add_smul]
  map_smul' := fun c φ => by
    refine LinearMap.ext fun v => R_93.toEnd_injective ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      toEnd_smul, toEnd_rankOneElt]
    exact LinearMap.ext fun x => by
      simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
        mul_smul]

@[simp] theorem rankOneB_apply (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (v : ℕ →₀ ℚ) :
    rankOneB φ v = rankOneElt φ v := rfl

/-- `(φ ⊗ v) · b = (φ ∘ b) ⊗ v`. -/
theorem rankOneElt_mul (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (v : ℕ →₀ ℚ) (b : R_93) :
    rankOneElt φ v * b = rankOneElt (φ ∘ₗ R_93.toEnd b) v := by
  refine R_93.toEnd_injective (LinearMap.ext fun x => ?_)
  rw [map_mul, toEnd_rankOneElt, toEnd_rankOneElt]
  rfl

/-- `b · (φ ⊗ v) = φ ⊗ (b v)`. -/
theorem mul_rankOneElt (b : R_93) (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (v : ℕ →₀ ℚ) :
    b * rankOneElt φ v = rankOneElt φ (R_93.toEnd b v) := by
  refine R_93.toEnd_injective (LinearMap.ext fun x => ?_)
  rw [map_mul, toEnd_rankOneElt, toEnd_rankOneElt]
  simp

theorem rankOneElt_mul_rankOneElt (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (v : ℕ →₀ ℚ)
    (α : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (u : ℕ →₀ ℚ) :
    rankOneElt φ v * rankOneElt α u = rankOneElt (φ u • α) v := by
  rw [rankOneElt_mul]
  congr 1
  exact LinearMap.ext fun x => by simp [mul_comm]

theorem coordElt_eq (i : ℕ) : coordElt i = rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) (Finsupp.single i 1) := rfl

theorem coordElt_mul_rankOneElt_single (j : ℕ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
    coordElt j * rankOneElt ψ (Finsupp.single j 1) = rankOneElt ψ (Finsupp.single j 1) := by
  rw [coordElt_mul_rankOneElt]
  simp

theorem coordElt_mul_coordElt_self (i : ℕ) : coordElt i * coordElt i = coordElt i :=
  coordElt_mul_rankOneElt_single i _

theorem coordElt_mul_coordElt_of_ne {i j : ℕ} (h : i ≠ j) : coordElt i * coordElt j = 0 := by
  rw [coordElt_eq j, coordElt_mul_rankOneElt]
  have hz : (Finsupp.single j (1 : ℚ)) i = 0 := by
    rw [Finsupp.single_apply, ite_eq_right (fun hh : i = j => h hh)]
  rw [hz, zero_smul, rankOneElt_zero_left]

/-- A rank-one map is the finite sum of its coordinate pieces. -/
theorem rankOneElt_eq_sum (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (w : ℕ →₀ ℚ) :
    rankOneElt ψ w = ∑ j ∈ w.support, w j • rankOneElt ψ (Finsupp.single j 1) := by
  have hw : w = ∑ j ∈ w.support, w j • Finsupp.single j (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single w]
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  calc rankOneElt ψ w = rankOneB ψ w := rfl
    _ = rankOneB ψ (∑ j ∈ w.support, w j • Finsupp.single j (1 : ℚ)) := by rw [← hw]
    _ = ∑ j ∈ w.support, w j • rankOneElt ψ (Finsupp.single j 1) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, rankOneB_apply]

/-- **Elements of the socle of `R_93` are von Neumann regular in `R_93`.** -/
theorem exists_mul_mul_eq_self_of_toQ_eq_zero {z : R_93} (hz : R_93.toQ z = 0) :
    ∃ y : R_93, z * y * z = z := by
  obtain ⟨g, hg⟩ := EndVNR.isVonNeumannRegular_moduleEnd (K := ℚ) (V := ℕ →₀ ℚ) (R_93.toEnd z)
  have hfin : R_93.toEnd z ∈ R_58S := toQ_eq_zero_iff.mp hz
  have hfg : (LinearMap.range (g * R_93.toEnd z * g)).FG := by
    refine Submodule.FG.of_le (Submodule.FG.map g (mem_R_58S.mp hfin)) ?_
    rw [show g * R_93.toEnd z * g = g ∘ₗ (R_93.toEnd z ∘ₗ g) from rfl, LinearMap.range_comp]
    exact Submodule.map_mono (LinearMap.range_comp_le_range _ _)
  refine ⟨⟨g * R_93.toEnd z * g, R_58S_le_R_93Sub (mem_R_58S.mpr hfg)⟩, R_93.toEnd_injective ?_⟩
  have key : R_93.toEnd z * g * R_93.toEnd z = R_93.toEnd z := hg.symm
  change R_93.toEnd z * (g * R_93.toEnd z * g) * R_93.toEnd z = R_93.toEnd z
  have e1 : R_93.toEnd z * (g * R_93.toEnd z * g) * R_93.toEnd z
      = (R_93.toEnd z * g * R_93.toEnd z) * g * R_93.toEnd z := by noncomm_ring
  rw [e1, key, key]

/-- The finite-rank idempotent `f n = e₀ + ⋯ + e_{n-1}` (projection onto the first `n`
coordinates). -/
noncomputable def fElt (n : ℕ) : R_93 := ∑ i ∈ Finset.range n, coordElt i

theorem fElt_mul_coordElt {i n : ℕ} (h : i < n) : fElt n * coordElt i = coordElt i := by
  rw [fElt, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · exact coordElt_mul_coordElt_self i
  · intro k _ hk
    exact coordElt_mul_coordElt_of_ne hk
  · intro hno
    exact absurd (Finset.mem_range.mpr h) hno

theorem fElt_mul_fElt (n : ℕ) : fElt n * fElt n = fElt n := by
  conv_rhs => rw [fElt]
  rw [fElt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => fElt_mul_coordElt (Finset.mem_range.mp hi)

theorem toQ_fElt (n : ℕ) : R_93.toQ (fElt n) = 0 := by
  rw [fElt, map_sum]
  exact Finset.sum_eq_zero fun i _ => toQ_coordElt i

end R_93

namespace R_142

/-! ## The three two-sided ideals `J ⊆ K ⊆ L` of `A = R_142`, as right ideals -/

/-- The second counit `a ⊗ b ↦ (toQ a) · b`. -/
noncomputable def counit' : R_142 →ₐ[ℚ] R_93 :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℚ R_93).comp R_93.toQ) (AlgHom.id ℚ R_93)
    (fun x y => Algebra.commutes (R_93.toQ x) y)

theorem counit'_tmul (a b : R_93) : counit' (a ⊗ₜ[ℚ] b) = algebraMap ℚ R_93 (R_93.toQ a) * b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The augmentation `A ↠ ℚ`, `a ⊗ b ↦ (toQ a)(toQ b)`. -/
noncomputable def aug : R_142 →ₐ[ℚ] ℚ := R_93.toQ.comp R_142.counit

theorem aug_tmul (a b : R_93) : aug (a ⊗ₜ[ℚ] b) = R_93.toQ a * R_93.toQ b := by
  rw [aug, AlgHom.comp_apply, R_142.counit_tmul, map_mul, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem toQ_counit' (z : R_142) : R_93.toQ (counit' z) = aug z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      rw [counit'_tmul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        aug_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- `J = C ⊗ C`, as a right ideal. -/
noncomputable def Jr : Submodule R_142ᵐᵒᵖ R_142 :=
  rightKer (R_142.counit : R_142 →ₐ[ℚ] R_93).toRingHom ⊓
    rightKer (counit' : R_142 →ₐ[ℚ] R_93).toRingHom

/-- `K = B ⊗ C = ker(counit)`, as a right ideal. -/
noncomputable def Kr : Submodule R_142ᵐᵒᵖ R_142 :=
  rightKer (R_142.counit : R_142 →ₐ[ℚ] R_93).toRingHom

/-- `L = ker(ε ⊗ ε)`, as a right ideal. -/
noncomputable def Lr : Submodule R_142ᵐᵒᵖ R_142 := rightKer (aug : R_142 →ₐ[ℚ] ℚ).toRingHom

theorem mem_Kr {z : R_142} : z ∈ Kr ↔ R_142.counit z = 0 := Iff.rfl
theorem mem_Lr {z : R_142} : z ∈ Lr ↔ aug z = 0 := Iff.rfl
theorem mem_Jr {z : R_142} : z ∈ Jr ↔ R_142.counit z = 0 ∧ counit' z = 0 := Iff.rfl

theorem Jr_le_Kr : Jr ≤ Kr := inf_le_left

theorem Kr_le_Lr : Kr ≤ Lr := by
  intro z hz
  rw [mem_Lr, aug, AlgHom.comp_apply, mem_Kr.mp hz, map_zero]

/-- The coordinate idempotents of `A`. -/
noncomputable def Pelt (i j : ℕ) : R_142 := R_93.coordElt i ⊗ₜ[ℚ] R_93.coordElt j
noncomputable def Q'elt (i : ℕ) : R_142 := R_93.coordElt i ⊗ₜ[ℚ] (1 : R_93)
noncomputable def Eelt (n : ℕ) : R_142 := R_93.fElt n ⊗ₜ[ℚ] R_93.fElt n

/-! ### The "everything is a `b ⊗ c` modulo a counit" lemmas -/

theorem sub_includeLeft_counit_mem (N : AddSubgroup R_142)
    (hN : ∀ b c : R_93, R_93.toQ c = 0 → b ⊗ₜ[ℚ] c ∈ N) (z : R_142) :
    z - R_142.includeLeft (R_142.counit z) ∈ N := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      have h1 : R_142.includeLeft (R_142.counit (a ⊗ₜ[ℚ] b))
          = a ⊗ₜ[ℚ] (algebraMap ℚ R_93 (R_93.toQ b)) := by
        rw [R_142.counit_tmul]
        change (a * algebraMap ℚ R_93 (R_93.toQ b)) ⊗ₜ[ℚ] (1 : R_93) = _
        rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.algebraMap_eq_smul_one]
      rw [h1, ← TensorProduct.tmul_sub]
      refine hN a _ ?_
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  | add x y hx hy =>
      have key : ∀ u v : R_142, u + v - R_142.includeLeft (R_142.counit (u + v))
          = (u - R_142.includeLeft (R_142.counit u)) +
            (v - R_142.includeLeft (R_142.counit v)) := by
        intro u v; rw [map_add, map_add]; abel
      rw [key]
      exact N.add_mem hx hy

theorem sub_includeRight_counit'_mem (N : AddSubgroup R_142)
    (hN : ∀ c b : R_93, R_93.toQ c = 0 → c ⊗ₜ[ℚ] b ∈ N) (z : R_142) :
    z - R_142.includeRight (counit' z) ∈ N := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      have h1 : R_142.includeRight (counit' (a ⊗ₜ[ℚ] b))
          = (algebraMap ℚ R_93 (R_93.toQ a)) ⊗ₜ[ℚ] b := by
        rw [counit'_tmul]
        change (1 : R_93) ⊗ₜ[ℚ] (algebraMap ℚ R_93 (R_93.toQ a) * b) = _
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      rw [h1, ← TensorProduct.sub_tmul]
      refine hN _ b ?_
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  | add x y hx hy =>
      have key : ∀ u v : R_142, u + v - R_142.includeRight (counit' (u + v))
          = (u - R_142.includeRight (counit' u)) + (v - R_142.includeRight (counit' v)) := by
        intro u v; rw [map_add, map_add]; abel
      rw [key]
      exact N.add_mem hx hy

/-! ### Socle elements decompose into coordinate rank-ones -/

theorem tmul_socle_mem (N : Submodule R_142ᵐᵒᵖ R_142) (x : R_93)
    (h : ∀ (j : ℕ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ),
      x ⊗ₜ[ℚ] R_93.rankOneElt ψ (Finsupp.single j 1) ∈ N)
    {c : R_93} (hc : R_93.toQ c = 0) : x ⊗ₜ[ℚ] c ∈ N := by
  obtain ⟨n, ψ, w, hsum⟩ := R_93.exists_sum_rankOneElt (R_93.toQ_eq_zero_iff.mp hc)
  rw [hsum, TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [R_93.rankOneElt_eq_sum, TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [TensorProduct.tmul_smul]
  exact Submodule.op_algebra_smul_mem N _ (h j (ψ k))

theorem socle_tmul_mem (N : Submodule R_142ᵐᵒᵖ R_142) (y : R_93)
    (h : ∀ (i : ℕ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ),
      R_93.rankOneElt ψ (Finsupp.single i 1) ⊗ₜ[ℚ] y ∈ N)
    {c : R_93} (hc : R_93.toQ c = 0) : c ⊗ₜ[ℚ] y ∈ N := by
  obtain ⟨n, ψ, w, hsum⟩ := R_93.exists_sum_rankOneElt (R_93.toQ_eq_zero_iff.mp hc)
  rw [hsum, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [R_93.rankOneElt_eq_sum, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← TensorProduct.smul_tmul']
  exact Submodule.op_algebra_smul_mem N _ (h j (ψ k))

/-! ### The three layers are generated by the coordinate idempotents -/

theorem tmul_rankOne_mem_rIdeal_Qelt (b : R_93) (j : ℕ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
    b ⊗ₜ[ℚ] R_93.rankOneElt ψ (Finsupp.single j 1) ∈ rIdeal (DartLean.R_142.gElt j) := by
  refine mem_rIdeal.mpr ⟨b ⊗ₜ[ℚ] R_93.rankOneElt ψ (Finsupp.single j 1), ?_⟩
  rw [DartLean.R_142.gElt, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    R_93.coordElt_mul_rankOneElt_single]

theorem rankOne_tmul_mem_rIdeal_Q'elt (b : R_93) (i : ℕ) (ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
    R_93.rankOneElt ψ (Finsupp.single i 1) ⊗ₜ[ℚ] b ∈ rIdeal (Q'elt i) := by
  refine mem_rIdeal.mpr ⟨R_93.rankOneElt ψ (Finsupp.single i 1) ⊗ₜ[ℚ] b, ?_⟩
  rw [Q'elt, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    R_93.coordElt_mul_rankOneElt_single]

theorem rankOne_tmul_rankOne_mem_rIdeal_Pelt (i j : ℕ) (φ ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
    R_93.rankOneElt φ (Finsupp.single i 1) ⊗ₜ[ℚ] R_93.rankOneElt ψ (Finsupp.single j 1)
      ∈ rIdeal (Pelt i j) := by
  refine mem_rIdeal.mpr ⟨R_93.rankOneElt φ (Finsupp.single i 1) ⊗ₜ[ℚ]
    R_93.rankOneElt ψ (Finsupp.single j 1), ?_⟩
  rw [Pelt, Algebra.TensorProduct.tmul_mul_tmul, R_93.coordElt_mul_rankOneElt_single,
    R_93.coordElt_mul_rankOneElt_single]

theorem tmul_socle_mem_Kgen {b c : R_93} (hc : R_93.toQ c = 0) :
    b ⊗ₜ[ℚ] c ∈ ⨆ j, rIdeal (DartLean.R_142.gElt j) :=
  tmul_socle_mem _ b (fun j ψ => (le_iSup (fun j => rIdeal (DartLean.R_142.gElt j)) j)
    (tmul_rankOne_mem_rIdeal_Qelt b j ψ)) hc

theorem socle_tmul_mem_Lgen {c b : R_93} (hc : R_93.toQ c = 0) :
    c ⊗ₜ[ℚ] b ∈ ⨆ i, rIdeal (Q'elt i) :=
  socle_tmul_mem _ b (fun i ψ => (le_iSup (fun i => rIdeal (Q'elt i)) i)
    (rankOne_tmul_mem_rIdeal_Q'elt b i ψ)) hc

theorem socle_tmul_socle_mem_Jgen {c c' : R_93} (hc : R_93.toQ c = 0) (hc' : R_93.toQ c' = 0) :
    c ⊗ₜ[ℚ] c' ∈ ⨆ p : ℕ × ℕ, rIdeal (Pelt p.1 p.2) := by
  refine socle_tmul_mem _ c' (fun i φ => ?_) hc
  refine tmul_socle_mem _ _ (fun j ψ => ?_) hc'
  exact (le_iSup (fun p : ℕ × ℕ => rIdeal (Pelt p.1 p.2)) (i, j))
    (rankOne_tmul_rankOne_mem_rIdeal_Pelt i j φ ψ)

theorem Kr_eq_iSup : Kr = ⨆ j, rIdeal (DartLean.R_142.gElt j) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    have h := sub_includeLeft_counit_mem (⨆ j, rIdeal (DartLean.R_142.gElt j)).toAddSubgroup
      (fun b c hc => tmul_socle_mem_Kgen hc) z
    rwa [mem_Kr.mp hz, map_zero, sub_zero] at h
  · refine iSup_le fun j => rIdeal_le_iff.mpr ?_
    rw [mem_Kr, DartLean.R_142.gElt, R_142.counit_tmul, R_93.toQ_coordElt, map_zero, mul_zero]

theorem Jr_eq_iSup : Jr = ⨆ p : ℕ × ℕ, rIdeal (Pelt p.1 p.2) := by
  classical
  refine le_antisymm ?_ ?_
  · intro z hz
    set N₀ : Submodule R_142ᵐᵒᵖ R_142 := ⨆ p : ℕ × ℕ, rIdeal (Pelt p.1 p.2) with hN₀
    let N₁ : AddSubgroup R_142 :=
      { carrier := {z : R_142 | z - R_142.includeRight (counit' z) ∈ N₀}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq] at *
          have key : ∀ u v : R_142, u + v - R_142.includeRight (counit' (u + v))
              = (u - R_142.includeRight (counit' u)) + (v - R_142.includeRight (counit' v)) := by
            intro u v; rw [map_add, map_add]; abel
          rw [key]
          exact N₀.add_mem hx hy
        zero_mem' := by simp
        neg_mem' := by
          intro x hx
          simp only [Set.mem_ofPred_eq] at *
          have key : ∀ u : R_142, -u - R_142.includeRight (counit' (-u))
              = -(u - R_142.includeRight (counit' u)) := by
            intro u; rw [map_neg, map_neg]; abel
          rw [key]
          exact N₀.neg_mem hx }
    have hgen : ∀ b c : R_93, R_93.toQ c = 0 → b ⊗ₜ[ℚ] c ∈ N₁ := by
      intro b c hc
      have key : ∀ u : R_142, u - R_142.includeRight (counit' u) ∈ N₀ → u ∈ N₁ := fun u h => h
      refine key _ ?_
      have h1 : R_142.includeRight (counit' (b ⊗ₜ[ℚ] c))
          = (algebraMap ℚ R_93 (R_93.toQ b)) ⊗ₜ[ℚ] c := by
        rw [counit'_tmul]
        change (1 : R_93) ⊗ₜ[ℚ] (algebraMap ℚ R_93 (R_93.toQ b) * c) = _
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      rw [h1, ← TensorProduct.sub_tmul]
      refine socle_tmul_socle_mem_Jgen ?_ hc
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have h := sub_includeLeft_counit_mem N₁ hgen z
    rw [(mem_Jr.mp hz).1, map_zero, sub_zero] at h
    have h2 : z - R_142.includeRight (counit' z) ∈ N₀ := h
    rwa [(mem_Jr.mp hz).2, map_zero, sub_zero] at h2
  · refine iSup_le fun p => rIdeal_le_iff.mpr ?_
    refine ⟨?_, ?_⟩
    · change R_142.counit (Pelt p.1 p.2) = 0
      rw [Pelt, R_142.counit_tmul, R_93.toQ_coordElt, map_zero, mul_zero]
    · change counit' (Pelt p.1 p.2) = 0
      rw [Pelt, counit'_tmul, R_93.toQ_coordElt, map_zero, zero_mul]

theorem Lr_eq_sup : Lr = Kr ⊔ ⨆ i, rIdeal (Q'elt i) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    have h := sub_includeRight_counit'_mem (⨆ i, rIdeal (Q'elt i)).toAddSubgroup
      (fun c b hc => socle_tmul_mem_Lgen hc) z
    have hK : R_142.includeRight (counit' z) ∈ Kr := by
      change R_142.counit ((1 : R_93) ⊗ₜ[ℚ] counit' z) = 0
      rw [R_142.counit_tmul, toQ_counit', mem_Lr.mp hz, map_zero, mul_zero]
    have hz' : z = (z - R_142.includeRight (counit' z)) + R_142.includeRight (counit' z) := by abel
    rw [hz']
    exact Submodule.add_mem _ (Submodule.mem_sup_right h) (Submodule.mem_sup_left hK)
  · refine sup_le Kr_le_Lr (iSup_le fun i => rIdeal_le_iff.mpr ?_)
    change aug (Q'elt i) = 0
    rw [Q'elt, aug_tmul, R_93.toQ_coordElt, zero_mul]

/-! ## The generators span *simple* right modules

### The bottom layer `J`
-/

/-- `φ ↦ φ ⊗ eᵢ`, the rank-one elements with fixed range line. -/
noncomputable def rankOneCoord (i : ℕ) : ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) →ₗ[ℚ] R_93 :=
  R_93.rankOneB.flip (Finsupp.single i 1)

@[simp] theorem rankOneCoord_apply (i : ℕ) (φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
    rankOneCoord i φ = R_93.rankOneElt φ (Finsupp.single i 1) := rfl

/-- `Θ i j : V* ⊗ V* → A`, `φ ⊗ ψ ↦ (φ ⊗ eᵢ) ⊗ (ψ ⊗ eⱼ)`.  Its range is `(eᵢ ⊗ eⱼ)A`. -/
noncomputable def Theta (i j : ℕ) :
    (((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) ⊗[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) →ₗ[ℚ] R_142 :=
  TensorProduct.map (rankOneCoord i) (rankOneCoord j)

theorem Theta_tmul (i j : ℕ) (φ ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) :
    Theta i j (φ ⊗ₜ[ℚ] ψ)
      = R_93.rankOneElt φ (Finsupp.single i 1) ⊗ₜ[ℚ] R_93.rankOneElt ψ (Finsupp.single j 1) :=
  TensorProduct.map_tmul _ _ _ _

theorem coordElt_mul_eq (i : ℕ) (b : R_93) :
    R_93.coordElt i * b
      = R_93.rankOneElt ((FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) ∘ₗ R_93.toEnd b) (Finsupp.single i 1) := by
  rw [R_93.coordElt_eq, R_93.rankOneElt_mul]

theorem exists_theta_eq {i j : ℕ} {x : R_142} (hx : x ∈ rIdeal (Pelt i j)) :
    ∃ ξ, Theta i j ξ = x := by
  have h : ∀ a : R_142, Pelt i j * a ∈ LinearMap.range (Theta i j) := by
    intro a
    induction a using TensorProduct.inductionOn with
    | tmul b b' =>
        refine ⟨((FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) ∘ₗ R_93.toEnd b) ⊗ₜ[ℚ]
          ((FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) ∘ₗ R_93.toEnd b'), ?_⟩
        rw [Theta_tmul, Pelt, Algebra.TensorProduct.tmul_mul_tmul, coordElt_mul_eq,
          coordElt_mul_eq]
    | add x y hx hy =>
        have key : ∀ u v : R_142, Pelt i j * (u + v) = Pelt i j * u + Pelt i j * v :=
          fun u v => mul_add _ _ _
        rw [key]
        exact Submodule.add_mem _ hx hy
  obtain ⟨r, rfl⟩ := mem_rIdeal.mp hx
  exact h r

/-- The pure rank-one pair `(lapply i ⊗ w) ⊗ (lapply j ⊗ w')` of `A`. -/
noncomputable def rankOnePair (i j : ℕ) (w w' : ℕ →₀ ℚ) : R_142 :=
  R_93.rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) w ⊗ₜ[ℚ] R_93.rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) w'

theorem rankOnePair_def (i j : ℕ) (w w' : ℕ →₀ ℚ) :
    rankOnePair i j w w'
      = R_93.rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) w ⊗ₜ[ℚ] R_93.rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) w' := rfl

/-- The key computation: `Θ ξ` multiplied by a pure rank-one pair returns a scalar multiple of the
idempotent `eᵢ ⊗ eⱼ`, the scalar being the value of `ξ` on `w ⊗ w'`. -/
theorem Theta_mul_rankOne (i j : ℕ) (w w' : ℕ →₀ ℚ)
    (ξ : ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) ⊗[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ)) :
    Theta i j ξ * rankOnePair i j w w'
      = (TensorProduct.dualDistrib ℚ (ℕ →₀ ℚ) (ℕ →₀ ℚ) ξ (w ⊗ₜ[ℚ] w')) • Pelt i j := by
  induction ξ using TensorProduct.inductionOn with
  | tmul φ ψ =>
      rw [Theta_tmul, rankOnePair_def, Algebra.TensorProduct.tmul_mul_tmul, R_93.rankOneElt_mul_rankOneElt,
        R_93.rankOneElt_mul_rankOneElt, TensorProduct.dualDistrib_apply]
      have e1 : R_93.rankOneElt (φ w • FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) (Finsupp.single i 1)
          = (φ w) • R_93.coordElt i := by
        rw [R_93.coordElt_eq, ← R_93.rankOneB_apply, ← R_93.rankOneB_apply, map_smul]
        rfl
      have e2 : R_93.rankOneElt (ψ w' • FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) (Finsupp.single j 1)
          = (ψ w') • R_93.coordElt j := by
        rw [R_93.coordElt_eq, ← R_93.rankOneB_apply, ← R_93.rankOneB_apply, map_smul]
        rfl
      rw [e1, e2, Pelt, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  | add x y hx hy =>
      have key : ∀ u v : R_142, ∀ t : R_142, (u + v) * t = u * t + v * t :=
        fun u v t => add_mul _ _ _
      rw [map_add, key, hx, hy, map_add, LinearMap.add_apply, add_smul]

/-- A `ℚ`-linear functional on `A` that is `1` on `eᵢ ⊗ eⱼ`. -/
noncomputable def evalPair (i j : ℕ) : R_142 →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (R_93.evalCoord i) (R_93.evalCoord j)

theorem evalPair_tmul (i j : ℕ) (x y : R_93) :
    evalPair i j (x ⊗ₜ[ℚ] y) = R_93.evalCoord i x * R_93.evalCoord j y := by
  rw [evalPair, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

theorem Pelt_ne_zero (i j : ℕ) : Pelt i j ≠ 0 := by
  intro h
  have h2 : evalPair i j (Pelt i j) = 0 := by rw [h, map_zero]
  rw [Pelt, evalPair_tmul, R_93.evalCoord_coordElt, R_93.evalCoord_coordElt, mul_one] at h2
  exact one_ne_zero h2

theorem isSimpleModule_rIdeal_Pelt (i j : ℕ) :
    IsSimpleModule R_142ᵐᵒᵖ (rIdeal (Pelt i j)) := by
  refine isSimpleModule_of_forall_span _ ?_ ?_
  · intro h
    exact Pelt_ne_zero i j (by simpa [h] using self_mem_rIdeal (Pelt i j))
  · intro x hx hx0
    refine le_antisymm (by rwa [Submodule.span_le, Set.singleton_subset_iff]) ?_
    obtain ⟨ξ, hξ⟩ := exists_theta_eq hx
    have hξ0 : ξ ≠ 0 := by
      intro h
      rw [h, map_zero] at hξ
      exact hx0 hξ.symm
    obtain ⟨w, w', hne⟩ :=
      exists_dualDistrib_ne_zero (K := ℚ) (V := ℕ →₀ ℚ) (W := ℕ →₀ ℚ) hξ0
    set c := TensorProduct.dualDistrib ℚ (ℕ →₀ ℚ) (ℕ →₀ ℚ) ξ (w ⊗ₜ[ℚ] w') with hc
    have hmul : x * rankOnePair i j w w' = c • Pelt i j := by
      rw [← hξ]
      exact Theta_mul_rankOne i j w w' ξ
    have hmem : c • Pelt i j ∈ Submodule.span R_142ᵐᵒᵖ ({x} : Set R_142) := by
      rw [← hmul]
      exact (Submodule.span R_142ᵐᵒᵖ ({x} : Set R_142)).smul_mem (MulOpposite.op _)
        (Submodule.mem_span_singleton_self x)
    have hmem2 : c⁻¹ • (c • Pelt i j) ∈ Submodule.span R_142ᵐᵒᵖ ({x} : Set R_142) :=
      Submodule.op_algebra_smul_mem _ c⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem2
    exact rIdeal_le_iff.mpr hmem2

/-! ### Pure tensors at type `R_142`

`R_142` is a `def` for `R_93 ⊗[ℚ] R_93`, and a bare `x ⊗ₜ y` elaborates at the latter type, where
the ring structure is not found.  `tp` is the same element at type `R_142`. -/

/-- The pure tensor `x ⊗ y`, at type `R_142`. -/
noncomputable def tp (x y : R_93) : R_142 := x ⊗ₜ[ℚ] y

theorem tp_def (x y : R_93) : tp x y = x ⊗ₜ[ℚ] y := rfl

theorem tp_mul_tp (a b c d : R_93) : tp a b * tp c d = tp (a * c) (b * d) :=
  Algebra.TensorProduct.tmul_mul_tmul a c b d

theorem tp_sub_left (x y z : R_93) : tp x z - tp y z = tp (x - y) z :=
  (TensorProduct.sub_tmul x y z).symm

theorem tp_sub_right (x y z : R_93) : tp x y - tp x z = tp x (y - z) :=
  (TensorProduct.tmul_sub x y z).symm

theorem tp_add_left (x y z : R_93) : tp (x + y) z = tp x z + tp y z := TensorProduct.add_tmul x y z

theorem tp_add_right (x y z : R_93) : tp x (y + z) = tp x y + tp x z := TensorProduct.tmul_add x y z

theorem tp_smul_left (c : ℚ) (x y : R_93) : tp (c • x) y = c • tp x y :=
  (TensorProduct.smul_tmul' c x y).symm

theorem tp_smul_right (c : ℚ) (x y : R_93) : tp x (c • y) = c • tp x y :=
  TensorProduct.tmul_smul c x y

theorem Pelt_eq_tp (i j : ℕ) : Pelt i j = tp (R_93.coordElt i) (R_93.coordElt j) := rfl
theorem Qelt_eq_tp (j : ℕ) : DartLean.R_142.gElt j = tp 1 (R_93.coordElt j) := rfl
theorem Q'elt_eq_tp (i : ℕ) : Q'elt i = tp (R_93.coordElt i) 1 := rfl

/-! ### The middle layers `K/J` and `L/K` -/

theorem rankOneElt_smul (c : ℚ) (α : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ) (v : ℕ →₀ ℚ) :
    R_93.rankOneElt (c • α) v = c • R_93.rankOneElt α v := by
  rw [← R_93.rankOneB_apply, ← R_93.rankOneB_apply, map_smul]
  rfl

theorem map_rIdeal (x : R_142) (N : Submodule R_142ᵐᵒᵖ R_142) :
    (rIdeal x).map N.mkQ = Submodule.span R_142ᵐᵒᵖ {N.mkQ x} := by
  rw [rIdeal, Submodule.map_span, Set.image_singleton]

theorem tp_socle_mem_Kr {b c : R_93} (hc : R_93.toQ c = 0) : tp b c ∈ Kr := by
  change R_142.counit (b ⊗ₜ[ℚ] c) = 0
  rw [R_142.counit_tmul, hc, map_zero, mul_zero]

theorem socle_tp_socle_mem_Jr {c c' : R_93} (hc : R_93.toQ c = 0) (hc' : R_93.toQ c' = 0) :
    tp c c' ∈ Jr := by
  refine ⟨tp_socle_mem_Kr hc', ?_⟩
  change counit' (c ⊗ₜ[ℚ] c') = 0
  rw [counit'_tmul, hc, map_zero, zero_mul]

theorem toQ_sub_algebraMap (b : R_93) :
    R_93.toQ (b - algebraMap ℚ R_93 (R_93.toQ b)) = 0 := by
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- Modulo `J = C ⊗ C`, every element of `(1 ⊗ eⱼ)A` is `1 ⊗ (eⱼ · counit' a)`. -/
theorem Qelt_mul_sub_mem_Jr (j : ℕ) (a : R_142) :
    DartLean.R_142.gElt j * a - tp 1 (R_93.coordElt j * counit' a) ∈ Jr := by
  induction a using TensorProduct.inductionOn with
  | tmul b b' =>
      change DartLean.R_142.gElt j * tp b b' - tp 1 (R_93.coordElt j * counit' (tp b b')) ∈ Jr
      have hc : counit' (tp b b') = algebraMap ℚ R_93 (R_93.toQ b) * b' := counit'_tmul b b'
      have h1 : DartLean.R_142.gElt j * tp b b' = tp b (R_93.coordElt j * b') := by
        rw [Qelt_eq_tp, tp_mul_tp, one_mul]
      have h2 : tp 1 (R_93.coordElt j * counit' (tp b b'))
          = tp (algebraMap ℚ R_93 (R_93.toQ b)) (R_93.coordElt j * b') := by
        rw [hc, ← mul_assoc, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def, tp_smul_right,
          ← tp_smul_left, Algebra.algebraMap_eq_smul_one]
      rw [h1, h2, tp_sub_left]
      refine socle_tp_socle_mem_Jr (toQ_sub_algebraMap b) ?_
      rw [map_mul, R_93.toQ_coordElt, zero_mul]
  | add x y hx hy =>
      have key : ∀ u v : R_142, DartLean.R_142.gElt j * (u + v) - tp 1 (R_93.coordElt j * counit' (u + v))
          = (DartLean.R_142.gElt j * u - tp 1 (R_93.coordElt j * counit' u))
            + (DartLean.R_142.gElt j * v - tp 1 (R_93.coordElt j * counit' v)) := by
        intro u v
        rw [mul_add, map_add, mul_add, tp_add_right]
        abel
      rw [key]
      exact Jr.add_mem hx hy

/-- Modulo `K = B ⊗ C`, every element of `(eᵢ ⊗ 1)A` is `(eᵢ · counit a) ⊗ 1`. -/
theorem Q'elt_mul_sub_mem_Kr (i : ℕ) (a : R_142) :
    Q'elt i * a - tp (R_93.coordElt i * R_142.counit a) 1 ∈ Kr := by
  induction a using TensorProduct.inductionOn with
  | tmul b b' =>
      change Q'elt i * tp b b' - tp (R_93.coordElt i * R_142.counit (tp b b')) 1 ∈ Kr
      have hc : R_142.counit (tp b b') = b * algebraMap ℚ R_93 (R_93.toQ b') :=
        R_142.counit_tmul b b'
      have h1 : Q'elt i * tp b b' = tp (R_93.coordElt i * b) b' := by
        rw [Q'elt_eq_tp, tp_mul_tp, one_mul]
      have h2 : tp (R_93.coordElt i * R_142.counit (tp b b')) 1
          = tp (R_93.coordElt i * b) (algebraMap ℚ R_93 (R_93.toQ b')) := by
        rw [hc, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, tp_smul_left, ← tp_smul_right,
          Algebra.algebraMap_eq_smul_one]
      rw [h1, h2, tp_sub_right]
      exact tp_socle_mem_Kr (toQ_sub_algebraMap b')
  | add x y hx hy =>
      have key : ∀ u v : R_142, Q'elt i * (u + v) - tp (R_93.coordElt i * R_142.counit (u + v)) 1
          = (Q'elt i * u - tp (R_93.coordElt i * R_142.counit u) 1)
            + (Q'elt i * v - tp (R_93.coordElt i * R_142.counit v) 1) := by
        intro u v
        rw [mul_add, map_add, mul_add, tp_add_left]
        abel
      rw [key]
      exact Kr.add_mem hx hy

theorem exists_apply_eq_one {ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ} (hψ : ψ ≠ 0) : ∃ w, ψ w = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, ψ v ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hψ (LinearMap.ext fun x => by simpa using hno x)
  exact ⟨(ψ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

theorem isSimpleModule_map_rIdeal_Qelt (j : ℕ) :
    IsSimpleModule R_142ᵐᵒᵖ ((rIdeal (DartLean.R_142.gElt j)).map Jr.mkQ) := by
  have hQmem : DartLean.R_142.gElt j ∉ Jr := by
    intro h
    have h2 : counit' (DartLean.R_142.gElt j) = 0 := (mem_Jr.mp h).2
    rw [DartLean.R_142.gElt, counit'_tmul, map_one, map_one, one_mul] at h2
    exact R_93.coordElt_ne_zero j h2
  have hne0 : Jr.mkQ (DartLean.R_142.gElt j) ≠ 0 := fun h => hQmem ((Submodule.Quotient.mk_eq_zero Jr).mp h)
  rw [map_rIdeal]
  refine isSimpleModule_of_forall_span _ ?_ ?_
  · intro h
    refine hne0 ?_
    have : Jr.mkQ (DartLean.R_142.gElt j) ∈ Submodule.span R_142ᵐᵒᵖ ({Jr.mkQ (DartLean.R_142.gElt j)} : Set (R_142 ⧸ Jr)) :=
      Submodule.mem_span_singleton_self _
    rw [h] at this
    simpa using this
  · intro X hX hX0
    refine le_antisymm (by rwa [Submodule.span_le, Set.singleton_subset_iff]) ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨x, hx, rfl⟩ : ∃ x, x ∈ rIdeal (DartLean.R_142.gElt j) ∧ Jr.mkQ x = X := by
      rw [← map_rIdeal] at hX
      obtain ⟨x, hx, hxe⟩ := hX
      exact ⟨x, hx, hxe⟩
    obtain ⟨a, rfl⟩ := mem_rIdeal.mp hx
    set ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) ∘ₗ R_93.toEnd (counit' a) with hψdef
    set y : R_142 := tp 1 (R_93.rankOneElt ψ (Finsupp.single j 1)) with hydef
    have hxy : DartLean.R_142.gElt j * a - y ∈ Jr := by
      have h := Qelt_mul_sub_mem_Jr j a
      rwa [coordElt_mul_eq] at h
    have hψ0 : ψ ≠ 0 := by
      intro h
      refine hX0 ?_
      have hy0 : y = 0 := by
        rw [hydef, h, R_93.rankOneElt_zero_left, tp_def, TensorProduct.tmul_zero]
      rw [hy0, sub_zero] at hxy
      exact (Submodule.Quotient.mk_eq_zero Jr).mpr hxy
    obtain ⟨w, hw⟩ := exists_apply_eq_one hψ0
    set u : R_142 := tp 1 (R_93.rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) j) w) with hudef
    have hyu : y * u = DartLean.R_142.gElt j := by
      rw [hydef, hudef, tp_mul_tp, one_mul, R_93.rankOneElt_mul_rankOneElt, hw, one_smul,
        ← R_93.coordElt_eq, Qelt_eq_tp]
    have hsub : DartLean.R_142.gElt j - DartLean.R_142.gElt j * a * u ∈ Jr := by
      have heq : DartLean.R_142.gElt j - DartLean.R_142.gElt j * a * u = -((DartLean.R_142.gElt j * a - y) * u) := by
        rw [sub_mul, hyu]; abel
      rw [heq]
      refine neg_mem ?_
      have := Jr.smul_mem (MulOpposite.op u) hxy
      rwa [op_smul_def, MulOpposite.unop_op] at this
    have hmem : Jr.mkQ (DartLean.R_142.gElt j) = (MulOpposite.op u) • Jr.mkQ (DartLean.R_142.gElt j * a) := by
      rw [← map_smul, op_smul_def, MulOpposite.unop_op]
      exact (Submodule.Quotient.eq Jr).mpr hsub
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem isSimpleModule_map_rIdeal_Q'elt (i : ℕ) :
    IsSimpleModule R_142ᵐᵒᵖ ((rIdeal (Q'elt i)).map Kr.mkQ) := by
  have hQmem : Q'elt i ∉ Kr := by
    intro h
    have h2 : R_142.counit (Q'elt i) = 0 := mem_Kr.mp h
    rw [Q'elt, R_142.counit_tmul, map_one, map_one, mul_one] at h2
    exact R_93.coordElt_ne_zero i h2
  have hne0 : Kr.mkQ (Q'elt i) ≠ 0 := fun h => hQmem ((Submodule.Quotient.mk_eq_zero Kr).mp h)
  rw [map_rIdeal]
  refine isSimpleModule_of_forall_span _ ?_ ?_
  · intro h
    refine hne0 ?_
    have : Kr.mkQ (Q'elt i) ∈ Submodule.span R_142ᵐᵒᵖ ({Kr.mkQ (Q'elt i)} : Set (R_142 ⧸ Kr)) :=
      Submodule.mem_span_singleton_self _
    rw [h] at this
    simpa using this
  · intro X hX hX0
    refine le_antisymm (by rwa [Submodule.span_le, Set.singleton_subset_iff]) ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨x, hx, rfl⟩ : ∃ x, x ∈ rIdeal (Q'elt i) ∧ Kr.mkQ x = X := by
      rw [← map_rIdeal] at hX
      obtain ⟨x, hx, hxe⟩ := hX
      exact ⟨x, hx, hxe⟩
    obtain ⟨a, rfl⟩ := mem_rIdeal.mp hx
    set ψ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) ∘ₗ R_93.toEnd (R_142.counit a) with hψdef
    set y : R_142 := tp (R_93.rankOneElt ψ (Finsupp.single i 1)) 1 with hydef
    have hxy : Q'elt i * a - y ∈ Kr := by
      have h := Q'elt_mul_sub_mem_Kr i a
      rwa [coordElt_mul_eq] at h
    have hψ0 : ψ ≠ 0 := by
      intro h
      refine hX0 ?_
      have hy0 : y = 0 := by
        rw [hydef, h, R_93.rankOneElt_zero_left, tp_def, TensorProduct.zero_tmul]
      rw [hy0, sub_zero] at hxy
      exact (Submodule.Quotient.mk_eq_zero Kr).mpr hxy
    obtain ⟨w, hw⟩ := exists_apply_eq_one hψ0
    set u : R_142 := tp (R_93.rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) i) w) 1 with hudef
    have hyu : y * u = Q'elt i := by
      rw [hydef, hudef, tp_mul_tp, one_mul, R_93.rankOneElt_mul_rankOneElt, hw, one_smul,
        ← R_93.coordElt_eq, Q'elt_eq_tp]
    have hsub : Q'elt i - Q'elt i * a * u ∈ Kr := by
      have heq : Q'elt i - Q'elt i * a * u = -((Q'elt i * a - y) * u) := by
        rw [sub_mul, hyu]; abel
      rw [heq]
      refine neg_mem ?_
      have := Kr.smul_mem (MulOpposite.op u) hxy
      rwa [op_smul_def, MulOpposite.unop_op] at this
    have hmem : Kr.mkQ (Q'elt i) = (MulOpposite.op u) • Kr.mkQ (Q'elt i * a) := by
      rw [← map_smul, op_smul_def, MulOpposite.unop_op]
      exact (Submodule.Quotient.eq Kr).mpr hsub
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### The top layer `A/L ≅ ℚ` -/

theorem eq_bot_or_eq_top_quotient_Lr (P : Submodule R_142ᵐᵒᵖ (R_142 ⧸ Lr)) :
    P = ⊥ ∨ P = ⊤ := by
  by_cases h : P = ⊥
  · exact Or.inl h
  refine Or.inr ?_
  obtain ⟨X, hXP, hX0⟩ : ∃ X ∈ P, X ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h (le_antisymm (fun y hy => by simp [hno y hy]) bot_le)
  obtain ⟨z, rfl⟩ := Lr.mkQ_surjective X
  have hz : aug z ≠ 0 := by
    intro hz
    exact hX0 ((Submodule.Quotient.mk_eq_zero Lr).mpr (mem_Lr.mpr hz))
  have hone : Lr.mkQ (1 : R_142) ∈ P := by
    have hmem : (MulOpposite.op (algebraMap ℚ R_142 (aug z)⁻¹)) • Lr.mkQ z ∈ P :=
      P.smul_mem _ hXP
    rw [← map_smul, op_smul_def, MulOpposite.unop_op] at hmem
    have heq : Lr.mkQ (z * algebraMap ℚ R_142 (aug z)⁻¹) = Lr.mkQ (1 : R_142) := by
      refine (Submodule.Quotient.eq Lr).mpr ?_
      change aug (z * algebraMap ℚ R_142 (aug z)⁻¹ - 1) = 0
      rw [map_sub, map_mul, AlgHom.commutes, map_one, Algebra.algebraMap_self, RingHom.id_apply,
        mul_inv_cancel₀ hz, sub_self]
    rwa [heq] at hmem
  refine le_antisymm le_top fun Y _ => ?_
  obtain ⟨t, rfl⟩ := Lr.mkQ_surjective Y
  have hY : Lr.mkQ t = (MulOpposite.op t) • Lr.mkQ (1 : R_142) := by
    rw [← map_smul, op_smul_def, MulOpposite.unop_op, one_mul]
  rw [hY]
  exact P.smul_mem _ hone

/-! ## Assembling: every right ideal of `A` is countably generated -/

theorem span_range_Pelt : Submodule.span R_142ᵐᵒᵖ (Set.range fun p : ℕ × ℕ => Pelt p.1 p.2) = Jr := by
  rw [Jr_eq_iSup]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact le_iSup (fun p : ℕ × ℕ => rIdeal (Pelt p.1 p.2)) p (self_mem_rIdeal _)
  · exact iSup_le fun p => rIdeal_le_iff.mpr (Submodule.subset_span ⟨p, rfl⟩)

theorem isSemisimpleModule_Jr : IsSemisimpleModule R_142ᵐᵒᵖ Jr :=
  isSemisimpleModule_of_iSup (fun p : ℕ × ℕ => rIdeal (Pelt p.1 p.2))
    (fun p => by have := isSimpleModule_rIdeal_Pelt p.1 p.2; infer_instance) Jr_eq_iSup.symm

theorem countablyGeneratedBelow_Jr : CountablyGeneratedBelow R_142ᵐᵒᵖ Jr := by
  have := isSemisimpleModule_Jr
  refine CountablyGeneratedBelow.of_countablyGeneratedSubmodules
    (CountablyGeneratedSubmodules.of_isSemisimpleModule ?_)
  refine (isCountablyGenerated_submodule_iff Jr).mpr
    ⟨Set.range fun p : ℕ × ℕ => Pelt p.1 p.2, Set.countable_range _, span_range_Pelt⟩

theorem map_Kr_eq : Kr.map Jr.mkQ = ⨆ j, (rIdeal (DartLean.R_142.gElt j)).map Jr.mkQ := by
  rw [Kr_eq_iSup, Submodule.map_iSup]

theorem countablyGeneratedBelow_KmodJ :
    CountablyGeneratedBelow R_142ᵐᵒᵖ (Kr.map Jr.mkQ) := by
  have : IsSemisimpleModule R_142ᵐᵒᵖ (Kr.map Jr.mkQ) :=
    isSemisimpleModule_of_iSup (fun j => (rIdeal (DartLean.R_142.gElt j)).map Jr.mkQ)
      (fun j => by have := isSimpleModule_map_rIdeal_Qelt j; infer_instance) map_Kr_eq.symm
  refine CountablyGeneratedBelow.of_countablyGeneratedSubmodules
    (CountablyGeneratedSubmodules.of_isSemisimpleModule ?_)
  refine (isCountablyGenerated_submodule_iff _).mpr
    ⟨Set.range fun j : ℕ => Jr.mkQ (DartLean.R_142.gElt j), Set.countable_range _, ?_⟩
  rw [map_Kr_eq]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine le_iSup (fun j => (rIdeal (DartLean.R_142.gElt j)).map Jr.mkQ) j ?_
    rw [map_rIdeal]
    exact Submodule.mem_span_singleton_self _
  · refine iSup_le fun j => ?_
    rw [map_rIdeal, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨j, rfl⟩

theorem map_Lr_eq : Lr.map Kr.mkQ = ⨆ i, (rIdeal (Q'elt i)).map Kr.mkQ := by
  rw [Lr_eq_sup, Submodule.map_sup, Submodule.map_iSup]
  have : Kr.map Kr.mkQ = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro _ ⟨x, hx, rfl⟩
    simpa using (Submodule.Quotient.mk_eq_zero Kr).mpr hx
  rw [this, bot_sup_eq]

theorem countablyGeneratedBelow_LmodK :
    CountablyGeneratedBelow R_142ᵐᵒᵖ (Lr.map Kr.mkQ) := by
  have : IsSemisimpleModule R_142ᵐᵒᵖ (Lr.map Kr.mkQ) :=
    isSemisimpleModule_of_iSup (fun i => (rIdeal (Q'elt i)).map Kr.mkQ)
      (fun i => by have := isSimpleModule_map_rIdeal_Q'elt i; infer_instance) map_Lr_eq.symm
  refine CountablyGeneratedBelow.of_countablyGeneratedSubmodules
    (CountablyGeneratedSubmodules.of_isSemisimpleModule ?_)
  refine (isCountablyGenerated_submodule_iff _).mpr
    ⟨Set.range fun i : ℕ => Kr.mkQ (Q'elt i), Set.countable_range _, ?_⟩
  rw [map_Lr_eq]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine le_iSup (fun i => (rIdeal (Q'elt i)).map Kr.mkQ) i ?_
    rw [map_rIdeal]
    exact Submodule.mem_span_singleton_self _
  · refine iSup_le fun i => ?_
    rw [map_rIdeal, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨i, rfl⟩

theorem countablyGeneratedBelow_top_quotient_Lr :
    CountablyGeneratedBelow R_142ᵐᵒᵖ ((⊤ : Submodule R_142ᵐᵒᵖ R_142).map Lr.mkQ) := by
  intro P _
  rcases eq_bot_or_eq_top_quotient_Lr P with rfl | rfl
  · exact ⟨∅, Set.countable_empty, by simp⟩
  · refine ⟨{Lr.mkQ (1 : R_142)}, Set.countable_singleton _, ?_⟩
    refine le_antisymm le_top fun Y _ => ?_
    obtain ⟨t, rfl⟩ := Lr.mkQ_surjective Y
    have hY : Lr.mkQ t = (MulOpposite.op t) • Lr.mkQ (1 : R_142) := by
      rw [← map_smul, op_smul_def, MulOpposite.unop_op, one_mul]
    rw [hY]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Kaplansky's Lemma 3 for `RING_000142`**: every right ideal of `A = R_93 ⊗_ℚ R_93` is
countably generated. -/
theorem countablyGeneratedSubmodules_R_142 :
    CountablyGeneratedSubmodules R_142ᵐᵒᵖ R_142 := by
  refine CountablyGeneratedSubmodules.of_below ?_
  refine CountablyGeneratedBelow.step le_top ?_ countablyGeneratedBelow_top_quotient_Lr
  refine CountablyGeneratedBelow.step Kr_le_Lr ?_ countablyGeneratedBelow_LmodK
  exact CountablyGeneratedBelow.step Jr_le_Kr countablyGeneratedBelow_Jr
    countablyGeneratedBelow_KmodJ

/-! ## Assembling: `A` is von Neumann regular (Kaplansky's Lemma 4) -/

theorem Eelt_mul_Eelt (n : ℕ) : Eelt n * Eelt n = Eelt n := by
  change tp (R_93.fElt n) (R_93.fElt n) * tp (R_93.fElt n) (R_93.fElt n) = _
  rw [tp_mul_tp, R_93.fElt_mul_fElt]
  rfl

theorem Eelt_mem_Jr (n : ℕ) : Eelt n ∈ Jr :=
  socle_tp_socle_mem_Jr (R_93.toQ_fElt n) (R_93.toQ_fElt n)

theorem isSemisimpleModule_rIdeal_Eelt (n : ℕ) :
    IsSemisimpleModule R_142ᵐᵒᵖ (rIdeal (Eelt n)) := by
  have := isSemisimpleModule_Jr
  have hle : rIdeal (Eelt n) ≤ Jr := rIdeal_le_iff.mpr (Eelt_mem_Jr n)
  have h := IsSemisimpleModule.submodule (R := R_142ᵐᵒᵖ) (M := Jr)
    (m := (rIdeal (Eelt n)).comap Jr.subtype)
  exact h.congr (Submodule.comapSubtypeEquivOfLe hle).symm

theorem exists_Eelt_mul_eq_self {a : R_142} (ha : a ∈ Jr) : ∃ n, Eelt n * a = a := by
  let S : Submodule R_142ᵐᵒᵖ R_142 :=
    { carrier := {x : R_142 | ∃ n, ∀ m, n ≤ m → Eelt m * x = x}
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨n', hn'⟩
        exact ⟨max n n', fun m hm => by
          rw [mul_add, hn m (le_of_max_le_left hm), hn' m (le_of_max_le_right hm)]⟩
      zero_mem' := ⟨0, fun m _ => mul_zero _⟩
      smul_mem' := by
        rintro r x ⟨n, hn⟩
        exact ⟨n, fun m hm => by
          rw [op_smul_def, ← mul_assoc, hn m hm]⟩ }
  have hS : Jr ≤ S := by
    rw [Jr_eq_iSup]
    refine iSup_le fun p => rIdeal_le_iff.mpr ⟨max p.1 p.2 + 1, fun m hm => ?_⟩
    change tp (R_93.fElt m) (R_93.fElt m) * tp (R_93.coordElt p.1) (R_93.coordElt p.2) = _
    rw [tp_mul_tp, R_93.fElt_mul_coordElt (by omega), R_93.fElt_mul_coordElt (by omega)]
    rfl
  obtain ⟨n, hn⟩ := hS ha
  exact ⟨n, hn n le_rfl⟩

theorem exists_mul_mul_eq_self_of_mem_Jr {a : R_142} (ha : a ∈ Jr) : ∃ y : R_142, a * y * a = a := by
  obtain ⟨n, hn⟩ := exists_Eelt_mul_eq_self ha
  exact exists_mul_mul_eq_self_of_semisimpleCorner (Eelt_mul_Eelt n)
    (isSemisimpleModule_rIdeal_Eelt n) hn

theorem counit'_includeRight (y : R_93) : counit' (R_142.includeRight y) = y := by
  have : R_142.includeRight y = tp 1 y := rfl
  rw [this, tp_def, counit'_tmul, map_one, map_one, one_mul]

theorem exists_mul_mul_eq_self_of_mem_Kr {a : R_142} (ha : a ∈ Kr) : ∃ y : R_142, a * y * a = a := by
  have hsoc : R_93.toQ (counit' a) = 0 := by
    rw [toQ_counit', aug, AlgHom.comp_apply, mem_Kr.mp ha, map_zero]
  obtain ⟨y₀, hy₀⟩ := R_93.exists_mul_mul_eq_self_of_toQ_eq_zero hsoc
  refine exists_mul_mul_eq_self_of_sub (x := R_142.includeRight y₀) ?_
  refine exists_mul_mul_eq_self_of_mem_Jr ⟨?_, ?_⟩
  · change R_142.counit (a - a * R_142.includeRight y₀ * a) = 0
    rw [map_sub, map_mul, map_mul, mem_Kr.mp ha]
    simp
  · change counit' (a - a * R_142.includeRight y₀ * a) = 0
    rw [map_sub, map_mul, map_mul, counit'_includeRight, hy₀, sub_self]

theorem exists_mul_mul_eq_self_of_mem_Lr {a : R_142} (ha : a ∈ Lr) : ∃ y : R_142, a * y * a = a := by
  have hsoc : R_93.toQ (R_142.counit a) = 0 := mem_Lr.mp ha
  obtain ⟨y₀, hy₀⟩ := R_93.exists_mul_mul_eq_self_of_toQ_eq_zero hsoc
  refine exists_mul_mul_eq_self_of_sub (x := R_142.includeLeft y₀) ?_
  refine exists_mul_mul_eq_self_of_mem_Kr ?_
  change R_142.counit (a - a * R_142.includeLeft y₀ * a) = 0
  rw [map_sub, map_mul, map_mul, DartLean.R_142.counit_includeLeft, hy₀, sub_self]

/-- **Kaplansky's Lemma 4**: `RING_000142` is von Neumann regular.  (This is DART's
`RING_000142 × PROP_000014`.) -/
theorem isVonNeumannRegular_R_142 : IsVonNeumannRegular R_142 := by
  intro a
  by_cases h : aug a = 0
  · obtain ⟨y, hy⟩ := exists_mul_mul_eq_self_of_mem_Lr (mem_Lr.mpr h)
    exact ⟨y, hy.symm⟩
  · have hmem : a - a * algebraMap ℚ R_142 (aug a)⁻¹ * a ∈ Lr := by
      change aug (a - a * algebraMap ℚ R_142 (aug a)⁻¹ * a) = 0
      rw [map_sub, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
      ring
    obtain ⟨y, hy⟩ := exists_mul_mul_eq_self_of_sub (a := a)
      (x := algebraMap ℚ R_142 (aug a)⁻¹) (exists_mul_mul_eq_self_of_mem_Lr hmem)
    exact ⟨y, hy.symm⟩

end R_142

end DartLean
