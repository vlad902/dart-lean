module

public import DartLean.Slop.Socle.CornerMaxRing
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Rings.R_120.MaxRingDivisible
public import DartLean.Slop.Rings.R_171.NormalForm
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

namespace DartLean

universe u

open Polynomial TensorProduct

/-! # `RING_000171` is not a left max ring (`PROP_000148`)

Let `Q = k(t)`.  On `W = Q ⊗_k k^{(normal words)}` let `xᵢ, yᵢ` act through the normal-form
action (base-changed to `Q`) and let `e` act by `E(q ⊗ w) = q·φ(w) ⊗ ∅`, where `φ(∅) = 1`,
`φ(x₀) = t` and `φ(w) = 0` otherwise.  `E² = E` because `φ(∅) = 1`, and the other relations are
those of the normal form, so this is an `R_171`-module.  Here `eW = Q ⊗ ∅ ≅ Q`, and each corner
element `e r e` acts on it as multiplication by a polynomial (`e x₀ e` by `t`, `e λ e` by `λ`).
Hence the `eRe`-stable subgroups of `eW` are exactly the `k[t]`-submodules of `k(t)`, and there is
no maximal one (`k(t)` is a divisible `k[t]`-module, `not_exists_isCoatom_of_divisible`).  By the
corner lemma `CornerMax.not_exists_isCoatom`, the nonzero submodule `R_171 · eW` has no maximal
submodule. -/

namespace R_171

variable (prm : R_171.Param.{u})

/-- `Q = k(t)`. -/
abbrev Qf : Type u := FractionRing (K prm)[X]

/-- The module `W = Q ⊗_k k^{(normal words)}`. -/
abbrev WQ : Type u := Qf prm ⊗[K prm] NV prm

/-- `φ`: `∅ ↦ 1`, `x₀ ↦ t`, other words `↦ 0`. -/
noncomputable def phiW (w : List Gen) : Qf prm :=
  if w = [] then 1 else if w = [.x 0] then algebraMap (K prm)[X] (Qf prm) X else 0

/-- `φ` on `k^{(normal words)}`. -/
noncomputable def psi : NV prm →ₗ[K prm] Qf prm :=
  Finsupp.linearCombination (K prm) fun w : NW => phiW prm w.val

/-- `φ` base-changed: `q ⊗ w ↦ q φ(w)`. -/
noncomputable def psiQ : WQ prm →ₗ[Qf prm] Qf prm := (psi prm).liftBaseChange (Qf prm)

/-- `ι q = q ⊗ ∅`. -/
noncomputable def iota (q : Qf prm) : WQ prm := q ⊗ₜ sgl prm []

/-- The action of `e`. -/
noncomputable def EQ : Module.End (Qf prm) (WQ prm) :=
  LinearMap.toSpanSingleton (Qf prm) (WQ prm) (iota prm 1) ∘ₗ psiQ prm

theorem psi_sgl {l : List Gen} (h : normalB l = true) : psi prm (sgl prm l) = phiW prm l := by
  rw [sgl_of_normal prm h, psi, Finsupp.linearCombination_single, one_smul]

theorem psiQ_tmul (q : Qf prm) (v : NV prm) : psiQ prm (q ⊗ₜ v) = q * psi prm v := by
  simp [psiQ]

theorem psiQ_iota (q : Qf prm) : psiQ prm (iota prm q) = q := by
  rw [iota, psiQ_tmul, psi_sgl prm rfl]; simp [phiW]

theorem iota_smul (q : Qf prm) : iota prm q = q • iota prm 1 := by
  rw [iota, iota, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem EQ_apply (t : WQ prm) : EQ prm t = iota prm (psiQ prm t) := by
  rw [EQ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, ← iota_smul]

theorem EQ_iota (q : Qf prm) : EQ prm (iota prm q) = iota prm q := by
  rw [EQ_apply, psiQ_iota]

theorem iota_injective : Function.Injective (iota prm) := fun a b h => by
  rw [← psiQ_iota prm a, h, psiQ_iota]

theorem EQ_mul_EQ : EQ prm * EQ prm = EQ prm := by
  ext t; simp [mul_apply_eq_comp, EQ_apply, psiQ_iota]

/-- The generators' images. -/
noncomputable def genQ : Gen → Module.End (Qf prm) (WQ prm)
  | .e => EQ prm
  | .x i => (act prm (.x i)).baseChange (Qf prm)
  | .y i => (act prm (.y i)).baseChange (Qf prm)

/-- The representation of the free algebra. -/
noncomputable def repQFree : Free prm →ₐ[K prm] Module.End (Qf prm) (WQ prm) :=
  FreeAlgebra.lift (K prm) (genQ prm)

@[simp] theorem repQFree_g (t : Gen) : repQFree prm (g prm t) = genQ prm t := by
  simp [repQFree, g, FreeAlgebra.lift_ι_apply]

theorem repQFree_rel : ∀ ⦃a b : Free prm⦄, Rel prm a b → repQFree prm a = repQFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq => rw [map_mul, repQFree_g]; exact EQ_mul_EQ prm
  | y_x_same i =>
      rw [map_mul, repQFree_g, repQFree_g, map_one]
      simp only [genQ]
      rw [← LinearMap.baseChange_mul, act_y_x]
      simp [LinearMap.baseChange_one]
  | y_x_diff i j hij =>
      rw [map_mul, repQFree_g, repQFree_g, map_zero]
      simp only [genQ]
      rw [← LinearMap.baseChange_mul, act_y_x]
      simp [hij]
  | x_y_sum =>
      rw [map_add, map_mul, map_mul, repQFree_g, repQFree_g, repQFree_g, repQFree_g, map_one]
      simp only [genQ]
      rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, ← LinearMap.baseChange_add,
        act_x_y_add, LinearMap.baseChange_one]

/-- The polynomials inside `k(t)`. -/
noncomputable abbrev PR : Subalgebra (R_171.K prm) (Qf prm) :=
  (IsScalarTower.toAlgHom (R_171.K prm) (R_171.K prm)[X] (Qf prm)).range

theorem algebraMap_mem_PR (p : (R_171.K prm)[X]) : algebraMap _ (Qf prm) p ∈ PR prm :=
  ⟨p, rfl⟩

theorem phiW_mem_PR (l : List Gen) : phiW prm l ∈ PR prm := by
  unfold phiW
  split_ifs
  · exact (PR prm).one_mem
  · exact algebraMap_mem_PR prm X
  · exact (PR prm).zero_mem

theorem psi_mem_PR (v : NV prm) : psi prm v ∈ PR prm := by
  rw [psi, Finsupp.linearCombination_apply]
  exact Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _ (phiW_mem_PR prm _) _

/-- The polynomial lattice `k[t] ⊗ k^{(normal words)}` inside `W`. -/
noncomputable def PolyW : Submodule (R_171.K prm) (WQ prm) :=
  Submodule.span (R_171.K prm) {t | ∃ (q : Qf prm) (v : NV prm), q ∈ PR prm ∧ t = q ⊗ₜ v}

theorem tmul_mem_PolyW {q : Qf prm} (hq : q ∈ PR prm) (v : NV prm) : q ⊗ₜ v ∈ PolyW prm :=
  Submodule.subset_span ⟨q, v, hq, rfl⟩

theorem psiQ_mem_PR {t : WQ prm} (ht : t ∈ PolyW prm) : psiQ prm t ∈ PR prm := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨q, v, hq, rfl⟩ := hx
      rw [psiQ_tmul]; exact Subalgebra.mul_mem _ hq (psi_mem_PR prm v)
  | zero => rw [map_zero]; exact (PR prm).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (PR prm).add_mem ha hb
  | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Subalgebra.smul_mem _ ha c

theorem genQ_mem_PolyW (t : Gen) {w : WQ prm} (hw : w ∈ PolyW prm) : genQ prm t w ∈ PolyW prm := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨q, v, hq, rfl⟩ := hx
      match t with
      | .e =>
          rw [genQ, EQ_apply, psiQ_tmul, iota]
          exact tmul_mem_PolyW prm (Subalgebra.mul_mem _ hq (psi_mem_PR prm v)) _
      | .x i => rw [genQ, LinearMap.baseChange_tmul]; exact tmul_mem_PolyW prm hq _
      | .y i => rw [genQ, LinearMap.baseChange_tmul]; exact tmul_mem_PolyW prm hq _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha

end R_171

namespace R_171

open R_171

variable (prm : R_171.Param.{u})

/-- The representation `R_171 →ₐ[k] End_{k(t)}(W)`. -/
noncomputable def repQ : R_171 prm →ₐ[R_171.K prm] Module.End (Qf prm) (WQ prm) :=
  RingQuot.liftAlgHom (R_171.K prm) ⟨repQFree prm, repQFree_rel prm⟩

theorem repQ_mk (a : Free prm) : repQ prm (mk prm a) = repQFree prm a := by
  rw [repQ, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem repQ_e : repQ prm (e prm) = EQ prm := by
  rw [e, repQ_mk, repQFree_g]; rfl

theorem repQ_x0_iota (q : Qf prm) :
    repQ prm (x prm 0) (iota prm q) = q ⊗ₜ sgl prm [.x 0] := by
  rw [x, repQ_mk, repQFree_g]
  simp only [genQ, iota, LinearMap.baseChange_tmul]
  rw [act_sgl prm _ rfl, actW_of_normal_cons prm rfl]

theorem repQ_mem_PolyW (r : R_171 prm) {w : WQ prm} (hw : w ∈ PolyW prm) :
    repQ prm r w ∈ PolyW prm := by
  obtain ⟨X', rfl⟩ := mk_surjective prm r
  rw [repQ_mk]
  induction X' using FreeAlgebra.induction generalizing w with
  | grade0 c =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ c hw
  | grade1 t =>
      rw [show FreeAlgebra.ι (K prm) t = g prm t from rfl, repQFree_g]
      exact genQ_mem_PolyW prm t hw
  | add A B hA hB => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hA hw) (hB hw)
  | mul A B hA hB => rw [map_mul, mul_apply_eq_comp]; exact hA (hB hw)

/-- **Corner elements act on `eW ≅ k(t)` by polynomials.** -/
theorem repQ_corner (r : R_171 prm) : ∃ p ∈ PR prm, ∀ q : Qf prm,
    repQ prm (e prm * r * e prm) (iota prm q) = iota prm (p * q) := by
  refine ⟨psiQ prm (repQ prm r (iota prm 1)), psiQ_mem_PR prm (repQ_mem_PolyW prm r ?_), ?_⟩
  · rw [iota, ← map_one (algebraMap (R_171.K prm)[X] (Qf prm))]
    exact tmul_mem_PolyW prm (algebraMap_mem_PR prm 1) _
  · intro q
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, repQ_e, EQ_iota, EQ_apply,
      iota_smul prm q, map_smul, map_smul, smul_eq_mul, mul_comm]

theorem repQ_e_x0_e (q : Qf prm) :
    repQ prm (e prm * x prm 0 * e prm) (iota prm q)
      = iota prm (algebraMap (R_171.K prm)[X] (Qf prm) X * q) := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, repQ_e, EQ_iota, repQ_x0_iota,
    EQ_apply, psiQ_tmul, psi_sgl prm rfl, mul_comm]
  simp [phiW]

theorem repQ_e_c_e (c : R_171.K prm) (q : Qf prm) :
    repQ prm (e prm * algebraMap (R_171.K prm) (R_171 prm) c * e prm) (iota prm q)
      = iota prm (algebraMap (R_171.K prm)[X] (Qf prm) (Polynomial.C c) * q) := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, repQ_e, EQ_iota,
    AlgHom.commutes, Module.algebraMap_end_apply, iota, TensorProduct.smul_tmul', ← iota, EQ_iota]
  congr 1
  rw [Algebra.smul_def, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

end R_171

/-- **`PROP_000148` (max ring) fails on the left for `RING_000171`.** -/
@[dart_ring_property]
theorem not_P_148_left_R_171 (prm : R_171.Param.{u}) : ¬ P_148.left (R_171 prm) := by
  intro hmax
  let _ : Module (R_171 prm) (R_171.WQ prm) := Module.compHom _ (R_171.repQ prm).toRingHom
  have hsmul : ∀ (r : R_171 prm) (t : R_171.WQ prm), r • t = R_171.repQ prm r t := fun _ _ => rfl
  set M₀ : Submodule (R_171 prm) (R_171.WQ prm) :=
    Submodule.span (R_171 prm) (Set.range fun m => R_171.e prm • m) with hM₀
  have hiota1 : R_171.iota prm 1 ∈ M₀ := by
    have : R_171.e prm • R_171.iota prm 1 = R_171.iota prm 1 := by
      rw [hsmul, R_171.repQ_e, R_171.EQ_iota]
    rw [← this]; exact Submodule.subset_span ⟨_, rfl⟩
  have : Nontrivial M₀ := ⟨⟨⟨_, hiota1⟩, 0, fun h => by
    have h1 : R_171.iota prm 1 = R_171.iota prm 0 := by
      have := congrArg Subtype.val h
      simpa [R_171.iota] using this
    exact one_ne_zero (R_171.iota_injective prm h1)⟩⟩
  refine CornerMax.not_exists_isCoatom (R_171.e prm) (R_171.e_mul_e prm) M₀ hM₀ ?_
    (hmax M₀ inferInstance)
  -- no maximal stable subgroup of `eW`
  intro Xs hX ⟨m, hm⟩
  have hEm : ∀ t : R_171.WQ prm, R_171.e prm • t = R_171.iota prm (R_171.psiQ prm t) := fun t => by
    rw [hsmul, R_171.repQ_e, R_171.EQ_apply]
  -- the corresponding `k[t]`-submodule of `k(t)`
  have hmulX : ∀ q, R_171.iota prm q ∈ Xs →
      R_171.iota prm (algebraMap (R_171.K prm)[X] (R_171.Qf prm) X * q) ∈ Xs := fun q hq => by
    rw [← R_171.repQ_e_x0_e, ← hsmul]; exact hX.2 _ _ hq
  have hmulC : ∀ (c : R_171.K prm) q, R_171.iota prm q ∈ Xs →
      R_171.iota prm (algebraMap (R_171.K prm)[X] (R_171.Qf prm) (Polynomial.C c) * q) ∈ Xs :=
    fun c q hq => by rw [← R_171.repQ_e_c_e, ← hsmul]; exact hX.2 _ _ hq
  have hpoly : ∀ (p : (R_171.K prm)[X]) q, R_171.iota prm q ∈ Xs →
      R_171.iota prm (algebraMap (R_171.K prm)[X] (R_171.Qf prm) p * q) ∈ Xs := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => exact hmulC c
    | add p p' hp hp' =>
        intro q hq
        rw [map_add, add_mul, R_171.iota, TensorProduct.add_tmul]
        exact Xs.add_mem (hp q hq) (hp' q hq)
    | monomial n c ih =>
        intro q hq
        have : algebraMap (R_171.K prm)[X] (R_171.Qf prm) (Polynomial.C c * X ^ (n + 1)) * q
            = algebraMap (R_171.K prm)[X] (R_171.Qf prm) X *
              (algebraMap (R_171.K prm)[X] (R_171.Qf prm) (Polynomial.C c * X ^ n) * q) := by
          simp only [map_mul, map_pow]; ring
        rw [this]; exact hmulX _ (ih q hq)
  let Y : Submodule (R_171.K prm)[X] (R_171.Qf prm) :=
    { carrier := {q | R_171.iota prm q ∈ Xs}
      add_mem' := fun {a b} ha hb => by
        change R_171.iota prm (a + b) ∈ Xs
        rw [R_171.iota, TensorProduct.add_tmul]; exact Xs.add_mem ha hb
      zero_mem' := by
        change R_171.iota prm 0 ∈ Xs
        rw [R_171.iota, TensorProduct.zero_tmul]; exact Xs.zero_mem
      smul_mem' := fun p q hq => by
        change R_171.iota prm (p • q) ∈ Xs
        rw [Algebra.smul_def]; exact hpoly p q hq }
  have hYmem : ∀ q, q ∈ Y ↔ R_171.iota prm q ∈ Xs := fun q => Iff.rfl
  have hYne : Y ≠ ⊤ := by
    intro h
    apply hm
    rw [hEm, ← hYmem, h]; trivial
  have hnc : ¬ IsCoatom Y := fun hc => by
    refine not_exists_isCoatom_of_divisible (X : (R_171.K prm)[X]) Polynomial.X_ne_zero
      Polynomial.not_isUnit_X ?_ ⟨Y, hc⟩
    intro a ha q
    have hu : algebraMap (R_171.K prm)[X] (R_171.Qf prm) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (R_171.K prm)[X] (R_171.Qf prm))).mpr ha
    refine ⟨(algebraMap (R_171.K prm)[X] (R_171.Qf prm) a)⁻¹ * q, ?_⟩
    rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  obtain ⟨Y', hYY', hY'⟩ : ∃ Y', Y < Y' ∧ Y' ≠ ⊤ := by
    by_contra hc
    push Not at hc
    exact hnc ⟨hYne, hc⟩
  let iotaHom : R_171.Qf prm →+ R_171.WQ prm :=
    { toFun := R_171.iota prm
      map_zero' := TensorProduct.zero_tmul _ _
      map_add' := fun a b => TensorProduct.add_tmul a b _ }
  refine ⟨Y'.toAddSubgroup.map iotaHom, ?_, ⟨?_, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (fun x hx => ?_) fun heq => ?_
    · have hx' : x = R_171.iota prm (R_171.psiQ prm x) := by rw [← hEm, hX.1 x hx]
      refine ⟨R_171.psiQ prm x, hYY'.le ?_, hx'.symm⟩
      rw [hYmem, ← hx']; exact hx
    · obtain ⟨q, hqY', hqY⟩ := IsConcreteLE.exists_of_lt hYY'
      apply hqY
      rw [hYmem, heq]
      exact ⟨q, hqY', rfl⟩
  · rintro _ ⟨q, -, rfl⟩
    change R_171.e prm • R_171.iota prm q = R_171.iota prm q
    rw [hsmul, R_171.repQ_e, R_171.EQ_iota]
  · rintro r _ ⟨q, hq, rfl⟩
    obtain ⟨p, ⟨P, rfl⟩, hp⟩ := R_171.repQ_corner prm r
    refine ⟨_, Y'.smul_mem P hq, ?_⟩
    change R_171.iota prm (P • q) = (R_171.e prm * r * R_171.e prm) • R_171.iota prm q
    rw [hsmul, hp, Algebra.smul_def]
    rfl
  · obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∉ Y' := by
      by_contra hc
      push Not at hc
      exact hY' (eq_top_iff.mpr fun q _ => hc q)
    refine ⟨R_171.iota prm q₀, fun hmem => ?_⟩
    rw [hEm, R_171.psiQ_iota] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    exact hq₀ (R_171.iota_injective prm hqe ▸ hq)

end DartLean
