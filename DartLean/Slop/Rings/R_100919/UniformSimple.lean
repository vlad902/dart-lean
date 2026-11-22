module

public import DartLean.Slop.Rings.R_100919.Def
public import DartLean.Slop.Rings.R_118.Simplicity
public import DartLean.Slop.Rings.R_100919.UniformSimpleCore

@[expose] public section

/-! # Cohn's simple left PID is uniformly simple

For `T = K[t; α, δ]` (`R_118.Gen prm`) and `c ≠ 0`:

* `T/Tc` has finite length: it is Noetherian (`T` is a left PID), and Artinian because by left
  division with remainder it is spanned over `K` by `1, t, …, t^{deg c - 1}`, and its
  `T`-submodules are `K`-subspaces (`isArtinian_quotient`);
* `T` is simple and not left Artinian (`t` is a non-unit non-zero-divisor);

so `R_100919.UniformSimple.exists_mul_add_mul_mul_eq_one` gives `1 = u c + w c v`
(`exists_mul_add_mul_mul_eq_one`). -/

namespace DartLean

namespace R_100919

universe u

variable (prm : R_118.Param.{u})

/-- `K[t; α, δ]` is not left Artinian: `t` is a non-zero-divisor that is not a unit. -/
theorem not_isArtinianRing : ¬ IsArtinianRing (R_118.Gen prm) := by
  intro h
  have hX0 : (R_118.X prm : R_118.Gen prm) ≠ 0 := OrePoly.X_ne_zero _
  have hX : (R_118.X prm : R_118.Gen prm) ∈ nonZeroDivisors (R_118.Gen prm) :=
    mem_nonZeroDivisors_of_ne_zero hX0
  have hu : IsUnit (R_118.X prm : R_118.Gen prm) :=
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors hX
  exact OrePoly.not_isUnit_X prm.δ prm.alpha_injective hu

/-- `T/Tc` is Artinian for `c ≠ 0`: it is a finite-dimensional `K`-space, spanned by the images
of `tⁱ`, `i < deg c`. -/
theorem isArtinian_quotient {c : R_118.Gen prm} (hc : c ≠ 0) :
    IsArtinian (R_118.Gen prm) (R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) := by
  let _ : Module prm.K (R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) :=
    Module.compHom _ (R_118.C prm)
  let v : Fin (R_118.natDegree prm c) → R_118.Gen prm ⧸ (R_118.Gen prm ∙ c) :=
    fun i => Submodule.Quotient.mk (R_118.X prm ^ (i : ℕ))
  have hspan : ∀ x, x ∈ Submodule.span prm.K (Set.range v) := by
    intro x
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q, r, hfr, hr⟩ := R_118.exists_leftDiv prm hc f
    have hmk : (Submodule.Quotient.mk f : R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) =
        Submodule.Quotient.mk r := by
      rw [Submodule.Quotient.eq, hfr, add_sub_cancel_right]
      exact Submodule.mem_span_singleton.mpr ⟨q, rfl⟩
    rw [hmk, OrePoly.eq_sum_monomial prm.δ r, ← Submodule.mkQ_apply, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i < R_118.natDegree prm c := by
      have hcoeff := (OrePoly.mem_support_iff prm.δ).mp hi
      have hle := OrePoly.le_natDegree_of_ne_zero prm.δ hcoeff
      rcases hr with rfl | hr
      · exact absurd rfl hcoeff
      · exact lt_of_le_of_lt hle hr
    rw [OrePoly.monomial_eq, Submodule.mkQ_apply]
    have : (Submodule.Quotient.mk (OrePoly.C prm.δ (OrePoly.coeff prm.δ r i) *
        OrePoly.X prm.δ ^ i) : R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) =
        OrePoly.coeff prm.δ r i • v ⟨i, hi'⟩ := by
      change _ = R_118.C prm (OrePoly.coeff prm.δ r i) • Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)
  classical
  have : Module.Finite prm.K (R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) :=
    ⟨⟨Finset.univ.image v, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
      exact fun x _ => hspan x⟩⟩
  have hK : IsArtinian prm.K (R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) := inferInstance
  let emb : Submodule (R_118.Gen prm) (R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) ↪o
      Submodule prm.K (R_118.Gen prm ⧸ (R_118.Gen prm ∙ c)) :=
    OrderEmbedding.ofMapLEIff
      (fun N => { carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem,
                  smul_mem' := fun a x hx => N.smul_mem (R_118.C prm a) hx })
      (fun _ _ => Iff.rfl)
  exact emb.wellFoundedLT

/-- **Uniform simplicity of `K[t; α, δ]`**: every `c ≠ 0` has `1 = u c + w c v`. -/
theorem exists_mul_add_mul_mul_eq_one {c : R_118.Gen prm} (hc : c ≠ 0) :
    ∃ u w v : R_118.Gen prm, u * c + w * c * v = 1 := by
  have := isArtinian_quotient prm hc
  exact R_100919.UniformSimple.exists_mul_add_mul_mul_eq_one (not_isArtinianRing prm) hc

/-- Uniform simplicity of `T ⊆ D`, in the form used by `R_100919.P_79_right_ring`
(`K = 2`). -/
theorem uniformlySimple_Tsub : ∃ K : ℕ, ∀ c ∈ Tsub prm, c ≠ 0 → ∃ u w : Fin K → D prm,
    (∀ l, u l ∈ Tsub prm) ∧ (∀ l, w l ∈ Tsub prm) ∧ ∑ l, u l * c * w l = 1 := by
  refine ⟨2, ?_⟩
  rintro _ ⟨c, rfl⟩ hc0
  have hc : c ≠ 0 := fun h => hc0 (by rw [h, map_zero])
  obtain ⟨u, w, v, h⟩ := exists_mul_add_mul_mul_eq_one prm hc
  refine ⟨![ι prm u, ι prm w], ![1, ι prm v], fun l => ?_, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨u, rfl⟩, ⟨w, rfl⟩]
  · fin_cases l
    exacts [(Tsub prm).one_mem, ⟨v, rfl⟩]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, h, map_one]

end R_100919

end DartLean
