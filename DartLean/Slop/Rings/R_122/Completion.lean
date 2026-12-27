module

public import DartLean.Slop.Rings.R_122.Def
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Completion.CompletionBaseChange
public import DartLean.Slop.Modules.PruferPadicModule
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

open IsLocalRing
open _root_.DartLean.TrivSqZeroExt

/-! # The completion of `R_122 = T(ℤ₂, ℚ₂/ℤ₂)` at its maximal ideal is `ℤ₂ = R_84`

Let `I = {(a, m) : 2 ∣ a}` be the maximal ideal of `R_122`.  Because `ℚ₂/ℤ₂` is divisible,
`Iⁿ = 2ⁿℤ₂ ⋉ ℚ₂/ℤ₂` — the whole square-zero part survives in every power — so
`R_122 ⧸ Iⁿ ≅ ℤ₂ ⧸ 2ⁿ` via the first projection, and the `I`-adic completion of `R_122` is the
`2`-adic completion of `ℤ₂`, i.e. `ℤ₂` itself (`R_122.adicCompletionEquiv`).

So the pseudo-Frobenius (self-injective, Kasch, finitely cogenerated, …) ring `R_122` has the
non-pseudo-Frobenius completion `ℤ₂`: one witness for many `MP_13` (`I`-adic completion)
refutations. -/

/-- The projection `T(B, Q/B) ↠ B`, as a ring homomorphism `R_122 →+* R_84`. -/
noncomputable def R_122toR_84 : R_122 →+* R_84 := fstRingHom ℤ_[2] Zpinf

namespace R_122

/-- The maximal ideal of `R_122`, pulled back from `2ℤ₂`. -/
noncomputable def maxI : Ideal R_122 := (maximalIdeal ℤ_[2]).comap R_122toR_84

theorem maxI_ne_top : maxI ≠ ⊤ := fun h => by
  have : (1 : R_122) ∈ maxI := h ▸ Submodule.mem_top
  rw [maxI, Ideal.mem_comap, map_one] at this
  exact (maximalIdeal.isMaximal ℤ_[2]).ne_top ((Ideal.eq_top_iff_one _).mpr this)

theorem inl_two_mem : (TrivSqZeroExt.inl (2 : ℤ_[2]) : R_122) ∈ maxI := by
  change R_122toR_84 (TrivSqZeroExt.inl 2) ∈ maximalIdeal ℤ_[2]
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span rfl

/-- **The key divisibility step**: anything whose first coordinate lies in `2ⁿℤ₂` lies in `Iⁿ`. -/
theorem mem_maxI_pow {n : ℕ} (x : R_122) (hx : R_122toR_84 x ∈ maximalIdeal ℤ_[2] ^ n) :
    x ∈ maxI ^ n := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at hx
  obtain ⟨b, hb⟩ := hx
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ x.snd
  let T := TrivSqZeroExt ℤ_[2] Zpinf
  let b' : ℤ_[2] := b
  let x' : T := x
  have hfst : x'.fst = b' * 2 ^ n := by exact_mod_cast hb.symm
  have hdecomp : x' = (TrivSqZeroExt.inl (2 : ℤ_[2]) : T) ^ n *
      (TrivSqZeroExt.inl b' + TrivSqZeroExt.inr (Zpinf.mk (q / 2 ^ n))) := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, mul_comm, hfst]
      rfl
    · rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, DartLean.Zpinf.smul_mk]
      change x.snd = _
      rw [← hq]
      congr 1
      push_cast
      field_simp
      norm_cast
  change x' ∈ maxI ^ n
  rw [hdecomp]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow inl_two_mem n)

/-- **`R_122` completed at its maximal ideal is `ℤ₂`.** -/
noncomputable def adicCompletionEquiv : AdicCompletion maxI R_122 ≃+* ℤ_[2] :=
  (adicCompletionEquivOfLevelwise R_122toR_84 Ideal.map_comap_le fun n =>
    bijective_level R_122toR_84 Ideal.map_comap_le n
      (fun y => ⟨(TrivSqZeroExt.inl (show ℤ_[2] from y) : TrivSqZeroExt ℤ_[2] Zpinf), by
        have : R_122toR_84 (TrivSqZeroExt.inl (show ℤ_[2] from y) : TrivSqZeroExt ℤ_[2] Zpinf) =
          y := rfl
        rw [this, sub_self]; exact zero_mem _⟩)
      (fun x hx => mem_maxI_pow x hx)).trans
    (AdicCompletion.ofAlgEquiv (maximalIdeal ℤ_[2])).symm.toRingEquiv

end R_122

end DartLean
