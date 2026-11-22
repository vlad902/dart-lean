module

public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.Rings.R_127.Properties
public import Mathlib.Algebra.DualNumber

@[expose] public section

namespace DartLean

universe u v

/-! # `RING_000127` is **not** analytically normal (`PROP_000119`, *lacks*)

Nagata (*Local Rings*, App. Ex. 7, p. 211): *"The completion of the ring is
`K[[x, y]][X]/(X² − z)`.  Since `z = (y + w)²`, `X² − z = (X − (y + w))(X + (y + w))`, whence the
zero ideal of the completion of the local ring has two prime divisors."*

We do not identify the completion `R̂`; we only need the factorization inside it.  The element
`u = y + w ∈ R̂` is the `𝔪`-adic limit of `y + ∑_{j≤n} aⱼxʲ ∈ R` (`R_127.Core.uHat`), and
`z − (y + ∑_{j≤n} aⱼxʲ)² = xⁿ·z_{n+1} ∈ 𝔪ⁿ` (Nagata's defining equation), so `u² = z = W²` in
`R̂` and `(W − u)(W + u) = 0`.  Both factors are nonzero, detected by the map
`R̂ → R/𝔪² → κ[ε]`, `W ↦ ε`, `S ∋ s ↦ s mod 𝔪_S`, which kills `u` (its level-2 approximation
lies in `𝔪`) and sends `W ∓ u ↦ ε`.  Then `R̂` is not normal: its localization at the preimage
of the maximal ideal of `κ[ε]` is not a domain (`R_127.Core.not_isNormalRing_of_mul_eq_zero`). -/

namespace R_127.Core

open PowerSeries

open DualNumber TrivSqZeroExt

/-- **The obstruction.**  If `α * β = 0` in `B` and a ring map `Ψ : B → κ[ε]` sends both `α` and
`β` to `ε`, then `B` is not normal: its localization at `p = ker(fst ∘ Ψ)` is not a domain. -/
theorem not_isNormalRing_of_mul_eq_zero {B : Type u} {κ : Type v} [CommRing B] [Field κ]
    (Ψ : B →+* DualNumber κ) {α β : B} (h : α * β = 0) (hα : Ψ α = ε) (hβ : Ψ β = ε) :
    ¬ IsNormalRing B := by
  intro hn
  let q : B →+* κ := (fstHom κ κ κ).toRingHom.comp Ψ
  let p : Ideal B := RingHom.ker q
  have hp : p.IsPrime := RingHom.ker_isPrime q
  obtain ⟨hd, -⟩ := hn p hp
  have hunit : ∀ y : p.primeCompl, IsUnit (Ψ y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    exact y.property
  let Ψ' : Localization.AtPrime p →+* DualNumber κ :=
    IsLocalization.lift (M := p.primeCompl) (S := Localization.AtPrime p) hunit
  have h' : algebraMap B (Localization.AtPrime p) α * algebraMap B (Localization.AtPrime p) β
      = 0 := by rw [← map_mul, h, map_zero]
  have hε : (ε : DualNumber κ) ≠ 0 := fun h0 => by simpa using congrArg snd h0
  rcases mul_eq_zero.mp h' with h0 | h0
  · have := congrArg Ψ' h0
    simp only [Ψ', IsLocalization.lift_eq, hα, map_zero] at this
    exact hε this
  · have := congrArg Ψ' h0
    simp only [Ψ', IsLocalization.lift_eq, hβ, map_zero] at this
    exact hε this

variable (prm : R_127.Param.{u})

/-- `κ = S/𝔪_S`. -/
abbrev κ : Type u := IsLocalRing.ResidueField (S_127 prm)

/-- `S → κ[ε]`, `s ↦ (s mod 𝔪_S)`. -/
noncomputable def toDualS : S_127 prm →+* DualNumber (κ prm) :=
  (TrivSqZeroExt.inlHom _ _).comp (IsLocalRing.residue (S_127 prm))

/-- **`R → κ[ε]`, `W ↦ ε`**: well defined because `z ∈ 𝔪_S`. -/
noncomputable def toDual : AdjoinRoot (f_127 prm) →+* DualNumber (κ prm) :=
  AdjoinRoot.lift (toDualS prm) DualNumber.eps (by
    rw [f_127, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, toDualS,
      RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).mpr (zS_127_mem_maximalIdeal prm),
      map_zero, pow_two, DualNumber.eps_mul_eps, sub_zero])

/-- `toDual`, typed on `R_127 prm`. -/
noncomputable def toDualR : R_127 prm →+* DualNumber (κ prm) := toDual prm

/-- `T → R`. -/
noncomputable def phi : R_127T prm →+* R_127 prm :=
  (AdjoinRoot.of (f_127 prm)).comp (algebraMap (R_127T prm) (S_127 prm))

theorem toDualR_phi_of_mem {t : R_127T prm} (ht : t ∈ I_127 prm) : toDualR prm (phi prm t) = 0 := by
  change toDual prm (AdjoinRoot.of (f_127 prm) (algebraMap (R_127T prm) (S_127 prm) t)) = 0
  rw [toDual, AdjoinRoot.lift_of, toDualS, RingHom.comp_apply,
    (IsLocalRing.residue_eq_zero_iff _).mpr, map_zero]
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (I_127 prm) (S_127 prm)]
  exact Ideal.mem_map_of_mem _ ht

/-- `W ∈ R`. -/
noncomputable def WR : R_127 prm := AdjoinRoot.root (f_127 prm)

theorem toDualR_root : toDualR prm (WR prm) = DualNumber.eps := by
  change toDual prm (AdjoinRoot.root (f_127 prm)) = _
  rw [toDual, AdjoinRoot.lift_root]

theorem phi_mem_maximalIdeal {t : R_127T prm} (ht : t ∈ I_127 prm) :
    phi prm t ∈ IsLocalRing.maximalIdeal (R_127 prm) := by
  intro hu
  have h := hu.map (toDualR prm)
  rw [toDualR_phi_of_mem prm ht] at h
  exact not_isUnit_zero h

/-- `fst ∘ toDual : R → κ` is surjective. -/
theorem fst_toDualR_surjective :
    Function.Surjective fun r : R_127 prm => fst (toDualR prm r) := by
  intro a
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective a
  refine ⟨AdjoinRoot.of (f_127 prm) s, ?_⟩
  change fst (toDual prm (AdjoinRoot.of (f_127 prm) s)) = _
  rw [toDual, AdjoinRoot.lift_of]
  rfl

theorem fst_toDualR_eq_zero {r : R_127 prm} (hr : r ∈ IsLocalRing.maximalIdeal (R_127 prm)) :
    fst (toDualR prm r) = 0 := by
  let q : R_127 prm →+* κ prm := (fstHom (κ prm) _ _).toRingHom.comp (toDualR prm)
  have hmax : (RingHom.ker q).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective q (fst_toDualR_surjective prm)
  rw [← IsLocalRing.eq_maximalIdeal hmax] at hr
  exact hr

theorem toDualR_eq_zero_of_mem_sq {r : R_127 prm}
    (hr : r ∈ IsLocalRing.maximalIdeal (R_127 prm) ^ 2) : toDualR prm r = 0 := by
  rw [pow_two] at hr
  refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [map_mul]
    ext
    · simp [fst_toDualR_eq_zero prm ha]
    · simp [fst_toDualR_eq_zero prm ha, fst_toDualR_eq_zero prm hb]
  · rw [map_add, ha, hb, add_zero]

/-- The completion `R̂`. -/
abbrev RHat : Type u := AdicCompletion (IsLocalRing.maximalIdeal (R_127 prm)) (R_127 prm)

/-- **`R̂ → R/𝔪² → κ[ε]`.** -/
noncomputable def toDualHat : RHat prm →+* DualNumber (κ prm) :=
  (Ideal.Quotient.lift _ (toDualR prm) fun _ hr => toDualR_eq_zero_of_mem_sq prm hr).comp
    (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (R_127 prm)) 2).toRingHom

theorem toDualHat_algebraMap (r : R_127 prm) :
    toDualHat prm (algebraMap _ _ r) = toDualR prm r := by
  simp only [toDualHat, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk]

/-! ### `u = y + w` in `R̂` -/

/-- `∑_{j<n} aⱼxʲ ∈ T`. -/
noncomputable def truncT (n : ℕ) : R_127T prm :=
  ∑ j ∈ Finset.range n, algebraMap (R_127k prm) (R_127T prm) (coeff j prm.w) * xElt prm.w ^ j

theorem coe_truncT (n : ℕ) : (truncT prm n : A (R_127k prm)) = trunc prm.w n := by
  rw [trunc_eq_sum, truncT]
  push_cast
  rfl

/-- Nagata's defining equation, in `T`: `z − (y + ∑_{j≤i+1} aⱼxʲ)² = x^{i+1}·z_{i+2}`. -/
theorem zsElt_zero_sub_sq (i : ℕ) :
    zsElt prm.w 0 - (yElt prm.w + truncT prm (i + 2)) ^ 2
      = xElt prm.w ^ (i + 1) * zsElt prm.w (i + 1) := by
  apply Subtype.ext
  push_cast
  rw [coe_truncT]
  exact (xA_pow_mul_zs prm.w i).symm

theorem y_add_truncT_mem (n : ℕ) : yElt prm.w + truncT prm n ∈ I_127 prm := by
  refine Ideal.add_mem _ (yElt_mem_I prm.w) (Ideal.sum_mem _ fun j _ => ?_)
  rcases j with _ | j
  · have h0 : coeff 0 prm.w = 0 := prm.constantCoeff_eq
    simp [h0]
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (xElt_mem_I prm.w) _ (by omega))

/-- The approximations `y + ∑_{j≤n} aⱼxʲ ∈ R`. -/
noncomputable def uSeq (n : ℕ) : R_127 prm := phi prm (yElt prm.w + truncT prm (n + 1))

theorem phi_x_mem : phi prm (xElt prm.w) ∈ IsLocalRing.maximalIdeal (R_127 prm) :=
  phi_mem_maximalIdeal prm (xElt_mem_I prm.w)

theorem smul_top_eq (n : ℕ) :
    (IsLocalRing.maximalIdeal (R_127 prm) ^ n • ⊤ : Submodule (R_127 prm) (R_127 prm))
      = IsLocalRing.maximalIdeal (R_127 prm) ^ n := by
  ext x; simp

/-- **`u = y + w ∈ R̂`**, the `𝔪`-adic limit of `uSeq`. -/
noncomputable def uHat : RHat prm :=
  AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ (uSeq prm) fun n => by
    rw [SModEq.sub_mem, smul_top_eq]
    have e : uSeq prm n - uSeq prm (n + 1)
        = -(phi prm (algebraMap (R_127k prm) (R_127T prm) (coeff (n + 1) prm.w))
            * phi prm (xElt prm.w) ^ (n + 1)) := by
      simp only [uSeq, truncT, Finset.sum_range_succ (n := n + 1), map_add, map_mul, map_pow]
      ring
    rw [e]
    refine neg_mem_iff.mpr (Ideal.mul_mem_left _ _ ?_)
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow (phi_x_mem prm) _))

theorem evalₐ_uHat (n : ℕ) :
    AdicCompletion.evalₐ _ n (uHat prm) = Ideal.Quotient.mk _ (uSeq prm n) := by
  simp [uHat]

/-- `W ∈ R̂`. -/
noncomputable def WHat : RHat prm := algebraMap (R_127 prm) (RHat prm) (WR prm)

theorem root_sq : WR prm ^ 2 = phi prm (zsElt prm.w 0) := by
  have h : AdjoinRoot.mk (f_127 prm) (Polynomial.X ^ 2 - Polynomial.C (zS_127 prm)) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

/-- **`W² = u²` in `R̂`.** -/
theorem WHat_sq : WHat prm ^ 2 = uHat prm ^ 2 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_pow, map_pow, WHat, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, evalₐ_uHat,
    ← map_pow, ← map_pow, root_sq, Ideal.Quotient.eq]
  rcases n with _ | i
  · simp
  · rw [uSeq, ← map_pow, ← map_sub, zsElt_zero_sub_sq, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (phi_x_mem prm) _)

theorem toDualHat_uHat : toDualHat prm (uHat prm) = 0 := by
  simp only [toDualHat, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalₐ_uHat, Ideal.Quotient.lift_mk]
  exact toDualR_phi_of_mem prm (y_add_truncT_mem prm _)

theorem toDualHat_WHat : toDualHat prm (WHat prm) = ε := by
  rw [WHat, toDualHat_algebraMap, toDualR_root]

/-- **The completion of `RING_000127` is not normal**: `(W − u)(W + u) = 0` with both factors
nonzero. -/
theorem not_isNormalRing_completion : ¬ IsNormalRing (RHat prm) := by
  refine not_isNormalRing_of_mul_eq_zero (toDualHat prm)
    (α := WHat prm - uHat prm) (β := WHat prm + uHat prm) ?_ ?_ ?_
  · rw [show (WHat prm - uHat prm) * (WHat prm + uHat prm) = WHat prm ^ 2 - uHat prm ^ 2 by ring,
      WHat_sq, sub_self]
  · rw [map_sub, toDualHat_WHat, toDualHat_uHat, sub_zero]
  · rw [map_add, toDualHat_WHat, toDualHat_uHat, add_zero]

end R_127.Core

/-- **`RING_000127` lacks `PROP_000119`** ("analytically normal"), as DaRT records: Nagata's
`X² − z = (X − (y + w))(X + (y + w))` in the completion.  `P_119` is symmetric. -/
@[dart_ring_property]
theorem not_P_119_R_127 (prm : R_127.Param.{u}) : ¬ P_119 (R_127 prm) := by
  rintro ⟨_, _, hnorm⟩
  exact R_127.Core.not_isNormalRing_completion prm hnorm

end DartLean
