module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Rings.R_213.Basic
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Rings.R_212.Properties
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Completion.CountableMaximal
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Rings.R_212.P_87

@[expose] public section

/-! # `R_213`: ring-property facts

Proofs of `P_m` facts about `R_213` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000213`.**  `R_213 = R_212[[X]]` is a power
series ring over a commutative ring. -/
@[dart_ring_property]
theorem P_1_R_213 (prm : R_213.Param.{u}) : P_1 (R_213 prm) := by
  dsimp [P_1]
  infer_instance

end

section

universe u

/-! ### `RING_000213` (`R_212⟦X⟧`) is not co-Hopfian (`PROP_000083`)

`y₀` is a nonzerodivisor of `R_212` (`evQ'(y₀) = 1`), hence so is the constant series `C y₀`
(`R_213.C_mem_nonZeroDivisors`); but its constant coefficient lies in the maximal ideal
`M·R = ker evM'`, so it is not a unit. -/

/-- **`RING_000213` is not (left) co-Hopfian.** -/
@[dart_ring_property]
theorem not_P_83_left_R_213 (prm : R_213.Param.{u}) : ¬ P_83.left (R_213 prm) := by
  intro h
  set y := algebraMap (R_212Base prm) (R_212 prm) (y_212 prm 0) with hy
  have hQ : evQ_212' prm y = 1 := by simp [hy, y_212, φ_212]
  have hM : evM_212' prm y = 0 := by simp [hy, y_212]
  have hnzd := R_213.C_mem_nonZeroDivisors
    (R_212.mem_nonZeroDivisors_of_evQ'_ne_zero prm (r := y) (by rw [hQ]; exact one_ne_zero))
  have hu := h _ fun z hz => (mem_nonZeroDivisors_iff_right.mp hnzd) z hz
  have := ((hu.map PowerSeries.constantCoeff).map (evM_212' prm)).ne_zero
  rw [PowerSeries.constantCoeff_C] at this
  exact this hM

end

section

universe u

/-! ### `RING_000213` (`R_212⟦X⟧`) is not Goldie (`PROP_000086`)

The constants `g_n = C(x_{n+1}(y_n − 1))` satisfy `g_m g_n = 0` for `m ≠ n` and `g_n² ≠ 0`
(`R_212.fOrth_mul_fOrth`, `R_212.fOrth_mul_self_ne_zero`), so `Ann {g_m : m ≥ k}` strictly
increases and ACC on annihilators fails (`R_100222.not_P_89_of_orth`); Goldie includes it
(`T_116_mirror`).  `R_213` is commutative, so the left and right properties agree. -/

/-- **`RING_000213` is not (right) Goldie.** -/
@[dart_ring_property]
theorem not_P_86_right_R_213 (prm : R_213.Param.{u}) : ¬ P_86.right (R_213 prm) := by
  intro h
  have hl : P_86.left (R_213 prm) :=
    (RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h
  set g : ℕ → R_213 prm := fun n =>
    PowerSeries.C (algebraMap (R_212Base prm) (R_212 prm) (R_212.fOrth prm n))
  refine R_100222.not_P_89_of_orth g g (fun m n hmn => ?_) (fun n h0 => ?_)
    (T_116_mirror.mp hl).1
  · simp only [g]
    rw [← map_mul, ← map_mul, R_212.fOrth_mul_fOrth prm hmn, map_zero, map_zero]
  · simp only [g] at h0
    rw [← map_mul, ← map_mul, map_eq_zero_iff _ PowerSeries.C_injective] at h0
    exact R_212.fOrth_mul_self_ne_zero prm n
      (R_212.algebraMap_injective prm (h0.trans (map_zero _).symm))

end

section

universe u

/-! ### `RING_000213` (`R_212⟦X⟧`) is not coherent (`PROP_000087`)

The constant-coefficient map sends `ann(C x₀)` onto `ann_{R_212}(x₀)`: the constant coefficient
of a series killing `C x₀` kills `x₀`, and `C a` kills `C x₀` whenever `a` kills `x₀`.  The image
of a finitely generated ideal under a surjection is finitely generated, and `ann_{R_212}(x₀)` is
not (`R_212.not_fg_ann`).  Over a coherent ring annihilators of elements are finitely generated. -/

namespace R_213

variable (prm : R_212.Param.{u})

theorem map_ann_C (b : R_212 prm) :
    (leftAnnihilator ({C' prm b} : Set (R_213 prm))).map (cc prm)
      = leftAnnihilator ({b} : Set (R_212 prm)) := by
  ext a
  constructor
  · intro ha
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (cc_surjective prm)).mp ha
    rw [mem_leftAnnihilator_singleton] at hf ⊢
    have := congrArg (cc prm) hf
    rwa [map_mul, cc_C', map_zero] at this
  · intro ha
    rw [mem_leftAnnihilator_singleton] at ha
    exact (Ideal.mem_map_iff_of_surjective _ (cc_surjective prm)).mpr
      ⟨C' prm a, by rw [mem_leftAnnihilator_singleton, ← map_mul, ha, map_zero], cc_C' prm a⟩

end R_213

/-- **`RING_000213` is not (right) coherent.** -/
@[dart_ring_property]
theorem not_P_87_right_R_213 (prm : R_213.Param.{u}) : ¬ P_87.right (R_213 prm) := by
  intro h
  have hl : P_87.left (R_213 prm) :=
    (RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h
  have hfg := (fg_leftAnnihilator_singleton_of_coherent hl
    (R_213.C' prm (algebraMap (R_212Base prm) (R_212 prm) (x_212 prm 0)))).map (R_213.cc prm)
  rw [R_213.map_ann_C] at hfg
  exact R_212.not_fg_ann prm hfg

end

section

universe u

/-! ### `RING_000213` (`R_212⟦X⟧`) has zero socle (`PROP_000100`)

If `p` were a minimal nonzero ideal and `0 ≠ f ∈ p`, then `Xf ≠ 0` (`X` is a nonzerodivisor), so
`(Xf) = p ∋ f`, i.e. `f = cXf`; then `(1 − cX) f = 0` with `1 − cX` a unit, so `f = 0`. -/

namespace R_213

variable (prm : R_212.Param.{u})

theorem not_isAtom (p : Ideal (R_213 prm)) : ¬ IsAtom p := by
  intro hp
  obtain ⟨f, hfp, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
  have hle : Ideal.span {R_213.X' prm * f} ≤ p :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (p.mul_mem_left _ hfp))
  rcases hp.le_iff.mp hle with h | h
  · rw [Ideal.span_singleton_eq_bot] at h
    exact hf0 ((mem_nonZeroDivisors_iff_right.mp
      (MvPowerSeries.X_mem_nonZeroDivisors (R := R_212 prm))) f
      (by rw [mul_comm]; exact h))
  · have hf' : f ∈ Ideal.span {R_213.X' prm * f} := h ▸ hfp
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hf'
    have hu : IsUnit (1 - c * R_213.X' prm : R_213 prm) := by
      rw [R_213.isUnit_iff_cc]; simp
    apply hf0
    have : (1 - c * R_213.X' prm) * f = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hc, sub_self]
    exact hu.mul_right_eq_zero.mp this

theorem socle_eq_bot : Ring.socle (R_213 prm) = ⊥ := by
  rw [socle_eq_sSup_atoms]
  have : {p : Ideal (R_213 prm) | IsAtom p} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp => not_isAtom prm p hp
  rw [this, sSup_empty]

end R_213

/-- **`RING_000213` has zero (right) socle.** -/
@[dart_ring_property]
theorem not_P_100_right_R_213 (prm : R_213.Param.{u}) : ¬ P_100.right (R_213 prm) := fun h =>
  ((RingProperty.left_iff_right_of_isMulCommutative ⟨⟨mul_comm⟩⟩).mpr h)
    (R_213.socle_eq_bot prm)

end

section

universe u

/-! ### `RING_000213` (`R_212⟦X⟧`) is not normal (`PROP_000118`)

Let `Q' = Q·R + (X)`, the preimage of the maximal ideal `Q·R = ker evQ'` of `R_212` under the
constant coefficient.  A series outside `Q'` has constant coefficient outside `Q·R`, which is a
nonzerodivisor of `R_212` (`R_212.mem_nonZeroDivisors_of_evQ'_ne_zero`), so the series is a
nonzerodivisor (`R_213.mem_nonZeroDivisors_of_constantCoeff`) and `R_213 → R_213_{Q'}` is
injective.  The relation `x₀(y₀ − 1) = 0` with `x₀ ≠ 0 ≠ y₀ − 1` then shows `R_213_{Q'}` is not a
domain. -/

/-- **`RING_000213` is not normal.** -/
@[dart_ring_property]
theorem not_P_118_R_213 (prm : R_213.Param.{u}) : ¬ P_118 (R_213 prm) := by
  rintro ⟨_, h⟩
  set p : Ideal (R_213 prm) := (RingHom.ker (evQ_212' prm)).comap PowerSeries.constantCoeff
    with hp
  have : (RingHom.ker (evQ_212' prm)).IsPrime := (R_212.ker_evQ'_isMaximal prm).isPrime
  have : p.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hdom, -⟩ := h p
  have hinj : ∀ a : R_213 prm, algebraMap (R_213 prm) (Localization.AtPrime p) a = 0 → a = 0 := by
    intro a ha
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ a).mp ha
    have hnzd := R_213.mem_nonZeroDivisors_of_constantCoeff
      (R_212.mem_nonZeroDivisors_of_evQ'_ne_zero prm
        (r := PowerSeries.constantCoeff s) (fun h0 => hs h0))
    exact (mem_nonZeroDivisors_iff_left.mp hnzd) a hsa
  have hrel : (PowerSeries.C (algebraMap (R_212Base prm) (R_212 prm) (x_212 prm 0)) : R_213 prm)
      * PowerSeries.C (algebraMap (R_212Base prm) (R_212 prm) (y_212 prm 0 - 1)) = 0 := by
    rw [← map_mul, ← map_mul, R_212.x_mul_y_sub_one prm le_rfl, map_zero, map_zero]
  have h2 := congrArg (algebraMap (R_213 prm) (Localization.AtPrime p)) hrel
  rw [map_mul, map_zero] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact R_212.x_zero_ne_zero prm (PowerSeries.C_injective ((hinj _ h3).trans (map_zero _).symm))
  · exact R_212.y_zero_sub_one_ne_zero prm
      (PowerSeries.C_injective ((hinj _ h3).trans (map_zero _).symm))

end

section

universe u

/-- **`RING_000213` (`R_212[[X]]`) is not countable (`PROP_000149`, lacks)**, for every choice of the
field `K`: `f ↦ Σ f(n) Xⁿ` with `{0,1}` coefficients injects `ℕ → Bool` (uncountable) into the power
series ring over the nontrivial ring `R_212`. -/
@[dart_ring_property]
theorem not_P_149_R_213 (prm : R_213.Param.{u}) : ¬ P_149 (R_213 prm) := by
  intro h
  change Countable (PowerSeries (R_212 prm)) at h
  let g : (ℕ → Bool) → PowerSeries (R_212 prm) := fun f =>
    PowerSeries.mk fun n => if f n then (1 : R_212 prm) else 0
  have hg : Function.Injective g := by
    intro f f' hff
    funext n
    have h1 := congrArg (PowerSeries.coeff n) hff
    simp only [g, PowerSeries.coeff_mk] at h1
    by_cases a : f n <;> by_cases b : f' n <;> simp_all
  have := uncountable_nat_arrow_bool
  exact not_countable (α := ℕ → Bool) hg.countable

end

end DartLean
