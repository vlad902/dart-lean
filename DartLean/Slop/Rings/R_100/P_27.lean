module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Rings.R_100.Kill
public import Mathlib.Tactic.LinearCombination
public import DartLean.Slop.Rings.R_100.Primes

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000100 × PROP_000027` (stable range 1): **has**

`R = S⁻¹ℚ[x]`; units are the `h/s` with `h ∈ S`.  Given `xa + b = 1` with `a = f/s ≠ 0`,
`b = g/t`, no `P_i` contains both `f` and `g` (else `1 ∈ Q_i`).  Pick a block `I_J` avoiding the
variables of `f, g`, and `N ∈ I_J`; put `y = x_N t / s`, so `a + yb = (f + x_N g)/s`.  If
`f + x_N g ∈ P_i`:
* `i = J`: killing `I_J` gives `f ∈ P_J`, and `f` has no variable in `I_J`, so `f = 0`;
* `i ≠ J`: killing `I_i` gives `ε f + x_N ε g = 0`; killing `x_N` too (which fixes `ε f`) gives
  `ε f = 0`, hence `ε g = 0`, i.e. `f, g ∈ P_i`.
Either way a contradiction, so `f + x_N g ∈ S` and `a + yb` is a unit. -/

open R_100

/-- **`RING_000100` has stable range one.** -/
@[dart_ring_property]
theorem P_27_R_100 (prm : R_100.Param) : P_27 (R_100 prm) := by
  classical
  intro a b x hx
  set A := algebraMap R_100Poly (R_100 prm)
  by_cases ha0 : a = 0
  · refine ⟨1, ?_⟩
    rw [ha0, mul_zero, zero_add] at hx
    simp [ha0, hx]
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S_100 prm) a
  obtain ⟨⟨g, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S_100 prm) b
  simp only at ha0 hx ⊢
  have hf0 : f ≠ 0 := by rintro rfl; exact ha0 (IsLocalization.mk'_zero _)
  -- `f ∈ P_i` puts `a` in `Q_i`
  have hmemQ : ∀ i {u : R_100Poly} (w : S_100 prm), u ∈ R_100P prm i →
      IsLocalization.mk' (R_100 prm) u w ∈ R_100.Q prm i := fun i u w hu => by
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hu)
  have hcomax : ∀ i, f ∈ R_100P prm i → g ∈ R_100P prm i → False := fun i hf hg => by
    have h1 : (1 : R_100 prm) ∈ R_100.Q prm i := by
      rw [← hx]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmemQ i s hf)) (hmemQ i t hg)
    exact R_100.Q_ne_top prm i ((Ideal.eq_top_iff_one _).mpr h1)
  -- a block `I_J` avoiding the variables of `f` and `g`
  set idx : ℕ → ℕ := fun v => (prm.partition v).exists.choose
  have hidx : ∀ v, v ∈ prm.I (idx v) := fun v => (prm.partition v).exists.choose_spec
  set V : Finset ℕ := f.vars ∪ g.vars
  set J : ℕ := V.sup idx + 1
  have hJV : ∀ v ∈ V, v ∉ prm.I J := fun v hv hvJ => by
    have h1 := R_100.index_eq prm (hidx v) hvJ
    have h2 : idx v ≤ V.sup idx := Finset.le_sup hv
    omega
  obtain ⟨N, hN⟩ := R_100.nonempty_I prm (i := J) (by omega)
  have hNf : N ∉ f.vars := fun h => hJV N (Finset.mem_union_left _ h) hN
  have hNg : N ∉ g.vars := fun h => hJV N (Finset.mem_union_right _ h) hN
  set h : R_100Poly := f + X N * g
  have hS : h ∈ S_100 prm := by
    rw [← SetLike.mem_coe, coe_S_100, Set.mem_iInter]
    intro i hi
    have hε : ε (prm.I i) h = 0 := mem_span_iff_ε_eq_zero.mp hi
    by_cases hiJ : i = J
    · rw [hiJ] at hε
      rw [map_add, map_mul, ε_X_of_mem hN, zero_mul, add_zero] at hε
      have hfP : f ∈ R_100P prm J := mem_span_iff_ε_eq_zero.mpr hε
      exact hf0 (R_100.eq_zero_of_mem_span_X_image hfP
        fun v hv => hJV v (Finset.mem_union_left _ hv))
    · have hNi : N ∉ prm.I i := fun h' => hiJ (R_100.index_eq prm h' hN)
      rw [map_add, map_mul, ε_X_of_notMem hNi] at hε
      -- kill `x_N` as well
      have hk := congrArg (ε {N}) hε
      rw [map_add, map_mul, ε_X_of_mem (Set.mem_singleton N), zero_mul, add_zero, map_zero] at hk
      have hcomm := congrArg (fun F : R_100Poly →ₐ[ℚ] R_100Poly => F f) (ε_comm {N} (prm.I i))
      simp only [AlgHom.comp_apply] at hcomm
      rw [hcomm, ε_eq_self (s := {N}) (fun j hj hjN => hNf (by
        rw [Set.mem_singleton_iff] at hjN; exact hjN ▸ hj))] at hk
      rw [hk, zero_add, mul_eq_zero] at hε
      have hεg : ε (prm.I i) g = 0 := hε.resolve_left (X_ne_zero N)
      exact hcomax i (mem_span_iff_ε_eq_zero.mpr hk) (mem_span_iff_ε_eq_zero.mpr hεg)
  refine ⟨IsLocalization.mk' (R_100 prm) (X N * (t : R_100Poly)) s, ?_⟩
  -- `(a + y b) · s = h`
  have hkey : (IsLocalization.mk' (R_100 prm) f s +
      IsLocalization.mk' (R_100 prm) (X N * (t : R_100Poly)) s * IsLocalization.mk' (R_100 prm) g t) * A s
      = A h := by
    have e1 : IsLocalization.mk' (R_100 prm) f s * A s = A f := IsLocalization.mk'_spec _ _ _
    have e2 : IsLocalization.mk' (R_100 prm) (X N * (t : R_100Poly)) s * A s = A (X N * (t : R_100Poly)) :=
      IsLocalization.mk'_spec _ _ _
    have e3 : IsLocalization.mk' (R_100 prm) g t * A t = A g := IsLocalization.mk'_spec _ _ _
    simp only [h, map_add, map_mul] at e2 ⊢
    linear_combination e1 + IsLocalization.mk' (R_100 prm) g t * e2 + A (X N) * e3
  have hu : IsUnit (A h) := IsLocalization.map_units (R_100 prm) ⟨h, hS⟩
  rw [← hkey] at hu
  exact isUnit_of_mul_isUnit_left hu

end DartLean
