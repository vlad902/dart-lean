module

public import DartLean.Slop.RingProperties.P_176.SemiNoetherian
public import DartLean.Slop.RingProperties.P_6.Def
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Jacobson.Ideal

@[expose] public section

/-! # `R_100202`: convergent real sequences

`R_100202` is the ring of convergent real sequences and `K ⊆ R_100202` the ideal of
eventually-zero sequences.

* `R_100202` is semiprimitive (`R_100202_jacobson_eq`): evaluation at each index is a ring hom to
  `ℝ`, and a constant sequence detects any nonzero coordinate.  Hence `R_100202` is
  semi-Noetherian (`P_176_left_R_100202`).
* `K` has local units (`exists_mul_eq`): an eventually-zero `x` is fixed by the indicator of an
  initial segment, which is itself eventually zero.  So the `K`-adic completion of `R_100202` is
  `R_100202 ⧸ K` (`not_MP_13_of_surjective_ker_localUnits`).
* `A = R_100202 ⧸ K` (sequences "at infinity") is **not** semi-Noetherian (`not_P_176_A`): the
  image `N` of the null sequences is nonzero, lies in `J(A)` (a sequence tending to `1` is
  invertible modulo `K`), and satisfies `N = N²` (`x = √|x| · (x / √|x|)`), so it has no maximal
  subideal (`not_P_176_of_le_jacobson_of_le_mul`).
-/

namespace DartLean

open Filter Topology

/-- The ring of convergent real sequences. -/
def R_100202 : Subring (ℕ → ℝ) where
  carrier := {x | ∃ L, Tendsto x atTop (𝓝 L)}
  one_mem' := ⟨1, tendsto_const_nhds⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, ha.mul hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.add hb⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, ha.neg⟩

namespace R_100202

/-- The ideal of eventually-zero sequences. -/
def K : Ideal R_100202 where
  carrier := {x | ∀ᶠ n in atTop, (x : ℕ → ℝ) n = 0}
  add_mem' := fun ha hb => by
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' := fun c x hx => by
    filter_upwards [hx] with n h
    change (c : ℕ → ℝ) n * (x : ℕ → ℝ) n = 0
    rw [h, mul_zero]

/-- The ideal of null sequences. -/
def c0 : Ideal R_100202 where
  carrier := {x | Tendsto (x : ℕ → ℝ) atTop (𝓝 0)}
  add_mem' := fun {a b} ha hb => by
    rw [← add_zero (0 : ℝ)]
    exact (ha.add hb :)
  zero_mem' := tendsto_const_nhds
  smul_mem' := fun c x hx => by
    obtain ⟨L, hL⟩ := c.property
    change Tendsto (fun n => (c : ℕ → ℝ) n * (x : ℕ → ℝ) n) atTop (𝓝 0)
    simpa using hL.mul hx

/-- Evaluation at an index, as a ring hom. -/
def evalAt (n : ℕ) : R_100202 →+* ℝ := (Pi.evalRingHom (fun _ : ℕ => ℝ) n).comp R_100202.subtype

end R_100202

theorem R_100202_jacobson_eq : Ring.jacobson R_100202 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ring.mem_jacobson_iff] at hx
  rw [Ideal.mem_bot]
  refine Subtype.ext (funext fun n => ?_)
  by_contra hn
  let c : ℝ := -((x : ℕ → ℝ) n)⁻¹
  let y : R_100202 := ⟨fun _ => c, c, tendsto_const_nhds⟩
  have hu := (hx y).map (R_100202.evalAt n)
  have : R_100202.evalAt n (x * y + 1) = 0 := by
    have hn' : (x : ℕ → ℝ) n ≠ 0 := hn
    change (x : ℕ → ℝ) n * c + 1 = 0
    simp only [c, mul_neg, mul_inv_cancel₀ hn']
    ring
  rw [this] at hu
  exact not_isUnit_zero hu

theorem P_6_R_100202 : P_6 R_100202 := R_100202_jacobson_eq

theorem P_176_left_R_100202 : P_176.left R_100202 :=
  P_176_of_jacobson_eq_bot R_100202_jacobson_eq

namespace R_100202

theorem exists_mul_eq {x : R_100202} (hx : x ∈ K) : ∃ e ∈ K, x * e = x := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hx
  let e' : ℕ → ℝ := fun n => if n < N₀ then 1 else 0
  have he'0 : ∀ᶠ n in atTop, e' n = 0 :=
    eventually_atTop.mpr ⟨N₀, fun n hn => by simp [e', not_lt.mpr hn]⟩
  let e : R_100202 := ⟨e', 0, tendsto_const_nhds.congr' (he'0.mono fun _ h => h.symm)⟩
  refine ⟨e, he'0, Subtype.ext (funext fun n => ?_)⟩
  change (x : ℕ → ℝ) n * e' n = (x : ℕ → ℝ) n
  by_cases h : n < N₀
  · simp [e', h]
  · rw [hN₀ n (not_lt.mp h), zero_mul]

theorem one_notMem_K : (1 : R_100202) ∉ K := fun h => by
  obtain ⟨n, hn⟩ := h.exists
  exact one_ne_zero hn

/-- `A = R_100202 ⧸ K`, convergent sequences "at infinity". -/
abbrev A : Type := R_100202 ⧸ K

instance : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun h => one_notMem_K (h ▸ trivial)

/-- A nonzero ideal `N ≤ J(T)` with `N ≤ N²` has no maximal subideal. -/
theorem not_P_176_of_le_jacobson_of_le_mul {T : Type*} [CommRing T] {N : Ideal T}
    (h0 : N ≠ ⊥) (hJ : N ≤ Ring.jacobson T) (hsq : N ≤ N * N) : ¬ P_176.left T := by
  intro hP
  obtain ⟨M, hMN, hne, hmax⟩ := hP N h0
  obtain ⟨x, hxN, hxM⟩ : ∃ x ∈ N, x ∉ M := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hMN h)
  have hsup : M ⊔ Ideal.span {x} = N := by
    rcases hmax (M ⊔ Ideal.span {x}) le_sup_left
      (sup_le hMN ((Ideal.span_singleton_le_iff_mem _).mpr hxN)) with h | h
    · refine absurd ?_ hxM
      rw [← h]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
    · exact h
  have hx : x ∈ N * (M ⊔ Ideal.span {x}) := by
    rw [hsup]; exact hsq hxN
  rw [Ideal.mul_sup] at hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  have hy' : y ∈ M := Ideal.mul_le_right hy
  obtain ⟨a, ha, rfl⟩ := Ideal.mem_mul_span_singleton.mp hz
  have h1 : (1 - a) * x = y := by linear_combination (-1 : T) * hyz
  have hu : IsUnit (1 - a) := by
    have := (Ring.mem_jacobson_iff.mp (hJ ha)) (-1)
    simpa [sub_eq_add_neg, add_comm] using this
  apply hxM
  obtain ⟨u, hu'⟩ := hu
  have : x = (u⁻¹ : Tˣ) * y := by
    rw [← h1, ← hu', ← mul_assoc]; simp
  rw [this]
  exact M.mul_mem_left _ hy'

theorem c0_le_mul : c0 ≤ c0 * c0 := by
  intro x hx
  have hx' : Tendsto (x : ℕ → ℝ) atTop (𝓝 0) := hx
  let s : ℕ → ℝ := fun n => √|(x : ℕ → ℝ) n|
  let t : ℕ → ℝ := fun n => (x : ℕ → ℝ) n / √|(x : ℕ → ℝ) n|
  have hs : Tendsto s atTop (𝓝 0) := by
    have habs : Tendsto (fun n => |(x : ℕ → ℝ) n|) atTop (𝓝 0) := by
      simpa using hx'.abs
    have := (Real.continuous_sqrt.tendsto 0).comp habs
    simpa [s, Function.comp_def] using this
  have ht : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hs
    simp only [t, s, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_ne ((x : ℕ → ℝ) n) 0 with h | h
    · simp [h]
    · have hpos : 0 < √|(x : ℕ → ℝ) n| := Real.sqrt_pos.mpr (abs_pos.mpr h)
      rw [div_le_iff₀ hpos, Real.mul_self_sqrt (abs_nonneg _)]
  let sB : R_100202 := ⟨s, 0, hs⟩
  let tB : R_100202 := ⟨t, 0, ht⟩
  have hst : x = sB * tB := by
    refine Subtype.ext (funext fun n => ?_)
    change (x : ℕ → ℝ) n = s n * t n
    simp only [s, t]
    rcases eq_or_ne ((x : ℕ → ℝ) n) 0 with h | h
    · simp [h]
    · have hpos : √|(x : ℕ → ℝ) n| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr h)).ne'
      field_simp
  rw [hst]
  exact Ideal.mul_mem_mul (show Tendsto s atTop (𝓝 0) from hs) (show Tendsto t atTop (𝓝 0) from ht)

theorem not_P_176_A : ¬ P_176.left A := by
  let N : Ideal A := c0.map (Ideal.Quotient.mk K)
  refine not_P_176_of_le_jacobson_of_le_mul (N := N) ?_ ?_ ?_
  · intro h
    let x : R_100202 := ⟨fun n => 1 / ((n : ℝ) + 1), 0, tendsto_one_div_add_atTop_nhds_zero_nat⟩
    have hx : x ∈ c0 := tendsto_one_div_add_atTop_nhds_zero_nat
    have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk K) hx
    rw [show Ideal.map (Ideal.Quotient.mk K) c0 = ⊥ from h, Ideal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem] at hmem
    obtain ⟨n, hn⟩ := hmem.exists
    change 1 / ((n : ℝ) + 1) = 0 at hn
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [Ring.mem_jacobson_iff]
    intro y'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    obtain ⟨L, hL⟩ := y.property
    let w : R_100202 := x * y + 1
    have hw : Tendsto (w : ℕ → ℝ) atTop (𝓝 1) := by
      change Tendsto (fun n => (x : ℕ → ℝ) n * (y : ℕ → ℝ) n + 1) atTop (𝓝 1)
      simpa using ((show Tendsto (x : ℕ → ℝ) atTop (𝓝 0) from hx).mul hL).add_const 1
    let v : R_100202 := ⟨fun n => ((w : ℕ → ℝ) n)⁻¹, 1, by simpa using hw.inv₀ one_ne_zero⟩
    have hK : w * v - 1 ∈ K := by
      change ∀ᶠ n in atTop, (w : ℕ → ℝ) n * ((w : ℕ → ℝ) n)⁻¹ - 1 = 0
      filter_upwards [hw.eventually_ne one_ne_zero] with n hn
      rw [mul_inv_cancel₀ hn, sub_self]
    have hwq : Ideal.Quotient.mk K x * Ideal.Quotient.mk K y + 1 = Ideal.Quotient.mk K w := by
      simp [w]
    rw [hwq]
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk K v) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk K), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hK
  · change c0.map (Ideal.Quotient.mk K)
    ≤ c0.map (Ideal.Quotient.mk K) * c0.map (Ideal.Quotient.mk K)
    rw [← Ideal.map_mul]
    exact Ideal.map_mono c0_le_mul

end R_100202

end DartLean
