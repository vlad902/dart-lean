module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # The quadrant/cross witness: an idempotent ideal with a non-uniform quotient

`R = K[ℚ≥0 × ℚ≥0]` (monomials `x^a y^b`, `a, b ∈ ℚ≥0`) is a domain.  The ideal `I` spanned by the
monomials with `a > 0` **and** `b > 0` is idempotent (`x^a y^b = (x^{a/2} y^{b/2})²`), so the
`I`-adic completion of `R` is `R ⧸ I` (`not_MP_13_of_idempotent_ideal`).  The quotient
`S = R ⧸ I = K[x^{ℚ≥0}] ×_K K[y^{ℚ≥0}]` is the coordinate cross: `(xb) ⊓ (yb) = 0`, and no
decomposition `1 = b + c` with `xb b = 0 = yb c` exists (look at constant terms).  Hence `S` is
not CS (`P_110`), and a fortiori neither quasi-continuous (`P_109`) nor IN (`P_106`), while the
domain `R` is all three.  This refutes `MP_13` for `P_106`, `P_109`, `P_110` — the non-Noetherian
replacement for the nodal curve `k[x,y]_{(x,y)}/(y² − x² − x³)`, whose completion is
`k⟦u,v⟧/(uv)`.

Detection is by the two "axis" algebra maps `φx : x^a y^b ↦ [b = 0] X^a` and
`φy : x^a y^b ↦ [a = 0] X^b` to the domain `K[ℚ≥0]`; together they cut out exactly `I`. -/

namespace DartLean

namespace R_100200

universe u

open AddMonoidAlgebra

variable (K : Type u) [Field K]

/-- The exponent monoid `ℚ≥0 × ℚ≥0`. -/
abbrev Mon := ℚ≥0 × ℚ≥0

/-- `R = K[ℚ≥0 × ℚ≥0]`. -/
abbrev Rg := AddMonoidAlgebra K Mon

/-- The axis ring `K[ℚ≥0]`. -/
abbrev Ax := AddMonoidAlgebra K ℚ≥0

/-- The open quadrant `a > 0, b > 0`. -/
def N : Set Mon := {m | 0 < m.1 ∧ 0 < m.2}

/-- The ideal spanned by the open-quadrant monomials. -/
noncomputable def I : Ideal (Rg K) := Ideal.span ((fun m => single m (1 : K)) '' N)

theorem I_mul_self : I K * I K = I K := by
  refine le_antisymm Ideal.mul_le_left ?_
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨m, ⟨h1, h2⟩, rfl⟩
  have hm : ((m.1 / 2, m.2 / 2) : Mon) ∈ N := ⟨by positivity, by positivity⟩
  have hs : (single ((m.1 / 2, m.2 / 2) : Mon) (1 : K)) ∈ I K :=
    Ideal.subset_span ⟨_, hm, rfl⟩
  have := Ideal.mul_mem_mul hs hs
  rwa [single_mul_single, one_mul, Prod.mk_add_mk, add_halves, add_halves] at this

/-- `x^a y^b ↦ [b = 0] X^a`. -/
noncomputable def Fx : Multiplicative Mon →* Ax K where
  toFun m := if (Multiplicative.toAdd m).2 = 0 then single (Multiplicative.toAdd m).1 1 else 0
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' m m' := by
    simp only [toAdd_mul, Prod.snd_add, Prod.fst_add, add_eq_zero]
    by_cases h : (Multiplicative.toAdd m).2 = 0 <;> by_cases h' : (Multiplicative.toAdd m').2 = 0 <;>
      simp [h, h', single_mul_single]

/-- `x^a y^b ↦ [a = 0] X^b`. -/
noncomputable def Fy : Multiplicative Mon →* Ax K where
  toFun m := if (Multiplicative.toAdd m).1 = 0 then single (Multiplicative.toAdd m).2 1 else 0
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' m m' := by
    simp only [toAdd_mul, Prod.snd_add, Prod.fst_add, add_eq_zero]
    by_cases h : (Multiplicative.toAdd m).1 = 0 <;> by_cases h' : (Multiplicative.toAdd m').1 = 0 <;>
      simp [h, h', single_mul_single]

/-- The `x`-axis restriction `R → K[ℚ≥0]`. -/
noncomputable def φx : Rg K →ₐ[K] Ax K := lift K (Ax K) Mon (Fx K)

/-- The `y`-axis restriction `R → K[ℚ≥0]`. -/
noncomputable def φy : Rg K →ₐ[K] Ax K := lift K (Ax K) Mon (Fy K)

theorem coeff_φx (f : Rg K) (a : ℚ≥0) : (φx K f).coeff a = f.coeff (a, 0) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [coeff_add, hf, hg]
  | single m r =>
    rw [φx, lift_single]
    obtain ⟨m1, m2⟩ := m
    by_cases h2 : m2 = 0
    · subst h2
      by_cases h1 : m1 = a
      · subst h1; simp [Fx]
      · simp [Fx, h1]
    · simp [Fx, h2, Ne.symm h2]

theorem coeff_φy (f : Rg K) (b : ℚ≥0) : (φy K f).coeff b = f.coeff (0, b) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [coeff_add, hf, hg]
  | single m r =>
    rw [φy, lift_single]
    obtain ⟨m1, m2⟩ := m
    by_cases h1 : m1 = 0
    · subst h1
      by_cases h2 : m2 = b
      · subst h2; simp [Fy]
      · simp [Fy, h2]
    · simp [Fy, h1, Ne.symm h1]

theorem φx_of_mem_I {f : Rg K} (hf : f ∈ I K) : φx K f = 0 := by
  have : I K ≤ RingHom.ker (φx K).toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨m, ⟨_, h2⟩, rfl⟩
    simp [φx, lift_single, Fx, h2.ne']
  exact this hf

theorem φy_of_mem_I {f : Rg K} (hf : f ∈ I K) : φy K f = 0 := by
  have : I K ≤ RingHom.ker (φy K).toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨m, ⟨h1, _⟩, rfl⟩
    simp [φy, lift_single, Fy, h1.ne']
  exact this hf

/-- The two axis maps cut out exactly `I`. -/
theorem mem_I_of_φ {f : Rg K} (hx : φx K f = 0) (hy : φy K f = 0) : f ∈ I K := by
  rw [← sum_coeff_single f]
  refine Ideal.sum_mem _ fun m hm => ?_
  obtain ⟨a, b⟩ := m
  have hm' : f.coeff (a, b) ≠ 0 := Finsupp.mem_support_iff.mp hm
  have ha : 0 < a := by
    refine pos_iff_ne_zero.mpr fun h => hm' ?_
    subst h
    rw [← coeff_φy, hy]; rfl
  have hb : 0 < b := by
    refine pos_iff_ne_zero.mpr fun h => hm' ?_
    subst h
    rw [← coeff_φx, hx]; rfl
  have : single ((a, b) : Mon) (f.coeff (a, b)) =
      single (0 : Mon) (f.coeff (a, b)) * single ((a, b) : Mon) (1 : K) := by
    rw [single_mul_single, zero_add, mul_one]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨ha, hb⟩, rfl⟩)

/-- `x = x¹y⁰`. -/
noncomputable def xR : Rg K := single ((1, 0) : Mon) 1
/-- `y = x⁰y¹`. -/
noncomputable def yR : Rg K := single ((0, 1) : Mon) 1

theorem φx_xR : φx K (xR K) = single 1 1 := by simp [xR, φx, lift_single, Fx]
theorem φx_yR : φx K (yR K) = 0 := by simp [yR, φx, lift_single, Fx]
theorem φy_xR : φy K (xR K) = 0 := by simp [xR, φy, lift_single, Fy]
theorem φy_yR : φy K (yR K) = single 1 1 := by simp [yR, φy, lift_single, Fy]

/-- The quotient `S = R ⧸ I`, the coordinate cross. -/
abbrev S := Rg K ⧸ I K

/-- Constant term of an axis-annihilated element: if `X · φ(f) = 0` then `f` has no constant
term. -/
theorem coeff_zero_of_φx {f : Rg K} (h : φx K (xR K * f) = 0) : f.coeff (0, 0) = 0 := by
  rw [map_mul, φx_xR, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (by simp)
  · rw [← coeff_φx, h]; rfl

theorem coeff_zero_of_φy {f : Rg K} (h : φy K (yR K * f) = 0) : f.coeff (0, 0) = 0 := by
  rw [map_mul, φy_yR, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (by simp)
  · rw [← coeff_φy, h]; rfl

/-- **No splitting `1 = b + c` with `xb b = 0 = yb c`** in `S`. -/
theorem no_split (b c : S K)
    (hb : Ideal.Quotient.mk (I K) (xR K) * b = 0) (hc : Ideal.Quotient.mk (I K) (yR K) * c = 0)
    (h1 : b + c = 1) : False := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hb hc
  rw [← map_add, ← map_one (Ideal.Quotient.mk (I K)), Ideal.Quotient.eq] at h1
  have hf := coeff_zero_of_φx K (φx_of_mem_I K hb)
  have hg := coeff_zero_of_φy K (φy_of_mem_I K hc)
  have h := coeff_φx K (f + g - 1) 0
  rw [φx_of_mem_I K h1] at h
  rw [Prod.mk_zero_zero] at hf hg
  simp [coeff_sub, coeff_add, hf, hg, AddMonoidAlgebra.one_def, coeff_single, Prod.mk_zero_zero] at h

/-- **`(xb) ⊓ (yb) = 0`** in `S`. -/
theorem span_inf_span :
    Ideal.span {Ideal.Quotient.mk (I K) (xR K)} ⊓ Ideal.span {Ideal.Quotient.mk (I K) (yR K)} =
      (⊥ : Ideal (S K)) := by
  refine eq_bot_iff.mpr fun z hz => ?_
  obtain ⟨hzx, hzy⟩ := Submodule.mem_inf.mp hz
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hzx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hzy
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hc
  rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hx := φx_of_mem_I K hc
  have hy := φy_of_mem_I K hc
  rw [map_sub, map_mul, map_mul, φx_yR, φx_xR, mul_zero, zero_sub, neg_eq_zero] at hx
  rw [map_sub, map_mul, map_mul, φy_yR, φy_xR, mul_zero, sub_eq_zero] at hy
  refine mem_I_of_φ K ?_ ?_
  · rw [map_mul, φx_xR]
    simpa [φx_xR] using hx
  · rw [map_mul, φy_xR, mul_zero]

theorem mk_xR_ne_zero : Ideal.Quotient.mk (I K) (xR K) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have := φx_of_mem_I K h
  rw [φx_xR] at this
  simp at this

theorem I_ne_top : I K ≠ ⊤ := fun h => by
  have := φx_of_mem_I K (h ▸ Submodule.mem_top : (1 : Rg K) ∈ I K)
  simp at this

/-- **The coordinate cross `S` is not CS.** -/
theorem not_P_110_S : ¬ P_110.left (S K) := by
  intro h
  set xb := Ideal.Quotient.mk (I K) (xR K)
  set yb := Ideal.Quotient.mk (I K) (yR K)
  obtain ⟨D, ⟨D', hDD'⟩, hle, hess⟩ := h (Ideal.span {xb})
    (by simpa [Ideal.span_singleton_eq_bot] using mk_xR_ne_zero K)
  have h1 : (1 : S K) ∈ D ⊔ D' := hDD'.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨e, he, e', he', hsum⟩ := Submodule.mem_sup.mp h1
  have hx : xb ∈ D := hle (Ideal.mem_span_singleton_self _)
  have hxe' : xb * e' = 0 := by
    have hD : xb * e' ∈ D := by rw [mul_comm]; exact D.smul_mem e' hx
    have hD' : xb * e' ∈ D' := D'.smul_mem xb he'
    have := hDD'.inf_eq_bot ▸ (Submodule.mem_inf.mpr ⟨hD, hD'⟩)
    simpa using this
  have hye : yb * e = 0 := by
    by_contra hne
    have hK : Ideal.span {yb * e} ≤ D :=
      (Ideal.span_singleton_le_iff_mem _).mpr (D.smul_mem yb he)
    refine hess _ hK (by simpa [Ideal.span_singleton_eq_bot] using hne) (eq_bot_iff.mpr ?_)
    refine le_trans (inf_le_inf_left _ ?_) (span_inf_span K).le
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton_self _))
  exact no_split K e' e hxe' hye (by rw [add_comm]; exact hsum)

end R_100200

end DartLean
