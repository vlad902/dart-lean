module

public import DartLean.Slop.PI.CyclicAlgebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000140` — the cyclic division algebra `(K/F, σ, 11)` of degree `3` -/

/-! ### The quartic `x⁴ + 5x + 5` and the field `F` -/

/-- `x⁴ + 5x + 5` over `ℤ`. -/
noncomputable def q140Z : ℤ[X] := X ^ 4 + 5 * X + 5

/-- `x⁴ + 5x + 5` over `ℚ`; `F₁₄₀` is its splitting field. -/
noncomputable def q140 : ℚ[X] := X ^ 4 + 5 * X + 5

theorem q140Z_natDegree : q140Z.natDegree = 4 := by unfold q140Z; compute_degree!

theorem q140Z_monic : q140Z.Monic := by unfold q140Z; monicity!

theorem map_q140Z : q140Z.map (Int.castRingHom ℚ) = q140 := by simp [q140Z, q140]

theorem q140_natDegree : q140.natDegree = 4 := by unfold q140; compute_degree!

/-- `x⁴ + 5x + 5` is Eisenstein at `5`. -/
theorem q140Z_isEisensteinAt : q140Z.IsEisensteinAt (Ideal.span {(5 : ℤ)}) where
  leading := by
    rw [q140Z_monic.leadingCoeff, Ideal.mem_span_singleton]
    decide
  mem := by
    intro n hn
    rw [q140Z_natDegree] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [q140Z]
  notMem := by
    have h : q140Z.coeff 0 = 5 := by simp [q140Z]
    rw [h, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    decide

theorem q140Z_irreducible : Irreducible q140Z := by
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact q140Z_isEisensteinAt.irreducible
    ((Ideal.span_singleton_prime (by decide)).mpr hp)
    q140Z_monic.isPrimitive (by rw [q140Z_natDegree]; norm_num)

theorem q140_irreducible : Irreducible q140 := by
  rw [← map_q140Z]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    q140Z_monic.isPrimitive).mp q140Z_irreducible

instance : Fact (Irreducible q140) := ⟨q140_irreducible⟩

/-- `F₁₄₀ = ℚ(α)`, `α⁴ + 5α + 5 = 0`: the splitting field of `x⁴+5x+5`, a cyclic quartic field. -/
abbrev F140 : Type := AdjoinRoot q140

instance : CharZero F140 :=
  charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot q140)).injective

/-- The distinguished root `α` of `x⁴+5x+5`. -/
noncomputable def α140 : F140 := AdjoinRoot.root q140

theorem α140_quartic : α140 ^ 4 + 5 * α140 + 5 = 0 := by
  have h : Polynomial.aeval α140 q140 = 0 := by
    rw [α140]; exact (AdjoinRoot.aeval_eq q140).trans AdjoinRoot.mk_self
  simpa only [q140, map_add, map_pow, map_mul, map_ofNat, aeval_X] using h

theorem finrank_F140 : Module.finrank ℚ F140 = 4 := by
  rw [(AdjoinRoot.powerBasis (q140_irreducible.ne_zero)).finrank,
    AdjoinRoot.powerBasis_dim, q140_natDegree]


/-! ### `√5 ∈ F₁₄₀` -/

/-- `√5 = (−15 + 10α − 2α² − 4α³)/11`, the generator of the quadratic subfield `ℚ(√5) ⊆ F₁₄₀`. -/
noncomputable def s140 : F140 := (-15 + 10 * α140 - 2 * α140 ^ 2 - 4 * α140 ^ 3) / 11

theorem s140_sq : s140 ^ 2 = 5 := by
  have h : (-15 + 10 * α140 - 2 * α140 ^ 2 - 4 * α140 ^ 3) ^ 2 = 605 := by
    linear_combination (16 * α140 ^ 2 + 16 * α140 - 76) * α140_quartic
  rw [s140, div_pow, h]
  norm_num

/-! ### The cubic `x³ − 18x + 18` -/

/-- `x³ − 18x + 18` over `ℤ`. -/
noncomputable def c140Z : ℤ[X] := X ^ 3 - 18 * X + 18

/-- `x³ − 18x + 18` over `ℚ`; `M₁₄₀` is its splitting field. -/
noncomputable def c140 : ℚ[X] := X ^ 3 - 18 * X + 18

theorem c140Z_natDegree : c140Z.natDegree = 3 := by unfold c140Z; compute_degree!

theorem c140Z_monic : c140Z.Monic := by unfold c140Z; monicity!

theorem map_c140Z : c140Z.map (Int.castRingHom ℚ) = c140 := by simp [c140Z, c140]

theorem c140_natDegree : c140.natDegree = 3 := by unfold c140; compute_degree!

theorem c140_monic : c140.Monic := by unfold c140; monicity!

@[simp] theorem c140Z_coeff_zero : c140Z.coeff 0 = 18 := by simp [c140Z]

/-- `x³ − 18x + 18` has no rational root (by the integral root theorem, a root would be an
integer dividing `18`, and none of the twelve divisors works).  Note that, contrary to what
Morandi–Sethuraman–Tignol say, this cubic is *not* Eisenstein at `3`: `9 ∣ 18`. -/
theorem c140_no_rat_root (r : ℚ) : ¬ c140.IsRoot r := by
  intro hr
  have h0 : Polynomial.aeval r c140Z = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    have h : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
    rw [h, map_c140Z]
    exact hr
  obtain ⟨n, hn, hdvd⟩ := exists_integer_of_is_root_of_monic c140Z_monic h0
  rw [c140Z_coeff_zero] at hdvd
  have hle : n ≤ 18 := Int.le_of_dvd (by norm_num) hdvd
  have hge : -18 ≤ n := by
    have : -n ≤ 18 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hdvd)
    omega
  have hq : (n : ℚ) ^ 3 - 18 * (n : ℚ) + 18 = 0 := by
    rw [show ((n : ℚ)) = r from hn.symm]
    simpa only [c140, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat] using hr
  have hz : n ^ 3 - 18 * n + 18 = 0 := by exact_mod_cast hq
  interval_cases n <;> norm_num at hz

theorem c140_irreducible : Irreducible c140 :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by simp [c140_natDegree]) c140_no_rat_root

/-- **`x³ − 18x + 18` has no root in `F₁₄₀`**: a root would generate a cubic subfield of the
quartic field `F₁₄₀`, and `3 ∤ 4`. -/
theorem c140_no_root_in_F140 (r : F140) : r ^ 3 - 18 * r + 18 ≠ 0 := by
  intro hr
  have haeval : Polynomial.aeval r c140 = 0 := by
    simpa only [c140, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X] using hr
  have hmin : minpoly ℚ r = c140 :=
    (minpoly.eq_of_irreducible_of_monic c140_irreducible haeval c140_monic).symm
  have hint : IsIntegral ℚ r := ⟨c140, c140_monic, haeval⟩
  have hfr : Module.finrank ℚ (IntermediateField.adjoin ℚ {r}) = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, c140_natDegree]
  have htower : Module.finrank ℚ (IntermediateField.adjoin ℚ {r}) *
      Module.finrank (IntermediateField.adjoin ℚ {r}) F140 = Module.finrank ℚ F140 :=
    Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({r} : Set F140)) F140
  rw [hfr, finrank_F140] at htower
  omega

/-! ### The cubic extension `K₁₄₀ = F₁₄₀(θ)` -/

/-- `x³ − 18x + 18` viewed over `F₁₄₀`.  It is irreducible there: a root would generate a cubic
subfield of the quartic field `F₁₄₀`. -/
noncomputable def p140 : F140[X] := X ^ 3 - 18 * X + 18

theorem p140_natDegree : p140.natDegree = 3 := by unfold p140; compute_degree!

theorem p140_irreducible : Irreducible p140 :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by simp [p140_natDegree]) fun r hr => c140_no_root_in_F140 r (by
      simpa only [p140, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul,
        eval_ofNat] using hr)

instance : Fact (Irreducible p140) := ⟨p140_irreducible⟩

/-- `K₁₄₀ = F₁₄₀(θ) = M·F`, where `θ³ = 18θ − 18`.  A degree-12 field over `ℚ`. -/
abbrev K140 : Type := AdjoinRoot p140

/-- The distinguished root `θ` of `x³ − 18x + 18`. -/
noncomputable def θ140 : K140 := AdjoinRoot.root p140

theorem θ140_cubic : θ140 ^ 3 - 18 * θ140 + 18 = 0 := by
  have h : Polynomial.aeval θ140 p140 = 0 := by
    rw [θ140, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa only [p140, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X] using h

instance : CharZero K140 :=
  charZero_of_injective_algebraMap (algebraMap F140 K140).injective

/-- `√5`, viewed inside `K₁₄₀`. -/
noncomputable def sK140 : K140 := algebraMap F140 K140 s140

@[simp] theorem sK140_sq : sK140 ^ 2 = 5 := by
  rw [sK140, ← map_pow, s140_sq, map_ofNat]

/-! ### The generator `σ` of `Gal(K₁₄₀/F₁₄₀)`

`σ` is the `F₁₄₀`-algebra map determined by `θ ↦ σθ` where
`σθ = (12/5)√5 − (1/2 + (3/10)√5) θ − ((1/5)√5) θ²`
is the "next" root of `x³ − 18x + 18`.  (This is the standard cyclic permutation of the roots of
a cubic with square discriminant: `disc(x³−18x+18) = 14580 = 5·54²`, and `√5 ∈ F₁₄₀`.)
-/

/-- The constant coordinate of `σθ`. -/
noncomputable def gA140 : F140 := 12 / 5 * s140
/-- The `θ`-coordinate of `σθ`. -/
noncomputable def gB140 : F140 := -(1 / 2) - 3 / 10 * s140
/-- The `θ²`-coordinate of `σθ`. -/
noncomputable def gC140 : F140 := -(1 / 5) * s140

/-- `σ θ`, the second root of `x³ − 18x + 18`. -/
noncomputable def g140 : K140 :=
  algebraMap F140 K140 gA140 + algebraMap F140 K140 gB140 * θ140
    + algebraMap F140 K140 gC140 * θ140 ^ 2

@[simp] theorem gA140_map : algebraMap F140 K140 gA140 = 12 / 5 * sK140 := by
  simp [gA140, sK140, map_div₀, map_ofNat]

@[simp] theorem gB140_map :
    algebraMap F140 K140 gB140 = -(1 / 2) - 3 / 10 * sK140 := by
  simp [gB140, sK140, map_div₀, map_ofNat]

@[simp] theorem gC140_map : algebraMap F140 K140 gC140 = -(1 / 5) * sK140 := by
  simp [gC140, sK140, map_ofNat]

theorem g140_eq : g140 = -(1 / 5) * sK140 * θ140 ^ 2 - (3 / 10) * sK140 * θ140
    - (1 / 2) * θ140 + (12 / 5) * sK140 := by
  rw [g140, gA140_map, gB140_map, gC140_map]; ring

theorem g140_isRoot : g140 ^ 3 - 18 * g140 + 18 = 0 := by
  rw [g140_eq]
  linear_combination (-(27 / 50) * sK140 * θ140 ^ 2 - (81 / 100) * sK140 * θ140 - (27 / 20) * θ140 + (783 / 100) * sK140 - (81 / 20)) * sK140_sq + (-(1 / 125) * sK140 ^ 3 * θ140 ^ 3 - (9 / 250) * sK140 ^ 3 * θ140 ^ 2 - (3 / 50) * sK140 ^ 2 * θ140 ^ 2 + (9 / 100) * sK140 ^ 3 * θ140 - (9 / 50) * sK140 ^ 2 * θ140 + (333 / 1000) * sK140 ^ 3 - (3 / 20) * sK140 * θ140 + (9 / 40) * sK140 ^ 2 - (9 / 40) * sK140 - (1 / 8)) * θ140_cubic

theorem aeval_g140 : Polynomial.aeval g140 p140 = 0 := by
  simpa only [p140, map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X] using g140_isRoot

/-- `σ`, as an `F₁₄₀`-algebra endomorphism of `K₁₄₀`: `θ ↦ σθ`. -/
noncomputable def σ140A : K140 →ₐ[F140] K140 :=
  AdjoinRoot.liftAlgHom p140 (Algebra.ofId F140 K140) g140 aeval_g140

@[simp] theorem σ140A_θ : σ140A θ140 = g140 := AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem σ140A_algebraMap (x : F140) :
    σ140A (algebraMap F140 K140 x) = algebraMap F140 K140 x := σ140A.commutes x

/-- `σ` is `F₁₄₀`-linear on the basis `1, t, t²`. -/
theorem σ140A_lin (x y z : F140) (t : K140) :
    σ140A (algebraMap F140 K140 x + algebraMap F140 K140 y * t
        + algebraMap F140 K140 z * t ^ 2)
      = algebraMap F140 K140 x + algebraMap F140 K140 y * σ140A t
        + algebraMap F140 K140 z * (σ140A t) ^ 2 := by
  simp only [map_add, map_mul, map_pow, σ140A_algebraMap]

theorem σ140A_g140 : σ140A g140 = algebraMap F140 K140 gA140
    + algebraMap F140 K140 gB140 * g140 + algebraMap F140 K140 gC140 * g140 ^ 2 := by
  conv_lhs => rw [g140]
  rw [σ140A_lin, σ140A_θ]

theorem σ140A_cube_θ : σ140A (σ140A (σ140A θ140)) = θ140 := by
  rw [σ140A_θ, σ140A_g140, σ140A_lin, σ140A_g140, gA140_map, gB140_map, gC140_map, g140_eq]
  linear_combination ((27 / 5000) * sK140 ^ 5 * θ140 ^ 2 + (81 / 25000) * sK140 ^ 5 * θ140 + (117 / 10000) * sK140 ^ 3 * θ140 ^ 2 - (27 / 2500) * sK140 ^ 4 * θ140 - (324 / 3125) * sK140 ^ 5 + (9 / 1000) * sK140 ^ 2 * θ140 ^ 2 + (243 / 5000) * sK140 ^ 3 * θ140 - (81 / 2500) * sK140 ^ 4 + (3 / 400) * sK140 * θ140 ^ 2 + (9 / 100) * sK140 ^ 2 * θ140 - (27 / 250) * sK140 ^ 3 + (9 / 200) * sK140 * θ140 + (27 / 500) * sK140 ^ 2 + (9 / 40) * θ140 - (9 / 25) * sK140) * sK140_sq + (-(1 / 78125) * sK140 ^ 7 * θ140 ^ 5 - (6 / 78125) * sK140 ^ 7 * θ140 ^ 4 - (2 / 15625) * sK140 ^ 6 * θ140 ^ 4 + (33 / 156250) * sK140 ^ 7 * θ140 ^ 3 - (6 / 15625) * sK140 ^ 6 * θ140 ^ 3 + (9 / 6250) * sK140 ^ 7 * θ140 ^ 2 - (1 / 6250) * sK140 ^ 5 * θ140 ^ 3 + (36 / 15625) * sK140 ^ 6 * θ140 ^ 2 - (2241 / 1250000) * sK140 ^ 7 * θ140 + (9 / 6250) * sK140 ^ 5 * θ140 ^ 2 + (99 / 31250) * sK140 ^ 6 * θ140 - (702 / 78125) * sK140 ^ 7 + (1 / 625) * sK140 ^ 4 * θ140 ^ 2 + (237 / 25000) * sK140 ^ 5 * θ140 - (2079 / 125000) * sK140 ^ 6 + (6 / 625) * sK140 ^ 4 * θ140 + (27 / 12500) * sK140 ^ 5 + (3 / 400) * sK140 ^ 3 * θ140 + (33 / 1250) * sK140 ^ 4 + (9 / 500) * sK140 ^ 3 + (3 / 200) * sK140 ^ 2) * θ140_cubic

theorem σ140A_cube (a : K140) : σ140A (σ140A (σ140A a)) = a := by
  have key : σ140A.comp (σ140A.comp σ140A) = AlgHom.id F140 K140 := by
    apply AdjoinRoot.algHom_ext
    exact σ140A_cube_θ
  exact congrArg (fun h : K140 →ₐ[F140] K140 => h a) key

/-- `σ`, as a ring endomorphism of `K₁₄₀`. -/
noncomputable def σ140 : K140 →+* K140 := σ140A.toRingHom

@[simp] theorem σ140_apply (a : K140) : σ140 a = σ140A a := rfl

instance : IsCubeId σ140 := ⟨σ140A_cube⟩

instance : IsCyclic3 K140 σ140 (11 : K140) where
  toIsCubeId := inferInstance
  σ_u := map_ofNat σ140 11

/-- **`RING_000140`** — the degree-3 cyclic algebra `D = (K/F, σ, 11)`, where `F` is the
splitting field of `x⁴+5x+5` over `ℚ`, `M` is the splitting field of `x³−18x+18`, `K = MF`, and
`σ` generates the cyclic group `Gal(K/F)` of order `3`. -/
@[implicit_reducible]
noncomputable def R_140 : Type := Cyclic3 K140 σ140 11

noncomputable instance : Ring R_140 := inferInstanceAs (Ring (Cyclic3 K140 σ140 11))

instance : Nontrivial R_140 := inferInstanceAs (Nontrivial (Cyclic3 K140 σ140 11))

noncomputable instance : Module K140 R_140 :=
  inferInstanceAs (Module K140 (Cyclic3 K140 σ140 11))


/-! ### Coordinates in the `F₁₄₀`-basis `1, θ, θ²` -/

private noncomputable def coordSpan140 : Submodule F140 K140 where
  carrier := {μ | ∃ x y z : F140, μ = algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
    + algebraMap F140 K140 z * θ140 ^ 2}
  add_mem' := by
    rintro _ _ ⟨x, y, z, rfl⟩ ⟨x', y', z', rfl⟩
    exact ⟨x + x', y + y', z + z', by simp only [map_add]; ring⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := by
    rintro r _ ⟨x, y, z, rfl⟩
    refine ⟨r * x, r * y, r * z, ?_⟩
    simp only [map_mul, Algebra.smul_def]
    ring

private theorem θ140_pow_mem : ∀ n : ℕ, θ140 ^ n ∈ coordSpan140 := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, z, hn⟩ := ih
    refine ⟨-18 * z, x + 18 * z, y, ?_⟩
    rw [pow_succ, hn]
    simp only [map_add, map_mul, map_neg, map_ofNat]
    linear_combination (algebraMap F140 K140 z) * θ140_cubic

private theorem aeval_mem_coordSpan140 (q : F140[X]) :
    Polynomial.aeval θ140 q ∈ coordSpan140 := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add]; exact coordSpan140.add_mem hq hr
  | monomial n r =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact coordSpan140.smul_mem r (θ140_pow_mem n)

/-- Every element of `K₁₄₀` has coordinates in the `F₁₄₀`-basis `1, θ, θ²`. -/
theorem exists_coords140 (μ : K140) :
    ∃ x y z : F140, μ = algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
      + algebraMap F140 K140 z * θ140 ^ 2 := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := p140) μ
  rw [show AdjoinRoot.mk p140 q = Polynomial.aeval θ140 q from (AdjoinRoot.aeval_eq q).symm]
  exact aeval_mem_coordSpan140 q

/-- Coordinates in the `F₁₄₀`-basis `1, θ, θ²` are unique. -/
theorem coords_unique140 {x y z : F140}
    (h : algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
      + algebraMap F140 K140 z * θ140 ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  set q : F140[X] := C x + C y * X + C z * X ^ 2 with hq
  have hzero : AdjoinRoot.mk p140 q = 0 := by
    rw [← AdjoinRoot.aeval_eq q, show AdjoinRoot.root p140 = θ140 from rfl]
    simpa only [hq, map_add, map_mul, map_pow, aeval_C, aeval_X] using h
  have hdvd : p140 ∣ q := (AdjoinRoot.mk_eq_zero).mp hzero
  have hdeg : q.degree < p140.degree := by
    have h3 : p140.degree = 3 := by
      rw [Polynomial.degree_eq_natDegree p140_irreducible.ne_zero, p140_natDegree]; rfl
    rw [h3, hq]
    have hle : (C x + C y * X + C z * X ^ 2 : F140[X]).degree ≤ (2 : ℕ) := by
      compute_degree
      norm_num
    exact lt_of_le_of_lt hle (by decide)
  have hq0 : q = 0 := by
    by_contra hne
    exact absurd (Polynomial.degree_le_of_dvd hdvd hne) (not_le.mpr hdeg)
  refine ⟨?_, ?_, ?_⟩
  · simpa [hq] using congrArg (fun r : F140[X] => r.coeff 0) hq0
  · simpa [hq, Polynomial.coeff_C] using congrArg (fun r : F140[X] => r.coeff 1) hq0
  · simpa [hq, Polynomial.coeff_C] using congrArg (fun r : F140[X] => r.coeff 2) hq0

theorem s140_ne_zero : s140 ≠ 0 := by
  intro h
  have := s140_sq
  rw [h] at this
  norm_num at this

/-- `σ ≠ id`: since `σ³ = id`, `σ` therefore has order exactly `3`, i.e. it *generates* the
cyclic group `Gal(K₁₄₀/F₁₄₀)`. -/
theorem σ140_ne_id : σ140 θ140 ≠ θ140 := by
  intro h
  rw [σ140_apply, σ140A_θ, g140] at h
  have h0 : algebraMap F140 K140 gA140 + algebraMap F140 K140 (gB140 - 1) * θ140
      + algebraMap F140 K140 gC140 * θ140 ^ 2 = 0 := by
    rw [map_sub, map_one]
    linear_combination h
  obtain ⟨-, -, h3⟩ := coords_unique140 h0
  rw [gC140] at h3
  have : s140 = 0 := by
    field_simp at h3
    linear_combination -h3
  exact s140_ne_zero this


/-! ### `σ²`, and `σ` in coordinates -/

@[simp] theorem map_s140 : algebraMap F140 K140 s140 = sK140 := rfl

theorem g140_sq : g140 ^ 2 = (3 / 10) * sK140 * θ140 ^ 2 - (1 / 2) * θ140 ^ 2 + (6 / 5) * sK140 * θ140 - (18 / 5) * sK140 + 18 := by
  rw [g140_eq]
  linear_combination (-(3 / 20) * θ140 ^ 2 + (18 / 5)) * sK140_sq + ((1 / 25) * sK140 ^ 2 * θ140 + (3 / 25) * sK140 ^ 2 + (1 / 5) * sK140) * θ140_cubic

/-- `σ²θ`, the third root of `x³ − 18x + 18` (it is `σθ` with `√5 ↦ −√5`). -/
noncomputable def G140 : K140 := (1 / 5) * sK140 * θ140 ^ 2 + (3 / 10) * sK140 * θ140 - (1 / 2) * θ140 - (12 / 5) * sK140

theorem σ140A_g140_eq : σ140A g140 = G140 := by
  rw [σ140A_g140, gA140_map, gB140_map, gC140_map, g140_eq, G140]
  linear_combination ((3 / 100) * sK140 * θ140 ^ 2 - (3 / 20) * θ140 - (18 / 25) * sK140) * sK140_sq + (-(1 / 125) * sK140 ^ 3 * θ140 - (3 / 125) * sK140 ^ 3 - (1 / 25) * sK140 ^ 2) * θ140_cubic

/-- `σ` in coordinates on the `F₁₄₀`-basis `1, θ, θ²`. -/
theorem σ140_coords (x y z : F140) :
    σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * θ140
        + algebraMap F140 K140 z * θ140 ^ 2)
      = algebraMap F140 K140 (x + 12 / 5 * s140 * y + (18 - 18 / 5 * s140) * z)
        + algebraMap F140 K140 (-(1 / 2) * y - 3 / 10 * s140 * y + 6 / 5 * s140 * z) * θ140
        + algebraMap F140 K140 (-(1 / 5) * s140 * y + (3 * s140 - 5) / 10 * z) * θ140 ^ 2 := by
  rw [σ140_apply, σ140A_lin, σ140A_θ]
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_ofNat, map_one, map_s140]
  rw [g140_eq]
  linear_combination (-(3 / 20) * θ140 ^ 2 * (algebraMap F140 K140 z) + (18 / 5) * (algebraMap F140 K140 z)) * sK140_sq + ((1 / 25) * sK140 ^ 2 * θ140 * (algebraMap F140 K140 z) + (3 / 25) * sK140 ^ 2 * (algebraMap F140 K140 z) + (1 / 5) * sK140 * (algebraMap F140 K140 z)) * θ140_cubic

/-- **The fixed field of `σ` is `F₁₄₀`.**  Together with `σ³ = id` and `σ ≠ id` this says that
`σ` generates `Gal(K₁₄₀/F₁₄₀) ≅ ℤ/3`, as DART requires. -/
theorem σ140_fixed_iff (μ : K140) :
    σ140 μ = μ ↔ ∃ x : F140, μ = algebraMap F140 K140 x := by
  constructor
  · intro h
    obtain ⟨x, y, z, rfl⟩ := exists_coords140 μ
    rw [σ140_coords] at h
    have h0 : algebraMap F140 K140 ((x + 12 / 5 * s140 * y + (18 - 18 / 5 * s140) * z) - x)
        + algebraMap F140 K140 ((-(1 / 2) * y - 3 / 10 * s140 * y + 6 / 5 * s140 * z) - y) * θ140
        + algebraMap F140 K140 ((-(1 / 5) * s140 * y + (3 * s140 - 5) / 10 * z) - z)
          * θ140 ^ 2 = 0 := by
      simp only [map_sub]
      linear_combination h
    obtain ⟨-, e2, e3⟩ := coords_unique140 h0
    have hz : z = 0 := by
      linear_combination (1 / 15 * s140) * e2
        + (1 / 3 * (-(3 / 2) - 3 / 10 * s140)) * e3 - (1 / 20 * z) * s140_sq
    have hy : y = 0 := by
      have h5 : s140 * y = 0 := by
        rw [hz] at e3; linear_combination -5 * e3
      rcases mul_eq_zero.mp h5 with h' | h'
      · exact absurd h' s140_ne_zero
      · exact h'
    exact ⟨x, by rw [hy, hz]; simp⟩
  · rintro ⟨x, rfl⟩
    exact σ140A_algebraMap x

/-! ### Dimensions -/

theorem finrank_K140_F140 : Module.finrank F140 K140 = 3 := by
  rw [(AdjoinRoot.powerBasis (p140_irreducible.ne_zero)).finrank,
    AdjoinRoot.powerBasis_dim, p140_natDegree]

/-- `[K : ℚ] = 12`, as Morandi–Sethuraman–Tignol say. -/
theorem finrank_K140 : Module.finrank ℚ K140 = 12 := by
  rw [← Module.finrank_mul_finrank ℚ F140 K140, finrank_F140, finrank_K140_F140]

noncomputable instance : Module F140 R_140 := inferInstanceAs (Module F140 (Fin 3 → K140))

instance : IsScalarTower F140 K140 R_140 :=
  inferInstanceAs (IsScalarTower F140 K140 (Fin 3 → K140))

/-- `dim_F R_140 = 9`: `R_140` is a central simple `F₁₄₀`-algebra of degree `3`. -/
theorem finrank_R_140 : Module.finrank F140 R_140 = 9 := by
  rw [← Module.finrank_mul_finrank F140 K140 R_140, finrank_K140_F140,
    show Module.finrank K140 R_140 = Module.finrank K140 (Cyclic3 K140 σ140 11) from rfl,
    Cyclic3.finrank_eq_three]

@[simp] theorem σ140_θ : σ140 θ140 = g140 := σ140A_θ

@[simp] theorem σ140_g140 : σ140 g140 = G140 := σ140A_g140_eq

theorem σ140_lin (x y z : F140) (t : K140) :
    σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * t
        + algebraMap F140 K140 z * t ^ 2)
      = algebraMap F140 K140 x + algebraMap F140 K140 y * σ140 t
        + algebraMap F140 K140 z * (σ140 t) ^ 2 :=
  σ140A_lin x y z t

theorem σ140_lin2 (x y z : F140) (t : K140) :
    σ140 (σ140 (algebraMap F140 K140 x + algebraMap F140 K140 y * t
        + algebraMap F140 K140 z * t ^ 2))
      = algebraMap F140 K140 x + algebraMap F140 K140 y * σ140 (σ140 t)
        + algebraMap F140 K140 z * (σ140 (σ140 t)) ^ 2 := by
  rw [σ140_lin, σ140_lin]


/-! ### The centre -/

private theorem σ140_moves : ∃ c : K140, σ140 c ≠ c := ⟨θ140, σ140_ne_id⟩

private theorem σ140_sq_moves : ∃ c : K140, σ140 (σ140 c) ≠ c := by
  refine ⟨θ140, fun h => σ140_ne_id ?_⟩
  have h2 : σ140 (σ140 (σ140 θ140)) = σ140 θ140 := congrArg σ140 h
  rw [IsCubeId.σ_cube] at h2
  exact h2.symm

/-- **`R_140` is central over `F₁₄₀`**: its centre is exactly the image of `F₁₄₀`. -/
theorem R_140_mem_center_iff (a : R_140) :
    a ∈ Set.center R_140 ↔ ∃ x : F140, a = Cyclic3.ι (algebraMap F140 K140 x) := by
  constructor
  · intro hmem
    obtain ⟨c, hc, rfl⟩ := (Cyclic3.mem_center_iff' σ140_moves σ140_sq_moves a).mp hmem
    obtain ⟨x, rfl⟩ := (σ140_fixed_iff c).mp hc
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact (Cyclic3.mem_center_iff' σ140_moves σ140_sq_moves _).mpr
      ⟨algebraMap F140 K140 x, σ140A_algebraMap x, rfl⟩

/-- `x` is a unit in `R_140`, so DART's own form of the defining relation, `x k x⁻¹ = σ k`,
holds literally (combine with `Cyclic3.x_mul_ι : x * ι c = ι (σ c) * x`). -/
theorem R_140_isUnit_x : IsUnit (Cyclic3.x : R_140) :=
  Cyclic3.isUnit_x (by norm_num)

/-- `R_140` is not commutative (`PROP_000001` is **false**, as DART records). -/
theorem R_140_not_commutative : ¬ ∀ a b : R_140, a * b = b * a :=
  Cyclic3.not_commutative ⟨θ140, σ140_ne_id⟩


/-! ### `F₁₄₀` really is the *splitting field* of `x⁴ + 5x + 5`

The other three roots are explicit polynomials in `α`, so `ℚ(α) = F₁₄₀` contains all four roots
of `x⁴+5x+5` and `x⁴+5x+5` splits there.  (Together with `[F:ℚ] = 4` this says `F₁₄₀/ℚ` is Galois
of degree `4`; its Galois group is generated by `α ↦ r₁`, which is cyclic of order `4`.) -/

/-- The second root of `x⁴+5x+5`, `= ρ(α)` for the generator `ρ` of `Gal(F₁₄₀/ℚ)`. -/
noncomputable def r1_140 : F140 := (8 / 11) * α140 ^ 3 - (7 / 11) * α140 ^ 2
  + (2 / 11) * α140 + (30 / 11)
/-- The third root of `x⁴+5x+5`, `= ρ²(α)`. -/
noncomputable def r2_140 : F140 := -(4 / 11) * α140 ^ 3 - (2 / 11) * α140 ^ 2
  - (1 / 11) * α140 - (15 / 11)
/-- The fourth root of `x⁴+5x+5`, `= ρ³(α)`. -/
noncomputable def r3_140 : F140 := -(4 / 11) * α140 ^ 3 + (9 / 11) * α140 ^ 2
  - (12 / 11) * α140 - (15 / 11)

theorem r1_140_isRoot : r1_140 ^ 4 + 5 * r1_140 + 5 = 0 := by
  rw [r1_140]; linear_combination ((4096 / 14641) * α140 ^ 8 - (14336 / 14641) * α140 ^ 7 + (22912 / 14641) * α140 ^ 6 + (19232 / 14641) * α140 ^ 5 - (96735 / 14641) * α140 ^ 4 + (138888 / 14641) * α140 ^ 3 + (14512 / 14641) * α140 ^ 2 - (15519 / 1331) * α140 + (216571 / 14641)) * α140_quartic

theorem r2_140_isRoot : r2_140 ^ 4 + 5 * r2_140 + 5 = 0 := by
  rw [r2_140]; linear_combination ((256 / 14641) * α140 ^ 8 + (512 / 14641) * α140 ^ 7 + (640 / 14641) * α140 ^ 6 + (3072 / 14641) * α140 ^ 5 + (2224 / 14641) * α140 ^ 4 + (128 / 14641) * α140 ^ 3 + (6440 / 14641) * α140 ^ 2 - (312 / 1331) * α140 + (4801 / 14641)) * α140_quartic

theorem r3_140_isRoot : r3_140 ^ 4 + 5 * r3_140 + 5 = 0 := by
  rw [r3_140]; linear_combination ((256 / 14641) * α140 ^ 8 - (2304 / 14641) * α140 ^ 7 + (10848 / 14641) * α140 ^ 6 - (29840 / 14641) * α140 ^ 5 + (51361 / 14641) * α140 ^ 4 - (47040 / 14641) * α140 ^ 3 + (14932 / 14641) * α140 ^ 2 + (1057 / 1331) * α140 + (4801 / 14641)) * α140_quartic

/-- **`x⁴+5x+5` splits in `F₁₄₀`.**  Hence `F₁₄₀` *is* the splitting field of `x⁴+5x+5` over `ℚ`
(it is generated by one of the roots), exactly as DART's description requires. -/
theorem q140_eq_prod : q140.map (algebraMap ℚ F140)
    = (X - C α140) * (X - C r1_140) * (X - C r2_140) * (X - C r3_140) := by
  have h1 : α140 + r1_140 + r2_140 + r3_140 = 0 := by
    rw [r1_140, r2_140, r3_140]; ring
  have h2 : α140 * r1_140 + α140 * r2_140 + α140 * r3_140 + r1_140 * r2_140
      + r1_140 * r3_140 + r2_140 * r3_140 = 0 := by
    rw [r1_140, r2_140, r3_140]; linear_combination (-(48 / 121) * α140 ^ 2 + (84 / 121) * α140 - (135 / 121)) * α140_quartic
  have h3 : α140 * r1_140 * r2_140 + α140 * r1_140 * r3_140 + α140 * r2_140 * r3_140
      + r1_140 * r2_140 * r3_140 = -5 := by
    rw [r1_140, r2_140, r3_140]; linear_combination ((128 / 1331) * α140 ^ 5 - (336 / 1331) * α140 ^ 4 - (28 / 1331) * α140 ^ 3 + (1550 / 1331) * α140 ^ 2 - (2906 / 1331) * α140 + (2681 / 1331)) * α140_quartic
  have h4 : α140 * r1_140 * r2_140 * r3_140 = 5 := by
    rw [r1_140, r2_140, r3_140]; linear_combination ((128 / 1331) * α140 ^ 6 - (336 / 1331) * α140 ^ 5 + (500 / 1331) * α140 ^ 4 + (626 / 1331) * α140 ^ 3 - (1421 / 1331) * α140 ^ 2 + (2681 / 1331) * α140 - 1) * α140_quartic
  have hmap : q140.map (algebraMap ℚ F140) = X ^ 4 + 5 * X + 5 := by
    simp only [q140, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
  have e1 : C α140 + C r1_140 + C r2_140 + C r3_140 = (0 : F140[X]) := by
    rw [← map_add, ← map_add, ← map_add, h1, map_zero]
  have e2 : C α140 * C r1_140 + C α140 * C r2_140 + C α140 * C r3_140
      + C r1_140 * C r2_140 + C r1_140 * C r3_140 + C r2_140 * C r3_140 = (0 : F140[X]) := by
    simp only [← map_mul, ← map_add]; rw [h2, map_zero]
  have e3 : C α140 * C r1_140 * C r2_140 + C α140 * C r1_140 * C r3_140
      + C α140 * C r2_140 * C r3_140 + C r1_140 * C r2_140 * C r3_140 = (-5 : F140[X]) := by
    simp only [← map_mul, ← map_add]; rw [h3, map_neg, map_ofNat]
  have e4 : C α140 * C r1_140 * C r2_140 * C r3_140 = (5 : F140[X]) := by
    simp only [← map_mul]; rw [h4, map_ofNat]
  rw [hmap]
  linear_combination (X ^ 3) * e1 - (X ^ 2) * e2 + X * e3 - e4

/-! ### `x³ − 18x + 18` splits in `K₁₄₀` — so `K₁₄₀ ⊇ M`, i.e. `K = M·F` -/

theorem G140_isRoot : G140 ^ 3 - 18 * G140 + 18 = 0 := by
  rw [← σ140A_g140_eq, ← map_ofNat σ140A 18, ← map_mul, ← map_pow, ← map_sub, ← map_add,
    g140_isRoot, map_zero]

/-- The three roots `θ, σθ, σ²θ` of `x³ − 18x + 18` all lie in `K₁₄₀`, so `K₁₄₀` contains the
splitting field `M` of `x³ − 18x + 18`; with `F₁₄₀ ⊆ K₁₄₀` and `[K:ℚ] = 12 = [M:ℚ]·[F:ℚ]/[ℚ(√5):ℚ]`
this is DART's `K = MF`. -/
theorem c140_eq_prod_K140 :
    (X ^ 3 - 18 * X + 18 : K140[X])
      = (X - C θ140) * (X - C g140) * (X - C G140) := by
  have h1 : θ140 + g140 + G140 = 0 := by
    rw [g140_eq, G140]; ring
  have h2 : θ140 * g140 + θ140 * G140 + g140 * G140 = -18 := by
    rw [g140_eq, G140]
    linear_combination ((3 / 20) * θ140 ^ 2 - (18 / 5)) * sK140_sq + (-(1 / 25) * sK140 ^ 2 * θ140 - (3 / 25) * sK140 ^ 2) * θ140_cubic
  have h3 : θ140 * g140 * G140 = -18 := by
    rw [g140_eq, G140]
    linear_combination (-(9 / 10) * θ140 - (27 / 10)) * sK140_sq + (-(1 / 25) * sK140 ^ 2 * θ140 ^ 2 - (3 / 25) * sK140 ^ 2 * θ140 + (3 / 20) * sK140 ^ 2 + (1 / 4)) * θ140_cubic
  have e1 : C θ140 + C g140 + C G140 = (0 : K140[X]) := by
    rw [← map_add, ← map_add, h1, map_zero]
  have e2 : C θ140 * C g140 + C θ140 * C G140 + C g140 * C G140 = (-18 : K140[X]) := by
    simp only [← map_mul, ← map_add]; rw [h2, map_neg, map_ofNat]
  have e3 : C θ140 * C g140 * C G140 = (-18 : K140[X]) := by
    simp only [← map_mul]; rw [h3, map_neg, map_ofNat]
  linear_combination (X ^ 2) * e1 - X * e2 + e3


attribute [dart_ring] R_140

end DartLean
