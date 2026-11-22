module

public import DartLean.Slop.OreExtension.AdNilpotent
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.RingQuot
public import Mathlib.Tactic.Module
public import DartLean.Attributes
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000066` — the first Weyl algebra `A₁(ℚ) = ℚ⟨x, y⟩/(xy - yx - 1)`

DART's description is the *presentation* `$\mathbb Q\langle x,y\rangle/(xy - yx - 1)$`, so that is
what is formalized here: `R_66 := RingQuot R_66.Rel` for the one-relation congruence on
`FreeAlgebra ℚ (Fin 2)`.  DART's *name* for the ring ("algebra of differential operators on the
line") is the standard faithful model, which is built below as `R_66.rep : R_66 →ₐ[ℚ] End ℚ ℚ[t]`
sending `x ↦ d/dt` and `y ↦ (t · −)`; it is what makes `R_66` nontrivial.

Note the direction of the generators: with `x ↦ ∂` and `y ↦ t` one has `∂t - t∂ = 1`, i.e.
`xy - yx = 1`, matching DART.  (The opposite assignment would give `-1`.) -/

/-- The free `ℚ`-algebra on two generators; `x := ι ℚ 0`, `y := ι ℚ 1`. -/
abbrev WeylFree : Type := FreeAlgebra ℚ (Fin 2)

namespace R_66

/-- The free generator `x`. -/
def X0 : WeylFree := FreeAlgebra.ι ℚ 0

/-- The free generator `y`. -/
def Y0 : WeylFree := FreeAlgebra.ι ℚ 1

/-- The single defining relation of the first Weyl algebra, `xy - yx = 1`. -/
inductive Rel : WeylFree → WeylFree → Prop
  | weyl : Rel (X0 * Y0 - Y0 * X0) 1

end R_66

/-- `RING_000066`: the first Weyl algebra `ℚ⟨x, y⟩/(xy - yx - 1)`. -/
@[implicit_reducible]
def R_66 := RingQuot R_66.Rel

instance : Ring R_66 := inferInstanceAs (Ring (RingQuot R_66.Rel))

instance : Algebra ℚ R_66 := inferInstanceAs (Algebra ℚ (RingQuot R_66.Rel))

namespace R_66

/-- The quotient map `ℚ⟨x, y⟩ → R_66`. -/
def mk : WeylFree →ₐ[ℚ] R_66 := RingQuot.mkAlgHom ℚ R_66.Rel

theorem mk_surjective : Function.Surjective mk := RingQuot.mkAlgHom_surjective ℚ R_66.Rel

/-- The image of the generator `x` (the "`d/dt`" generator). -/
def x : R_66 := mk R_66.X0

/-- The image of the generator `y` (the "multiplication by `t`" generator). -/
def y : R_66 := mk R_66.Y0

/-- The defining relation, `xy - yx = 1`. -/
theorem rel : x * y - y * x = 1 := by
  rw [x, y, ← map_mul, ← map_mul, ← map_sub]
  exact (RingQuot.mkAlgHom_rel ℚ R_66.Rel.weyl).trans (map_one _)

/-! ### The differential-operator model -/

/-- `∂`, differentiation of `ℚ[t]`. -/
noncomputable def Dop : Module.End ℚ (Polynomial ℚ) := Polynomial.derivative

/-- `t·`, multiplication by the variable on `ℚ[t]`. -/
noncomputable def Top : Module.End ℚ (Polynomial ℚ) := LinearMap.mulLeft ℚ (Polynomial.X)

theorem Dop_Top_commutator : Dop * Top - Top * Dop = 1 := by
  refine LinearMap.ext fun f => ?_
  change derivative (X * f) - X * derivative f = f
  rw [derivative_mul, derivative_X, one_mul]
  ring

/-- The differential-operator representation of the *free* algebra: `x ↦ ∂`, `y ↦ t·`. -/
noncomputable def repFree : WeylFree →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  FreeAlgebra.lift ℚ fun i => if i = 0 then Dop else Top

@[simp] theorem repFree_X0 : repFree R_66.X0 = Dop := by
  simp [repFree, R_66.X0, FreeAlgebra.lift_ι_apply]

@[simp] theorem repFree_Y0 : repFree R_66.Y0 = Top := by
  simp [repFree, R_66.Y0, FreeAlgebra.lift_ι_apply]

/-- The differential-operator representation `R_66 → End ℚ ℚ[t]`, `x ↦ ∂`, `y ↦ t·`.

This is in fact an isomorphism onto the algebra of differential operators on the line (the
Poincaré–Birkhoff–Witt statement for `A₁`), but only two much weaker consequences are needed below:
nontriviality of `R_66` (which only needs the map to *exist*), and injectivity of `rep` restricted
to `ℚ[y]`, which is `R_66.Ymap_injective`. -/
noncomputable def rep : R_66 →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨repFree, by
    rintro _ _ ⟨⟩
    rw [map_sub, map_mul, map_mul, repFree_X0, repFree_Y0, map_one]
    exact Dop_Top_commutator⟩

@[simp] theorem rep_mk (a : WeylFree) : rep (mk a) = repFree a := by
  rw [rep, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem rep_x : rep x = Dop := by rw [x, rep_mk, repFree_X0]

@[simp] theorem rep_y : rep y = Top := by rw [y, rep_mk, repFree_Y0]

end R_66

instance : Nontrivial R_66 := by
  refine ⟨1, 0, fun h => ?_⟩
  have h1 : (1 : Module.End ℚ (Polynomial ℚ)) = 0 := by
    simpa using congrArg R_66.rep h
  have := congrArg (fun f : Module.End ℚ (Polynomial ℚ) => f 1) h1
  simp at this

-- `R_66` is noncommutative (`x * y ≠ y * x`), so `ringKrullDim` — which needs `CommSemiring` — is
-- not statable for it; DART records `krull_dim = null` for this ring anyway.

namespace R_66

/-! ### Normal ordering

The two commutation rules that drive everything: `x` differentiates in `y` and `y` differentiates
in `x` (up to sign).  Both are immediate inductions from `xy - yx = 1`. -/

theorem x_mul_y : x * y = y * x + 1 := by rw [← rel]; abel

/-- `x yⁱ⁺¹ = yⁱ⁺¹ x + (i+1) yⁱ`. -/
theorem x_mul_y_pow_succ (i : ℕ) :
    x * y ^ (i + 1) = y ^ (i + 1) * x + ((i + 1 : ℕ) : ℚ) • y ^ i := by
  induction i with
  | zero => simpa using x_mul_y
  | succ i ih =>
    calc x * y ^ (i + 1 + 1)
        = (x * y) * y ^ (i + 1) := by rw [pow_succ' y (i + 1), ← mul_assoc]
      _ = y * (x * y ^ (i + 1)) + y ^ (i + 1) := by rw [x_mul_y, add_mul, one_mul, mul_assoc]
      _ = y * (y ^ (i + 1) * x + ((i + 1 : ℕ) : ℚ) • y ^ i) + y ^ (i + 1) := by rw [ih]
      _ = y ^ (i + 1 + 1) * x + ((i + 1 + 1 : ℕ) : ℚ) • y ^ (i + 1) := by
            rw [mul_add, ← mul_assoc, ← pow_succ' y (i + 1), mul_smul_comm, ← pow_succ' y i]
            push_cast
            module

/-- `x yⁱ = yⁱ x + i yⁱ⁻¹` (the `i = 0` case being `x = x`). -/
theorem x_mul_y_pow (i : ℕ) : x * y ^ i = y ^ i * x + (i : ℚ) • y ^ (i - 1) := by
  cases i with
  | zero => simp
  | succ i => simpa using x_mul_y_pow_succ i

/-- `xʲ⁺¹ y = y xʲ⁺¹ + (j+1) xʲ`. -/
theorem x_pow_succ_mul_y (j : ℕ) :
    x ^ (j + 1) * y = y * x ^ (j + 1) + ((j + 1 : ℕ) : ℚ) • x ^ j := by
  induction j with
  | zero => simpa using x_mul_y
  | succ j ih =>
    calc x ^ (j + 1 + 1) * y
        = x ^ (j + 1) * (x * y) := by rw [pow_succ x (j + 1), mul_assoc]
      _ = (x ^ (j + 1) * y) * x + x ^ (j + 1) := by rw [x_mul_y, mul_add, mul_one, mul_assoc]
      _ = (y * x ^ (j + 1) + ((j + 1 : ℕ) : ℚ) • x ^ j) * x + x ^ (j + 1) := by rw [ih]
      _ = y * x ^ (j + 1 + 1) + ((j + 1 + 1 : ℕ) : ℚ) • x ^ (j + 1) := by
            rw [add_mul, mul_assoc, ← pow_succ x (j + 1), smul_mul_assoc, ← pow_succ x j]
            push_cast
            module

/-- `xʲ y = y xʲ + j xʲ⁻¹`. -/
theorem x_pow_mul_y (j : ℕ) : x ^ j * y = y * x ^ j + (j : ℚ) • x ^ (j - 1) := by
  cases j with
  | zero => simp
  | succ j => simpa using x_pow_succ_mul_y j

/-! ### The PBW monomials span

`ℚ`-span of `{ yⁱxʲ }` is closed under left multiplication by `x` and by `y` (that is exactly the
normal-ordering rules above), and `R_66` is generated as a `ℚ`-algebra by `x` and `y`, so the span
is everything.  *Linear independence* of the monomials is not needed anywhere below and is not
proved; the arguments only use a (possibly non-unique) expansion. -/

theorem adjoin_x_y : Algebra.adjoin ℚ ({x, y} : Set R_66) = ⊤ := by
  have h1 : (mk : WeylFree →ₐ[ℚ] R_66) '' (Set.range (FreeAlgebra.ι ℚ : Fin 2 → WeylFree))
      = ({x, y} : Set R_66) := by
    rw [← Set.range_comp]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← h1, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top mk).2 mk_surjective

/-- The PBW monomials `yⁱxʲ` span the first Weyl algebra over `ℚ`. -/
theorem span_monomials :
    Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) = ⊤ := by
  set V := Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) with hV
  have hgen : ∀ i j : ℕ, y ^ i * x ^ j ∈ V := fun i j => Submodule.subset_span ⟨(i, j), rfl⟩
  have hy : ∀ v ∈ V, y * v ∈ V := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => y * v ∈ V) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      have h : y * (y ^ i * x ^ j) = y ^ (i + 1) * x ^ j := by
        rw [← mul_assoc, ← pow_succ' y i]
      rw [h]; exact hgen (i + 1) j
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact V.add_mem ha hb
    · intro r a _ ha; rw [mul_smul_comm]; exact V.smul_mem r ha
  have hx : ∀ v ∈ V, x * v ∈ V := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => x * v ∈ V) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      have h : x * (y ^ i * x ^ j) = y ^ i * x ^ (j + 1) + (i : ℚ) • (y ^ (i - 1) * x ^ j) := by
        rw [← mul_assoc, x_mul_y_pow, add_mul, mul_assoc, ← pow_succ' x j, smul_mul_assoc]
      rw [h]
      exact V.add_mem (hgen i (j + 1)) (V.smul_mem _ (hgen (i - 1) j))
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact V.add_mem ha hb
    · intro r a _ ha; rw [mul_smul_comm]; exact V.smul_mem r ha
  have hclosure : ∀ z ∈ Submonoid.closure ({x, y} : Set R_66), z ∈ V := by
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one => simpa using hgen 0 0
    | mul_left g hg w _ ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hx _ ih
      · exact hy _ ih
  rw [hV, eq_top_iff, ← Algebra.top_toSubmodule, ← adjoin_x_y, Algebra.adjoin_eq_span]
  exact Submodule.span_le.2 hclosure

/-! ### The polynomial subalgebra `ℚ[y]`

`y` is transcendental over `ℚ` in `R_66`: the differential-operator model sends `p(y)` to
multiplication by `p(t)`, and `Algebra.lmul` is injective. This is the only input from `rep`
that is needed, and it replaces the full PBW independence statement. -/

/-- `ℚ[y] → R_66`. -/
noncomputable def Ymap : ℚ[X] →ₐ[ℚ] R_66 := Polynomial.aeval y

@[simp] theorem Ymap_X : Ymap X = y := by simp [Ymap]

@[simp] theorem Ymap_X_pow (i : ℕ) : Ymap (X ^ i) = y ^ i := by simp [Ymap]

theorem rep_comp_Ymap : rep.comp Ymap = Algebra.lmul ℚ ℚ[X] :=
  Polynomial.algHom_ext (by
    change rep (Ymap X) = Algebra.lmul ℚ ℚ[X] X
    rw [Ymap_X, rep_y]
    rfl)

/-- `y` is transcendental: `p ↦ p(y)` is injective. -/
theorem Ymap_injective : Function.Injective Ymap := by
  intro a b hab
  refine Algebra.lmul_injective (R := ℚ) (A := ℚ[X]) ?_
  have h : rep.comp Ymap a = rep.comp Ymap b := by simp only [AlgHom.comp_apply, hab]
  rwa [rep_comp_Ymap] at h

theorem Ymap_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : Ymap p ≠ 0 := fun h =>
  hp (Ymap_injective (by rw [h, map_zero]))

/-! ### `ad y` lowers the `x`-degree, `ad x` differentiates `ℚ[y]` -/

theorem ady_monomial (i j : ℕ) :
    adAlg ℚ y (y ^ i * x ^ j) = (-(j : ℚ)) • (y ^ i * x ^ (j - 1)) := by
  have h1 : y * (y ^ i * x ^ j) = y ^ (i + 1) * x ^ j := by rw [← mul_assoc, ← pow_succ' y i]
  have h2 : (y ^ i * x ^ j) * y = y ^ (i + 1) * x ^ j + (j : ℚ) • (y ^ i * x ^ (j - 1)) := by
    rw [mul_assoc, x_pow_mul_y, mul_add, ← mul_assoc, ← pow_succ y i, mul_smul_comm]
  rw [adAlg_apply, h1, h2]
  module

theorem ady_pow_monomial (k i j : ℕ) :
    ((adAlg ℚ y) ^ k) (y ^ i * x ^ j)
      = ((-1 : ℚ) ^ k * (j.descFactorial k : ℚ)) • (y ^ i * x ^ (j - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (adAlg ℚ y) k, mul_apply_eq_comp, ih, map_smul, ady_monomial, smul_smul]
    have hsub : j - k - 1 = j - (k + 1) := by omega
    rw [hsub]
    congr 1
    rw [Nat.descFactorial_succ]
    push_cast
    ring

theorem adx_y_pow (n : ℕ) : adAlg ℚ x (y ^ n) = (n : ℚ) • y ^ (n - 1) := by
  rw [adAlg_apply, x_mul_y_pow]
  module

theorem adx_Ymap (p : ℚ[X]) : adAlg ℚ x (Ymap p) = Ymap (derivative p) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, ← map_add, ← map_add]
  · intro n a
    have hL : Ymap ((Polynomial.monomial n) a) = a • y ^ n := by
      simp [Ymap, Polynomial.aeval_monomial, Algebra.smul_def]
    have hR : Ymap (derivative ((Polynomial.monomial n) a)) = (a * n) • y ^ (n - 1) := by
      rw [Polynomial.derivative_monomial]
      simp [Ymap, Polynomial.aeval_monomial, Algebra.smul_def]
    rw [hL, hR, map_smul, adx_y_pow, smul_smul]

theorem adx_pow_Ymap (k : ℕ) (p : ℚ[X]) :
    ((adAlg ℚ x) ^ k) (Ymap p) = Ymap (derivative^[k] p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [adAlg_pow_succ_apply, adx_Ymap, ih, Function.iterate_succ_apply]

/-! ### The leading symbol -/

/-- Every nonzero `P` has a well-defined `x`-order `m`: `ad y` kills it after `m + 1` steps, and
after exactly `m` steps it lands on a **nonzero** element of `ℚ[y]` — the leading symbol. -/
theorem exists_symbol {P : R_66} (hP : P ≠ 0) :
    ∃ (m : ℕ) (p : ℚ[X]), p ≠ 0 ∧ ((adAlg ℚ y) ^ (m + 1)) P = 0 ∧
      ((adAlg ℚ y) ^ m) P = Ymap p := by
  have hmem : P ∈ Submodule.span ℚ (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) := by
    rw [span_monomials]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  have hcsupp : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hP (by simpa using hc.symm)
  obtain ⟨q₀, hq₀mem, hq₀⟩ := Finset.exists_mem_eq_sup c.support hcsupp Prod.snd
  set m := c.support.sup Prod.snd with hm
  have hle : ∀ p ∈ c.support, p.2 ≤ m := fun p hp => Finset.le_sup (f := Prod.snd) hp
  have key : ∀ k : ℕ, ((adAlg ℚ y) ^ k) P =
      ∑ p ∈ c.support, (c p * ((-1 : ℚ) ^ k * (p.2.descFactorial k : ℚ))) •
        (y ^ p.1 * x ^ (p.2 - k)) := by
    intro k
    rw [← hc, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, ady_pow_monomial, smul_smul]
  refine ⟨m, ∑ p ∈ c.support.filter (fun p => p.2 = m),
    (c p * ((-1 : ℚ) ^ m * (m.factorial : ℚ))) • (X : ℚ[X]) ^ p.1, ?_, ?_, ?_⟩
  · -- the symbol is nonzero: read off the coefficient at `q₀.1`
    intro hzero
    have hq₀f : q₀ ∈ c.support.filter (fun p => p.2 = m) :=
      Finset.mem_filter.2 ⟨hq₀mem, hq₀.symm⟩
    have hcoeff : (∑ p ∈ c.support.filter (fun p => p.2 = m),
        (c p * ((-1 : ℚ) ^ m * (m.factorial : ℚ))) • (X : ℚ[X]) ^ p.1).coeff q₀.1
        = c q₀ * ((-1 : ℚ) ^ m * (m.factorial : ℚ)) := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single q₀]
      · simp
      · intro b hb hne
        have hb2 : b.2 = m := (Finset.mem_filter.1 hb).2
        have hne1 : ¬ q₀.1 = b.1 := fun h => hne (Prod.ext h.symm (hb2.trans hq₀))
        simp [Polynomial.coeff_X_pow, hne1]
      · intro h; exact absurd hq₀f h
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    have hc0 : c q₀ ≠ 0 := Finsupp.mem_support_iff.1 hq₀mem
    have h2 : ((-1 : ℚ) ^ m * (m.factorial : ℚ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) (Nat.cast_ne_zero.2 m.factorial_ne_zero)
    exact hc0 ((mul_eq_zero.1 hcoeff.symm).resolve_right h2)
  · -- `ad y` kills `P` after `m + 1` steps
    rw [key (m + 1)]
    refine Finset.sum_eq_zero fun p hp => ?_
    have : p.2.descFactorial (m + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.2 (Nat.lt_succ_of_le (hle p hp))
    rw [this]
    simp
  · -- after exactly `m` steps we land on the symbol
    rw [key m, map_sum]
    rw [← Finset.sum_subset (Finset.filter_subset (fun p => p.2 = m) c.support)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : p.2 = m := (Finset.mem_filter.1 hp).2
      rw [map_smul, Ymap_X_pow, hp2, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    · intro p hp hnot
      have hp2 : p.2 ≠ m := fun h => hnot (Finset.mem_filter.2 ⟨hp, h⟩)
      have : p.2.descFactorial m = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_le_of_ne (hle p hp) hp2)
      rw [this]
      simp

theorem exists_iterate_derivative_C {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ derivative^[p.natDegree] p = C c := by
  have h1 : (derivative^[p.natDegree] p).natDegree = 0 :=
    Nat.le_zero.1 (by simpa using Polynomial.natDegree_iterate_derivative p p.natDegree)
  refine ⟨(derivative^[p.natDegree] p).coeff 0, ?_,
    Polynomial.eq_C_of_natDegree_eq_zero h1⟩
  rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 p.natDegree.factorial_ne_zero)
    (Polynomial.leadingCoeff_ne_zero.2 hp)

end R_66

/-! ### Subsets DART records for `RING_000066`

DART lists the Jacobson radical, the nilpotents and the zero divisors as `{0}` and the idempotents
as `{0, 1}`.  All four are consequences of two classical facts about `A₁(ℚ)`: it is a **domain**
and it is a **simple ring** (in characteristic `0`), both proved below from the leading-symbol
machinery. -/

namespace R_66

/-- **The order is additive.**  For nonzero `a, b` there are orders `m, n` (`ad y` kills `b` after
`n + 1` steps) with `ad y ^ (m + n) (a * b) ≠ 0` — in particular `a * b ≠ 0`, and `a * b` cannot be
`ad y`-killed in fewer than `m + n` steps. -/
theorem exists_ad_mul_ne_zero {a b : R_66} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m n : ℕ, ((adAlg ℚ y) ^ (m + 1)) a = 0 ∧ ((adAlg ℚ y) ^ (n + 1)) b = 0 ∧
      ((adAlg ℚ y) ^ (m + n)) (a * b) ≠ 0 := by
  obtain ⟨m, p, hp, ham1, ham⟩ := exists_symbol ha
  obtain ⟨n, q, hq, hbn1, hbn⟩ := exists_symbol hb
  refine ⟨m, n, ham1, hbn1, ?_⟩
  rw [adAlg_pow_mul (R := ℚ) y m n a b ham1 hbn1, ham, hbn, ← map_mul]
  intro hzero
  have hc : ((m + n).choose m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right m n)).ne'
  refine Ymap_ne_zero (mul_ne_zero hp hq) ?_
  have h3 := congrArg (fun z : R_66 => (((m + n).choose m : ℚ))⁻¹ • z) hzero
  simpa [smul_smul, inv_mul_cancel₀ hc] using h3

theorem ady_one : adAlg ℚ y (1 : R_66) = 0 := by simp

theorem ady_pow_succ_one (k : ℕ) : ((adAlg ℚ y) ^ (k + 1)) (1 : R_66) = 0 := by
  rw [adAlg_pow_succ_apply, ady_one, map_zero]

theorem ady_x : adAlg ℚ y x = -1 := by
  rw [adAlg_apply, ← neg_sub, rel]

theorem x_ne_zero : x ≠ 0 := by
  intro h
  have : (-1 : R_66) = 0 := by rw [← ady_x, h, map_zero]
  simpa using congrArg Neg.neg this

/-- `x` has no left inverse in `A₁(ℚ)`: `r x = 1` would make `1` `ad y`-killable in fewer steps
than the additivity of the order allows. -/
theorem not_mul_x_eq_one (r : R_66) : r * x ≠ 1 := by
  intro h
  have hr : r ≠ 0 := by rintro rfl; simp at h
  obtain ⟨m, n, _, hn1, hne⟩ := exists_ad_mul_ne_zero hr x_ne_zero
  rw [h] at hne
  match hmn : m + n with
  | 0 =>
    have hn0 : n = 0 := by omega
    rw [hn0] at hn1
    rw [adAlg_pow_succ_apply, pow_zero, ady_x] at hn1
    simp at hn1
  | (k + 1) => exact hne (by rw [hmn, ady_pow_succ_one])

/-- `x` has no right inverse in `A₁(ℚ)`. -/
theorem not_x_mul_eq_one (r : R_66) : x * r ≠ 1 := by
  intro h
  have hr : r ≠ 0 := by rintro rfl; simp at h
  obtain ⟨m, n, hm1, _, hne⟩ := exists_ad_mul_ne_zero x_ne_zero hr
  rw [h] at hne
  match hmn : m + n with
  | 0 =>
    have hm0 : m = 0 := by omega
    rw [hm0] at hm1
    rw [adAlg_pow_succ_apply, pow_zero, ady_x] at hm1
    simp at hm1
  | (k + 1) => exact hne (by rw [hmn, ady_pow_succ_one])

end R_66

theorem R_66_noZeroDivisors : NoZeroDivisors R_66 := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  obtain ⟨m, n, _, _, hne⟩ := R_66.exists_ad_mul_ne_zero ha hb
  exact hne (by rw [hab, map_zero])

/-- `A₁(ℚ)` is a domain: the leading symbols (in `ℚ[y]`, a domain) multiply. -/
theorem R_66_isDomain : IsDomain R_66 := by
  have := R_66_noZeroDivisors
  exact { }

/-- `A₁(ℚ)` is a simple ring: iterating `ad y` on a nonzero element of a two-sided ideal produces
a nonzero `p(y)`, and iterating `ad x` on that differentiates `p` down to a nonzero constant, which
is a unit. -/
theorem R_66_isSimpleRing : IsSimpleRing R_66 := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rcases eq_or_ne I ⊥ with h | h
  · exact Or.inl h
  refine Or.inr ?_
  obtain ⟨P, hPI, hP0⟩ : ∃ P ∈ I, P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h (TwoSidedIdeal.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · rw [TwoSidedIdeal.mem_bot]; exact hcon z hz
    · rw [TwoSidedIdeal.mem_bot] at hz; rw [hz]; exact I.zero_mem
  have hadI : ∀ (t : R_66) (k : ℕ) (Q : R_66), Q ∈ I → ((adAlg ℚ t) ^ k) Q ∈ I := by
    intro t k
    induction k with
    | zero => intro Q hQ; simpa using hQ
    | succ k ih =>
      intro Q hQ
      rw [adAlg_pow_succ_apply]
      refine ih _ ?_
      rw [adAlg_apply]
      exact I.sub_mem (I.mul_mem_left t Q hQ) (I.mul_mem_right Q t hQ)
  obtain ⟨m, p, hp, _, hpm⟩ := R_66.exists_symbol hP0
  have h1 : R_66.Ymap p ∈ I := hpm ▸ hadI R_66.y m P hPI
  obtain ⟨c, hc0, hcE⟩ := R_66.exists_iterate_derivative_C hp
  have h2 : algebraMap ℚ R_66 c ∈ I := by
    have : R_66.Ymap (C c) ∈ I := by
      rw [← hcE, ← R_66.adx_pow_Ymap]
      exact hadI R_66.x _ _ h1
    simpa [R_66.Ymap] using this
  have hone : (1 : R_66) ∈ I := by
    have := I.mul_mem_left (algebraMap ℚ R_66 c⁻¹) _ h2
    rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
  refine TwoSidedIdeal.ext fun z => ⟨fun _ => trivial, fun _ => ?_⟩
  simpa using I.mul_mem_right 1 z hone

attribute [dart_ring] R_66

end DartLean
