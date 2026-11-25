module

public import DartLean.Slop.RingProperties.P_46.Def
public import Mathlib.RingTheory.Jacobson.Ring
public import DartLean.Slop.PI.PIRegularMatrixUnits
public import DartLean.Slop.Socle.MarkovMaxPIPiRegular
public import DartLean.Slop.PI.KaplanskyFull
public import DartLean.Slop.FPF.FPFBoundedIndex
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

universe u

/-! # Central matrix summands of a semiprimitive π-regular ring of bounded index

Shared interface for the π-regular FPF theorems (`T_101334`, `T_101335`).

`IsMatrixCornerSummand f n` says that the central idempotent `f` of `S` carries a full set of
`m × m` matrix units (`m ≤ n`) summing to `f` whose `(0,0)` corner is strongly regular
(regular and reduced). Equivalently `f S ≃ Mₘ(A)` with `A` strongly regular; we keep it
elementwise inside `S` so that later steps can work in `S` directly.

`exists_matrixCornerSummand_le` (step C): in a semiprimitive, π-regular ring of bounded index
`n`, every nonzero two-sided ideal contains a nonzero central idempotent `f` with this structure
(compare R. L. Snider, Comm. Algebra, doi 10.1081/AGB-100107937, proof of Thm 1, and Goodearl,
*Von Neumann Regular Rings*, Lemma 7.17; the proof here is a direct maximal-matrix-units
argument, see `DartLean.Slop.PI.PIRegularMatrixUnits`).
-/


namespace DartLean

namespace FPFPiRegular

variable {S : Type*} [Ring S]

/-- `f` is a nonzero central idempotent with matrix units `E i j` (`i j : Fin m`, `0 < m ≤ n`)
summing on the diagonal to `f`, whose corner `E₀₀ S E₀₀` is strongly regular. -/
def IsMatrixCornerSummand (f : S) (n : ℕ) : Prop :=
  IsIdempotentElem f ∧ f ∈ Subring.center S ∧ f ≠ 0 ∧
    ∃ (m : ℕ) (hm : 0 < m) (E : Fin m → Fin m → S), m ≤ n ∧
      (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
      ∑ i, E i i = f ∧
      (∀ x : S, ∃ y : S,
        E ⟨0, hm⟩ ⟨0, hm⟩ * x * E ⟨0, hm⟩ ⟨0, hm⟩ =
          (E ⟨0, hm⟩ ⟨0, hm⟩ * x * E ⟨0, hm⟩ ⟨0, hm⟩) * (E ⟨0, hm⟩ ⟨0, hm⟩ * y * E ⟨0, hm⟩ ⟨0, hm⟩) *
            (E ⟨0, hm⟩ ⟨0, hm⟩ * x * E ⟨0, hm⟩ ⟨0, hm⟩)) ∧
      (∀ x : S, IsNilpotent (E ⟨0, hm⟩ ⟨0, hm⟩ * x * E ⟨0, hm⟩ ⟨0, hm⟩) →
        E ⟨0, hm⟩ ⟨0, hm⟩ * x * E ⟨0, hm⟩ ⟨0, hm⟩ = 0)

open PIRegularMatrix Finset in
/-- **Step C** (Snider Thm 1 / Goodearl 7.17): a semiprimitive π-regular ring of bounded index
`n` has, inside every nonzero two-sided ideal, a central matrix summand `f S ≅ Mₘ(A)`, `m ≤ n`,
`A` strongly regular.

Proof (elementary, no Pierce stalks): take `k` maximal such that `U` holds a `k × k` system of
matrix units (`k ≤ n` by `le_of_isSystem`). A nonzero square-zero element in `eSe` (`e = E₀₀`), in `hSe` or in `eSh`
(`h = 1 - g`, `g = Σ Eᵢᵢ`) would give a `(k+1)`-system (`exists_pair`, `isSystem_succ`). Hence
`eSe` is reduced and `g` is central, and `eSe` is regular (`corner_regular`). -/
theorem exists_matrixCornerSummand_le (hJ : Ring.jacobson S = ⊥) (h46 : P_46 S) {n : ℕ}
    (hn : ∀ x : S, IsNilpotent x → x ^ n = 0) {U : TwoSidedIdeal S} (hU : U ≠ ⊥) :
    ∃ f ∈ U, IsMatrixCornerSummand f n := by
  classical
  obtain ⟨u, huU, hu, hu0⟩ := exists_idempotent_mem h46 hJ hU
  have h1 : IsSystem U 1 :=
    ⟨Nat.one_pos, fun _ _ => u, fun _ j k' _ => by simp [Subsingleton.elim j k', hu.eq],
      fun _ _ => huU, hu0⟩
  set k := Nat.findGreatest (IsSystem U) n with hkdef
  have hkS : IsSystem U k := Nat.findGreatest_spec (le_of_isSystem hn h1) h1
  have hmax : ¬ IsSystem U (k + 1) := fun h => by
    have := Nat.le_findGreatest (le_of_isSystem hn h) h
    omega
  clear_value k
  obtain ⟨hk0, E, hE, hEU, h0⟩ := hkS
  set o : Fin k := ⟨0, hk0⟩ with ho
  have he : IsIdempotentElem (E o o) := by
    rw [IsIdempotentElem, hE]; simp
  set g := ∑ i, E i i with hgdef
  clear_value g
  have hEg : ∀ a b, E a b * g = E a b := by
    intro a b
    rw [hgdef, mul_sum, sum_eq_single b]
    · simp [hE]
    · intro c _ hc; simp [hE, Ne.symm hc]
    · simp
  have hgE : ∀ a b, g * E a b = E a b := by
    intro a b
    rw [hgdef, sum_mul, sum_eq_single a]
    · simp [hE]
    · intro c _ hc; simp [hE, hc]
    · simp
  have hg : IsIdempotentElem g := by
    rw [IsIdempotentElem]
    nth_rewrite 2 [hgdef]
    rw [mul_sum]
    simp only [hgE]
    exact hgdef.symm
  set h := 1 - g with hhdef
  clear_value h
  have hgh1 : g + h = 1 := by rw [hhdef]; abel
  have hh : IsIdempotentElem h := by
    rw [IsIdempotentElem, hhdef, sub_mul, mul_sub, mul_sub, hg.eq]; simp
  have hEh : ∀ a b, E a b * h = 0 := fun a b => by rw [hhdef, mul_sub, hEg]; simp
  have hhE : ∀ a b, h * E a b = 0 := fun a b => by rw [hhdef, sub_mul, hgE]; simp
  have hEoo : ∀ b, E o b * E o o = if b = o then E o o else 0 := fun b => hE _ _ _ _
  have hEoo' : ∀ b, E o o * E b o = if o = b then E o o else 0 := fun b => hE _ _ _ _
  -- (B) the corner `eSe` has no nonzero square-zero element
  have noSq : ∀ z, E o o * z * E o o = z → z * z = 0 → z = 0 := by
    intro z hz hz2
    by_contra hz0
    obtain ⟨p, q, x, y, hp, hq, hpq, hqp, hp0, -, hep, hpe, hqq0, hq0q, hx, hy, hyx, hxy⟩ :=
      exists_pair h46 hJ he he (Or.inl rfl) hz hz2 hz0
    apply hmax
    refine isSystem_succ hk0 hE hEU hp hq hp0 hep hpe (fun b => ?_) (fun b => ?_) hx hy hyx hxy
    · rw [← hqq0, show p * E o b * (E o o * q) = p * (E o b * E o o) * q by
        simp only [mul_assoc], hEoo]
      split_ifs
      · rw [hpe, hpq]
      · rw [mul_zero, zero_mul]
    · rw [← hq0q, show q * E o o * E b o * p = q * (E o o * E b o) * p by
        simp only [mul_assoc], hEoo']
      split_ifs
      · rw [mul_assoc, hep, hqp]
      · rw [mul_zero, zero_mul]
  -- (A) `h S e = 0`
  have hA : ∀ s, h * s * E o o = 0 := by
    intro s
    by_contra hz0
    have hz : h * (h * s * E o o) * E o o = h * s * E o o := by
      rw [show h * (h * s * E o o) * E o o = (h * h) * s * (E o o * E o o) by
        simp only [mul_assoc], hh.eq, he.eq]
    have hz2 : h * s * E o o * (h * s * E o o) = 0 := by
      rw [show h * s * E o o * (h * s * E o o) = h * s * (E o o * h) * s * E o o by
        simp only [mul_assoc], hEh, mul_zero, zero_mul, zero_mul]
    obtain ⟨p, q, x, y, hp, hq, -, -, hp0, -, hep, hpe, hqq0, hq0q, hx, hy, hyx, hxy⟩ :=
      exists_pair h46 hJ he hh (Or.inr ⟨hhE o o, hEh o o⟩) hz hz2 hz0
    apply hmax
    refine isSystem_succ hk0 hE hEU hp hq hp0 hep hpe (fun b => ?_) (fun b => ?_) hx hy hyx hxy
    · rw [← hqq0, show p * E o b * (h * q) = p * (E o b * h) * q by simp only [mul_assoc],
        hEh, mul_zero, zero_mul]
    · rw [← hq0q, show q * h * E b o * p = q * (h * E b o) * p by simp only [mul_assoc],
        hhE, mul_zero, zero_mul]
  -- (A') `e S h = 0`
  have hA' : ∀ s, E o o * s * h = 0 := by
    intro s
    by_contra hz0
    have hz : E o o * (E o o * s * h) * h = E o o * s * h := by
      rw [show E o o * (E o o * s * h) * h = (E o o * E o o) * s * (h * h) by
        simp only [mul_assoc], hh.eq, he.eq]
    have hz2 : E o o * s * h * (E o o * s * h) = 0 := by
      rw [show E o o * s * h * (E o o * s * h) = E o o * s * (h * E o o) * s * h by
        simp only [mul_assoc], hhE, mul_zero, zero_mul, zero_mul]
    obtain ⟨p, q, x, y, hp, hq, -, -, hp0', hq0, hhp, hph, heq, hqe, hx, hy, hyx, hxy⟩ :=
      exists_pair h46 hJ hh he (Or.inr ⟨hEh o o, hhE o o⟩) hz hz2 hz0
    apply hmax
    refine isSystem_succ hk0 hE hEU hq hp hq0 heq hqe (fun b => ?_) (fun b => ?_) hy hx hxy hyx
    · rw [← hhp, show q * E o b * (h * p) = q * (E o b * h) * p by simp only [mul_assoc],
        hEh, mul_zero, zero_mul]
    · rw [← hph, show p * h * E b o * q = p * (h * E b o) * q by simp only [mul_assoc],
        hhE, mul_zero, zero_mul]
  -- `g` is central
  have hEii : ∀ i, E i i = E i o * E o o * E o i := by
    intro i; rw [hE i o o o]; simp [hE]
  have hhg : ∀ s, h * s * g = 0 := by
    intro s
    rw [hgdef, mul_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [hEii, show h * s * (E i o * E o o * E o i) = h * (s * E i o) * E o o * E o i by
      simp only [mul_assoc], hA, zero_mul]
  have hgh : ∀ s, g * s * h = 0 := by
    intro s
    rw [hgdef, sum_mul, sum_mul]
    refine sum_eq_zero fun i _ => ?_
    rw [hEii, show E i o * E o o * E o i * s * h = E i o * (E o o * (E o i * s) * h) by
      simp only [mul_assoc], hA', mul_zero]
  have hcen : ∀ s, s * g = g * s := by
    intro s
    calc s * g = (g + h) * s * g := by rw [hgh1, one_mul]
      _ = g * s * g := by rw [add_mul, add_mul, hhg, add_zero]
      _ = g * s * (g + h) := by rw [mul_add, hgh, add_zero]
      _ = g * s := by rw [hgh1, mul_one]
  have hcorner : ∀ x : S, E o o * (E o o * x * E o o) * E o o = E o o * x * E o o := by
    intro x
    rw [show E o o * (E o o * x * E o o) * E o o = (E o o * E o o) * x * (E o o * E o o) by
      simp only [mul_assoc], he.eq]
  refine ⟨g, ?_, hg, Subring.mem_center_iff.mpr hcen, ?_, k, hk0, E,
    le_of_isSystem hn ⟨hk0, E, hE, hEU, h0⟩, hE, hgdef.symm, fun x => ?_, fun x hx => ?_⟩
  · rw [hgdef]
    exact Finset.sum_induction _ (· ∈ U) (fun _ _ => U.add_mem) U.zero_mem fun i _ => hEU i i
  · intro hg0
    apply h0
    rw [← hEg o o, hg0, mul_zero]
  · obtain ⟨y, hy, hay⟩ := corner_regular h46 he noSq (hcorner x)
    exact ⟨y, by rw [hy, hay]⟩
  · exact corner_eq_zero_of_isNilpotent he noSq (hcorner x) hx

end FPFPiRegular

end DartLean

namespace DartLean

/-! ## π-regular PI rings: nil Jacobson radical and bounded index modulo it

Throughout `R` is π-regular (`P_46`), `J := Ring.jacobson R`
and `S := R ⧸ J`.

## Step A: setup
* `FPFPiRegularNil.isNilpotent_of_mem_jacobson`: `J` is nil.
* `FPFPiRegularNil.P_46_quotient`, `FPFPiRegularNil.P_51_quotient`: `S` is π-regular, and PI when
  `R` is (both pass to any surjective image: `P_46_of_surjective`).
* `FPFPiRegularNil.jacobson_quotient_eq_bot`: `Ring.jacobson S = ⊥`.
* `FPFPiRegularNil.idempotentsLiftModJacobson`: idempotents of `S` lift to `R`.
* `FPFPiRegularNil.exists_orthogonal_lift`: every finite orthogonal family of idempotents of `S`
  lifts to an orthogonal family of idempotents of `R`.

## Step B: bounded index, in a stronger form
Bounded index of `S` holds for an arbitrary
π-regular PI ring `R`, with an explicit bound read off a multilinear identity of degree `d`:
* `FPFPiRegularNil.pow_mem_of_isPrimeIdeal`: for every prime two-sided ideal `P` and nilpotent `x`,
  `x ^ (d ^ 2) ∈ P`. `R ⧸ P` is simple (Markov, `MarkovMaxPI.primesSimple_of_P_46`), so primitive,
  so finite-dimensional over its centre `Z` with `4 · dim_Z ≤ d²` (Kaplansky, `kaplansky_full`).
  Its left length is at most `dim_Z` (left ideals are `Z`-subspaces), and a nilpotent of a ring of
  left length `≤ n` has `n`-th power `0` (`FPFBoundedIndex.pow_eq_zero_of_length_le`).
* `FPFPiRegularNil.exists_pow_mem_primeRadical`: one `N` with `x ^ N ∈ primeRadical R` for every
  nilpotent `x`; hence `x ^ N ∈ J` (`exists_pow_mem_jacobson`), as the prime radical is nil.
* `FPFPiRegularNil.exists_pow_eq_zero_quotient`: bounded index of `S`:
  `∃ N, ∀ x : S, IsNilpotent x → x ^ N = 0`.
-/

namespace FPFPiRegularNil

open PICentralSimple P51

variable {R : Type u} [Ring R]

/-! ### Step A -/

/-- **The Jacobson radical of a π-regular ring is nil.** -/
theorem isNilpotent_of_mem_jacobson (h46 : P_46 R) {x : R} (hx : x ∈ Ring.jacobson R) :
    IsNilpotent x :=
  MarkovMaxPI.isNilpotent_of_mem_jacobson_of_P_46 h46 hx

/-- π-regularity passes to surjective images. -/
theorem P_46_of_surjective {A : Type*} [Ring A] (f : R →+* A) (hf : Function.Surjective f)
    (h46 : P_46 R) : P_46 A := fun a => by
  obtain ⟨r, rfl⟩ := hf a
  obtain ⟨x, n, hn, hx⟩ := h46 r
  exact ⟨f x, n, hn, by simpa [map_pow] using congrArg f hx⟩

theorem P_46_quotient (h46 : P_46 R) : P_46 (R ⧸ Ring.jacobson R) :=
  P_46_of_surjective _ Ideal.Quotient.mk_surjective h46

theorem P_51_quotient (h51 : P_51 R) : P_51 (R ⧸ Ring.jacobson R) :=
  P_51_of_surjective _ Ideal.Quotient.mk_surjective h51

theorem jacobson_quotient_eq_bot : Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ :=
  Ring.jacobson_quotient_jacobson R

/-- **Idempotents lift modulo `J`** (`J` is nil). -/
theorem idempotentsLiftModJacobson (h46 : P_46 R) : IdempotentsLiftModJacobson R :=
  idempotentsLiftModJacobson_of_nil fun _ hy => isNilpotent_of_mem_jacobson h46 hy

theorem ker_mk_isNilpotent (h46 : P_46 R) :
    ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x :=
  fun _ hx => isNilpotent_of_mem_jacobson h46 (Ideal.Quotient.eq_zero_iff_mem.mp hx)

/-- **Finite orthogonal families of idempotents lift modulo `J`.** -/
theorem exists_orthogonal_lift (h46 : P_46 R) {ι : Type*} [Finite ι]
    {e : ι → R ⧸ Ring.jacobson R} (he : OrthogonalIdempotents e) :
    ∃ e' : ι → R, OrthogonalIdempotents e' ∧ ∀ i, Ideal.Quotient.mk _ (e' i) = e i := by
  obtain ⟨e', h1, h2⟩ := OrthogonalIdempotents.lift_of_isNilpotent_ker _ (ker_mk_isNilpotent h46)
    he fun i => Ideal.Quotient.mk_surjective (e i)
  exact ⟨e', h1, fun i => congrFun h2 i⟩

/-! ### Step B -/

/-- A simple PI ring with a multilinear identity of degree `d` has left length `≤ d ^ 2`. -/
theorem length_le_of_isSimpleRing [IsSimpleRing R] (h51 : P_51 R) {d : ℕ}
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → R, evalPI r f = 0) : Module.length R R ≤ (d ^ 2 : ℕ) := by
  have h74 : P_74.left R := (T_18 (R := R) ‹IsSimpleRing R›).1
  obtain ⟨-, hfield, hfin, hbd⟩ := kaplansky_full h74 h51
  let _ : Field (Subring.center R) := hfield.toField
  have hle : Module.length R R ≤ Module.length (Subring.center R) R := by
    rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
    exact Order.krullDim_le_of_orderEmbedding
      (Submodule.restrictScalarsEmbedding (Subring.center R) R R)
  refine hle.trans ?_
  rw [Module.length_eq_finrank]
  have := hbd d f hf h1 hid
  exact_mod_cast (show Module.finrank (Subring.center R) R ≤ d ^ 2 by omega)

/-- **Prime factors of a π-regular PI ring have uniformly bounded index**: with a multilinear
identity of degree `d`, every nilpotent `x` has `x ^ (d ^ 2)` in every prime two-sided ideal. -/
theorem pow_mem_of_isPrimeIdeal (h46 : P_46 R) (h51 : P_51 R) {d : ℕ} {f : FreeIntAlgebra d}
    (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1) (hid : ∀ r : Fin d → R, evalPI r f = 0)
    {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {x : R} (hx : IsNilpotent x) :
    x ^ (d ^ 2) ∈ P := by
  obtain ⟨hnt, h9⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  let π := P.ringCon.mk'
  have hπ : Function.Surjective π := P.ringCon.mk'_surjective
  have hs : IsSimpleRing P.ringCon.Quotient :=
    MarkovMaxPI.primesSimple_of_P_46 h46 h51 _ π hπ hnt h9
  have hlen := length_le_of_isSimpleRing (P_51_of_surjective π hπ h51) hf h1
    (fun r => by
      obtain ⟨s, hs⟩ : ∃ s : Fin d → R, π ∘ s = r :=
        ⟨fun i => (hπ (r i)).choose, funext fun i => (hπ (r i)).choose_spec⟩
      rw [← hs]
      change evalPI (fun i => π (s i)) f = 0
      rw [← evalPI_map π, hid, map_zero])
  have hxn : IsNilpotent (π x) := hx.map π
  rw [← MarkovMaxPI.mk'_eq_zero_iff, map_pow]
  exact FPFBoundedIndex.pow_eq_zero_of_length_le hlen hxn

/-- **A π-regular PI ring has bounded index modulo its prime radical.** -/
theorem exists_pow_mem_primeRadical (h46 : P_46 R) (h51 : P_51 R) :
    ∃ N : ℕ, ∀ x : R, IsNilpotent x → x ^ N ∈ primeRadical R := by
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear h51
  exact ⟨d ^ 2, fun x hx => mem_primeRadical.mpr fun P hP =>
    pow_mem_of_isPrimeIdeal h46 h51 hf h1 hid hP hx⟩

/-- **A π-regular PI ring has bounded index modulo its Jacobson radical**, stated in `R`. -/
theorem exists_pow_mem_jacobson (h46 : P_46 R) (h51 : P_51 R) :
    ∃ N : ℕ, ∀ x : R, IsNilpotent x → x ^ N ∈ Ring.jacobson R := by
  obtain ⟨N, hN⟩ := exists_pow_mem_primeRadical h46 h51
  refine ⟨N, fun x hx => ?_⟩
  -- `primeRadical R` is a nil two-sided ideal, so it lies in `J`.
  refine mem_jacobson_iff_isUnit.mpr fun y z => IsNilpotent.isUnit_one_add
    (isNilpotent_of_mem_primeRadical ?_)
  exact (primeRadical R).mul_mem_right _ _ ((primeRadical R).mul_mem_left _ _ (hN x hx))

/-- **Step B: `R ⧸ J` has bounded index.** -/
theorem exists_pow_eq_zero_quotient (h46 : P_46 R) (h51 : P_51 R) :
    ∃ N : ℕ, ∀ x : R ⧸ Ring.jacobson R, IsNilpotent x → x ^ N = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_mem_jacobson h46 h51
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨k, hk⟩ := hx
  have hy : IsNilpotent y := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
    obtain ⟨m, hm⟩ := isNilpotent_of_mem_jacobson h46 hk
    exact ⟨k * m, by rw [pow_mul, hm]⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact hN y hy

end FPFPiRegularNil

end DartLean
