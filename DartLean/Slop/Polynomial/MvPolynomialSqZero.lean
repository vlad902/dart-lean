module

public import DartLean.Slop.Polynomial.MvPolynomialSpanX
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! # `R[x_i : i ∈ σ]/(x_i)²`, the polynomial ring truncated in degree `≥ 2`

For a commutative ring `R` and a type of variables `σ`, the quotient of `MvPolynomial σ R` by the
square of the irrelevant ideal `𝔧 = (x_i : i ∈ σ)` is the "first-order neighbourhood of the
origin".  This file records, uniformly in `σ` and `R`:

* the residue map `ev : R[σ]/𝔧² → R` (evaluation at the origin), and `𝔪 := ker ev = 𝔧/𝔧²`;
* `𝔪² = 0` (`mul_eq_zero_of_ev_eq_zero`);
* for `R` a field: `R[σ]/𝔧²` is local with maximal ideal `𝔪`, its units are the elements with
  nonzero constant term, its nilpotents and Jacobson radical are `𝔪`, and its only idempotents
  are `0, 1`;
* for `σ` finite: `R[σ]/𝔧² ≅ R ⋉ R^σ`, the trivial square-zero extension (`ringEquivTSZ`),
  `x_i ↦ inr (Pi.single i 1)`.

DART rings of this shape: `RING_000023 = 𝔽₂[x, y]/(x, y)²` and
`RING_000216 = 𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²`. -/

open MvPolynomial

namespace DartLean

namespace MvPolynomialSqZero

variable {σ R : Type*} [CommRing R]

/-- The irrelevant ideal `(x_i : i ∈ σ)` of `R[σ]`. -/
noncomputable abbrev irr (σ R : Type*) [CommRing R] : Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range (X : σ → MvPolynomial σ R))

/-- `R[σ]/(x_i)²`. -/
abbrev Q (σ R : Type*) [CommRing R] := MvPolynomial σ R ⧸ irr σ R ^ 2

theorem irr_le_ker : irr σ R ≤ RingHom.ker (MvPolynomial.eval (0 : σ → R)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp [RingHom.mem_ker]

theorem sq_le_ker : irr σ R ^ 2 ≤ RingHom.ker (MvPolynomial.eval (0 : σ → R)) :=
  (Ideal.pow_le_self (by norm_num)).trans irr_le_ker

/-- The residue map `R[σ]/(x_i)² → R`, evaluation at the origin. -/
noncomputable def ev : Q σ R →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval 0) fun _ ha ↦ sq_le_ker ha

@[simp]
theorem ev_mk (f : MvPolynomial σ R) : ev (Ideal.Quotient.mk (irr σ R ^ 2) f) = eval 0 f := rfl

theorem ev_surjective : Function.Surjective (ev : Q σ R →+* R) :=
  fun r ↦ ⟨Ideal.Quotient.mk _ (C r), by simp⟩

instance [Nontrivial R] : Nontrivial (Q σ R) :=
  ev_surjective.nontrivial

/-- `𝔪² = 0`: the product of two elements with zero constant term vanishes. -/
theorem mul_eq_zero_of_ev_eq_zero {x y : Q σ R} (hx : ev x = 0) (hy : ev y = 0) :
    x * y = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact Ideal.mul_mem_mul (mem_span_X_of_eval_zero hx) (mem_span_X_of_eval_zero hy)

/-- The kernel of the residue map is the image of the irrelevant ideal, `𝔧/𝔧²`. -/
theorem ker_ev_eq_map :
    RingHom.ker (ev : Q σ R →+* R) = (irr σ R).map (Ideal.Quotient.mk (irr σ R ^ 2)) := by
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, ev_mk]
  constructor
  · intro h
    exact Ideal.mem_map_of_mem _ (mem_span_X_of_eval_zero h)
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h
    obtain ⟨g, hg, hgf⟩ := h
    rw [Ideal.Quotient.eq] at hgf
    have h1 := irr_le_ker hg
    have h2 := sq_le_ker hgf
    rw [RingHom.mem_ker] at h1 h2
    rw [map_sub, h1, zero_sub, neg_eq_zero] at h2
    exact h2

/-! ### Over a field: a local ring with square-zero maximal ideal -/

section Field

variable {k : Type*} [Field k]

theorem isUnit_iff_ev_ne_zero (x : Q σ k) : IsUnit x ↔ ev x ≠ 0 := by
  constructor
  · intro hx h0
    have := hx.map ev
    rw [h0] at this
    exact not_isUnit_zero this
  · intro hx
    -- `x = c (1 - n)` with `c = ev x` a unit scalar and `n` square-zero.
    set c : Q σ k := Ideal.Quotient.mk _ (C (ev x))
    set c' : Q σ k := Ideal.Quotient.mk _ (C (ev x)⁻¹)
    have hcc' : c * c' = 1 := by
      rw [← map_mul, ← C_mul, mul_inv_cancel₀ hx, C_1, map_one]
    have hn : ev (1 - c' * x) = 0 := by
      simp [c', inv_mul_cancel₀ hx]
    have hnn : (1 - c' * x) * (1 - c' * x) = 0 := mul_eq_zero_of_ev_eq_zero hn hn
    refine IsUnit.of_mul_eq_one (c' * (1 + (1 - c' * x))) ?_
    have : x * (c' * (1 + (1 - c' * x))) = 1 - (1 - c' * x) * (1 - c' * x) := by ring
    rw [this, hnn, sub_zero]

theorem ker_ev_isMaximal : (RingHom.ker (ev : Q σ k →+* k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ ev_surjective

theorem eq_ker_ev_of_isMaximal (m : Ideal (Q σ k)) (hm : m.IsMaximal) :
    m = RingHom.ker ev := by
  have hle : m ≤ RingHom.ker ev := fun y hy ↦ by
    rw [RingHom.mem_ker]
    by_contra h
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hy ((isUnit_iff_ev_ne_zero y).mpr h))
  exact hm.eq_of_le ker_ev_isMaximal.ne_top hle

instance : IsLocalRing (Q σ k) :=
  IsLocalRing.of_unique_max_ideal ⟨RingHom.ker ev, ker_ev_isMaximal, eq_ker_ev_of_isMaximal⟩

theorem maximalIdeal_eq : IsLocalRing.maximalIdeal (Q σ k) = RingHom.ker ev :=
  (IsLocalRing.eq_maximalIdeal ker_ev_isMaximal).symm

theorem jacobson_eq : Ring.jacobson (Q σ k) = RingHom.ker ev := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_antisymm (sInf_le ker_ev_isMaximal) (le_sInf fun m hm ↦ ?_)
  exact (eq_ker_ev_of_isMaximal m hm).ge

theorem isNilpotent_iff_ev_eq_zero (x : Q σ k) : IsNilpotent x ↔ ev x = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have : IsNilpotent (ev x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
    exact this.eq_zero
  · intro hx
    exact ⟨2, by rw [pow_two]; exact mul_eq_zero_of_ev_eq_zero hx hx⟩

theorem isIdempotentElem_iff (x : Q σ k) : IsIdempotentElem x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hx
    have hev : IsIdempotentElem (ev x) := by
      change ev x * ev x = ev x
      rw [← map_mul, hx]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hev with h | h
    · exact Or.inl (IsIdempotentElem.eq_zero_of_isNilpotent hx
        ((isNilpotent_iff_ev_eq_zero x).mpr h))
    · right
      have h1 : ev (1 - x) = 0 := by simp [h]
      have h2 := IsIdempotentElem.eq_zero_of_isNilpotent (IsIdempotentElem.one_sub hx)
        ((isNilpotent_iff_ev_eq_zero _).mpr h1)
      exact (sub_eq_zero.mp h2).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- Every prime contains the nil ideal `ker ev`, hence equals it: Krull dimension `0`. -/
instance : Ring.KrullDimLE 0 (Q σ k) := by
  refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
  have hle : RingHom.ker ev ≤ P := fun x hx ↦ by
    have h2 : x ^ 2 = 0 := by
      rw [pow_two x]
      exact mul_eq_zero_of_ev_eq_zero (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hx)
    exact hP.mem_of_pow_mem 2 (h2 ▸ P.zero_mem)
  exact (ker_ev_isMaximal.eq_of_le hP.ne_top hle) ▸ ker_ev_isMaximal

/-- **Multiplication on `𝔪` only sees the residue**: for `ev u = 0`, `x u = ev(x) u`. -/
theorem mul_eq_C_mul (x : Q σ k) {u : Q σ k} (hu : ev u = 0) :
    x * u = Ideal.Quotient.mk _ (C (ev x)) * u := by
  rw [← sub_eq_zero, ← sub_mul]
  exact mul_eq_zero_of_ev_eq_zero (by simp) hu

end Field

/-! ### Finitely many variables: `R[σ]/(x_i)² ≅ R ⋉ R^σ` -/

section Finite

variable [DecidableEq σ]

/-- The trivial square-zero extension `R ⋉ R^σ`. -/
abbrev TSZ (σ R : Type*) [CommRing R] := TrivSqZeroExt R (σ → R)

/-- `R[σ] → R ⋉ R^σ`, `x_i ↦ inr (Pi.single i 1)`. -/
noncomputable def aevalTSZ : MvPolynomial σ R →ₐ[R] TSZ σ R :=
  MvPolynomial.aeval fun i ↦ TrivSqZeroExt.inr (Pi.single i 1)

theorem aevalTSZ_fst (f : MvPolynomial σ R) : (aevalTSZ f).fst = eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [aevalTSZ, TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [aevalTSZ] at hp ⊢

theorem aevalTSZ_eq_inr_of_mem {f : MvPolynomial σ R} (hf : f ∈ irr σ R) :
    aevalTSZ f = TrivSqZeroExt.inr (aevalTSZ f).snd := by
  have h0 : (aevalTSZ f).fst = 0 := by
    rw [aevalTSZ_fst]; exact RingHom.mem_ker.mp (irr_le_ker hf)
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (aevalTSZ f), h0]
  simp

theorem aevalTSZ_eq_zero_of_mem {f : MvPolynomial σ R} (hf : f ∈ irr σ R ^ 2) :
    aevalTSZ f = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [map_mul, aevalTSZ_eq_inr_of_mem ha, aevalTSZ_eq_inr_of_mem hb, TrivSqZeroExt.inr_mul_inr]
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

/-- `R[σ]/(x_i)² → R ⋉ R^σ`. -/
noncomputable def toTSZ : Q σ R →+* TSZ σ R :=
  Ideal.Quotient.lift _ (aevalTSZ : MvPolynomial σ R →ₐ[R] TSZ σ R).toRingHom
    fun _ ha ↦ aevalTSZ_eq_zero_of_mem ha

@[simp]
theorem toTSZ_mk (f : MvPolynomial σ R) :
    toTSZ (Ideal.Quotient.mk (irr σ R ^ 2) f) = aevalTSZ f := rfl

theorem toTSZ_mk_X (i : σ) :
    toTSZ (Ideal.Quotient.mk (irr σ R ^ 2) (X i)) = TrivSqZeroExt.inr (Pi.single i 1) := by
  simp [aevalTSZ]

omit [DecidableEq σ] in
/-- The classes of distinct variables are distinct. -/
theorem mk_X_injective [Nontrivial R] :
    Function.Injective fun i : σ ↦ Ideal.Quotient.mk (irr σ R ^ 2) (X i) := by
  classical
  intro i j h
  have h1 := congrArg (fun x ↦ (toTSZ x).snd i) h
  simp only [toTSZ_mk_X, TrivSqZeroExt.snd_inr, Pi.single_eq_same] at h1
  by_contra hij
  rw [Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

omit [DecidableEq σ] in
theorem mk_X_ne_zero [Nontrivial R] (i : σ) : Ideal.Quotient.mk (irr σ R ^ 2) (X i) ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (fun x ↦ (toTSZ x).snd i) h
  simp only [toTSZ_mk_X, map_zero, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero,
    Pi.single_eq_same, Pi.zero_apply] at h1
  exact one_ne_zero h1

variable [Fintype σ]

/-- The normal form `a + ∑ bᵢ xᵢ` of an element of `R[σ]/(x_i)²`. -/
noncomputable def nf (a : R) (b : σ → R) : MvPolynomial σ R := C a + ∑ i, C (b i) * X i

theorem aevalTSZ_nf (a : R) (b : σ → R) :
    aevalTSZ (nf a b) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by
  simp only [nf, map_add, map_sum, map_mul, aevalTSZ, aeval_C, aeval_X,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr]
  rw [← TrivSqZeroExt.inr_sum]
  congr 2
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

omit [DecidableEq σ] in
/-- Every polynomial is congruent to its degree-`≤ 1` part modulo `(x_i)²`. -/
theorem exists_nf (f : MvPolynomial σ R) :
    ∃ a b, f - nf a b ∈ irr σ R ^ 2 := by
  have hf : f - C (eval 0 f) ∈ irr σ R := sub_C_eval_zero_mem_span_X f
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hf
  refine ⟨eval 0 f, fun i ↦ eval 0 (c i), ?_⟩
  have : f - nf (eval 0 f) (fun i ↦ eval 0 (c i))
      = ∑ i, (c i - C (eval 0 (c i))) * X i := by
    rw [nf, ← sub_sub, ← hc, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  rw [this, pow_two]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Ideal.mul_mem_mul (sub_C_eval_zero_mem_span_X _) (Ideal.subset_span ⟨i, rfl⟩)

omit [DecidableEq σ] in
theorem mk_eq_mk_nf (f : MvPolynomial σ R) :
    ∃ a b, Ideal.Quotient.mk (irr σ R ^ 2) f = Ideal.Quotient.mk _ (nf a b) := by
  obtain ⟨a, b, h⟩ := exists_nf f
  exact ⟨a, b, Ideal.Quotient.eq.mpr h⟩

omit [Fintype σ] in
theorem toTSZ_bijective [Finite σ] : Function.Bijective (toTSZ : Q σ R →+* TSZ σ R) := by
  cases nonempty_fintype σ
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, b, h⟩ := mk_eq_mk_nf f
    rw [h, toTSZ_mk, aevalTSZ_nf] at hx
    have ha : a = 0 := by simpa using congrArg TrivSqZeroExt.fst hx
    have hb : b = 0 := by simpa using congrArg TrivSqZeroExt.snd hx
    rw [h, ha, hb, Ideal.Quotient.eq_zero_iff_mem]
    simp [nf]
  · intro t
    refine ⟨Ideal.Quotient.mk _ (nf t.fst t.snd), ?_⟩
    rw [toTSZ_mk, aevalTSZ_nf, TrivSqZeroExt.inl_fst_add_inr_snd_eq]

omit [Fintype σ] in
/-- **`R[σ]/(x_i)² ≅ R ⋉ R^σ`**. -/
noncomputable def ringEquivTSZ [Finite σ] : Q σ R ≃+* TSZ σ R :=
  RingEquiv.ofBijective toTSZ toTSZ_bijective

end Finite

end MvPolynomialSqZero

end DartLean
