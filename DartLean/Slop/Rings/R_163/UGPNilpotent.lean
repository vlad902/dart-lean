module

public import DartLean.Slop.Rings.R_163.UGPSeries
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

/-! # Nilpotent elements of Camillo–Nielsen's McCoy ring

Let `x` lie in the augmentation ideal of `R₁₆₃` and let `A`, `T` be its junction encoding
(`UGPSeries.lean`), so that `x^(m+1)` encodes to `(AT)ᵐA`. Over `K = 𝔽₂(t)` the weighted series
`∑ₘ tᵐ (AT)ᵐ A` has the coefficient `∑ₘ tᵐ ((AT)ᵐA)(p)` at a path word `p`, and distinct powers
of `t` cannot cancel. The finite automaton of `UGPAutomaton.lean` for `C = t·AT` therefore gives:

* if `x` is nilpotent, no power of `x` has a normal word of length `≥ d = seriesStateCount x`;
* conversely, if the powers `x^(m+1)`, `m < 2d`, have no normal words with length in `[d, 2d)`,
  then the window test (`geomSum_coeff_eq_zero_of_window`) kills all coefficients at lengths
  `≥ d`, so `(AT)^(d-1) A = 0` and `x^d = 0`.
-/

namespace DartLean.R163UGP

open R163ACCP Module

noncomputable local instance (S : Finset Let163) : DecidableEq (Initial S) := Classical.decEq _

/-! ### Weighting by a transcendental scalar -/

section Weight

variable {E I J : Type*} [Fintype I] [DecidableEq I]

/-- The field `𝔽₂(t)`. -/
abbrev WeightField := RatFunc (ZMod 2)

/-- The transcendental `t`. -/
noncomputable def tWeight : WeightField := algebraMap (Polynomial (ZMod 2)) WeightField Polynomial.X

/-- Extension of scalars from `𝔽₂` to `𝔽₂(t)`. -/
noncomputable def scalarExt : WordAlgebra E →ₐ[ZMod 2] MonoidAlgebra WeightField (FreeMonoid E) :=
  MonoidAlgebra.mapAlgHom _ (Algebra.ofId (ZMod 2) WeightField)

lemma scalarExt_coeff (f : WordAlgebra E) (w : FreeMonoid E) :
    (scalarExt f).coeff w = algebraMap (ZMod 2) WeightField (f.coeff w) :=
  MonoidAlgebra.coeff_mapAlgHom _ _ _

lemma scalarExt_mem {S : Set (FreeMonoid E)} {f : WordAlgebra E}
    (hf : f ∈ MonoidAlgebra.supported (ZMod 2) (ZMod 2) S) :
    scalarExt f ∈ MonoidAlgebra.supported WeightField WeightField S := by
  rw [MonoidAlgebra.mem_supported'] at hf ⊢
  intro w hw
  rw [scalarExt_coeff, hf w hw, map_zero]

lemma weight_mem {S : Set (FreeMonoid E)} {f : WordAlgebra E}
    (hf : f ∈ MonoidAlgebra.supported (ZMod 2) (ZMod 2) S) :
    tWeight • scalarExt f ∈ MonoidAlgebra.supported WeightField WeightField S :=
  Submodule.smul_mem _ _ (scalarExt_mem hf)

lemma weighted_coeff (C : Matrix I I (WordAlgebra E)) (A : Matrix I J (WordAlgebra E)) (N : ℕ)
    (i : I) (j : J) (p : FreeMonoid E) :
    ((geomSum (tWeight • C.map scalarExt) N * A.map scalarExt) i j).coeff p =
      ∑ m ∈ Finset.range N,
        tWeight ^ m * algebraMap (ZMod 2) WeightField (((C ^ m * A) i j).coeff p) := by
  have hpow (m : ℕ) : (C.map scalarExt) ^ m = (C ^ m).map scalarExt :=
    (map_pow (scalarExt (E := E)).toRingHom.mapMatrix C m).symm
  rw [geomSum, Matrix.sum_mul, Matrix.sum_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (C ^ m).map scalarExt * A.map scalarExt = (C ^ m * A).map scalarExt :=
    (Matrix.map_mul (f := (scalarExt (E := E)).toRingHom)).symm
  rw [smul_pow, Matrix.smul_mul, hpow, hm]
  simp only [Matrix.smul_apply, MonoidAlgebra.coeff_smul_apply, Matrix.map_apply,
    scalarExt_coeff, smul_eq_mul]

lemma weighted_sum_eq_zero {N : ℕ} {c : ℕ → ZMod 2}
    (h : ∑ m ∈ Finset.range N, tWeight ^ m * algebraMap (ZMod 2) WeightField (c m) = 0) :
    ∀ m < N, c m = 0 := by
  have hpoly : algebraMap (Polynomial (ZMod 2)) WeightField
      (∑ m ∈ Finset.range N, Polynomial.C (c m) * Polynomial.X ^ m) = 0 := by
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, mul_comm, tWeight, IsScalarTower.algebraMap_apply (ZMod 2)
      (Polynomial (ZMod 2)) WeightField, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [← map_zero (algebraMap (Polynomial (ZMod 2)) WeightField)] at hpoly
  have h0 := RatFunc.algebraMap_injective (ZMod 2) hpoly
  intro m hm
  have := congrArg (fun q : Polynomial (ZMod 2) => q.coeff m) h0
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hm] using this

end Weight

/-! ### Nilpotence through the weighted series -/

section Nilpotent

variable {x : R_163} (hx : eps163 x = 0)

/-- The encoded coefficients of a power of `x` are its normal-form coefficients. -/
lemma powMatrix_coeff_cases (m : ℕ) (i j) (p : FreeMonoid (Junction (seriesAlphabet x))) :
    (((posMatrix hx * junctionMatrix (seriesAlphabet x)) ^ m * posMatrix hx) i j).coeff p = 0 ∨
      ∃ w : NormalWord (seriesAlphabet x), p.toList.length + 1 = w.val.length ∧
        (((posMatrix hx * junctionMatrix (seriesAlphabet x)) ^ m * posMatrix hx) i j).coeff p =
          Phi163 (x ^ (m + 1)) w.val := by
  rw [← positiveEncode_posPow]
  rcases positiveEncode_coeff_cases _ (posPow hx m) i j p with h | ⟨w, hw⟩
  · exact Or.inl h
  · right
    refine ⟨w, ?_, ?_⟩
    · have := pathOf_length w
      rw [hw] at this
      exact this
    · have := positiveEncode_coeff_pathOf _ (posPow hx m) w
      rw [hw] at this
      rw [this, posPow_val]

lemma powMatrix_long (m : ℕ) (i j) :
    (((posMatrix hx * junctionMatrix (seriesAlphabet x)) ^ m * posMatrix hx) i j) ∈
      MonoidAlgebra.supported (ZMod 2) (ZMod 2) (longWords _ m) := by
  have hC1 : ∀ i j, (posMatrix hx * junctionMatrix (seriesAlphabet x)) i j ∈
      MonoidAlgebra.supported (ZMod 2) (ZMod 2) (longWords _ 1) := fun i j => by
    simpa using mem_longWords_mul (fun _ _ => mem_longWords_zero _) junctionMatrix_long i j
  simpa using mem_longWords_mul (mem_longWords_pow hC1 m) (fun _ _ => mem_longWords_zero _) i j

/-- A nonempty word that is not a positive normal word over the alphabet of `x` has zero
coefficient in every power of `x`. -/
lemma Phi_pow_eq_zero_of_not_normal (m : ℕ) {w : List Let163} (hne : w ≠ [])
    (hw : ¬ PositiveNormal (seriesAlphabet x) w) : Phi163 (x ^ (m + 1)) w = 0 := by
  by_contra h
  have hmem : x ^ (m + 1) ∈ retainedAlphabetRing (seriesAlphabet_closed x) :=
    Subring.pow_mem _ (mem_retained_seriesAlphabet x) _
  have hover : Over (seriesAlphabet x) w := (Finsupp.mem_supported (ZMod 2) _).mp
    (show Phi163 _ ∈ wordsSat163 (Over _) from hmem) (Finsupp.mem_support_iff.mpr h)
  have hnorm : Normal w := (Finsupp.mem_supported (ZMod 2) _).mp (Phi_mem_normal _)
    (Finsupp.mem_support_iff.mpr h)
  exact hw ⟨hne, hnorm, hover⟩

/-- The weighted automaton data for `x`. -/
noncomputable abbrev wA := (posMatrix hx).map scalarExt

noncomputable abbrev wC := tWeight • (posMatrix hx * junctionMatrix (seriesAlphabet x)).map scalarExt

lemma wC_long (i j) : wC hx i j ∈ MonoidAlgebra.supported WeightField WeightField
    (longWords (Junction (seriesAlphabet x)) 1) := by
  refine weight_mem ?_
  simpa using mem_longWords_mul (fun _ _ => mem_longWords_zero _) junctionMatrix_long i j

lemma wC_short (i j) : wC hx i j ∈ MonoidAlgebra.supported WeightField WeightField
    (shortWords (Junction (seriesAlphabet x)) (seriesLength x + 1 + 1)) :=
  weight_mem (Submodule.sum_mem _ fun l _ => mul_mem_shortWords (posMatrix_short hx i l)
    (junctionMatrix_short l j))

lemma wA_short (i j) : wA hx i j ∈ MonoidAlgebra.supported WeightField WeightField
    (shortWords (Junction (seriesAlphabet x)) (seriesLength x + 1 + 1)) :=
  scalarExt_mem (MonoidAlgebra.supported_mono (fun u (hu : u ∈ shortWords _ _) =>
    (show u.toList.length < seriesLength x + 1 + 1 from Nat.lt_succ_of_lt hu))
    (posMatrix_short hx i j))

/-- The state count of `x` without the length shift. -/
noncomputable abbrev pathStateCount (x : R_163) : ℕ :=
  stateCount (Initial (seriesAlphabet x)) (Final (seriesAlphabet x))
    (Junction (seriesAlphabet x)) (seriesLength x + 1)

/-- If every encoded power vanishes at the path words of length `≥ n`, so does
`(AT)^n A`, and then `x^(n+1) = 0`. -/
lemma pow_eq_zero_of_long {x : R_163} (hx : eps163 x = 0) (n : ℕ)
    (h : ∀ (m : ℕ) (p : FreeMonoid (Junction (seriesAlphabet x))), n ≤ p.toList.length → ∀ i j,
      (((posMatrix hx * junctionMatrix (seriesAlphabet x)) ^ m * posMatrix hx) i j).coeff p = 0) :
    x ^ (n + 1) = 0 := by
  have henc : positiveEncode (seriesAlphabet_closed x) (posPow hx n) = 0 := by
    rw [positiveEncode_posPow]
    ext i j p
    by_cases hp : n ≤ p.toList.length
    · exact h n p hp i j
    · exact (MonoidAlgebra.mem_supported' ..).mp (powMatrix_long hx n i j) p hp
  have h0 : posPow hx n = 0 :=
    positiveEncode_injective _ (henc.trans (map_zero _).symm)
  rw [← posPow_val hx n, h0]
  rfl

end Nilpotent

lemma powMatrix_coeff_pathOf {x : R_163} (hx : eps163 x = 0) (m : ℕ)
    (v : NormalWord (seriesAlphabet x)) :
    (((posMatrix hx * junctionMatrix (seriesAlphabet x)) ^ m * posMatrix hx)
      (pathOf v).val.1.1 (pathOf v).val.1.2).coeff (pathOf v).val.2 =
      Phi163 (x ^ (m + 1)) v.val := by
  rw [← positiveEncode_posPow, positiveEncode_coeff_pathOf, posPow_val]

lemma truncWords_eq_iff (a b : ℕ) (hab : b ≤ a) (z : R_163) :
    truncWords a z = truncWords b z ↔ ∀ w : List Let163, b ≤ w.length → w.length < a →
      Phi163 z w = 0 := by
  constructor
  · intro h w hb ha
    have := congrArg (fun y => Phi163 y w) h
    simp only [Phi_truncWords, Finsupp.filter_apply] at this
    simpa [ha, show ¬ w.length < b by omega] using this
  · intro h
    unfold truncWords
    congr 1
    ext w
    simp only [Finsupp.filter_apply]
    by_cases ha : w.length < a <;> by_cases hb : w.length < b
    · simp [ha, hb]
    · simp [ha, hb, h w (by omega) ha]
    · omega
    · simp [ha, hb]

/-- **Nilpotence test.** With `d = seriesStateCount r`, an element `r` is nilpotent iff
`ε(r) = 0` and the powers `r^(m+1)`, `m < 2d`, have no normal words with length in `[d, 2d)`. -/
theorem isNilpotent_iff_window (r : R_163) : IsNilpotent r ↔ eps163 r = 0 ∧
    ∀ m < 2 * seriesStateCount r, ∀ w : List Let163, seriesStateCount r ≤ w.length →
      w.length < 2 * seriesStateCount r → Phi163 (r ^ (m + 1)) w = 0 := by
  have hd : seriesStateCount r = pathStateCount r + 1 := rfl
  have hpc : pathStateCount r = stateCount (Initial (seriesAlphabet r)) (Final (seriesAlphabet r))
      (Junction (seriesAlphabet r)) (seriesLength r + 1) := rfl
  constructor
  · rintro ⟨M, hM⟩
    have hx : eps163 r = 0 := (IsNilpotent.map ⟨M, hM⟩ eps163).eq_zero
    refine ⟨hx, ?_⟩
    -- the weighted series of a nilpotent element is a polynomial
    have hlong : ∀ (p : List (Junction (seriesAlphabet r))), pathStateCount r ≤ p.length →
        ∀ i j, ((geomSum (wC hx) (p.length + 1) * wA hx) i j).coeff (FreeMonoid.ofList p) = 0 := by
      refine geomSum_coeff_eq_zero (wA hx) (k := seriesLength r + 1) (by omega) (wC_long hx)
        (wC_short hx) (wA_short hx)
        (D := (Finset.range M).sup fun m => seriesLength (r ^ (m + 1))) ?_
      intro p hp i j
      rw [weighted_coeff]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases powMatrix_coeff_cases hx m i j (FreeMonoid.ofList p) with h | ⟨w, hw, h⟩
      · rw [h, map_zero, mul_zero]
      · rw [h]
        by_cases hm : M ≤ m + 1
        · rw [pow_eq_zero_of_le hm hM, Phi163_zero, Finsupp.zero_apply, map_zero, mul_zero]
        · have hle : seriesLength (r ^ (m + 1)) ≤ p.length :=
            (Finset.le_sup (f := fun m => seriesLength (r ^ (m + 1)))
              (Finset.mem_range.mpr (by omega))).trans hp
          have h0 : Phi163 (r ^ (m + 1)) w.val = 0 := by
            by_contra h0
            have := length_le_seriesLength h0
            simp only at hw
            omega
          rw [h0, map_zero, mul_zero]
    intro m _ w hw1 hw2
    by_cases hn : PositiveNormal (seriesAlphabet r) w
    · let v : NormalWord (seriesAlphabet r) := ⟨w, hn⟩
      have hl := pathOf_length v
      change _ = w.length at hl
      rw [show w = v.val from rfl, ← powMatrix_coeff_pathOf hx]
      by_cases hmp : m ≤ (pathOf v).val.2.toList.length
      · have h := hlong (pathOf v).val.2.toList (by omega) (pathOf v).val.1.1 (pathOf v).val.1.2
        simp only [FreeMonoid.ofList_toList] at h
        rw [weighted_coeff] at h
        exact weighted_sum_eq_zero h m (by omega)
      · exact (MonoidAlgebra.mem_supported' ..).mp (powMatrix_long hx m _ _) _
          (by simp only [longWords, Set.mem_ofPred_eq]; omega)
    · exact Phi_pow_eq_zero_of_not_normal m (by rintro rfl; simp at hw1; omega) hn
  · rintro ⟨hx, hwin⟩
    refine ⟨pathStateCount r + 1, pow_eq_zero_of_long hx _ fun m p hp i j => ?_⟩
    have hall := geomSum_coeff_eq_zero_of_window (wA hx) (k := seriesLength r + 1) (by omega)
      (wC_long hx) (wC_short hx) (wA_short hx) (pathStateCount r) (fun q hq1 hq2 i j => by
        rw [weighted_coeff]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        rcases powMatrix_coeff_cases hx m i j (FreeMonoid.ofList q) with h | ⟨w, hw, h⟩
        · rw [h, map_zero, mul_zero]
        · simp only at hw
          rw [h, hwin m (by omega) w.val (by omega) (by omega), map_zero, mul_zero])
      p.toList hp i j
    simp only [FreeMonoid.ofList_toList] at hall
    rw [weighted_coeff] at hall
    by_cases hmp : m < p.toList.length + 1
    · exact weighted_sum_eq_zero hall m hmp
    · exact (MonoidAlgebra.mem_supported' ..).mp (powMatrix_long hx m i j) p
        (by simp only [longWords, Set.mem_ofPred_eq]; omega)

end DartLean.R163UGP

end
