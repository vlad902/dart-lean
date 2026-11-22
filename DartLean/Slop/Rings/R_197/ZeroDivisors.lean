module

public import DartLean.Slop.Rings.R_197.Def
public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Ring

@[expose] public section

/-! # Zero divisors of `RING_000197 = M₂(R_196)` (`SUB_9`)

Write `π X ∈ M₂(A8)` for the `A8`-part of `X ∈ M₂(A8 ⋉ D/W)`. Then `X` is a zero divisor iff
`π X` is **not invertible over `W = V ⊔ V`**, i.e. `toW(π X)` is not a unit of `M₂(W)`.

* If `toW(π X) C = C toW(π X) = 1` with `C ∈ M₂(W)` and `X Y = 0`, then `π Y = 0` (cancel `C`),
  so `Y` is a matrix over `D/W`, `Y = [N]` for some `N ∈ M₂(D)`, and `X Y = [φ(π X) N]`. So
  `φ(π X) N ∈ M₂(W)`, whence `N = C φ(π X) N ∈ M₂(W)` (`W` is a ring) and `Y = 0`. Same on the
  right.
* Conversely let `X` be regular. If `N ≠ 0` in `M₂(D)` kills `φ(π X)` on one side, rescale `N`
  so that an entry lands outside `W` (`D/W ≠ 0`); then `[N]` kills `X`, a contradiction. So
  `φ(π X)` is regular, hence a unit of the Artinian ring `M₂(D)`, with inverse `B`; and
  `X [B] = [1] = 0` forces `B ∈ M₂(W)`, making `toW(π X)` a unit of `M₂(W)`.

The value does not depend on the parameter `D`. Example: the generic matrix `X = (x_ij)` lifted
to `M₂(R_196)` is a regular non-unit (it is invertible over `W` but not over `A8`).
-/

namespace DartLean

universe u

open FreeField R196 R_196 TrivSqZeroExt MulOpposite

namespace R_197

variable {prm : R_197.Param.{u}}

/-- The `A8`-part of a matrix over `R_196`, pushed to `W`. -/
noncomputable abbrev piW (X : Matrix (Fin 2) (Fin 2) (T prm)) : Matrix (Fin 2) (Fin 2) W :=
  X.map fun x => toW x.fst

/-- The `A8`-part of a matrix over `R_196`, pushed to `D`. -/
noncomputable abbrev piD (X : Matrix (Fin 2) (Fin 2) (T prm)) : Matrix (Fin 2) (Fin 2) prm.D :=
  X.map fun x => φ prm x.fst

/-- The matrix over `D/W ⊆ R_196` of classes of a matrix over `D`. -/
noncomputable abbrev cls (N : Matrix (Fin 2) (Fin 2) prm.D) : Matrix (Fin 2) (Fin 2) (T prm) :=
  N.map fun d => inr (mk d)

theorem piD_eq (X : Matrix (Fin 2) (Fin 2) (T prm)) : piD X = prm.j.mapMatrix (piW X) := rfl

theorem piW_mul (X Y : Matrix (Fin 2) (Fin 2) (T prm)) : piW (X * Y) = piW X * piW Y := by
  ext i k
  simp [Matrix.mul_apply]

theorem cls_eq_zero_iff (N : Matrix (Fin 2) (Fin 2) prm.D) :
    cls N = 0 ↔ ∃ C : Matrix (Fin 2) (Fin 2) W, prm.j.mapMatrix C = N := by
  constructor
  · intro h
    have h' : ∀ i k, ∃ w, prm.j w = N i k := fun i k => by
      refine mk_eq_zero.mp ?_
      have := congrArg snd (congrFun (congrFun h i) k)
      simpa using this
    choose C hC using h'
    exact ⟨Matrix.of C, by ext i k; exact hC i k⟩
  · rintro ⟨C, rfl⟩
    refine Matrix.ext fun i k => ?_
    change (inr (mk (prm.j (C i k))) : T prm) = 0
    rw [mk_eq_zero.mpr ⟨C i k, rfl⟩, inr_zero]

theorem mul_cls (X : Matrix (Fin 2) (Fin 2) (T prm)) (N : Matrix (Fin 2) (Fin 2) prm.D) :
    X * cls N = cls (piD X * N) := by
  ext i k
  · simp [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Matrix.map_apply, snd_sum, snd_mul, snd_inr, fst_inr,
      op_zero, smul_mk]
    simp [Fin.sum_univ_two, QuotientAddGroup.mk_add]

theorem cls_mul (X : Matrix (Fin 2) (Fin 2) (T prm)) (N : Matrix (Fin 2) (Fin 2) prm.D) :
    cls N * X = cls (N * piD X) := by
  ext i k
  · simp [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Matrix.map_apply, snd_sum, snd_mul, snd_inr, fst_inr,
      op_smul_mk]
    simp [Fin.sum_univ_two, QuotientAddGroup.mk_add]

/-- A matrix over `R_196` with zero `A8`-part is the class of a matrix over `D`. -/
theorem exists_cls {Y : Matrix (Fin 2) (Fin 2) (T prm)} (hY : piW Y = 0) :
    ∃ N, cls N = Y := by
  have h : ∀ i k, ∃ d, (inr (mk d) : T prm) = Y i k := fun i k => by
    obtain ⟨d, hd⟩ := mk_surjective (Y i k).snd
    refine ⟨d, ?_⟩
    have h0 : (Y i k).fst = 0 := toW_injective
      ((congrFun (congrFun hY i) k).trans (map_zero toW).symm)
    ext
    · simp [h0]
    · simp [hd]
  choose N hN using h
  exact ⟨Matrix.of N, by ext1 i k; exact hN i k⟩

theorem piW_eq_zero_of_mul {X Y : Matrix (Fin 2) (Fin 2) (T prm)} {C : Matrix (Fin 2) (Fin 2) W}
    (hC : C * piW X = 1) (h : X * Y = 0) : piW Y = 0 := by
  have h1 : piW X * piW Y = 0 := by rw [← piW_mul, h]; ext; simp
  rw [← one_mul (piW Y), ← hC, mul_assoc, h1, mul_zero]

theorem piW_eq_zero_of_mul' {X Y : Matrix (Fin 2) (Fin 2) (T prm)} {C : Matrix (Fin 2) (Fin 2) W}
    (hC : piW X * C = 1) (h : Y * X = 0) : piW Y = 0 := by
  have h1 : piW Y * piW X = 0 := by rw [← piW_mul, h]; ext; simp
  rw [← mul_one (piW Y), ← hC, ← mul_assoc, h1, zero_mul]

/-- Units over `W` are regular. -/
theorem mem_nonZeroDivisors_of_isUnit {X : Matrix (Fin 2) (Fin 2) (T prm)}
    (hX : IsUnit (piW X)) : X ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (T prm)) := by
  obtain ⟨u, hu⟩ := hX
  have h1 : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) W) * piW X = 1 := by rw [← hu, u.inv_mul]
  have h2 : piW X * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) W) = 1 := by rw [← hu, u.mul_inv]
  set C : Matrix (Fin 2) (Fin 2) W := ↑u⁻¹
  refine mem_nonZeroDivisors_iff.mpr ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · obtain ⟨N, rfl⟩ := exists_cls (piW_eq_zero_of_mul h1 hY)
    rw [mul_cls, cls_eq_zero_iff] at hY
    obtain ⟨E, hE⟩ := hY
    refine (cls_eq_zero_iff N).mpr ⟨C * E, ?_⟩
    rw [map_mul, hE, piD_eq, ← mul_assoc, ← map_mul, h1, map_one, one_mul]
  · obtain ⟨N, rfl⟩ := exists_cls (piW_eq_zero_of_mul' h2 hY)
    rw [cls_mul, cls_eq_zero_iff] at hY
    obtain ⟨E, hE⟩ := hY
    refine (cls_eq_zero_iff N).mpr ⟨E * C, ?_⟩
    rw [map_mul, hE, piD_eq, mul_assoc, ← map_mul, h2, map_one, mul_one]

/-- Some element of `D` lies outside `W`. -/
theorem exists_notMem : ∃ e : prm.D, mk e ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne_zero (prm := prm)
  obtain ⟨e, rfl⟩ := mk_surjective m
  exact ⟨e, hm⟩

/-- A regular matrix over `R_196` has `A8`-part regular in `M₂(D)`. -/
theorem piD_mem_nonZeroDivisors {X : Matrix (Fin 2) (Fin 2) (T prm)}
    (hX : X ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (T prm))) :
    piD X ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) prm.D) := by
  obtain ⟨e, he⟩ := exists_notMem (prm := prm)
  have key : ∀ N : Matrix (Fin 2) (Fin 2) prm.D, cls N = 0 → ∀ i k, mk (N i k) = 0 :=
    fun N h i k => by simpa using congrArg snd (congrFun (congrFun h i) k)
  refine mem_nonZeroDivisors_iff.mpr ⟨fun N hN => ?_, fun N hN => ?_⟩
  · by_contra hN0
    obtain ⟨i, k, hik⟩ : ∃ i k, N i k ≠ 0 := by
      by_contra h
      push Not at h
      exact hN0 (Matrix.ext h)
    set N' := N * Matrix.scalar (Fin 2) ((N i k)⁻¹ * e)
    have h0 : cls N' = 0 := (mem_nonZeroDivisors_iff.mp hX).1 _ (by
      rw [mul_cls, show piD X * N' = 0 by rw [← mul_assoc, hN, zero_mul],
        cls_eq_zero_iff]
      exact ⟨0, map_zero _⟩)
    have := key _ h0 i k
    rw [show N' i k = e by simp [N', ← mul_assoc, mul_inv_cancel₀ hik]] at this
    exact he this
  · by_contra hN0
    obtain ⟨i, k, hik⟩ : ∃ i k, N i k ≠ 0 := by
      by_contra h
      push Not at h
      exact hN0 (Matrix.ext h)
    set N' := Matrix.scalar (Fin 2) (e * (N i k)⁻¹) * N
    have h0 : cls N' = 0 := (mem_nonZeroDivisors_iff.mp hX).2 _ (by
      rw [cls_mul, show N' * piD X = 0 by rw [mul_assoc, hN, mul_zero],
        cls_eq_zero_iff]
      exact ⟨0, map_zero _⟩)
    have := key _ h0 i k
    rw [show N' i k = e by simp [N', mul_assoc, inv_mul_cancel₀ hik]] at this
    exact he this

/-- Regular matrices over `R_196` are invertible over `W`. -/
theorem isUnit_of_mem_nonZeroDivisors {X : Matrix (Fin 2) (Fin 2) (T prm)}
    (hX : X ∈ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (T prm))) : IsUnit (piW X) := by
  obtain ⟨u, hu⟩ := IsArtinianRing.isUnit_of_mem_nonZeroDivisors (piD_mem_nonZeroDivisors hX)
  have hc : cls (↑u⁻¹ : Matrix (Fin 2) (Fin 2) prm.D) = 0 :=
    (mem_nonZeroDivisors_iff.mp hX).1 _ (by
      rw [mul_cls, ← hu, u.mul_inv, cls_eq_zero_iff]
      exact ⟨1, map_one _⟩)
  obtain ⟨C, hC⟩ := (cls_eq_zero_iff _).mp hc
  have hinj : Function.Injective (prm.j.mapMatrix (m := Fin 2)) := fun A B h => by
    ext i k
    exact prm.injective (congrFun (congrFun h i) k)
  refine ⟨⟨piW X, C, hinj ?_, hinj ?_⟩, rfl⟩
  · rw [map_mul, hC, ← piD_eq, ← hu, u.mul_inv, map_one]
  · rw [map_mul, hC, ← piD_eq, ← hu, u.inv_mul, map_one]

end R_197

/-- **`SUB_9` (zero divisors) for `RING_000197`**: a matrix `X ∈ M₂(A8 ⋉ D/W)` is a zero divisor
iff its `A8`-part is not invertible as a matrix over `W = V ⊔ V` (independently of `D`). -/
theorem R_197_mem_zeroDivisors_iff (prm : R_196.Param.{u}) (X : R_197 prm) :
    X ∈ zeroDivisors (R_197 prm) ↔
      ¬ IsUnit ((X : Matrix (Fin 2) (Fin 2) (R_196.T prm)).map
        fun x => FreeField.R196.toW (TrivSqZeroExt.fst x)) := by
  change X ∉ nonZeroDivisors (Matrix (Fin 2) (Fin 2) (R_196.T prm)) ↔ _
  exact not_congr ⟨R_197.isUnit_of_mem_nonZeroDivisors, R_197.mem_nonZeroDivisors_of_isUnit⟩


end DartLean
