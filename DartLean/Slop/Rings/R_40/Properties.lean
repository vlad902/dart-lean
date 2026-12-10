module

public import DartLean.Slop.Rings.R_40.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.Rings.R_40.Subsets

@[expose] public section

namespace DartLean

/-- `PROP_000149` for `RING_000040`: `M₂(R_54)` is countable, since `R_54` is. -/
@[dart_ring_property]
theorem P_149_R_40 : P_149 R_40 := by
  dsimp [P_149]
  have hinj : Function.Injective (fun x : R_54 ↦ ((x.fst, x.snd) : R_69 × Zpinf)) :=
    fun x y h ↦ TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : Countable R_54 := hinj.countable
  change Countable (Matrix (Fin 2) (Fin 2) R_54)
  exact inferInstanceAs (Countable (Fin 2 → Fin 2 → R_54))

/-- `PROP_000023` for `RING_000040`: `M₂(R_54)` is not local, since the complementary idempotents
`e₁₁`, `e₂₂` are non-units summing to `1`. -/
@[dart_ring_property]
theorem not_P_23_R_40 : ¬ P_23 R_40 := by
  intro h
  have h : IsLocalRing (Matrix (Fin 2) (Fin 2) R_54) := h
  have key : ∀ e : Matrix (Fin 2) (Fin 2) R_54, e * e = e → e ≠ 1 → ¬ IsUnit e := by
    intro e he hne hu
    exact hne (hu.mul_left_cancel (a := e) (by rw [mul_one]; exact he))
  have hsum : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_54) + !![0, 0; 0, 1] = 1 := by
    rw [Matrix.one_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h1 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_54) ≠ 1 := fun h' => by
    have := congrFun (congrFun h' 1) 1; simp at this
  have h2 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R_54) ≠ 1 := fun h' => by
    have := congrFun (congrFun h' 0) 0; simp at this
  have i1 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R_54) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have i2 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R_54) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
    rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rcases h.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · exact key _ i1 h1 hu
  · exact key _ i2 h2 hu

/-- The determinant of the image of `2 ∈ M₂(R_54)` in `M₂(ℤ_(2))` is `4`. -/
theorem R_40.det_two :
    (R_54toR_69.mapMatrix (2 : Matrix (Fin 2) (Fin 2) R_54)).det = 2 * 2 := by
  rw [map_ofNat, ← Matrix.diagonal_ofNat, Matrix.det_diagonal, Fin.prod_univ_two]

/-- `PROP_000022` ("`J` is nil") fails for `RING_000040`: the scalar `2` lies in
`J(M₂(R_54)) = M₂(J(R_54))` but is not nilpotent (its determinant in `ℤ_(2)` is `4`). -/
@[dart_ring_property]
theorem not_P_22_R_40 : ¬ P_22 R_40 := by
  intro h
  have hJ : (2 : R_40) ∈ Ring.jacobson R_40 := by
    rw [R_40_mem_jacobson_iff]
    intro i j
    change (2 : R_69) ∣ TrivSqZeroExt.fst ((2 : Matrix (Fin 2) (Fin 2) R_54) i j)
    rw [Matrix.ofNat_apply]
    split_ifs
    · exact dvd_of_eq ((TrivSqZeroExt.fst_natCast (R := R_69) (M := Zpinf) 2).trans
        Nat.cast_ofNat).symm
    · simp
  obtain ⟨n, hn⟩ := h 2 hJ
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R_54 => (R_54toR_69.mapMatrix M).det) hn
  simp only [map_pow, Matrix.det_pow, map_zero, Matrix.det_zero]
    at h0
  change (R_54toR_69.mapMatrix (2 : Matrix (Fin 2) (Fin 2) R_54)).det ^ n = 0 at h0
  rw [R_40.det_two] at h0
  exact R_54.irreducible_two.ne_zero (mul_self_eq_zero.mp (pow_eq_zero_iff'.mp h0).1)

/-- `PROP_000046` (π-regular) fails for `RING_000040`: if `2ⁿ x 2ⁿ = 2ⁿ` in `M₂(R_54)`, taking
determinants in `ℤ_(2)` gives `4ⁿ · d · 4ⁿ = 4ⁿ`, so `4ⁿ d = 1` and `2` would be a unit of
`ℤ_(2)`. -/
@[dart_ring_property]
theorem not_P_46_R_40 : ¬ P_46 R_40 := by
  intro h
  obtain ⟨x, n, hn, hx⟩ := h 2
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R_54 => (R_54toR_69.mapMatrix M).det) hx
  simp only [map_mul, map_pow, Matrix.det_mul, Matrix.det_pow] at h0
  change (R_54toR_69.mapMatrix (2 : Matrix (Fin 2) (Fin 2) R_54)).det ^ n * _ *
    (R_54toR_69.mapMatrix (2 : Matrix (Fin 2) (Fin 2) R_54)).det ^ n =
    (R_54toR_69.mapMatrix (2 : Matrix (Fin 2) (Fin 2) R_54)).det ^ n at h0
  rw [R_40.det_two] at h0
  have hne : ((2 : R_69) * 2) ^ n ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero R_54.irreducible_two.ne_zero R_54.irreducible_two.ne_zero)
  have h1 := mul_right_cancel₀ hne (h0.trans (one_mul _).symm)
  have hu : IsUnit ((2 : R_69) * 2) := (isUnit_pow_iff hn.ne').mp (IsUnit.of_mul_eq_one _ h1)
  exact R_54.irreducible_two.not_isUnit (isUnit_of_mul_isUnit_left hu)

end DartLean
