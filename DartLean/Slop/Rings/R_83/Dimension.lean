module

public import DartLean.Slop.Rings.R_83.Def
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.EventuallyToeplitz.SterSCardinality
public import DartLean.Slop.EventuallyToeplitz.SterSElementary
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Rings.R_83.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_83.WeakGlobalDim
public import DartLean.Slop.RingTheorems.T_100058
public import DartLean.Slop.RingTheorems.T_481
public import DartLean.Slop.Rings.R_83.P_67
public import DartLean.Slop.Dimension.WeakGlobalDimPrincipalFlat

@[expose] public section

namespace DartLean

/-! ## `DIM_000002` (composition length): `R_83` has infinite length on both sides

`R_83 prm = ↥(SterS.sub C F)` for the corner ring `C = R_83.C (F_83 prm) (F'_83 prm)`.  The
diagonal elementary matrix units `elemAt n n ∈ SterS.sub C F` (`DartLean/Slop/EventuallyToeplitz/SterSElementary.lean`) form
an infinite family of pairwise orthogonal nonzero idempotents (`elemAt_mul`, `elemAt_ne_zero`),
which forces `R_83 prm` to be neither left- nor right-Noetherian
(`not_isNoetherianRing_of_orthogonalIdempotents`), and hence of infinite composition length on
both sides (`length_self_eq_top_of_not_isNoetherianRing`). -/

namespace R_83

variable {prm : R_83.Param.{u}}

/-- The diagonal family of elementary matrix units, as elements of `R_83 prm`. -/
noncomputable def eDiag (prm : R_83.Param.{u}) (n : ℕ) : R_83 prm :=
  ⟨SterS.elemAt n n, SterS.elemAt_mem_sub (F_83 prm) n n⟩

theorem eDiag_orthogonalIdempotents (prm : R_83.Param.{u}) :
    OrthogonalIdempotents (eDiag prm) where
  idem n := Subtype.ext (by
    change SterS.elemAt n n * SterS.elemAt n n = SterS.elemAt n n
    rw [SterS.elemAt_mul]
    simp)
  ortho {i j} hij := Subtype.ext (by
    change SterS.elemAt i i * SterS.elemAt j j = 0
    rw [SterS.elemAt_mul]
    simp [hij])

theorem eDiag_ne_zero (prm : R_83.Param.{u}) (n : ℕ) : eDiag prm n ≠ 0 := fun h =>
  SterS.elemAt_ne_zero n n (Subtype.ext_iff.mp h)

end R_83

theorem R_83_not_isNoetherianRing_left (prm : R_83.Param.{u}) : ¬ IsNoetherianRing (R_83 prm) :=
  not_isNoetherianRing_of_orthogonalIdempotents
    (R_83.eDiag_orthogonalIdempotents prm) (R_83.eDiag_ne_zero prm)

theorem R_83_not_isNoetherianRing_right (prm : R_83.Param.{u}) :
    ¬ IsNoetherianRing (R_83 prm)ᵐᵒᵖ :=
  not_isNoetherianRing_op_of_orthogonalIdempotents
    (R_83.eDiag_orthogonalIdempotents prm) (R_83.eDiag_ne_zero prm)

@[dart_ring_fact]
theorem R_83_length_eq (prm : R_83.Param.{u}) :
    Module.length (R_83 prm) (R_83 prm) = ⊤ :=
  length_self_eq_top_of_not_isNoetherianRing (R_83_not_isNoetherianRing_left prm)

@[dart_ring_fact]
theorem R_83_length_op_eq (prm : R_83.Param.{u}) :
    Module.length (R_83 prm)ᵐᵒᵖ (R_83 prm)ᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_isNoetherianRing (R_83_not_isNoetherianRing_right prm)

/-! ## `DIM_000003` (cardinality): `#R_83 = #F ^ ℵ₀` -/

namespace R_83

open Cardinal SterS

variable {A : Type u} [Ring A] {F : Type u} [CommRing F] [Algebra F A]

/-- The matrix whose first row is `v` and whose other rows vanish. -/
noncomputable def rowMat (v : ℕ → A) : E A where
  toFun w := Finsupp.single 0 (w.sum fun j c => v j * c)
  map_add' w w' := by
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add]),
      Finsupp.single_add]
  map_smul' r w := by
    simp only [RingHom.id_apply]
    rw [Finsupp.smul_single, MulOpposite.smul_eq_mul_unop,
      Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum_mul]
    simp only [MulOpposite.smul_eq_mul_unop, mul_assoc]

theorem rowMat_e (v : ℕ → A) (j : ℕ) : rowMat v (e j) = Finsupp.single 0 (v j) := by
  simp [rowMat, e]

theorem rowMat_mem (v : ℕ → A) : rowMat v ∈ sub A F := by
  have hrv : RowsVanish 1 (rowMat v) := fun w i hi => by
    simp [rowMat, show i ≠ 0 by omega]
  exact ⟨isToeplitzTail_of_rowsVanish hrv, ⟨1, fun i j hi => by
    rw [hrv.entry hi j]; exact zero_mem _⟩⟩

/-- **`#S(A, F) = #A ^ ℵ₀`** for a nontrivial `A`: a column-finite matrix is a sequence of
finitely supported columns, and the matrices with a single arbitrary first row lie in `S(A, F)`. -/
theorem mk_sub [Nontrivial A] : #(sub A F) = #A ^ ℵ₀ := by
  refine le_antisymm ?_ ?_
  · exact (mk_subtype_le _).trans card_E_le
  · rw [← CardFam.mk_nat_arrow]
    refine mk_le_of_injective (f := fun v : ℕ → A => (⟨rowMat v, rowMat_mem v⟩ : sub A F))
      fun v w h => funext fun j => ?_
    have := congrArg (fun f : sub A F => (f.val (e j)) 0) h
    simpa [rowMat_e] using this

end R_83

namespace R_83

open Cardinal R_83

variable (F F' : Type u) [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-- `#End_F(F'^(ℕ)) ≤ #F ^ ℵ₀`: an `F`-linear map is determined by its values on the countable
`F`-basis `{eⱼ · bᵢ}`. -/
theorem mk_S_le : #(S F F') ≤ #F ^ ℵ₀ := by
  let bF := Module.finBasis F F'
  let b := Finsupp.basis (fun _ : ℕ => bF)
  have hinj : Function.Injective (fun φ : S F F' => fun i => φ (b i)) := fun φ ψ h =>
    b.ext fun i => congrFun h i
  refine (mk_le_of_injective hinj).trans ?_
  have hF' : #F' ≤ max ℵ₀ #F := by
    rw [bF.equivFun.toEquiv.cardinal_eq, mk_arrow, mk_fin, lift_uzero, lift_natCast]
    exact power_nat_le_max.trans (max_comm _ _).le
  have : Countable (Σ _ : ℕ, Fin (Module.finrank F F')) := inferInstance
  rw [mk_arrow, lift_uzero]
  refine (power_le_power_left (mk_ne_zero_iff.mpr inferInstance) (lift_le_aleph0.mpr
    (mk_le_aleph0_iff.mpr inferInstance))).trans ?_
  refine (power_le_power_right (CardFam.mk_finsupp_countable_le ℕ F')).trans ?_
  refine (power_le_power_right (max_le (le_max_left _ _) hF')).trans ?_
  exact (CardFam.max_aleph0_power_aleph0 (two_le_iff.mpr ⟨0, 1, zero_ne_one⟩)).le

end R_83

/-- **`RING_000083` has cardinality `#F ^ ℵ₀`** (`DIM_000003`).  `R_83 = S(C, F)`, and
`#S(A, F) = #A ^ ℵ₀` (`R_83.mk_sub`); the corner ring `C` contains `F` and sits inside
`End_F(F'^(ℕ))`, of cardinality at most `#F ^ ℵ₀` (`F'/F` finite). -/
@[dart_ring_fact]
theorem R_83_card_eq (prm : R_83.Param.{u}) :
    Cardinal.mk (R_83 prm) = Cardinal.mk prm.F ^ Cardinal.aleph0 := by
  change Cardinal.mk ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)) = _
  rw [R_83.mk_sub]
  have hC : Cardinal.mk (R_83.C (F_83 prm) (F'_83 prm)) ≤ Cardinal.mk prm.F ^ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective (f := fun x : R_83.C (F_83 prm) (F'_83 prm) => x.val.val)
      fun x y h => Subtype.ext (Subtype.ext h)).trans (R_83.mk_S_le _ _)
  refine le_antisymm ?_ ?_
  · refine (Cardinal.power_le_power_right hC).trans ?_
    rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  · exact Cardinal.power_le_power_right
      (Cardinal.mk_le_of_injective (R_83.cC (F_83 prm) (F'_83 prm)).injective)

/-- **`DIM_000001` for `RING_000083`: `2`.**  The primes are `0 ⊊ P₁ ⊊ ker ψ` (`R_83`). -/
@[dart_ring_fact]
theorem R_83_krullDim_eq (prm : R_83.Param.{u}) :
    ringClassicalKrullDim (R_83 prm) = 2 :=
  R_83.ringClassicalKrullDim_eq_two (F := F_83 prm) (F' := F'_83 prm)

section
/-- **`DIM_000005` for `RING_000083`: weak global dimension `1`.** -/
@[dart_ring_fact]
theorem R_83_weakGlobalDim_eq (prm : R_83.Param.{u}) : weakGlobalDim (R_83 prm) = 1 := by
  have : IsBezout (R_83 prm) := P_67_left_R_83 prm
  refine weakGlobalDim_eq_one _
    (WeakGlobalDimPrincipalFlat.weakGlobalDim_le_one_of_isBezout_of_pf fun x a h =>
      R_83.pf (F := F_83 prm) (F' := F'_83 prm) x a h) fun h0 => ?_
  exact not_P_16_R_83 prm (T_100058 (T_481.mpr h0))
end

end DartLean
