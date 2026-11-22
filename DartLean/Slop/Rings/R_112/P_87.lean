module

public import DartLean.Slop.Modules.CoherentFiniteExtension
public import DartLean.Slop.Rings.R_112.Op

@[expose] public section

/-! # `RING_000112` (`ℚ⟨a, b⟩/(a²)`) is left and right coherent (`PROP_000087`)

DaRT's recorded argument is Bergman's coproduct theorem.  Here a cheaper
route is used.  Let `F = ℚ⟨x, y⟩` and `θ : F → R_112`, `x ↦ b`, `y ↦ ab`.  Then `R_112` is a
free *left* `F`-module (through `θ`) with basis `{1, a}`: every `aa`-free word is uniquely a word
in `b, ab`, possibly followed by `a`.  Since `F` is a fir (Cohn), it is left coherent, and left
coherence descends along finite free extensions
(`CoherentFiniteExtension.P_87_left_of_basis`).

The basis is obtained without any word combinatorics, from the *right* action of `R_112` on
`F × F` that models `(f, g) ↔ θ f + θ g · a`:
`(f, g)·b = (f x + g y, 0)` and `(f, g)·a = (0, f)`; this action kills `a²` and commutes with
the left `F`-action.  The orbit map `y ↦ (1, 0)·y` is then an `F`-linear inverse of
`(f, g) ↦ θ f + θ g · a`.

The right side follows by word reversal `R_112.revEquiv`. -/

namespace DartLean

namespace R_112.Coh

open R_112

/-- The free algebra `F = ℚ⟨x, y⟩`. -/
abbrev F : Type := FreeAlgebra ℚ (Fin 2)

/-- The free `F`-module `F × F` of rank `2`. -/
abbrev M : Type := F × F

/-- The generator `x`. -/
noncomputable def X : F := FreeAlgebra.ι ℚ 0

/-- The generator `y`. -/
noncomputable def Y : F := FreeAlgebra.ι ℚ 1

/-- Right multiplication by `b`: `(f, g) ↦ (f x + g y, 0)`. -/
noncomputable def rhoB : Module.End ℚ M where
  toFun m := (m.1 * X + m.2 * Y, 0)
  map_add' m n := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, add_mul]; abel
    · simp
  map_smul' c m := by
    ext
    · simp [smul_add]
    · simp

/-- Right multiplication by `a`: `(f, g) ↦ (0, f)`. -/
noncomputable def rhoA : Module.End ℚ M where
  toFun m := (0, m.1)
  map_add' m n := by ext <;> simp
  map_smul' c m := by ext <;> simp

theorem rhoA_mul_rhoA : rhoA * rhoA = 0 := by
  ext m <;> simp [rhoA]

/-- The right action of the free algebra, as an algebra map to the opposite ring. -/
noncomputable def rhoFree : R_112Free →ₐ[ℚ] (Module.End ℚ M)ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ ![MulOpposite.op rhoA, MulOpposite.op rhoB]

@[simp] theorem rhoFree_A0 : rhoFree R_112.A0 = MulOpposite.op rhoA := by
  simp [rhoFree, R_112.A0, FreeAlgebra.lift_ι_apply]

@[simp] theorem rhoFree_B0 : rhoFree R_112.B0 = MulOpposite.op rhoB := by
  simp [rhoFree, R_112.B0, FreeAlgebra.lift_ι_apply]

/-- The right action of `R_112` on `F × F`. -/
noncomputable def rho : R_112 →ₐ[ℚ] (Module.End ℚ M)ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℚ ⟨rhoFree, by
    rintro _ _ ⟨⟩
    rw [map_mul, rhoFree_A0, ← MulOpposite.op_mul, rhoA_mul_rhoA, MulOpposite.op_zero,
      map_zero]⟩

@[simp] theorem rho_mk (x : R_112Free) : rho (mk x) = rhoFree x := by
  rw [rho, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `m · y`. -/
noncomputable def act (y : R_112) (m : M) : M := (rho y).unop m

theorem act_mul (x y : R_112) (m : M) : act (x * y) m = act y (act x m) := by
  simp [act, map_mul]

theorem act_add (x y : R_112) (m : M) : act (x + y) m = act x m + act y m := by
  simp [act, map_add]

theorem act_add_right (y : R_112) (m n : M) : act y (m + n) = act y m + act y n :=
  map_add _ m n

theorem act_algebraMap (c : ℚ) (m : M) : act (algebraMap ℚ R_112 c) m = c • m := by
  simp only [act, AlgHom.commutes]
  rfl

theorem act_a (m : M) : act a m = (0, m.1) := by
  simp [act, a, rhoA]

theorem act_b (m : M) : act b m = (m.1 * X + m.2 * Y, 0) := by
  simp [act, b, rhoB]

/-- The right action commutes with the left `F`-action. -/
theorem act_smul (y : R_112) (T : F) (m : M) : act y (T • m) = T • act y m := by
  obtain ⟨z, rfl⟩ := mk_surjective y
  induction z using FreeAlgebra.induction generalizing m with
  | grade0 r =>
      rw [AlgHom.commutes, act_algebraMap, act_algebraMap, smul_comm]
  | grade1 i =>
      fin_cases i
      · change act a _ = _ • act a _
        rw [act_a, act_a]
        ext <;> simp
      · change act b _ = _ • act b _
        rw [act_b, act_b]
        ext <;> simp [mul_add, mul_assoc]
  | mul p q hp hq => rw [map_mul, act_mul, act_mul, hp, hq]
  | add p q hp hq => rw [map_add, act_add, act_add, hp, hq, smul_add]

/-- `θ : F → R_112`, `x ↦ b`, `y ↦ ab`. -/
noncomputable def θ : F →ₐ[ℚ] R_112 := FreeAlgebra.lift ℚ ![b, a * b]

theorem θ_X : θ X = b := by simp [θ, X, FreeAlgebra.lift_ι_apply]

theorem θ_Y : θ Y = a * b := by simp [θ, Y, FreeAlgebra.lift_ι_apply]

/-- `(u, 0) · θ T = (u T, 0)`. -/
theorem act_θ (T u : F) : act (θ T) (u, 0) = (u * T, 0) := by
  induction T using FreeAlgebra.induction generalizing u with
  | grade0 r =>
      rw [AlgHom.commutes, act_algebraMap]
      ext <;> simp [Algebra.smul_def, Algebra.commutes]
  | grade1 i =>
      fin_cases i
      · change act (θ X) _ = _
        rw [θ_X, act_b]
        simp [X]
      · change act (θ Y) _ = _
        rw [θ_Y, act_mul, act_a, act_b]
        simp [Y]
  | mul p q hp hq => rw [map_mul, act_mul, hp, hq, mul_assoc]
  | add p q hp hq =>
      rw [map_add, act_add, hp, hq]
      ext <;> simp [mul_add]

/-- The candidate inverse `(f, g) ↦ θ f + θ g · a`. -/
noncomputable def Ψ (m : M) : R_112 := θ m.1 + θ m.2 * a

theorem Ψ_add (m n : M) : Ψ (m + n) = Ψ m + Ψ n := by
  simp only [Ψ, Prod.fst_add, Prod.snd_add, map_add, add_mul]; abel

theorem Ψ_act (y : R_112) (m : M) : Ψ (act y m) = Ψ m * y := by
  obtain ⟨z, rfl⟩ := mk_surjective y
  induction z using FreeAlgebra.induction generalizing m with
  | grade0 r =>
      rw [AlgHom.commutes, act_algebraMap]
      simp only [Ψ, Prod.smul_fst, Prod.smul_snd, map_smul]
      rw [smul_mul_assoc, ← smul_add, Algebra.smul_def, Algebra.commutes]
  | grade1 i =>
      fin_cases i
      · change Ψ (act a m) = Ψ m * a
        rw [act_a]
        simp [Ψ, add_mul, mul_assoc, a_mul_a]
      · change Ψ (act b m) = Ψ m * b
        rw [act_b]
        simp [Ψ, add_mul, mul_assoc, θ_X, θ_Y]
  | mul p q hp hq => rw [map_mul, act_mul, hq, hp, mul_assoc]
  | add p q hp hq => rw [map_add, act_add, Ψ_add, hp, hq, mul_add]

theorem Ψ_one_zero : Ψ ((1 : F), (0 : F)) = 1 := by simp [Ψ]

/-- `R_112` as a left `F`-module through `θ`. -/
@[reducible] noncomputable def modF : Module F R_112 := Module.compHom R_112 θ.toRingHom

attribute [local instance] modF

theorem smul_def (T : F) (r : R_112) : T • r = θ T * r := rfl

instance : IsScalarTower F R_112 R_112 :=
  ⟨fun T r r' => by simp only [smul_def, smul_eq_mul, mul_assoc]⟩

/-- `R_112 ≅ F × F` as left `F`-modules, `y ↦ (1, 0)·y`, inverse `(f, g) ↦ θ f + θ g · a`. -/
noncomputable def equivM : R_112 ≃ₗ[F] M where
  toFun y := act y (1, 0)
  map_add' x y := act_add x y _
  map_smul' T y := by
    simp only [smul_def, act_mul, RingHom.id_apply]
    rw [act_θ, one_mul, show ((T, 0) : M) = T • ((1 : F), (0 : F)) by ext <;> simp, act_smul]
  invFun := Ψ
  left_inv y := by
    simp only
    rw [Ψ_act, Ψ_one_zero, one_mul]
  right_inv m := by
    simp only [Ψ]
    rw [act_add, act_θ, act_mul, act_θ, act_a]
    ext <;> simp

/-- `{1, a}` is a basis of `R_112` as a left `F`-module. -/
noncomputable def basisF : Module.Basis (Fin 2) F R_112 :=
  Module.Basis.ofEquivFun (equivM.trans (LinearEquiv.finTwoArrow F F).symm)

/-- The free algebra `F = ℚ⟨x, y⟩` is left coherent (a fir). -/
theorem P_87_left_F : P_87.left F :=
  P_87.well_defined (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)).symm.toRingEquiv
    (FA.P_87_left (K := ℚ) (σ := Fin 2))

end R_112.Coh

attribute [local instance] R_112.Coh.modF in
/-- **`RING_000112` is left coherent** (`PROP_000087`): it is free of rank `2` as a left module
over the fir `ℚ⟨x, y⟩`. -/
@[dart_ring_property]
theorem P_87_left_R_112 : P_87.left R_112 :=
  CoherentFiniteExtension.P_87_left_of_basis R_112.Coh.basisF R_112.Coh.P_87_left_F

/-- **`RING_000112` is right coherent** (DaRT `has:3:87`), by word reversal. -/
@[dart_ring_property]
theorem P_87_right_R_112 : P_87.right R_112 :=
  P_87.well_defined R_112.revEquiv P_87_left_R_112

end DartLean
