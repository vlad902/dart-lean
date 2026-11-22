module

public import DartLean.Slop.Triangular.TriangularHereditary
public import DartLean.Slop.Dimension.GlobalDimPID
public import DartLean.Slop.RingProperties.P_70.Meta
public import Mathlib.Algebra.Polynomial.Bivariate
public import DartLean.Slop.Rings.R_207.Def

@[expose] public section

namespace DartLean

/-! # A left hereditary ring whose centre is `ℚ[x, y]`

`MP_10` (centre) fails for `P_70` (hereditary) and `P_71` (semihereditary), with an elementary
witness in place of the Kronecker-function-ring engine of Bergman / Cohn.

Let `L₁ = ℚ(X)[Y]`, `L₂ = ℚ(Y)[X]` (both PIDs) sitting inside `F = ℚ(X, Y)` via `ι1`, `ι2`, and
let `T = [[L₁ × L₂, F²], [0, F]]`, with `L₁ × L₂` acting on `F²` componentwise through `ι1`, `ι2`
and `F` acting by right scalars.

* `T` is **right hereditary** by Chase's criterion (`Triangular.P_70_right_triangular`): the
  corner `L₁ × L₂` is hereditary (a finite product of PIDs), the corner `F` is a field, and `F²`
  is flat over `L₁ × L₂` (`flat`: every `ιᵢ` is injective into a field).  So `W = Tᵒᵖ` is **left**
  hereditary.
* A central element of `T` is `[[(l₁, l₂), 0], [0, f]]` with `ι1 l₁ = f = ι2 l₂`, so
  `Z(T) ≅ L₁ ∩ L₂ = ℚ(X)[Y] ∩ ℚ(Y)[X] = ℚ[X, Y]` (`centerEquiv`; the intersection is
  `exists_of_ι1_eq_ι2`, whose only content is that `c(X) ∣ G · d(Y)` forces `c(X) ∣ G`).
* `ℚ[X, Y] = R_207` is not semihereditary (`not_P_71_left_R_207`), a fortiori not hereditary.

The torsion-free triangular equalizer was dismissed in the `P_70` docstring because every
intersection of two *one-variable* normal subrings of `k(t)` computed was still nice; taking the
two PIDs in *different* variables of `k(X, Y)` makes the intersection two-dimensional. -/

namespace R_100151

open Polynomial

/-! ### The two PIDs `k(X)[Y]` and `k(Y)[X]` inside `k(X, Y)`, with `k = ℚ` -/

/-- `ℚ[X][Y]`: the inner variable is `X` (`C X`), the outer one is `Y` (`X`). -/
abbrev P : Type := Polynomial (Polynomial ℚ)
/-- `ℚ(t)`. -/
abbrev Kx : Type := FractionRing (Polynomial ℚ)
/-- `ℚ(t)[s]`, a PID. -/
abbrev L : Type := Polynomial Kx
/-- `ℚ(X, Y)`. -/
abbrev F : Type := FractionRing P

/-- `ℚ[X][Y] → ℚ(X)[Y]`. -/
noncomputable def j : P →+* L := mapRingHom (algebraMap (Polynomial ℚ) Kx)

theorem alg_injective : Function.Injective (algebraMap P F) := IsFractionRing.injective P F

/-- `t ↦ X`. -/
noncomputable def g1 : Polynomial ℚ →+* F := (algebraMap P F).comp C
/-- `t ↦ Y`. -/
noncomputable def g2 : Polynomial ℚ →+* F := (algebraMap P F).comp (mapRingHom C)

theorem g1_injective : Function.Injective g1 := alg_injective.comp (C_injective)
theorem g2_injective : Function.Injective g2 :=
  alg_injective.comp (map_injective C C_injective)

/-- `ℚ(X)[Y] ↪ ℚ(X, Y)`. -/
noncomputable def ι1 : L →+* F :=
  eval₂RingHom (IsFractionRing.lift g1_injective) (algebraMap P F X)
/-- `ℚ(Y)[X] ↪ ℚ(X, Y)` (coefficients `t ↦ Y`, variable `s ↦ X`). -/
noncomputable def ι2 : L →+* F :=
  eval₂RingHom (IsFractionRing.lift g2_injective) (algebraMap P F (C X))

/-- The swap `X ↔ Y` of `ℚ[X][Y]`. -/
noncomputable def sw : P →+* P := (Polynomial.Bivariate.swap (R := ℚ)).toRingEquiv.toRingHom

theorem sw_sw (G : P) : sw (sw G) = G := Polynomial.Bivariate.swap_swap_apply G

theorem ι1_j (G : P) : ι1 (j G) = algebraMap P F G := by
  have : ι1.comp j = algebraMap P F := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ι1, j, IsFractionRing.lift_algebraMap, g1]
    · simp [ι1, j]
  exact RingHom.congr_fun this G

theorem ι2_j (G : P) : ι2 (j G) = algebraMap P F (sw G) := by
  have : ι2.comp j = (algebraMap P F).comp sw := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ι2, j, IsFractionRing.lift_algebraMap, g2, sw, Polynomial.Bivariate.swap_C]
    · simp [ι2, j, sw, Polynomial.Bivariate.swap_Y]
  exact RingHom.congr_fun this G

theorem ι1_C (c : Polynomial ℚ) : ι1 (C (algebraMap _ Kx c)) = algebraMap P F (C c) := by
  simp [ι1, IsFractionRing.lift_algebraMap, g1]

theorem ι2_C (c : Polynomial ℚ) : ι2 (C (algebraMap _ Kx c)) = algebraMap P F (c.map C) := by
  simp [ι2, IsFractionRing.lift_algebraMap, g2]

/-- Clearing denominators in `ℚ(t)[s]`. -/
theorem exists_clear (l : L) :
    ∃ c : Polynomial ℚ, c ≠ 0 ∧ ∃ G : P, j G = C (algebraMap _ Kx c) * l := by
  obtain ⟨b, hb, h⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℚ)) l
  refine ⟨b, nonZeroDivisors.ne_zero hb,
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℚ)) l, ?_⟩
  rw [j, coe_mapRingHom, h, ← smul_eq_C_mul, algebraMap_smul]

theorem algebraMap_Kx_ne_zero {c : Polynomial ℚ} (hc : c ≠ 0) : algebraMap _ Kx c ≠ 0 :=
  fun h => hc (IsFractionRing.injective (Polynomial ℚ) Kx (by rw [h, map_zero]))

theorem ι1_injective : Function.Injective ι1 := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  obtain ⟨c, hc, G, hG⟩ := exists_clear l
  have h1 := congrArg ι1 hG
  rw [ι1_j, map_mul, hl, mul_zero, map_eq_zero_iff _ alg_injective] at h1
  rw [h1, map_zero, eq_comm, mul_eq_zero] at hG
  exact hG.resolve_left (by rw [C_eq_zero]; exact algebraMap_Kx_ne_zero hc)

theorem ι2_injective : Function.Injective ι2 := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  obtain ⟨c, hc, G, hG⟩ := exists_clear l
  have h1 := congrArg ι2 hG
  rw [ι2_j, map_mul, hl, mul_zero, map_eq_zero_iff _ alg_injective] at h1
  replace h1 : G = 0 := by rw [← sw_sw G, h1, map_zero]
  rw [h1, map_zero, eq_comm, mul_eq_zero] at hG
  exact hG.resolve_left (by rw [C_eq_zero]; exact algebraMap_Kx_ne_zero hc)

/-- **The coprimality step.**  If `c(X)` divides `G · d(Y)` with `d ≠ 0`, it divides `G`: modulo
`c`, `d(Y)` has a unit leading coefficient. -/
theorem C_dvd_of_C_dvd_mul_map {c d : Polynomial ℚ} (hd : d ≠ 0) {G : P}
    (h : C c ∣ G * d.map C) : C c ∣ G := by
  rw [C_dvd_iff_dvd_coeff] at h ⊢
  set I : Ideal (Polynomial ℚ) := Ideal.span {c}
  by_cases htop : I = ⊤
  · exact fun _ => (Ideal.span_singleton_eq_top.mp htop).dvd
  have : Nontrivial (Polynomial ℚ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr htop
  set π := Ideal.Quotient.mk I
  have hmap : (G * d.map C).map π = 0 := by
    ext i
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact h i
  rw [Polynomial.map_mul, Polynomial.map_map] at hmap
  have hinj : Function.Injective (π.comp C) := (π.comp C).injective
  have hunit : IsUnit (d.map (π.comp C)).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hinj]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hd)).map _
  rw [isUnit_leadingCoeff_mul_left_eq_zero_iff hunit] at hmap
  intro i
  have := congrArg (fun p => p.coeff i) hmap
  simp only [coeff_map, coeff_zero] at this
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  exact this

/-- **`ℚ(X)[Y] ∩ ℚ(Y)[X] = ℚ[X, Y]`** inside `ℚ(X, Y)`. -/
theorem exists_of_ι1_eq_ι2 {l1 l2 : L} (h : ι1 l1 = ι2 l2) :
    ∃ G : P, algebraMap P F G = ι1 l1 := by
  obtain ⟨c1, hc1, G1, hG1⟩ := exists_clear l1
  obtain ⟨c2, hc2, G2, hG2⟩ := exists_clear l2
  have e1 := congrArg ι1 hG1
  have e2 := congrArg ι2 hG2
  rw [ι1_j, map_mul, ι1_C] at e1
  rw [ι2_j, map_mul, ι2_C, ← h] at e2
  have key : G1 * c2.map C = C c1 * sw G2 := by
    apply alg_injective
    rw [map_mul, map_mul, e1, e2]
    ring
  obtain ⟨H, rfl⟩ := C_dvd_of_C_dvd_mul_map hc2 ⟨_, key⟩
  refine ⟨H, ?_⟩
  rw [map_mul] at e1
  have hne : algebraMap P F (C c1) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ alg_injective, C_eq_zero]; exact hc1
  exact mul_left_cancel₀ hne e1

/-! ### The triangular ring `[[L × L, F²], [0, F]]` -/

/-- The diagonal corner `A = L × L`, as `Fin 2 → L`. -/
abbrev A : Type := Fin 2 → L

/-- The two embeddings. -/
noncomputable def ιv : Fin 2 → (L →+* F) := ![ι1, ι2]

theorem ιv_zero : ιv 0 = ι1 := rfl
theorem ιv_one : ιv 1 = ι2 := rfl

theorem ιv_injective (i : Fin 2) : Function.Injective (ιv i) := by
  fin_cases i
  · exact ι1_injective
  · exact ι2_injective

/-- `A → F²`, componentwise through `ι1`, `ι2`. -/
noncomputable def ψ : A →+* (Fin 2 → F) :=
  RingHom.pi fun i => (ιv i).comp (Pi.evalRingHom (fun _ => L) i)

/-- The off-diagonal bimodule `F²`, `A` acting through `ψ`, `F` acting by right scalars. -/
def NN : Type := Fin 2 → F

noncomputable instance : AddCommGroup NN := inferInstanceAs (AddCommGroup (Fin 2 → F))
noncomputable instance : Module A NN := Module.compHom (Fin 2 → F) ψ
noncomputable instance : Module Fᵐᵒᵖ NN := inferInstanceAs (Module Fᵐᵒᵖ (Fin 2 → F))

theorem NN.ext {x y : NN} (h : ∀ i, x i = y i) : x = y := funext h

@[simp] theorem NN.add_apply (x y : NN) (i : Fin 2) : (x + y) i = x i + y i := rfl
@[simp] theorem NN.zero_apply (i : Fin 2) : (0 : NN) i = 0 := rfl
theorem NN.smul_apply (a : A) (x : NN) (i : Fin 2) : (a • x) i = ιv i (a i) * x i := rfl
theorem NN.op_smul_apply (f : Fᵐᵒᵖ) (x : NN) (i : Fin 2) : (f • x) i = x i * f.unop := rfl

instance : SMulCommClass A Fᵐᵒᵖ NN where
  smul_comm a f x := NN.ext fun i => by
    rw [NN.smul_apply, NN.op_smul_apply, NN.op_smul_apply, NN.smul_apply, mul_assoc]

/-- `ψ`-evaluation of `NN` at a coordinate. -/
def ev (i : Fin 2) : NN →+ F where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The corner `A` is hereditary (a finite product of PIDs). -/
theorem P_70_left_A : P_70.left A :=
  MP_5_P_70 (fun _ : Fin 2 => L) (fun _ => P_70_left_of_P_65_left ⟨inferInstance, inferInstance⟩)

theorem P_70_right_A : P_70.right A :=
  P_70.well_defined (RingEquiv.toOpposite A) P_70_left_A

/-- **`F²` is flat over `A`**, in the elementwise form `Triangular.IsLeftFlatOn`.  For a
linear functional `f` on an ideal `X` of the commutative ring `A`, `x₀ f(x) = x f(x₀)`; multiplying
the target relation by `ιᵢ(x₀ᵢ)` for any `x₀ ∈ X` with `x₀ᵢ ≠ 0` reduces it to the hypothesis, and
if no such `x₀` exists then `f(x)ᵢ = 0` throughout. -/
theorem flat : Triangular.IsLeftFlatOn A NN := by
  classical
  intro X f u hu
  -- the commutation identity
  have hcomm : ∀ x x₀ : X, (f x₀) * (x : Aᵐᵒᵖ) = (f x) * (x₀ : Aᵐᵒᵖ) := by
    intro x x₀
    have h1 : f ((x : Aᵐᵒᵖ) • x₀) = (x : Aᵐᵒᵖ) • f x₀ := f.map_smul _ _
    have h2 : f ((x₀ : Aᵐᵒᵖ) • x) = (x₀ : Aᵐᵒᵖ) • f x := f.map_smul _ _
    have h3 : (x : Aᵐᵒᵖ) • x₀ = (x₀ : Aᵐᵒᵖ) • x := Subtype.ext (by
      simp only [SetLike.val_smul, smul_eq_mul]; exact mul_comm _ _)
    rw [h3, h2, smul_eq_mul, smul_eq_mul] at h1
    rw [mul_comm, h1.symm, mul_comm]
  apply NN.ext
  intro i
  have hu' := congrArg (ev i) hu
  rw [map_finsuppSum] at hu'
  change ev i (u.sum fun x n => (f x).unop • n) = ev i 0
  rw [map_finsuppSum, map_zero]
  change (u.sum fun x n => ιv i (((x : Aᵐᵒᵖ).unop) i) * n i) = 0 at hu'
  change (u.sum fun x n => ιv i (((f x).unop) i) * n i) = 0
  by_cases hX : ∃ x₀ : X, ((x₀ : Aᵐᵒᵖ).unop) i ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hX
    have hne : ιv i (((x₀ : Aᵐᵒᵖ).unop) i) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (ιv_injective i)]; exact hx₀
    refine (mul_eq_zero.mp ?_).resolve_left hne
    rw [Finsupp.mul_sum]
    have : ∀ x : X, ∀ n : NN, ιv i (((x₀ : Aᵐᵒᵖ).unop) i) * (ιv i (((f x).unop) i) * n i)
        = ιv i (((f x₀).unop) i) * (ιv i (((x : Aᵐᵒᵖ).unop) i) * n i) := by
      intro x n
      have := congrArg (fun z : Aᵐᵒᵖ => ιv i (z.unop i)) (hcomm x x₀)
      simp only [MulOpposite.unop_mul, Pi.mul_apply, map_mul] at this
      rw [← mul_assoc, ← mul_assoc, mul_comm (ιv i _) (ιv i (((f x).unop) i)),
        mul_comm (ιv i (((f x₀).unop) i)), this, mul_comm (ιv i (((x₀ : Aᵐᵒᵖ).unop) i))]
    simp_rw [this]
    rw [← Finsupp.mul_sum, hu', mul_zero]
  · push Not at hX
    refine Finset.sum_eq_zero fun x _ => ?_
    have hfx : ((f x).unop) i = 0 := by
      have he : (MulOpposite.op (Pi.single i 1 : A)) • x = 0 := Subtype.ext (by
        refine MulOpposite.unop_injective (funext fun k => ?_)
        simp only [SetLike.val_smul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
          ZeroMemClass.coe_zero, MulOpposite.unop_zero, Pi.mul_apply, Pi.zero_apply]
        by_cases hk : k = i
        · subst hk; rw [hX x, zero_mul]
        · rw [Pi.single_eq_of_ne hk, mul_zero])
      have := congrArg (fun z : Aᵐᵒᵖ => z.unop i) (f.map_smul (MulOpposite.op (Pi.single i 1 : A)) x)
      simp only [he, map_zero, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
        MulOpposite.unop_zero, Pi.zero_apply, Pi.mul_apply, Pi.single_eq_same, mul_one] at this
      exact this.symm
    simp only [hfx, map_zero, zero_mul]

/-- The triangular ring `T = [[L × L, F²], [0, F]]`. -/
abbrev T : Type := Triangular A F NN

/-- **`T` is right hereditary** (Chase's criterion, `Triangular.P_70_right_triangular`). -/
theorem P_70_right_T : P_70.right T := Triangular.P_70_right_triangular P_70_right_A flat

/-! ### The centre of `T` is `ℚ[X, Y]` -/

/-- `ℚ[X, Y] → A`, `G ↦ (G, swap G)` read in `ℚ(X)[Y] × ℚ(Y)[X]`. -/
noncomputable def diagA : P →+* A := RingHom.pi ![j, j.comp sw]

theorem ιv_diagA (G : P) (i : Fin 2) : ιv i (diagA G i) = algebraMap P F G := by
  fin_cases i
  · simp [ιv, diagA, ι1_j]
  · simp [ιv, diagA, ι2_j, sw_sw]

/-- `ℚ[X, Y] → T`, `G ↦ [[(G, swap G), 0], [0, G]]`. -/
noncomputable def Ψ : P →+* T :=
  (TrivSqZeroExt.inlHom (A × F) (TriBimod A F NN)).comp (diagA.prod (algebraMap P F))

theorem Ψ_eq (G : P) : Ψ G = Triangular.mk (diagA G) (algebraMap P F G) (0 : NN) := by
  refine Triangular.ext ?_ ?_ <;> simp [Ψ]

theorem Ψ_mem_center (G : P) : Ψ G ∈ Subring.center T := by
  rw [Subring.mem_center_iff]
  intro t
  rw [← Triangular.mk_fst_snd t, Ψ_eq, Triangular.mk_mul_mk, Triangular.mk_mul_mk,
    Triangular.mk_eq_mk_iff]
  refine ⟨mul_comm _ _, mul_comm _ _, NN.ext fun i => ?_⟩
  rw [smul_zero, zero_add, smul_zero, add_zero, NN.op_smul_apply, NN.smul_apply,
    MulOpposite.unop_op, ιv_diagA, mul_comm]

/-- `ℚ[X, Y] → Z(T)`. -/
noncomputable def toCenter : P →+* Subring.center T := Ψ.codRestrict _ Ψ_mem_center

theorem toCenter_injective : Function.Injective toCenter := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  have h := congrArg (fun z : Subring.center T => ((z : T).fst.2)) hG
  simp only [toCenter, RingHom.codRestrict_apply, Ψ_eq, Triangular.fst_mk,
    ZeroMemClass.coe_zero, TrivSqZeroExt.fst_zero, Prod.snd_zero] at h
  exact alg_injective (by rw [h, map_zero])

theorem toCenter_surjective : Function.Surjective toCenter := by
  rintro ⟨w, hw⟩
  have hw' : w ∈ Set.center T := hw
  -- the diagonal acts on `F²` through `ι1`, `ι2` as the scalar `w₂₂`
  have hdiag : ∀ k : Fin 2, ιv k (w.fst.1 k) = w.fst.2 := by
    intro k
    have h := (Subring.mem_center_iff.mp hw)
      (Triangular.mk 0 0 (show NN from (Pi.single k (1 : F) : Fin 2 → F)))
    rw [← Triangular.mk_fst_snd w, Triangular.mk_mul_mk, Triangular.mk_mul_mk,
      Triangular.mk_eq_mk_iff] at h
    have h' := congrArg (fun x : NN => x k) h.2.2
    simp only [NN.add_apply, MulOpposite.op_zero, zero_smul, NN.zero_apply, add_zero,
      zero_add] at h'
    have h'' : (Pi.single k (1 : F) : Fin 2 → F) k * (MulOpposite.op w.fst.2).unop
        = ιv k (w.fst.1 k) * (Pi.single k (1 : F) : Fin 2 → F) k := h'
    simpa using h''.symm
  -- the off-diagonal entry vanishes (commute with `e = [[1, 0], [0, 0]]`)
  have hn : w.snd.val = 0 := by
    have h := (Subring.mem_center_iff.mp hw) Triangular.e
    rw [← Triangular.mk_fst_snd w, Triangular.e, Triangular.mk_mul_mk, Triangular.mk_mul_mk,
      Triangular.mk_eq_mk_iff] at h
    have h3 := h.2.2
    simp only [one_smul, smul_zero, add_zero, MulOpposite.op_zero, zero_smul] at h3
    exact h3
  obtain ⟨G, hG⟩ := exists_of_ι1_eq_ι2 (l1 := w.fst.1 0) (l2 := w.fst.1 1)
    (by have h0 := hdiag 0; have h1 := hdiag 1; rw [ιv_zero] at h0; rw [ιv_one] at h1
        rw [h0, h1])
  have hG' : algebraMap P F G = w.fst.2 := by
    rw [hG]; have h0 := hdiag 0; rwa [ιv_zero] at h0
  refine ⟨G, Subtype.ext ?_⟩
  simp only [toCenter, RingHom.codRestrict_apply]
  rw [Ψ_eq, ← Triangular.mk_fst_snd w, Triangular.mk_eq_mk_iff]
  refine ⟨funext fun k => ιv_injective k ?_, hG', hn.symm⟩
  rw [ιv_diagA, hG', hdiag]

/-- **`Z(T) ≅ ℚ[X, Y]`.** -/
noncomputable def centerEquiv : Subring.center T ≃+* P :=
  (RingEquiv.ofBijective toCenter ⟨toCenter_injective, toCenter_surjective⟩).symm

/-! ### Packaging -/

/-- The witness: `W = Tᵐᵒᵖ` is **left** hereditary. -/
abbrev W : Type := Tᵐᵒᵖ

theorem P_70_left_W : P_70.left W := P_70_right_T

theorem P_71_left_W : P_71.left W := fun I _ => P_70_left_W I

/-- `ℚ[X][Y] ≅ ℚ[x, y] = R_207`. -/
noncomputable def equivR207 : P ≃+* R_207 :=
  ((MvPolynomial.finSuccEquiv ℚ 1).trans (Polynomial.mapAlgEquiv
    ((MvPolynomial.finSuccEquiv ℚ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)))))).toRingEquiv.symm

/-- `Z(ULift W) ≅ ULift R_207`. -/
noncomputable def centerULiftEquiv.{u} : Subring.center (ULift.{u} W) ≃+* ULift.{u} R_207 :=
  (Subring.centerCongr ULift.ringEquiv).trans ((Subring.centerToMulOpposite (R := T)).symm.trans
    (centerEquiv.trans (equivR207.trans ULift.ringEquiv.symm)))

/-- **Generic `MP_10` refutation**: any property the left hereditary ring `W = [[ℚ(X)[Y] ×
ℚ(Y)[X], ℚ(X,Y)²], [0, ℚ(X,Y)]]ᵒᵖ` has and `ℚ[x, y]` lacks is not inherited by centres. -/
theorem not_MP_10_of.{u} {Q : RingProperty.{u}} (h1 : Q.left (ULift.{u} W))
    (h2 : ¬ Q.left (ULift.{u} R_207)) : ¬ MP_10.{u} Q := fun h =>
  h2 (Q.well_defined centerULiftEquiv (h h1))

end R_100151

end DartLean
