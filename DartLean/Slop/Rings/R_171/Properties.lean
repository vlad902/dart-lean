module

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Rings.R_171.Def
public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_171.Coproduct
public import DartLean.Slop.Radicals.CornerPrimitive
public import DartLean.Slop.FreeAlgebra.FreeAlgebraSamuelPrimitive
public import DartLean.Slop.Rings.R_171.CornerFree

@[expose] public section

/-! # `R_171`: ring-property facts

Proofs of `P_m` facts about `R_171` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `RING_000171` is not fully semiprime (`PROP_000016`)

`φ : R_171 → M₂(R_171)` with `xᵢ ↦ diag(xᵢ, xᵢ)`, `yᵢ ↦ diag(yᵢ, yᵢ)` and
`e ↦ G = [[1, 0], [y₀, 0]]` respects the relations (`G² = G`), and its image is lower
triangular.  For lower-triangular `M`, `G M (1 - G) = 0`.  So with `a = (1 - e) x₀ e`, every
`a r a` maps to `(1-G)X G·φ(r)·(1-G) X G = 0`, i.e. lies in the proper ideal `ker φ`, while
`φ(a)` has `(1,0)` entry `x₀y₀ - 1 ≠ 0`.  Hence `R_171 / ker φ` is not semiprime.

(Any proper ideal containing all `a r a` but not `a` would do in place of `ker φ`.) -/

namespace R_171

variable (prm : R_171.Param.{u})

/-- The image of `e`: `G = [[1, 0], [y₀, 0]]`. -/
noncomputable def triG : Matrix (Fin 2) (Fin 2) (R_171 prm) := !![1, 0; R_171.y prm 0, 0]

/-- The images of the generators in `M₂(R_171)`. -/
noncomputable def triGen : Gen → Matrix (Fin 2) (Fin 2) (R_171 prm)
  | .e => triG prm
  | .x i => Matrix.diagonal fun _ => R_171.x prm i
  | .y i => Matrix.diagonal fun _ => R_171.y prm i

/-- The map on the free algebra. -/
noncomputable def triFree : Free prm →ₐ[K prm] Matrix (Fin 2) (Fin 2) (R_171 prm) :=
  FreeAlgebra.lift (K prm) (triGen prm)

@[simp] theorem triFree_g (t : Gen) : triFree prm (g prm t) = triGen prm t := by
  simp [triFree, g, FreeAlgebra.lift_ι_apply]

theorem triG_mul_triG : triG prm * triG prm = triG prm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [triG, Matrix.mul_apply, Fin.sum_univ_two]

theorem triFree_rel : ∀ ⦃a b : Free prm⦄, Rel prm a b → triFree prm a = triFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq => rw [map_mul, triFree_g]; exact triG_mul_triG prm
  | y_x_same i =>
      rw [map_mul, triFree_g, triFree_g, map_one]
      simp only [triGen, Matrix.diagonal_mul_diagonal, R_171.y_mul_x, ↓reduceIte]
      exact Matrix.diagonal_one
  | y_x_diff i j hij =>
      rw [map_mul, triFree_g, triFree_g, map_zero]
      simp only [triGen, Matrix.diagonal_mul_diagonal, R_171.y_mul_x, hij, ↓reduceIte]
      exact Matrix.diagonal_zero
  | x_y_sum =>
      rw [map_add, map_mul, map_mul, triFree_g, triFree_g, triFree_g, triFree_g, map_one]
      simp only [triGen, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, R_171.x_mul_y_add]
      exact Matrix.diagonal_one

theorem triFree_upper (X : Free prm) : triFree prm X 0 1 = 0 := by
  induction X using FreeAlgebra.induction with
  | grade0 r =>
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      simp
  | grade1 t =>
      cases t <;> simp [triGen, triG]
  | add X Y hX hY => rw [map_add, Matrix.add_apply, hX, hY, add_zero]
  | mul X Y hX hY =>
      rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hX, hY, mul_zero, zero_mul, add_zero]

end R_171

namespace R_171

variable (prm : R_171.Param.{u})

/-- `φ : R_171 → M₂(R_171)`, lower triangular. -/
noncomputable def tri : R_171 prm →ₐ[R_171.K prm] Matrix (Fin 2) (Fin 2) (R_171 prm) :=
  RingQuot.liftAlgHom (R_171.K prm) ⟨R_171.triFree prm, R_171.triFree_rel prm⟩

theorem tri_mk (a : R_171.Free prm) : tri prm (mk prm a) = R_171.triFree prm a := by
  rw [tri, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem tri_upper (r : R_171 prm) : tri prm r 0 1 = 0 := by
  obtain ⟨a, rfl⟩ := mk_surjective prm r
  rw [tri_mk]; exact R_171.triFree_upper prm a

theorem tri_e : tri prm (e prm) = R_171.triG prm := by
  rw [e, tri_mk, R_171.triFree_g]; rfl

theorem tri_x (i : Fin 2) : tri prm (x prm i) = Matrix.diagonal fun _ => x prm i := by
  rw [x, tri_mk, R_171.triFree_g]; rfl

theorem triG_mul_mul_one_sub (M : Matrix (Fin 2) (Fin 2) (R_171 prm)) (hM : M 0 1 = 0) :
    R_171.triG prm * M * (1 - R_171.triG prm) = 0 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (R_171 prm)) - R_171.triG prm = !![0, 0; -y prm 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R_171.triG]
  rw [h1, Matrix.eta_fin_two M, hM, R_171.triG]
  simp only [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `x₀ y₀ ≠ 1`. -/
theorem x_mul_y_ne_one : x prm 0 * y prm 0 ≠ 1 := by
  intro h1
  have h2 : R_171.rx prm 0 * R_171.ry prm 0 = 1 := by
    simpa using congrArg (R_171.rep prm) h1
  let w : R_171.V prm := Finsupp.single 0 1
  have hw : w ≠ 0 := by simp [w]
  have h3 := congrArg (fun f => f ((R_171.vsplit prm).symm (0, w))) h2
  simp [R_171.rx, R_171.ry, R_171.inc, R_171.prj, mul_apply_eq_comp] at h3
  exact hw h3.symm

/-- The `(1,0)` entry of `φ((1 - e) x₀ e)` is `x₀y₀ - 1`. -/
theorem tri_a_entry : tri prm ((1 - e prm) * x prm 0 * e prm) 1 0 = x prm 0 * y prm 0 - 1 := by
  rw [map_mul, map_mul, map_sub, map_one, tri_e, tri_x]
  simp [R_171.triG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, y_mul_x]
  abel

end R_171

/-- **`PROP_000016` (fully semiprime) fails for `RING_000171`.** -/
@[dart_ring_property]
theorem not_P_16_R_171 (prm : R_171.Param.{u}) : ¬ P_16 (R_171 prm) := by
  intro h
  set I := TwoSidedIdeal.ker (R_171.tri prm)
  have hI : I ≠ ⊤ := by
    intro hc
    have h1 : (1 : R_171 prm) ∈ I := hc ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, map_one] at h1
    have := congrFun (congrFun h1 0) 0
    simp at this
  have hsp := (semiprime_quotient_iff I).mp (h I hI)
  set a := (1 - R_171.e prm) * R_171.x prm 0 * R_171.e prm
  have ha : a ∈ I := hsp a fun r => by
    rw [TwoSidedIdeal.mem_ker]
    have e1 : R_171.tri prm (a * r * a)
        = (1 - R_171.triG prm) * R_171.tri prm (R_171.x prm 0) *
          (R_171.triG prm * R_171.tri prm r * (1 - R_171.triG prm)) *
          R_171.tri prm (R_171.x prm 0) * R_171.triG prm := by
      simp only [a, map_mul, map_sub, map_one, R_171.tri_e, mul_assoc]
    rw [e1, R_171.triG_mul_mul_one_sub prm _ (R_171.tri_upper prm r)]
    simp
  rw [TwoSidedIdeal.mem_ker] at ha
  have := R_171.tri_a_entry prm
  rw [ha] at this
  exact R_171.x_mul_y_ne_one prm (sub_eq_zero.mp (by simpa using this.symm))

end

section

universe u

/-- `PROP_000041` fails for `RING_000171`: `y₀ x₀ = 1` but `x₀ y₀ ≠ 1`.  Under the
representation on `k^{(ℕ)}`, `x₀ y₀` is the projection onto the first summand of `V ≅ V × V`,
which kills `vsplit⁻¹ (0, w)`. -/
@[dart_ring_property]
theorem not_P_41_R_171 (prm : R_171.Param.{u}) : ¬ P_41 (R_171 prm) := by
  intro h
  have hdf : IsDedekindFiniteMonoid (R_171 prm) := h
  have h1 : R_171.x prm 0 * R_171.y prm 0 = 1 :=
    hdf.mul_eq_one_symm (by simpa using R_171.y_mul_x prm 0 0)
  have h2 : R_171.rx prm 0 * R_171.ry prm 0 = 1 := by
    simpa using congrArg (R_171.rep prm) h1
  let w : R_171.V prm := Finsupp.single 0 1
  have hw : w ≠ 0 := by simp [w]
  have h3 := congrArg (fun f => f ((R_171.vsplit prm).symm (0, w))) h2
  simp [R_171.rx, R_171.ry, R_171.inc, R_171.prj, mul_apply_eq_comp] at h3
  exact hw h3.symm

end

section

/-! ### `RING_000171` has no invariant basis number

DaRT records `PROP_000044` (IBN) as `has_on_left = false`, `origin_left = "input"`, with reason
*"By construction `R ≅ R × R` as right `R` modules"* (the right cell is derived from the left by
symmetry — `P_44` is a `SymmetricRingProperty`).

That is exactly Bergman's presentation (`DartLean/Slop/Rings/R_171/Def.lean`): the defining
relations `yᵢxⱼ = δᵢⱼ` and `x₀y₀ + x₁y₁ = 1` are the hypotheses of
`not_invariantBasisNumber_of_split` (`DartLean/Slop/Regular/OreIBN.lean`) with `aᵢ = xᵢ`, `bᵢ = yᵢ`, so
`R_171 ≅ R_171²` and `1 ≠ 2`.  No part of Bergman's hard half (that the projective monoid is
*exactly* `⟨I, p, q ∣ p + q = I, I = I + I⟩`) is needed for this cell. -/

/-- `PROP_000044` for `RING_000171`: Bergman's ring **lacks** invariant basis number —
`R_171 ≅ R_171 × R_171` as modules over itself, by construction. -/
@[dart_ring_property]
theorem not_P_44_R_171 (prm : R_171.Param.{u}) : ¬ P_44 (R_171 prm) :=
  not_invariantBasisNumber_of_split (a₁ := R_171.x prm 0) (a₂ := R_171.x prm 1)
    (b₁ := R_171.y prm 0) (b₂ := R_171.y prm 1)
    (by simpa using R_171.y_mul_x prm 0 0) (by simpa using R_171.y_mul_x prm 0 1)
    (by simpa using R_171.y_mul_x prm 1 0) (by simpa using R_171.y_mul_x prm 1 1)
    (R_171.x_mul_y_add prm)

end

section

namespace R_171

universe u

/-- The relabelling of the generators used by the involution of `RING_000171`: `e ↦ e`,
`xᵢ ↔ yᵢ`. -/
def swap : Gen → Gen
  | .e => .e
  | .x i => .y i
  | .y i => .x i

theorem swap_involutive : Function.Involutive swap := by
  intro t
  cases t <;> rfl

theorem revHom_g (prm : R_171.Param.{u}) (t : Gen) :
    FreeAlgebraStar.revHom (Rel prm) swap (g prm t) = MulOpposite.op (R_171.mk prm (g prm (swap t))) := by
  rw [g, FreeAlgebraStar.revHom_ι]
  rfl

end R_171

/-- `PROP_000163` (involutive) for `RING_000171`: the anti-automorphism `e ↦ e`, `xᵢ ↔ yᵢ`
(word reversal composed with the swap) preserves the defining relations and squares to the
identity on generators. -/
@[dart_ring_property]
theorem P_163_R_171 (prm : R_171.Param.{u}) : P_163 (R_171 prm) := by
  refine ⟨FreeAlgebraStar.starRing (R_171.Rel prm) R_171.swap ?_ R_171.swap_involutive⟩
  rintro _ _ (_ | i | ⟨i, j, h⟩ | _)
  · simp only [map_mul, R_171.revHom_g, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (R_171.e_mul_e prm)
  · simp only [map_mul, map_one, R_171.revHom_g, ← MulOpposite.op_mul]
    have := R_171.y_mul_x prm i i
    simp only [ite_true] at this
    exact congrArg MulOpposite.op this
  · simp only [map_mul, map_zero, R_171.revHom_g, ← MulOpposite.op_mul]
    have := R_171.y_mul_x prm j i
    have h' : (if j = i then (1 : R_171 prm) else 0) = 0 := by simp [Ne.symm h]
    rw [h'] at this
    exact congrArg MulOpposite.op this
  · simp only [map_add, map_mul, map_one, R_171.revHom_g, ← MulOpposite.op_mul, ← MulOpposite.op_add]
    exact congrArg MulOpposite.op (R_171.x_mul_y_add prm)

end

section

universe u

/-! ### `RING_000171` is left and right Bézout (`PROP_000067`)

`R_171 ≅ R_171²` as left modules (`R_171.linearEquivSquare`), so `R_171` maps onto `R_171ⁿ` for
every `n`; hence every finitely generated left module is cyclic, and in particular every
finitely generated left ideal is principal.  (Only the isomorphism
`R ≅ R²` is needed.)  The right side follows from the
involution `P_163_R_171`.
-/

namespace R_171

variable (prm : R_171.Param.{u})

/-- `R_171` maps onto `R_171ⁿ`. -/
theorem exists_surj_pow : ∀ n : ℕ, ∃ g : R_171 prm →ₗ[R_171 prm] (Fin n → R_171 prm),
    Function.Surjective g
  | 0 => ⟨0, fun v => ⟨0, Subsingleton.elim _ _⟩⟩
  | n + 1 => by
      obtain ⟨g, hg⟩ := exists_surj_pow n
      let e := (linearEquivSquare prm).symm
      let h : R_171 prm →ₗ[R_171 prm] (Fin (n + 1) → R_171 prm) :=
        LinearMap.pi fun i => Fin.cases (motive := fun _ => R_171 prm →ₗ[R_171 prm] R_171 prm)
          ((LinearMap.proj 0) ∘ₗ e.toLinearMap)
          (fun j => (LinearMap.proj j) ∘ₗ g ∘ₗ (LinearMap.proj 1) ∘ₗ e.toLinearMap) i
      refine ⟨h, fun v => ?_⟩
      obtain ⟨w, hw⟩ := hg (Fin.tail v)
      refine ⟨linearEquivSquare prm ![v 0, w], funext fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h, e]
      · simp [h, e, hw, Fin.tail]

/-- Every finitely generated left module over `R_171` is cyclic. -/
theorem exists_surj_of_fg {M : Type*} [AddCommGroup M] [Module (R_171 prm) M]
    [Module.Finite (R_171 prm) M] : ∃ f : R_171 prm →ₗ[R_171 prm] M, Function.Surjective f := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (R_171 prm) M
  obtain ⟨g, hg⟩ := exists_surj_pow prm n
  exact ⟨f ∘ₗ g, hf.comp hg⟩

end R_171

/-- `RING_000171` is left Bézout. -/
@[dart_ring_property]
theorem P_67_left_R_171 (prm : R_171.Param.{u}) : P_67.left (R_171 prm) := by
  refine ⟨fun I hI => ?_⟩
  have : Module.Finite (R_171 prm) I := Module.Finite.iff_fg.2 hI
  obtain ⟨f, hf⟩ := R_171.exists_surj_of_fg prm (M := I)
  refine ⟨⟨(f 1 : R_171 prm), ?_⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := hf ⟨x, hx⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    have h1 : f r = r • f 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have := congrArg Subtype.val (h1.symm.trans hr)
    simpa using this
  · intro hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact I.smul_mem r (f 1).property

/-- `RING_000171` is right Bézout. -/
@[dart_ring_property]
theorem P_67_right_R_171 (prm : R_171.Param.{u}) : P_67.right (R_171 prm) := by
  obtain ⟨_⟩ := P_163_R_171 prm
  exact P_67.well_defined (starRingEquiv (R := R_171 prm)) (P_67_left_R_171 prm)

end

section

universe u

/-! ### `RING_000171` is left and right hereditary (`PROP_000070`)

G. M. Bergman, *Coproducts and some universal ring constructions*, Trans. Amer. Math. Soc. **200**
(1974) 33–88, Thm. 6.2 (recipe rings are hereditary).  Here: `R_171` is the coproduct over
`R₀ = k²` of the semisimple algebras `M₃(k) × M₃(k)` and `M₂(k)`
(`DartLean/Slop/Rings/R_171/Coproduct.lean`), and every left ideal of such a coproduct is a
direct summand of a free module (Bergman, *Modules over coproducts of rings*, Trans. Amer. Math.
Soc. **200** (1974) 1–32, Props. 4.1, 7.1, 8.2 with §9; `DartLean/Slop/FreeAlgebra/BergmanSubmodules.lean`).
The right side follows from the involution `e ↦ e`, `xᵢ ↔ yᵢ` (`P_163_R_171`).
-/

/-- `RING_000171` is left hereditary. -/
@[dart_ring_property]
theorem P_70_left_R_171 (prm : R_171.Param.{u}) : P_70.left (R_171 prm) :=
  fun I => R_171.Cop.projective_ideal prm I

/-- `RING_000171` is right hereditary. -/
@[dart_ring_property]
theorem P_70_right_R_171 (prm : R_171.Param.{u}) : P_70.right (R_171 prm) := by
  obtain ⟨_⟩ := P_163_R_171 prm
  exact P_70.well_defined (starRingEquiv (R := R_171 prm)) (P_70_left_R_171 prm)

end

section

universe u

/-! ### `RING_000171` is left and right primitive (`PROP_000074`)

Proof via a corner:

* `S = R_171` is prime (`R_171.prime`);
* the corner `eSe` is the free algebra `k⟨z₀, z₁, …⟩` (`R_171.cornerEquiv`), which is left
  primitive by Samuel's representation (`SamuelPrimitive.P_74_left`; Lam, *A First Course in
  Noncommutative Rings*, (11.23)/(11.26), any field);
* a prime ring with a nonzero idempotent whose corner is left primitive is left primitive
  (`CornerPrimitive.P_74_left_of_corner`).

The right side follows from the involution `e ↦ e`, `xᵢ ↔ yᵢ` (`P_163_R_171`).
-/

/-- `RING_000171` is left primitive. -/
@[dart_ring_property]
theorem P_74_left_R_171 (prm : R_171.Param.{u}) : P_74.left (R_171 prm) :=
  CornerPrimitive.P_74_left_of_corner (R_171.e_isIdempotentElem prm) (R_171.e_ne_zero prm)
    (R_171.prime prm)
    (P_74.well_defined (R_171.cornerEquiv prm) (SamuelPrimitive.P_74_left (R_171.K prm)))

/-- `RING_000171` is right primitive. -/
@[dart_ring_property]
theorem P_74_right_R_171 (prm : R_171.Param.{u}) : P_74.right (R_171 prm) := by
  obtain ⟨_⟩ := P_163_R_171 prm
  exact P_74.well_defined (starRingEquiv (R := R_171 prm)) (P_74_left_R_171 prm)

end

end DartLean
