module

public import DartLean.Slop.EventuallyToeplitz.SterS
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.KummerPolynomial
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000083`: Šter's counterexample showing "clean" is not Morita invariant

DaRT's expanded-details page (the construction is only there; `optional_template` is empty in the
JSON export).  Source: J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420**
(2014) 15–38, §3 and §6:

> Let `[F' : F] = n` be a field extension, `S ⊃ S'` the full `F`- and `F'`-linear rings of the
> countable-dimensional `F'`-vector space `V`, and their ideals `I ⊃ I'` of transformations with
> finite-dimensional range.  Then the sum `T = S' + I` is a subring in `S`.
>
> The idempotent `e = E₁₁` of `S'` is primitive in `S'` and is a sum of `n` primitive orthogonal
> idempotents `e₁, …, eₙ` in `S` and `T`.  Let `C` be the corner ring `(eₙ + 1 − e) T (eₙ + 1 − e)`.
> Then the ring `R₈₃` is defined as the set of all countable-sized column-finite matrices `M` over
> `C` with the following property: there exists an integer `N = N(M)` such that the row
> `M_{N,∗} = [m_{N1}, m_{N2}, …]` has all `m_{Ni} ∈ F = F1 ⊂ C`, and all the next rows are shifts
> of `M_{N,∗}`, namely `M_{N+k,∗} = [0, …, 0, m_{N1}, m_{N2}, …]` (`k` zeros) for every positive
> integer `k`.

The last paragraph is Šter's `S(C, F)` (his §4), which this repo has generically in
`DartLean/Slop/EventuallyToeplitz/SterS.lean`; so `R_83 = SterS.sub C F` and all the work here is the construction of `C`.
-/

/-! ## The parameter

DaRT's free parameter is the extension `[F' : F] = n`, so `R_83` is an explicit function of
`R_83.Param`.

`[F' : F] = n` with `n : ℕ` is transcribed as `Module.rank F F' = (n : Cardinal)` — the
*cardinal* rank, which is what makes "the degree is the natural number `n`" say that the
extension is finite; `Module.finrank F F' = n` would also be satisfied by every infinite
extension (with `n = 0`).

## Divergence from DaRT: `n ≥ 2` is added

DaRT writes only `[F' : F] = n`.  Šter's construction needs **`n ≥ 2`**: his Theorem 6.2 says
`Mₖ(S)` is clean iff `n ∣ k`, which is the entire point of the example and is vacuous at `n = 1`.
At `n = 1` the construction collapses outright — the decomposition of `e` into `n` orthogonal
idempotents is the single idempotent `e₁ = e`, so `f₁ = e₁ + 1 − e = 1` (`R_83.f1_eq_one`, proved
below from `Module.finrank F F' = 1` alone), the corner ring `C = f₁Tf₁` is all of `T`, and
`S(C, F)` *is* clean, refuting DaRT's own recorded cells.  So DaRT's literal reading is refuted by
DaRT's own data and the intended ring is obvious; `2 ≤ n` is therefore carried in the `Param`.
`docs/definition_deviations.md`, row `R_083`.

`n = 2` already suffices for Šter's theorem, so the witness is the degree-`2` extension
`ℚ ⊂ ℚ(i)`, realized without `Complex` as `AdjoinRoot (X² − (−1))` over `ULift ℚ`.
-/

/-- DaRT's free parameter for `RING_000083`: a field extension `[F' : F] = n`. -/
structure R_83.Param where
  /-- The base field. -/
  F : Type u
  /-- The extension field. -/
  F' : Type u
  [fieldF : Field F]
  [fieldF' : Field F']
  [alg : Algebra F F']
  /-- The degree. -/
  n : ℕ
  /-- `[F' : F] = n`. -/
  rank_eq : Module.rank F F' = (n : Cardinal)
  /-- `n ≥ 2`.  **Not** stated by DaRT; see the divergence note above. -/
  two_le : 2 ≤ n

attribute [instance] R_83.Param.fieldF R_83.Param.fieldF' R_83.Param.alg

/-- `X² − (−1)`, i.e. `X² + 1`, over `ℚ` (lifted to `Type u`). -/
noncomputable def R_83.qi : Polynomial (ULift.{u} ℚ) := Polynomial.X ^ 2 - Polynomial.C (-1)

theorem R_83.qi_irreducible : Irreducible R_83.qi.{u} :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => by
    have h2 : (ULift.ringEquiv b : ℚ) ^ 2 = -1 := by
      rw [← map_pow, hb, map_neg, map_one]
    have h3 := sq_nonneg (ULift.ringEquiv b : ℚ)
    rw [h2] at h3
    norm_num at h3

theorem R_83.qi_ne_zero : R_83.qi.{u} ≠ 0 := R_83.qi_irreducible.ne_zero

theorem R_83.natDegree_qi : R_83.qi.{u}.natDegree = 2 := by simp [R_83.qi]

theorem R_83.finrank_qi : Module.finrank (ULift.{u} ℚ) (AdjoinRoot R_83.qi.{u}) = 2 :=
  (AdjoinRoot.powerBasis R_83.qi_ne_zero.{u}).finrank.trans
    (by rw [AdjoinRoot.powerBasis_dim, R_83.natDegree_qi])

/-- `[ℚ(i) : ℚ] = 2`. -/
theorem R_83.rank_qi :
    Module.rank (ULift.{u} ℚ) (AdjoinRoot R_83.qi.{u}) = ((2 : ℕ) : Cardinal) := by
  have : Module.Finite (ULift.{u} ℚ) (AdjoinRoot R_83.qi.{u}) :=
    (AdjoinRoot.powerBasis R_83.qi_ne_zero).finite
  rw [← Module.finrank_eq_rank, R_83.finrank_qi]

/-- Vacuity guard: an empty `Param` would make every cell about `R_83` vacuously true.  The
witness is `ℚ ⊂ ℚ(i)`, of degree `n = 2` — the smallest degree for which Šter's Theorem 6.2 is
not vacuous. -/
instance R_83.Param.nonempty : Nonempty R_83.Param.{u} := by
  have : Fact (Irreducible R_83.qi.{u}) := ⟨R_83.qi_irreducible⟩
  exact ⟨{ F := ULift.{u} ℚ
           F' := AdjoinRoot R_83.qi.{u}
           n := 2
           rank_eq := R_83.rank_qi
           two_le := le_refl 2 }⟩

/-- The base field `F`. -/
abbrev F_83 (prm : R_83.Param.{u}) : Type u := prm.F

/-- The extension field `F'`. -/
abbrev F'_83 (prm : R_83.Param.{u}) : Type u := prm.F'

/-- The degree `n = [F' : F]`. -/
noncomputable abbrev n_83 (prm : R_83.Param.{u}) : ℕ := prm.n


namespace R_83

variable (F F' : Type u) [Field F] [Field F'] [Algebra F F']

/-! ## `S ⊃ S'`, their finite-rank ideals, and `T = S' + I`

Everything in this section is stated for an arbitrary finite field extension `F ⊆ F'`; the chosen
parameter is plugged in at the very end. -/

/-- `V`, the countable-dimensional `F'`-vector space. -/
abbrev V : Type u := ℕ →₀ F'

/-- `S = End_F(V)`, the full `F`-linear ring. -/
abbrev S : Type u := Module.End F (V F')

/-- `S' = End_{F'}(V)`, the full `F'`-linear ring. -/
abbrev S' : Type u := Module.End F' (V F')

variable {F F'}

/-- `S' ⊆ S`: an `F'`-linear map is `F`-linear. -/
noncomputable def incl (g : S' F') : S F F' := g.restrictScalars F

theorem incl_apply (g : S' F') (v : V F') : incl (F := F) g v = g v := rfl

theorem incl_one : incl (F := F) (1 : S' F') = 1 := rfl

theorem incl_mul (g h : S' F') : incl (F := F) (g * h) = incl g * incl h := rfl

theorem incl_add (g h : S' F') : incl (F := F) (g + h) = incl g + incl h := rfl

theorem incl_neg (g : S' F') : incl (F := F) (-g) = -incl g := rfl

theorem incl_zero : incl (F := F) (0 : S' F') = 0 := rfl

/-- `I`: the transformations with finite-dimensional (`F`-)range. -/
def IsFinRank (x : S F F') : Prop := FiniteDimensional F (LinearMap.range x)

theorem isFinRank_zero : IsFinRank (0 : S F F') := by
  have h : LinearMap.range (0 : S F F') = ⊥ := LinearMap.range_eq_bot.mpr rfl
  rw [IsFinRank, h]
  infer_instance

theorem IsFinRank.add {x y : S F F'} (hx : IsFinRank x) (hy : IsFinRank y) :
    IsFinRank (x + y) := by
  have hle : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self x v) (LinearMap.mem_range_self y v)
  have : FiniteDimensional F ↥(LinearMap.range x) := hx
  have : FiniteDimensional F ↥(LinearMap.range y) := hy
  have : FiniteDimensional F ↥(LinearMap.range x ⊔ LinearMap.range y) :=
    Submodule.finiteDimensional_sup _ _
  exact Submodule.finiteDimensional_of_le hle

theorem IsFinRank.neg {x : S F F'} (hx : IsFinRank x) : IsFinRank (-x) := by
  rw [IsFinRank, LinearMap.range_neg]
  exact hx

theorem IsFinRank.mul_left (y : S F F') {x : S F F'} (hx : IsFinRank x) : IsFinRank (y * x) := by
  have hle : LinearMap.range (y * x) ≤ Submodule.map y (LinearMap.range x) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨x v, LinearMap.mem_range_self x v, rfl⟩
  have : FiniteDimensional F ↥(Submodule.map y (LinearMap.range x)) :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (((Submodule.fg_iff_finiteDimensional _).mpr hx).map y)
  exact Submodule.finiteDimensional_of_le hle

theorem IsFinRank.mul_right (y : S F F') {x : S F F'} (hx : IsFinRank x) :
    IsFinRank (x * y) := by
  have hle : LinearMap.range (x * y) ≤ LinearMap.range x := by
    rintro _ ⟨v, rfl⟩
    exact ⟨y v, rfl⟩
  have : FiniteDimensional F ↥(LinearMap.range x) := hx
  exact Submodule.finiteDimensional_of_le hle

variable (F F')

/-- **`T = S' + I`**, a subring of `S`. -/
noncomputable def T : Subring (S F F') where
  carrier := {x | ∃ (g : S' F') (i : S F F'), IsFinRank i ∧ x = incl g + i}
  one_mem' := ⟨1, 0, isFinRank_zero, by rw [incl_one, add_zero]⟩
  zero_mem' := ⟨0, 0, isFinRank_zero, by rw [incl_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨g, i, hi, rfl⟩ ⟨h, j, hj, rfl⟩
    exact ⟨g + h, i + j, hi.add hj, by rw [incl_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨g, i, hi, rfl⟩
    exact ⟨-g, -i, hi.neg, by rw [incl_neg]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨g, i, hi, rfl⟩ ⟨h, j, hj, rfl⟩
    refine ⟨g * h, incl g * j + i * incl h + i * j, ?_, ?_⟩
    · exact ((hj.mul_left _).add (hi.mul_right _)).add (hj.mul_left _)
    · rw [incl_mul]
      noncomm_ring

variable {F F'}

theorem mem_T {x : S F F'} :
    x ∈ T F F' ↔ ∃ (g : S' F') (i : S F F'), IsFinRank i ∧ x = incl g + i := Iff.rfl

theorem incl_mem_T (g : S' F') : incl (F := F) g ∈ T F F' :=
  ⟨g, 0, isFinRank_zero, by rw [add_zero]⟩

theorem mem_T_of_isFinRank {x : S F F'} (hx : IsFinRank x) : x ∈ T F F' :=
  ⟨0, x, hx, by rw [incl_zero, zero_add]⟩

/-! ### `e = E₁₁` and its decomposition -/

variable (F F')

/-- `e = E₁₁ ∈ S'`, the projection of `V` onto its first coordinate. -/
noncomputable def e' : S' F' := (Finsupp.lsingle 0).comp (Finsupp.lapply 0)

/-- `e` as an element of `S` (equivalently of `T`). -/
noncomputable def eS : S F F' := incl (e' F')

variable {F F'}

theorem eS_apply (v : V F') : eS F F' v = Finsupp.single 0 (v 0) := rfl

theorem eS_idem : IsIdempotentElem (eS F F') := by
  refine LinearMap.ext fun v => ?_
  change Finsupp.single 0 ((Finsupp.single (0 : ℕ) (v 0)) 0) = Finsupp.single 0 (v 0)
  rw [Finsupp.single_eq_same]

theorem eS_mem_T : eS F F' ∈ T F F' := incl_mem_T _

variable (F F')

/-- DaRT: *`e` … is a sum of `n` primitive orthogonal idempotents `e₁, …, eₙ` in `S` and `T`*.

Primitivity is *not* recorded here, and this is not a weakening that matters: the `F`-rank of `e`
is `n = [F' : F]` and ranks add along an orthogonal decomposition, so `n` nonzero orthogonal
idempotents summing to `e` are forced to have rank `1`, hence to be primitive.  The construction
of the corner ring `C` uses only the data below. -/
structure Decomp where
  /-- The `n` idempotents. -/
  ee : Fin (Module.finrank F F') → S F F'
  /-- They lie in `T`. -/
  mem : ∀ i, ee i ∈ T F F'
  /-- They are idempotent. -/
  idem : ∀ i, IsIdempotentElem (ee i)
  /-- They are orthogonal. -/
  orth : ∀ i j, i ≠ j → ee i * ee j = 0
  /-- They are nonzero (part of "primitive"). -/
  ne_zero : ∀ i, ee i ≠ 0
  /-- They sum to `e`. -/
  sum_eq : ∑ i, ee i = eS F F'

variable [FiniteDimensional F F']

/-- An `F`-basis of `F'`. -/
noncomputable def basisF : Module.Basis (Fin (Module.finrank F F')) F F' := Module.finBasis F F'

/-- The `F`-linear projection of `F'` onto the `i`-th basis line. -/
noncomputable def proj (i : Fin (Module.finrank F F')) : F' →ₗ[F] F' :=
  ((basisF F F').coord i).smulRight (basisF F F' i)

variable {F F'}

theorem proj_apply (i : Fin (Module.finrank F F')) (x : F') :
    proj F F' i x = ((basisF F F').repr x i) • basisF F F' i := rfl

theorem proj_basis (i j : Fin (Module.finrank F F')) (c : F) :
    proj F F' i (c • basisF F F' j) = if j = i then c • basisF F F' i else 0 := by
  rw [proj_apply, map_smul, (basisF F F').repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases h : j = i <;> simp [h]

theorem sum_proj (x : F') : ∑ i, proj F F' i x = x := by
  simp only [proj_apply]
  exact (basisF F F').sum_repr x

variable (F F')

/-- The `i`-th piece of `e`: `v ↦ single 0 (proj i (v 0))`. -/
noncomputable def eePart (i : Fin (Module.finrank F F')) : S F F' :=
  (Finsupp.lsingle 0).comp ((proj F F' i).comp (Finsupp.lapply 0))

variable {F F'}

theorem eePart_apply (i : Fin (Module.finrank F F')) (v : V F') :
    eePart F F' i v = Finsupp.single 0 (proj F F' i (v 0)) := rfl

theorem eePart_idem (i : Fin (Module.finrank F F')) : IsIdempotentElem (eePart F F' i) := by
  refine LinearMap.ext fun v => ?_
  change Finsupp.single 0 (proj F F' i ((Finsupp.single (0 : ℕ) (proj F F' i (v 0))) 0))
      = Finsupp.single 0 (proj F F' i (v 0))
  rw [Finsupp.single_eq_same, proj_apply (x := v 0), proj_basis i i]
  simp

theorem eePart_orth {i j : Fin (Module.finrank F F')} (h : i ≠ j) :
    eePart F F' i * eePart F F' j = 0 := by
  refine LinearMap.ext fun v => ?_
  change Finsupp.single 0 (proj F F' i ((Finsupp.single (0 : ℕ) (proj F F' j (v 0))) 0)) = 0
  rw [Finsupp.single_eq_same, proj_apply (x := v 0), proj_basis i j]
  simp [Ne.symm h]

theorem eePart_ne_zero (i : Fin (Module.finrank F F')) : eePart F F' i ≠ 0 := by
  intro hcon
  have h := congrFun (congrArg DFunLike.coe hcon) (Finsupp.single 0 (basisF F F' i))
  rw [eePart_apply] at h
  simp only [Finsupp.single_eq_same, LinearMap.zero_apply] at h
  rw [proj_apply, (basisF F F').repr_self, Finsupp.single_eq_same, one_smul] at h
  exact (basisF F F').ne_zero i (by simpa using congrFun (congrArg DFunLike.coe h) 0)

theorem sum_eePart : ∑ i, eePart F F' i = eS F F' := by
  refine LinearMap.ext fun v => ?_
  have hsum : (Finsupp.lsingle (R := F) (0 : ℕ)) (∑ i, proj F F' i (v 0))
      = ∑ i, Finsupp.single (0 : ℕ) (proj F F' i (v 0)) := map_sum _ _ _
  rw [LinearMap.sum_apply]
  simp only [eePart_apply]
  rw [← hsum, sum_proj, eS_apply]
  rfl

theorem eePart_isFinRank (i : Fin (Module.finrank F F')) : IsFinRank (eePart F F' i) := by
  have hle : LinearMap.range (eePart F F' i)
      ≤ Submodule.span F {Finsupp.single (0 : ℕ) (basisF F F' i)} := by
    rintro _ ⟨v, rfl⟩
    rw [eePart_apply, proj_apply, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have : FiniteDimensional F ↥(Submodule.span F {Finsupp.single (0 : ℕ) (basisF F F' i)}) :=
    FiniteDimensional.span_singleton _ _
  exact Submodule.finiteDimensional_of_le hle

theorem Decomp.nonempty : Nonempty (Decomp F F') :=
  ⟨{ ee := eePart F F'
     mem := fun i => mem_T_of_isFinRank (eePart_isFinRank i)
     idem := eePart_idem
     orth := fun _ _ h => eePart_orth h
     ne_zero := eePart_ne_zero
     sum_eq := sum_eePart }⟩

/-! ### The corner ring `C = (eₙ + 1 − e) T (eₙ + 1 − e)` -/

variable (F F')

/-- DaRT's decomposition of `e`, chosen once and for all.

**The choice is harmless: every decomposition gives the same ring up to isomorphism.**  DaRT
(following Šter) says "a sum of `n` primitive orthogonal idempotents `e₁, …, eₙ`" without fixing
which, so this is a choice among DaRT's own members; the argument that they all agree:

1. *Every member of a decomposition has `F`-rank `1`.*  From `∑ eᵢ = e` and orthogonality,
   `eᵢ e = e eᵢ = eᵢ`, so `range eᵢ ⊆ W := range e = F'·δ₀`, and `W = ⊕ᵢ range eᵢ`.  Since
   `dim_F W = [F' : F] = n` and all `n` summands are nonzero (`Decomp.ne_zero`), each is a line.
2. *Any two rank-`1` idempotents `p, p' ≤ e` of `T` are conjugate by a unit of `T` that fixes
   `e`.*  On `W` they restrict to rank-`1` projections of the `n`-dimensional `F`-space `W`, so
   `p|_W = g⁻¹ p'|_W g` for some `g ∈ GL_F(W)` (send a basis adapted to `range p ⊕ ker p` to one
   adapted to `range p' ⊕ ker p'`).  Put `u = g e + (1 − e)`, `u⁻¹ = g⁻¹ e + (1 − e)` (with `g`
   extended by `0` off `W`).  Both are `1 +` (a map of finite `F`-rank), so lie in `T = S' + I`;
   `u` commutes with `e`, and since `p = e p e`, `u p u⁻¹ = p'`.
3. Hence for two decompositions with last members `eₙ, e'ₙ`, conjugation by such `u` sends
   `f₁ = eₙ + 1 − e` to `f₁' = e'ₙ + 1 − e`, so `x ↦ u x u⁻¹` is a ring isomorphism
   `f₁ T f₁ ≅ f₁' T f₁'`.  The scalars `F ⊆ S` are central (all maps are `F`-linear), so it sends
   `λ f₁ ↦ λ f₁'`: it is an **`F`-algebra** isomorphism `C ≅ C'`, hence induces an isomorphism
   `S(C, F) ≅ S(C', F)` (entrywise; `S(·, F)` only uses `C` as an `F`-algebra).

Moreover no proof in this repo can depend on *which* decomposition is chosen: `decomp` is an
opaque `Classical.choice`, so every fact about `R_83` is proved from the `Decomp` fields alone and
holds for every decomposition (the same holds for the auxiliary basis `basisF`, used only
to build the witness `eePart`). -/
noncomputable def decomp : Decomp F F' := Classical.choice (Decomp.nonempty (F := F) (F' := F'))

/-- The index of `eₙ`. -/
noncomputable def lastIdx : Fin (Module.finrank F F') :=
  ⟨Module.finrank F F' - 1, by have := Module.finrank_pos (R := F) (M := F'); omega⟩

/-- `eₙ`. -/
noncomputable def eLast : S F F' := (decomp F F').ee (lastIdx F F')

variable {F F'}

theorem eLast_mem_T : eLast F F' ∈ T F F' := (decomp F F').mem _

theorem eLast_idem : eLast F F' * eLast F F' = eLast F F' := (decomp F F').idem _

theorem eLast_mul_eS : eLast F F' * eS F F' = eLast F F' := by
  classical
  rw [← (decomp F F').sum_eq, Finset.mul_sum, Finset.sum_eq_single (lastIdx F F')]
  · exact eLast_idem
  · exact fun b _ hb => (decomp F F').orth _ _ (Ne.symm hb)
  · simp

theorem eS_mul_eLast : eS F F' * eLast F F' = eLast F F' := by
  classical
  rw [← (decomp F F').sum_eq, Finset.sum_mul, Finset.sum_eq_single (lastIdx F F')]
  · exact eLast_idem
  · exact fun b _ hb => (decomp F F').orth _ _ hb
  · simp

variable (F F')

/-- The ring `T`. -/
def TT : Type u := ↥(T F F')

noncomputable instance : Ring (TT F F') := inferInstanceAs (Ring ↥(T F F'))

/-- `e`, as an element of the ring `T`. -/
noncomputable def eT : TT F F' := ⟨eS F F', eS_mem_T⟩

/-- `eₙ`, as an element of the ring `T`. -/
noncomputable def eLastT : TT F F' := ⟨eLast F F', eLast_mem_T⟩

/-- `f₁ = eₙ + 1 − e`, DaRT's corner idempotent. -/
noncomputable def f1 : TT F F' := eLastT F F' + 1 - eT F F'

variable {F F'}

omit [FiniteDimensional F F'] in
theorem eT_idem : eT F F' * eT F F' = eT F F' := Subtype.ext eS_idem.eq

theorem eLastT_idem : eLastT F F' * eLastT F F' = eLastT F F' := Subtype.ext eLast_idem

theorem eLastT_mul_eT : eLastT F F' * eT F F' = eLastT F F' := Subtype.ext eLast_mul_eS

theorem eT_mul_eLastT : eT F F' * eLastT F F' = eLastT F F' := Subtype.ext eS_mul_eLast

/-- Shared step (formerly `hag`, duplicated in `f1_idem` and `f1_mul_one_sub_eT`): `eₙ` kills
`1 − e` on the right. -/
theorem eLastT_mul_one_sub_eT : eLastT F F' * (1 - eT F F') = 0 := by
  calc eLastT F F' * (1 - eT F F') = eLastT F F' - eLastT F F' * eT F F' := by noncomm_ring
    _ = 0 := by rw [eLastT_mul_eT, sub_self]

/-- Shared step (formerly `hga` in `f1_idem`): `eₙ` kills `1 − e` on the left. -/
theorem one_sub_eT_mul_eLastT : (1 - eT F F') * eLastT F F' = 0 := by
  calc (1 - eT F F') * eLastT F F' = eLastT F F' - eT F F' * eLastT F F' := by noncomm_ring
    _ = 0 := by rw [eT_mul_eLastT, sub_self]

omit [FiniteDimensional F F'] in
/-- Shared step (formerly `hgg`, duplicated in `f1_idem` and `f1_mul_one_sub_eT`): `1 − e` is
idempotent. -/
theorem one_sub_eT_idem : (1 - eT F F') * (1 - eT F F') = 1 - eT F F' := by
  calc (1 - eT F F') * (1 - eT F F')
      = 1 - eT F F' - eT F F' + eT F F' * eT F F' := by noncomm_ring
    _ = 1 - eT F F' := by rw [eT_idem]; abel

theorem f1_idem : IsIdempotentElem (f1 F F') := by
  have hsplit : f1 F F' = eLastT F F' + (1 - eT F F') := by rw [f1]; abel
  rw [IsIdempotentElem, hsplit]
  calc (eLastT F F' + (1 - eT F F')) * (eLastT F F' + (1 - eT F F'))
      = eLastT F F' * eLastT F F' + eLastT F F' * (1 - eT F F')
        + ((1 - eT F F') * eLastT F F' + (1 - eT F F') * (1 - eT F F')) := by noncomm_ring
    _ = eLastT F F' + (1 - eT F F') := by
        rw [eLastT_idem, eLastT_mul_one_sub_eT, one_sub_eT_mul_eLastT, one_sub_eT_idem]; abel

/-- `f₁` fixes `1 − e`; this is what makes `f₁ ≠ 0`. -/
theorem f1_mul_one_sub_eT : f1 F F' * (1 - eT F F') = 1 - eT F F' := by
  have hsplit : f1 F F' = eLastT F F' + (1 - eT F F') := by rw [f1]; abel
  rw [hsplit, add_mul, eLastT_mul_one_sub_eT, one_sub_eT_idem, zero_add]

omit [FiniteDimensional F F'] in
theorem eS_ne_one : eS F F' ≠ 1 := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (Finsupp.single (1 : ℕ) (1 : F'))
  rw [eS_apply, Finsupp.single_eq_of_ne (by decide), one_apply_eq_self] at hv
  have h1 := congrFun (congrArg DFunLike.coe hv) 1
  simp at h1

theorem f1_ne_zero : f1 F F' ≠ 0 := by
  intro h
  have hy : (0 : TT F F') = 1 - eT F F' := by
    conv_lhs => rw [← zero_mul (1 - eT F F'), ← h]
    exact f1_mul_one_sub_eT
  have heT : eT F F' = 1 := (sub_eq_zero.mp hy.symm).symm
  exact eS_ne_one (congrArg Subtype.val heT)

/-- **The `n = 1` collapse** — the recorded evidence for the `R_083` row of
`docs/definition_deviations.md`.

When `[F' : F] = 1` the decomposition of `e` into `n` orthogonal idempotents has a single member,
so `eₙ = e` and DaRT's corner idempotent `f₁ = eₙ + 1 − e` is `1`.  The corner ring `C = f₁Tf₁` is
then all of `T`, Šter's Theorem 6.2 (`Mₖ(S)` clean iff `n ∣ k`) is vacuous, and `S(C, F)` is
clean — contradicting DaRT's own cells.  Hence `2 ≤ n` in `R_83.Param`. -/
theorem f1_eq_one (h : Module.finrank F F' = 1) : f1 F F' = 1 := by
  classical
  have huniq : ∀ i : Fin (Module.finrank F F'), i = lastIdx F F' := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    simp only [lastIdx]
    omega
  have hsum : ∑ i, (decomp F F').ee i = (decomp F F').ee (lastIdx F F') :=
    Finset.sum_eq_single (lastIdx F F') (fun b _ hb => absurd (huniq b) hb)
      (fun hb => absurd (Finset.mem_univ _) hb)
  have hlast : eLast F F' = eS F F' := by rw [eLast, ← hsum, (decomp F F').sum_eq]
  have hT : eLastT F F' = eT F F' := Subtype.ext hlast
  rw [f1, hT]
  abel

variable (F F')

/-- **DaRT's corner ring `C = (eₙ + 1 − e) T (eₙ + 1 − e)`**. -/
noncomputable def C : Type u := (f1_idem (F := F) (F' := F')).Corner

noncomputable instance : Ring (C F F') :=
  inferInstanceAs (Ring (f1_idem (F := F) (F' := F')).Corner)

variable {F F'}

theorem one_C_val : (1 : C F F').val = f1 F F' := rfl

/-! ### `C` is an `F`-algebra -/

omit [FiniteDimensional F F'] in
theorem algebraMap_eq_incl (lam : F) :
    algebraMap F (S F F') lam = incl (algebraMap F' (S' F') (algebraMap F F' lam)) := by
  refine LinearMap.ext fun v => ?_
  change lam • v = (algebraMap F F' lam) • v
  rw [algebraMap_smul]

variable (F F')

/-- `F ⊆ T`: the scalar transformations. -/
noncomputable def cT : F →+* TT F F' :=
  RingHom.codRestrict (algebraMap F (S F F')) (T F F') fun lam => by
    rw [algebraMap_eq_incl]
    exact incl_mem_T _

variable {F F'}

omit [FiniteDimensional F F'] in
theorem cT_val (lam : F) : (cT F F' lam).val = algebraMap F (S F F') lam := rfl

omit [FiniteDimensional F F'] in
theorem cT_commutes (lam : F) (x : TT F F') : cT F F' lam * x = x * cT F F' lam := by
  refine Subtype.ext ?_
  change algebraMap F (S F F') lam * x.val = x.val * algebraMap F (S F F') lam
  exact Algebra.commutes lam x.val

theorem f1_mul_cT (lam : F) :
    f1 F F' * (cT F F' lam * f1 F F') = cT F F' lam * f1 F F' := by
  rw [← mul_assoc, ← cT_commutes, mul_assoc, f1_idem.eq]

theorem cT_mul_f1_mul_f1 (lam : F) :
    cT F F' lam * f1 F F' * f1 F F' = cT F F' lam * f1 F F' := by
  rw [mul_assoc, f1_idem.eq]

variable (F F')

/-- `F = F·1 ⊆ C`. -/
noncomputable def cC : F →+* C F F' where
  toFun lam := ⟨cT F F' lam * f1 F F',
    (Subsemigroup.mem_corner_iff f1_idem).mpr ⟨f1_mul_cT lam, cT_mul_f1_mul_f1 lam⟩⟩
  map_one' := Subtype.ext (by
    change cT F F' 1 * f1 F F' = f1 F F'
    rw [map_one, one_mul])
  map_mul' a b := Subtype.ext (by
    change cT F F' (a * b) * f1 F F' = cT F F' a * f1 F F' * (cT F F' b * f1 F F')
    rw [map_mul, mul_assoc (cT F F' a) (cT F F' b) (f1 F F'),
      mul_assoc (cT F F' a) (f1 F F') (cT F F' b * f1 F F'), f1_mul_cT])
  map_zero' := Subtype.ext (by
    change cT F F' 0 * f1 F F' = 0
    rw [map_zero, zero_mul])
  map_add' a b := Subtype.ext (by
    change cT F F' (a + b) * f1 F F' = cT F F' a * f1 F F' + cT F F' b * f1 F F'
    rw [map_add, add_mul])

noncomputable instance : Algebra F (C F F') :=
  (cC F F').toAlgebra' fun lam x => by
    refine Subtype.ext ?_
    change (cT F F' lam * f1 F F') * x.val = x.val * (cT F F' lam * f1 F F')
    have hx := (Subsemigroup.mem_corner_iff (f1_idem (F := F) (F' := F'))).mp x.property
    have hL : (cT F F' lam * f1 F F') * x.val = cT F F' lam * x.val := by
      rw [mul_assoc, hx.1]
    have hR : x.val * (cT F F' lam * f1 F F') = cT F F' lam * x.val := by
      rw [← mul_assoc, ← cT_commutes, mul_assoc, hx.2]
    rw [hL, hR]

variable {F F'}

instance : Nontrivial (C F F') :=
  ⟨⟨1, 0, fun h => f1_ne_zero (by
    have h2 : (1 : C F F').val = (0 : C F F').val := congrArg Subtype.val h
    rw [one_C_val] at h2
    exact h2)⟩⟩

end R_83

/-- The extension is finite. -/
instance (prm : R_83.Param.{u}) : FiniteDimensional (F_83 prm) (F'_83 prm) :=
  Module.finite_of_rank_eq_nat prm.rank_eq

/-- **DART `RING_000083`**: Šter's counterexample showing "clean" is not Morita invariant —
the column-finite `ω × ω` matrices over the corner ring `C` with an eventually-Toeplitz tail
whose entries lie in `F ⊆ C`, i.e. Šter's `S(C, F)`. -/
@[implicit_reducible]
noncomputable def R_83 (prm : R_83.Param.{u}) : Type u :=
  ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm))

noncomputable instance (prm : R_83.Param.{u}) : Ring (R_83 prm) :=
  inferInstanceAs (Ring ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)))

instance (prm : R_83.Param.{u}) : Nontrivial (R_83 prm) :=
  inferInstanceAs (Nontrivial ↥(SterS.sub (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)))

attribute [dart_ring] R_83

end DartLean
