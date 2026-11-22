module

public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingProperties.P_110.Meta
public import Mathlib.Algebra.Algebra.ZMod
public import DartLean.Slop.Rings.R_23.Def

@[expose] public section

namespace DartLean

/-! # A Frobenius algebra with corner `𝔽₂[u, v]/(u, v)²`

Let `B = 𝔽₂[u, v]/(u, v)² = R_23` and `DB = Hom_{𝔽₂}(B, 𝔽₂)` (a `B`-module via
`(b·φ)(x) = φ(xb)`).  The **twisted trivial extension**

  `Λ = [[B, DB], [DB, B]]`,  `DB · DB = 0`,

i.e. `(B × B) ⋉ DB_σ` with `σ` the swap of the two factors, is a `12`-dimensional `𝔽₂`-algebra.
It is **Frobenius**: `λ [[b₁, f], [g, b₂]] = f(1) + g(1)` is a nondegenerate form
(`lamForm_nondegenerate`) — pairing against `[[c, 0], [0, 0]]` reads off `f(c)`, against
`[[0, φ], [0, 0]]` reads off `φ(b₂)`, and symmetrically.  Hence `Λ` is quasi-Frobenius
(`FrobeniusAlgebra.P_19_of_form`), in particular left self-injective, in particular left CS.

Its corner at `e₁ = [[1, 0], [0, 0]]` is `e₁Λe₁ = B` (the off-diagonal `DB` blocks die), which
is local and not uniform, hence **not** CS (`not_P_110_left_R_23`).  So `Λ` refutes `MP_7` for
`P_110` (and for every property implied by QF but failing for `R_23`).

This is a cheap replacement for a `13`-dimensional left-CS (non-QF) witness; it evades the
obstruction that corners of Frobenius algebras whose Nakayama permutation fixes `e` are Frobenius
because the Nakayama permutation of `Λ` swaps the
two vertices: `soc(Λe₁) ≅ top(Λe₂)`.

Coordinates: `bᵢ = aᵢ + pᵢ u + qᵢ v`, and `φ ∈ DB` is recorded by `(φ(1), φ(u), φ(v))`, so
`(b·φ)(1) = a φ(1) + p φ(u) + q φ(v)`, `(b·φ)(u) = a φ(u)`, `(b·φ)(v) = a φ(v)`. -/

namespace R_100155

/-- The twisted trivial extension `[[B, DB], [DB, B]]` of `B = 𝔽₂[u, v]/(u, v)²`, in
coordinates: `b₁ = a₁ + p₁u + q₁v`, `b₂ = a₂ + p₂u + q₂v`, `f = (f₀, fu, fv)` in position
`(1, 2)`, `g = (g₀, gu, gv)` in position `(2, 1)`. -/
@[ext]
structure L where
  a₁ : ZMod 2
  p₁ : ZMod 2
  q₁ : ZMod 2
  a₂ : ZMod 2
  p₂ : ZMod 2
  q₂ : ZMod 2
  f₀ : ZMod 2
  fu : ZMod 2
  fv : ZMod 2
  g₀ : ZMod 2
  gu : ZMod 2
  gv : ZMod 2

instance : Zero L := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One L := ⟨⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add L := ⟨fun x y => ⟨x.a₁ + y.a₁, x.p₁ + y.p₁, x.q₁ + y.q₁, x.a₂ + y.a₂,
  x.p₂ + y.p₂, x.q₂ + y.q₂, x.f₀ + y.f₀, x.fu + y.fu, x.fv + y.fv, x.g₀ + y.g₀, x.gu + y.gu,
  x.gv + y.gv⟩⟩
instance : Neg L := ⟨fun x => ⟨-x.a₁, -x.p₁, -x.q₁, -x.a₂, -x.p₂, -x.q₂, -x.f₀, -x.fu, -x.fv,
  -x.g₀, -x.gu, -x.gv⟩⟩
/-- `[[b₁, f], [g, b₂]] · [[c₁, f'], [g', c₂]] = [[b₁c₁, b₁f' + fc₂], [b₂g' + gc₁, b₂c₂]]`. -/
instance : Mul L := ⟨fun x y => ⟨
  x.a₁ * y.a₁, x.a₁ * y.p₁ + x.p₁ * y.a₁, x.a₁ * y.q₁ + x.q₁ * y.a₁,
  x.a₂ * y.a₂, x.a₂ * y.p₂ + x.p₂ * y.a₂, x.a₂ * y.q₂ + x.q₂ * y.a₂,
  x.a₁ * y.f₀ + x.p₁ * y.fu + x.q₁ * y.fv + y.a₂ * x.f₀ + y.p₂ * x.fu + y.q₂ * x.fv,
  x.a₁ * y.fu + y.a₂ * x.fu,
  x.a₁ * y.fv + y.a₂ * x.fv,
  x.a₂ * y.g₀ + x.p₂ * y.gu + x.q₂ * y.gv + y.a₁ * x.g₀ + y.p₁ * x.gu + y.q₁ * x.gv,
  x.a₂ * y.gu + y.a₁ * x.gu,
  x.a₂ * y.gv + y.a₁ * x.gv⟩⟩

theorem zero_def : (0 : L) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : L) = ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
theorem add_def (x y : L) : x + y = ⟨x.a₁ + y.a₁, x.p₁ + y.p₁, x.q₁ + y.q₁, x.a₂ + y.a₂,
    x.p₂ + y.p₂, x.q₂ + y.q₂, x.f₀ + y.f₀, x.fu + y.fu, x.fv + y.fv, x.g₀ + y.g₀,
    x.gu + y.gu, x.gv + y.gv⟩ := rfl
theorem neg_def (x : L) : -x = ⟨-x.a₁, -x.p₁, -x.q₁, -x.a₂, -x.p₂, -x.q₂, -x.f₀, -x.fu, -x.fv,
    -x.g₀, -x.gu, -x.gv⟩ := rfl
theorem mul_def (x y : L) : x * y = ⟨
    x.a₁ * y.a₁, x.a₁ * y.p₁ + x.p₁ * y.a₁, x.a₁ * y.q₁ + x.q₁ * y.a₁,
    x.a₂ * y.a₂, x.a₂ * y.p₂ + x.p₂ * y.a₂, x.a₂ * y.q₂ + x.q₂ * y.a₂,
    x.a₁ * y.f₀ + x.p₁ * y.fu + x.q₁ * y.fv + y.a₂ * x.f₀ + y.p₂ * x.fu + y.q₂ * x.fv,
    x.a₁ * y.fu + y.a₂ * x.fu,
    x.a₁ * y.fv + y.a₂ * x.fv,
    x.a₂ * y.g₀ + x.p₂ * y.gu + x.q₂ * y.gv + y.a₁ * x.g₀ + y.p₁ * x.gu + y.q₁ * x.gv,
    x.a₂ * y.gu + y.a₁ * x.gu,
    x.a₂ * y.gv + y.a₁ * x.gv⟩ := rfl

instance : Ring L where
  add_assoc x y z := by ext <;> simp only [add_def] <;> ring
  zero_add x := by ext <;> simp only [add_def, zero_def] <;> ring
  add_zero x := by ext <;> simp only [add_def, zero_def] <;> ring
  add_comm x y := by ext <;> simp only [add_def] <;> ring
  mul_assoc x y z := by ext <;> simp only [mul_def] <;> ring
  one_mul x := by ext <;> simp only [mul_def, one_def] <;> ring
  mul_one x := by ext <;> simp only [mul_def, one_def] <;> ring
  zero_mul x := by ext <;> simp only [mul_def, zero_def] <;> ring
  mul_zero x := by ext <;> simp only [mul_def, zero_def] <;> ring
  left_distrib x y z := by ext <;> simp only [mul_def, add_def] <;> ring
  right_distrib x y z := by ext <;> simp only [mul_def, add_def] <;> ring
  neg_add_cancel x := by ext <;> simp only [add_def, neg_def, zero_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The twelve coordinates, for finiteness. -/
def coords (x : L) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ×
    ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (x.a₁, x.p₁, x.q₁, x.a₂, x.p₂, x.q₂, x.f₀, x.fu, x.fv, x.g₀, x.gu, x.gv)

theorem coords_injective : Function.Injective coords := by
  intro x y h
  simp only [coords, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  ext <;> assumption

instance : Finite L := Finite.of_injective _ coords_injective

instance : Nontrivial L := ⟨⟨0, 1, fun h => by
  have := congrArg L.a₁ h
  simp only [zero_def, one_def] at this
  exact zero_ne_one this⟩⟩

theorem two_eq_zero : (2 : L) = 0 := by
  have h : (2 : L) = 1 + 1 := one_add_one_eq_two.symm
  rw [h]
  ext <;> simp only [add_def, one_def, zero_def] <;> decide

instance : CharP L 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast two_eq_zero)

noncomputable instance : Algebra (ZMod 2) L := ZMod.algebra L 2

/-- The Frobenius form `λ [[b₁, f], [g, b₂]] = f(1) + g(1)`. -/
noncomputable def lamForm : L →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.f₀ + x.g₀
  map_add' x y := by simp only [add_def]; ring
  map_smul' r x := by
    have hr : r = 0 ∨ r = 1 := by revert r; decide
    rcases hr with rfl | rfl
    · simp only [zero_smul, zero_def, RingHom.id_apply]; ring
    · simp

theorem lamForm_apply (x : L) : lamForm x = x.f₀ + x.g₀ := rfl

/-- **`λ` is nondegenerate**: each of the twelve coordinates of `c` is `λ (b * c)` for a
coordinate vector `b`. -/
theorem lamForm_nondegenerate (c : L) (h : ∀ b : L, lamForm (b * c) = 0) : c = 0 := by
  have h1 := h ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have h2 := h ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have h3 := h ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have h4 := h ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have h5 := h ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  have h6 := h ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  have h7 := h ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  have h8 := h ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  have h9 := h ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  have h10 := h ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  have h11 := h ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  have h12 := h ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  simp only [lamForm_apply, mul_def, zero_mul, one_mul, mul_zero, mul_one, add_zero,
    zero_add] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  ext <;> simp only [zero_def] <;> assumption

/-- **`Λ` is quasi-Frobenius.** -/
theorem P_19_L : P_19 L :=
  FrobeniusAlgebra.P_19_of_form (k := ZMod 2) lamForm lamForm_nondegenerate

/-- **`Λ` is left CS** (left self-injective). -/
theorem P_110_left_L : P_110.left L :=
  P_110_of_isCSRing (isCSRing_of_injective P_19_L.2)

/-! ### The corner at `e₁` is `R_23` -/

/-- The (non-full) vertex idempotent `e₁ = [[1, 0], [0, 0]]`. -/
def e₁ : L := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem e₁_isIdempotentElem : IsIdempotentElem e₁ := by
  change e₁ * e₁ = e₁
  ext <;> simp only [mul_def, e₁] <;> ring

theorem e₁_mul_mul_e₁ (x : L) :
    e₁ * x * e₁ = ⟨x.a₁, x.p₁, x.q₁, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  ext <;> simp only [mul_def, e₁] <;> ring

open MvPolynomial in
/-- Corner element `↦` `a + p x + q y ∈ R_23`. -/
noncomputable def toR23 (x : e₁_isIdempotentElem.Corner) : R_23 :=
  π_23 (C x.val.a₁ + C x.val.p₁ * X 0 + C x.val.q₁ * X 1)

theorem corner_val_eq (x : e₁_isIdempotentElem.Corner) :
    x.val = ⟨x.val.a₁, x.val.p₁, x.val.q₁, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have hx := (Subsemigroup.mem_corner_iff e₁_isIdempotentElem).mp x.property
  rw [← e₁_mul_mul_e₁, hx.1, hx.2]

theorem inl_add_inr_inj {a b c a' b' c' : ZMod 2}
    (h : (TrivSqZeroExt.inl a + TrivSqZeroExt.inr (b, c) : T23sub) =
      TrivSqZeroExt.inl a' + TrivSqZeroExt.inr (b', c')) : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg (fun z : T23sub => z.snd.1) h
  have h3 := congrArg (fun z : T23sub => z.snd.2) h
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem toT_23_injective : Function.Injective toT_23 := by
  intro z w h
  obtain ⟨a, b, c, rfl⟩ := R_23_exists_repr z
  obtain ⟨a', b', c', rfl⟩ := R_23_exists_repr w
  rw [toT_23_repr, toT_23_repr] at h
  obtain ⟨h1, h2, h3⟩ := inl_add_inr_inj h
  rw [h1, h2, h3]

theorem toT_23_toR23 (x : e₁_isIdempotentElem.Corner) :
    toT_23 (toR23 x) = TrivSqZeroExt.inl x.val.a₁ + TrivSqZeroExt.inr (x.val.p₁, x.val.q₁) :=
  toT_23_repr _ _ _

/-- `toR23` as a ring hom. -/
noncomputable def toR23Hom : e₁_isIdempotentElem.Corner →+* R_23 where
  toFun := toR23
  map_one' := by
    apply toT_23_injective
    rw [toT_23_toR23, map_one]
    change TrivSqZeroExt.inl e₁.a₁ + TrivSqZeroExt.inr (e₁.p₁, e₁.q₁) = 1
    simp [e₁, TrivSqZeroExt.ext_iff]
  map_mul' x y := by
    apply toT_23_injective
    rw [map_mul, toT_23_toR23, toT_23_toR23, toT_23_toR23]
    change TrivSqZeroExt.inl (x.val * y.val).a₁ + TrivSqZeroExt.inr ((x.val * y.val).p₁, (x.val * y.val).q₁)
      = _
    rw [corner_val_eq x, corner_val_eq y]
    simp only [mul_def, TrivSqZeroExt.ext_iff]
    constructor
    · simp
    · simp
  map_zero' := by
    apply toT_23_injective
    rw [toT_23_toR23, map_zero]
    change TrivSqZeroExt.inl (0 : L).a₁ + TrivSqZeroExt.inr ((0 : L).p₁, (0 : L).q₁) = 0
    simp [zero_def, TrivSqZeroExt.ext_iff]
  map_add' x y := by
    apply toT_23_injective
    rw [map_add, toT_23_toR23, toT_23_toR23, toT_23_toR23]
    change TrivSqZeroExt.inl (x.val + y.val).a₁ + TrivSqZeroExt.inr ((x.val + y.val).p₁, (x.val + y.val).q₁)
      = _
    simp only [add_def, TrivSqZeroExt.ext_iff]
    constructor
    · simp
    · simp

theorem toR23Hom_bijective : Function.Bijective toR23Hom := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have h' := congrArg toT_23 h
    change toT_23 (toR23 x) = toT_23 (toR23 y) at h'
    rw [toT_23_toR23, toT_23_toR23] at h'
    obtain ⟨h1, h2, h3⟩ := inl_add_inr_inj h'
    apply Subtype.ext
    rw [corner_val_eq x, corner_val_eq y, h1, h2, h3]
  · obtain ⟨a, b, c, rfl⟩ := R_23_exists_repr z
    have hmem : (⟨a, b, c, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : L) ∈ Subsemigroup.corner e₁ := by
      rw [Subsemigroup.mem_corner_iff e₁_isIdempotentElem]
      constructor <;> ext <;> simp only [mul_def, e₁] <;> ring
    exact ⟨⟨_, hmem⟩, rfl⟩

/-- **`e₁Λe₁ ≅ R_23`.** -/
noncomputable def cornerEquiv : R_23 ≃+* e₁_isIdempotentElem.Corner :=
  (RingEquiv.ofBijective toR23Hom toR23Hom_bijective).symm

end R_100155

/-- **`R_23 = 𝔽₂[x, y]/(x, y)²` is a (non-full) corner of the Frobenius algebra
`Λ = [[B, DB], [DB, B]]`.** -/
theorem R_23_cornerOf_twistedTrivExt : CornerOf R_23 R_100155.L :=
  ⟨_, R_100155.e₁_isIdempotentElem, ⟨R_100155.cornerEquiv⟩⟩

end DartLean
