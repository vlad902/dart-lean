module

public import DartLean.Slop.Rings.R_19.Def
public import Mathlib.Algebra.Module.Projective
public import DartLean.Slop.ChainConditions.Semiperfect
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace DartLean

/-!
# `RING_000019` is right hereditary

Classification of the **right** ideals of `R_19 = [[ℤ, ℚ], [0, ℚ]]`, which is what
`P_70.right R_19` asks for.  Working in `S = R_19ᵐᵒᵖ`, where a left ideal is exactly a right
ideal of `R_19`.
-/

namespace R_19.Op

/-- `S = R_19ᵐᵒᵖ`: left ideals of `S` are the right ideals of `R_19`. -/
abbrev S : Type := R_19ᵐᵒᵖ

/-- `[[a, n], [0, b]]`, viewed in `S`. -/
def om (a : ℤ) (b n : ℚ) : S := MulOpposite.op (R_19.mk a b n)

theorem unop_om (a : ℤ) (b n : ℚ) : (om a b n).unop = R_19.mk a b n := rfl

theorem om_unop (x : S) : om x.unop.fst.1 x.unop.fst.2 x.unop.entry = x := by
  refine MulOpposite.unop_injective ?_
  exact R_19.mk_fst_entry x.unop

theorem exists_om (x : S) : ∃ (a : ℤ) (b n : ℚ), x = om a b n :=
  ⟨_, _, _, (om_unop x).symm⟩

theorem om_eq_om_iff {a a' : ℤ} {b b' n n' : ℚ} :
    om a b n = om a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' :=
  ⟨fun h ↦ R_19.mk_eq_mk_iff.mp (MulOpposite.op_injective h),
   fun h ↦ congrArg MulOpposite.op (R_19.mk_eq_mk_iff.mpr h)⟩

@[simp] theorem om_zero : om 0 0 0 = 0 := congrArg MulOpposite.op R_19.mk_zero

@[simp] theorem om_one : om 1 1 0 = 1 := congrArg MulOpposite.op R_19.mk_one

/-- The product in `S` is the *reversed* product of `R_19`. -/
theorem om_mul_om (a a' : ℤ) (b b' n n' : ℚ) :
    om a b n * om a' b' n' = om (a' * a) (b' * b) ((a' : ℚ) * n + n' * b) := by
  change MulOpposite.op (R_19.mk a b n) * MulOpposite.op (R_19.mk a' b' n') = om _ _ _
  rw [← MulOpposite.op_mul, R_19.mk_mul_mk]
  rfl

theorem om_add_om (a a' : ℤ) (b b' n n' : ℚ) :
    om a b n + om a' b' n' = om (a + a') (b + b') (n + n') :=
  congrArg MulOpposite.op (R_19.mk_add_mk a a' b b' n n')

/-- **Left multiplication by `t : R_19`**, as an `S`-linear endomorphism of `S`.  Left
multiplication in `R_19` is a map of *right* `R_19`-modules, i.e. of `S`-modules. -/
def lm (t : R_19) : S →ₗ[S] S where
  toFun x := MulOpposite.op (t * x.unop)
  map_add' x y := by
    refine MulOpposite.unop_injective ?_
    change t * (x + y).unop = (t * x.unop) + (t * y.unop)
    rw [MulOpposite.unop_add, mul_add]
  map_smul' r x := by
    refine MulOpposite.unop_injective ?_
    simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc,
      RingHom.id_apply]


theorem lm_om (a₀ : ℤ) (b₀ n₀ : ℚ) (a : ℤ) (b n : ℚ) :
    lm (R_19.mk a₀ b₀ n₀) (om a b n) = om (a₀ * a) (b₀ * b) ((a₀ : ℚ) * n + n₀ * b) := by
  change MulOpposite.op (R_19.mk a₀ b₀ n₀ * R_19.mk a b n) = _
  rw [R_19.mk_mul_mk]
  rfl

/-! ### Coordinates of a product -/

@[simp] theorem fst1_om (a : ℤ) (b n : ℚ) : (om a b n).unop.fst.1 = a := by
  rw [unop_om, R_19.fst_mk]

@[simp] theorem fst2_om (a : ℤ) (b n : ℚ) : (om a b n).unop.fst.2 = b := by
  rw [unop_om, R_19.fst_mk]

@[simp] theorem entry_om (a : ℤ) (b n : ℚ) : (om a b n).unop.entry = n := by
  rw [unop_om, R_19.entry_mk]

theorem fst1_mul (r x : S) : (r * x).unop.fst.1 = x.unop.fst.1 * r.unop.fst.1 := by
  obtain ⟨a, b, n, rfl⟩ := exists_om r
  obtain ⟨a', b', n', rfl⟩ := exists_om x
  rw [om_mul_om]
  simp

theorem fst2_mul (r x : S) : (r * x).unop.fst.2 = x.unop.fst.2 * r.unop.fst.2 := by
  obtain ⟨a, b, n, rfl⟩ := exists_om r
  obtain ⟨a', b', n', rfl⟩ := exists_om x
  rw [om_mul_om]
  simp

theorem entry_mul (r x : S) :
    (r * x).unop.entry
      = (x.unop.fst.1 : ℚ) * r.unop.entry + x.unop.entry * r.unop.fst.2 := by
  obtain ⟨a, b, n, rfl⟩ := exists_om r
  obtain ⟨a', b', n', rfl⟩ := exists_om x
  rw [om_mul_om]
  simp

/-- The basic closure rule for a left ideal of `S` (= a right ideal of `R_19`). -/
theorem mul_mem_om {L : Ideal S} {a : ℤ} {b n : ℚ} (h : om a b n ∈ L) (a' : ℤ) (b' n' : ℚ) :
    om (a * a') (b * b') ((a : ℚ) * n' + n * b') ∈ L := by
  have h2 := L.mul_mem_left (om a' b' n') h
  rwa [om_mul_om] at h2

/-- Transport membership along equalities of the three coordinates. -/
theorem om_mem_of_eq {L : Ideal S} {a a' : ℤ} {b b' n n' : ℚ} (h : om a b n ∈ L)
    (ha : a' = a) (hb : b' = b) (hn : n' = n) : om a' b' n' ∈ L := by
  rw [ha, hb, hn]; exact h

/-! ### The two idempotents -/

theorem isIdempotentElem_e : IsIdempotentElem (om 1 0 0) := by
  change om 1 0 0 * om 1 0 0 = om 1 0 0
  rw [om_mul_om]
  exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩

theorem isIdempotentElem_f : IsIdempotentElem (om 0 1 0) := by
  change om 0 1 0 * om 0 1 0 = om 0 1 0
  rw [om_mul_om]
  exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩

/-- `S · [[1,0],[0,0]]`, i.e. the right ideal `e·R_19 = [[ℤ, ℚ], [0, 0]]`. -/
abbrev eIdeal : Ideal S := Ideal.span {om 1 0 0}

theorem mem_eIdeal_iff {x : S} : x ∈ eIdeal ↔ ∃ (a : ℤ) (n : ℚ), x = om a 0 n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨a, b, n, rfl⟩ := exists_om r
    rw [smul_eq_mul, om_mul_om]
    exact ⟨a, n, om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨a, n, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨om a 0 n, ?_⟩
    rw [smul_eq_mul, om_mul_om]
    exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩

theorem projective_eIdeal : Module.Projective S ↥eIdeal :=
  projective_span_singleton_of_isIdempotentElem isIdempotentElem_e

/-! ### Additive coordinates -/

@[simp] theorem fst1_add (x y : S) : (x + y).unop.fst.1 = x.unop.fst.1 + y.unop.fst.1 := by
  obtain ⟨a, b, n, rfl⟩ := exists_om x
  obtain ⟨a', b', n', rfl⟩ := exists_om y
  rw [om_add_om]; simp

@[simp] theorem fst2_add (x y : S) : (x + y).unop.fst.2 = x.unop.fst.2 + y.unop.fst.2 := by
  obtain ⟨a, b, n, rfl⟩ := exists_om x
  obtain ⟨a', b', n', rfl⟩ := exists_om y
  rw [om_add_om]; simp

@[simp] theorem entry_add (x y : S) : (x + y).unop.entry = x.unop.entry + y.unop.entry := by
  obtain ⟨a, b, n, rfl⟩ := exists_om x
  obtain ⟨a', b', n', rfl⟩ := exists_om y
  rw [om_add_om]; simp


/-! ### Subtraction of coordinates -/

theorem om_sub_om (a a' : ℤ) (b b' n n' : ℚ) :
    om a b n - om a' b' n' = om (a - a') (b - b') (n - n') := by
  have h : om (a - a') (b - b') (n - n') + om a' b' n' = om a b n := by
    rw [om_add_om]
    exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩
  exact (eq_sub_of_add_eq h).symm

/-! ### The `(1,1)`-entries of a right ideal -/

/-- The ideal of `ℤ` consisting of the `(1,1)`-entries of the elements of a right ideal. -/
def diagIdeal (L : Ideal S) : Ideal ℤ where
  carrier := {a | ∃ b n : ℚ, om a b n ∈ L}
  add_mem' := by
    rintro a a' ⟨b, n, h⟩ ⟨b', n', h'⟩
    refine ⟨b + b', n + n', ?_⟩
    rw [← om_add_om]
    exact L.add_mem h h'
  zero_mem' := ⟨0, 0, by rw [om_zero]; exact L.zero_mem⟩
  smul_mem' c a := by
    rintro ⟨b, n, h⟩
    refine ⟨0, 0, ?_⟩
    have h2 := mul_mem_om h c 0 0
    rw [show ((a : ℚ)) * 0 + n * 0 = 0 by ring, show b * 0 = 0 by ring,
      show a * c = c • a from mul_comm _ _] at h2
    exact h2

theorem mem_diagIdeal {L : Ideal S} {a : ℤ} {b n : ℚ} (h : om a b n ∈ L) : a ∈ diagIdeal L :=
  ⟨b, n, h⟩

/-- Acting on `[[0, n], [0, b]]` just scales `(b, n)` by the `(2,2)` entry. -/
theorem mul_om_zero (r : S) (B N : ℚ) :
    r * om 0 B N = om 0 (B * r.unop.fst.2) (N * r.unop.fst.2) := by
  obtain ⟨a, b, n, rfl⟩ := exists_om r
  rw [om_mul_om]
  simp only [fst2_om]
  exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩

/-! ### Right ideals inside `V = [[0, ℚ], [0, ℚ]]` -/

/-- The `(b, n)`-coordinates of the elements `[[0, n], [0, b]]` of a left ideal of `S`.  It is a
`ℚ`-subspace of `ℚ²` because `S` acts on those elements through the `(2,2)`-entry. -/
def Vsub (L : Ideal S) : Submodule ℚ (ℚ × ℚ) where
  carrier := {p | om 0 p.1 p.2 ∈ L}
  add_mem' {p q} hp hq := by
    have h := L.add_mem hp hq
    rwa [om_add_om, zero_add] at h
  zero_mem' := by
    change om 0 0 0 ∈ L
    rw [om_zero]
    exact L.zero_mem
  smul_mem' c p hp := by
    have h := mul_mem_om hp 0 c 0
    change om 0 (c * p.1) (c * p.2) ∈ L
    rw [show c * p.1 = p.1 * c from mul_comm _ _, show c * p.2 = p.2 * c from mul_comm _ _]
    rw [show ((0 : ℤ) : ℚ) * 0 + p.2 * c = p.2 * c by ring, show (0 : ℤ) * 0 = 0 by ring] at h
    exact h

theorem mem_Vsub_iff {L : Ideal S} {p : ℚ × ℚ} : p ∈ Vsub L ↔ om 0 p.1 p.2 ∈ L := Iff.rfl

/-- `x ↦ ([[0,0],[0,b_x]], [[0,0],[0,n_x]])`, for a right ideal `L` inside `V`. -/
def vProj (L : Ideal S) (hL : ∀ x ∈ L, x.unop.fst.1 = 0) : ↥L →ₗ[S] S × S where
  toFun x := (om 0 (x : S).unop.fst.2 0, om 0 (x : S).unop.entry 0)
  map_add' x y := by
    have hb : ((x + y : ↥L) : S).unop.fst.2 = (x : S).unop.fst.2 + (y : S).unop.fst.2 := by
      rw [Submodule.coe_add, fst2_add]
    have hn : ((x + y : ↥L) : S).unop.entry = (x : S).unop.entry + (y : S).unop.entry := by
      rw [Submodule.coe_add, entry_add]
    refine Prod.ext ?_ ?_
    · change om 0 ((x + y : ↥L) : S).unop.fst.2 0 = om 0 _ 0 + om 0 _ 0
      rw [om_add_om, hb]
      exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩
    · change om 0 ((x + y : ↥L) : S).unop.entry 0 = om 0 _ 0 + om 0 _ 0
      rw [om_add_om, hn]
      exact om_eq_om_iff.mpr ⟨by ring, by ring, by ring⟩
  map_smul' r x := by
    have hx : (x : S).unop.fst.1 = 0 := hL _ x.property
    have hrx : ((r • x : ↥L) : S) = r * (x : S) := rfl
    refine Prod.ext ?_ ?_
    · change om 0 ((r • x : ↥L) : S).unop.fst.2 0 = r * om 0 ((x : S).unop.fst.2) 0
      rw [mul_om_zero, hrx, fst2_mul]
      exact om_eq_om_iff.mpr ⟨rfl, rfl, by ring⟩
    · change om 0 ((r • x : ↥L) : S).unop.entry 0 = r * om 0 ((x : S).unop.entry) 0
      rw [mul_om_zero, hrx, entry_mul, hx]
      exact om_eq_om_iff.mpr ⟨rfl, by push_cast; ring, by ring⟩

/-- `(y, z) ↦ [[0, n], [0, b]]`, where `(b, n)` is the projection into `L` of the pair of
`(2,2)`-entries of `y` and `z`. -/
def vRet (L : Ideal S) (P : (ℚ × ℚ) →ₗ[ℚ] ↥(Vsub L)) : S × S →ₗ[S] ↥L where
  toFun y := ⟨om 0 ((P (y.1.unop.fst.2, y.2.unop.fst.2) : ℚ × ℚ)).1
      ((P (y.1.unop.fst.2, y.2.unop.fst.2) : ℚ × ℚ)).2, (P _).property⟩
  map_add' y z := by
    have h : ((y + z).1.unop.fst.2, (y + z).2.unop.fst.2)
        = (y.1.unop.fst.2, y.2.unop.fst.2) + (z.1.unop.fst.2, z.2.unop.fst.2) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, fst2_add]; rfl
      · rw [Prod.snd_add, fst2_add]; rfl
    refine Subtype.ext ?_
    change om 0 _ _ = om 0 _ _ + om 0 _ _
    rw [om_add_om, h, map_add]
    exact om_eq_om_iff.mpr ⟨by ring, rfl, rfl⟩
  map_smul' r y := by
    have h : ((r • y).1.unop.fst.2, (r • y).2.unop.fst.2)
        = r.unop.fst.2 • (y.1.unop.fst.2, y.2.unop.fst.2) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.smul_fst, smul_eq_mul, fst2_mul]
        exact mul_comm _ _
      · rw [Prod.smul_snd, smul_eq_mul, fst2_mul]
        exact mul_comm _ _
    refine Subtype.ext ?_
    change om 0 _ _ = r * om 0 _ _
    rw [mul_om_zero, h, map_smul]
    exact om_eq_om_iff.mpr ⟨rfl, mul_comm _ _, mul_comm _ _⟩

/-- **A right ideal of `R_19` contained in `[[0, ℚ], [0, ℚ]]` is projective.**  It is a
`ℚ`-subspace of `ℚ²` — every `ℚ`-linear endomorphism of `V` is `S`-linear, because `S` acts on
`V` through its `(2,2)`-entry — hence a retract of `ℚ²`, and `ℚ²` is a retract of `S × S`. -/
theorem projective_of_subset_V (L : Ideal S) (hL : ∀ x ∈ L, x.unop.fst.1 = 0) :
    Module.Projective S ↥L := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Vsub L)
  refine Module.Projective.of_split (R := S) (M := S × S) (vProj L hL)
    (vRet L ((Vsub L).projectionOnto W hW)) ?_
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have hx : (x : S).unop.fst.1 = 0 := hL _ x.property
  have hxeq : om 0 (x : S).unop.fst.2 (x : S).unop.entry = (x : S) := by
    conv_rhs => rw [← om_unop (x : S)]
    rw [hx]
  have hmem : ((x : S).unop.fst.2, (x : S).unop.entry) ∈ Vsub L := by
    change om 0 _ _ ∈ L
    rw [hxeq]
    exact x.property
  have h1 : ((vProj L hL x).1.unop.fst.2, (vProj L hL x).2.unop.fst.2)
      = ((x : S).unop.fst.2, (x : S).unop.entry) := by
    refine Prod.ext ?_ ?_
    · change (om 0 ((x : S).unop.fst.2) 0).unop.fst.2 = _
      rw [fst2_om]
    · change (om 0 ((x : S).unop.entry) 0).unop.fst.2 = _
      rw [fst2_om]
  have h2 : (((Vsub L).projectionOnto W hW
        ((x : S).unop.fst.2, (x : S).unop.entry) : ↥(Vsub L)) : ℚ × ℚ)
      = ((x : S).unop.fst.2, (x : S).unop.entry) :=
    congrArg Subtype.val ((Vsub L).projectionOnto_apply_left hW ⟨_, hmem⟩)
  change om 0 _ _ = (x : S)
  rw [h1, h2]
  exact hxeq


/-! ### Right ideals meeting the `(1,1)` corner -/

/-- **Case `f = [[0,0],[0,1]] ∈ L`.**  Then `L = [[dℤ, ℚ], [0, ℚ]]`, and left multiplication by
`[[d, 0], [0, 1]]` is an isomorphism `S ≃ L`, so `L` is free of rank one. -/
theorem projective_of_mem_f (L : Ideal S) (d : ℤ) (hd0 : d ≠ 0) (hw : om d 0 0 ∈ L)
    (hfT : ∀ b : ℚ, om 0 b 0 ∈ L) (hdvd : ∀ (a : ℤ) (b n : ℚ), om a b n ∈ L → d ∣ a) :
    Module.Projective S ↥L := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hginj : Function.Injective (lm (R_19.mk d 1 0)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, b, n, rfl⟩ := exists_om x
    rw [lm_om, ← om_zero] at hx
    obtain ⟨h1, h2, h3⟩ := om_eq_om_iff.mp hx
    have hb : b = 0 := by linarith
    have ha : a = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hd0
      · exact h
    have hn : n = 0 := by
      have h4 : (d : ℚ) * n = 0 := by rw [hb] at h3; linarith
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h hdQ
      · exact h
    rw [ha, hb, hn, om_zero]
  have hrange : LinearMap.range (lm (R_19.mk d 1 0)) = L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, b, n, rfl⟩ := exists_om x
      rw [lm_om]
      have h1 : om (d * a) 0 ((d : ℚ) * n) ∈ L :=
        om_mem_of_eq (mul_mem_om hw a 0 n) rfl (by ring) (by ring)
      have h2 := L.add_mem h1 (hfT b)
      rw [om_add_om] at h2
      exact om_mem_of_eq h2 (by ring) (by ring) (by ring)
    · intro x hx
      obtain ⟨a, b, n, rfl⟩ := exists_om x
      obtain ⟨m, rfl⟩ := hdvd a b n hx
      refine ⟨om m b (n / d), ?_⟩
      rw [lm_om]
      refine om_eq_om_iff.mpr ⟨rfl, by ring, ?_⟩
      rw [zero_mul, add_zero]
      field_simp
  have hproj : Module.Projective S ↥(LinearMap.range (lm (R_19.mk d 1 0))) :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective _ hginj)
  rwa [hrange] at hproj

/-- **Case `f = [[0,0],[0,1]] ∉ L`.**  Then every element of `L` has zero `(2,2)`-entry, so
`L = [[dℤ, ℚ], [0, 0]]`, and left multiplication by `[[d, 0], [0, 0]]` is an isomorphism
`e·R_19 ≃ L`. -/
theorem projective_of_notMem_f (L : Ideal S) (d : ℤ) (hd0 : d ≠ 0) (hw : om d 0 0 ∈ L)
    (hb0 : ∀ (a : ℤ) (b n : ℚ), om a b n ∈ L → b = 0)
    (hdvd : ∀ (a : ℤ) (b n : ℚ), om a b n ∈ L → d ∣ a) :
    Module.Projective S ↥L := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  set g : ↥(eIdeal) →ₗ[S] S := (lm (R_19.mk d 0 0)).comp (eIdeal : Ideal S).subtype with hgdef
  have hgapp : ∀ y : ↥(eIdeal : Ideal S), g y = lm (R_19.mk d 0 0) (y : S) := fun _ ↦ rfl
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, n, hy'⟩ := mem_eIdeal_iff.mp y.property
    rw [hgapp y, hy', lm_om, ← om_zero] at hy
    obtain ⟨h1, -, h3⟩ := om_eq_om_iff.mp hy
    have ha : a = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hd0
      · exact h
    have hn : n = 0 := by
      have h4 : (d : ℚ) * n = 0 := by linarith [h3]
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h hdQ
      · exact h
    refine Subtype.ext ?_
    rw [hy', ha, hn, om_zero]
    rfl
  have hrange : LinearMap.range g = L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨a, n, hy'⟩ := mem_eIdeal_iff.mp y.property
      rw [hgapp y, hy', lm_om]
      exact om_mem_of_eq (mul_mem_om hw a 0 n) (by ring) (by ring) (by ring)
    · intro x hx
      obtain ⟨a, b, n, rfl⟩ := exists_om x
      have hbz : b = 0 := hb0 a b n hx
      subst hbz
      obtain ⟨m, rfl⟩ := hdvd a 0 n hx
      have hmem : om m 0 (n / d) ∈ (eIdeal : Ideal S) := mem_eIdeal_iff.mpr ⟨m, n / d, rfl⟩
      refine ⟨⟨om m 0 (n / d), hmem⟩, ?_⟩
      rw [hgapp ⟨om m 0 (n / d), hmem⟩]
      change lm (R_19.mk d 0 0) (om m 0 (n / d)) = _
      rw [lm_om]
      refine om_eq_om_iff.mpr ⟨rfl, by ring, ?_⟩
      rw [zero_mul, add_zero]
      field_simp
  have hE := projective_eIdeal
  have hproj : Module.Projective S ↥(LinearMap.range g) :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective _ hginj)
  rwa [hrange] at hproj

/-! ### Every right ideal of `R_19` is projective -/

/-- **`R_19` is right hereditary**: every left ideal of `S = R_19ᵐᵒᵖ` is projective.

Classification: let `dℤ` be the ideal of `(1,1)`-entries of `L`.

* `d = 0`: `L ⊆ [[0, ℚ], [0, ℚ]] ≅ ℚ²`, on which `S` acts through the `(2,2)`-entry, so `L` is a
  `ℚ`-subspace and a `ℚ`-linear retract of `ℚ²`, itself a retract of `S × S`.
* `d ≠ 0` and `[[0,0],[0,1]] ∈ L`: `L = [[dℤ, ℚ], [0, ℚ]] ≅ S`, free of rank one.
* `d ≠ 0` and `[[0,0],[0,1]] ∉ L`: every element of `L` has zero `(2,2)`-entry, and
  `L = [[dℤ, ℚ], [0, 0]] ≅ e·R_19`, a direct summand of `R_19`. -/
theorem projective_ideal (L : Ideal S) : Module.Projective S ↥L := by
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (diagIdeal L)
  have hdvd : ∀ (a : ℤ) (b n : ℚ), om a b n ∈ L → d ∣ a := by
    intro a b n h
    have hmem : a ∈ diagIdeal L := mem_diagIdeal h
    rw [hd] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  rcases eq_or_ne d 0 with rfl | hd0
  · refine projective_of_subset_V L fun x hx ↦ ?_
    have h : (0 : ℤ) ∣ x.unop.fst.1 := by
      refine hdvd x.unop.fst.1 x.unop.fst.2 x.unop.entry ?_
      rwa [om_unop]
    exact zero_dvd_iff.mp h
  · obtain ⟨b₀, n₀, hb₀⟩ : ∃ b n : ℚ, om d b n ∈ L := by
      have hmem : d ∈ diagIdeal L := by rw [hd]; exact Ideal.mem_span_singleton_self d
      exact hmem
    have hw : om d 0 0 ∈ L := by
      have h1 : om 0 b₀ n₀ ∈ L :=
        om_mem_of_eq (mul_mem_om hb₀ 0 1 0) (by ring) (by ring) (by ring)
      have h := L.sub_mem hb₀ h1
      rw [om_sub_om] at h
      exact om_mem_of_eq h (by ring) (by ring) (by ring)
    have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    have hq : ∀ q : ℚ, om 0 0 q ∈ L := fun q ↦
      om_mem_of_eq (mul_mem_om hw 0 0 (q / d)) (by ring) (by ring)
        (by rw [zero_mul, add_zero]; field_simp)
    by_cases hf : om 0 1 0 ∈ L
    · refine projective_of_mem_f L d hd0 hw (fun b ↦ ?_) hdvd
      exact om_mem_of_eq (mul_mem_om hf 0 b 0) (by ring) (by ring) (by ring)
    · refine projective_of_notMem_f L d hd0 hw (fun a b n hx ↦ ?_) hdvd
      by_contra hb
      have h1 : om 0 1 (n / b) ∈ L :=
        om_mem_of_eq (mul_mem_om hx 0 (1 / b) 0) (by ring) (by field_simp)
          (by rw [mul_zero, zero_add]; field_simp)
      have h3 := L.sub_mem h1 (hq (n / b))
      rw [om_sub_om] at h3
      exact hf (om_mem_of_eq h3 (by ring) (by ring) (by ring))

end R_19.Op

end DartLean
