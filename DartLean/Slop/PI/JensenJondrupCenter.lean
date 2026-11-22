module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Polynomial.ShiftField
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.RingTheorems.T_9
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_11
public import DartLean.Slop.RingTheorems.T_115
public import DartLean.Slop.RingTheorems.T_519
public import DartLean.Slop.RingTheorems.T_278
public import DartLean.Slop.RingTheorems.T_520

@[expose] public section

/-! # A left Artinian ring whose centre is `k ⋉ V` with `dim_k V = ∞` (Jensen–Jøndrup)

C. U. Jensen and S. Jøndrup, *Centres and fixed-point rings of artinian rings*, Math. Z. **130**
(1973), 189–197, Lemma 2.2, realise `k ⊕ V` (square-zero, `dim_k V` large) as the centre of an
Artinian ring.  We use a one-sided variant built on the shift endomorphism
`s : tᵢ ↦ tᵢ₊₁` of `K = ℚ(t₀, t₁, …)` (`DartLean/Slop/Polynomial/ShiftField.lean`):

  `R = { [[a, b, c], [0, s a, 0], [0, 0, a]] : a b c ∈ K } ⊆ M₃(K)`,

i.e. `K ⊕ Ku ⊕ Kv` with `u a = s(a) u`, `v a = a v`, `u² = v² = uv = vu = 0`.

* `R` is **left Artinian**: left multiplication by `diag(a, s a, a)` makes `R` a `3`-dimensional
  `K`-vector space whose `K`-subspaces include all left ideals.
* `Z(R) = { a·1 + c·v : s a = a }`; its diagonal part lies in `s(K) = ℚ(t₁, t₂, …)`, over which
  `K` is infinite-dimensional (`linearIndependent_shiftX_pow`).  So the square-zero ideal
  `N = K v` of `Z(R)` is not finitely generated, it is the socle of `Z(R)`, and the lines
  `Z(R)·(t₀ⁿ v)` form an infinite independent family of ideals.

Consequently `MP_10` fails for `P_63, P_64, P_85, P_86, P_87, P_99, P_103, P_170`. -/

universe u

namespace DartLean

namespace JensenJondrupCenter

/-- `K = ℚ(t₀, t₁, …)`. -/
abbrev K : Type u := ShiftField.{u}

/-- The ring `R ⊆ M₃(K)`. -/
def JJ : Subring (Matrix (Fin 3) (Fin 3) K.{u}) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 2 = 0 ∧
    M 1 1 = shiftHom (M 0 0) ∧ M 2 2 = M 0 0}
  mul_mem' := by
    rintro M N ⟨h10, h20, h21, h12, h11, h22⟩ ⟨g10, g20, g21, g12, g11, g22⟩
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, h12, h11,
      h22, g10, g20, g21, g12, g11, g22]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [map_mul]
  one_mem' := by simp
  add_mem' := by
    rintro M N ⟨h10, h20, h21, h12, h11, h22⟩ ⟨g10, g20, g21, g12, g11, g22⟩
    simp [h10, h20, h21, h12, h11, h22, g10, g20, g21, g12, g11, g22, map_add]
  zero_mem' := by simp
  neg_mem' := by
    rintro M ⟨h10, h20, h21, h12, h11, h22⟩
    simp [h10, h20, h21, h12, h11, h22, map_neg]

/-- The witness ring. -/
abbrev R : Type u := ↥JJ.{u}

variable (x y : R.{u})

theorem mem (x : R.{u}) : x.val 1 0 = 0 ∧ x.val 2 0 = 0 ∧ x.val 2 1 = 0 ∧ x.val 1 2 = 0 ∧
    x.val 1 1 = shiftHom (x.val 0 0) ∧ x.val 2 2 = x.val 0 0 := x.property

theorem ext' {x y : R.{u}} (h0 : x.val 0 0 = y.val 0 0) (h1 : x.val 0 1 = y.val 0 1)
    (h2 : x.val 0 2 = y.val 0 2) : x = y := by
  obtain ⟨a10, a20, a21, a12, a11, a22⟩ := mem x
  obtain ⟨b10, b20, b21, b12, b11, b22⟩ := mem y
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

theorem mul_00 : (x * y).val 0 0 = x.val 0 0 * y.val 0 0 := by
  obtain ⟨a10, a20, a21, a12, a11, a22⟩ := mem x
  obtain ⟨b10, b20, b21, b12, b11, b22⟩ := mem y
  simp [Matrix.mul_apply, Fin.sum_univ_three, b10, b20]

theorem mul_01 : (x * y).val 0 1 = x.val 0 0 * y.val 0 1 + x.val 0 1 * shiftHom (y.val 0 0) := by
  obtain ⟨b10, b20, b21, b12, b11, b22⟩ := mem y
  simp [Matrix.mul_apply, Fin.sum_univ_three, b21, b11]

theorem mul_02 : (x * y).val 0 2 = x.val 0 0 * y.val 0 2 + x.val 0 2 * y.val 0 0 := by
  obtain ⟨b10, b20, b21, b12, b11, b22⟩ := mem y
  simp [Matrix.mul_apply, Fin.sum_univ_three, b12, b22]

/-- `[[a, b, c], [0, s a, 0], [0, 0, a]]`. -/
noncomputable def mk (a b c : K.{u}) : R.{u} :=
  ⟨!![a, b, c; 0, shiftHom a, 0; 0, 0, a], by simp [JJ]⟩

@[simp] theorem mk_00 (a b c : K.{u}) : (mk a b c).val 0 0 = a := rfl
@[simp] theorem mk_01 (a b c : K.{u}) : (mk a b c).val 0 1 = b := rfl
@[simp] theorem mk_02 (a b c : K.{u}) : (mk a b c).val 0 2 = c := rfl

@[simp] theorem one_00 : (1 : R.{u}).val 0 0 = 1 := rfl
@[simp] theorem one_01 : (1 : R.{u}).val 0 1 = 0 := rfl
@[simp] theorem one_02 : (1 : R.{u}).val 0 2 = 0 := rfl
@[simp] theorem zero_ij (i j : Fin 3) : (0 : R.{u}).val i j = 0 := rfl
@[simp] theorem add_ij (i j : Fin 3) : (x + y).val i j = x.val i j + y.val i j := rfl

/-- The diagonal embedding `a ↦ diag(a, s a, a)`. -/
noncomputable def ι : K.{u} →+* R.{u} where
  toFun a := mk a 0 0
  map_one' := ext' (by simp) (by simp) (by simp)
  map_mul' a b := ext' (by simp [mul_00]) (by simp [mul_01]) (by simp [mul_02])
  map_zero' := ext' (by simp) (by simp) (by simp)
  map_add' a b := ext' (by simp) (by simp) (by simp)

/-! ### `R` is left Artinian -/

theorem isArtinianRing_R : IsArtinianRing R.{u} := by
  let _ : Module K.{u} R.{u} := Module.compHom R.{u} ι
  have : IsScalarTower K.{u} R.{u} R.{u} := ⟨fun a x y => mul_assoc (ι a) x y⟩
  let L : R.{u} →ₗ[K.{u}] K.{u} × K.{u} × K.{u} :=
    { toFun x := (x.val 0 0, x.val 0 1, x.val 0 2)
      map_add' x y := by simp
      map_smul' a x := by
        change ((ι a * x).val 0 0, (ι a * x).val 0 1, (ι a * x).val 0 2) = _
        simp [mul_00, mul_01, mul_02, ι] }
  have hL : Function.Injective L := fun x y h => by
    have h' : (x.val 0 0, x.val 0 1, x.val 0 2) = (y.val 0 0, y.val 0 1, y.val 0 2) := h
    simp only [Prod.mk.injEq] at h'
    exact ext' h'.1 h'.2.1 h'.2.2
  have : IsArtinian K.{u} R.{u} := isArtinian_of_injective L hL
  exact isArtinian_of_tower K.{u} this

/-! ### The centre -/

theorem exists_shift_ne : ∃ t : K.{u}, shiftHom t ≠ t := by
  by_contra h
  push Not at h
  exact shiftHom_not_surjective fun y => ⟨y, h y⟩

theorem center_01 {x : R.{u}} (hx : x ∈ Subring.center R.{u}) : x.val 0 1 = 0 := by
  obtain ⟨t, ht⟩ := exists_shift_ne.{u}
  have h := congrArg (fun z : R.{u} => z.val 0 1) ((Subring.mem_center_iff.mp hx) (ι t))
  simp only [mul_01, ι, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mk_00, mk_01,
    zero_mul, add_zero, mul_zero, zero_add] at h
  have : x.val 0 1 * (shiftHom t - t) = 0 := by rw [mul_sub, ← h]; ring
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ht)

theorem center_00 {x : R.{u}} (hx : x ∈ Subring.center R.{u}) :
    shiftHom (x.val 0 0) = x.val 0 0 := by
  have h := congrArg (fun z : R.{u} => z.val 0 1) ((Subring.mem_center_iff.mp hx) (mk 0 1 0))
  simpa [mul_01] using h

theorem mk_mem_center {a : K.{u}} (ha : shiftHom a = a) (c : K.{u}) :
    mk a 0 c ∈ Subring.center R.{u} := by
  refine Subring.mem_center_iff.mpr fun g => ext' ?_ ?_ ?_
  · simp [mul_00, mul_comm]
  · simp [mul_01, ha, mul_comm]
  · simp [mul_02]; ring

/-! ### Working inside `Z = Z(R)` -/

/-- The centre `Z(R)`. -/
abbrev Z : Type u := ↥(Subring.center R.{u})

-- `R` is not a division ring; trying `Subring.instField` on `Z` costs a slow failed unification.
attribute [-instance] Subring.instField

/-- The diagonal coordinate `Z → K`. -/
def π (z : Z.{u}) : K.{u} := (z : R.{u}).val 0 0

/-- The `v`-coordinate `Z → K`. -/
def θ (z : Z.{u}) : K.{u} := (z : R.{u}).val 0 2

theorem Z_ext {z w : Z.{u}} (h0 : π z = π w) (h2 : θ z = θ w) : z = w :=
  Subtype.ext (ext' h0 (by rw [center_01 z.property, center_01 w.property]) h2)

@[simp] theorem π_mul (z w : Z.{u}) : π (z * w) = π z * π w := mul_00 _ _
@[simp] theorem θ_mul (z w : Z.{u}) : θ (z * w) = π z * θ w + θ z * π w := mul_02 _ _
@[simp] theorem π_add (z w : Z.{u}) : π (z + w) = π z + π w := rfl
@[simp] theorem θ_add (z w : Z.{u}) : θ (z + w) = θ z + θ w := rfl
@[simp] theorem π_zero : π (0 : Z.{u}) = 0 := rfl
@[simp] theorem θ_zero : θ (0 : Z.{u}) = 0 := rfl
@[simp] theorem π_one : π (1 : Z.{u}) = 1 := rfl
@[simp] theorem θ_one : θ (1 : Z.{u}) = 0 := rfl
@[simp] theorem π_smul (z w : Z.{u}) : π (z • w) = π z * π w := mul_00 _ _
@[simp] theorem θ_smul (z w : Z.{u}) : θ (z • w) = π z * θ w + θ z * π w := mul_02 _ _

theorem π_mem_shiftSub (z : Z.{u}) : π z ∈ ShiftSub.{u} :=
  ⟨π z, center_00 z.property⟩

/-- `a·1 + c·v ∈ Z` for `s a = a`. -/
noncomputable def mkZ {a : K.{u}} (ha : shiftHom a = a) (c : K.{u}) : Z.{u} := ⟨mk a 0 c, mk_mem_center ha c⟩

@[simp] theorem π_mkZ {a : K.{u}} (ha : shiftHom a = a) (c : K.{u}) : π (mkZ ha c) = a := rfl
@[simp] theorem θ_mkZ {a : K.{u}} (ha : shiftHom a = a) (c : K.{u}) : θ (mkZ ha c) = c := rfl

/-- `c·v ∈ Z`. -/
noncomputable def vZ (c : K.{u}) : Z.{u} := mkZ (map_zero shiftHom) c

@[simp] theorem π_vZ (c : K.{u}) : π (vZ c) = 0 := rfl
@[simp] theorem θ_vZ (c : K.{u}) : θ (vZ c) = c := rfl

theorem isUnit_of_π_ne_zero {z : Z.{u}} (hz : π z ≠ 0) : IsUnit z := by
  have ha : shiftHom (π z)⁻¹ = (π z)⁻¹ := by rw [map_inv₀, show shiftHom (π z) = π z from
    center_00 z.property]
  refine isUnit_iff_exists_inv.mpr ⟨mkZ ha (-((π z)⁻¹ * (π z)⁻¹ * θ z)), Z_ext ?_ ?_⟩
  · simp [hz]
  · simp; field_simp; ring

/-! ### Ideals of `Z` inside `K v` -/

/-- For an `s(K)`-subspace `G ⊆ K`, the ideal `{c v : c ∈ G}` of `Z`. -/
def Q (G : Submodule ShiftSub.{u} K.{u}) : Ideal Z.{u} where
  carrier := {z | π z = 0 ∧ θ z ∈ G}
  add_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    exact ⟨by simp [ha0, hb0], by simpa using G.add_mem ha hb⟩
  zero_mem' := ⟨rfl, G.zero_mem⟩
  smul_mem' := by
    rintro c z ⟨hz0, hz⟩
    refine ⟨by simp [hz0], ?_⟩
    simp only [θ_smul, hz0, mul_zero, add_zero]
    exact G.smul_mem ⟨π c, π_mem_shiftSub c⟩ hz

theorem mem_Q {G : Submodule ShiftSub.{u} K.{u}} {z : Z.{u}} :
    z ∈ Q G ↔ π z = 0 ∧ θ z ∈ G := Iff.rfl

theorem vZ_mem_Q {G : Submodule ShiftSub.{u} K.{u}} {c : K.{u}} (hc : c ∈ G) : vZ c ∈ Q G :=
  ⟨rfl, hc⟩

/-- **`N = K v` is not a finitely generated ideal of `Z`**: its generators would span `K` over
`s(K)`, contradicting `[K : s(K)] = ∞`. -/
theorem not_fg_N : ¬ (Q.{u} ⊤).FG := by
  rintro ⟨S, hS⟩
  apply not_finiteDimensional_shiftField.{u}
  let G : Submodule ShiftSub.{u} K.{u} := Submodule.span ShiftSub.{u} (θ '' (S : Set Z.{u}))
  have hle : Ideal.span (S : Set Z.{u}) ≤ Q G := by
    refine Ideal.span_le.mpr fun z hz => ⟨?_, Submodule.subset_span ⟨z, hz, rfl⟩⟩
    have : z ∈ Q.{u} ⊤ := hS ▸ Submodule.subset_span hz
    exact this.1
  rw [hS] at hle
  have htop : G = ⊤ := eq_top_iff.mpr fun c _ => (hle (vZ_mem_Q Submodule.mem_top)).2
  exact Module.finite_def.mpr (htop ▸ Submodule.fg_span (S.finite_toSet.image θ))

/-- The generators `t₀ⁿ v`. -/
noncomputable def w (n : ℕ) : Z.{u} := vZ (shiftX.{u} ^ n)

/-- **`Z(R)` has infinite uniform dimension**: the principal ideals `Z·(t₀ⁿ v)` are independent,
because `1, t₀, t₀², …` are linearly independent over `s(K) ⊇ π(Z)`. -/
theorem not_P_85_Z : ¬ P_85.left Z.{u} := by
  have hli := linearIndependent_shiftX_pow.{u}
  have hind := hli.iSupIndep_span_singleton
  intro h
  refine h ⟨fun n => Submodule.span Z.{u} {w n}, fun n => ?_, ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    intro h0
    have := congrArg θ h0
    simp only [w, θ_vZ, θ_zero] at this
    exact hli.ne_zero n this
  · rw [iSupIndep_def] at hind ⊢
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h1 : (⨆ j, ⨆ (_ : j ≠ i), Submodule.span Z.{u} {w j}) ≤
        Q (⨆ j, ⨆ (_ : j ≠ i), ShiftSub.{u} ∙ shiftX.{u} ^ j) :=
      iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨rfl, (le_iSup₂ (f := fun j (_ : j ≠ i) => ShiftSub.{u} ∙ shiftX.{u} ^ j) j hj)
          (Submodule.mem_span_singleton_self _)⟩
    have h2 := (h1 hx').2
    have h3 : θ (a • w i) ∈ ShiftSub.{u} ∙ shiftX.{u} ^ i := by
      simp only [w, θ_smul, θ_vZ, π_vZ, mul_zero, add_zero]
      exact Submodule.mem_span_singleton.mpr ⟨⟨π a, π_mem_shiftSub a⟩, rfl⟩
    have h4 := Submodule.disjoint_def.mp (hind i) _ h3 h2
    exact Z_ext (by simp [w]) (by simpa using h4)

/-- **`Z(R)` is not coherent**: `Z·v` is finitely generated but `ann_Z(v) = N` is not. -/
theorem not_P_87_Z : ¬ P_87.left Z.{u} := by
  intro h
  set v : Z.{u} := vZ 1 with hv
  have hfp := h (Ideal.span {v}) (Submodule.fg_span_singleton v)
  let f : Z.{u} →ₗ[Z.{u}] Ideal.span {v} :=
    LinearMap.toSpanSingleton Z.{u} _ ⟨v, Ideal.mem_span_singleton_self v⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, rfl⟩
  have hker : LinearMap.ker f = Q ⊤ := by
    ext z
    rw [LinearMap.mem_ker, mem_Q]
    constructor
    · intro hz
      have := congrArg (fun y : Ideal.span {v} => θ y.val) hz
      simp only [f, LinearMap.toSpanSingleton_apply, SetLike.mk_smul_mk, θ_smul, hv, θ_vZ,
        π_vZ, mul_zero, add_zero, mul_one, ZeroMemClass.coe_zero, θ_zero] at this
      exact ⟨this, Submodule.mem_top⟩
    · rintro ⟨hz, -⟩
      exact Subtype.ext (Z_ext (by simp [f, hv, hz]) (by simp [f, hv, hz]))
  exact not_fg_N (hker ▸ Module.FinitePresentation.fg_ker f hf)

/-- **The socle of `Z(R)` is `N = K v`.** -/
theorem socle_Z : Ring.socle Z.{u} = Q ⊤ := by
  rw [socle_eq_sSup_atoms]
  apply le_antisymm
  · refine sSup_le fun I hI => ?_
    by_contra hle
    obtain ⟨x, hxI, hxN⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    have hx0 : π x ≠ 0 := fun h0 => hxN ⟨h0, Submodule.mem_top⟩
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hxI (isUnit_of_π_ne_zero hx0)
    have hN : Q.{u} ⊤ < ⊤ := lt_top_iff_ne_top.mpr fun h => by
      have : (1 : Z.{u}) ∈ Q.{u} ⊤ := h ▸ Submodule.mem_top
      simpa using this.1
    have hbot := (show IsAtom (⊤ : Ideal Z.{u}) from htop ▸ hI).2 _ hN
    have hv : vZ 1 ∈ Q.{u} ⊤ := vZ_mem_Q Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at hv
    simpa using congrArg θ hv
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem _
    suffices hat : IsAtom (Ideal.span {x}) from
      (le_sSup (s := {p : Ideal Z.{u} | IsAtom p}) hat) (Ideal.mem_span_singleton_self x)
    refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0, fun J hJ => ?_⟩
    by_contra hJ0
    obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.le hyJ)
    have hx1 : π x = 0 := (mem_Q.mp hx).1
    have ha : π a ≠ 0 := by
      intro ha
      apply hy0
      refine Z_ext (by simp [ha, hx1]) (by simp [ha, hx1])
    obtain ⟨u, hu⟩ := isUnit_of_π_ne_zero ha
    have hxJ : x ∈ J := by
      have : x = (↑u⁻¹ : Z.{u}) * (a * x) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact J.mul_mem_left _ hyJ
    exact hJ.not_ge ((Ideal.span_singleton_le_iff_mem J).mpr hxJ)

theorem not_P_99_Z : ¬ P_99.left Z.{u} := fun h => not_fg_N (socle_Z.{u} ▸ h)

theorem not_P_86_Z : ¬ P_86.left Z.{u} := fun h => not_P_85_Z h.1
theorem not_P_64_Z : ¬ P_64.left Z.{u} := fun h => not_P_86_Z (T_10 h)
theorem not_P_63_Z : ¬ P_63.left Z.{u} := fun h => not_P_64_Z (T_9 h)
theorem not_P_103_Z : ¬ P_103.left Z.{u} := fun h => not_P_85_Z (T_278 h)
theorem not_P_170_Z : ¬ P_170.left Z.{u} := fun h => not_P_85_Z (T_520 h)

/-! ### Upstairs: `R` has all eight properties -/

theorem P_63_left_R : P_63.left R.{u} := isArtinianRing_R
theorem P_64_left_R : P_64.left R.{u} := T_9 P_63_left_R
theorem P_86_left_R : P_86.left R.{u} := T_10 P_64_left_R
theorem P_85_left_R : P_85.left R.{u} := P_86_left_R.1
theorem P_87_left_R : P_87.left R.{u} := T_11 P_64_left_R
theorem P_99_left_R : P_99.left R.{u} := T_115 P_85_left_R
theorem P_103_left_R : P_103.left R.{u} :=
  have : IsArtinianRing R.{u} := isArtinianRing_R
  P_103_left_of_isArtinianRing R.{u}
theorem P_170_left_R : P_170.left R.{u} := T_519 P_63_left_R

/-- **Generic `MP_10` refutation** from the Jensen–Jøndrup-type ring `R`. -/
theorem not_MP_10_of {P : RingProperty.{u}} (h1 : P.left R.{u}) (h2 : ¬ P.left Z.{u}) :
    ¬ MP_10.{u} P := fun h => h2 (h h1)

end JensenJondrupCenter

end DartLean
