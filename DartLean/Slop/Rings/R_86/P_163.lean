module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_86.Def
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace DartLean

open MvPolynomial Matrix

/-! # `RING_000086` is involutive (`PROP_000163`)

DART records `RING_000086 × PROP_000163` as **true** with no reason and no citation, and the value
is correct: the involution is stated by Bergman himself, in an unnumbered Remark at the end of §2
(p. 7) of *Some examples of non-compressible rings*, Comm. Algebra **12** (1984) 1–8
(`CITE_000132`):

> If we let `*` denote the `k`-algebra automorphism of `K` taking `t` to `t` and the `x_{ij}` to
> the entries of the inverse transpose matrix `ᵗX⁻¹`, then … `X* = X⁻¹`, and hence `E* = E`.  One
> deduces that `R` is a `*`-subring of `M₂(K)`, in particular, it is a ring with involution.

Concretely: `σ` is the `ℚ`-algebra automorphism of `K = ℚ(t, x_{ij})` with `σ(t) = t` and
`σ(X) = (Xᵀ)⁻¹` — note **inverse** transpose, not transpose — and the involution on matrices is
`A* = σ(A)ᵀ` (`st` below), an anti-automorphism.  Then

* `X* = σ(X)ᵀ = ((Xᵀ)⁻¹)ᵀ = X⁻¹` and `(X⁻¹)* = X`, while `P₀* = P₀` since `P₀ = [[I,0],[0,0]]` has
  entries `0, 1`; hence `E* = (X⁻¹ P₀ X)* = X* P₀* (X⁻¹)* = X⁻¹ P₀ X = E`;
* blockwise `E* = E` says exactly `(E_{pq})* = E_{qp}`, and `σ(t) = t` gives
  `(t E_{pq})* = t E_{qp}`, so `*` permutes the generating set of `R = ℚ⟨E_{pq}, t E_{pq}⟩`.

## Constructing `σ`: the localization away from `det X`

The one nontrivial step is producing `σ` at all.  The substitution
`t ↦ t`, `x_{ij} ↦ ((Xᵀ)⁻¹)_{ij}` is a ring hom `ℚ[t, x_{ij}] →+* K`, and `IsFractionRing.lift`
turns it into `K →+* K` **given injectivity** — but the only left inverse of that substitution is
`σ` itself, so the usual "compose with a left inverse on polynomials" trick (`qsub86_injective` in
`Def.lean`, `sigmaP_86_injective` in `P_107.lean`) is circular here.

The circularity is broken by factoring the substitution through the localization
`A = ℚ[t, x_{ij}][1/det X]` (`A_86`), where the inverse transpose of the generic matrix *lives*:

1. `sub_86 : ℚ[t, x] →+* A` sends `t ↦ t`, `x_{ij} ↦ ((X_Aᵀ)⁻¹)_{ij}`, and `sub_86 (det X)` is the
   determinant of an invertible matrix, hence a unit of `A`, so it extends to `sigA_86 : A →+* A`.
2. `sigA_86 ∘ sigA_86 = id` — on the generators this is
   `((X_Aᵀ)⁻¹)ᵀ⁻¹ = ((X_Aᵀ)ᵀ)⁻¹⁻¹ = X_A` (`Matrix.transpose_nonsing_inv`,
   `Matrix.nonsing_inv_nonsing_inv`).  **This is where injectivity comes from, for free.**
3. `A ↪ K` (`jA_86`, injective because `ℚ[t,x] ↪ K` is), so
   `sub_86` followed by `A ↪ K` is injective and `IsFractionRing.lift` produces `σ = sigma_86`.
4. `σ ∘ jA_86 = jA_86 ∘ sigA_86` (both are ring homs out of a localization, so it is enough to
   check on `ℚ[t,x]`), and that transports `sigA_86 ∘ sigA_86 = id` to `σ ∘ σ = id`.
-/

namespace R_86

/-! ### A generic matrix lemma -/

theorem map_nonsing_inv_86 {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix n n R) (h : IsUnit M.det) : M⁻¹.map f = (M.map f)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ h, Matrix.map_one f (map_zero f) (map_one f)]

/-! ### The localization `A = ℚ[t, x_{ij}][1/det X]` -/

/-- `det X`, as a polynomial. -/
noncomputable def D_86 : Poly_86 := XP_86.det

theorem D_86_ne_zero : D_86 ≠ 0 := XP_86_det_ne_zero

/-- `A = ℚ[t, x_{ij}][1/det X]`, the localization in which `X⁻¹` has entries. -/
abbrev A_86 : Type := Localization.Away D_86

/-- `ℚ[t, x_{ij}] → A`. -/
noncomputable abbrev iA_86 : Poly_86 →+* A_86 := algebraMap Poly_86 A_86

theorem iA_86_injective : Function.Injective iA_86 :=
  IsLocalization.injective A_86 (powers_le_nonZeroDivisors_of_noZeroDivisors D_86_ne_zero)

/-- The generic matrix over `A`. -/
noncomputable def XA_86 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A_86 := XP_86.map iA_86

theorem XA_86_det : XA_86.det = iA_86 D_86 := by
  change XA_86.det = iA_86 XP_86.det
  rw [RingHom.map_det]
  rfl

theorem XA_86_isUnit_det : IsUnit XA_86.det := by
  rw [XA_86_det]
  exact IsLocalization.Away.algebraMap_isUnit D_86

theorem XA_86_transpose_isUnit_det : IsUnit (XA_86ᵀ).det := by
  rw [Matrix.det_transpose]
  exact XA_86_isUnit_det

/-! ### The substitution `t ↦ t`, `x_{ij} ↦ ((Xᵀ)⁻¹)_{ij}` -/

/-- Bergman's substitution, landing in `A`. -/
noncomputable def sub_86 : Poly_86 →+* A_86 :=
  MvPolynomial.eval₂Hom (iA_86.comp (MvPolynomial.C : ℚ →+* Poly_86))
    fun v => match v with
      | none => iA_86 (X none)
      | some ij => (XA_86ᵀ)⁻¹ ij.1 ij.2

@[simp] theorem sub_86_C (r : ℚ) : sub_86 (C r) = iA_86 (C r) := by
  simp [sub_86]

@[simp] theorem sub_86_X_none : sub_86 (X none) = iA_86 (X none) := by
  simp [sub_86]

@[simp] theorem sub_86_X_some (ij : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :
    sub_86 (X (some ij)) = (XA_86ᵀ)⁻¹ ij.1 ij.2 := by
  simp [sub_86]

theorem map_sub_86_XP : XP_86.map sub_86 = (XA_86ᵀ)⁻¹ := by
  ext i j
  change sub_86 (X (some (i, j))) = _
  exact sub_86_X_some (i, j)

theorem sub_86_D : sub_86 D_86 = ((XA_86ᵀ)⁻¹).det := by
  change sub_86 XP_86.det = _
  rw [RingHom.map_det, show sub_86.mapMatrix XP_86 = XP_86.map sub_86 from rfl, map_sub_86_XP]

theorem sub_86_D_isUnit : IsUnit (sub_86 D_86) := by
  rw [sub_86_D]
  exact Matrix.isUnit_nonsing_inv_det _ XA_86_transpose_isUnit_det

/-- **`σ` on `A`.** -/
noncomputable def sigA_86 : A_86 →+* A_86 := IsLocalization.Away.lift D_86 sub_86_D_isUnit

@[simp] theorem sigA_86_iA (p : Poly_86) : sigA_86 (iA_86 p) = sub_86 p :=
  IsLocalization.Away.lift_eq _ _ _

theorem map_sigA_86_XA : XA_86.map sigA_86 = (XA_86ᵀ)⁻¹ := by
  ext i j
  change sigA_86 (iA_86 (X (some (i, j)))) = _
  rw [sigA_86_iA, sub_86_X_some]

/-- The heart of the construction: `σ` applied to `(Xᵀ)⁻¹` returns `X`, because
`(((Xᵀ)⁻¹)ᵀ)⁻¹ = ((Xᵀ)ᵀ)⁻¹⁻¹ = X`. -/
theorem map_sigA_86_inv_transpose : ((XA_86ᵀ)⁻¹).map sigA_86 = XA_86 := by
  rw [map_nonsing_inv_86 sigA_86 _ XA_86_transpose_isUnit_det, Matrix.transpose_map,
    map_sigA_86_XA, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.nonsing_inv_nonsing_inv _ XA_86_isUnit_det]

theorem sigA_86_comp_self : sigA_86.comp sigA_86 = RingHom.id A_86 := by
  refine IsLocalization.ringHom_ext (Submonoid.powers D_86) ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp
  · match v with
    | none => simp
    | some ij =>
        change sigA_86 (sigA_86 (iA_86 (X (some ij)))) = iA_86 (X (some ij))
        rw [sigA_86_iA, sub_86_X_some]
        exact congrFun (congrFun map_sigA_86_inv_transpose ij.1) ij.2

theorem sigA_86_involutive (a : A_86) : sigA_86 (sigA_86 a) = a :=
  RingHom.congr_fun sigA_86_comp_self a

theorem sigA_86_injective : Function.Injective sigA_86 :=
  Function.LeftInverse.injective sigA_86_involutive

theorem sub_86_injective : Function.Injective sub_86 := fun a b hab => by
  refine iA_86_injective (sigA_86_injective ?_)
  rw [sigA_86_iA, sigA_86_iA, hab]

/-! ### `A ↪ K` -/

theorem X_86_det_eq : X_86.det = algebraMap Poly_86 K_86 D_86 := by
  change X_86.det = algebraMap Poly_86 K_86 XP_86.det
  rw [X_86, RingHom.map_det]
  rfl

theorem D_86_isUnit_K : IsUnit (algebraMap Poly_86 K_86 D_86) := by
  rw [← X_86_det_eq]
  exact X_86_isUnit_det

/-- The inclusion `A = ℚ[t,x][1/det X] ↪ K = ℚ(t, x)`. -/
noncomputable def jA_86 : A_86 →+* K_86 := IsLocalization.Away.lift D_86 D_86_isUnit_K

@[simp] theorem jA_86_iA (p : Poly_86) : jA_86 (iA_86 p) = algebraMap Poly_86 K_86 p :=
  IsLocalization.Away.lift_eq _ _ _

theorem jA_86_injective : Function.Injective jA_86 := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D_86) jA_86]
  intro a b
  rw [jA_86_iA, jA_86_iA]
  exact ⟨fun h => congrArg _ (iA_86_injective h),
    fun h => congrArg _ (IsFractionRing.injective Poly_86 K_86 h)⟩

theorem map_jA_86_XA : XA_86.map jA_86 = X_86 := by
  ext i j
  change jA_86 (iA_86 (X (some (i, j)))) = _
  rw [jA_86_iA]
  rfl

/-! ### `σ` on `K` -/

/-- Bergman's substitution, as a map `ℚ[t, x_{ij}] →+* K`. -/
noncomputable def subK_86 : Poly_86 →+* K_86 := jA_86.comp sub_86

theorem subK_86_injective : Function.Injective subK_86 := fun _ _ hab =>
  sub_86_injective (jA_86_injective hab)

/-- **`σ : K → K`**, the `ℚ`-algebra automorphism of `K = ℚ(t, x_{ij})` fixing `t` and sending the
generic matrix `X` to `(Xᵀ)⁻¹`. -/
noncomputable def sigma_86 : K_86 →+* K_86 := IsFractionRing.lift subK_86_injective

@[simp] theorem sigma_86_algebraMap (p : Poly_86) :
    sigma_86 (algebraMap Poly_86 K_86 p) = jA_86 (sub_86 p) :=
  IsFractionRing.lift_algebraMap _ _

theorem sigma_86_comp_jA : sigma_86.comp jA_86 = jA_86.comp sigA_86 := by
  refine IsLocalization.ringHom_ext (Submonoid.powers D_86) (RingHom.ext fun p => ?_)
  change sigma_86 (jA_86 (iA_86 p)) = jA_86 (sigA_86 (iA_86 p))
  rw [jA_86_iA, sigma_86_algebraMap, sigA_86_iA]

theorem sigma_86_involutive (a : K_86) : sigma_86 (sigma_86 a) = a := by
  have h : sigma_86.comp sigma_86 = RingHom.id K_86 := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors Poly_86) (RingHom.ext fun p => ?_)
    change sigma_86 (sigma_86 (algebraMap Poly_86 K_86 p)) = algebraMap Poly_86 K_86 p
    have h2 : sigma_86 (jA_86 (sub_86 p)) = jA_86 (sigA_86 (sub_86 p)) :=
      RingHom.congr_fun sigma_86_comp_jA (sub_86 p)
    rw [sigma_86_algebraMap, h2, ← sigA_86_iA p, sigA_86_involutive, jA_86_iA]
  exact RingHom.congr_fun h a

theorem sigma_86_t : sigma_86 t_86 = t_86 := by
  rw [t_86, sigma_86_algebraMap, sub_86_X_none, jA_86_iA]

/-- **`σ(X) = (Xᵀ)⁻¹`.** -/
theorem map_sigma_86_X_86 : X_86.map sigma_86 = (X_86ᵀ)⁻¹ := by
  have h1 : X_86.map sigma_86 = ((XA_86ᵀ)⁻¹).map jA_86 := by
    ext i j
    change sigma_86 (algebraMap Poly_86 K_86 (X (some (i, j)))) = _
    rw [sigma_86_algebraMap, sub_86_X_some]
    rfl
  rw [h1, map_nonsing_inv_86 jA_86 _ XA_86_transpose_isUnit_det, Matrix.transpose_map, map_jA_86_XA]

/-! ### The involution `A ↦ σ(A)ᵀ` on matrices -/

/-- Bergman's involution on matrices over `K`: `A* = σ(A)ᵀ`. -/
noncomputable def st {n : Type*} (M : Matrix n n K_86) : Matrix n n K_86 := (M.map sigma_86)ᵀ

theorem st_apply {n : Type*} (M : Matrix n n K_86) (i j : n) : st M i j = sigma_86 (M j i) := rfl

theorem st_st {n : Type*} (M : Matrix n n K_86) : st (st M) = M := by
  ext i j
  rw [st_apply, st_apply, sigma_86_involutive]

theorem st_add {n : Type*} (M N : Matrix n n K_86) : st (M + N) = st M + st N := by
  ext i j
  simp [st_apply]

theorem st_mul {n : Type*} [Fintype n] (M N : Matrix n n K_86) : st (M * N) = st N * st M := by
  rw [st, st, st, Matrix.map_mul (f := sigma_86), Matrix.transpose_mul]

theorem st_smul {n : Type*} (c : K_86) (M : Matrix n n K_86) :
    st (c • M) = sigma_86 c • st M := by
  ext i j
  simp [st_apply]

theorem map_sigma_86_P0_86 : P0_86.map sigma_86 = P0_86 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [P0_86, Matrix.one_apply, Matrix.fromBlocks, apply_ite (f := sigma_86)]

theorem transpose_P0_86 : P0_86ᵀ = P0_86 := by
  rw [P0_86, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero]

theorem st_P0_86 : st P0_86 = P0_86 := by
  rw [st, map_sigma_86_P0_86, transpose_P0_86]

/-- **`X* = X⁻¹`.** -/
theorem st_X_86 : st X_86 = X_86⁻¹ := by
  rw [st, map_sigma_86_X_86, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]

theorem st_X_86_inv : st X_86⁻¹ = X_86 := by
  rw [← st_X_86, st_st]

/-- **`E* = E`.** -/
theorem st_E_86 : st E_86 = E_86 := by
  rw [E_86, st_mul, st_mul, st_X_86, st_P0_86, st_X_86_inv, ← Matrix.mul_assoc]

/-- Blockwise, `E* = E` says `(E_{pq})* = E_{qp}`. -/
theorem st_E_86_blocks (p q : Fin 2) : st (E_86_blocks p q) = E_86_blocks q p := by
  have h : ∀ a b, sigma_86 (E_86 b a) = E_86 a b := fun a b =>
    congrFun (congrFun st_E_86 a) b
  fin_cases p <;> fin_cases q <;> ext i j <;>
    first
      | exact h (Sum.inl i) (Sum.inl j)
      | exact h (Sum.inl i) (Sum.inr j)
      | exact h (Sum.inr i) (Sum.inl j)
      | exact h (Sum.inr i) (Sum.inr j)

/-! ### `R_86` is a `*`-subring -/

theorem st_algebraMap_rat (r : ℚ) :
    st (algebraMap ℚ (Matrix (Fin 2) (Fin 2) K_86) r)
      = algebraMap ℚ (Matrix (Fin 2) (Fin 2) K_86) r := by
  ext i j
  rcases eq_or_ne i j with hij | hij
  · subst hij
    simp [st_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal,
      eq_ratCast (algebraMap ℚ K_86) r, map_ratCast]
  · simp [st_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal, hij, hij.symm,
      eq_ratCast (algebraMap ℚ K_86) r]

theorem st_mem_R_86sub {a : Matrix (Fin 2) (Fin 2) K_86} (ha : a ∈ R_86sub) : st a ∈ R_86sub := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with h | h
      · obtain ⟨pq, rfl⟩ := h
        rw [st_E_86_blocks]
        exact Algebra.subset_adjoin (Or.inl ⟨(pq.2, pq.1), rfl⟩)
      · obtain ⟨pq, rfl⟩ := h
        rw [st_smul, sigma_86_t, st_E_86_blocks]
        exact Algebra.subset_adjoin (Or.inr ⟨(pq.2, pq.1), rfl⟩)
  | algebraMap r =>
      rw [st_algebraMap_rat]
      exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ ihx ihy =>
      rw [st_add]
      exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
      rw [st_mul]
      exact mul_mem ihy ihx

/-- **The involution of `R_86`.** -/
@[instance_reducible]
noncomputable def R_86sub_starRing : StarRing ↥R_86sub where
  star x := ⟨st (x : Matrix (Fin 2) (Fin 2) K_86), st_mem_R_86sub x.property⟩
  star_involutive _ := Subtype.ext (st_st _)
  star_mul _ _ := Subtype.ext (st_mul _ _)
  star_add _ _ := Subtype.ext (st_add _ _)

end R_86

/-- **`PROP_000163` ("involutive") holds for `RING_000086`** (Bergman's compressible-but-not-
Morita-invariantly-compressible ring).  DART records the value `true` with **no reason and no
citation**; it is correct, and the involution is Bergman's own, from the unnumbered Remark at the
end of §2 (p. 7) of *Some examples of non-compressible rings*, Comm. Algebra **12** (1984) 1–8
(`CITE_000132`): `A* = σ(A)ᵀ` where `σ` is the `ℚ`-algebra automorphism of `K = ℚ(t, x_{ij})`
fixing `t` and sending the generic matrix `X` to its **inverse** transpose `(Xᵀ)⁻¹`.  Then
`X* = X⁻¹`, `P₀* = P₀`, hence `E* = E`, i.e. `(E_{pq})* = E_{qp}`, so `*` permutes the generating
set `{E_{pq}, t E_{pq}}` of `R_86`.  See the module docstring for how `σ` is constructed (through
the localization `ℚ[t, x][1/det X]`, where involutivity supplies the injectivity that
`IsFractionRing.lift` needs). -/
@[dart_ring_property]
theorem P_163_R_86 : P_163 R_86 := ⟨R_86.R_86sub_starRing⟩

end DartLean
