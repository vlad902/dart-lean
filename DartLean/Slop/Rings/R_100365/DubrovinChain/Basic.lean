module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Quotient.Defs

@[expose] public section

/-! # Dubrovin-type chain rings `S ⋉ (F/J)_τ`

N. I. Dubrovin (*On chain rings*, Uspekhi Mat. Nauk 37:4 (1982) 139–140, closing example) builds a
chain ring `T = S/tJ(S)`, where `S` is a chain domain inside a Malcev–Neumann series division ring
`K((G))` over a non-abelian bi-ordered group `G = N ⋊ ⟨t⟩` with the `t`-exponent dominant.

Splitting a series by its `t`-exponent identifies `K((G))` with the skew Laurent series ring
`F((t; σ))` over the commutative Hahn field `F = K((N))`, where `σ` is conjugation by `t`. Under
this identification `S = S₀ + t F⟦t; σ⟧` and `tJ(S) = t J₀ + t² F⟦t; σ⟧`, where `S₀ ⊆ F` is the
valuation ring of the coarsening of the valuation by the convex subgroup `H ≤ N` and `J₀` its
maximal ideal. Hence `T = S₀ ⊕ t(F/J₀)` with `t m · t m' = 0`,
`s · t m = t τ(s) m` (`τ(s) = t⁻¹ s t`) and `t m · s = t (m s)`: the trivial extension of `S₀` by
the bimodule `F/J₀`, with the left action twisted by `τ`.

This file works with that trivial extension abstractly. `Data F` records a field `F`, a subring
`S` with an `S`-submodule `J ⊆ S` (`S` is a valuation ring of `F` with maximal ideal `J`), a field
automorphism `τ` with `τ(S) ⊆ S`, an element `x ∈ J` with `τ x ∉ J`, and spherical completeness of
`F` for the balls `{f : d f - y ∈ J}` (with and without the constraint `f ∈ S`). The concrete
Hahn-series instance is in `DartLean/Slop/Rings/R_100365/Model.lean`.

Everything is stated for the **opposite** ring `A = Tᵒᵖ = S ⋉ (F/J)` with the natural left action
and the right action twisted by `τ` (`Data.A`), because the repo's module theory is left-handed:
the right `T`-modules of Dubrovin's argument are the left `A`-modules here.

Main facts proved in this file and in `DartLean/Slop/Rings/R_100365/DubrovinChain/Injective.lean`:
* `A` is local (`Data.isLocalRing`), with units the elements whose `S`-part is outside `J`.
* `ā = inr 1` is killed on the left by `J(A)`, and `ā` is a left multiple of every nonzero
  element (`exists_mul_eq_abar`), so `A ā` lies in every nonzero left ideal.
* `x̄ = inl x` has zero left annihilator but `x̄ ā = 0`.
* `W = S × F/J` with `a • (u, n) = (τ(a₀) u, a₀ n + u a₁)` is an injective left `A`-module
  containing `A`, whose submodules form a chain (`Data.baer`, `Data.chainW`).
-/

namespace DartLean

namespace R_100365

universe u

open TrivSqZeroExt

/-- The data of a Dubrovin-type chain ring: a valuation ring `S` of a field `F` with maximal ideal
`J` (stored as an `S`-submodule of `F`), a field automorphism `τ` with `τ(S) ⊆ S`, an element
`x ∈ J` with `τ x ∉ J`, and spherical completeness of `F` for the "affine balls"
`{f : d f - y ∈ J}`, both in `F` (`sph`) and inside `S` (`sphS`). -/
structure Data (F : Type u) [Field F] where
  /-- The valuation ring. -/
  S : Subring F
  /-- Its maximal ideal, as an `S`-submodule of `F`. -/
  J : Submodule S F
  J_le : ∀ f ∈ J, f ∈ S
  one_notMem : (1 : F) ∉ J
  val : ∀ f : F, f ≠ 0 → f ∈ S ∨ f⁻¹ ∈ J
  inv_mem : ∀ f ∈ S, f ∉ J → f⁻¹ ∈ S
  /-- The twisting automorphism. -/
  τ : F ≃+* F
  τ_mem : ∀ f ∈ S, τ f ∈ S
  /-- The element `x ∈ J` with `τ x` a unit of `S`. -/
  x : F
  x_mem : x ∈ J
  τx_notMem : τ x ∉ J
  sph : ∀ {ι : Type u} (d y : ι → F),
    (∀ i j, ∃ f, d i * f - y i ∈ J ∧ d j * f - y j ∈ J) → ∃ f, ∀ i, d i * f - y i ∈ J
  sphS : ∀ {ι : Type u} (d y : ι → F),
    (∀ i j, ∃ f ∈ S, d i * f - y i ∈ J ∧ d j * f - y j ∈ J) → ∃ f ∈ S, ∀ i, d i * f - y i ∈ J

namespace Data

variable {F : Type u} [Field F] (D : Data F)

/-! ### The valuation ring `S` and its maximal ideal `J` -/

theorem mem_S_of_mem_J {f : F} (hf : f ∈ D.J) : f ∈ D.S := D.J_le f hf

theorem zero_mem_J : (0 : F) ∈ D.J := D.J.zero_mem

theorem mul_mem_J {a f : F} (ha : a ∈ D.S) (hf : f ∈ D.J) : a * f ∈ D.J :=
  D.J.smul_mem (⟨a, ha⟩ : D.S) hf

theorem mul_mem_J' {a f : F} (hf : f ∈ D.J) (ha : a ∈ D.S) : f * a ∈ D.J := by
  rw [mul_comm]; exact D.mul_mem_J ha hf

theorem ne_zero_of_notMem_J {f : F} (hf : f ∉ D.J) : f ≠ 0 := by
  rintro rfl; exact hf D.zero_mem_J

/-- An element outside `J` has its inverse in `S`. -/
theorem inv_mem_S_of_notMem_J {f : F} (hf : f ∉ D.J) : f⁻¹ ∈ D.S := by
  by_cases hS : f ∈ D.S
  · exact D.inv_mem f hS hf
  · rcases D.val f (D.ne_zero_of_notMem_J hf) with h | h
    · exact absurd h hS
    · exact D.mem_S_of_mem_J h

/-- If `c J ⊆ J` then `c ∈ S`. -/
theorem mem_S_of_forall_mul_mem_J {c : F} (h : ∀ j ∈ D.J, j * c ∈ D.J) : c ∈ D.S := by
  by_cases hc : c = 0
  · rw [hc]; exact D.S.zero_mem
  rcases D.val c hc with h' | h'
  · exact h'
  · exact absurd (by simpa [inv_mul_cancel₀ hc] using h _ h') D.one_notMem

theorem τ_injective : Function.Injective D.τ := D.τ.injective

theorem τ_ne_zero {f : F} (hf : f ≠ 0) : D.τ f ≠ 0 := by
  simpa using hf

/-- `τ` restricted to `S`. -/
def τS : D.S →+* D.S where
  toFun s := ⟨D.τ s, D.τ_mem s s.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem coe_τS (s : D.S) : ((D.τS s : D.S) : F) = D.τ s := rfl

theorem isUnit_S_iff (s : D.S) : IsUnit s ↔ (s : F) ∉ D.J := by
  constructor
  · rintro ⟨v, rfl⟩ hJ
    apply D.one_notMem
    have := D.mul_mem_J (((v⁻¹ : D.Sˣ) : D.S)).property hJ
    simpa [← Subring.coe_mul] using this
  · intro hJ
    have h0 := D.ne_zero_of_notMem_J hJ
    refine isUnit_iff_exists_inv.mpr ⟨⟨(s : F)⁻¹, D.inv_mem_S_of_notMem_J hJ⟩, ?_⟩
    exact Subtype.ext (by simp [mul_inv_cancel₀ h0])

/-- Comparability of elements of `S` under divisibility. -/
theorem chainS (s s' : D.S) : (∃ t : D.S, s' = t * s) ∨ ∃ t : D.S, s = t * s' := by
  by_cases hs : (s : F) = 0
  · exact Or.inr ⟨0, Subtype.ext (by simp [hs])⟩
  by_cases hs' : (s' : F) = 0
  · exact Or.inl ⟨0, Subtype.ext (by simp [hs'])⟩
  rcases D.val ((s' : F) / s) (div_ne_zero hs' hs) with h | h
  · exact Or.inl ⟨⟨_, h⟩, Subtype.ext (by simp [div_mul_cancel₀ _ hs])⟩
  · refine Or.inr ⟨⟨_, D.mem_S_of_mem_J h⟩, Subtype.ext ?_⟩
    simp only [inv_div, Subring.coe_mul]
    rw [div_mul_cancel₀ _ hs']

/-! ### The bimodule `M = F/J` -/

/-- The `S`-module `M = F/J`. It is a type synonym so that the twisted right action can be put on
it without any risk of clashing with other instances. -/
def M : Type u := F ⧸ D.J

instance : AddCommGroup D.M := inferInstanceAs (AddCommGroup (F ⧸ D.J))

instance : Module D.S D.M := inferInstanceAs (Module D.S (F ⧸ D.J))

/-- The quotient map `F → M`. -/
def mkM (f : F) : D.M := Submodule.Quotient.mk (p := D.J) f

theorem mkM_surjective : Function.Surjective D.mkM := Submodule.Quotient.mk_surjective _

@[simp] theorem mkM_add (f g : F) : D.mkM (f + g) = D.mkM f + D.mkM g := rfl

@[simp] theorem mkM_sub (f g : F) : D.mkM (f - g) = D.mkM f - D.mkM g := rfl

@[simp] theorem mkM_neg (f : F) : D.mkM (-f) = -D.mkM f := rfl

@[simp] theorem mkM_zero : D.mkM 0 = 0 := rfl

theorem mkM_eq_zero {f : F} : D.mkM f = 0 ↔ f ∈ D.J := Submodule.Quotient.mk_eq_zero _

theorem mkM_eq_mkM {f g : F} : D.mkM f = D.mkM g ↔ f - g ∈ D.J := Submodule.Quotient.eq _

theorem smul_mkM (s : D.S) (f : F) : s • D.mkM f = D.mkM ((s : F) * f) := rfl

theorem mkM_one_ne_zero : D.mkM 1 ≠ 0 := fun h => D.one_notMem (D.mkM_eq_zero.mp h)

/-- A chosen representative. -/
noncomputable def rep (m : D.M) : F := (D.mkM_surjective m).choose

@[simp] theorem mkM_rep (m : D.M) : D.mkM (D.rep m) = m := (D.mkM_surjective m).choose_spec

theorem rep_notMem_J {m : D.M} (hm : m ≠ 0) : D.rep m ∉ D.J := fun h =>
  hm (by rw [← D.mkM_rep m, D.mkM_eq_zero]; exact h)

/-- An element `u ∈ S` with `u M = 0` is zero. -/
theorem eq_zero_of_forall_smul_eq_zero (u : D.S) (h : ∀ m : D.M, u • m = 0) : u = 0 := by
  by_contra hu
  have hu' : (u : F) ≠ 0 := fun h0 => hu (Subtype.ext h0)
  apply D.mkM_one_ne_zero
  have := h (D.mkM (u : F)⁻¹)
  rwa [smul_mkM, mul_inv_cancel₀ hu'] at this

/-- Comparability of elements of `M` under the `S`-action. -/
theorem chainM (m m' : D.M) : (∃ t : D.S, m = t • m') ∨ ∃ t : D.S, m' = t • m := by
  obtain ⟨z, rfl⟩ := D.mkM_surjective m
  obtain ⟨z', rfl⟩ := D.mkM_surjective m'
  by_cases hz' : z' ∈ D.J
  · exact Or.inr ⟨0, by rw [D.mkM_eq_zero.mpr hz', zero_smul]⟩
  by_cases hz : z = 0
  · exact Or.inl ⟨0, by rw [hz, zero_smul, mkM_zero]⟩
  have hz'0 := D.ne_zero_of_notMem_J hz'
  rcases D.val (z / z') (div_ne_zero hz hz'0) with h | h
  · exact Or.inl ⟨⟨_, h⟩, by rw [smul_mkM]; congr 1; field_simp⟩
  · refine Or.inr ⟨⟨_, D.mem_S_of_mem_J h⟩, ?_⟩
    rw [smul_mkM]; congr 1; simp only [inv_div]; field_simp

/-- The ring map `Sᵐᵒᵖ → S`, `op s ↦ τ s`, through which `S` acts on the right of `M`. -/
def opHom : D.Sᵐᵒᵖ →+* D.S := D.τS.comp (RingEquiv.toOpposite D.S).symm.toRingHom

instance : Module D.Sᵐᵒᵖ D.M := Module.compHom D.M D.opHom

@[simp] theorem op_smul (s : D.S) (m : D.M) : MulOpposite.op s • m = D.τS s • m := rfl

instance : SMulCommClass D.S D.Sᵐᵒᵖ D.M :=
  ⟨fun s t m => by
    obtain ⟨t, rfl⟩ := MulOpposite.op_surjective t
    rw [op_smul, op_smul, smul_smul, smul_smul, mul_comm]⟩

/-! ### The ring `A = S ⋉ (F/J)_τ` -/

/-- **The opposite of Dubrovin's chain ring**: `A = S ⋉ M` with `(s, m)(s', m') =
(s s', s m' + τ(s') m)`. -/
abbrev A : Type u := TrivSqZeroExt D.S D.M

@[simp] theorem fst_mul' (a b : D.A) : (a * b).fst = a.fst * b.fst := rfl

@[simp] theorem snd_mul' (a b : D.A) : (a * b).snd = a.fst • b.snd + D.τS b.fst • a.snd := rfl

theorem isUnit_iff (a : D.A) : IsUnit a ↔ (a.fst : F) ∉ D.J :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.trans (D.isUnit_S_iff _)

instance : Nontrivial D.A :=
  ⟨⟨0, 1, fun h => D.one_notMem (by
    have := congrArg (fun a : D.A => (a.fst : F)) h
    simp only [fst_zero, ZeroMemClass.coe_zero, fst_one, OneMemClass.coe_one] at this
    rw [← this]; exact D.zero_mem_J)⟩⟩

instance isLocalRing : IsLocalRing D.A := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [D.isUnit_iff, D.isUnit_iff]
  by_contra h
  rw [not_or, not_not, not_not] at h
  apply D.one_notMem
  have := D.J.add_mem h.1 h.2
  simpa using this

/-- `ā = inr 1`. -/
def abar : D.A := inr (D.mkM 1)

theorem abar_ne_zero : D.abar ≠ 0 := fun h =>
  D.mkM_one_ne_zero (by simpa [abar] using congrArg TrivSqZeroExt.snd h)

theorem mul_abar (a : D.A) : a * D.abar = inr (D.mkM (a.fst : F)) := by
  ext
  · simp [abar]
  · simp [abar, smul_mkM]

theorem mul_abar_eq_zero_iff (a : D.A) : a * D.abar = 0 ↔ (a.fst : F) ∈ D.J := by
  rw [mul_abar, ← D.mkM_eq_zero]
  constructor
  · intro h; simpa using congrArg TrivSqZeroExt.snd h
  · intro h; rw [h]; simp

/-- Every nonunit kills `ā` from the left. -/
theorem mul_abar_eq_zero_of_not_isUnit {a : D.A} (ha : ¬ IsUnit a) : a * D.abar = 0 := by
  rw [D.mul_abar_eq_zero_iff]
  by_contra h
  exact ha ((D.isUnit_iff a).mpr h)

/-- **`ā` is a left multiple of every nonzero element**, so `A ā` is contained in every nonzero
left ideal. -/
theorem exists_mul_eq_abar (a : D.A) (ha : a ≠ 0) : ∃ b : D.A, b * a = D.abar := by
  by_cases h0 : a.fst = 0
  · obtain ⟨z, hz⟩ := D.mkM_surjective a.snd
    have hzJ : z ∉ D.J := by
      intro h; apply ha; ext
      · rw [h0]; rfl
      · rw [← hz, D.mkM_eq_zero.mpr h]; rfl
    refine ⟨inl ⟨z⁻¹, D.inv_mem_S_of_notMem_J hzJ⟩, ?_⟩
    ext
    · simp [h0, abar]
    · simp only [snd_mul', fst_inl, snd_inl, smul_zero, add_zero, abar, snd_inr]
      rw [← hz, smul_mkM, inv_mul_cancel₀ (D.ne_zero_of_notMem_J hzJ)]
  · have h0' : (a.fst : F) ≠ 0 := fun h => h0 (Subtype.ext h)
    refine ⟨inr (D.mkM (D.τ a.fst)⁻¹), ?_⟩
    ext
    · simp [abar]
    · simp only [snd_mul', fst_inr, zero_smul, snd_inr, zero_add, abar]
      rw [smul_mkM, coe_τS, mul_inv_cancel₀ (D.τ_ne_zero h0')]

/-- The element `x` as an element of `S`. -/
def xS : D.S := ⟨D.x, D.mem_S_of_mem_J D.x_mem⟩

/-- `x̄ = inl x`. -/
def xbar : D.A := inl D.xS

theorem x_ne_zero : D.x ≠ 0 := by
  intro h; apply D.τx_notMem; rw [h, map_zero]; exact D.zero_mem_J

/-- **`x̄` has zero left annihilator** (in Dubrovin's `T = Aᵒᵖ`: zero right annihilator). -/
theorem eq_zero_of_mul_xbar_eq_zero {a : D.A} (h : a * D.xbar = 0) : a = 0 := by
  have h1 : (a.fst : F) * D.x = 0 := by
    simpa [xbar, xS] using congrArg (fun a : D.A => (a.fst : F)) h
  have hfst : a.fst = 0 := Subtype.ext ((mul_eq_zero.mp h1).resolve_right D.x_ne_zero)
  have h2 : D.τS D.xS • a.snd = 0 := by
    simpa [xbar, hfst] using congrArg TrivSqZeroExt.snd h
  have hu : (D.τ D.x)⁻¹ ∈ D.S := D.inv_mem_S_of_notMem_J D.τx_notMem
  have : a.snd = 0 := by
    have h3 := congrArg (fun m => (⟨_, hu⟩ : D.S) • m) h2
    simp only [smul_zero, smul_smul] at h3
    have h4 : (⟨_, hu⟩ : D.S) * D.τS D.xS = 1 :=
      Subtype.ext (by simp [xS, inv_mul_cancel₀ (D.τ_ne_zero D.x_ne_zero)])
    rwa [h4, one_smul] at h3
  ext
  · rw [hfst]; rfl
  · rw [this]; rfl

/-- **`x̄ ā = 0`** (in `T = Aᵒᵖ`: `ā x̄ = 0`, so `x̄` is not left regular in `T`). -/
theorem xbar_mul_abar : D.xbar * D.abar = 0 := by
  rw [D.mul_abar_eq_zero_iff]; exact D.x_mem

theorem xbar_not_isUnit : ¬ IsUnit D.xbar := by
  rw [D.isUnit_iff, not_not]; exact D.x_mem

end Data

end R_100365

end DartLean
