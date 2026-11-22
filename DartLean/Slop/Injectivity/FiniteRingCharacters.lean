module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! # Character modules of finite (noncommutative) rings

Tools for the character-module argument that a finite ring whose left socle is cyclic is a
Frobenius ring (J. A. Wood, *Duality for modules over finite rings and applications to coding
theory*, Amer. J. Math. 121 (1999) 555–575).  Mathlib's `CharacterModule` needs a commutative
base ring, so the left module structure on `R̂ = Hom_ℤ(R, ℚ/ℤ)` is built here by hand.

* `FinChar.card_hom` — `|Hom(A, ℚ/ℤ)| = |A|` for a finite abelian group `A` (via Mathlib's
  `AddChar.card_eq` for complex characters).
* `FinChar.exists_isGen_of_isSemisimpleRing` — a semisimple ring has a *generating character*: an
  additive `ν : S → ℚ/ℤ` whose kernel contains no nonzero left ideal (Artin–Wedderburn plus
  `μ ∘ trace` on each matrix factor).
* `FinChar.Dl R` — `Hom_ℤ(R, ℚ/ℤ)` as a left `R`-module via `(r • χ) x = χ (x * r)`, and
  `FinChar.baer_Dl`: it satisfies Baer's criterion, i.e. it is an injective left module.
-/

universe u v

namespace DartLean

namespace FinChar

/-- `ℚ/ℤ`. -/
abbrev Q := AddCircle (1 : ℚ)

/-- The inclusion `ℚ/ℤ → ℝ/ℤ`. -/
noncomputable def toReal : Q →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    intro q hq
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩)

theorem toReal_injective : Function.Injective toReal := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    have h : ((q : ℝ) : AddCircle (1 : ℝ)) = 0 := hx
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    have : ((k : ℚ) : ℝ) = (q : ℝ) := by simpa using hk
    simpa using (Rat.cast_injective this)

/-- `|Hom(A, ℚ/ℤ)| ≤ |A|` for a finite abelian group: compose with `ℚ/ℤ → S¹ ⊆ ℂ`. -/
theorem card_hom_le (A : Type u) [AddCommGroup A] [Finite A] :
    Finite (A →+ Q) ∧ Nat.card (A →+ Q) ≤ Nat.card A := by
  have : Fintype A := Fintype.ofFinite A
  let Φ : (A →+ Q) → AddChar A ℂ := fun χ =>
    { toFun := fun a => ((AddCircle.toCircle (toReal (χ a)) : Circle) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp [AddCircle.toCircle_add] }
  have hΦ : Function.Injective Φ := by
    intro χ χ' h
    ext a
    have h1 : ((AddCircle.toCircle (toReal (χ a)) : Circle) : ℂ) =
        ((AddCircle.toCircle (toReal (χ' a)) : Circle) : ℂ) := congrArg (fun ψ : AddChar A ℂ => ψ a) h
    exact toReal_injective (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h1))
  have hfin : Finite (A →+ Q) := Finite.of_injective Φ hΦ
  refine ⟨hfin, ?_⟩
  calc Nat.card (A →+ Q) ≤ Nat.card (AddChar A ℂ) := Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card A := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- **Pontryagin counting.**  `|Hom(A, ℚ/ℤ)| = |A|` for a finite abelian group `A`. -/
theorem card_hom (A : Type u) [AddCommGroup A] [Finite A] : Nat.card (A →+ Q) = Nat.card A := by
  obtain ⟨hfin, hle⟩ := card_hom_le A
  refine le_antisymm hle ?_
  let ev : A → ((A →+ Q) →+ Q) := fun a =>
    { toFun := fun χ => χ a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    intro a b hab
    by_contra hne
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (sub_ne_zero.mpr hne)
    have h1 : c a = c b := congrArg (fun f : (A →+ Q) →+ Q => f c) hab
    exact hc (by rw [map_sub]; exact sub_eq_zero.mpr h1)
  have := card_hom_le (A →+ Q)
  calc Nat.card A ≤ Nat.card ((A →+ Q) →+ Q) := by
        have : Finite ((A →+ Q) →+ Q) := this.1
        exact Nat.card_le_card_of_injective ev hev
    _ ≤ Nat.card (A →+ Q) := this.2

/-! ### Generating characters of semisimple rings -/

/-- `ν` is a (left) *generating character*: its kernel contains no nonzero left ideal. -/
def IsGen {S : Type*} [Ring S] (ν : S →+ Q) : Prop := ∀ c : S, (∀ b : S, ν (b * c) = 0) → c = 0

theorem isGen_comp_ringEquiv {S T : Type*} [Ring S] [Ring T] (e : S ≃+* T) {ν : T →+ Q}
    (h : IsGen ν) : IsGen (ν.comp (e : S →+* T).toAddMonoidHom) := by
  intro c hc
  have he : e c = 0 := by
    refine h _ fun b => ?_
    obtain ⟨b', rfl⟩ := e.surjective b
    simpa [map_mul] using hc b'
  simpa using congrArg e.symm he

theorem exists_isGen_pi {ι : Type*} [Finite ι] (T : ι → Type*) [∀ i, Ring (T i)]
    (h : ∀ i, ∃ ν : T i →+ Q, IsGen ν) : ∃ ν : (∀ i, T i) →+ Q, IsGen ν := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose ν hν using h
  let N : (∀ i, T i) →+ Q :=
    { toFun := fun x => ∑ i, ν i (x i)
      map_zero' := by simp
      map_add' := fun x y => by simp [Finset.sum_add_distrib] }
  refine ⟨N, fun c hc => ?_⟩
  funext j
  refine hν j _ fun b => ?_
  have hb : ∑ i, ν i ((Pi.single j b * c) i) = 0 := hc (Pi.single j b)
  simp only [Pi.mul_apply] at hb
  rw [Finset.sum_eq_single j] at hb
  · simpa using hb
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

theorem isGen_matrix {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]
    {μ : D →+ Q} (hμ : μ 1 ≠ 0) : IsGen (μ.comp (Matrix.traceAddMonoidHom n D)) := by
  intro C hC
  ext p q
  by_contra hpq
  apply hμ
  have h := hC (Matrix.single q p (C p q)⁻¹)
  have htr : (Matrix.single q p (C p q)⁻¹ * C).trace = (C p q)⁻¹ * C p q := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  rw [AddMonoidHom.comp_apply, Matrix.traceAddMonoidHom_apply, htr, inv_mul_cancel₀ hpq] at h
  exact h

/-- **Every semisimple ring has a generating character** (Artin–Wedderburn; on `Mₙ(D)` use
`μ ∘ trace` for any character `μ` of `D` with `μ 1 ≠ 0`). -/
theorem exists_isGen_of_isSemisimpleRing (S : Type u) [Ring S] [IsSemisimpleRing S] :
    ∃ ν : S →+ Q, IsGen ν := by
  classical
  obtain ⟨n, D, d, hD, hA, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing ℤ S
  have hfac : ∀ i : Fin n, ∃ ν : Matrix (Fin (d i)) (Fin (d i)) (D i) →+ Q, IsGen ν := by
    intro i
    obtain ⟨μ, hμ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (one_ne_zero : (1 : D i) ≠ 0)
    exact ⟨(μ : D i →+ Q).comp (Matrix.traceAddMonoidHom _ (D i)), isGen_matrix hμ⟩
  obtain ⟨ν, hν⟩ := exists_isGen_pi _ hfac
  exact ⟨_, isGen_comp_ringEquiv e.toRingEquiv hν⟩

/-! ### The left module `Hom_ℤ(R, ℚ/ℤ)` -/

/-- `Hom_ℤ(R, ℚ/ℤ)`, made a left `R`-module by `(r • χ) x = χ (x * r)`. -/
def Dl (R : Type u) [Ring R] : Type u := R →+ Q

variable {R : Type u} [Ring R]

instance : AddCommGroup (Dl R) := inferInstanceAs (AddCommGroup (R →+ Q))

instance : FunLike (Dl R) R Q := inferInstanceAs (FunLike (R →+ Q) R Q)

instance : AddMonoidHomClass (Dl R) R Q := inferInstanceAs (AddMonoidHomClass (R →+ Q) R Q)

/-- View an additive map as an element of `Dl R`. -/
def Dl.mk (χ : R →+ Q) : Dl R := χ

/-- The underlying additive map. -/
def Dl.toHom (χ : Dl R) : R →+ Q := χ

@[ext] theorem Dl.ext {χ χ' : Dl R} (h : ∀ x, χ x = χ' x) : χ = χ' := DFunLike.ext _ _ h

@[simp] theorem Dl.add_apply (χ χ' : Dl R) (x : R) : (χ + χ') x = χ x + χ' x := rfl

@[simp] theorem Dl.zero_apply (x : R) : (0 : Dl R) x = 0 := rfl

@[simp] theorem Dl.mk_apply (χ : R →+ Q) (x : R) : Dl.mk χ x = χ x := rfl

instance : Module R (Dl R) where
  smul r χ := Dl.mk ((Dl.toHom χ).comp (AddMonoidHom.mulRight r))
  one_smul χ := Dl.ext fun x => by
    change χ (x * 1) = χ x
    rw [mul_one]
  mul_smul r s χ := Dl.ext fun x => by
    change χ (x * (r * s)) = χ (x * r * s)
    rw [mul_assoc]
  smul_zero r := Dl.ext fun x => rfl
  smul_add r χ χ' := Dl.ext fun x => rfl
  add_smul r s χ := Dl.ext fun x => by
    change χ (x * (r + s)) = χ (x * r) + χ (x * s)
    rw [mul_add, map_add]
  zero_smul χ := Dl.ext fun x => by
    change χ (x * 0) = 0
    rw [mul_zero, map_zero]

@[simp] theorem Dl.smul_apply (r : R) (χ : Dl R) (x : R) : (r • χ) x = χ (x * r) := rfl

/-- **`Hom_ℤ(R, ℚ/ℤ)` is an injective left `R`-module** (Baer's criterion): a map `g : I → R̂`
is determined by `ψ = g(·)(1)`; extend `ψ` to `Ψ : R → ℚ/ℤ` (`ℚ/ℤ` is divisible) and send
`r ↦ r • Ψ`. -/
theorem baer_Dl : Module.Baer R (Dl R) := by
  intro I g
  let ψ : I →+ Q :=
    { toFun := fun l => g l 1
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl }
  obtain ⟨Ψ, hΨ⟩ := (Module.Baer.of_divisible Q).extension_property_addMonoidHom
    (I.subtype.toAddMonoidHom) Subtype.val_injective ψ
  let g' : R →ₗ[R] Dl R :=
    { toFun := fun r => r • Dl.mk Ψ
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
  refine ⟨g', fun x hx => ?_⟩
  ext y
  change Ψ (y * x) = g ⟨x, hx⟩ y
  have h1 : Ψ (y * x) = ψ ⟨y * x, I.mul_mem_left y hx⟩ := by
    rw [← hΨ]; rfl
  rw [h1]
  change g ⟨y * x, _⟩ 1 = _
  have h2 : g ⟨y * x, I.mul_mem_left y hx⟩ = y • g ⟨x, hx⟩ := by
    rw [← map_smul]; rfl
  rw [h2, Dl.smul_apply, one_mul]

theorem Dl.finite [Finite R] : Finite (Dl R) := (card_hom_le R).1

theorem Dl.card [Finite R] : Nat.card (Dl R) = Nat.card R := card_hom R

end FinChar

end DartLean
