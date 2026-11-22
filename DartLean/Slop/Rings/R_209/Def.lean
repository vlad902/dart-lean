module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.Slop.Dimension.GlobalDimension

@[expose] public section

namespace DartLean

/-! # DART `RING_000209`: eventually constant sequences in `ℚ`

DART's description: *"The subring of `∏_{i∈ℕ} ℚ` of elements which are 'eventually constant' in
the sense that there is some `n` after which all entries are equal for `N > n`."*

This is formalized as the `Subring` `evConstSubring` of `ℕ → ℚ` cut out by the predicate
`EvConstQ f : ∃ c N, ∀ n ≥ N, f n = c`, and `R_209` is its coercion to a type.

### DART's recorded data

* Krull dimension `0` — derived by the closure.
* Weak global dimension `0` — this is *equivalent* to von Neumann regularity for any ring
  (Glaz, *Commutative Coherent Rings*, Thm. 1.3.9); the
  content is recorded as `R_209_isVonNeumannRegular` (`P_14`).
* Jacobson radical `{0}` (`SUBSET_000001`) — derived by the closure.
* Nilpotents `{0}` (`SUBSET_000003`) — derived by the closure.
* Left/right singular ideal `{0}` (`SUBSET_000006` / `SUBSET_000005`) — derived by the
  closure (the right one from `P_73_right_R_209`).
* `PROP_000001` (commutative) and `PROP_000014` (von Neumann regular) are DART's two
  directly-input facts; see `P_1.lean` and `P_14.lean`.
-/

/-! ### Two general von Neumann lemmas

Neither is in `DartLean/Slop/Regular/VonNeumannRegular.lean` yet; both are one-liners. -/

/-- A quotient of a commutative von Neumann regular ring is von Neumann regular. -/
theorem isVonNeumannRegular_quotient {A : Type*} [CommRing A] (h : IsVonNeumannRegular A)
    (I : Ideal A) : IsVonNeumannRegular (A ⧸ I) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy⟩ := h a
  exact ⟨Ideal.Quotient.mk I y, by rw [← map_mul, ← map_mul, ← hy]⟩

/-! ### The subring -/

/-- A sequence `ℕ → ℚ` is *eventually constant* when it agrees with a single value `c` from some
index `N` onwards. -/
def EvConstQ (f : ℕ → ℚ) : Prop := ∃ (c : ℚ) (N : ℕ), ∀ n, N ≤ n → f n = c

theorem EvConstQ.const (c : ℚ) : EvConstQ (fun _ => c) := ⟨c, 0, fun _ _ => rfl⟩

/-- The subring of `∏_{i∈ℕ} ℚ` of eventually constant sequences. -/
def evConstSubring : Subring (ℕ → ℚ) where
  carrier := {f | EvConstQ f}
  one_mem' := EvConstQ.const 1
  zero_mem' := EvConstQ.const 0
  add_mem' := by
    rintro f g ⟨c, N, hc⟩ ⟨d, M, hd⟩
    exact ⟨c + d, max N M, fun n hn => by
      simp [hc n (le_trans (le_max_left _ _) hn), hd n (le_trans (le_max_right _ _) hn)]⟩
  mul_mem' := by
    rintro f g ⟨c, N, hc⟩ ⟨d, M, hd⟩
    exact ⟨c * d, max N M, fun n hn => by
      simp [hc n (le_trans (le_max_left _ _) hn), hd n (le_trans (le_max_right _ _) hn)]⟩
  neg_mem' := by
    rintro f ⟨c, N, hc⟩
    exact ⟨-c, N, fun n hn => by simp [hc n hn]⟩

theorem mem_evConstSubring {f : ℕ → ℚ} : f ∈ evConstSubring ↔ EvConstQ f := Iff.rfl

/-- The pointwise inverse of an eventually constant sequence is eventually constant. -/
theorem EvConstQ.inv {f : ℕ → ℚ} (hf : EvConstQ f) : EvConstQ (fun n => (f n)⁻¹) := by
  obtain ⟨c, N, hc⟩ := hf
  exact ⟨c⁻¹, N, fun n hn => by simp only [hc n hn]⟩

theorem evConstSubring_isVonNeumannRegular : IsVonNeumannRegular ↥evConstSubring := by
  rintro ⟨f, hf⟩
  refine ⟨⟨fun n => (f n)⁻¹, hf.inv⟩, Subtype.ext (funext fun n => ?_)⟩
  simp only [Subring.coe_mul, Pi.mul_apply]
  rcases eq_or_ne (f n) 0 with h | h
  · simp [h]
  · rw [mul_inv_cancel₀ h, one_mul]

theorem evConstSubring_isReduced : IsReduced ↥evConstSubring := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  have h : IsNilpotent (x : ℕ → ℚ) :=
    ⟨n, by simpa using congrArg (Subring.subtype evConstSubring) hn⟩
  exact Subtype.ext h.eq_zero

/-! ### The ring -/

/-- DART `RING_000209`. -/
@[implicit_reducible]
def R_209 := ↥evConstSubring

instance : CommRing R_209 := inferInstanceAs (CommRing ↥evConstSubring)

instance : Nontrivial R_209 := inferInstanceAs (Nontrivial ↥evConstSubring)

theorem R_209_isCommutative : ∀ x y : R_209, x * y = y * x := mul_comm

/-! ### Von Neumann regularity (`PROP_000014`, and DART's weak global dimension `0`) -/

theorem R_209_isVonNeumannRegular : IsVonNeumannRegular R_209 :=
  evConstSubring_isVonNeumannRegular

/-! ### Reducedness and the nilpotents (`SUBSET_000003`) -/

theorem R_209_isReduced : IsReduced R_209 := evConstSubring_isReduced

instance : IsReduced R_209 := R_209_isReduced

/-! ### The Jacobson radical (`SUBSET_000001`)

A von Neumann regular ring is semiprimitive: if `x ∈ J` then `yx` is an idempotent of `J`,
hence `0`, hence `x = x(yx) = 0`. -/

/-! ### The singular ideals (`SUBSET_000005` / `SUBSET_000006`) -/

theorem R_209_isLeftNonsingular : IsLeftNonsingular R_209 :=
  isLeftNonsingular_of_isReduced R_209_isReduced

/-! ### Krull dimension (`DIM_000001`)

Every prime of a commutative von Neumann regular ring is maximal (the quotient is a von Neumann
regular domain, hence a field), so the classical Krull dimension is `0`. -/

theorem R_209_krullDimLE_zero : Ring.KrullDimLE 0 R_209 := by
  refine Ring.KrullDimLE.mk₀ fun I hI => ?_
  have : I.IsPrime := hI
  exact Ideal.Quotient.maximal_of_isField I
    (DartLean.isField_of_vonNeumannRegular_of_isDomain
      (isVonNeumannRegular_quotient R_209_isVonNeumannRegular I))

attribute [dart_ring] R_209

end DartLean
