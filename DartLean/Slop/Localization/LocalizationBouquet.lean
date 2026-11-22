module

public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.GroupTheory.MonoidLocalization.Away

@[expose] public section

namespace DartLean

namespace LocBouquet

/-! # A connected ring whose localization has infinitely many orthogonal idempotents

`A := {f ∈ ∏_ℕ ℤ : f i ≡ f 0 (mod 2) for all i}` — the arithmetic analogue of the "infinite
bouquet of lines" `{(fᵢ) ∈ ∏_ℕ k[t] : fᵢ(0) all equal}`, with `2` playing the
role of `t`.  An idempotent of `A` is componentwise `0` or `1`, and the parity condition forces all
components to agree, so `A` has only the idempotents `0, 1` and is orthogonally finite.  The
constant sequence `σ = (2, 2, …)` lies in `A` and is a nonzerodivisor; in `T = A[1/σ]` the elements
`e_n = (2 δ_n) / σ` are nonzero, idempotent (`(2δ_n)² = 2δ_n · σ`) and pairwise orthogonal. -/

/-- The ring `A`. -/
def A : Subring (ℕ → ℤ) where
  carrier := {f | ∀ i, ((f i : ℤ) : ZMod 2) = ((f 0 : ℤ) : ZMod 2)}
  mul_mem' {f g} hf hg i := by
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, Int.cast_mul] at hf hg ⊢
    rw [hf i, hg i]
  one_mem' i := by simp
  add_mem' {f g} hf hg i := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Int.cast_add] at hf hg ⊢
    rw [hf i, hg i]
  zero_mem' i := by simp
  neg_mem' {f} hf i := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Int.cast_neg] at hf ⊢
    rw [hf i]

theorem int_idem {z : ℤ} (h : z * z = z) : z = 0 ∨ z = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.mp h

/-- A nonzero idempotent of `A` has `0`-th coordinate `1`. -/
theorem idem_zero_eq_one {e : A} (he : IsIdempotentElem e) (hne : e ≠ 0) : (e : ℕ → ℤ) 0 = 1 := by
  have hc : ∀ i, (e : ℕ → ℤ) i = 0 ∨ (e : ℕ → ℤ) i = 1 := fun i =>
    int_idem (by simpa using congrFun (congrArg Subtype.val he) i)
  rcases hc 0 with h0 | h0
  · exfalso
    apply hne
    ext i
    have hpar := e.property i
    rw [h0] at hpar
    rcases hc i with hi | hi
    · simpa using hi
    · rw [hi] at hpar
      exact absurd hpar (by decide)
  · exact h0

theorem P_39_A : P_39.left A := by
  rintro ⟨e, he, hne⟩
  have h01 : ((e 0 * e 1 : A) : ℕ → ℤ) 0 = 1 := by
    rw [Subring.coe_mul, Pi.mul_apply, idem_zero_eq_one (he.idem 0) (hne 0),
      idem_zero_eq_one (he.idem 1) (hne 1), mul_one]
  rw [he.ortho (by decide : (0 : ℕ) ≠ 1)] at h01
  simp at h01

/-- `σ = (2, 2, …)`. -/
def σ : A := ⟨fun _ => 2, fun _ => rfl⟩

/-- `2 δ_n`. -/
def u (n : ℕ) : A := ⟨Pi.single n 2, fun i => by
  simp only [Pi.single_apply]
  split_ifs <;> decide⟩

theorem u_apply (n i : ℕ) : (u n : ℕ → ℤ) i = (Pi.single n (2 : ℤ) : ℕ → ℤ) i := rfl

theorem u_mul_u (n : ℕ) : u n * u n = u n * σ := by
  ext i
  simp only [Subring.coe_mul, Pi.mul_apply, u_apply, σ]
  rcases eq_or_ne i n with rfl | hi
  · simp
  · simp [Pi.single_eq_of_ne hi]

theorem u_mul_u_of_ne {n m : ℕ} (h : n ≠ m) : u n * u m = 0 := by
  ext i
  simp only [Subring.coe_mul, Pi.mul_apply, u_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  rcases eq_or_ne i n with rfl | hi
  · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hi]

theorem σ_pow_mul_u (k n : ℕ) : ((σ ^ k * u n : A) : ℕ → ℤ) n = 2 ^ k * 2 := by
  simp [u_apply, σ]

/-- The localization `T = A[1/σ]`. -/
abbrev T : Type := Localization.Away σ

/-- `e_n = (2 δ_n) / σ`. -/
noncomputable def e (n : ℕ) : T := IsLocalization.mk' T (u n) ⟨σ, Submonoid.mem_powers σ⟩

theorem orthogonalIdempotents_e : OrthogonalIdempotents e where
  idem n := by
    rw [IsIdempotentElem, e, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq, u_mul_u]
    congr 1
    simp only [Submonoid.coe_mul]
    ring
  ortho n m h := by
    change e n * e m = 0
    rw [e, e, ← IsLocalization.mk'_mul, u_mul_u_of_ne h, IsLocalization.mk'_zero]

theorem e_ne_zero (n : ℕ) : e n ≠ 0 := by
  rw [e, Ne, IsLocalization.mk'_eq_zero_iff]
  rintro ⟨⟨_, k, rfl⟩, hk⟩
  have := congrArg (fun f : A => (f : ℕ → ℤ) n) hk
  simp only at this
  rw [σ_pow_mul_u] at this
  simp at this

theorem not_P_39_T : ¬ P_39.left T := fun h => h ⟨e, orthogonalIdempotents_e, e_ne_zero⟩

instance : Nontrivial T := ⟨⟨e 0, 0, e_ne_zero 0⟩⟩

theorem localizationOf : LocalizationOf T A := ⟨Submonoid.powers σ, ⟨RingEquiv.refl _⟩⟩

end LocBouquet

end DartLean
