module

public import DartLean.Ring
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Domain

@[expose] public section

/-!
# Facchini's Witt-vector torch-ring construction

Alberto Facchini, *On the structure of torch rings*, Rocky Mountain J. Math. **13** (1983),
no. 3, 423–428, §1, p. 425 builds a torch ring of characteristic `p²` as follows.  Let `F` be a
field of characteristic `p`, let `S ⊆ F` be a subring and let `M ⊆ F` be an `S`-submodule of `F`
(in the intended application `S = V₁ ∩ V₂` for two independent maximal valuation subrings of `F`
and `M = M₁ = max(V₁)`).  Inside the length-two Witt vectors `W₂(F)` — which as a *set* is
`F × F` with Facchini's explicit Witt addition and multiplication

```
(x₁, y₁) + (x₂, y₂) = (x₁ + x₂, y₁ + y₂ - Σ …)      (x₁, y₁) * (x₂, y₂) = (x₁x₂, x₁ᵖ y₂ + x₂ᵖ y₁)
```

— put `T = {(x, y) : x ∈ S}` and `I = {(0, y) : y ∈ M}`.  Then `T` is a subring, `I` is an ideal
of `T`, and `R = T ⧸ I` has characteristic `p²`.

This file is the *ring-theoretic* half of that construction, stated for an arbitrary
`(S, M)`: everything here is unconditional.  The half that is **not** here is the input
`(F, V₁, V₂)`.
-/

namespace DartLean

namespace R_146

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [CommRing F] [CharP F p]

/-! ### The constant coefficient of a length-two truncated Witt vector -/

/-- The `0`-th (constant) coefficient `W₂(F) →+* F`, i.e. Facchini's first projection
`(x, y) ↦ x`.  It is a ring homomorphism because `WittVector.constantCoeff` is one and the
truncation `WittVector p F ↠ W₂(F)` is surjective. -/
noncomputable def constCoeff : TruncatedWittVector p 2 F →+* F where
  toFun x := x.coeff 0
  map_one' := by
    have h : (1 : TruncatedWittVector p 2 F) = WittVector.truncate 2 (1 : WittVector p F) := (map_one _).symm
    rw [h, WittVector.coeff_truncate, Fin.val_zero, WittVector.one_coeff_zero]
  map_mul' := by
    intro x y
    obtain ⟨X, rfl⟩ := WittVector.truncate_surjective p 2 F x
    obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective p 2 F y
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate,
      WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero]
  map_zero' := by
    have h : (0 : TruncatedWittVector p 2 F) = WittVector.truncate 2 (0 : WittVector p F) := (map_zero _).symm
    rw [h, WittVector.coeff_truncate, Fin.val_zero, WittVector.zero_coeff]
  map_add' := by
    intro x y
    obtain ⟨X, rfl⟩ := WittVector.truncate_surjective p 2 F x
    obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective p 2 F y
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate,
      WittVector.coeff_truncate, Fin.val_zero, WittVector.add_coeff_zero]

omit [CharP F p] in
@[simp]
theorem constCoeff_apply (x : TruncatedWittVector p 2 F) : constCoeff x = x.coeff 0 := rfl

/-! ### The two coefficient formulas the construction actually needs -/

omit [CharP F p] in
/-- On the kernel of the constant coefficient, addition is componentwise: this is the
`x₁ = x₂ = 0` case of Facchini's addition law.  Structurally, both arguments are
Verschiebungs and `V` is additive. -/
theorem add_coeff_one_of_coeff_zero (x y : TruncatedWittVector p 2 F)
    (hx : x.coeff 0 = 0) (hy : y.coeff 0 = 0) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 := by
  obtain ⟨X, rfl⟩ := WittVector.truncate_surjective p 2 F x
  obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective p 2 F y
  rw [WittVector.coeff_truncate, Fin.val_zero] at hx hy
  rw [← map_add]
  simp only [WittVector.coeff_truncate, Fin.val_one]
  have hX : X = verschiebung (X.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung (x := X) (n := 1)
      (by intro i hi; interval_cases i; exact hx)
  have hY : Y = verschiebung (Y.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung (x := Y) (n := 1)
      (by intro i hi; interval_cases i; exact hy)
  calc (X + Y).coeff 1
      = (verschiebung (X.shift 1) + verschiebung (Y.shift 1)).coeff 1 := by rw [← hX, ← hY]
    _ = (verschiebung (X.shift 1 + Y.shift 1)).coeff 1 := by rw [map_add]
    _ = (X.shift 1 + Y.shift 1).coeff 0 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, WittVector.verschiebung_coeff_succ]
    _ = X.coeff 1 + Y.coeff 1 := by
        rw [WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff]

/-- Facchini's multiplication law restricted to the kernel of the constant coefficient:
`(0, y) * (x', y') = (0, x'ᵖ y)`.  (Proved via the projection formula `V a * z = V (a * F z)`;
only `CharP F p` is needed, not perfectness.) -/
theorem mul_coeff_one_of_coeff_zero (x y : TruncatedWittVector p 2 F) (hx : x.coeff 0 = 0) :
    (x * y).coeff 1 = x.coeff 1 * y.coeff 0 ^ p := by
  obtain ⟨X, rfl⟩ := WittVector.truncate_surjective p 2 F x
  obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective p 2 F y
  rw [WittVector.coeff_truncate, Fin.val_zero] at hx
  have hX : X = verschiebung (X.shift 1) := by
    simpa using WittVector.eq_iterate_verschiebung (x := X) (n := 1)
      (by intro i hi; interval_cases i; exact hx)
  have key : (X * Y).coeff 1 = X.coeff 1 * Y.coeff 0 ^ p := by
    calc (X * Y).coeff 1
        = (verschiebung (X.shift 1 * frobenius Y)).coeff 1 := by
          rw [WittVector.verschiebung_mul_frobenius, ← hX]
      _ = (X.shift 1 * frobenius Y).coeff 0 := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, WittVector.verschiebung_coeff_succ]
      _ = X.coeff 1 * Y.coeff 0 ^ p := by
          rw [WittVector.mul_coeff_zero, WittVector.shift_coeff,
            WittVector.coeff_frobenius_charP]
  rw [← map_mul]
  simp only [WittVector.coeff_truncate, Fin.val_one, Fin.val_zero]
  exact key

/-! ### `T` and `I` -/

variable (S : Subring F) (M : AddSubgroup F)

/-- Facchini's `T = {(x, y) ∈ W₂(F) : x ∈ S}`, the preimage of `S` under the constant
coefficient. -/
noncomputable def T : Subring (TruncatedWittVector p 2 F) := S.comap constCoeff

omit [CharP F p] in
@[simp]
theorem mem_T {x : TruncatedWittVector p 2 F} : x ∈ T (p := p) S ↔ x.coeff 0 ∈ S := Iff.rfl

/-- Facchini's `I = {(0, y) : y ∈ M}`.  It is an ideal of `T` precisely because `M` is stable
under multiplication by `S` (in the application `S ⊆ V₁` and `M = max V₁`). -/
noncomputable def torchIdeal (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) : Ideal ↥(T (p := p) S) where
  carrier := {w | (w : TruncatedWittVector p 2 F).coeff 0 = 0 ∧
                  (w : TruncatedWittVector p 2 F).coeff 1 ∈ M}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · change ((0 : TruncatedWittVector p 2 F)).coeff 0 = 0
      simp
    · change ((0 : TruncatedWittVector p 2 F)).coeff 1 ∈ M
      simp
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨?_, ?_⟩
    · change ((a : TruncatedWittVector p 2 F) + b).coeff 0 = 0
      have := constCoeff.map_add (a : TruncatedWittVector p 2 F) b
      simp only [constCoeff_apply] at this
      rw [this, ha0, hb0, add_zero]
    · change ((a : TruncatedWittVector p 2 F) + b).coeff 1 ∈ M
      rw [add_coeff_one_of_coeff_zero _ _ ha0 hb0]
      exact M.add_mem ha1 hb1
  smul_mem' := by
    rintro c w ⟨hw0, hw1⟩
    have hc : (c : TruncatedWittVector p 2 F).coeff 0 ∈ S := c.property
    refine ⟨?_, ?_⟩
    · change ((c : TruncatedWittVector p 2 F) * w).coeff 0 = 0
      have := constCoeff.map_mul (c : TruncatedWittVector p 2 F) w
      simp only [constCoeff_apply] at this
      rw [this, hw0, mul_zero]
    · change ((c : TruncatedWittVector p 2 F) * w).coeff 1 ∈ M
      rw [mul_comm, mul_coeff_one_of_coeff_zero _ _ hw0, mul_comm]
      exact hM _ (S.pow_mem hc p) _ hw1

/-- **Facchini's torch ring** `R = T ⧸ I`, for an arbitrary pair `(S, M)`. -/
abbrev TorchRing (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) : Type _ :=
  ↥(T (p := p) S) ⧸ torchIdeal S M hM

noncomputable instance (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) :
    CommRing (TorchRing S M hM) := Ideal.Quotient.commRing _

/-! ### Nontriviality and characteristic -/

variable {S M}

omit [CharP F p] in
theorem coeff_zero_one : ((1 : TruncatedWittVector p 2 F)).coeff 0 = 1 := constCoeff.map_one

theorem coeff_zero_natCast_p : ((p : TruncatedWittVector p 2 F)).coeff 0 = 0 := by
  have h : (p : TruncatedWittVector p 2 F) = WittVector.truncate 2 (p : WittVector p F) := (map_natCast _ p).symm
  rw [h, WittVector.coeff_truncate, Fin.val_zero, WittVector.coeff_p_zero]

theorem coeff_one_natCast_p : ((p : TruncatedWittVector p 2 F)).coeff 1 = 1 := by
  have h : (p : TruncatedWittVector p 2 F) = WittVector.truncate 2 (p : WittVector p F) := (map_natCast _ p).symm
  rw [h, WittVector.coeff_truncate, Fin.val_one, WittVector.coeff_p_one]

theorem natCast_p_sq_eq_zero : ((p : TruncatedWittVector p 2 F)) ^ 2 = 0 := by
  have h : (p : TruncatedWittVector p 2 F) ^ 2 = WittVector.truncate 2 ((p : WittVector p F) ^ 2) := by
    rw [map_pow, map_natCast]
  rw [h]
  ext i
  rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
  exact WittVector.coeff_p_pow_eq_zero p F (Nat.ne_of_lt i.is_lt)

theorem torchIdeal_ne_top [Nontrivial F] (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) :
    torchIdeal S M hM ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one]
  rintro ⟨h0, -⟩
  rw [show ((1 : ↥(T (p := p) S)) : TruncatedWittVector p 2 F) = 1 from rfl,
    coeff_zero_one] at h0
  exact one_ne_zero h0

instance instNontrivial [Nontrivial F] (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) :
    Nontrivial (TorchRing S M hM) :=
  Ideal.Quotient.nontrivial_iff.mpr (torchIdeal_ne_top hM)

/-- The characteristic of Facchini's ring is `p²` — the whole point of the example: a torch ring
of characteristic `p²` admits no ring homomorphism `R/N(R) → R` (the quotient has characteristic
`p`), hence is not a trivial extension. -/
theorem charP_torchRing [Nontrivial F] (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) (h1 : (1 : F) ∉ M) :
    CharP (TorchRing S M hM) (p ^ 2) := by
  -- `p ≠ 0` in the quotient
  have hne : (p : TorchRing S M hM) ≠ 0 := by
    have hcoe : ((p : ↥(T (p := p) S)) : TruncatedWittVector p 2 F) = (p : TruncatedWittVector p 2 F) := by
      push_cast; rfl
    intro h
    rw [show (p : TorchRing S M hM) = Ideal.Quotient.mk _ (p : ↥(T (p := p) S)) from
      (map_natCast _ p).symm, Ideal.Quotient.eq_zero_iff_mem] at h
    obtain ⟨-, h1'⟩ := h
    rw [hcoe, coeff_one_natCast_p] at h1'
    exact h1 h1'
  have hzero : ((p : TorchRing S M hM)) ^ 2 = 0 := by
    rw [show (p : TorchRing S M hM) = Ideal.Quotient.mk _ (p : ↥(T (p := p) S)) from
      (map_natCast _ p).symm, ← map_pow]
    have : ((p : ↥(T (p := p) S))) ^ 2 = 0 := by
      apply Subtype.ext
      push_cast
      exact natCast_p_sq_eq_zero
    rw [this, map_zero]
  obtain ⟨c, hc⟩ := CharP.exists (TorchRing S M hM)
  have hdvd : c ∣ p ^ 2 := by
    rw [← CharP.cast_eq_zero_iff (TorchRing S M hM) c]
    push_cast
    exact hzero
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  interval_cases k
  · exfalso
    have hc1 : CharP (TorchRing S M hM) 1 := by simpa using hc
    exact CharP.false_of_nontrivial_of_char_one (R := TorchRing S M hM)
  · exfalso
    apply hne
    simpa using (CharP.cast_eq_zero_iff (TorchRing S M hM) (p ^ 1) p).mpr (by simp)
  · exact hc

/-! ### The nil ideal, and the idempotents

The kernel of the constant coefficient consists of square-zero elements, and modulo it the
construction returns `S`.  Since `S` sits inside a field it is a domain, so `R` has no
idempotents other than `0` and `1` — DaRT records exactly this subset for `RING_000146`, and
it holds for *every* instance of Facchini's construction, independently of the choice of
`(V₁, V₂)`. -/

/-- Two elements of `W₂(F)` with vanishing constant coefficient multiply to `0`
(`(0,y)(0,y') = (0, 0)`). -/
theorem mul_eq_zero_of_coeff_zero (x y : TruncatedWittVector p 2 F)
    (hx : x.coeff 0 = 0) (hy : y.coeff 0 = 0) : x * y = 0 := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [TruncatedWittVector.coeff_zero]
  fin_cases i
  · change (x * y).coeff 0 = 0
    have h := constCoeff.map_mul x y
    simp only [constCoeff_apply] at h
    rw [h, hx, zero_mul]
  · change (x * y).coeff 1 = 0
    rw [mul_coeff_one_of_coeff_zero x y hx, hy, zero_pow hp.out.ne_zero, mul_zero]

variable (S M)

/-- The constant coefficient, restricted to `T`: a ring hom `T →+* F` whose image is `S`. -/
noncomputable def subConstCoeff : ↥(T (p := p) S) →+* F :=
  constCoeff.comp (T (p := p) S).subtype

/-- `I` is contained in the kernel of the constant coefficient, so the latter descends to
`R = T ⧸ I`.  (Its image is `S`, i.e. this is the quotient map `R ↠ R/N(R) ≅ S`.) -/
noncomputable def quotConstCoeff (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) :
    TorchRing S M hM →+* F :=
  Ideal.Quotient.lift _ (subConstCoeff S) (by rintro a ⟨h0, -⟩; exact h0)

variable {S M}

theorem eq_zero_of_quotConstCoeff_eq_zero (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M)
    (x : TorchRing S M hM) (hx : IsIdempotentElem x) (h0 : quotConstCoeff S M hM x = 0) :
    x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : (a : TruncatedWittVector p 2 F).coeff 0 = 0 := h0
  have haa : a * a = 0 := by
    apply Subtype.ext
    push_cast
    exact mul_eq_zero_of_coeff_zero _ _ ha ha
  calc (Ideal.Quotient.mk (torchIdeal S M hM) a)
      = Ideal.Quotient.mk (torchIdeal S M hM) a * Ideal.Quotient.mk (torchIdeal S M hM) a :=
        hx.symm
    _ = Ideal.Quotient.mk (torchIdeal S M hM) (a * a) := by rw [map_mul]
    _ = 0 := by rw [haa, map_zero]

/-- **`R` is connected**: the only idempotents of Facchini's ring are `0` and `1`, for every
choice of `(S, M)`.  DaRT records `Idempotents = {0, 1}` for `RING_000146`; this proves it for
the whole family. -/
theorem isIdempotentElem_eq [IsDomain F] (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M)
    (e : TorchRing S M hM) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hF : quotConstCoeff S M hM e * quotConstCoeff S M hM e = quotConstCoeff S M hM e := by
    rw [← map_mul, he]
  have hfac : quotConstCoeff S M hM e * (quotConstCoeff S M hM e - 1) = 0 := by
    rw [mul_sub, mul_one, hF, sub_self]
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (eq_zero_of_quotConstCoeff_eq_zero hM e he h)
  · right
    have h1 : quotConstCoeff S M hM (1 - e) = 0 := by
      rw [map_sub, map_one, sub_eq_zero.mp h, sub_self]
    have := eq_zero_of_quotConstCoeff_eq_zero hM (1 - e) he.one_sub h1
    linear_combination (norm := ring_nf) -this

theorem idempotents_torchRing [IsDomain F]
    (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M) :
    idempotents (TorchRing S M hM) = {0, 1} := by
  ext e
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun he => isIdempotentElem_eq hM e he,
    by rintro (rfl | rfl) <;> simp [IsIdempotentElem]⟩

end R_146

end DartLean
