module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_162.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_162.RankCompletion
public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.BaerStar.HatRank
public import DartLean.Slop.Regular.GoodearlSimple
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

/-! # `R_162`: ring-property facts

Proofs of `P_m` facts about `R_162` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000162` is a prime ring

`S` is prime (`Kaplansky.prime_of_isFactor`: Kaplansky 1951, Thm 2.3 + Cor. 1, p. 237, in a
factor), primeness is left–right symmetric, and it passes from `Sᵐᵒᵖ` to `Qˡ_max(Sᵐᵒᵖ)`
(`MaxLeftQuotientRing.prime_of_prime`) and back to `(Qˡ_max(Sᵐᵒᵖ))ᵐᵒᵖ = R_162 prm`.  Consequently
`R_162 prm` has no central idempotents besides `0, 1` (directly irreducible), the input
`GoodearlSimple.isSimpleRing_of_isCSRing_of_directlyIrreducible` needs for `P_3` once Stage E
provides two-sided self-injectivity. -/


private theorem prime_op_of_prime {R : Type*} [Ring R]
    (hR : ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∀ a b : Rᵐᵒᵖ, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
  intro a b h
  rcases hR b.unop a.unop fun r => by
      simpa [mul_assoc] using congrArg MulOpposite.unop (h (MulOpposite.op r)) with h' | h'
  · exact Or.inr (MulOpposite.unop_injective h')
  · exact Or.inl (MulOpposite.unop_injective h')

/-- `RING_000162` is a **prime ring**. -/
theorem R_162.prime (prm : R_162.Param) {a b : R_162 prm} (h : ∀ r, a * r * b = 0) :
    a = 0 ∨ b = 0 :=
  prime_op_of_prime (R := MaxLeftQuotientRing prm.Sᵐᵒᵖ)
    (fun _ _ => MaxLeftQuotientRing.prime_of_prime
      (prime_op_of_prime fun _ _ => Kaplansky.prime_of_isFactor prm.awstar prm.factor))
    a b h

/-- `RING_000162` is **directly irreducible**: its only central idempotents are `0` and `1`. -/
theorem R_162.eq_zero_or_eq_one_of_central (prm : R_162.Param) {e : R_162 prm}
    (he : IsIdempotentElem e) (hc : ∀ x, e * x = x * e) : e = 0 ∨ e = 1 := by
  rcases R_162.prime prm (a := e) (b := 1 - e) fun r => by
      rw [hc, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero] with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm


end


section

/-! ### `RING_000162` is simple (`PROP_000003`, recorded `true`)

Goodearl (1974, Thm 2) cites Roos.  We argue on the rank completion `Ŝ ≅ R_162 prm`
(`R_162.Param.hatEquiv`): `Ŝ` is regular, left self-injective
(`BaerStar.BaerDimData.injective_hat`, Goodearl *VNR* 19.7), hence left CS and Baer, directly
finite (it has a rank function), and directly irreducible (`R_162` is prime:
`R_162.eq_zero_or_eq_one_of_central`).  Goodearl *VNR* 9.25
(`isSimpleRing_of_isCSRing_of_directlyIrreducible`) makes it simple. -/



/-- **`RING_000162` is a simple ring.** -/
@[dart_ring_property]
theorem P_3_R_162 (prm : R_162.Param) : P_3 (R_162 prm) := by
  set H := prm.baerDimData
  have hinj := H.injective_hat
  have : Nontrivial H.Hat := prm.hatEquiv.symm.injective.nontrivial
  have hirr : ∀ e : H.Hat, IsIdempotentElem e → (∀ x : H.Hat, e * x = x * e) → e = 0 ∨ e = 1 := by
    intro e he hc
    have he' : IsIdempotentElem (prm.hatEquiv e) := by
      change prm.hatEquiv e * prm.hatEquiv e = prm.hatEquiv e
      rw [← map_mul, he.eq]
    rcases R_162.eq_zero_or_eq_one_of_central prm he' (fun x => by
        obtain ⟨y, rfl⟩ := prm.hatEquiv.surjective x
        rw [← map_mul, ← map_mul, hc]) with h | h
    · exact Or.inl (prm.hatEquiv.injective (h.trans (map_zero _).symm))
    · exact Or.inr (prm.hatEquiv.injective (h.trans (map_one _).symm))
  have hs : IsSimpleRing H.Hat :=
    isSimpleRing_of_isCSRing_of_directlyIrreducible H.isVonNeumannRegular_hat
      (isCSRing_of_injective hinj) (Module.Baer.of_injective hinj) hirr H.isDedekindFinite_hat
  change IsSimpleRing (R_162 prm)
  exact IsSimpleRing.of_ringEquiv prm.hatEquiv hs

end

section

/-- DART records `PROP_000014` (von Neumann regular) as **true** for `RING_000162`.

A C\*-algebra `S` is right nonsingular (`isLeftNonsingular_op_of_cstarAlgebra`: the involution
is proper), so by Johnson–Utumi (Goodearl, *Ring Theory: Nonsingular Rings and Modules*,
Theorem 2.31, p. 60; `MaxLeftQuotientRing.isVonNeumannRegular` on `Sᵐᵒᵖ`) its maximal right
quotient ring `Qʳ_max(S) = (Qˡ_max(Sᵐᵒᵖ))ᵐᵒᵖ` is regular.  Only the C\*-identity is used; the
AW\*/factor/type hypotheses are not. -/
@[dart_ring_property]
theorem P_14_R_162 (prm : R_162.Param) : P_14 (R_162 prm) :=
  P_14.symmetric (R := MaxLeftQuotientRing prm.Sᵐᵒᵖ)
    (MaxLeftQuotientRing.isVonNeumannRegular (isLeftNonsingular_op_of_cstarAlgebra prm.S))

end

section

/-! ### `RING_000162` is neither left nor right Artinian

DaRT records `¬PROP_000063` on both sides.  Goodearl (1974, Thm 2, p. 87) cites Roos (`Q` not of
type I ⇒ not Artinian); we argue directly: a type II AW\*-algebra has no minimal projection
(`Kaplansky.exists_strictAnti_projections`, from axiom (B)), so there is a strictly decreasing
chain of projections `e₀ > e₁ > ⋯` in `S ⊆ Qʳ_max(S)`, and the principal left ideals `Q eₙ`
(resp. right ideals `eₙ Q`) strictly decrease. -/



/-- A chain of idempotents `e₀ ≥ e₁ ≥ ⋯` (`eₙ₊₁ eₙ = eₙ₊₁ = eₙ eₙ₊₁`) that is strictly decreasing
gives a strictly decreasing chain of principal left ideals `R eₙ`. -/
theorem not_isArtinianRing_of_idempotent_chain {R : Type*} [Ring R] (e : ℕ → R)
    (hidem : ∀ n, e n * e n = e n) (h1 : ∀ n, e (n + 1) * e n = e (n + 1))
    (h2 : ∀ n, e n * e (n + 1) = e (n + 1)) (hne : ∀ n, e (n + 1) ≠ e n) :
    ¬ IsArtinianRing R := by
  intro hA
  let I : ℕ → Submodule R R := fun n => Submodule.span R {e n}
  have hI : StrictAnti I := strictAnti_nat_of_succ_lt fun n => by
    refine lt_of_le_of_ne ?_ fun heq => hne n ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨e (n + 1), by rw [smul_eq_mul, h1]⟩
    · have hmem : e n ∈ I (n + 1) := by
        rw [heq]; exact Submodule.mem_span_singleton_self _
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 hmem
      rw [← h2 n, ← hq, smul_eq_mul, mul_assoc, hidem]
  exact not_strictAnti_of_wellFoundedLT I hI

private theorem chain_R_162 (prm : R_162.Param) :
    ∃ e : ℕ → prm.S, (∀ n, e n * e n = e n) ∧ (∀ n, e (n + 1) * e n = e (n + 1)) ∧
      (∀ n, e n * e (n + 1) = e (n + 1)) ∧ ∀ n, e (n + 1) ≠ e n := by
  obtain ⟨e, hp, -, hle, hne⟩ :=
    Kaplansky.exists_strictAnti_projections prm.awstar prm.typeII.1
  refine ⟨e, fun n => (hp n).isIdempotentElem.eq, fun n => ?_, hle, hne⟩
  have := congrArg star (hle n)
  simpa [star_mul, (hp n).isSelfAdjoint.star_eq, (hp (n + 1)).isSelfAdjoint.star_eq] using this

/-- **`PROP_000063` (Artinian) fails for `RING_000162`, on the left.** -/
@[dart_ring_property]
theorem not_P_63_left_R_162 (prm : R_162.Param) : ¬ P_63.left (R_162 prm) := by
  obtain ⟨e, hidem, h1, h2, hne⟩ := chain_R_162 prm
  let u : ℕ → R_162 prm := fun n => MaxRightQuotientRing.ofRing (e n)
  refine not_isArtinianRing_of_idempotent_chain u (fun n => ?_) (fun n => ?_) (fun n => ?_)
    (fun n h => hne n (MaxRightQuotientRing.ofRing_injective h))
  · change MaxRightQuotientRing.ofRing _ * MaxRightQuotientRing.ofRing _ = _
    rw [← map_mul, hidem]
  · change MaxRightQuotientRing.ofRing _ * MaxRightQuotientRing.ofRing _ = _
    rw [← map_mul, h1]
  · change MaxRightQuotientRing.ofRing _ * MaxRightQuotientRing.ofRing _ = _
    rw [← map_mul, h2]

/-- **`PROP_000063` (Artinian) fails for `RING_000162`, on the right.** -/
@[dart_ring_property]
theorem not_P_63_right_R_162 (prm : R_162.Param) : ¬ P_63.right (R_162 prm) := by
  obtain ⟨e, hidem, h1, h2, hne⟩ := chain_R_162 prm
  let u : ℕ → (R_162 prm)ᵐᵒᵖ := fun n => MulOpposite.op (MaxRightQuotientRing.ofRing (e n))
  refine not_isArtinianRing_of_idempotent_chain u (fun n => ?_) (fun n => ?_) (fun n => ?_)
    (fun n h => hne n (MaxRightQuotientRing.ofRing_injective (MulOpposite.op_injective h)))
  · change MulOpposite.op _ * MulOpposite.op _ = _
    rw [← MulOpposite.op_mul, ← map_mul, hidem]
  · change MulOpposite.op _ * MulOpposite.op _ = _
    rw [← MulOpposite.op_mul, ← map_mul, h2]
  · change MulOpposite.op _ * MulOpposite.op _ = _
    rw [← MulOpposite.op_mul, ← map_mul, h1]

end

section

/-- DART records `PROP_000080` (self-injective) **on the right** as true for `RING_000162`.

`P_80.right (R_162 prm)` is left self-injectivity of `(R_162 prm)ᵐᵒᵖ =
(Qˡ_max(Sᵐᵒᵖ))ᵐᵒᵖᵐᵒᵖ ≅ Qˡ_max(Sᵐᵒᵖ)`, i.e. right self-injectivity of `Qʳ_max(S)`.  `S` is right
nonsingular (proper involution), so Johnson–Utumi (Goodearl, *Ring Theory: Nonsingular Rings
and Modules*, Theorem 2.31, p. 60; `MaxLeftQuotientRing.injective` on `Sᵐᵒᵖ`) applies.

The **left** cell is `P_80_left_R_162` below. -/
@[dart_ring_property]
theorem P_80_right_R_162 (prm : R_162.Param) : P_80.right (R_162 prm) :=
  P_80.well_defined (R := MaxLeftQuotientRing prm.Sᵐᵒᵖ) (S := (R_162 prm)ᵐᵒᵖ)
    (RingEquiv.opOp _)
    (MaxLeftQuotientRing.injective (isLeftNonsingular_op_of_cstarAlgebra prm.S))

/-- DART records `PROP_000080` (self-injective) **on the left** as true for `RING_000162`.

Goodearl (1974) cites Roos (`Qʳ_max(S) = Qˡ_max(S)` for a finite AW\*-algebra).  We argue instead
through the rank completion (rank completion route): `R_162 prm ≅ Ŝ`, the completion of `S` in the
rank metric `N x = D (LP x)` (`R_162.Param.hatEquiv`), `Ŝ` is regular with the rank function `N̂`
(`BaerStar.BaerDimData.hatRankFunction`) and complete, hence left self-injective by Goodearl,
*Von Neumann Regular Rings*, Theorem 19.7 (`BaerStar.BaerDimData.injective_hat`). -/
@[dart_ring_property]
theorem P_80_left_R_162 (prm : R_162.Param) : P_80.left (R_162 prm) :=
  P_80.well_defined prm.hatEquiv prm.baerDimData.injective_hat

end

section

universe u

/-- `RING_000162` is involutive (`PROP_000163`): it is the rank completion `Ŝ` of the
`AW*`-algebra `S`, and `Ŝ` carries a `*`-ring structure (`BaerStar.BaerDimData.Hat`). -/
@[dart_ring_property]
theorem P_163_R_162 (prm : R_162.Param.{u}) : P_163 (R_162 prm) :=
  P_163.well_defined prm.hatEquiv ⟨inferInstance⟩

end

end DartLean
