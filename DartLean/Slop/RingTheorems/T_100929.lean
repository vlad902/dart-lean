module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.FPF.FPFSemiArtinianHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100929`: semiprime ∧ simple left socle ⟹ simple right socle

**Proof** (`SemiprimeSimpleSocle.exists_central`).  Let `R` be semiprime with `S = soc(_R R)` a minimal
left ideal.
1. Brauer's lemma (`exists_isIdempotentElem_of_isAtom`): `S = R e`, `e² = e ≠ 0`.
2. `S` is two-sided, so `e r ∈ R e`, i.e. `e r = e r e` for every `r`: `e R (1 - e) = 0`.
3. `a = (1 - e) x e` has `a r a = (1 - e) x (e r (1 - e)) x e = 0`, so `a = 0` by semiprimeness:
   `x e = e x e`.  With step 2, `e` is central.
4. `R e` minimal makes `e R e` a division ring (`exists_corner_inverse`), so `e R` is a minimal right
   ideal (corner criterion, which needs only semiprimeness: `isAtom_span_singleton_of_corner'`).
5. Every minimal right ideal is `f R` with `f² = f` (Brauer in `Rᵐᵒᵖ`); by step 4 read backwards
   `R f` is a minimal left ideal, so `f ∈ R e`, and `f ∈ e R` as `e` is central.  Hence
   `soc(R_R) = e R`, a minimal right ideal.

Consequently `R ≅ e R e × (1 - e) R` with `e R e` a division ring and `soc((1 - e) R) = 0` (not
needed here).  The rule is an iff in the sense that the mirror also holds.  No published source stating the rule is
known; the argument is the standard
Brauer-lemma one (Lam, *A First Course in Noncommutative Rings*, §10 and (21.13)).
-/

namespace SemiprimeSimpleSocle

variable {R : Type u} [Ring R]

/-- The corner criterion for a minimal left ideal under **semiprimeness** (the `Brauer.lean`
version `isAtom_span_singleton_of_corner` assumes primeness).  If `e ≠ 0` is idempotent and every
nonzero `e a e` has a left inverse in `e R e`, then `R e` is a minimal left ideal. -/
theorem isAtom_span_singleton_of_corner'
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hinv : ∀ a : R, e * a * e ≠ 0 → ∃ b : R, (e * b * e) * (e * a * e) = e) :
    IsAtom (Ideal.span ({e} : Set R)) := by
  refine ⟨span_singleton_ne_bot he0, fun J hJ => ?_⟩
  by_contra hJ0
  obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ0
  obtain ⟨t, ht⟩ := mem_span_singleton_iff.mp (hJ.le hyJ)
  have hye : y * e = y := by rw [← ht, mul_assoc, he.eq]
  have hex : ∃ s : R, e * s * y ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hy0 (hsemi y fun r => ?_)
    calc y * r * y = t * e * r * y := by rw [ht]
      _ = t * (e * r * y) := by simp only [mul_assoc]
      _ = 0 := by rw [hc r, mul_zero]
  obtain ⟨s, hs⟩ := hex
  have hform : e * (s * y) * e = e * s * y := by
    have h1 : e * (s * y) * e = e * s * (y * e) := by simp [mul_assoc]
    rw [h1, hye]
  obtain ⟨b, hb⟩ := hinv (s * y) (by rw [hform]; exact hs)
  rw [hform] at hb
  have heJ : e ∈ J := by
    have hmem : ((e * b * e) * (e * s)) * y ∈ J := J.smul_mem ((e * b * e) * (e * s)) hyJ
    rwa [mul_assoc (e * b * e) (e * s) y, hb] at hmem
  exact hJ.ne (le_antisymm hJ.le (span_singleton_le_iff.mpr heJ))

/-- **Structure of a semiprime ring with simple left socle.**  There is a central idempotent `e`
with `soc(_R R) = R e`, `soc(R_R) = e R`, both minimal. -/
theorem exists_central (hsemi : P_11 R) (h : IsAtom (Ring.socle R)) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ (∀ x : R, e * x = x * e) ∧
      Ring.socle R = Ideal.span {e} ∧
      Ring.socle Rᵐᵒᵖ = Ideal.span {MulOpposite.op e} ∧
      IsAtom (Ring.socle Rᵐᵒᵖ) := by
  obtain ⟨e, he, he0, hS⟩ := exists_isIdempotentElem_of_isAtom hsemi h
  -- Step 2: `e r = e r e`.
  have h2 : ∀ r : R, e * r * e = e * r := by
    intro r
    have hmem : e * r ∈ Ring.socle R :=
      Ideal.mul_mem_right _ _ (hS ▸ Ideal.mem_span_singleton_self e)
    rw [hS] at hmem
    obtain ⟨t, ht⟩ := mem_span_singleton_iff.mp hmem
    rw [← ht, mul_assoc, he.eq]
  -- Step 3: `x e = e x e`.
  have h3 : ∀ x : R, e * x * e = x * e := by
    intro x
    have h0 : (1 - e) * x * e = 0 := by
      refine hsemi _ fun r => ?_
      have hk : e * r * (1 - e) = 0 := by rw [mul_sub, mul_one, h2, sub_self]
      calc (1 - e) * x * e * r * ((1 - e) * x * e)
          = (1 - e) * x * (e * r * (1 - e)) * x * e := by simp only [mul_assoc]
        _ = 0 := by rw [hk]; simp
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hc : ∀ x : R, e * x = x * e := fun x => (h2 x).symm.trans (h3 x)
  have hA : IsAtom (Ideal.span ({e} : Set R)) := hS ▸ h
  have hAop := DartLean.FPFSemiArtinian.isAtom_span_singleton_op_of_semiprime hsemi he hA
  have hsoc : Ring.socle Rᵐᵒᵖ = Ideal.span {MulOpposite.op e} := by
    refine le_antisymm (TauCeti.socle_le fun m hm => ?_)
      (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hAop))
    have hm' : IsAtom m := isSimpleModule_iff_isAtom.mp hm
    obtain ⟨f, hf, -, rfl⟩ := exists_isIdempotentElem_of_isAtom (P_11.symmetric hsemi) hm'
    have hfu : IsIdempotentElem f.unop :=
      (MulOpposite.unop_mul f f).symm.trans (congrArg MulOpposite.unop hf.eq)
    have hL : IsAtom (Ideal.span ({f.unop} : Set R)) :=
      DartLean.SimpleInjectiveRules.isAtom_of_isAtom_op hsemi hfu (by simp only [MulOpposite.op_unop]; exact hm')
    have hle : Ideal.span ({f.unop} : Set R) ≤ Ring.socle R :=
      TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hL)
    rw [hS, span_singleton_le_iff] at hle
    obtain ⟨t, ht⟩ := mem_span_singleton_iff.mp hle
    rw [span_singleton_le_iff, mem_span_singleton_iff]
    refine ⟨MulOpposite.op t, ?_⟩
    rw [← MulOpposite.op_mul, hc, ht, MulOpposite.op_unop]
  exact ⟨e, he, he0, hc, hS, hsoc, hsoc ▸ hAop⟩

end SemiprimeSimpleSocle

variable {R : Type u} [Ring R]

/-- **T_100929** (matching `T_100929/LOG.yaml`, side codes `0:11 ∧ 2:98 ⟹ 3:98`):
*semiprime ∧ simple left socle ⟹ simple right socle.* -/
@[dart_ring_theorem]
theorem T_100929 : P_11 R ∧ P_98.left R → P_98.right R := by
  rintro ⟨hsemi, h98⟩
  obtain ⟨-, -, -, -, -, -, hat⟩ :=
    SemiprimeSimpleSocle.exists_central hsemi (isSimpleModule_iff_isAtom.mp h98)
  exact isSimpleModule_iff_isAtom.mpr hat

/-- The mirror of **T_100929**: *semiprime ∧ simple right socle ⟹ simple left socle.* -/
theorem T_100929_mirror : P_11 R ∧ P_98.right R → P_98.left R := fun ⟨h11, h98⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_100929 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h98⟩)

end DartLean
