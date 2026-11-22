module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_190
public import DartLean.Slop.RingTheorems.T_274
public import DartLean.Slop.RingTheorems.T_278
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.Annihilators.BaerCoHopfianSemiprimary
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingTheorems.T_101167.RightHereditaryCorner

@[expose] public section

/-! # `T_101167` — left finitely cogenerated ∧ right hereditary ⟹ left Artinian

**Proof.**  Write `S = Soc(_R R)` (finitely generated and essential, as `R` is left finitely
cogenerated) and `J = J(R)`.

1. *`R` is semiprimary* (`T101167.isSemiprimaryRing`).  `R` has finite left uniform dimension,
   so `1 = e₁ + ⋯ + eₙ` with orthogonal primitive idempotents.  Fix a primitive `e` and
   `0 ≠ d ∈ eRe`.  Right p.p. makes `eRe` a domain acting faithfully on `Re`; so `n ↦ nd` is an
   injective, hence surjective, endomorphism of the Artinian left module `N = Se ≠ 0`.  The right
   ideal `NR` is projective, and its dual basis gives an `eRe`-linear `φ : N → eRe` with
   `t = φ(n₀) ≠ 0`; writing `n₀ = mt` gives `φ(m) = e`, and `m = m'd` gives `φ(m')d = e`.  So each
   `eᵢ` is local with `eᵢJeᵢ = 0`: `R` is semiperfect and `Jⁿ = 0`.
2. A semiprimary ring that is right (semi)hereditary is left hereditary (`T_190`).
3. Left finitely cogenerated rings have finite left uniform dimension (`T_278`), and a left
   hereditary ring of finite left uniform dimension is left Noetherian (`T_274_mirror`).
4. A semiprimary left Noetherian ring is left Artinian (Hopkins–Levitzki,
   `IsSemiprimaryRing.isNoetherian_iff_isArtinian`).

Literature: the semiprimary step is this project's own argument.
No source stating this rule is known among the Colby–Rutter / Harada-type QF-3 hereditary
results, so it is uncited.

The hypotheses are sharp: semihereditary (R) instead of hereditary (R) fails, and the right-hand
conclusion fails (`[[ℝ, ℝ], [0, ℚ]]` is left finitely cogenerated, right hereditary, left Artinian
and not right Artinian).
-/

namespace DartLean

universe u

namespace T101167

variable {R : Type u} [Ring R]

/-- **Step 1 of T_101167**: a left finitely cogenerated, right hereditary ring is semiprimary.

`R` is orthogonally finite (finite left uniform dimension, `T_278`, `T_114`), so `1` is a finite
sum of orthogonal primitive idempotents.  For a primitive `e`, every nonzero `d ∈ eRe` is left
invertible in `eRe` (`RHerCorner.exists_corner_leftInv`, applied to the socle, which is two-sided,
Artinian because finitely generated and semisimple, and essential).  Hence each `e` is local and
`eJe = 0`, so `R` is semiperfect and `J` is nilpotent (`BaerCoHopfian.jacobson_pow_eq_bot`). -/
theorem isSemiprimaryRing (h103 : P_103.{u}.left R) (h70 : P_70.right R) :
    IsSemiprimaryRing R := by
  have h39 : P_39 R := T_114 (Or.inl (T_278 h103))
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr (fg_socle_of_P_103 h103)
  have : IsArtinian R (Ring.socle R) := inferInstance
  have hess : IsEssential (Ring.socle R) := essSocle_of_finitelyCogenerated h103
  have hS : ∀ e : R, IsIdempotentElem e → e ≠ 0 → ∃ s ∈ Ring.socle R, s * e ≠ 0 := by
    intro e hei he0
    have hK : (Ideal.span {e} : Ideal R) ≠ ⊥ := by
      intro h
      apply he0
      have : e ∈ (Ideal.span {e} : Ideal R) := Ideal.subset_span rfl
      rw [h] at this
      simpa using this
    obtain ⟨z, ⟨hzS, hzK⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hK)
    refine ⟨z, hzS, ?_⟩
    rwa [(TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hzK]
  have hinv : ∀ {e d : R}, TauCeti.IsPrimitiveIdempotent e → e * d = d → d * e = d → d ≠ 0 →
      ∃ b : R, e * b = b ∧ b * e = b ∧ b * d = e :=
    fun he hed hde hd => RHerCorner.exists_corner_leftInv h70 (Ring.socle R) hS he hed hde hd
  have hloc : ∀ {e : R}, TauCeti.IsPrimitiveIdempotent e → IsLocalIdempotent e := by
    intro e he
    have hei := he.isIdempotentElem
    refine isLocalIdempotent_of_leftInv_dichotomy hei he.ne_zero fun a hea hae => ?_
    by_cases ha : a = 0
    · exact Or.inr ⟨e, hei.eq, hei.eq, by rw [ha, sub_zero, hei.eq]⟩
    · exact Or.inl (hinv he hea hae ha)
  have hJ : ∀ {e : R}, TauCeti.IsPrimitiveIdempotent e → ∀ x ∈ Ring.jacobson R,
      e * x * e = 0 := by
    intro e he x hx
    have hei := he.isIdempotentElem
    by_contra hd
    obtain ⟨b, -, -, hb⟩ := hinv he
      (by rw [← mul_assoc, ← mul_assoc, hei.eq]) (by rw [mul_assoc, hei.eq]) hd
    have heJ : e ∈ Ring.jacobson R := by
      rw [← hb]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx))
    have hu : IsUnit (1 - e) := by
      have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp heJ (-1)
      simpa [sub_eq_add_neg] using h
    apply he.ne_zero
    have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hei.eq, sub_self]
    exact hu.mul_left_eq_zero.mp this
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one h39
  have hsp := isSemiperfectRing_of_sum_local (fun x hx => Or.inr (hloc (hprim x hx))) hsum
  refine ⟨hsp.1, ⟨l.length, ?_⟩⟩
  let e : Fin l.length → R := fun i => l.get i
  have hsum' : ∑ i, e i = 1 := by
    rw [← hsum, ← List.sum_ofFn]
    simp [e, List.ofFn_getElem]
  have h := BaerCoHopfian.jacobson_pow_eq_bot (e := e)
    (fun i x hx => hJ (hprim _ (List.get_mem l i)) x hx) hsum'
  simpa using h

end T101167

variable {R : Type u} [Ring R]

/-- **T_101167** (matching `T_101167/LOG.yaml`, side codes `2:103 ∧ 3:70 ⟹ 2:63`): *a left finitely
cogenerated, right hereditary ring is left Artinian.* -/
@[dart_ring_theorem]
theorem T_101167 : P_103.{u}.left R ∧ P_70.right R → P_63.left R := by
  rintro ⟨h103, h70⟩
  have hsp : IsSemiprimaryRing R := T101167.isSemiprimaryRing h103 h70
  have h71r : P_71.right R := T_58 (R := Rᵐᵒᵖ) h70
  have h70l : P_70.left R := (T_190 ⟨Or.inr h71r, hsp⟩).1
  have h64 : P_64.left R := T_274_mirror ⟨T_278 h103, h70l⟩
  have : IsNoetherianRing R := h64
  exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := R) (M := R)).1 this

/-- The mirror of `T_101167` (`2:70 ∧ 3:103 ⟹ 3:63`): *a left hereditary, right finitely
cogenerated ring is right Artinian.* -/
theorem T_101167_mirror : P_70.left R ∧ P_103.{u}.right R → P_63.right R := by
  rintro ⟨h70, h103⟩
  exact T_101167 (R := Rᵐᵒᵖ) ⟨h103, P_70.well_defined (RingEquiv.opOp R) h70⟩

end DartLean
