module

public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect
public import DartLean.Slop.RingProperties.P_25.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100815` — left CS ∧ left co-Hopfian ∧ orthogonally finite ⟹ semiperfect

**Citation** (`T_100815/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Lemma 4.26 (p. 92) as applied in the proof of
Theorem 4.27 (4) ⟹ (1) (p. 93): *if `R` is I-finite (= orthogonally finite), `1 = e₁ + ⋯ + eₙ`
with primitive orthogonal `eᵢ`, each `eᵢR` is uniform because it is a CS module, and if
monomorphisms `R_R → R_R` are epic then `R` is semiperfect.*  That half of the proof uses only the
CS property, not quasi-continuity.

**Proof (left-handed).**  Orthogonal finiteness splits `1` into finitely many primitive orthogonal
idempotents (`exists_splitsIntoPrimitives_one`); for each, `R e` is uniform by left CS
(`CSOrthFinite.inf_ne_bot_of_le_span`).  For `a ∈ eRe` the kernels of right multiplication by `a`
and by `e - a` on `R e` meet in `0`, so one of them is `0`; padding with `1 - e` and left
co-Hopfian (`l(x) = 0 ⟹ x` a unit) invert that element in the corner
(`QuasiContinuousSemiperfect.exists_corner_leftInv_of_p83`).  So each `e` is a local idempotent
and `R` is semiperfect (Anderson–Fuller 27.6, `isSemiperfectRing_of_sum_local`).
-/

namespace CSCoHopfian

variable {R : Type u} [Ring R]

/-- In a left CS, left co-Hopfian ring every primitive idempotent is local (N&Y Lemma 4.26 with
the uniformity of `R e` supplied by CS instead of quasi-continuity). -/
theorem isLocalIdempotent_of_isPrimitiveIdempotent (hcs : IsCSRing R) (hco : P_83.left R)
    {e : R} (he : TauCeti.IsPrimitiveIdempotent e) : IsLocalIdempotent e := by
  have hei := he.isIdempotentElem
  refine isLocalIdempotent_of_leftInv_dichotomy hei he.ne_zero ?_
  intro a hea hae
  have hea' : e * (e - a) = e - a := by rw [mul_sub, hei.eq, hea]
  have hae' : (e - a) * e = e - a := by rw [sub_mul, hei.eq, hae]
  have hdisj : (Ideal.span {e} : Ideal R) ⊓ leftAnnihilator {a} ⊓
      ((Ideal.span {e} : Ideal R) ⊓ leftAnnihilator {e - a}) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro z ⟨⟨hz1, hz2⟩, ⟨-, hz3⟩⟩
    have hze : z * e = z := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hz1
    have h2 : z * a = 0 := mem_leftAnnihilator_singleton.mp hz2
    have h3 : z * (e - a) = 0 := mem_leftAnnihilator_singleton.mp hz3
    rw [mul_sub, h2, sub_zero, hze] at h3
    exact h3
  by_cases hk : (Ideal.span {e} : Ideal R) ⊓ leftAnnihilator {a} = ⊥
  · exact Or.inl (QuasiContinuousSemiperfect.exists_corner_leftInv_of_p83 hco hei hea hae hk)
  · by_cases hk' : (Ideal.span {e} : Ideal R) ⊓ leftAnnihilator {e - a} = ⊥
    · exact Or.inr (QuasiContinuousSemiperfect.exists_corner_leftInv_of_p83 hco hei hea' hae' hk')
    · exact absurd hdisj
        (CSOrthFinite.inf_ne_bot_of_le_span hcs he inf_le_left inf_le_left hk hk')

/-- Left CS ∧ left co-Hopfian ∧ orthogonally finite ⟹ semiperfect. -/
theorem P_25_of_P_110_left (h110 : P_110.left R) (h83 : P_83.left R) (h39 : P_39 R) : P_25 R := by
  obtain ⟨l, hprim, -, -, hsum⟩ := exists_splitsIntoPrimitives_one h39
  have hsp := isSemiperfectRing_of_sum_local (fun x hx => Or.inr
    (isLocalIdempotent_of_isPrimitiveIdempotent (isCSRing_of_P_110 h110) h83 (hprim x hx))) hsum
  have hsp' := isSemiperfectRing_iff_isArtinianRing.mp hsp
  exact ⟨hsp'.1, idempotentsLiftModJacobson_iff.mp hsp'.2⟩

end CSCoHopfian

variable {R : Type u} [Ring R]

/-- **T_100815** (DaRT side codes `2 ∧ 2 ∧ 0 ⟹ 0`): *left CS ∧ left co-Hopfian ∧ orthogonally finite
⟹ semiperfect*. -/
@[dart_ring_theorem]
theorem T_100815 : P_110.left R ∧ P_83.left R ∧ P_39 R → P_25 R := fun ⟨h110, h83, h39⟩ =>
  CSCoHopfian.P_25_of_P_110_left h110 h83 h39

/-- The mirror of **T_100815**: *right CS ∧ right co-Hopfian ∧ orthogonally finite ⟹ semiperfect*. -/
theorem T_100815_right : P_110.right R ∧ P_83.right R ∧ P_39 R → P_25 R := by
  rintro ⟨h110, h83, h39⟩
  have h39' : P_39 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_39).mp h39
  exact (SymmetricRingProperty.symmetric_iff' R P_25).mpr (T_100815 (R := Rᵐᵒᵖ) ⟨h110, h83, h39'⟩)

end DartLean
