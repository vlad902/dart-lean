module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.Rings.R_132.P_114
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

open MvPolynomial RingTheory.Sequence

namespace DartLean

universe u

/-! # `RING_000132` is a local complete intersection (`PROP_000129`)

Same recipe as `RING_000065` (`R_65/P_129.lean`): with `S = 𝔽[x, y, z]` and `p` the preimage of
`(x, y, z)`, localization commutes with the quotient, so
`S_p ⧸ (x² + y³ + z⁷) ≅ (A_132)_{(x,y,z)} = R_132`.  `S_p` is a regular local ring (a localization
of the regular ring `S`) and `[x² + y³ + z⁷]` is a regular sequence in the domain `S_p`
(`quotient_isCompleteIntersectionLocalRing_iff`).  No completion is needed. -/

namespace R_132

variable (prm : R_132.Param.{u})

/-- The prime of `𝔽[x, y, z]` over `(x, y, z)`. -/
noncomputable def p : Ideal (R_132Poly prm) := (m_132 prm).comap (π_132 prm)

instance p_isPrime : (p prm).IsPrime := Ideal.comap_isPrime _ _

/-- `S_p`, a regular local ring. -/
abbrev Sp := Localization.AtPrime (p prm)

instance Sp_isRegularLocalRing : IsRegularLocalRing (Sp prm) :=
  IsRegularRing.isRegularLocalRing_localization (p prm)

/-- The image of `x² + y³ + z⁷` in `S_p`. -/
noncomputable def g : Sp prm := algebraMap (R_132Poly prm) (Sp prm) (f_132 prm)

theorem J_eq : (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm))
    = Ideal.span {g prm} := by
  rw [Ideal.map_span]
  simp [g]

/-- `S_p ⧸ (x² + y³ + z⁷) ≅ R_132`. -/
noncomputable def quotEquiv :
    (Sp prm ⧸ (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm)))
      ≃+* R_132 prm := by
  set Q := R_132Poly prm ⧸ Ideal.span {f_132 prm}
  let e : Q ≃+* A_132 prm := RingEquiv.refl _
  set q : Ideal Q := (m_132 prm).comap (e : Q →+* A_132 prm) with hq
  have hsub : Algebra.algebraMapSubmonoid Q (p prm).primeCompl = q.primeCompl := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hz
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨r, hz, rfl⟩
  have hloc : IsLocalization (R := Q) q.primeCompl
      (Sp prm ⧸ (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm))) := by
    rw [← hsub]; infer_instance
  refine (IsLocalization.ringEquivOfRingEquiv (R := Q) (M := q.primeCompl)
    (T := (m_132 prm).primeCompl)
    (Sp prm ⧸ (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm)))
    (Localization.AtPrime (m_132 prm)) e ?_).trans
    (RingEquiv.refl (Localization.AtPrime (m_132 prm)) : Localization.AtPrime (m_132 prm) ≃+* R_132 prm)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨e.symm y, hy, rfl⟩

theorem J_ne_top : (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm)) ≠ ⊤ := by
  have : Nontrivial (Sp prm ⧸ (Ideal.span {f_132 prm}).map
      (algebraMap (R_132Poly prm) (Sp prm))) := (quotEquiv prm).nontrivial
  exact Submodule.Quotient.nontrivial_iff.mp this

theorem g_ne_zero : g prm ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (R_132Poly prm) (Sp prm)) :=
    IsLocalization.injective (Sp prm) (p prm).primeCompl_le_nonZeroDivisors
  exact (R_132.P114.f_132_prime prm).ne_zero (hinj (by rw [← g, h, map_zero]))

theorem isRegular_g : IsRegular (Sp prm) [g prm] := by
  refine ⟨IsWeaklyRegular.cons ?_ (IsWeaklyRegular.nil _ _), ?_⟩
  · exact fun a b hab => mul_left_cancel₀ (g_ne_zero prm) hab
  · intro h
    refine J_ne_top prm ?_
    rw [J_eq]
    rw [Ideal.ofList_singleton] at h
    have h2 : (Ideal.span {g prm} • ⊤ : Ideal (Sp prm)) = Ideal.span {g prm} := by ext x; simp
    rw [h2] at h
    exact h.symm

end R_132

open R_132 in
/-- **`RING_000132` is a local complete intersection.** -/
@[dart_ring_property]
theorem P_129_R_132 (prm : R_132.Param.{u}) : P_129 (R_132 prm) := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  have _ : IsCompleteIntersectionLocalRing
      (Sp prm ⧸ (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm))) :=
    (quotient_isCompleteIntersectionLocalRing_iff (Sp prm) _ (J_ne_top prm)).mpr
      ⟨[g prm], by rw [J_eq, Ideal.ofList_singleton], isRegular_g prm⟩
  have : IsLocalRing (R_132 prm) := inferInstance
  have : IsNoetherianRing (R_132 prm) := inferInstance
  exact isCompleteIntersectionLocalRing_of_ringEquiv
    (R := Sp prm ⧸ (Ideal.span {f_132 prm}).map (algebraMap (R_132Poly prm) (Sp prm)))
    (R' := R_132 prm) (quotEquiv prm)

end DartLean
