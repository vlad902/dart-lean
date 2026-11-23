module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.Rings.R_89.P_121
public import DartLean.Slop.Rings.R_65.Def
public import Mathlib.RingTheory.Henselian

@[expose] public section

open Polynomial RingTheory.Sequence

namespace DartLean

/-! # `RING_000065 = ℚ[x, y]_{(x,y)}/(x² − y³)` is a local complete intersection (`PROP_000129`)

Same recipe as `RING_000064` (`R_64/P_129.lean`), with no completion needed: `R_89 = ℚ[t², t³]`
is `S ⧸ (y² − x³)` for the regular ring `S = ℚ[x][y]` (`R_89.quotEquiv`).  Let `p ⊆ S` be the
prime over the cusp `m_89`.  Localization commutes with quotients, so
`S_p ⧸ (y² − x³) ≅ (R_89)_{m_89} = R_65`; `S_p` is regular local (localization of a regular ring)
and `[y² − x³]` is a regular sequence in the domain `S_p`.  So `R_65` is a complete intersection
(`quotient_isCompleteIntersectionLocalRing_iff`). -/

namespace R_65

open R_89

/-- `ℚ[x][y] ⧸ (y² − x³)`. -/
abbrev Q := S ⧸ Ideal.span {f}

/-- `S → R_89`. -/
noncomputable def π : S →+* R_89 := quotEquiv.toRingHom.comp (Ideal.Quotient.mk _)

theorem π_surjective : Function.Surjective π :=
  quotEquiv.surjective.comp Ideal.Quotient.mk_surjective

/-- The prime of `S` over the cusp. -/
noncomputable def p : Ideal S := m_89.comap π

instance p_isPrime : p.IsPrime := Ideal.comap_isPrime _ _

/-- `S_p`, a regular local ring. -/
abbrev Sp := Localization.AtPrime p

noncomputable instance instCommRingSp : CommRing Sp :=
  inferInstanceAs (CommRing (Localization p.primeCompl))

instance Sp_isRegularLocalRing : IsRegularLocalRing Sp :=
  IsRegularRing.isRegularLocalRing_localization p

/-- The image of `y² − x³` in `S_p`. -/
noncomputable def g : Sp := algebraMap S Sp f

theorem J_eq : (Ideal.span {f}).map (algebraMap S Sp) = Ideal.span {g} := by
  rw [Ideal.map_span]
  simp [g]

/-- `S_p ⧸ (y² − x³) ≅ R_65`. -/
noncomputable def quotEquiv65 :
    (Sp ⧸ (Ideal.span {f}).map (algebraMap S Sp)) ≃+* R_65 := by
  let _ : Algebra R_89 R_65 := by unfold R_65; infer_instance
  have : IsLocalization.AtPrime R_65 m_89 := by unfold R_65; infer_instance
  set q : Ideal Q := m_89.comap (quotEquiv : Q →+* R_89) with hq
  have hsub : Algebra.algebraMapSubmonoid Q p.primeCompl = q.primeCompl := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hz
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨r, hz, rfl⟩
  have hloc : IsLocalization (R := Q) q.primeCompl
      (Sp ⧸ (Ideal.span {f}).map (algebraMap S Sp)) := by
    rw [← hsub]; infer_instance
  refine IsLocalization.ringEquivOfRingEquiv (R := Q) (M := q.primeCompl)
    (T := m_89.primeCompl) _ _ quotEquiv ?_
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    refine ⟨quotEquiv.symm y, ?_, by simp⟩
    change quotEquiv (quotEquiv.symm y) ∉ m_89
    simpa using hy

theorem J_ne_top : (Ideal.span {f}).map (algebraMap S Sp) ≠ ⊤ := by
  have : Nontrivial (Sp ⧸ (Ideal.span {f}).map (algebraMap S Sp)) :=
    quotEquiv65.nontrivial
  exact Submodule.Quotient.nontrivial_iff.mp this

theorem g_ne_zero : g ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap S Sp) :=
    IsLocalization.injective Sp p.primeCompl_le_nonZeroDivisors
  exact f_ne_zero (hinj (by rw [← g, h, map_zero]))

theorem isRegular_g : IsRegular Sp [g] := by
  refine ⟨IsWeaklyRegular.cons ?_ (IsWeaklyRegular.nil _ _), ?_⟩
  · exact fun a b hab => mul_left_cancel₀ g_ne_zero hab
  · intro h
    refine J_ne_top ?_
    rw [J_eq]
    rw [Ideal.ofList_singleton] at h
    have h2 : (Ideal.span {g} • ⊤ : Ideal Sp) = Ideal.span {g} := by ext x; simp
    rw [h2] at h
    exact h.symm

end R_65

open R_65 in
/-- **`RING_000065` is a local complete intersection** (`PROP_000129`). -/
@[dart_ring_property]
theorem P_129_R_65 : P_129 R_65 := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  have _ : IsCompleteIntersectionLocalRing
      (Sp ⧸ (Ideal.span {R_89.f}).map (algebraMap R_89.S Sp)) :=
    (quotient_isCompleteIntersectionLocalRing_iff Sp _ J_ne_top).mpr
      ⟨[g], by rw [J_eq, Ideal.ofList_singleton], isRegular_g⟩
  exact isCompleteIntersectionLocalRing_of_ringEquiv (R' := R_65) quotEquiv65

end DartLean
