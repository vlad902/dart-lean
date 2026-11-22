module

public import DartLean.Slop.Socle.LoewyLength
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingTheorems.T_553

@[expose] public section

universe u

namespace DartLean

/-! # `T_100441` — a self-injective ring of Loewy length `≤ 2` is quasi-Frobenius

**Citation** (`T_100441/CITE.yaml`): C. Faith and D. V. Huynh, *When self-injective rings are QF:
a report on a problem*, J. Algebra Appl. 1 (2002) 75–105, Corollary 2.5 (Faith), p. 79: *"If `R`
is a right self-injective semilocal ring with square-zero radical, then `R` is QF."*  Right Loewy
length `≤ 2` gives `J² = 0` (`jacobson_mul_jacobson_eq_bot_of_loewyLengthRight_le_two`); the
semilocal hypothesis is supplied by J. Clark and P. F. Smith, *On semi-artinian modules and
injectivity conditions*, Proc. Edinburgh Math. Soc. 39 (1996) 263–270, Proposition 2 (a one-sided
self-injective right semi-Artinian ring is left perfect, formalized as `T_553`), since Loewy length
`≤ 2` is in particular right semi-Artinian (`loewyLengthRight_ne_top_iff`).

**Strengthening over Faith–Huynh 2.5.**  The semilocal hypothesis is dropped: it is implied by
right self-injectivity plus right Loewy length `≤ 2` (via Clark–Smith).  Conversely the
Faith–Huynh form (semilocal ∧ `J² = 0`) follows from this one, because a semilocal ring with
`J² = 0` has Loewy length `≤ 2` (`loewyLengthRight_le_two_iff_of_P_24`); see
`T_100441_semilocal`.

**Proof** (left-handed, `P_19_of_loewyLengthLeft_le_two`).  Loewy length `≤ 2` makes `R`
left semi-Artinian, so with left self-injectivity `R ⧸ J(R)` is Artinian
(`isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective`).  A semilocal left self-injective
ring has finite left uniform dimension (`hasFiniteUniformDimension_of_injective_of_semilocal`), so
its left socle `S` is finitely generated, hence Noetherian (it is semisimple).  Loewy length `≤ 2`
says exactly that `R ⧸ S` is semisimple; being cyclic it is Noetherian too.  So `R` is left
Noetherian and left self-injective, i.e. QF (`P_19`).  This avoids the PF/Osofsky detour of
Faith–Huynh's proof. -/

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_100441`**: a left self-injective ring of left Loewy length `≤ 2` is
quasi-Frobenius. -/
theorem P_19_of_loewyLengthLeft_le_two (hinj : P_80.left R) (h : loewyLengthLeft R ≤ 2) :
    P_19 R := by
  have hinj' : Module.Injective R R := hinj
  have hsa : P_177.left R :=
    loewyLengthLeft_ne_top_iff.1 (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := 2)) h)
  have hart := isArtinianRing_quotient_jacobson_of_semiArtinian_of_injective hsa hinj'
  have hsoc : Ring.socle R = TauCeti.socle R R := rfl
  have hfg : (TauCeti.socle R R).FG := hsoc ▸
    fg_socle_of_hasFiniteUniformDimension (hasFiniteUniformDimension_of_injective_of_semilocal
      hinj' hart)
  have : Module.Finite R (TauCeti.socle R R) := Module.Finite.iff_fg.mpr hfg
  have : IsSemisimpleModule R (TauCeti.socle R R) := TauCeti.isSemisimpleModule_socle
  have : IsNoetherian R (TauCeti.socle R R) := inferInstance
  have : IsSemisimpleModule R (R ⧸ TauCeti.socle R R) := loewyLength_le_two_iff.1 h
  have : IsNoetherian R (R ⧸ TauCeti.socle R R) := inferInstance
  have hN : IsNoetherianRing R := (isNoetherian_iff_submodule_quotient (TauCeti.socle R R)).2 ⟨‹_›, ‹_›⟩
  exact ⟨hN, hinj⟩

/-- **`T_100441_mirror`** (DaRT's left mirror, side `2`): left self-injective ∧ left Loewy length
`≤ 2` ⟹ QF. -/
theorem T_100441_mirror : P_80.left R ∧ loewyLengthLeft R ≤ 2 → P_19 R := fun ⟨hinj, h⟩ =>
  P_19_of_loewyLengthLeft_le_two hinj h

/-- **`T_100441_le`** (T_100441, side `3`; the row is its value `2`): right self-injective ∧ right Loewy length
`≤ 2` ⟹ QF. -/
theorem T_100441_le : P_80.right R ∧ loewyLengthRight R ≤ 2 → P_19 R := fun ⟨hinj, h⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_19).mpr (P_19_of_loewyLengthLeft_le_two (R := Rᵐᵒᵖ) hinj h)

/-- The Faith–Huynh Corollary 2.5 form: right self-injective ∧ semilocal ∧ `J² = 0` ⟹ QF. -/
theorem T_100441_semilocal (hinj : P_80.right R) (hsl : P_24 R)
    (hJ : Ring.jacobson R * Ring.jacobson R = ⊥) : P_19 R :=
  T_100441_le ⟨hinj, (loewyLengthRight_le_two_iff_of_P_24 hsl).2 hJ⟩

/-- **T_100441** (`T_100441/LOG.yaml`), the row's exact value `2` of `T_100441_le`.  (Value `1`
is the semisimple case, and value `0` only holds for the zero ring.) -/
@[dart_ring_theorem]
theorem T_100441 : P_80.right R ∧ loewyLengthLeft Rᵐᵒᵖ = 2 → P_19 R := fun ⟨h, hL⟩ =>
  T_100441_le ⟨h, hL.le⟩

end DartLean
