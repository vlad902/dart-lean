module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Rings.R_1.ULift
public import TauCeti.RingTheory.Ideal.Quotient.Semilocal

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_166` ("$h$-local domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000166`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000166`).

`PROP_000166` ("$h$-local domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_166.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_166 : MP_10 P_166 := MP_10_of_isMulCommutative P_166 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000166`).

`PROP_000166` ("$h$-local domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_166.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_166 : MP_8 P_166 := MP_8_of_isMulCommutative P_166 fun ⟨h, _⟩ ↦ h

theorem P_166_qWitness : P_166 QWitness.{u} := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro I hI _
    rw [(IsSimpleOrder.eq_bot_or_eq_top I).resolve_left hI, setOf_isMaximal_top_le]
    exact Set.finite_empty
  · intro P hP hPb
    exact absurd rfl ((IsSimpleOrder.eq_bot_or_eq_top P).resolve_left hPb ▸ hP).ne_top

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000166`).  Both are **false**, with the *same* witness and the *same* one-line reason:

> For a domain `R`, `span {X}` is a nonzero prime of `R[X]` (resp. `R⟦X⟧`) whose overlying maximal
> ideals are exactly the preimages of the maximal ideals of `R`.  So the `h`-local uniqueness
> clause ("every nonzero prime lies in a *unique* maximal ideal") forces **`R` to be local**.

Hence `R[X]`/`R⟦X⟧` is `h`-local only for a *local* domain `R`, while `h`-local domains are
plentifully non-local: every Dedekind domain is `h`-local (Matlis, *Cotorsion modules*, Mem. AMS
49 (1964); Brandal, *Commutative rings whose finitely generated modules decompose*, LNM 723, §2 —
"`R` is `h`-local iff every nonzero ideal lies in only finitely many maximal ideals and every
nonzero prime lies in a unique maximal ideal").  The witness used here is `ℤ`
(`P_166_intWitness`): `ℤ[X]` and `ℤ⟦X⟧` both fail, since `(X)` is a nonzero prime contained in
both `(2, X)` and `(3, X)`.

Note the contrast with `not_MP_9_P_166`: there `h`-locality broke because localization
*created* two maximal ideals over one prime; here the variable `X` creates a prime lying under
*every* maximal ideal at once.  The engines below (`finite_maximal_of_finite_quotient`,
`not_isHLocal_of_surjective`) are reusable; the second is exactly what refutes `MP_12`/`MP_14`
for `PROP_000167` (torch) and `PROP_000175` (?-ring), whose defining conditions include both
"`R` is not local" and "`R ⧸ P` is an `h`-local domain". -/

/-- **Finiteness engine.**  If `R ⧸ I` is finite then only finitely many maximal ideals contain
`I`: `Ideal.map (Ideal.Quotient.mk I)` is injective on ideals containing `I`
(`Ideal.comap_map_of_surjective` plus `I ⊔ ker = I`), and `R ⧸ I` finite makes `Ideal (R ⧸ I)`
finite. -/
theorem finite_maximal_of_finite_quotient {R : Type u} [CommRing R] (I : Ideal R)
    [Finite (R ⧸ I)] : {m : Ideal R | m.IsMaximal ∧ I ≤ m}.Finite := by
  classical
  have hcm : ∀ m : Ideal R, I ≤ m →
      Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) m) = m := by
    intro m hm
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change m ⊔ RingHom.ker (Ideal.Quotient.mk I) = m
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hm
  have hinj : Set.InjOn (fun m : Ideal R => Ideal.map (Ideal.Quotient.mk I) m)
      {m : Ideal R | m.IsMaximal ∧ I ≤ m} := by
    intro a ha b hb hab
    have hab' : Ideal.map (Ideal.Quotient.mk I) a = Ideal.map (Ideal.Quotient.mk I) b := hab
    rw [← hcm a ha.2, ← hcm b hb.2, hab']
  have : Finite (Ideal (R ⧸ I)) :=
    Finite.of_injective (fun J : Ideal (R ⧸ I) => (J : Set (R ⧸ I))) SetLike.coe_injective
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- **`h`-locality engine.**  If `π : S →+* B` is surjective onto a domain `B` with `ker π ≠ ⊥`,
and `B` has two distinct maximal ideals, then `S` is not `h`-local: `ker π` is a nonzero prime of
`S` lying under both preimages. -/
theorem not_isHLocal_of_surjective {S : Type u} {B : Type*} [CommRing S] [CommRing B] [IsDomain B]
    (π : S →+* B) (hπ : Function.Surjective π) (hker : RingHom.ker π ≠ ⊥)
    {m₁ m₂ : Ideal B} (h₁ : m₁.IsMaximal) (h₂ : m₂.IsMaximal) (hne : m₁ ≠ m₂) : ¬ IsHLocal S := by
  rintro ⟨-, huniq⟩
  obtain ⟨m, -, hm⟩ := huniq (RingHom.ker π) (RingHom.ker_isPrime π) hker
  have := h₁
  have := h₂
  have hle : ∀ K : Ideal B, RingHom.ker π ≤ Ideal.comap π K := by
    intro K x hx
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact K.zero_mem
  have e₁ : Ideal.comap π m₁ = m :=
    hm _ ⟨Ideal.comap_isMaximal_of_surjective π hπ (K := m₁), hle m₁⟩
  have e₂ : Ideal.comap π m₂ = m :=
    hm _ ⟨Ideal.comap_isMaximal_of_surjective π hπ (K := m₂), hle m₂⟩
  refine hne ?_
  calc m₁ = Ideal.map π (Ideal.comap π m₁) := (Ideal.map_comap_of_surjective π hπ m₁).symm
    _ = Ideal.map π (Ideal.comap π m₂) := by rw [e₁, e₂]
    _ = m₂ := Ideal.map_comap_of_surjective π hπ m₂

/-- **`ℤ` is an `h`-local domain.**  Clause 1: `ℤ ⧸ I` is finite for `I ≠ 0`, so only finitely
many maximal ideals contain `I` (`finite_maximal_of_finite_quotient`).  Clause 2: `ℤ` is a PID, so
every nonzero prime is already maximal (`Ideal.IsPrime.to_maximal_ideal`), hence lies in exactly
one maximal ideal — itself.  (This is the Dedekind-domain case of Matlis' criterion.) -/
theorem isHLocal_hlIntWitness : IsHLocal IntWitness.{u} := by
  set e : IntWitness.{u} ≃+* ℤ := ULift.ringEquiv with he
  constructor
  · intro I hI _
    have := finite_quotient_intWitness I hI
    exact finite_maximal_of_finite_quotient I
  · intro P hP hP0
    have := hP
    have hcm : Ideal.comap (e : IntWitness.{u} →+* ℤ) (P.map (e : IntWitness.{u} →+* ℤ)) = P :=
      Ideal.comap_map_of_bijective (e : IntWitness.{u} →+* ℤ) e.bijective
    have hJp : (P.map (e : IntWitness.{u} →+* ℤ)).IsPrime := Ideal.map_isPrime_of_equiv e
    have hJ0 : P.map (e : IntWitness.{u} →+* ℤ) ≠ ⊥ := by
      intro hbot
      refine hP0 ?_
      rw [← hcm, hbot]
      exact Ideal.comap_bot_of_injective (f := (e : IntWitness.{u} →+* ℤ)) e.injective
    have := hJp
    have hJmax : (P.map (e : IntWitness.{u} →+* ℤ)).IsMaximal :=
      IsPrime.to_maximal_ideal hJ0
    have := hJmax
    have hPmax : P.IsMaximal := by
      rw [← hcm]
      exact Ideal.comap_isMaximal_of_surjective _ e.surjective
    exact ⟨P, ⟨hPmax, le_refl P⟩, fun m hm => (hPmax.eq_of_le hm.1.ne_top hm.2).symm⟩

/-- `(2)` and `(3)` are distinct maximal ideals of `ℤ`. -/
theorem span_two_ne_span_three : Ideal.span {(2 : ℤ)} ≠ Ideal.span {(3 : ℤ)} := by
  intro h
  have h3 : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by rw [h]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton] at h3
  omega

end DartLean
