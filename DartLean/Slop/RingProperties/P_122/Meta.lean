module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_122` ("Mori domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000122`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000122`).

`PROP_000122` ("Mori domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_122.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_122 : MP_10 P_122 := MP_10_of_isMulCommutative P_122 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000122`).

`PROP_000122` ("Mori domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_122.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_122 : MP_8 P_122 := MP_8_of_isMulCommutative P_122 fun ⟨h, _⟩ ↦ h

theorem P_122_qWitness : P_122 QWitness.{u} := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have : Subsingleton {I : Ideal QWitness.{u} // I ≠ ⊥ ∧ IsDivisorialIdeal I} := by
    constructor
    rintro ⟨I, hI, -⟩ ⟨J, hJ, -⟩
    exact Subtype.ext (((IsSimpleOrder.eq_bot_or_eq_top I).resolve_left hI).trans
      ((IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ).symm)
  infer_instance

/-! ### Localizations (`MP_9`) — **TRUE**, proved below (`MP_9_P_122`)

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000122`).

**The Mori property localizes**: if `R` is a Mori domain and `S` a multiplicative set with
`S⁻¹R` nontrivial, then `S⁻¹R` is a Mori domain.  Classical: V. Barucci, *Mori domains*, in
*Non-Noetherian Commutative Ring Theory* (Chapman–Glaz, eds.), Kluwer (2000), §2; Querré, *Sur
une propriété des anneaux de Krull*, Bull. Sci. Math. **95** (1971).  The
`Nontrivial (Localization S)` guard supplies `0 ∉ S`, hence `S ≤ R⁰`, hence
`IsDomain (Localization S)` and injectivity of `R → S⁻¹R`.

**The proof used here is *not* the classical one** and needs none of the `v`-operation
machinery that might be expected to be a prerequisite.  The classical route goes through
"`R` Mori ⟺ every nonzero ideal contains a f.g. `J` with `J_v = I_v`" and the identity
`(J·S⁻¹R)⁻¹ = J⁻¹·S⁻¹R` for f.g. `J`.  Instead, everything is done with the repo's *elementwise*
spelling of divisoriality (`IsDivisorialIdeal`, `P_122/Def.lean`), via:

* **contraction is strictly monotone** on ideals of `T := S⁻¹R` (`IsLocalization.map_comap`), and
  sends nonzero to nonzero (clear denominators; the structure map is injective);
* **contraction preserves divisoriality** (`P122.isDivisorialIdeal_comap`) — the only real
  content.  Unwinding, `x ∈ (Jᶜ)_v` has to yield `x/1 ∈ J`, and testing `J`'s divisoriality at a
  pair `(α, β)` of elements of `T` reduces (`P122.mem_of_forall_dvd`, multiply both by the unit
  `s·t`) to a pair `(A, B)` of elements of `R`.  The hypothesis then reads
  `∀ i ∈ Jᶜ, ∃ v ∈ S, B ∣ A·v·i`, with a *denominator depending on `i`*, while `x ∈ (Jᶜ)_v` can
  only consume a uniform one.  **The ACC is what makes the denominator uniform**: the colon
  ideals `C_v := (B : A·v) = {r | B ∣ A·v·r}` (`P122.colon`) are all nonzero (`B ∈ C_v`) and all
  **divisorial** by a two-line argument (test at `(a, b) := (A·v, B)`), and `v ↦ C_v` is upward
  directed, so ACC on nonzero divisorial ideals hands back a single `w ∈ S` with `C_v ≤ C_w` for
  every `v ∈ S` (`P122.exists_max_colon`).  Feeding `(A·w, B)` into `x ∈ (Jᶜ)_v` gives
  `B ∣ x·A·w`, and `w` is a unit in `T`, which is exactly `β ∣ x·α` back in `T`.

So the `v`-closure operator, `(I_v)_v = I_v`, and `map`-compatibility along
`algebraMap R (Localization S)` are all avoidable; the only Mathlib input is
`IsLocalization.map_comap` plus unit/injectivity facts. -/

namespace P122

variable {R : Type u} [CommRing R]

/-- The colon ideal `(B : c) = {r | B ∣ c * r}`.  For nonzero `B` this is a nonzero *divisorial*
ideal (`colon_ne_bot`, `isDivisorialIdeal_colon`), and it is the only family of divisorial ideals
the `MP_9` proof below ever needs. -/
def colon (B c : R) : Ideal R where
  carrier := {r : R | B ∣ c * r}
  add_mem' := by
    intro a b ha hb
    simpa [mul_add] using dvd_add ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro k a ha
    simp only [smul_eq_mul, Set.mem_ofPred_eq] at ha ⊢
    rw [show c * (k * a) = k * (c * a) by ring]
    exact ha.mul_left k

@[simp] theorem mem_colon {B c r : R} : r ∈ colon B c ↔ B ∣ c * r := Iff.rfl

theorem self_mem_colon (B c : R) : B ∈ colon B c := ⟨c, by ring⟩

theorem colon_ne_bot {B c : R} (hB : B ≠ 0) : colon B c ≠ ⊥ := fun h => by
  have := self_mem_colon B c
  rw [h, Ideal.mem_bot] at this
  exact hB this

/-- A colon ideal `(B : c)` with `B ≠ 0` is divisorial: test the definition at `(a, b) = (c, B)`,
where the hypothesis is literally the definition of `(B : c)`. -/
theorem isDivisorialIdeal_colon {B c : R} (hB : B ≠ 0) : IsDivisorialIdeal (colon B c) := by
  intro x hx
  rw [mem_colon, mul_comm]
  exact hx c B hB fun i hi => mem_colon.mp hi

theorem colon_mono (B c d : R) : colon B c ≤ colon B (d * c) := by
  intro r hr
  rw [mem_colon] at hr ⊢
  have := hr.mul_left d
  rwa [← mul_assoc] at this

/-- **The ACC step.**  For `B ≠ 0` the family `v ↦ (B : A·v)`, `v ∈ S`, consists of nonzero
divisorial ideals and is upward directed, so a Mori domain supplies a single `w ∈ S` dominating
all of them.  This is what turns the per-element denominators produced by
`IsLocalization.map_eq_zero_iff`-style clearing into one uniform denominator. -/
theorem exists_max_colon [IsDomain R]
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    (S : Submonoid R) {A B : R} (hB : B ≠ 0) :
    ∃ w ∈ S, ∀ v ∈ S, colon B (A * v) ≤ colon B (A * w) := by
  classical
  set F : S → {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} :=
    fun v => ⟨colon B (A * v), colon_ne_bot hB, isDivisorialIdeal_colon hB⟩ with hF
  obtain ⟨m, hmem, hmax⟩ := hwf.has_min (Set.range F) ⟨F 1, ⟨1, rfl⟩⟩
  obtain ⟨w, rfl⟩ := hmem
  refine ⟨(w : R), w.property, fun v hv => ?_⟩
  set v' : S := ⟨v, hv⟩
  have hstep : ∀ c d : S, colon B (A * (c : R)) ≤ colon B (A * ((c * d : S) : R)) := by
    intro c d
    have := colon_mono B (A * (c : R)) (d : R)
    refine this.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have h1 : (F w).val ≤ (F (w * v')).val := hstep w v'
  have h2 : (F v').val ≤ (F (w * v')).val := by
    have := hstep v' w
    refine this.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have hle : F (w * v') ≤ F w := by
    by_contra hcon
    exact hmax _ ⟨w * v', rfl⟩ (lt_of_le_of_ne h1 fun h => hcon (le_of_eq h.symm))
  exact h2.trans hle

section Localization

variable (S : Submonoid R) [IsDomain R] [Nontrivial (Localization S)]

theorem injective_algebraMap : Function.Injective (algebraMap R (Localization S)) :=
  IsLocalization.injective _ (DartLean.le_nonZeroDivisors_of_nontrivial_localization S)

/-- Divisibility of images under `R → S⁻¹R`, cleared of denominators. -/
theorem algebraMap_dvd_iff {B c : R} :
    algebraMap R (Localization S) B ∣ algebraMap R (Localization S) c ↔ ∃ w ∈ S, B ∣ c * w := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨d, w, rfl⟩ := IsLocalization.exists_mk'_eq S γ
    refine ⟨(w : R), w.property, d, injective_algebraMap S ?_⟩
    have hspec := IsLocalization.mk'_spec (Localization S) d w
    rw [map_mul, map_mul, hγ, mul_assoc, hspec]
  · rintro ⟨w, hw, d, hd⟩
    have hunit : IsUnit (algebraMap R (Localization S) w) :=
      IsLocalization.map_units (Localization S) ⟨w, hw⟩
    obtain ⟨u, hu⟩ := hunit
    have h1 : algebraMap R (Localization S) c * algebraMap R (Localization S) w
        = algebraMap R (Localization S) B * algebraMap R (Localization S) d := by
      rw [← map_mul, ← map_mul, hd]
    refine ⟨algebraMap R (Localization S) d * (↑u⁻¹ : Localization S), ?_⟩
    rw [← mul_assoc, ← h1, ← hu, mul_assoc, Units.mul_inv, mul_one]

/-- **Divisoriality of an ideal of `T = S⁻¹R`, tested only at pairs coming from `R`.**
Given `α, β ∈ T` with `β ≠ 0`, multiplying both by the unit `s·t` (the product of the two
denominators) replaces them by images of elements of `R` without changing either the hypothesis
or the conclusion, since `T` is a cancellative domain. -/
theorem mem_of_forall_dvd {J : Ideal (Localization S)} (hJ : IsDivisorialIdeal J)
    (y : Localization S)
    (H : ∀ A B : R, B ≠ 0 →
      (∀ j ∈ J, algebraMap R (Localization S) B ∣ algebraMap R (Localization S) A * j) →
      algebraMap R (Localization S) B ∣ y * algebraMap R (Localization S) A) :
    y ∈ J := by
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization (DartLean.le_nonZeroDivisors_of_nontrivial_localization S)
  refine hJ y fun α β hβ hdvd => ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S α
  obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq S β
  set u : Localization S := algebraMap R (Localization S) ((s : R) * (t : R)) with hu
  have hunit : IsUnit u := by
    rw [hu, map_mul]
    exact (IsLocalization.map_units (Localization S) s).mul
      (IsLocalization.map_units (Localization S) t)
  have hu0 : u ≠ 0 := hunit.ne_zero
  have hA : algebraMap R (Localization S) ((a : R) * (t : R))
      = IsLocalization.mk' (Localization S) a s * u := by
    rw [hu, map_mul, map_mul]
    rw [show IsLocalization.mk' (Localization S) a s *
        (algebraMap R (Localization S) (s : R) * algebraMap R (Localization S) (t : R))
      = (IsLocalization.mk' (Localization S) a s * algebraMap R (Localization S) (s : R)) *
        algebraMap R (Localization S) (t : R) by ring,
      IsLocalization.mk'_spec]
  have hB : algebraMap R (Localization S) ((b : R) * (s : R))
      = IsLocalization.mk' (Localization S) b t * u := by
    rw [hu, map_mul, map_mul]
    rw [show IsLocalization.mk' (Localization S) b t *
        (algebraMap R (Localization S) (s : R) * algebraMap R (Localization S) (t : R))
      = (IsLocalization.mk' (Localization S) b t * algebraMap R (Localization S) (t : R)) *
        algebraMap R (Localization S) (s : R) by ring,
      IsLocalization.mk'_spec]
  have hBne : (b : R) * (s : R) ≠ 0 := by
    intro h0
    refine hβ ?_
    have : IsLocalization.mk' (Localization S) b t * u = 0 := by rw [← hB, h0, map_zero]
    exact (mul_eq_zero.mp this).resolve_right hu0
  have hkey := H ((a : R) * (t : R)) ((b : R) * (s : R)) hBne (by
    intro j hj
    rw [hA, hB]
    have := hdvd j hj
    calc IsLocalization.mk' (Localization S) b t * u
        ∣ (IsLocalization.mk' (Localization S) a s * j) * u := mul_dvd_mul_right this u
      _ = IsLocalization.mk' (Localization S) a s * u * j := by ring)
  rw [hA, hB] at hkey
  have : IsLocalization.mk' (Localization S) b t * u ∣
      (y * IsLocalization.mk' (Localization S) a s) * u := by
    refine dvd_trans hkey (dvd_of_eq ?_)
    ring
  exact (mul_dvd_mul_iff_right hu0).mp this

/-- **Contraction preserves divisoriality**, given the ACC (i.e. `R` Mori).  This is the whole
content of `MP_9_P_122`. -/
theorem isDivisorialIdeal_comap
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    {J : Ideal (Localization S)} (hJ : IsDivisorialIdeal J) :
    IsDivisorialIdeal (Ideal.comap (algebraMap R (Localization S)) J) := by
  intro x hx
  rw [Ideal.mem_comap]
  refine mem_of_forall_dvd S hJ _ fun A B hB hdvdJ => ?_
  obtain ⟨w, hwS, hw⟩ := exists_max_colon hwf S (A := A) hB
  have hkey : ∀ i ∈ Ideal.comap (algebraMap R (Localization S)) J, B ∣ (A * w) * i := by
    intro i hi
    have h1 : algebraMap R (Localization S) B ∣ algebraMap R (Localization S) (A * i) := by
      rw [map_mul]
      exact hdvdJ _ (Ideal.mem_comap.mp hi)
    obtain ⟨v, hvS, hv⟩ := (algebraMap_dvd_iff S).mp h1
    have hiv : i ∈ colon B (A * v) := by
      rw [mem_colon, show A * v * i = A * i * v by ring]
      exact hv
    exact mem_colon.mp (hw v hvS hiv)
  have h2 : B ∣ x * (A * w) := hx (A * w) B hB hkey
  have h3 : algebraMap R (Localization S) B ∣
      algebraMap R (Localization S) x * algebraMap R (Localization S) A *
        algebraMap R (Localization S) w := by
    have := map_dvd (algebraMap R (Localization S)) h2
    rw [map_mul, map_mul] at this
    calc algebraMap R (Localization S) B
        ∣ algebraMap R (Localization S) x *
            (algebraMap R (Localization S) A * algebraMap R (Localization S) w) := this
      _ = algebraMap R (Localization S) x * algebraMap R (Localization S) A *
            algebraMap R (Localization S) w := by ring
  exact (IsUnit.dvd_mul_right (IsLocalization.map_units (Localization S) ⟨w, hwS⟩)).mp h3

end Localization

end P122

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000122`).

**A localization of a Mori domain is a Mori domain.**  See the section note above for the proof
strategy; the point is that the `v`-operation machinery is *not* needed — the elementwise
spelling of `IsDivisorialIdeal` plus one application of the ACC to the directed family of colon
ideals `(B : A·v)`, `v ∈ S`, suffices.

Classical references for the statement (**neither is held**, and neither is needed — the proof
above is self-contained): V. Barucci, *Mori domains*, in *Non-Noetherian Commutative Ring Theory*
(Chapman–Glaz, eds.), Kluwer (2000), §2; J. Querré, *Sur une propriété des anneaux de Krull*,
Bull. Sci. Math. **95** (1971).  Note Barucci 1988 is Barucci's *polynomial-ring* Lyon
note, a different paper. -/
@[dart_metaproperty]
theorem MP_9_P_122 : MP_9 P_122 := by
  dsimp [MP_9, P_122, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hdom, hwf⟩ := h
  have _ : IsDomain R := hdom
  have hS : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hdomT : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  have hinj : Function.Injective (algebraMap R (Localization S)) := IsLocalization.injective _ hS
  refine ⟨inferInstance, hdomT, ?_⟩
  -- Contraction embeds the nonzero divisorial ideals of `S⁻¹R` into those of `R`.
  have hne : ∀ {J : Ideal (Localization S)}, J ≠ ⊥ →
      Ideal.comap (algebraMap R (Localization S)) J ≠ ⊥ := by
    intro J hJ hc
    refine hJ (le_bot_iff.mp fun y hy => ?_)
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S y
    have ha : a ∈ Ideal.comap (algebraMap R (Localization S)) J := by
      rw [Ideal.mem_comap, ← IsLocalization.mk'_spec (Localization S) a s]
      exact J.mul_mem_right _ hy
    rw [hc, Ideal.mem_bot] at ha
    subst ha
    simp
  set e : {J : Ideal (Localization S) // J ≠ ⊥ ∧ IsDivisorialIdeal J} →
      {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} :=
    fun J => ⟨Ideal.comap (algebraMap R (Localization S)) J.val, hne J.property.1,
      P122.isDivisorialIdeal_comap S hwf J.property.2⟩ with he
  have hiff : ∀ J K : {J : Ideal (Localization S) // J ≠ ⊥ ∧ IsDivisorialIdeal J},
      e J ≤ e K ↔ J ≤ K := by
    intro J K
    constructor
    · intro hle
      have h1 := Ideal.map_mono (f := algebraMap R (Localization S)) hle
      have hJ := IsLocalization.map_under S (Localization S) J.val
      have hK := IsLocalization.map_under S (Localization S) K.val
      rw [Ideal.under_def] at hJ hK
      rw [hJ, hK] at h1
      exact h1
    · intro hle
      exact Ideal.comap_mono hle
  have einj : Function.Injective e := by
    intro J K hJK
    exact le_antisymm ((hiff J K).mp (le_of_eq hJK)) ((hiff K J).mp (le_of_eq hJK.symm))
  let eOrd : {J : Ideal (Localization S) // J ≠ ⊥ ∧ IsDivisorialIdeal J} ↪o
      {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := ⟨⟨e, einj⟩, fun {a b} => hiff a b⟩
  have embed : (fun (x y : {J : Ideal (Localization S) // J ≠ ⊥ ∧ IsDivisorialIdeal J}) => y < x)
      ↪r (fun (x y : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) => y < x) :=
    ⟨eOrd.toEmbedding, fun {a b} => by
      simp [eOrd.lt_iff_lt]⟩
  exact RelEmbedding.wellFounded' embed

end DartLean
