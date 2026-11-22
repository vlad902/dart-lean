module

public import DartLean.Slop.RingProperties.P_24.Center
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Framework.LocalizationMetaProperty

public import DartLean.Slop.Products.PiChainConditions

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_82` (perfect rings: `R ⧸ Ring.jacobson R` Artinian and `Ring.jacobson R`
left T-nilpotent)

DART records `MP_1` (Morita invariance), `MP_2` (matrix rings, proved directly — see `MP_2_P_82`),
and `MP_8` (full-idempotent corners); `MP_1` is then free from `MP_2` + `MP_8` via
`DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8`. `MP_8` is proved here
in the stronger, unconditional form `MP_7` (the corner `eRe` for an *arbitrary* idempotent `e`, full
or not), with `MP_8` following for free via the generic `MP_8_of_MP_7` bridge — matching the pattern
already used for `P_20`/`P_24` (`DartLean/Slop/RingProperties/{P_20,P_24}/Meta.lean`), whose
`Artinian (R ⧸ J(R))` half is reused here verbatim as `MP_7_P_24`.

## `MP_7_P_82` / `MP_8_P_82`

`P_82`'s predicate is literally the conjunction of `P_24` ("semilocal", `Artinian (R ⧸ J(R))`) and
`P_97` ("T-nilpotent radical") inlined (see `P_82/Def.lean`'s docstring). Each half transports to
`eRe` for *any* idempotent `e`, no fullness needed:

* **Artinian half.** Exactly `MP_7_P_24`'s proof (`R ⧸ J(R)` Artinian ⟹ semisimple ⟹ any-idempotent
  corner `ē (R ⧸ J(R)) ē` semisimple, `Corner.isSemisimpleRing` ⟹ transport back across
  `Corner.quotJacobsonEquiv : eRe ⧸ J(eRe) ≃+* ē (R ⧸ J(R)) ē` ⟹ Artinian).
* **T-nilpotent half.** New: `mem_jacobson_of_corner_mem_jacobson` (any idempotent, `J(eRe) ⊆ J(R)`
  read through the corner embedding) turns a sequence `f : ℕ → eRe` valued in `J(eRe)` into a
  sequence of *values* `(f i).1` valued in `J(R)`; `P_97`'s hypothesis on `R` then gives a vanishing
  finite product in `R`, and `Corner.val_ofFn_succ_prod` (new, `DartLean/Slop/Matrix/Corner.lean`) pushes
  that back to a vanishing product in `eRe` via injectivity of `Subtype.val`.

DART only records the full-idempotent case (`METAPROP_000008`); this file proves the strictly
stronger unconditional `MP_7`. -/

/-- **Matrix rings.** Direct, no Morita theory, one conjunct at a time.

* *Semilocal half*: exactly `MP_2_P_24` — `R ⧸ J(R)` is Artinian with trivial radical, hence
  semisimple; `Mₙ` of a semisimple ring is semisimple; and `Mₙ(R) ⧸ J(Mₙ(R)) ≃+* Mₙ(R ⧸ J(R))`
  (`matrixQuotJacobsonEquiv`).
* *T-nilpotent half*: `J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`) plus
  `MatrixTNilpotent.tNilpotent_matrix`, the König-tree argument that left T-nilpotence passes to
  matrix rings (`DartLean/Slop/Radicals/MatrixJacobson.lean`). -/
@[dart_metaproperty]
theorem MP_2_P_82 : MP_2 P_82 := by
  dsimp [MP_2, P_82, RingProperty.left]
  intro R _ n hn hR
  obtain ⟨h1, h2⟩ := hR
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_⟩
  · have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have hquot : IsSemisimpleRing
        (Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R)) :=
      (matrixQuotJacobsonEquiv (R := R) (n := Fin n)).symm.isSemisimpleRing
    infer_instance
  · refine fun f hf => MatrixTNilpotent.tNilpotent_matrix h2 f fun i => ?_
    rw [← ring_jacobson_matrix]
    exact hf i

/-- **The corner `eRe` for an *arbitrary* idempotent `e`.** See the module docstring: the Artinian
half transports exactly as in `MP_7_P_24`; the T-nilpotent half transports via
`mem_jacobson_of_corner_mem_jacobson` (any idempotent) and `Corner.val_ofFn_succ_prod`. No fullness
hypothesis on `e` is needed. -/
@[dart_metaproperty]
theorem MP_7_P_82 : MP_7 P_82 := by
  dsimp [MP_7, P_82, RingProperty.left]
  intro R _ e idem hR
  obtain ⟨h1, h2⟩ := hR
  refine ⟨?_, ?_⟩
  · have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have hcorner : IsSemisimpleRing (idem.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
      Corner.isSemisimpleRing (idem.map (Ideal.Quotient.mk (Ring.jacobson R)))
    have hquot : IsSemisimpleRing (idem.Corner ⧸ Ring.jacobson idem.Corner) :=
      (Corner.quotJacobsonEquiv idem).symm.isSemisimpleRing
    infer_instance
  · intro f hf
    have hf' : ∀ i, (f i).val ∈ Ring.jacobson R := fun i =>
      mem_jacobson_of_corner_mem_jacobson idem (hf i)
    obtain ⟨n, hn⟩ := h2 (fun i => (f i).val) hf'
    refine ⟨n, Subtype.ext ?_⟩
    rw [Corner.val_ofFn_succ_prod idem f n, hn]
    rfl

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_82` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is not needed. -/
@[dart_metaproperty]
theorem MP_8_P_82 : MP_8 P_82 := MP_8_of_MP_7 MP_7_P_82

/-- **Morita invariance.** Free from `MP_2_P_82`/`MP_8_P_82` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_82 : MP_1 P_82 := MP_1_of_MP_2_and_MP_8 MP_2_P_82 MP_8_P_82

/-! ### Localizations (`MP_9`) -/

section Localizations

universe u

variable {R : Type u} [CommRing R]

/-- `(1 - a)ᵏ = 1 - a * w` for some `w`, by induction (no binomial coefficients). -/
theorem P82.exists_one_sub_pow (a : R) : ∀ k : ℕ, ∃ w : R, (1 - a) ^ k = 1 - a * w := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w + 1 - a * w, by rw [pow_succ, hw]; ring⟩

/-- **A commutative ring with semisimple `R ⧸ J(R)` and *nil* Jacobson radical is strongly
π-regular.**  This is the `MP_9`-relevant weakening of
`exists_pow_eq_pow_succ_mul_of_isSemiprimaryRing` (`P_20/Meta.lean`): the semiprimary version
assumes `J(R)` **nilpotent**, but its proof only ever needs the single element
`sⁿ(1 - s y)` to be nilpotent, which nil-ness supplies.  Left perfect rings are exactly the case
we need: `J(R)` left T-nilpotent is in particular nil. -/
theorem P82.exists_pow_eq_pow_succ_mul (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) (s : R) :
    ∃ (m : ℕ) (w : R), s ^ m = s ^ (m + 1) * w := by
  obtain ⟨n, y, hy⟩ :=
    IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk (Ring.jacobson R) s)
      (1 : R ⧸ Ring.jacobson R)
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmem : s ^ n * (1 - s * y') ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
    simp only [map_mul, map_sub, map_one, map_pow]
    linear_combination -hy
  obtain ⟨k, hzero⟩ := hnil _ hmem
  obtain ⟨w, hw⟩ := P82.exists_one_sub_pow (s * y') k
  refine ⟨n * k, y' * w, ?_⟩
  have hexp : s ^ (n * k) * (1 - s * y' * w) = 0 := by
    rw [← hw, pow_mul, ← mul_pow]
    exact hzero
  linear_combination hexp

/-- **`MP_9` for `PROP_000082` (perfect)** — DART-unrecorded (`METAPROP_000009` has no record for
`PROP_000082`).

**A commutative perfect ring is zero-dimensional, so `MP_9` collapses into `MP_4`.**  `R ⧸ J(R)`
is Artinian, hence (being semiprimitive) *semisimple*
(`isSemisimpleRing_quotient_jacobson_iff_isArtinianRing`, `DartLean/Slop/ChainConditions/Semiperfect.lean`), and
left T-nilpotence makes every element of `J(R)` nilpotent; so `R` is strongly π-regular
(`P82.exists_pow_eq_pow_succ_mul`) and the bridge
`surjective_algebraMap_localization_of_forall_pow_eq` makes `algebraMap R (Localization S)`
**surjective** for every submonoid `S`.

Both conjuncts then transport along that surjection, once one knows

  `J(Localization S) = J(R) · Localization S`.

`≥` is free (each generator is nilpotent, and `nilradical ≤ jacobson`), and `≤` holds because
`Localization S ⧸ J(R)·Localization S` is a surjective image of the *semisimple* `R ⧸ J(R)`, hence
semisimple, hence has zero Jacobson radical.  The semilocal half is then "a semisimple ring is
Artinian"; and T-nilpotence transports because surjectivity lets every element of the extended
ideal be written as `f r` with `r ∈ J(R)` (`Ideal.mem_map_iff_of_surjective`), so an `R`-witness
for the pulled-back sequence maps to a `Localization S`-witness.

Bass, *Finitistic dimension and a homological generalization of semi-primary rings*, Trans. AMS
**95** (1960) 466–488, Thm. P; Anderson–Fuller, GTM **13**, §28.  Contrast `P_24` (semilocal),
which is `MP_9`-**false** — the extra T-nilpotence conjunct is exactly what freezes `Spec`. -/
@[dart_metaproperty]
theorem MP_9_P_82 : MP_9 P_82 := by
  dsimp [MP_9, P_82, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hart, htnil⟩ := h
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr hart
  have hnilJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
    intro x hx
    obtain ⟨n, hn⟩ := htnil (fun _ ↦ x) (fun _ ↦ hx)
    exact ⟨n + 1, by rw [pow_succ']; simpa using hn⟩
  have hsurj : Function.Surjective (algebraMap R (Localization S)) :=
    surjective_algebraMap_localization_of_forall_pow_eq S
      (P82.exists_pow_eq_pow_succ_mul hss hnilJ)
  set N : Ideal (Localization S) :=
    Ideal.map (algebraMap R (Localization S)) (Ring.jacobson R) with hNdef
  -- `Localization S ⧸ N` is a surjective image of the semisimple `R ⧸ J(R)`
  have hquotss : IsSemisimpleRing (Localization S ⧸ N) := by
    have hker : ∀ a ∈ Ring.jacobson R,
        ((Ideal.Quotient.mk N).comp (algebraMap R (Localization S))) a = 0 := by
      intro a ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hNdef]
      exact Ideal.mem_map_of_mem _ ha
    let g : R ⧸ Ring.jacobson R →+* Localization S ⧸ N :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk N).comp (algebraMap R (Localization S))) hker
    have hgs : Function.Surjective g := by
      intro x
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r, rfl⟩ := hsurj t
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    exact RingHom.isSemisimpleRing_of_surjective g hgs
  -- `N` is exactly the Jacobson radical of the localization
  have hle1 : N ≤ Ring.jacobson (Localization S) := by
    refine le_trans ?_ (nilradical_le_jacobson _)
    rw [hNdef, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_nilradical]
    obtain ⟨n, hn⟩ := hnilJ x hx
    exact ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have hle2 : Ring.jacobson (Localization S) ≤ N := by
    have hcomap : Ideal.comap (Ideal.Quotient.mk N)
        (Ideal.jacobson (⊥ : Ideal (Localization S ⧸ N))) = Ideal.jacobson N := by
      rw [Ideal.comap_jacobson_of_surjective (f := Ideal.Quotient.mk N)
        Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at hcomap
    calc Ring.jacobson (Localization S) = Ideal.jacobson (⊥ : Ideal (Localization S)) :=
          Ideal.jacobson_bot.symm
      _ ≤ Ideal.jacobson N := Ideal.jacobson_mono bot_le
      _ = N := hcomap.symm
  have hJeq : Ring.jacobson (Localization S) = N := le_antisymm hle2 hle1
  refine ⟨?_, ?_⟩
  · have hqss : IsSemisimpleRing (Localization S ⧸ Ring.jacobson (Localization S)) :=
      (Ideal.quotEquivOfEq hJeq).symm.isSemisimpleRing
    infer_instance
  · intro g hg
    have hg' : ∀ i, ∃ r : R, r ∈ Ring.jacobson R ∧ algebraMap R (Localization S) r = g i := by
      intro i
      have hgi := hg i
      rw [hJeq, hNdef] at hgi
      exact (Ideal.mem_map_iff_of_surjective _ hsurj).mp hgi
    choose r hrJ hrg using hg'
    obtain ⟨n, hn⟩ := htnil r hrJ
    refine ⟨n, ?_⟩
    have hmap : List.ofFn (fun i : Fin (n + 1) ↦ g i)
        = (List.ofFn (fun i : Fin (n + 1) ↦ r i)).map (algebraMap R (Localization S)) := by
      rw [List.map_ofFn]
      simp [Function.comp_def, hrg]
    calc (List.ofFn (fun i : Fin (n + 1) ↦ g i)).prod
        = ((List.ofFn (fun i : Fin (n + 1) ↦ r i)).map
            (algebraMap R (Localization S))).prod := by rw [hmap]
      _ = algebraMap R (Localization S) (List.ofFn (fun i : Fin (n + 1) ↦ r i)).prod := by
            rw [map_list_prod]
      _ = 0 := by rw [hn, map_zero]

end Localizations

/-! ### The centre (`MP_10`) -/

section Centre

universe v

variable {R : Type v} [Ring R]

/-- `(1 - z * a) ^ k = 1 - z * w` for a **central** `z`, by induction (no binomial coefficients,
and no commutativity beyond that of `z`). -/
theorem P82.exists_one_sub_pow_center {z : R} (hz : z ∈ Subring.center R) (a : R) :
    ∀ k : ℕ, ∃ w : R, (1 - z * a) ^ k = 1 - z * w := by
  have hc : ∀ g : R, g * z = z * g := fun g => Subring.mem_center_iff.mp hz g
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨a + w - z * w * a, ?_⟩
    rw [pow_succ, hw]
    have h1 : w * z = z * w := hc w
    calc (1 - z * w) * (1 - z * a)
        = 1 - z * a - z * w + z * (w * z) * a := by noncomm_ring
      _ = 1 - z * a - z * w + z * (z * w) * a := by rw [h1]
      _ = 1 - z * (a + w - z * w * a) := by noncomm_ring

/-- **The centre of a left perfect ring has `J(Z(R)) ⊆ J(R)`, and in particular every element of
`J(Z(R))` is nilpotent.**

This is the `MP_10` half of `P_82` that `P_24` (semilocal) alone cannot supply, and it is
*strictly easier* than the semiprimary version
`jacobson_center_le_jacCenter_of_isSemiprimaryRing` (`P_20/Meta.lean`): **no idempotent lifting is
needed**, so nil-ness of `J(R)` suffices where that proof needs nilpotency.

Given `z ∈ J(Z(R))`:

* `R ⧸ J(R)` is semisimple, hence von Neumann regular, so `z̄ = z̄ ā z̄ = z̄² ā` (the image of a
  central element is central), i.e. `j := z (1 - z a) ∈ J(R)` for a lift `a`;
* `J(R)` is nil, so `jᵏ = 0`; centrality of `z` gives `jᵏ = zᵏ (1 - z a)ᵏ` and
  `(1 - z a)ᵏ = 1 - w z` (`P82.exists_one_sub_pow_center`), so `zᵏ = zᵏ⁺¹ w`;
* iterating, `zᵏ = z²ᵏ wᵏ`, i.e. `zᵏ` is **von Neumann regular with weak inverse `wᵏ`**;
* `Center.exists_central_weakInverse` upgrades that to a *central* `v`, and then `f := zᵏ v` is an
  idempotent of `Z(R)` lying in the ideal `J(Z(R))`, hence `f = 0` and `zᵏ = f zᵏ = 0`;
* a central nilpotent lies in `J(R)`, since `(y z)ᵏ = yᵏ zᵏ = 0`.

U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209-232, Thm. 4.6 and
Application 1 ("the centre of a semiprimary (resp. right perfect) ring is semiprimary (resp. right
perfect)"). -/
theorem P82.jacobson_center_le_jacobson (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    Ring.jacobson (Subring.center R) ≤ Center.jacCenter R := by
  intro z hz
  rw [Center.mem_jacCenter]
  have hzc : ∀ g : R, g * (z : R) = (z : R) * g := fun g => Subring.mem_center_iff.mp z.property g
  -- Step 1: `z (1 - z a) ∈ J(R)` for some `a`.
  have hVNR : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_of_isSemisimpleRing _
  obtain ⟨ab, hab⟩ := hVNR (Ideal.Quotient.mk (Ring.jacobson R) (z : R))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ab
  have hmem : (z : R) * (1 - (z : R) * a) ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, map_mul]
    have hqc : Ideal.Quotient.mk (Ring.jacobson R) a *
          Ideal.Quotient.mk (Ring.jacobson R) (z : R)
        = Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
          Ideal.Quotient.mk (Ring.jacobson R) a := by
      rw [← map_mul, ← map_mul, hzc a]
    have h2 : Ideal.Quotient.mk (Ring.jacobson R) (z : R)
        = Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
            Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
            Ideal.Quotient.mk (Ring.jacobson R) a := by
      calc Ideal.Quotient.mk (Ring.jacobson R) (z : R)
          = Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
              Ideal.Quotient.mk (Ring.jacobson R) a *
              Ideal.Quotient.mk (Ring.jacobson R) (z : R) := hab
        _ = Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
              (Ideal.Quotient.mk (Ring.jacobson R) a *
                Ideal.Quotient.mk (Ring.jacobson R) (z : R)) := by rw [mul_assoc]
        _ = Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
              (Ideal.Quotient.mk (Ring.jacobson R) (z : R) *
                Ideal.Quotient.mk (Ring.jacobson R) a) := by rw [hqc]
        _ = _ := by rw [mul_assoc]
    rw [mul_sub, mul_one, ← mul_assoc, ← h2, sub_self]
  -- Step 2: `z^K = z^(K+1) * w` with `K ≥ 1`.
  obtain ⟨k, hk⟩ := hnil _ hmem
  have hkK : ((z : R) * (1 - (z : R) * a)) ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  obtain ⟨w, hw⟩ := P82.exists_one_sub_pow_center z.property a (k + 1)
  have hcomm : Commute (z : R) (1 - (z : R) * a) := (hzc _).symm
  have hzero : (z : R) ^ (k + 1) * (1 - (z : R) * w) = 0 := by
    rw [← hw, ← hcomm.mul_pow]; exact hkK
  have hstep : (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * w) := by
    rw [mul_sub, mul_one, sub_eq_zero] at hzero
    exact hzero
  -- Step 3: iterate, then read off a weak inverse.
  have hiter : ∀ n : ℕ, (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * w) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * ((z : R) * w) := hstep
        _ = ((z : R) ^ (k + 1) * ((z : R) * w) ^ n) * ((z : R) * w) := by rw [← ih]
        _ = (z : R) ^ (k + 1) * ((z : R) * w) ^ (n + 1) := by
            noncomm_ring
  have hzwpow : ((z : R) * w) ^ (k + 1) = (z : R) ^ (k + 1) * w ^ (k + 1) :=
    Commute.mul_pow ((hzc w).symm : Commute (z : R) w) (k + 1)
  have hzkcen : ∀ g : R, g * (z : R) ^ (k + 1) = (z : R) ^ (k + 1) * g := fun g =>
    (Commute.pow_right (hzc g : Commute g (z : R)) (k + 1))
  have hreg : (z : R) ^ (k + 1)
      = (z : R) ^ (k + 1) * w ^ (k + 1) * (z : R) ^ (k + 1) := by
    calc (z : R) ^ (k + 1)
        = (z : R) ^ (k + 1) * ((z : R) * w) ^ (k + 1) := hiter (k + 1)
      _ = (z : R) ^ (k + 1) * ((z : R) ^ (k + 1) * w ^ (k + 1)) := by rw [hzwpow]
      _ = (z : R) ^ (k + 1) * (w ^ (k + 1) * (z : R) ^ (k + 1)) := by rw [hzkcen (w ^ (k + 1))]
      _ = (z : R) ^ (k + 1) * w ^ (k + 1) * (z : R) ^ (k + 1) := by rw [mul_assoc]
  -- Step 4: a central weak inverse gives an idempotent of `Z(R)` inside `J(Z(R))`.
  obtain ⟨v, hv⟩ := Center.exists_central_weakInverse hzkcen hreg
  set f : Subring.center R := z ^ (k + 1) * v with hfdef
  have hfval : (f : R) = (z : R) ^ (k + 1) * (v : R) := rfl
  have hf_idem : f * f = f := by
    apply Subtype.ext
    change ((z : R) ^ (k + 1) * (v : R)) * ((z : R) ^ (k + 1) * (v : R))
      = (z : R) ^ (k + 1) * (v : R)
    calc ((z : R) ^ (k + 1) * (v : R)) * ((z : R) ^ (k + 1) * (v : R))
        = ((z : R) ^ (k + 1) * (v : R) * (z : R) ^ (k + 1)) * (v : R) := by
          simp only [mul_assoc]
      _ = (z : R) ^ (k + 1) * (v : R) := by rw [← hv]
  have hf_mem : f ∈ Ring.jacobson (Subring.center R) := by
    have hzk : z ^ (k + 1) ∈ Ring.jacobson (Subring.center R) :=
      Ideal.pow_mem_of_mem _ hz (k + 1) (by omega)
    exact Ideal.mul_mem_right _ _ hzk
  have hf0 : f = 0 := by
    have hunit : IsUnit (1 - f) := by
      have hh := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hf_mem (-1)
      have heq : (1 : Subring.center R) + (-1) * f = 1 - f := by ring
      rwa [heq] at hh
    have hzero2 : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf_idem, sub_self]
    obtain ⟨u, hu⟩ := hunit
    have h2 := congrArg (fun x => x * ((u⁻¹ : (Subring.center R)ˣ) : Subring.center R)) hzero2
    simp only [zero_mul] at h2
    rw [mul_assoc, ← hu] at h2
    simpa using h2
  have hzk0 : (z : R) ^ (k + 1) = 0 := by
    have hfz : (z : R) ^ (k + 1) = (f : R) * (z : R) ^ (k + 1) := by rw [hfval]; exact hv
    rw [hfz, show (f : R) = 0 from congrArg Subtype.val hf0, zero_mul]
  -- Step 5: a central nilpotent lies in `J(R)`.
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have hnily : IsNilpotent (y * (z : R)) := by
    refine ⟨k + 1, ?_⟩
    have hcy : Commute y (z : R) := (hzc y : Commute y (z : R))
    rw [hcy.mul_pow, hzk0, mul_zero]
  exact hnily.isUnit_one_add

/-- **`MP_10` (centre) for `PROP_000082` (perfect)** — DART-unrecorded (`METAPROP_000010` has no
record for `PROP_000082`).

**The centre of a left perfect ring is perfect.**  `P_82 = P_24 ∧ P_97` (semilocal + `J(R)` left
T-nilpotent), and the two conjuncts descend for two different reasons:

* *semilocal*: `MP_10_P_24` — Camps-Dicks, "a rationally closed subring of a semilocal ring is
  semilocal" (R. Camps, W. Dicks, Israel J. Math. **81** (1993) 203-211);
* *T-nilpotent radical*: `P82.jacobson_center_le_jacobson` above puts `J(Z(R))` **inside** `J(R)`,
  after which a sequence in `J(Z(R))` is a sequence in `J(R)`, `R`'s T-nilpotence kills an initial
  product there, and the inclusion `Z(R) ↪ R` is injective, so the same product vanishes in `Z(R)`.

Note that `MP_10` is **false** for the second conjunct on its own (`P_97`, T-nilpotent radical, is
refuted by `not_MP_10_P_97` (`P_97/MetaRefutations.lean`) via Kaplansky's primitive
`F + ℤ_(p)·1`, whose `J(R) = 0` while `J(Z(R)) = p ℤ_(p)` is not even nil) — semilocality is exactly what repairs it, in the same way
that it repairs `P_21`/`P_22`.  So this is a genuine conjunction effect, not a conjunct-wise result.

U. A. First, *Semi-invariant subrings*, J. Algebra **381** (2013) 209-232, Thm. 4.6 + Application 1;
Bass, *Finitistic dimension and a homological generalization of semi-primary rings*, Trans. AMS
**95** (1960) 466-488.  Compare `MP_10_P_20` (semiprimary), which is the nilpotent-radical case of
the same statement; the proof here needs **no idempotent lifting** and so tolerates a merely nil
radical. -/
@[dart_metaproperty]
theorem MP_10_P_82 : MP_10 P_82 := by
  dsimp [MP_10, P_82, RingProperty.left]
  intro R _ h
  obtain ⟨hart, htnil⟩ := h
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr hart
  have hnilJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
    intro x hx
    obtain ⟨n, hn⟩ := htnil (fun _ ↦ x) (fun _ ↦ hx)
    exact ⟨n + 1, by rw [pow_succ']; simpa using hn⟩
  refine ⟨MP_10_P_24 hart, ?_⟩
  intro f hf
  have hf' : ∀ i, ((f i : Subring.center R) : R) ∈ Ring.jacobson R := fun i =>
    Center.mem_jacCenter.mp (P82.jacobson_center_le_jacobson hss hnilJ (hf i))
  obtain ⟨n, hn⟩ := htnil (fun i => ((f i : Subring.center R) : R)) hf'
  refine ⟨n, Subtype.ext ?_⟩
  rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
  exact hn

end Centre

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000082`).

Perfect `=` semilocal `+` left T-nilpotent radical, and both conjuncts split at the same place.

* The semilocal conjunct is `MP_5_P_24` / `not_MP_6_P_24` verbatim (`P_24/Meta.lean`,
  `P_24/MetaRefutations.lean`):
  `(∏ R i) ⧸ J ≅ ∏ (R i ⧸ J(R i))` for any index type, and a *finite* product of Artinian rings is
  Artinian.
* T-nilpotence is where the "uniform bound" character of the whole argument is clearest.  Given
  `f : ℕ → ∏ R i` with every `f k ∈ J`, each coordinate supplies its own vanishing index `N i` with
  `f 0 i * ⋯ * f (N i) i = 0`; a vanishing initial product stays vanishing when extended
  (`prod_ofFn_eq_zero_of_le`), so `Finset.univ.sup N` works simultaneously in every coordinate.
  For an infinite index type there is no such simultaneous index in general — the coordinate
  indices are unbounded.

The `MP_6` refutation does not even need to reach the T-nilpotence conjunct: `J(∏_ℕ 𝔽₂) = 0` is
trivially T-nilpotent, and it is the semilocal conjunct that fails
(`not_isArtinianRing_quot_jacobson_booleanWitness`). -/

/-- **Finite products — TRUE.** -/
@[dart_metaproperty]
theorem MP_5_P_82 : MP_5.{u} P_82 := by
  classical
  dsimp [MP_5, P_82, RingProperty.left]
  intro ι _ _ R _ hR
  cases nonempty_fintype ι
  refine ⟨?_, ?_⟩
  · have _ : ∀ i, IsArtinianRing (R i ⧸ Ring.jacobson (R i)) := fun i => (hR i).1
    have _ : IsArtinianRing (∀ i, (R i ⧸ Ring.jacobson (R i))) := inferInstance
    exact PiIdeal.piQuotJacobsonEquiv.symm.isArtinianRing
  · intro f hf
    have hfi : ∀ (i : ι) (k : ℕ), f k i ∈ Ring.jacobson (R i) := by
      intro i k
      have hk := hf k
      rw [PiIdeal.jacobson_pi] at hk
      exact (Ideal.mem_pi _ _).mp hk i
    have hex : ∀ i, ∃ n, (List.ofFn (fun k : Fin (n + 1) => f k i)).prod = 0 :=
      fun i => (hR i).2 (fun k => f k i) (hfi i)
    choose N hN using hex
    refine ⟨Finset.univ.sup N, funext fun i => ?_⟩
    rw [Pi.list_prod_apply, List.map_ofFn]
    have := prod_ofFn_eq_zero_of_le (fun k => f k i) (hN i) (Finset.univ.sup N)
      (Finset.le_sup (Finset.mem_univ i))
    simpa [Function.comp_def] using this

/-! ### Quotient rings (`MP_4`) — **TRUE** -/

/-- **Quotient rings** (`MP_4`).  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000082`).

**A quotient of a (left) perfect ring is (left) perfect** — classical (Bass, *Finitistic dimension
and a homological generalization of semi-primary rings*, Trans. AMS **95** (1960), Thm P;
Anderson–Fuller, *Rings and Categories of Modules*, §28).  Both conjuncts transfer, but only
because the *semilocal* conjunct supplies the missing hypothesis for the radical conjunct:

* **Semilocal half:** `MP_4_P_24` verbatim.
* **T-nilpotent half:** the point is that `J(S)` is not merely *contained in* something known, it
  is exactly `f(J(R))`.  That is `JacobsonQuotient.jacobson_eq_map`, whose hypothesis
  "`R ⧸ J(R)` semisimple" is *free here*: `R ⧸ J(R)` is Artinian with zero radical
  (`Ring.jacobson_quotient_jacobson`), hence semisimple
  (`IsArtinianRing.isSemisimpleRing_iff_jacobson`).  Given `J(S) = f(J(R))`, every sequence in
  `J(S)` lifts termwise to a sequence in `J(R)` (`Ideal.mem_map_iff_of_surjective`), left
  T-nilpotence upstairs kills a prefix of the lift, and `f` of that vanishing product is the
  corresponding product downstairs (`map_list_prod`).

Note the asymmetry with the refuted radical properties: `MP_4` fails for `P_21`/`P_22`/`P_97`/`P_128`
taken **alone** (the "`J(R)` is small" engine: every commutative ring is a quotient of a
semiprimitive polynomial ring), and it is precisely the semilocal conjunct of `P_82` that blocks
that engine — a semilocal ring cannot surject onto a ring whose radical grows.  `MP_4`'s hypothesis
`I ≠ ⊤` is not needed (the zero ring is perfect). -/
@[dart_metaproperty]
theorem MP_4_P_82 : MP_4 P_82 := by
  dsimp [MP_4, P_82, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hart, htnil⟩ := h
  have hart' : IsArtinianRing (R ⧸ Ring.jacobson R) := hart
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hsurj : RingHomSurjective I.ringCon.mk' := ⟨I.ringCon.mk'_surjective⟩
  refine ⟨MP_4_P_24 I hI hart, ?_⟩
  intro F hF
  have hjeq : Ring.jacobson I.ringCon.Quotient = Ideal.map I.ringCon.mk' (Ring.jacobson R) :=
    JacobsonQuotient.jacobson_eq_map I.ringCon.mk'
  have hlift : ∀ i, ∃ r : R, r ∈ Ring.jacobson R ∧ I.ringCon.mk' r = F i := fun i =>
    (Ideal.mem_map_iff_of_surjective _ I.ringCon.mk'_surjective).mp (hjeq ▸ hF i)
  choose g hgmem hgeq using hlift
  obtain ⟨n, hn⟩ := htnil g hgmem
  refine ⟨n, ?_⟩
  have hlist : (List.ofFn fun i : Fin (n + 1) => F i)
      = (List.ofFn fun i : Fin (n + 1) => g i).map I.ringCon.mk' := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact (hgeq i).symm
  rw [hlist, ← map_list_prod, hn, map_zero]

end DartLean
