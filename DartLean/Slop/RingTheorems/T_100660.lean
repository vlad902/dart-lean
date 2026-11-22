module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.RingTheorems.T_100483

public import MathlibPRs.PR32035.RingTheory.Gorenstein.Localization

@[expose] public section

universe u

namespace DartLean

/-! # `T_100660` — commutative ∧ Noetherian ∧ arithmetical ⟹ Gorenstein

Arithmetical and Gorenstein are commutative-only, so `commutative` is listed.

**Proof.**  Uncited (the rule is the
composite of two standard facts: a Noetherian chain ring is a principal ideal ring, and a
commutative PIR is Gorenstein, Matsumura, *Commutative Ring Theory*, Thm 18.1, = `T_100483`).
1. *Every `R_𝔭` has totally ordered principal ideals* (`ArithNoetherian.mem_or_mem`).  For
   `a, b ∈ R`, distributivity applied to `a ∈ R a ∩ (R b + R (a - b))` gives `r` with
   `r b ∈ R a` and `(1 - r) a ∈ R b`.  One of `r`, `1 - r` lies outside `𝔭`, so in `R_𝔭` either
   `b ∈ R_𝔭 a` or `a ∈ R_𝔭 b`.
2. *So `R_𝔭` is Bézout, hence (Noetherian) a principal ideal ring.*
3. *A commutative PIR is Gorenstein* (`PIRLocal.isGorensteinRing`, from `T_100483`); a local
   Gorenstein ring is Gorenstein local.  So every `R_𝔭` is Gorenstein local, and `R` (Noetherian)
   is Gorenstein.
-/

namespace ArithNoetherian

variable {R : Type u} [CommRing R]

/-- In a ring with distributive ideal lattice, `r b ∈ R a` and `(1 - r) a ∈ R b` for some `r`. -/
theorem exists_mul_mem (hd : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) (a b : R) :
    ∃ r : R, r * b ∈ Ideal.span {a} ∧ (1 - r) * a ∈ Ideal.span {b} := by
  have hmem : a ∈ Ideal.span {a} ⊓ (Ideal.span {b} ⊔ Ideal.span {a - b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have := Submodule.add_mem_sup (Ideal.mem_span_singleton_self b)
      (Ideal.mem_span_singleton_self (a - b))
    rwa [add_sub_cancel] at this
  rw [hd] at hmem
  obtain ⟨x, ⟨hxa, hxb⟩, y, ⟨hya, hyab⟩, hxy⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyab
  refine ⟨r, ?_, ?_⟩
  · have : r * b = r * a - r * (a - b) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)) hya
  · have : (1 - r) * a = x - r * b := by linear_combination (-1 : R) * hxy
    rw [this]
    exact Ideal.sub_mem _ hxb (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))

variable (p : Ideal R) [p.IsPrime]

/-- **Step 1.** Principal ideals of `R_𝔭` are totally ordered. -/
theorem mem_or_mem (hd : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K))
    (x y : Localization.AtPrime p) :
    x ∈ Ideal.span {y} ∨ y ∈ Ideal.span {x} := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  have hspan : ∀ (c : R) (u : p.primeCompl),
      Ideal.span {IsLocalization.mk' (Localization.AtPrime p) c u} =
        Ideal.span {algebraMap R (Localization.AtPrime p) c} := by
    intro c u
    rw [← IsLocalization.mk'_spec (Localization.AtPrime p) c u,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ u)]
  dsimp only
  simp only [← Ideal.span_singleton_le_iff_mem, hspan]
  rw [Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  obtain ⟨r, hr, hr'⟩ := exists_mul_mem hd a b
  by_cases hrp : r ∈ p
  · -- `1 - r` is a unit in `R_𝔭`, so `a ∈ R_𝔭 b`.
    left
    have hu : IsUnit (algebraMap R (Localization.AtPrime p) (1 - r)) :=
      IsLocalization.map_units _ (⟨1 - r, fun h => (‹p.IsPrime›).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using p.add_mem h hrp))⟩ : p.primeCompl)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr'
    refine (hu.dvd_mul_left).mp ?_
    rw [← map_mul, ← hc, map_mul]
    exact dvd_mul_left _ _
  · right
    have hu : IsUnit (algebraMap R (Localization.AtPrime p) r) :=
      IsLocalization.map_units _ (⟨r, hrp⟩ : p.primeCompl)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr
    refine (hu.dvd_mul_left).mp ?_
    rw [← map_mul, ← hc, map_mul]
    exact dvd_mul_left _ _

/-- **Step 2.** `R_𝔭` is a principal ideal ring. -/
theorem isPrincipalIdealRing [IsNoetherianRing R]
    (hd : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) :
    IsPrincipalIdealRing (Localization.AtPrime p) := by
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have : IsBezout (Localization.AtPrime p) := by
    rw [IsBezout.iff_span_pair_isPrincipal]
    intro x y
    rw [Ideal.span_insert]
    rcases mem_or_mem p hd x y with h | h
    · rw [sup_eq_right.mpr ((Ideal.span_singleton_le_span_singleton).mpr
        ((Ideal.mem_span_singleton).mp h))]
      exact ⟨⟨y, rfl⟩⟩
    · rw [sup_eq_left.mpr ((Ideal.span_singleton_le_span_singleton).mpr
        ((Ideal.mem_span_singleton).mp h))]
      exact ⟨⟨x, rfl⟩⟩
  infer_instance

/-- **T_100660, core.** A commutative Noetherian ring with distributive ideal lattice is Gorenstein. -/
theorem isGorensteinRing [IsNoetherianRing R]
    (hd : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)) : IsGorensteinRing R := by
  refine (isGorensteinRing_def R).mpr fun p hp => ?_
  have := isPrincipalIdealRing p hd
  have : IsGorensteinRing (Localization.AtPrime p) := PIRLocal.isGorensteinRing _
  exact IsGorensteinLocalRing.of_isLocalRing_of_isGorensteinRing _

end ArithNoetherian

variable {R : Type u} [Ring R]

/-- **T_100660** (matching `T_100660/LOG.yaml`, side codes `0:1 ∧ 2:64 ∧ 0:159 ⟹ 0:121`):
*commutative ∧ left Noetherian ∧ arithmetical ⟹ Gorenstein.* -/
@[dart_ring_theorem]
theorem T_100660 : P_1 R ∧ P_64.left R ∧ P_159 R → P_121 R := by
  rintro ⟨-, h64, ⟨hc, hd⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := h64
  exact ⟨hc, this, ArithNoetherian.isGorensteinRing hd⟩

/-- **T_100660, mirror** (side codes `0:1 ∧ 3:64 ∧ 0:159 ⟹ 0:121`). -/
theorem T_100660_right : P_1 R ∧ P_64.right R ∧ P_159 R → P_121 R := by
  rintro ⟨h1, h64, h159⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_121).mpr
    (T_100660 (R := Rᵐᵒᵖ) ⟨P_1.symmetric h1, h64,
      (SymmetricRingProperty.symmetric_iff' R P_159).mp h159⟩)

end DartLean
