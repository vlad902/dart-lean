module

public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.CommutativeAlgebra.HLocalStableRange
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Valuation.FGCStructure

@[expose] public section

universe u

namespace DartLean

/-! # An FGC ring with essential socle has stable range one

Use Brandal's factor classification (LNM 723, Main Theorem 9.1). The valuation factors
are local (or trivial), and the torch factors have stable range one
(`Torch.stableRangeOne_of_isTorch`). An essential socle descends to direct factors, so the domain factors have nonzero socle
and are fields. Stable range one then follows coordinatewise.

This is a consequence of the classification and the torch stable range theorem.
No published source for the combined statement is known.
-/

/-! ## Torch rings have stable range 1

Let `P` be the unique minimal prime of the torch `R` and `D = R ⧸ P`, an `h`-local Bézout domain.
* `P` lies in every maximal ideal, so a lift of a unit of `D` is a unit of `R`; hence stable
  range 1 descends from `D` to `R`.
* Choose a maximal `M₀ ⊇ ann(p)` for some `0 ≠ p ∈ P`; then `P R_{M₀} ≠ 0`, so
  `V = R_{M₀} ⧸ P R_{M₀}` (`≅ D_{J₀}`, `J₀ = M₀ ⧸ P`) is a maximal valuation ring because
  `R_{M₀}` is almost maximal.  Hensel's lemma there (`Torch.exists_root_of_isMaximalCongruence`)
  plus the rational root theorem over the Bézout domain `D` give both Hensel forms at `J₀`
  (`HLocalSR.henselCubic_of`, `HLocalSR.henselQuad_of`).  `J₀ ≠ 0` since `R` is not local.
* `D` has stable range 1 by `HLocalSR.stableRangeOne`. -/

namespace Torch

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- **A torch ring has stable range 1.** -/
theorem stableRangeOne_of_isTorch (h : Torch.IsTorch R) (a b x : R) (hx : x * a + b = 1) :
    ∃ y : R, IsUnit (a + y * b) := by
  classical
  obtain ⟨hnloc, ⟨P, hPp, hPmin, hP0, -, hPh⟩, hbez, hloc⟩ := h
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have : Nontrivial R := ⟨⟨p, 0, hp0⟩⟩
  -- the henselian place
  let I : Ideal R := LinearMap.ker (LinearMap.mulRight R p)
  have hmemI : ∀ x, x ∈ I ↔ x * p = 0 := fun x => by simp [I]
  have hItop : I ≠ ⊤ := fun h => hp0 (by simpa using (hmemI 1).1 (h ▸ Submodule.mem_top))
  obtain ⟨M₀, hM₀, hIM⟩ := Ideal.exists_le_maximal I hItop
  have : M₀.IsPrime := hM₀.isPrime
  have hPM : P ≤ M₀ := hPmin M₀ hM₀.isPrime
  let L := Localization.AtPrime M₀
  let J : Ideal L := P.map (algebraMap R L)
  have hpJ : algebraMap R L p ≠ 0 := by
    rw [Ne, IsLocalization.map_eq_zero_iff M₀.primeCompl L]
    rintro ⟨⟨m, hm⟩, hmp⟩
    exact hm (hIM ((hmemI m).2 hmp))
  have hJ0 : J ≠ ⊥ := fun h => hpJ (by
    have := Ideal.mem_map_of_mem (algebraMap R L) hpP
    rw [show P.map (algebraMap R L) = J from rfl, h] at this
    simpa using this)
  have hJle : J ≤ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hPM
  let V := L ⧸ J
  have : Nontrivial V := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal L).ne_top hJle)
  have : IsLocalRing V := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  have hMC : Torch.IsMaximalCongruence V := ((hloc M₀ hM₀).2 J hJ0).2
  have : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson (I := J) (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal _]; exact hJle)
  let ψ : R →+* V := (Ideal.Quotient.mk J).comp (algebraMap R L)
  have hψU : ∀ x, IsUnit (ψ x) ↔ x ∉ M₀ := by
    intro x
    constructor
    · intro hu
      exact (IsLocalization.AtPrime.isUnit_to_map_iff L M₀ x).1
        ((isUnit_map_iff (Ideal.Quotient.mk J) _).1 hu)
    · intro hx
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff L M₀ x).2 hx).map (Ideal.Quotient.mk J)
  have hψker : ∀ x, ψ x = 0 ↔ x ∈ P := by
    intro x
    have hdisj : Disjoint (M₀.primeCompl : Set R) P :=
      Set.disjoint_left.2 fun y hy hyP => hy (hPM hyP)
    have := IsLocalization.under_map_of_isPrime_disjoint M₀.primeCompl L hPp hdisj
    change Ideal.Quotient.mk J (algebraMap R L x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    conv_rhs => rw [← this]
    rfl
  have hrep : ∀ v : V, ∃ y t : R, t ∉ M₀ ∧ ψ t * v = ψ y := by
    intro v
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨⟨y, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M₀.primeCompl l
    refine ⟨y, t, ht, ?_⟩
    change Ideal.Quotient.mk J (algebraMap R L t) * _ = Ideal.Quotient.mk J (algebraMap R L y)
    rw [← map_mul, IsLocalization.mk'_spec'_mk]
  -- pass to `D = R ⧸ P`
  have : IsBezout R := hbez
  have : IsBezout (R ⧸ P) := Torch.isBezout_quotient P
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let mk := Ideal.Quotient.mk P
  let φ : R ⧸ P →+* V := Ideal.Quotient.lift P ψ (fun x hx => (hψker x).2 hx)
  have hφ : ∀ x, φ (mk x) = ψ x := fun x => rfl
  have hφinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun d hd => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hψker x).1 hd)
  let J₀ : Ideal (R ⧸ P) := M₀.map mk
  have hJ₀mem : ∀ x, mk x ∈ J₀ ↔ x ∈ M₀ := fun x => Ideal.mem_quotient_iff_mem hPM
  have hJ₀max : J₀.IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective mk Ideal.Quotient.mk_surjective
      hM₀).resolve_left fun htop => hM₀.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : mk 1 ∈ J₀ := by
      rw [map_one]
      change (1 : R ⧸ P) ∈ M₀.map mk
      rw [htop]; exact Submodule.mem_top
    exact (hJ₀mem 1).1 this
  have hJ₀ne : J₀ ≠ ⊥ := by
    intro hbot
    apply hnloc
    have hMP : M₀ ≤ P := fun y hy => by
      have : mk y ∈ J₀ := (hJ₀mem y).2 hy
      rw [hbot, Ideal.mem_bot] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    refine IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun M hM => ?_⟩
    exact (hM₀.eq_of_le hM.ne_top ((hMP.trans (hPmin M hM.isPrime)))).symm
  have hunit : ∀ d, IsUnit (φ d) ↔ d ∉ J₀ := by
    intro d
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [hφ, hψU, ← hJ₀mem]
  have hrepD : ∀ v : V, ∃ y t : R ⧸ P, t ∉ J₀ ∧ φ t * v = φ y := by
    intro v
    obtain ⟨y, t, ht, hyt⟩ := hrep v
    exact ⟨mk y, mk t, by rw [hJ₀mem]; exact ht, hyt⟩
  have hhl : IsHLocal (R ⧸ P) := hPh.2
  obtain ⟨y, hy⟩ := HLocalSR.stableRangeOne hhl hJ₀max hJ₀ne
    (HLocalSR.henselCubic_of hMC φ hφinj hunit hrepD)
    (HLocalSR.henselQuad_of hMC φ hφinj hunit hrepD) (mk a) (mk b) (mk x)
    (by rw [← map_mul, ← map_add, hx, map_one])
  -- lift the unit back to `R`
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, ?_⟩
  obtain ⟨w, hw⟩ := hy.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hmem : 1 - (a + y * b) * w ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, map_add, map_mul]
    change 1 - (mk a + mk y * mk b) * mk w = 0
    rw [hw, sub_self]
  have := Torch.isUnit_one_sub hPmin hmem
  rw [sub_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end Torch

/-- A commutative domain with a minimal ideal is a field. -/
theorem isField_of_isDomain_of_socle_ne_bot {A : Type u} [CommRing A] [IsDomain A]
    (hs : Ring.socle A ≠ ⊥) : IsField A := by
  obtain ⟨T, hT⟩ : ∃ T : Ideal A, IsAtom T := by
    by_contra hno
    push Not at hno
    apply hs
    rw [socle_eq_sSup_atoms, sSup_eq_bot]
    exact fun T hT => absurd hT (hno T)
  obtain ⟨a, haT, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.1
  refine ⟨exists_pair_ne A, mul_comm, fun {x} hx => ?_⟩
  have hle : Ideal.span {a * x} ≤ T := (Ideal.span_singleton_le_iff_mem _).2 (T.mul_mem_right x haT)
  have hne : Ideal.span {a * x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero ha hx
  have heq : Ideal.span {a * x} = T := (hT.le_iff.mp hle).resolve_left hne
  rw [← heq, Ideal.mem_span_singleton'] at haT
  obtain ⟨r, hr⟩ := haT
  refine ⟨r, mul_left_cancel₀ ha ?_⟩
  linear_combination hr

private theorem stableRangeOne_of_chain {A : Type u} [CommRing A]
    (h : P_76.left A) : P_27 A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro a b x hx
    exact ⟨0, Subsingleton.elim (a + 0 * b) 1 ▸ isUnit_one⟩
  · have : IsLocalRing A := by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal A
      refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => ?_⟩
      rcases h N M with hle | hle
      · exact hN.eq_of_le hM.ne_top hle
      · exact (hM.eq_of_le hN.ne_top hle).symm
    exact isStableRange1_of_isLocalRing

@[dart_ring_theorem]
theorem T_101502 {R : Type u} [Ring R] : P_168 R ∧ P_101.left R → P_27 R := by
  rintro ⟨⟨hc, hfgc⟩, hsoc⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  refine IsFGCRing.factor_induction (motive := fun A _ => P_101.left A → P_27 A)
    ?_ ?_ ?_ hfgc hsoc
  · intro A _ hA hs
    rcases hA with hval | ⟨hdom, -, -⟩ | htorch
    · exact stableRangeOne_of_chain hval.1
    · have hs' : Ring.socle A ≠ ⊥ := by
        simpa using hs ⊤ top_ne_bot
      let : Field A := (isField_of_isDomain_of_socle_ne_bot hs').toField
      exact isStableRange1_of_isLocalRing
    · exact Torch.stableRangeOne_of_isTorch htorch
  · intro A B _ _ ihA ihB h a b x hx
    have hA := ihA (MP_100001_P_101 h)
    have hB := ihB (MP_100001_P_101 (P_101.well_defined RingEquiv.prodComm h))
    obtain ⟨y₁, hy₁⟩ := hA a.1 b.1 x.1 (congrArg Prod.fst hx)
    obtain ⟨y₂, hy₂⟩ := hB a.2 b.2 x.2 (congrArg Prod.snd hx)
    exact ⟨(y₁, y₂), Prod.isUnit_iff.mpr ⟨hy₁, hy₂⟩⟩
  · intro A B _ _ e ih h
    exact P_27.well_defined e (ih (P_101.well_defined e.symm h))

theorem T_101502_right {R : Type u} [Ring R] : P_168 R ∧ P_101.right R → P_27 R := by
  rintro ⟨hfgc, hsoc⟩
  exact T_101502 ⟨hfgc, (RingProperty.left_iff_right_of_isMulCommutative hfgc.1).mpr hsoc⟩

end DartLean
