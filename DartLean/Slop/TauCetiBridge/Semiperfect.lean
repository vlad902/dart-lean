module

public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import TauCeti.RingTheory.CentralIdempotent
public import TauCeti.RingTheory.Ideal.Primitive
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson
public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.Jacobson.Semiperfect


@[expose] public section

/-! # Bridges to Tau Ceti: semiperfect rings, local idempotents, primitive and connected rings

* `isSemiperfectRing_iff_tc`, `P_25_iff_tc`: our `IsSemiperfectRing` and DaRT's `P_25` are Tau
  Ceti's class `TauCeti.IsSemiperfectRing` (which lifts idempotents in quotient form).
* `isLocalIdempotent_iff`: the elementwise `IsLocalIdempotent e` is "`e` is idempotent and the
  corner ring `eRe` is local".
* `P_74_left_iff_isPrimitive_bot`: left primitive rings are those whose zero ideal is primitive
  (`Ideal.IsPrimitive`); `P_74_left_of_isSimpleModule_of_faithfulSMul` shows that a faithful
  simple module in *any* universe witnesses `P_74.left`.
* `P_38_iff_centralIdempotents`: `P_38` in terms of `TauCeti.centralIdempotents`.
-/

namespace DartLean

universe u v

variable {R : Type u} [Ring R]

/-- Our elementwise `IsSemiperfectRing` is Tau Ceti's class. -/
theorem isSemiperfectRing_iff_tc : IsSemiperfectRing R ↔ TauCeti.IsSemiperfectRing R := by
  refine ⟨fun ⟨hss, hlift⟩ => ⟨hss, fun x hx => ?_⟩, fun h => ⟨h.isSemisimpleRing, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact idempotentsLiftModJacobson_iff.mp hlift x hx
  · exact idempotentsLiftModJacobson_iff.mpr fun x hx => h.exists_isIdempotentElem_eq _ hx

/-- DaRT's `P_25` ("semiperfect") is Tau Ceti's `IsSemiperfectRing`. -/
theorem P_25_iff_tc : P_25 R ↔ TauCeti.IsSemiperfectRing R := by
  refine Iff.trans ?_ isSemiperfectRing_iff_tc
  rw [isSemiperfectRing_iff_isArtinianRing, idempotentsLiftModJacobson_iff]
  rfl

/-- `IsLocalIdempotent e` says exactly that `e` is idempotent with local corner ring `eRe`. -/
theorem isLocalIdempotent_iff {e : R} :
    IsLocalIdempotent e ↔ ∃ he : IsIdempotentElem e, IsLocalRing he.Corner := by
  constructor
  · intro h
    have he := h.isIdempotentElem
    refine ⟨he, ?_⟩
    have : Nontrivial he.Corner :=
      ⟨⟨1, 0, fun h1 => h.ne_zero (congrArg Subtype.val h1)⟩⟩
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
    obtain ⟨hex, hxe⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
    rcases h.mem_jacobson_or_isUnit x.val hex hxe with hJ | ⟨b, heb, hbe, hxb, hbx⟩
    · right
      refine he.isUnit_corner_iff.mpr ?_
      have h2 : 1 - e + (1 - x : he.Corner).val = 1 + (-1) * x.val := by
        change 1 - e + (e - x.val) = _
        noncomm_ring
      rw [h2]
      exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ (-1)
    · left
      exact he.isUnit_corner_iff.mpr (isUnit_one_sub_add_of_corner_inv he hex hxe heb hbe hxb hbx)
  · rintro ⟨he, hloc⟩
    refine ⟨he, fun h0 => one_ne_zero (α := he.Corner) (Subtype.ext h0), fun a hea hae => ?_⟩
    let x : he.Corner := ⟨a, (Subsemigroup.mem_corner_iff he).mpr ⟨hea, hae⟩⟩
    by_cases hx : IsUnit x
    · obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hx
      obtain ⟨hey, hye⟩ := (Subsemigroup.mem_corner_iff he).mp y.property
      exact Or.inr ⟨y.val, hey, hye, congrArg Subtype.val hxy, congrArg Subtype.val hyx⟩
    · exact Or.inl (he.mem_jacobson_corner_iff.mp (IsLocalRing.mem_jacobson_of_not_isUnit hx))

/-- A faithful simple left module in **any** universe witnesses `P_74.left`: its annihilator `⊥`
is primitive, and a primitive ideal is realized by a simple module in the universe of `R`. -/
theorem P_74_left_of_isSimpleModule_of_faithfulSMul (M : Type v) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] [FaithfulSMul R M] : P_74.left R := by
  have h := Ideal.isPrimitive_annihilator (R := R) M
  rw [Module.annihilator_eq_bot.mpr inferInstance] at h
  obtain ⟨N, _, _, hN, hann⟩ := h.exists_annihilator
  exact ⟨N, _, _, hN, Module.annihilator_eq_bot.mp hann⟩

/-- **Left primitive rings** (DaRT's `P_74`, left-handed) are the rings whose zero ideal is
primitive in Tau Ceti's sense (`Ideal.IsPrimitive`). -/
theorem P_74_left_iff_isPrimitive_bot : P_74.left R ↔ (⊥ : Ideal R).IsPrimitive := by
  constructor
  · rintro ⟨M, _, _, hM, hf⟩
    have h := Ideal.isPrimitive_annihilator (R := R) M
    rwa [Module.annihilator_eq_bot.mpr hf] at h
  · intro h
    obtain ⟨M, _, _, hM, hann⟩ := h.exists_annihilator
    exact ⟨M, _, _, hM, Module.annihilator_eq_bot.mp hann⟩

/-- DaRT's `P_38` ("directly irreducible"): the only central idempotents are `0` and `1`. -/
theorem P_38_iff_centralIdempotents :
    P_38 R ↔ ∀ e ∈ TauCeti.centralIdempotents R, e = 0 ∨ e = 1 := by
  refine ⟨fun h e he => h e (TauCeti.isIdempotentElem_of_mem_centralIdempotents he)
      (TauCeti.mul_comm_of_mem_centralIdempotents he),
    fun h e he hc => h e (TauCeti.mem_centralIdempotents.mpr
      ⟨he, Subring.mem_center_iff.mpr fun x => (hc x).symm⟩)⟩

/-- DaRT's `P_24` ("semilocal") is Tau Ceti's `IsSemilocalRing`: both say that the radical
quotient is a semisimple ring, one phrased as Artinian, the other as semisimple. -/
theorem P_24_iff_tc : P_24 R ↔ TauCeti.IsSemilocalRing R :=
  (isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.symm).trans
    (TauCeti.isSemilocalRing_iff R).symm

/-- DaRT's `P_97.left` ("T-nilpotent radical") is Tau Ceti's `IsLeftTNilpotent` on `J(R)`. -/
theorem P_97_left_iff_tc :
    P_97.left R ↔ TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R) :=
  isLeftTNilpotent_iff_old.symm.trans isLeftTNilpotent_iff_tc

/-- Our `IsLeftPerfectRing` is Tau Ceti's class. -/
theorem isLeftPerfectRing_iff_tc : IsLeftPerfectRing R ↔ TauCeti.IsLeftPerfectRing R := Iff.rfl

/-- DaRT's `P_82.left` ("left perfect") is Tau Ceti's `IsLeftPerfectRing`. -/
theorem P_82_left_iff_tc : P_82.left R ↔ TauCeti.IsLeftPerfectRing R :=
  ⟨fun ⟨h24, hT⟩ =>
      { toIsSemilocalRing := P_24_iff_tc.mp h24, isLeftTNilpotent := P_97_left_iff_tc.mp hT },
    fun h =>
      ⟨P_24_iff_tc.mpr h.toIsSemilocalRing, P_97_left_iff_tc.mpr h.isLeftTNilpotent⟩⟩

end DartLean
