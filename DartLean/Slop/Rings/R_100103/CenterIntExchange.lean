module

public import DartLean.Slop.Rings.R_100103.CenterTopRegular
public import DartLean.Slop.Regular.ExchangeElem
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_133
public import DartLean.Slop.RingTheorems.T_377
public import DartLean.Slop.RingTheorems.T_378
public import DartLean.Rings.R_1.Def
public import DartLean.RingMetaProperty
public import DartLean.Slop.NCAdicCompletion.Engines

@[expose] public section

/-! # The centre of an exchange / clean / stable-range-1 ring can be `ℤ`

The witness ring `CenterTopRegular.RR` of `not_MP_10_P_31` (upper triangular `ℕ × ℕ` matrices
over `ℚ` with `pₙ`-integral diagonal and finitely many nonzero off-diagonal columns) has centre
`ℤ` (`CenterTopRegular.centerEquiv`), and the diagonal map `dHom : RR ↠ ∏ₙ ℤ_(pₙ)` onto a product
of local rings has a **nil** kernel (`CenterTopRegular.isNilpotent_of_diag_zero`), contained in
`J(RR)` (`CenterTopRegular.ker_le_jacobson`).  From this:

* `RR` is an **exchange** ring: suitability (Nicholson's criterion (1)) descends along the nil
  ideal `ker dHom` (`ExchangeElem.isSuitableElem_of_quotient`, `isSuitableElem_of_isNilpotent`),
  and `∏ₙ ℤ_(pₙ)` is clean, hence exchange;
* `RR` is **clean**: idempotents lift along `dHom` (exchange), units lift along `dHom`
  (kernel inside the radical), and `∏ₙ ℤ_(pₙ)` is clean;
* `RR` has **stable range 1**: `∏ₙ ℤ_(pₙ)` does (local rings do, componentwise), and units lift.

Rule-derived consequences (`T_378`, `T_377`, `T_132` with `P_31_RR`, `T_133`) give `P_146`,
`P_48`, `P_26`, `P_50`, `P_53`.  The centre `ℤ` has none of these properties (see the
`Slop/Rings/R_1/P_*.lean` files), so `MP_10` fails for `P_27, P_47, P_48, P_50, P_52, P_53,
P_146`; the per-property statements live in the respective `MetaRefutations.lean` files via the
generic `not_MP_10_of_RR` below. -/

universe u

namespace DartLean

namespace R_100103

open CenterTopRegular

/-- Elements of `ker dHom` are nilpotent. -/
theorem isNilpotent_of_mem_ker {x : RR} (hx : x ∈ RingHom.ker dHom) : IsNilpotent x := by
  obtain ⟨k, hk⟩ : IsNilpotent ((x : IA)) := isNilpotent_of_diag_zero (mem_ker_dHom.mp hx) x.property.2
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

theorem isUnit_of_isUnit_dHom {u : RR} (hu : IsUnit (dHom u)) : IsUnit u :=
  NCAdicCompletion.isUnit_of_isUnit_map dHom dHom_surjective ker_le_jacobson hu

theorem isClean_pi_AA : IsClean (∀ n, AA n) := isClean_pi fun _ => isClean_of_isLocalRing

theorem isStableRange1_pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    (h : ∀ i, IsStableRange1 (A i)) : IsStableRange1 (∀ i, A i) := by
  intro a b x hx
  choose y hy using fun i => h i (a i) (b i) (x i) (congrFun hx i)
  refine ⟨y, ?_⟩
  rw [Pi.isUnit_iff]
  exact hy

/-- **`RR` is an exchange ring.** -/
theorem isExchange_RR : IsExchange RR := by
  have hq : IsExchange (RR ⧸ RingHom.ker dHom) :=
    (isExchange_of_isClean isClean_pi_AA).surjective
      ((RingHom.quotientKerEquivOfSurjective dHom_surjective).symm : (∀ n, AA n) →+* _)
      (RingHom.quotientKerEquivOfSurjective dHom_surjective).symm.surjective
  refine ExchangeElem.isExchange_of_forall_isSuitableElem fun a => ?_
  refine ExchangeElem.isSuitableElem_of_quotient (I := RingHom.ker dHom) (fun z hz => ?_)
    (ExchangeElem.isSuitableElem_of_isExchange hq _)
  exact ExchangeElem.isSuitableElem_of_isNilpotent (isNilpotent_of_mem_ker hz)

/-- **`RR` is clean.** -/
theorem isClean_RR : IsClean RR := by
  intro a
  obtain ⟨e', u', he', hu', ha'⟩ := isClean_pi_AA (dHom a)
  obtain ⟨e, he, hee⟩ := isExchange_RR.exists_isIdempotentElem_map_eq dHom dHom_surjective he'
  refine ⟨e, a - e, he, isUnit_of_isUnit_dHom ?_, by abel⟩
  rw [map_sub, hee, ha', add_sub_cancel_left]
  exact hu'

/-- **`RR` has stable range 1.** -/
theorem isStableRange1_RR : IsStableRange1 RR := by
  intro a b x hx
  obtain ⟨y', hy'⟩ := isStableRange1_pi (fun n => isStableRange1_of_isLocalRing (R := AA n))
    (dHom a) (dHom b) (dHom x) (by rw [← map_mul, ← map_add, hx, map_one])
  obtain ⟨y, rfl⟩ := dHom_surjective y'
  exact ⟨y, isUnit_of_isUnit_dHom (by rw [map_add, map_mul]; exact hy')⟩

theorem P_27_RR : P_27 RR := isStableRange1_RR
theorem P_47_RR : P_47 RR := isExchange_RR
theorem P_52_RR : P_52 RR := isClean_RR
theorem P_146_RR : P_146 RR := T_378 P_47_RR
theorem P_48_RR : P_48 RR := (T_377.mp P_146_RR).1
theorem P_26_RR : P_26 RR := (T_377.mp P_146_RR).2
theorem P_50_RR : P_50 RR := T_132.mpr ⟨P_26_RR, P_31_RR⟩
theorem P_53_RR : P_53 RR := T_133 P_52_RR

/-- `Z(ULift RR) ≅ ULift ℤ = ULift R_1`. -/
noncomputable def centerULiftEquiv : Subring.center (ULift.{u} RR) ≃+* ULift.{u} R_1 :=
  ((Subring.centerCongr (ULift.ringEquiv (R := RR))).trans centerEquiv.symm).trans
    (ULift.ringEquiv (R := ℤ)).symm

/-- **Generic refutation of `MP_10`** from `RR`: any property that `RR` has but `ℤ` lacks is not
inherited by centres. -/
theorem not_MP_10_of_RR {P : RingProperty.{u}} (h1 : P.left (ULift.{u} RR))
    (h2 : ¬ P.left (ULift.{u} R_1)) : ¬ MP_10.{u} P := fun h =>
  h2 (P.well_defined centerULiftEquiv (h h1))

end R_100103

end DartLean
