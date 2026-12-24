module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.CSContinuous.PInjUniformCSHelpers
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.RingTheorems.T_100443
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

universe u

namespace DartLean

/-! # `T_102158` — semiperfect semicommutative right P-injective rings are left CS

**Statement** (`T_102158/LOG.yaml`, side codes `0:32 ∧ 3:95 ∧ 0:25 ⟹ 2:110`):
a semicommutative, right principally injective, semiperfect ring is left CS.

**Source.**  No published source is known; the proof is this project's own.

**Proof.** Semiperfectness (`DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25`) gives a
complete orthogonal family of local idempotents. Semicommutativity makes every idempotent central,
so `R ≃ ∏ᵢ eᵢReᵢ` (`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`) with each corner
local. Each corner inherits semicommutativity and right principal injectivity. In a local ring,
semicommutativity and right principal injectivity force any two nonzero left ideals to intersect:
if `I ⊓ J = ⊥` and `0 ≠ x ∈ I`, `0 ≠ y ∈ J`, then `r(x + y) ⊆ r(x)` gives `x = c(x + y)`
by right principal injectivity, two-sidedness places `c y ∈ I ⊓ J = ⊥`, and hence
`l(x) + l(y) = R`; but proper left annihilators lie in the unique maximal ideal `J(R)`, a
contradiction. Thus every local corner is left uniform, hence left CS. Finite products of left CS
rings are left CS (`MP_5_P_110`), giving `P_110.left R`. -/

namespace SemicommPInjSemiperfect

variable {A : Type u} [Ring A]

/-- In a semicommutative ring every idempotent is central. -/
private theorem idem_comm_of_semicomm (h32 : P_32 A) {e : A} (he : IsIdempotentElem e) (r : A) :
    e * r = r * e := by
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h1e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have h1 : e * r * (1 - e) = 0 := h32 e (1 - e) he1 r
  have h2 : (1 - e) * r * e = 0 := h32 (1 - e) e h1e r
  have hsplit1 : e * r * e + e * r * (1 - e) = e * r := by
    rw [← mul_add, show e + (1 - e) = (1 : A) by abel, mul_one]
  have hsplit2 : e * r * e + (1 - e) * r * e = r * e := by
    rw [← add_mul, ← add_mul, show e + (1 - e) = (1 : A) by abel, one_mul]
  rw [← hsplit1, h1, add_zero, ← hsplit2, h2, add_zero]

/-- Semiconmutativity and right principal injectivity make every left ideal two-sided. -/
private theorem isTwoSided_of_semicomm_RPInj (h32 : P_32 A) (hP : PInjCS.RPInj A)
    (I : Ideal A) : I.IsTwoSided := by
  refine ⟨fun {a} b ha => ?_⟩
  obtain ⟨c, hc⟩ := hP a (a * b) fun x hx => h32 a x hx b
  rw [hc]
  exact I.mul_mem_left c ha

/-- A local semicommutative right P-injective ring is left uniform, hence left CS. -/
private theorem P_110_left_of_isLocalRing_of_semicomm_RPInj [IsLocalRing A]
    (h32 : P_32 A) (hP : PInjCS.RPInj A) : P_110.left A := by
  have htwo : ∀ I : Ideal A, I.IsTwoSided := fun I => isTwoSided_of_semicomm_RPInj h32 hP I
  have huni : ∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
    intro I J hI hJ hIJ
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have hI2 : I.IsTwoSided := htwo I
    have hJ2 : J.IsTwoSided := htwo J
    let Lx : Ideal A := LinearMap.ker (LinearMap.mulRight A x)
    let Ly : Ideal A := LinearMap.ker (LinearMap.mulRight A y)
    have hrx : ∀ z : A, (x + y) * z = 0 → x * z = 0 := by
      intro z hz
      have hxzJ : x * z ∈ J := by
        have hyz : y * z ∈ J := hJ2.mul_mem_of_left z hyJ
        have hsum : x * z + y * z = 0 := by rwa [add_mul] at hz
        have hxneg : x * z = -(y * z) := eq_neg_of_add_eq_zero_left hsum
        rw [hxneg]
        exact J.neg_mem hyz
      have hxzI : x * z ∈ I := hI2.mul_mem_of_left z hxI
      have hmem : x * z ∈ I ⊓ J := ⟨hxzI, hxzJ⟩
      rwa [hIJ, Submodule.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hP (x + y) x hrx
    have hxsplit : x = c * x + c * y := hc.trans (mul_add c x y)
    have hxsub : x - c * x = c * y := by
      have h1 : x - c * x = c * (x + y) - c * x := congrArg (fun t => t - c * x) hc
      rw [h1, mul_add]; abel
    have hcy : c * y = 0 := by
      have hcxI : c * x ∈ I := I.mul_mem_left c hxI
      have hcyJ : c * y ∈ J := J.mul_mem_left c hyJ
      have hcyI : c * y ∈ I := by
        rw [← hxsub]
        exact I.sub_mem hxI hcxI
      have hmem : c * y ∈ I ⊓ J := ⟨hcyI, hcyJ⟩
      rwa [hIJ, Submodule.mem_bot] at hmem
    have h1mcx : (1 - c) * x = 0 := by
      rw [sub_mul, one_mul, hxsub, hcy]
    have h1mc_mem : (1 - c) ∈ Lx := by
      simpa [Lx, LinearMap.mulRight_apply] using h1mcx
    have hc_mem : c ∈ Ly := by
      simpa [Ly, LinearMap.mulRight_apply] using hcy
    have htop : Lx ⊔ Ly = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have h1 : (1 : A) ∈ Lx ⊔ Ly := by
        have hsum : (1 - c) + c = 1 := by abel
        rw [← hsum]
        exact Submodule.add_mem_sup h1mc_mem hc_mem
      have := (Lx ⊔ Ly).smul_mem a h1
      simpa using this
    have hLxJ : Lx ≤ Ring.jacobson A := by
      intro a ha
      by_contra haJ
      have hu : IsUnit a := by
        by_contra hnu
        exact haJ (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
      obtain ⟨u, rfl⟩ := hu
      have hux : (↑u : A) * x = 0 := by
        simpa [Lx, LinearMap.mulRight_apply] using ha
      exact hx0 (by
        calc x = (↑u⁻¹ : A) * ((↑u : A) * x) := by simp
          _ = 0 := by rw [hux, mul_zero])
    have hLyJ : Ly ≤ Ring.jacobson A := by
      intro a ha
      by_contra haJ
      have hu : IsUnit a := by
        by_contra hnu
        exact haJ (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
      obtain ⟨u, rfl⟩ := hu
      have huy : (↑u : A) * y = 0 := by
        simpa [Ly, LinearMap.mulRight_apply] using ha
      exact hy0 (by
        calc y = (↑u⁻¹ : A) * ((↑u : A) * y) := by simp
          _ = 0 := by rw [huy, mul_zero])
    have hle : Lx ⊔ Ly ≤ Ring.jacobson A := sup_le hLxJ hLyJ
    have hJtop : Ring.jacobson A = ⊤ := by
      have htop_le : (⊤ : Ideal A) ≤ Ring.jacobson A := htop ▸ hle
      exact le_antisymm le_top htop_le
    have h1J : (1 : A) ∈ Ring.jacobson A := by rw [hJtop]; trivial
    exact (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp h1J) isUnit_one
  intro I hI
  exact ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK => huni I K hI hK⟩

variable {B : Type u} [Ring B]

/-- `RPInj` is invariant under ring isomorphism. -/
private theorem RPInj.of_ringEquiv (φ : A ≃+* B) (h : PInjCS.RPInj A) : PInjCS.RPInj B := by
  intro a b hab
  obtain ⟨c, hc⟩ := h (φ.symm a) (φ.symm b) fun x hx => by
    have hx' : a * φ x = 0 := by
      have := congrArg φ hx
      simpa using this
    have hb := hab (φ x) hx'
    have := congrArg φ.symm hb
    simpa using this
  refine ⟨φ c, ?_⟩
  have := congrArg φ hc
  simpa using this

/-- `RPInj` passes to each factor of a product. -/
private theorem RPInj.of_pi {ι : Type*} {T : ι → Type*} [∀ i, Ring (T i)]
    (h : PInjCS.RPInj (∀ i, T i)) (j : ι) : PInjCS.RPInj (T j) := by
  classical
  intro a b hab
  let X : ∀ i, T i := Pi.single j a
  let Y : ∀ i, T i := Pi.single j b
  have hXY : ∀ z : ∀ i, T i, X * z = 0 → Y * z = 0 := by
    intro z hz
    funext i
    by_cases hi : i = j
    · subst i
      have haz : a * z j = 0 := by simpa [X] using congrFun hz j
      simpa [Y] using hab (z j) haz
    · simp [Y, Pi.single_eq_of_ne hi]
  obtain ⟨C, hC⟩ := h X Y hXY
  refine ⟨C j, ?_⟩
  have := congrFun hC j
  simpa [X, Y] using this

end SemicommPInjSemiperfect

variable {R : Type u} [Ring R]

/-- **T_102158** (matching `T_102158/LOG.yaml`, side codes `0:32 ∧ 3:95 ∧ 0:25 ⟹ 2:110`):
*semicommutative ∧ right principally injective ∧ semiperfect ⟹ left CS.* -/
@[dart_ring_theorem]
theorem T_102158 : P_32 R ∧ P_95.right R ∧ P_25 R → P_110.left R := by
  rintro ⟨h32, hright, h25⟩
  classical
  obtain ⟨n, ε, hco, hloc⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (1 : R) = 0 := by rw [← hco.complete]; simp
    have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    intro I hI
    exact absurd (Subsingleton.elim I ⊥) hI
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
      Semigroup.mem_center_iff.mpr fun z =>
        (SemicommPInjSemiperfect.idem_comm_of_semicomm h32 (hco.idem i) z).symm
    let C : Fin n → Type u := fun i => (hco.idem i).Corner
    let E : R ≃+* (∀ i, C i) := hco.ringEquivOfIsMulCentral hcen
    have hP_R : PInjCS.RPInj R := PInjCS.rPInj_of_P_95_right hright
    have hP_pi : PInjCS.RPInj (∀ i, C i) :=
      SemicommPInjSemiperfect.RPInj.of_ringEquiv E hP_R
    have hfac : ∀ i, P_110.left (C i) := fun i => by
      have hP_C : PInjCS.RPInj (C i) := SemicommPInjSemiperfect.RPInj.of_pi hP_pi i
      obtain ⟨_, hlocC⟩ := isLocalIdempotent_iff.mp (hloc i)
      let : IsLocalRing (C i) := hlocC
      have h32C : P_32 (C i) := by
        intro a b hab x
        exact Subtype.ext (h32 a.val b.val (congrArg Subtype.val hab) x.val)
      exact SemicommPInjSemiperfect.P_110_left_of_isLocalRing_of_semicomm_RPInj h32C hP_C
    exact PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_110 C E hfac

end DartLean
