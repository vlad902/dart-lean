module

public import DartLean.Slop.Divisibility.BezoutIdempotents
public import DartLean.Slop.Divisibility.BezoutGoldieOreHelpers
public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Socle.MarkovMaxPICoreRing

@[expose] public section

/-! # Right Bézout left Goldie rings: from right Goldie to left Goldie modulo the prime radical

Let `R` be right Bézout and left Goldie, `P` its prime radical, `A = R ⧸ P`.  If `A` is right
Goldie, then `A` is left Goldie (`P_86_left_quotient_of_P_86_right`).

Proof: the classical right quotient ring `Q` of `A` is semisimple, so it has a
complete orthogonal family of idempotents with corner inverses; the Bézout conjugation trick
(`BezoutIdempotents.exists_conj_eq`) moves them into `A`, where they are LCC; lift them to `R`
(`P` is nilpotent, Lanski); then `BezoutIdempotents.exists_leftAnnihilator_eq` gives `P = l(w)`,
and `GoldieQuotientHelpers.P_86_left_quotient_of_leftAnnihilator` gives left Goldie.
-/

universe u

namespace DartLean

namespace BezoutGoldieQuotient

open BezoutIdempotents GoldieSemiprime

variable {R : Type u} [Ring R]

/-- Finite right gcds pass to quotients. -/
theorem exists_right_gcd_quotient (hb : IsBezout Rᵐᵒᵖ) (I : Ideal R) [I.IsTwoSided] {ι : Type*}
    [Fintype ι] (x : ι → R ⧸ I) :
    ∃ g, (∀ k, ∃ p, x k = g * p) ∧ ∃ a : ι → R ⧸ I, g = ∑ k, x k * a k := by
  choose y hy using fun k => Ideal.Quotient.mk_surjective (I := I) (x k)
  obtain ⟨g, hp, a, ha⟩ := exists_right_gcd_fintype hb y
  refine ⟨Ideal.Quotient.mk I g, fun k => ?_, fun k => Ideal.Quotient.mk I (a k), ?_⟩
  · obtain ⟨p, hp⟩ := hp k
    exact ⟨Ideal.Quotient.mk I p, by rw [← hy k, hp, map_mul]⟩
  · rw [ha, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hy k]

/-- Conjugates of a complete orthogonal family are complete orthogonal. -/
theorem completeOrthogonalIdempotents_conj {Q : Type*} [Ring Q] {ι : Type*} [Fintype ι]
    {ε : ι → Q} (hε : CompleteOrthogonalIdempotents ε) (u : Qˣ) :
    CompleteOrthogonalIdempotents fun k => (↑u⁻¹ : Q) * ε k * u := by
  refine ⟨⟨fun k => ?_, fun k l hkl => ?_⟩, ?_⟩
  · change _ * _ = _
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (ε k), (hε.idem k).eq]
  · change _ * _ = 0
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (ε k), hε.ortho hkl, zero_mul, mul_zero]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hε.complete, mul_one, Units.inv_mul]

/-- **`R/P` right Goldie ⟹ `R/P` left Goldie** for `R` right Bézout and left Goldie, `P` the
prime radical. -/
theorem P_86_left_quotient_of_P_86_right (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R)
    (h86r : P_86.right (R ⧸ (primeRadical R).asIdeal)) :
    P_86.left (R ⧸ (primeRadical R).asIdeal) := by
  classical
  set P := primeRadical R with hP
  set π : R →+* R ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal with hπ
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ P := fun x => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have h11 : P_11 (R ⧸ P.asIdeal) := MarkovMaxPICore.P_11_quotient_primeRadical
  let := oreSetRight h11 h86r
  have := isSemisimpleRing_rightQuotient h11 h86r
  have := isDedekindFiniteMonoid_rightQuotient h11 h86r
  obtain ⟨ι, _, ε, hε, hεc⟩ :=
    exists_completeOrthogonalIdempotents_hasCornerInverses (R := RightQuotient (R ⧸ P.asIdeal))
  obtain ⟨s, hs, hx⟩ := exists_common_denom_right Finset.univ ε
  obtain ⟨u, hf⟩ := exists_conj_eq κ (exists_right_gcd_quotient hb P.asIdeal) hε (isUnit_κ hs)
    (fun k => hx k (Finset.mem_univ k))
  choose f hf using hf
  have hfco : CompleteOrthogonalIdempotents f :=
    (CompleteOrthogonalIdempotents.map_injective_iff κ κ_injective).mp (by
      have : (κ ∘ f) = fun k => (↑u⁻¹ : RightQuotient _) * ε k * (u : RightQuotient _) := funext hf
      rw [this]; exact completeOrthogonalIdempotents_conj hε u)
  have hLCC : ∀ k, IsLCC (f k) := fun k => isLCC_of_conj κ κ_injective (hεc k) u (hf k)
  obtain ⟨e, he, hef⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π
    (fun x hx => isNilpotent_of_mem_primeRadical ((hπ0 x).mp hx)) hfco
    (fun k => Ideal.Quotient.mk_surjective (f k))
  have hef' : ∀ k, π (e k) = f k := fun k => congrFun hef k
  -- hypotheses of `exists_leftAnnihilator_eq`
  obtain ⟨h, hh⟩ := FisherNil.isNilpotent_of_goldie hg P.asIdeal
    (fun x hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
  rw [Ideal.zero_eq_bot] at hh
  have : IsDedekindFiniteMonoid (R ⧸ P.asIdeal) := ⟨fun {a b} hab => κ_injective (by
    rw [map_mul, map_one]; exact mul_eq_one_symm (by rw [← map_mul, hab, map_one]))⟩
  have hsemi : ∀ a : R, (∀ r, a * r * a ∈ P) → a ∈ P := fun a ha => by
    rw [← hπ0]
    refine h11 (π a) fun r => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← hπ, ← map_mul, ← map_mul, hπ0]; exact ha r
  have hcanc : ∀ c : R, (∀ y, c * y ∈ P → y ∈ P) → ∀ z, c * z = 0 → z = 0 :=
    fun c hc z hcz => BezoutGoldieOre.eq_zero_of_mul_eq_zero hb hg P
      (fun x hx => isNilpotent_of_mem_primeRadical hx) hc hcz
  have hL : ∀ k, ∀ c y : R, e k * c * e k = c → c ∉ P → e k * y = y → c * y ∈ P → y ∈ P := by
    intro k c y hc hcP hy hcy
    rw [← hπ0] at hcP hcy ⊢
    rw [map_mul] at hcy
    refine hLCC k (π c) (π y) ?_ hcP ?_ hcy
    · rw [← hef', ← map_mul, ← map_mul, hc]
    · rw [← hef', ← map_mul, hy]
  obtain ⟨w, hw⟩ := exists_leftAnnihilator_eq hb P hh hsemi hcanc he hL
  exact GoldieQuotientHelpers.P_86_left_quotient_of_leftAnnihilator hg P hw

end BezoutGoldieQuotient

end DartLean
