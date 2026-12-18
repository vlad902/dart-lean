module

public import DartLean.Slop.ChainConditions.SemilocalBezoutACCPSemiNoetherian
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingTheorems.T_101374

@[expose] public section

universe u

namespace DartLean

/-! # `T_102233` — semilocal ∧ nil radical ∧ ACC annihilator (L) ⟹ right semi-Noetherian

Let `J = J(R)`, `R ⧸ J` semisimple, `J` nil, and `R` with ACC on left annihilators (equivalently
DCC on right annihilators).

1. *`J` is locally nilpotent.*  `J` lies in the prime radical (Herstein–Small, *Nil rings
   satisfying certain chain conditions*, Canad. J. Math. 16 (1964) 771–776, Lemma 1;
   `SemilocalNilAccSocle.mem_primeRadical_of_nil`), so every finite subset of `J` has a vanishing
   power (`MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical`).
2. *No nonzero right ideal `N` has `N = N J`* (`eq_bot_of_le_jacobson_smul`).  Choose a finite
   `F ⊆ N` with `r(F) = r(N)`.  Each `f ∈ F` is a finite sum `∑ gₜ aₜ` with `gₜ ∈ N`, `aₜ ∈ J`;
   collect the `aₜ` into a finite `A ⊆ J`.  If `a x ∈ r(F) = r(N)` for all `a ∈ A`, then
   `f x = ∑ gₜ (aₜ x) = 0`, so `x ∈ r(F)`.  If `N ≠ 0` then `1 ∉ r(F)`, and iterating gives, for
   every `k`, a product of `k` elements of `A` outside `r(F)`, hence nonzero, contradicting 1.
3. Over a semilocal ring a right ideal `N ≠ N J` has a maximal submodule
   (`SerialRightACCP.exists_maximal_of_not_le_jacobson_smul`).

No published source is known; the proof is this project's own.  `ℤ ⋉ ℚ` shows
semilocal cannot be dropped, and a local domain that is not right semi-Noetherian (e.g. a
valuation domain with idempotent maximal ideal) shows nil cannot be dropped. -/

namespace SemilocalNilAccSemiNoetherian

open MulOpposite Pointwise

variable {R : Type u} [Ring R]

/-- With ACC on left annihilators and nil Jacobson radical, a right ideal `N` (a left ideal of
`Rᵐᵒᵖ`) with `N = N J` is zero. -/
theorem eq_bot_of_le_jacobson_smul (h89 : P_89.left R) (h22 : P_22 R) (N : Ideal Rᵐᵒᵖ)
    (h : N ≤ Ring.jacobson Rᵐᵒᵖ • N) : N = ⊥ := by
  classical
  set S : Set R := {a | op a ∈ N} with hSdef
  obtain ⟨F, hFS, hF⟩ := exists_finset_rightAnnihilator_eq h89 S
  -- Every `y ∈ J • N` is controlled by finitely many elements of `J`.
  have key : ∀ y ∈ Ring.jacobson Rᵐᵒᵖ • N, ∃ A : Finset R, (A : Set R) ⊆ Ring.jacobson R ∧
      ∀ x : R, (∀ a ∈ A, a * x ∈ rightAnnihilator (F : Set R)) → y.unop * x = 0 := by
    intro y hy
    refine Submodule.smul_induction_on hy (fun m hm n hn => ?_) (fun y z hy hz => ?_)
    · refine ⟨{m.unop}, ?_, fun x hx => ?_⟩
      · simpa using TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hm
      · have hmx := hx m.unop (Finset.mem_singleton_self _)
        rw [hF, mem_rightAnnihilator] at hmx
        have := hmx n.unop (by simpa [hSdef] using hn)
        simpa [smul_eq_mul, mul_assoc] using this
    · obtain ⟨A₁, hA₁, h₁⟩ := hy
      obtain ⟨A₂, hA₂, h₂⟩ := hz
      refine ⟨A₁ ∪ A₂, by simpa using And.intro hA₁ hA₂, fun x hx => ?_⟩
      rw [unop_add, add_mul, h₁ x fun a ha => hx a (Finset.mem_union_left _ ha),
        h₂ x fun a ha => hx a (Finset.mem_union_right _ ha), add_zero]
  have key' : ∀ f ∈ F, ∃ A : Finset R, (A : Set R) ⊆ Ring.jacobson R ∧
      ∀ x : R, (∀ a ∈ A, a * x ∈ rightAnnihilator (F : Set R)) → f * x = 0 := fun f hf =>
    key (op f) (h (hFS hf))
  choose! A hAJ hA using key'
  set B : Finset R := F.biUnion A with hB
  have hBJ : (B : Set R) ⊆ Ring.jacobson R := by
    intro b hb
    obtain ⟨f, hf, hbf⟩ := Finset.mem_biUnion.mp hb
    exact hAJ f hf hbf
  have hstep : ∀ x : R, x ∉ rightAnnihilator (F : Set R) →
      ∃ b ∈ B, b * x ∉ rightAnnihilator (F : Set R) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    refine hx (mem_rightAnnihilator.mpr fun f hf => hA f hf x fun a ha => ?_)
    exact hcon a (Finset.mem_biUnion.mpr ⟨f, hf, ha⟩)
  have hrad : ∀ x ∈ (Ring.jacobson R : Set R), x ∈ primeRadical R :=
    SemilocalNilAccSocle.mem_primeRadical_of_nil h89
      (fun a ha y => (Ring.jacobson R).mul_mem_right y ha) h22
  obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical
    (S := (B : Set R)) B.finite_toSet fun x hx => hrad x (hBJ hx)
  rw [Submodule.eq_bot_iff]
  intro z hz
  by_contra hz0
  have h1 : (1 : R) ∉ rightAnnihilator (F : Set R) := by
    intro h1
    rw [hF, mem_rightAnnihilator] at h1
    have := h1 z.unop (by simpa [hSdef] using hz)
    exact hz0 (by simpa using congrArg op this)
  have hchain : ∀ k : ℕ, ∃ w ∈ (B : Set R) ^ k, w ∉ rightAnnihilator (F : Set R) := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp, h1⟩
    | succ k ih =>
      obtain ⟨w, hw, hwF⟩ := ih
      obtain ⟨b, hb, hbw⟩ := hstep w hwF
      exact ⟨b * w, by rw [pow_succ']; exact Set.mul_mem_mul hb hw, hbw⟩
  obtain ⟨w, hw, hwF⟩ := hchain q
  exact hwF (by rw [hq w hw]; exact Submodule.zero_mem _)

end SemilocalNilAccSemiNoetherian

/-- **T_102233**: a semilocal (`PROP_000024`) ring with nil Jacobson radical (`PROP_000022`) and ACC
on left annihilators (`PROP_000089` on the left) is right semi-Noetherian (`PROP_000176` on the
right): every nonzero right ideal has a maximal submodule. -/
@[dart_ring_theorem]
theorem T_102233 {R : Type u} [Ring R] : P_89.left R ∧ P_24 R ∧ P_22 R → P_176.right R := by
  rintro ⟨h89, h24, h22⟩
  have h24' : P_24 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_24).mp h24
  have : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := h24'
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr this
  intro N hN
  by_cases h : N ≤ Ring.jacobson Rᵐᵒᵖ • N
  · exact absurd (SemilocalNilAccSemiNoetherian.eq_bot_of_le_jacobson_smul h89 h22 N h) hN
  · exact SerialRightACCP.exists_maximal_of_not_le_jacobson_smul N h

end DartLean
