module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Excellence.JTwoChainRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100730` — a J-2 valuation ring is Noetherian

**Proof** (shortened by the chain-ring J-2 lemmas of
`DartLean/Slop/Excellence/JTwoChainRing.lean`).  Let `R` be a nontrivial commutative ring whose ideals form a
chain (`P_173`, zero-divisors allowed) and which is J-2.  `R` is local, and its nilradical `N` is
prime (if `ab` is nilpotent and `a ∣ b`, then `b² ∣ ab`).
* `N = 0`: `R` is a valuation domain, J-2, hence a field or a DVR
  (`JTwoChain.isPrincipalIdealRing_of_isJ2`).
* `N = 𝔪`: the maximal ideal is nil, so it is principal (`JTwoChain.exists_maximalIdeal_eq_span_of_isJ2`);
  it is the only prime, and Cohen's theorem makes `R` Noetherian (an Artinian chain ring).
* `0 ≠ N ≠ 𝔪`: impossible, `JTwoChain.not_isJ2_of_chainRing` (the NN obstruction at `N`).

**Citation.**  None: a genuine search (Stacks' J-2 sections, Matsumura, DaRT's publications) found
no source for J-2 valuation rings with zero-divisors; the domain case is the classical fact that a
J-2 valuation domain has finite rank, the rest is this project's.

**Converse** (not part of the row, `variety: 0`): a Noetherian valuation ring is a local PIR,
hence J-2 by `T_100732`; DaRT cannot state "`valuation ⟹ (J-2 ⟺ Noetherian)`" as one
row. -/

namespace JTwoValuation

variable {R : Type u} [CommRing R] [PreValuationRing R]

/-- In a commutative ring whose principal ideals form a chain, the nilradical is prime. -/
theorem nilradical_isPrime [Nontrivial R] : (nilradical R).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).mpr fun h1 => ?_, fun {a b} hab => ?_⟩
  · obtain ⟨n, hn⟩ := (mem_nilradical).mp h1
    simp at hn
  rw [mem_nilradical] at hab ⊢
  rw [mem_nilradical]
  obtain ⟨n, hn⟩ := hab
  rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · right
    refine ⟨2 * n, ?_⟩
    have : (a * c) ^ (2 * n) = c ^ n * (a * (a * c)) ^ n := by ring
    rw [this, hn, mul_zero]
  · left
    refine ⟨2 * n, ?_⟩
    have : (b * c) ^ (2 * n) = c ^ n * (b * c * b) ^ n := by ring
    rw [this, hn, mul_zero]

/-- **Core of T_100730.**  A J-2 commutative ring whose ideals form a chain is Noetherian. -/
theorem isNoetherianRing_of_isJ2 (h : IsJ2 R) : IsNoetherianRing R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · infer_instance
  have htot : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := fun I J =>
    (PreValuationRing.iff_ideal_total.mp inferInstance).total I J
  have hN := nilradical_isPrime (R := R)
  have hnil : ∀ x ∈ nilradical R, IsNilpotent x := fun x hx => (mem_nilradical).mp hx
  by_cases hN0 : nilradical R = ⊥
  · -- `R` is a valuation domain
    have hbot : (⊥ : Ideal R).IsPrime := hN0 ▸ hN
    have : NoZeroDivisors R := ⟨fun {a b} hab => by
      have := hbot.mem_or_mem (show a * b ∈ (⊥ : Ideal R) by rw [hab]; exact Ideal.zero_mem _)
      simpa using this⟩
    have : IsDomain R := NoZeroDivisors.to_isDomain R
    have : ValuationRing R := {}
    have := JTwoChain.isPrincipalIdealRing_of_isJ2 h
    infer_instance
  by_cases hNm : nilradical R = IsLocalRing.maximalIdeal R
  · obtain ⟨γ, hγ⟩ := JTwoChain.exists_maximalIdeal_eq_span_of_isJ2 htot
      (fun x hx => hnil x (hNm ▸ hx)) h
    refine IsNoetherianRing.of_prime fun P hP => ?_
    have hle : nilradical R ≤ P := by
      rw [nilradical_eq_sInf]; exact sInf_le hP
    have hPm : P = IsLocalRing.maximalIdeal R :=
      le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) (hNm ▸ hle)
    exact ⟨{γ}, by rw [hPm, hγ, Finset.coe_singleton]⟩
  · exact absurd h (JTwoChain.not_isJ2_of_chainRing htot (nilradical R) hnil hN0 hNm)

end JTwoValuation

variable {R : Type u} [Ring R]

/-- **T_100730** (`T_100730/LOG.yaml`): *valuation ring ∧ J-2 ⟹ Noetherian (both sides).* -/
@[dart_ring_theorem]
theorem T_100730 : P_173 R ∧ P_134 R → P_64.left R ∧ P_64.right R := by
  rintro ⟨⟨hc, hval⟩, ⟨_, hJ2⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN : IsNoetherianRing R := JTwoValuation.isNoetherianRing_of_isJ2 hJ2
  exact ⟨hN, (RingProperty.left_iff_right_of_isMulCommutative hc).mp hN⟩

end DartLean
