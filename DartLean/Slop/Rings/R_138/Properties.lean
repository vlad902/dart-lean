module

public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.Rings.R_138.Zeta
public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.Rings.R_138.Nagata032E
public import DartLean.Slop.Excellence.NagataTheorem
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Rings.R_138.P_149
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly

@[expose] public section

/-! # `R_138`: ring-property facts

Proofs of `P_m` facts about `R_138` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u


/-! ### `RING_000138` is **not** analytically normal (`PROP_000119`, *lacks*)

DART records `RING_000138 × PROP_000119` as `has_on_left = false`, citing Nishimura's
Example 2.5.  The reason there is the structure theorem `Â ≅ K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)`: the
completion is not a domain, hence (being local) not normal.

The refutation below needs **only the relation**, not the isomorphism.  `Zeta.lean` produces
`ζ₁, ζ₂ ∈ Â` with

* `ζ₁ζ₂ = 0` (`zeta_138_mul_eq_zero`) — a convergence statement, `G_{k+1} = q_k^{k+1}α_k ∈ 𝔪^{k+1}`;
* `ζ₁, ζ₂ ≠ 0` (`zeta_138_ne_zero`) — each has a nonzero linear part, transported from
  `EmbeddingDim.lean`'s `linform_notMem_Msq_138`.

A normal *local* ring is a domain, so `Â` is not normal.  Note that this refutes the *weaker* of
the two readings of "analytically normal" recorded in `P_119/Def.lean` ("the completion is a
normal **ring**"), hence a fortiori the normal-domain reading `PROP_000127`. -/

/-! ### A local normal ring is an integrally closed domain -/

/-- **A local ring with nontrivial zero divisors is not normal.** -/
theorem not_isNormalRing_of_mul_eq_zero {A : Type u} [CommRing A] [IsLocalRing A] {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : ¬ IsNormalRing A := by
  intro hn
  have : IsDomain A := DartLean.IsNormalRing.isDomain_of_isLocalRing hn
  exact mul_ne_zero ha hb hab

/-! ### The cell -/

/-- **`RING_000138` lacks `PROP_000119`** ("analytically normal").  `P_119` is symmetric, so this
one statement covers the recorded side. -/
@[dart_ring_property]
theorem not_P_119_R_138 : ¬ P_119 R_138 := by
  rintro ⟨hcomm, hloc, hnorm⟩
  exact not_isNormalRing_of_mul_eq_zero (zeta_138_ne_zero 0) (zeta_138_ne_zero 1)
    zeta_138_mul_eq_zero hnorm

end

section

/-! ### `RING_000138 × PROP_000140`: `A = B_M` is a Nagata ring

DART records this cell **true**, citing Jun-ichi Nishimura, *A few examples of local rings, I*,
Kyoto J. Math. **52** (2012) 51–87, Example 2.5 (p. 64–65): *"Thus `A` is a normal **Nagata**
local domain, which is not analytically normal."*

`P_140 = P_139 ∧ P_64.left` (`DartLean/RingProperties/P_140/Def.lean`), i.e. **universally
Japanese `∧` Noetherian**.  The Noetherian conjunct is `R_138_isNoetherianRing`
(`Slop/Rings/R_138/Noetherian.lean`).  Nishimura's "Nagata" is the Stacks
[032E](https://stacks.math.columbia.edu/tag/032E) form — Noetherian, and `A/𝔭` is N-2 for every
prime `𝔭` — proved as `R_138_isNagata` (`Slop/Rings/R_138/Nagata032E.lean`).  Nagata's theorem
(Stacks [0334](https://stacks.math.columbia.edu/tag/0334), `P_139_of_isN2_quotient`,
`DartLean/Slop/Excellence/NagataTheorem.lean`) upgrades it to universally Japanese.
-/

/-- **`RING_000138 × PROP_000139`: `A = B_M` is universally Japanese**, by Nagata's theorem
(`P_139_of_isN2_quotient`) applied to `R_138_isNagata`. -/
@[dart_ring_property]
theorem P_139_R_138 : P_139 R_138 :=
  P_139_of_isN2_quotient R_138 R_138_isNagata.2

/-- **`RING_000138 × PROP_000140`: `A = B_M` is a Nagata ring.**  Noetherian
(`R_138_isNoetherianRing`, Nishimura Theorem 1.4) and universally Japanese (`P_139_R_138`). -/
@[dart_ring_property]
theorem P_140_R_138 : P_140 R_138 := by
  dsimp [P_140]
  exact ⟨CommMagma.to_isCommutative, P_139_R_138, R_138_isNoetherianRing⟩

end

section

/-! ### `RING_000138` is **not** an almost maximal ring (`PROP_000174`)

`A / z₁A` is countable, and `z̄₂ ^ (j+1) ∤ z̄₂ ^ j` there (otherwise `z₁ ∣ z₂ ^ j (1 - z₂ b)` and
`1 - z₂ b` is a unit of the local ring `A`, so `z₁ ∣ z₂ ^ j`, contradicting
`zA_zero_not_dvd_pow_138`).  `not_isLinearlyCompact_of_countable` finishes. -/

/-- The nonzero ideal `(z₁) ⊆ R_138`. -/
noncomputable def z1_138 : R_138 := zA_138 0

noncomputable def I_138 : Ideal R_138 := Ideal.span {z1_138}

theorem I_138_ne_bot : I_138 ≠ ⊥ :=
  fun h ↦ zA_138_zero_ne_zero (Ideal.span_singleton_eq_bot.mp h)

instance : Countable R_138 := by
  have := P_149_R_138
  exact this

instance : Countable (R_138 ⧸ I_138) :=
  Function.Surjective.countable (f := Ideal.Quotient.mk I_138) Ideal.Quotient.mk_surjective

/-- `z₂` as an element of `R_138`. -/
noncomputable def z2_138 : R_138 := zA_138 1

theorem zA_138_one_mem_maximalIdeal : z2_138 ∈ IsLocalRing.maximalIdeal R_138 := by
  rw [← M_138_map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨1, rfl⟩)

theorem R_138_pow_z2_not_dvd (j : ℕ) :
    ¬ (Ideal.Quotient.mk I_138 z2_138) ^ (j + 1) ∣
      (Ideal.Quotient.mk I_138 z2_138) ^ j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq] at hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
  have hu : IsUnit (1 - z2_138 * a) := by
    refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (z2_138 * a)).resolve_left ?_
    exact fun h => (IsLocalRing.mem_maximalIdeal _).mp
      (Ideal.mul_mem_right _ _ zA_138_one_mem_maximalIdeal) h
  obtain ⟨u, hu⟩ := hu
  refine (zA_zero_not_dvd_pow_138 j : ¬ z1_138 ∣ z2_138 ^ j) ⟨c * ((u⁻¹ : R_138ˣ) : R_138), ?_⟩
  have h1 : z2_138 ^ j * (u : R_138) = z1_138 * c := by
    rw [hu]; linear_combination hc
  change z2_138 ^ j = z1_138 * (c * ((u⁻¹ : R_138ˣ) : R_138))
  calc z2_138 ^ j
      = z2_138 ^ j * (u : R_138) * ((u⁻¹ : R_138ˣ) : R_138) := by simp
    _ = z1_138 * (c * ((u⁻¹ : R_138ˣ) : R_138)) := by rw [h1]; ring

/-- `R_138` is not an almost maximal ring (`PROP_000174`). -/
@[dart_ring_property]
theorem not_P_174_R_138 : ¬ P_174 R_138 := by
  rintro ⟨hcomm, hq⟩
  exact not_isLinearlyCompact_of_countable R_138_pow_z2_not_dvd
    ((p170_left_iff_isLinearlyCompact _).mp (hq I_138 I_138_ne_bot).2)

end

end DartLean
