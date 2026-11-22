module

public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.Rings.R_138.Noetherian
public import DartLean.Slop.Rings.R_138.P_118
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.RingProperties.P_134.Meta

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000138` is a Nagata ring in the sense of Stacks [032E]

Jun-ichi Nishimura, *A few examples of local rings, I*, Kyoto J. Math. **52** (2012) 51–87,
Example 2.5 (pp. 64–65): *"Thus `A` is a normal **Nagata** local domain, which is not analytically
normal."*  Nishimura's "Nagata" is the classical one — M. Nagata, *Local Rings*, Interscience
(1962), (33.10) and (36.5) — which is the Stacks project's Definition 10.162.1,
[032E](https://stacks.math.columbia.edu/tag/032E):

> a ring `A` is *Nagata* if `A` is Noetherian and `A/𝔭` is N-2 (Japanese) for every prime `𝔭`.

`R_138_isNagata` below is exactly that statement for `A = R_138 = B_M`.  The two
halves are Nishimura's own:

* **`𝔭 = 0`.**  `A` is a Noetherian (`R_138_isNoetherianRing`, Theorem 1.4) normal
  (`R_138_isIntegrallyClosed`, i.e. `P_118_R_138`) local domain whose fraction field has
  characteristic zero (everything is built over `K = Frac ℚ[{a_{ik}}] ⊇ ℚ`), so the separable
  trace-form argument applies: `isN2_of_charZero` (Stacks
  [032M](https://stacks.math.columbia.edu/tag/032M)).
* **`𝔭 ≠ 0`.**  This is Nishimura's (1.4.3), *"`A/𝔭` is essentially of finite type over `K` for
  every `𝔭 ∈ Spec(A) ∖ {(0)}`"*.  Concretely, `𝔭` contains one of Heitmann's `p_ℓ`
  (`exists_p_mem_of_prime_138`) and `R = S_N ↠ A/p_ℓA` (`quotient_RtoA_surjective_138`), while
  `R` is itself a quotient of the localization `K[z₁,z₂,z₃]_W` (`liftCC_138_surjective`).  So
  `A/𝔭` is a finite-type algebra over a localization of a finite-type `K`-algebra, which is a
  G-ring (`isGrothendieckRing_of_finiteType_field`, Stacks 07PV) and J-2
  (`isJ2_of_finiteType_field`, Stacks 07QU); Stacks
  [07QV](https://stacks.math.columbia.edu/tag/07QV) then makes `A/𝔭` Japanese.

This is weaker than the DART cell `R_138 × PROP_000140`, which asks for `P_139` — *universally*
Japanese.  Nagata's theorem (`P_139_of_isN2_quotient`, Stacks
[0334](https://stacks.math.columbia.edu/tag/0334)) closes the gap in `Slop/Rings/R_138/Properties.lean`.
The shortcut Stacks 07QV is unavailable for `A` itself **by construction**: `A` is not a G-ring —
that is the whole point of Nishimura's example.  It is available for every `A/𝔭` with `𝔭 ≠ 0`
precisely because those quotients are essentially of finite type over a field, which `A` is not.
-/

/-! ### `A` has characteristic zero -/

/-- `B ⊆ Q(R) = Frac ℚ[{a_{ik}}, z]` has characteristic zero. -/
instance Bsub_138_charZero : CharZero Bsub_138 where
  cast_injective m n h := by
    have h' : ((m : ℕ) : L_138) = ((n : ℕ) : L_138) := by
      have hc := congrArg (Subtype.val (p := fun y : L_138 => y ∈ Bsub_138)) h
      rwa [Subring.coe_natCast, Subring.coe_natCast] at hc
    exact Nat.cast_injective h'

/-- **`A = B_M` has characteristic zero**: it is a localization of `B ⊆ Frac S` at a submonoid of
nonzerodivisors, and `S = ℚ[{a_{ik}}, z₁, z₂, z₃]` is a `ℚ`-algebra. -/
instance R_138_charZero : CharZero R_138 :=
  charZero_of_injective_algebraMap (R := Bsub_138) (A := R_138)
    (IsLocalization.injective R_138 M_138.primeCompl_le_nonZeroDivisors)

/-! ### `𝔭 = 0`: `A` itself is N-2 -/

/-- **`A = B_M` is N-2**: a normal (`R_138_isIntegrallyClosed`) Noetherian
(`R_138_isNoetherianRing`) local domain of characteristic zero, so Stacks
[032M](https://stacks.math.columbia.edu/tag/032M) applies. -/
theorem isN2_R_138 : IsN2 R_138 := isN2_of_charZero R_138

/-! ### `𝔭 ≠ 0`: `A/𝔭` is essentially of finite type over `K` (Nishimura (1.4.3)) -/

/-- **`R ↠ A/𝔭` for every nonzero prime `𝔭`** — Nishimura's (1.4.3).  `𝔭` contains some `p_ℓ`
(`exists_p_mem_of_prime_138`), hence `p_ℓA ⊆ 𝔭`, and `R ↠ A/p_ℓA`
(`quotient_RtoA_surjective_138`). -/
theorem quotient_prime_RtoA_surjective_138 {p : Ideal R_138} (hp : p.IsPrime) (hne : p ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk p).comp RtoA_138) := by
  obtain ⟨l, hl⟩ := exists_p_mem_of_prime_138 hp hne
  have hle : IA_138 l ≤ p :=
    Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (by rintro _ rfl; exact hl))
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr⟩ := quotient_RtoA_surjective_138 l (Ideal.Quotient.mk (IA_138 l) x)
  refine ⟨r, ?_⟩
  exact Ideal.Quotient.eq.2 (hle (Ideal.Quotient.eq.1 hr))

/-- **`K[z₁,z₂,z₃]_W ↠ A/𝔭` for every nonzero prime `𝔭`**: compose `R ↠ A/𝔭`
(`quotient_prime_RtoA_surjective_138`) with `K[z]_W ↠ R` (`liftCC_138_surjective`). -/
theorem quotient_prime_CC_surjective_138 {p : Ideal R_138} (hp : p.IsPrime) (hne : p ≠ ⊥) :
    Function.Surjective (((Ideal.Quotient.mk p).comp RtoA_138).comp liftCC_138) :=
  (quotient_prime_RtoA_surjective_138 hp hne).comp liftCC_138_surjective

/-- `K[z₁,z₂,z₃]_W` is a G-ring: a localization of the finite-type `K`-algebra `K[z₁,z₂,z₃]`
(Stacks 07PV + Stacks 07PW/`IsGrothendieckRing.of_isLocalization`). -/
theorem CC_138_isGrothendieckRing : IsGrothendieckRing CC_138 :=
  (isGrothendieckRing_of_finiteType_field (K := K_138) C0_138
    inferInstance).of_isLocalization WC_138 CC_138

/-- `K[z₁,z₂,z₃]_W` is J-2: a localization of the finite-type `K`-algebra `K[z₁,z₂,z₃]`
(Stacks 07QU + `IsJ2.of_isLocalization`). -/
theorem CC_138_isJ2 : IsJ2 CC_138 :=
  (isJ2_of_finiteType_field (K := K_138) C0_138 inferInstance).of_isLocalization WC_138 CC_138

/-- **`A/𝔭` is a G-ring and J-2 for every nonzero prime `𝔭`** — Nishimura's (1.4.3) in the form
that Stacks [07QV](https://stacks.math.columbia.edu/tag/07QV) consumes.  `A/𝔭` is a finite-type
algebra over `CC_138 = K[z₁,z₂,z₃]_W` (`quotient_prime_CC_surjective_138`), which is itself a
G-ring (`CC_138_isGrothendieckRing`) and J-2 (`CC_138_isJ2`); both conditions ascend along a
finite-type ring map (Stacks 07PV, 07QU).

`A` itself is **neither** — that is exactly Nishimura's point — so the hypothesis `𝔭 ≠ 0` is
essential, not an artefact. -/
theorem isGrothendieckRing_isJ2_quotient_of_prime_ne_bot_138 {p : Ideal R_138} (hp : p.IsPrime)
    (hne : p ≠ ⊥) : IsGrothendieckRing (R_138 ⧸ p) ∧ IsJ2 (R_138 ⧸ p) := by
  let g : CC_138 →+* R_138 ⧸ p := ((Ideal.Quotient.mk p).comp RtoA_138).comp liftCC_138
  have hgsurj : Function.Surjective g := quotient_prime_CC_surjective_138 hp hne
  let _ : Algebra CC_138 (R_138 ⧸ p) := g.toAlgebra
  have hft : Algebra.FiniteType CC_138 (R_138 ⧸ p) :=
    Algebra.FiniteType.of_surjective (R := CC_138) (A := CC_138) (B := R_138 ⧸ p)
      (Algebra.ofId CC_138 (R_138 ⧸ p)) fun x => hgsurj x
  exact ⟨CC_138_isGrothendieckRing.of_finiteType hft, CC_138_isJ2.of_finiteType hft⟩

/-- **`A/𝔭` is N-2 for every nonzero prime `𝔭`** — Nishimura's (1.4.3).  `A/𝔭` is a G-ring and
J-2 (`isGrothendieckRing_isJ2_quotient_of_prime_ne_bot_138`), so Stacks
[07QV](https://stacks.math.columbia.edu/tag/07QV) applies. -/
theorem isN2_quotient_of_prime_ne_bot_138 {p : Ideal R_138} (hp : p.IsPrime) (hne : p ≠ ⊥) :
    IsN2 (R_138 ⧸ p) := by
  have := hp
  obtain ⟨hG, hJ⟩ := isGrothendieckRing_isJ2_quotient_of_prime_ne_bot_138 hp hne
  exact IsN2.of_isJapanese (C := R_138 ⧸ p)
    (universallyJapanese_of_isGrothendieckRing_of_isJ2 hG hJ (R_138 ⧸ p) inferInstance
      inferInstance)

/-! ### The two halves assembled -/

/-- **`RING_000138` is a Nagata ring in the sense of Stacks
[032E](https://stacks.math.columbia.edu/tag/032E)**: `A = B_M` is Noetherian, and `A/𝔭` is N-2
for every prime `𝔭`.

This is what Nishimura asserts in Example 2.5 (*"`A` is a normal Nagata local domain"*), via his
(1.4.3) together with Nagata, *Local Rings*, (33.10) and (36.5).  It is **weaker** than DART's
`PROP_000140` as formalized here (`P_140 = P_139 ∧ P_64.left`, with `P_139` = *universally*
Japanese); Nagata's theorem (`P_139_of_isN2_quotient`, Stacks 0334) bridges the two in
`Slop/Rings/R_138/Properties.lean`.

(No `@[stacks]` attribute: 032E is a *definition* tag, not a result tag.) -/
theorem R_138_isNagata :
    IsNoetherianRing R_138 ∧ ∀ (p : Ideal R_138), p.IsPrime → IsN2 (R_138 ⧸ p) := by
  refine ⟨R_138_isNoetherianRing, fun p hp => ?_⟩
  by_cases hne : p = ⊥
  · subst hne
    have : (⊥ : Ideal R_138).IsPrime := hp
    exact IsN2.of_ringEquiv (RingEquiv.quotientBot R_138).symm isN2_R_138
  · exact isN2_quotient_of_prime_ne_bot_138 hp hne

end DartLean
