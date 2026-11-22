module

public import DartLean.Slop.Rings.R_179.Def
public import DartLean.Slop.Products.PiSocleEssential
public import DartLean.Slop.Rings.R_179.Catenary
public import DartLean.Slop.Products.UltraproductPIDUniversallyJapanese
public import DartLean.Slop.Rings.R_179.RegularLocus
public import DartLean.Slop.RingProperties.P_176.Meta
public import DartLean.Slop.RingTheorems.T_562
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.Injectivity.ZModSelfInjective
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Divisibility.BezoutCoherent

@[expose] public section

/-! # `R_179`: ring-property facts

Proofs of `P_m` facts about `R_179` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_179 : P_1 R_179 := by
  dsimp [P_1, R_179]
  infer_instance

end

section

namespace R_179

-- Every `ZMod n` is a principal ideal ring: it's the surjective image of `ℤ` (a PIR) under the
-- canonical cast, and `ZMod.ringHom_surjective` says *any* ring hom into `ZMod n` is surjective.
instance instPIRZMod (n : ℕ) : IsPrincipalIdealRing (ZMod n) :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) (ZMod.ringHom_surjective _)

end R_179

/-- `R_179` is Bézout: by `IsBezout.iff_span_pair_isPrincipal` it suffices to principal-ize every
pairwise ideal `span {x, y}`. Coordinatewise, `ZMod (2^(i+1))` is a PIR, so `span {x i, y i}`
already has a generator `d i`; choosing witnessing Bézout coefficients/quotients pointwise
(via choice) and assembling them into sequences shows `span {x, y} = span {fun i => d i}`
globally too. -/
theorem R_179_isBezout : IsBezout R_179 := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  classical
  have hgen : ∀ i, ∃ d : ZMod (2 ^ (i + 1)),
      Ideal.span ({x i, y i} : Set (ZMod (2 ^ (i + 1)))) = Ideal.span {d} := by
    intro i
    obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal
      (Ideal.span ({x i, y i} : Set (ZMod (2 ^ (i + 1)))))
    exact ⟨d, hd⟩
  choose d hd using hgen
  have hd_mem : ∀ i, d i ∈ Ideal.span ({x i, y i} : Set (ZMod (2 ^ (i + 1)))) := by
    intro i; rw [hd i]; exact Ideal.subset_span (by simp)
  have hx_mem : ∀ i, x i ∈ Ideal.span ({d i} : Set (ZMod (2 ^ (i + 1)))) := by
    intro i; rw [← hd i]; exact Ideal.subset_span (by simp)
  have hy_mem : ∀ i, y i ∈ Ideal.span ({d i} : Set (ZMod (2 ^ (i + 1)))) := by
    intro i; rw [← hd i]; exact Ideal.subset_span (by simp)
  simp only [Ideal.mem_span_pair] at hd_mem
  simp only [Ideal.mem_span_singleton] at hx_mem hy_mem
  choose p q hpq using hd_mem
  choose a ha using hx_mem
  choose b hb using hy_mem
  refine ⟨⟨(fun i => d i), ?_⟩⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · simp only [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨a, funext fun i => ha i⟩
    · simp only [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨b, funext fun i => hb i⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    exact ⟨p, q, funext fun i => hpq i⟩

/-- `PROP_000067` (Bézout) holds for `RING_000179` on the left. -/
@[dart_ring_property]
theorem P_67_left_R_179 : P_67.left R_179 := by
  dsimp [P_67, RingProperty.left]
  exact R_179_isBezout

/-- `PROP_000067` (Bézout) holds for `RING_000179` on the right. -/
@[dart_ring_property]
theorem P_67_right_R_179 : P_67.right R_179 :=
  P_67.well_defined (RingEquiv.toOpposite R_179) P_67_left_R_179

end

section

/-- `PROP_000080` (self-injective) holds for `RING_000179 = ∏_{i} ℤ/(2^i)`.

DART's reason: "self-injectivity is stable under products", i.e. `MP_6_P_80` (`injective_pi`,
no finiteness on the index needed).  Each factor `ℤ/(2^i)` is self-injective, proved from Baer's criterion in
`DartLean/Slop/Injectivity/ZModSelfInjective.lean`. -/
@[dart_ring_property]
theorem P_80_left_R_179 : P_80.left R_179 := by
  have : ∀ i : ℕ, NeZero (2 ^ (i + 1)) := fun i => ⟨by positivity⟩
  exact MP_6_P_80 (fun i : ℕ => ZMod (2 ^ (i + 1))) fun i => zmod_injective _

end

section

/-- DART records `RING_000179 × PROP_000087` as **has, on the left**.  `∏ᵢ ℤ/(2ⁱ)` is a product
of principal ideal rings, so it is Bézout (`isBezout_pi_of_forall`) and every element annihilator
is principal (`leftAnnihilator_pi_eq_span`); a Bézout ring with finitely generated annihilators
is coherent (`coherent_of_isBezout_of_fg_annihilator`). -/
@[dart_ring_property]
theorem P_87_left_R_179 : P_87.left R_179 := by
  dsimp [P_87, RingProperty.left, R_179]
  exact coherent_pi_of_isPrincipalIdealRing (A := fun i : ℕ => ZMod (2 ^ (i + 1)))

end

section

/-- **`PROP_000101` ("essential socle") for `RING_000179`, `∏_{i=1}^∞ ℤ/(2ⁱ)`.**  DART records
`true` on the left (with no reason text).

Each factor `ℤ/(2ⁱ)` is a finite, hence Artinian, ring, so its socle (`= (2^{i-1})`) is essential;
essentiality then transfers to the product one coordinate at a time
(`PiSocle.isEssential_socle_pi`).  DART records only the left value; `R_179` is commutative. -/
@[dart_ring_property]
theorem P_101_left_R_179 : P_101.left R_179 :=
  PiSocle.isEssential_socle_pi (R := fun i : ℕ => ZMod (2 ^ (i + 1)))
    fun i => isEssential_socle_of_isArtinianRing (ZMod (2 ^ (i + 1)))

end

section

/-- **`RING_000179 = ∏ ℤ/2ⁿ` is not catenary** (`PROP_000131`): for a nonprincipal ultrafilter
`U`, the primes `P U ⌊√i⌋ < P U ⌊√⌊√i⌋⌋` admit no saturated chain, since no prime strictly below
the upper one is covered by it (`R_179.not_isCatenaryOrder`). -/
@[dart_ring_property]
theorem not_P_131_R_179 : ¬ P_131 R_179 := by
  rintro ⟨_, hcat⟩
  exact R_179.not_isCatenaryOrder hcat

end

section

/-- **`RING_000179 = ∏ ℤ/2ⁱ⁺¹` is universally Japanese** (`PROP_000139`): it is a homomorphic image
of `∏_ℕ ℤ_2` (coordinatewise reduction `ℤ_2 ↠ ℤ/2ⁱ⁺¹`), which is universally Japanese as a
product of characteristic-zero PIDs (`UltraN2.P_139_pi`), and `P_139` passes to quotients. -/
@[dart_ring_property]
theorem P_139_R_179 : P_139 R_179 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine P_139_of_surjective (RingHom.pi fun i : ℕ => (PadicInt.toZModPow (p := 2) (i + 1)).comp
    (Pi.evalRingHom (fun _ : ℕ => PadicInt 2) i)) (fun y => ?_)
    (UltraN2.P_139_pi (fun _ : ℕ => PadicInt 2))
  refine ⟨fun i => (((y i).cast : ℤ) : PadicInt 2), funext fun i => ?_⟩
  change PadicInt.toZModPow (i + 1) (((y i).cast : ℤ) : PadicInt 2) = y i
  rw [map_intCast, ZMod.intCast_zmod_cast]

end

section

/-- **`RING_000179 = ∏ ℤ/2ⁿ` is J-1** (`PROP_000141`): its regular locus is the basic open set
`D(e₀)` of the `ℤ/2`-coordinate idempotent (`R_179.regularLocus_eq`). -/
@[dart_ring_property]
theorem P_141_R_179 : P_141 R_179 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change IsOpen (regularLocus R_179)
  rw [R_179.regularLocus_eq]
  exact PrimeSpectrum.isOpen_basicOpen

end

section

/-- `RING_000179` is J-0: the regular locus contains the nonempty open set `D(e₀)`, `e₀` the
idempotent of the `ℤ/2` coordinate (`R_179.isJ0`). -/
@[dart_ring_property]
theorem P_142_R_179 : P_142 R_179 := R_179.isJ0

end

section

/-- `RING_000179` (`∏ᵢ ℤ/(2^i)`) is **semi-Noetherian** (`PROP_000176`): a product of Noetherian
(finite) rings (`MP_6_P_176`, `T_562`). -/
@[dart_ring_property]
theorem P_176_left_R_179 : P_176.left R_179 :=
  MP_6_P_176 (fun i : ℕ => ZMod (2 ^ (i + 1)))
    (fun _ => T_562 (inferInstance : IsNoetherianRing (ZMod (2 ^ (_ + 1)))))

end

end DartLean
