module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Modules.Coherent

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A product of elements drawn from an ideal `I` lies in the corresponding power of `I`.

Stated for a `CommRing` because `Ideal R` is only a `Monoid` (so `I ^ n` only has the expected
lemmas) in the commutative case. -/
theorem T_335.listProd_mem_pow {R : Type u} [CommRing R] (I : Ideal R) :
    ∀ l : List R, (∀ x ∈ l, x ∈ I) → l.prod ∈ I ^ l.length
  | [], _ => by
    rw [List.prod_nil, List.length_nil, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | a :: t, h => by
    have ha : a ∈ I := h a (by simp)
    have ht : t.prod ∈ I ^ t.length :=
      T_335.listProd_mem_pow I t fun x hx => h x (by simp [hx])
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul ha ht

/-- Forward direction of `T_335`: a commutative left-Artinian ring is left coherent and
left perfect. -/
theorem T_335_forward (hart : IsArtinianRing R) (hcomm : IsMulCommutative R) :
    P_87.left R ∧ P_82.left R := by
  dsimp [P_87, P_82, RingProperty.left]
  let : CommRing R := IsMulCommutative.instCommRing
  have : IsArtinianRing R := hart
  refine ⟨?_, ?_, ?_⟩
  · -- Coherent: over a Noetherian ring every f.g. module is finitely presented.
    intro I hI
    have : Module.Finite R I := ⟨(Submodule.fg_top I).mpr hI⟩
    exact Module.finitePresentation_of_finite R I
  · -- Semilocal: a quotient of an Artinian ring is Artinian.
    infer_instance
  · -- T-nilpotent radical: in fact `J(R)` is nilpotent, which is much stronger.
    intro f hf
    obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson (R := R)
    refine ⟨m, ?_⟩
    have hmem := T_335.listProd_mem_pow (Ring.jacobson R)
      (List.ofFn fun i : Fin (m + 1) => f i) (by
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hf i)
    have hlen : (List.ofFn fun i : Fin (m + 1) => f i).length = m + 1 := by simp
    rw [hlen, pow_succ, hm] at hmem
    simpa using hmem

/-- DART `LOG_000335`: *"ring is Artinian on the left and right AND ring is commutative `<==>`
ring is coherent on the right AND ring is commutative AND ring is perfect on the left and
right."*

**Handedness.** `PROP_000063` (Artinian) has side code `1` ⇒ `P_63.left R ∧ P_63.right R`;
`PROP_000082` (perfect) has side code `1` ⇒ `P_82.left R ∧ P_82.right R`; `PROP_000087`
(coherent) has side code `3` ("on the right") ⇒ `P_87.left R` under this repo's left-handed
mirroring. `PROP_000001` (commutative) is a `SymmetricRingProperty` with side `0`. All the
sidedness is in fact vacuous here: commutativity is asserted on *both* sides of the `↔`, and
`RingProperty.left_iff_right_of_isMulCommutative` collapses `.left` and `.right` for a
commutative ring.

**Forward direction (proved).** A commutative Artinian ring is Noetherian (Hopkins–Levitzki,
Mathlib's `instIsNoetherianRingOfIsArtinianRing`), so every ideal is finitely generated and
hence finitely presented (`Module.finitePresentation_of_finite`) — that is coherence. It is
perfect because `R ⧸ J(R)` is again Artinian, and `J(R)` is *nilpotent*
(`IsArtinianRing.isNilpotent_jacobson`), which is far stronger than the T-nilpotence `P_82`
requires: a product of `m + 1` elements of `J` lies in `J ^ (m + 1) = ⊥`.

**Converse direction (proved).** "Commutative + coherent + perfect ⟹ Artinian" is
`isArtinianRing_of_coherent_of_perfect` in `DartLean/Slop/Modules/Coherent.lean`. Sketch: `J(R)` is
T-nilpotent hence nil, so every prime of `R` is a prime of the Artinian ring `R ⧸ J(R)` and is
therefore maximal — `R` has Krull dimension `0`. For a maximal ideal `m`, Bass's DCC on principal
ideals (`IsLeftPerfectRing.isDCCPrincipalRight`) produces a minimal principal ideal `cR ⊄ m` and
then a minimal nonzero `bR ⊆ cR`; minimality forces `m * b = 0`, so `m = ann(b)`, and coherence
makes `ann(b)` finitely generated (`bR ≅ R ⧸ ann(b)` is finitely presented). Cohen's theorem
(`IsNoetherianRing.of_prime`) then gives `IsNoetherianRing R`, and Noetherian + dimension `0` is
Artinian.

**Coherence is genuinely needed** (so DART's hypothesis is not redundant):
`R = k[x₀, x₁, …] ⧸ (x₀, x₁, …)²` is commutative, local with `J(R)² = 0` (hence perfect) and
`R ⧸ J(R) = k`, but is not Artinian; it fails coherence exactly because `ann(x₀) = J(R)` is not
finitely generated. What the proof actually uses is only that half of coherence — annihilators of
*single elements* are finitely generated — see `isArtinianRing_of_fg_annihilator_of_perfect`. -/
@[dart_ring_theorem]
theorem T_335 : (P_63.left R ∧ P_63.right R) ∧ P_1 R ↔
    P_87.left R ∧ P_1 R ∧ (P_82.left R ∧ P_82.right R) := by
  constructor
  · rintro ⟨⟨hart, -⟩, hcomm⟩
    obtain ⟨h87, h82⟩ := T_335_forward hart hcomm
    exact ⟨h87, hcomm, h82, RingProperty.right_of_isMulCommutative hcomm h82⟩
  · rintro ⟨h87, hcomm, h82, -⟩
    have hart : P_63.left R := by
      dsimp [P_63, RingProperty.left]
      dsimp [P_87, P_82, P_1, RingProperty.left] at h87 hcomm h82
      let : CommRing R := IsMulCommutative.instCommRing
      exact isArtinianRing_of_coherent_of_perfect h87 h82.1 (isLeftTNilpotent_iff_old.mpr h82.2)
    exact ⟨⟨hart, RingProperty.right_of_isMulCommutative hcomm hart⟩, hcomm⟩

end DartLean
