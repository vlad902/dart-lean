module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_99.Meta

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_101` (essential socle)

DART records `PROP_000101` as having `METAPROP_000006` (arbitrary products). We prove the
stronger, direct fact (`MP_6`), and get the finite-product case `MP_5` for free via the generic
`MP_5_of_MP_6` bridge.

## The key construction

The single-coordinate-embedding ideal `PiSocle.singleI` and its Galois-connected right adjoint
`PiIdeal.proj` (`DartLean/Slop/Products/PiSocle.lean`, resting on `DartLean/Slop/Products/PiIdealLattice.lean`) —
shared infrastructure, also used by `PROP_000100`, which independently needs the same "simple
submodule of one factor embeds as a simple submodule of the product" fact.

The essentiality argument is genuinely elementwise (works for *any* index set, no finiteness):
given a nonzero left ideal `K` of `∀ j, R j`, pick `k ∈ K` nonzero, a coordinate `i₀` with
`k i₀ ≠ 0`, and use essentiality of `socle (R i₀)` in `R i₀` to find `r` with
`r * k i₀ ≠ 0 ∈ socle (R i₀)`. Left-multiplying `k` by `Pi.single i₀ r` lands a nonzero element of
`PiSocle.singleI i₀ (socle (R i₀))` inside `K`.

To connect this to `socle (∀ j, R j)` itself we need
`PiSocle.singleI i (socle (R i)) ≤ socle (∀ j, R j)` for each `i` — this is
`PiSocle.singleI_socle_le`, where the Galois connection is used: `singleI i` is a left adjoint
(`PiSocle.gc_singleI_proj`), so it turns `socle (R i) = sSup {atoms}` into a supremum of atoms of
`Ideal (∀ j, R j)` (`PiSocle.isAtom_singleI`).

Note this does **not** show `socle (∀ j, R j)` equals the literal product `∀ i, socle (R i)` (that
fails for infinite products — e.g. an infinite product of fields is not semisimple, so its socle is
a proper *direct sum*, not the full product of the per-factor socles, which are the factors
themselves). Essentiality only needs the smaller `⨆ i, PiSocle.singleI i (socle (R i))`, which is
enough. -/

/-- **Arbitrary products.** For any index type `ι` (no finiteness needed), if every factor `R i`
has essential socle, so does `∀ i, R i`. See the module docstring for the argument. -/
@[dart_metaproperty]
theorem MP_6_P_101 : MP_6 P_101 := by
  classical
  dsimp [MP_6, P_101, RingProperty.left]
  intro ι _ R _ hR
  set N : Ideal (∀ i, R i) := ⨆ i, PiSocle.singleI (R := R) i (Ring.socle (R i)) with hN
  have hNle : N ≤ Ring.socle (∀ i, R i) := by
    rw [hN]
    exact iSup_le fun i => PiSocle.singleI_socle_le i
  have hEss : IsEssential N := by
    intro K hK
    obtain ⟨k, hkK, hk0⟩ := (Submodule.ne_bot_iff K).mp hK
    have hex : ∃ i, k i ≠ 0 := by
      by_contra h
      push Not at h
      exact hk0 (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hspan_ne : Ideal.span ({k i0} : Set (R i0)) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hi0
    obtain ⟨y, ⟨hy_soc, hy_span⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hR i0 _ hspan_ne)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy_span
    set e : ∀ i, R i := Pi.single i0 r with he
    have hcoord : (e * k) i0 = r * k i0 := by
      change e i0 * k i0 = r * k i0
      rw [he, Pi.single_eq_same]
    have hekmem : e * k ∈ PiSocle.singleI (R := R) i0 (Ring.socle (R i0)) := by
      rw [PiSocle.mem_singleI]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hcoord, hr]; exact hy_soc
      · change e j * k j = 0
        rw [he, Pi.single_eq_of_ne hj, zero_mul]
    have hekN : e * k ∈ N := by
      rw [hN]; exact Submodule.mem_iSup_of_mem i0 hekmem
    have hekK : e * k ∈ K := K.smul_mem e hkK
    have hek0 : e * k ≠ 0 := by
      intro h0
      apply hy0
      rw [← hr]
      have : (e * k) i0 = 0 := by rw [h0]; rfl
      rwa [hcoord] at this
    exact (Submodule.ne_bot_iff _).mpr ⟨e * k, ⟨hekN, hekK⟩, hek0⟩
  exact IsEssential.mono hNle hEss

/-- **Finite products.** A free specialization of `MP_6_P_101` via the generic `MP_5_of_MP_6`
bridge. -/
@[dart_metaproperty]
theorem MP_5_P_101 : MP_5 P_101 := MP_5_of_MP_6 MP_6_P_101

/-! ## Full corners (`MP_8`)

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000101`).**

A full-idempotent corner of a ring with essential socle has essential socle.  The whole proof is
the shared socle identity `Corner.spanIdeal_socle` (`DartLean/Slop/RingProperties/P_99/Meta.lean`)

```
R·Soc(eRe) = Soc R ⊓ Re
```

fed into engine (2)'s transfer of essentiality, `Corner.isEssentialIn_cornerIdeal`.  In three
steps: `Soc R` essential in `R` restricts to `Soc R ⊓ Re` essential **in `Re`**
(`IsEssentialIn.inf_of_le`, a pure lattice fact); rewrite that as `R·Soc(eRe)` essential in `Re`;
and push it down the lattice isomorphism `Ideal (eRe) ≃ [⊥, Re]`, under which `Re` itself becomes
`⊤` (`Corner.cornerIdeal_span_self`).

Classically: Morita equivalences preserve both socles and essentiality, so "essential socle" is
Morita invariant (Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §§9, 21;
Lam, *Lectures on Modules and Rings*, GTM **189**, §§3, 18).  DART records `MP_5`/`MP_6` true and
`MP_3`/`MP_4`/`MP_12` false for `PROP_000101`, and nothing for `MP_1`/`MP_2`.

Note that no `MP_7` is claimed and none is available by this route: fullness is used twice
(`Corner.isAtom_cornerIdeal` inside `Corner.spanIdeal_socle`, and
`Corner.isEssentialIn_cornerIdeal`), and for a general idempotent `Soc(eRe)` can be zero while
`Soc R` is essential — take `e` with `Soc R ⊓ Re = 0`. -/

/-- **`MP_8` for `PROP_000101` (essential socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_101 : MP_8 P_101 := by
  intro R _ e he hfull h
  have h1 : IsEssentialIn (Ring.socle R) ⊤ := isEssentialIn_top_iff.mpr h
  have h2 : IsEssentialIn (Ideal.span ({e} : Set R) ⊓ Ring.socle R) (Ideal.span ({e} : Set R)) :=
    h1.inf_of_le le_top
  rw [inf_comm, ← Corner.spanIdeal_socle he hfull] at h2
  have h3 := Corner.isEssentialIn_cornerIdeal he hfull (le_refl (Ideal.span ({e} : Set R))) h2
  rw [Corner.cornerIdeal_span_self] at h3
  exact isEssentialIn_top_iff.mp h3

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

**DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000101`).**  Both are **TRUE**.

Classically `Soc(Mₙ(R)) = Mₙ(Soc R)` and essentiality is Morita invariant, so an essential socle
stays essential (Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM **131**, §11;
Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §9; Lam, *Lectures on Modules and
Rings*, GTM **189**, §§3, 18).

The proof is the corner engine run **backwards** (the shape of `Corner.injective_matrix_of_index`)
followed by one matrix-specific step.  With `A := Mₙ(R)` and `E := E_{i₀i₀}`, a *full* idempotent
with `EAE ≅ R`:

1. `Soc(EAE)` is essential in `EAE` (transport along `Corner.matrixCornerEquiv`);
2. `Corner.essentialIn_spanIdeal_of_essential` pushes that up the left-ideal correspondence:
   `A·Soc(EAE)` is essential **in the column ideal `A·E`**, and `Corner.spanIdeal_socle` rewrites
   `A·Soc(EAE) = Soc A ⊓ A·E`;
3. `MatrixSocle.isEssential_socle_of_isEssentialIn` closes the gap from `A·E` to `A`.  This is the
   only genuinely matrix-theoretic input, and it *avoids* the usual decomposition `A ≅ (A·E)ⁿ`:
   right multiplication by `E_{j i₀}` is left `A`-linear into `A·E`, so each preimage
   `Cⱼ = {x | x·E_{j i₀} ∈ Soc A}` is essential in `A` (preimages of essentials are essential,
   Lam, GTM **189**, Exercise (3.7)), and `⨅ⱼ Cⱼ ≤ Soc A` because
   `x = ∑ⱼ (x E_{j i₀}) E_{i₀ j}` and the left socle is two-sided.

`MP_1` is then free from `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) together with
`MP_8_P_101` above. -/

/-- **`MP_2` for `PROP_000101` (essential socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_2_P_101 : MP_2.{u} P_101 := by
  dsimp [MP_2, P_101, RingProperty.left]
  intro R _ n hn h
  have he := Corner.matrixUnit_idem (R := R) (⟨0, hn⟩ : Fin n)
  have hfull := Corner.matrixUnit_full (R := R) (⟨0, hn⟩ : Fin n)
  have hcorner : IsEssential (Ring.socle he.Corner) :=
    P_101.well_defined (Corner.matrixCornerEquiv (⟨0, hn⟩ : Fin n)).symm h
  have h1 := Corner.essentialIn_spanIdeal_of_essential he hfull (Ring.socle he.Corner) hcorner
  rw [Corner.spanIdeal_socle he hfull] at h1
  exact MatrixSocle.isEssential_socle_of_isEssentialIn (⟨0, hn⟩ : Fin n) h1

/-- **`MP_1` for `PROP_000101` (essential socle)** — DART-unrecorded.
Free from `MP_2_P_101` and `MP_8_P_101`. -/
@[dart_metaproperty]
theorem MP_1_P_101 : MP_1.{u} P_101 := MP_1_of_MP_2_and_MP_8 MP_2_P_101 MP_8_P_101

end DartLean
