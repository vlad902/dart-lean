module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_176.SemiNoetherian
public import DartLean.Slop.Products.PiIdealLattice
public import DartLean.Slop.Matrix.MatrixIdealPiOrderIso
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesSocle
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesPrime

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_176` (semi-Noetherian ring)

DART records only `METAPROP_000003` (subrings, false) for `PROP_000176`.
-/

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000176`).

`P_176` says every nonzero left ideal `K` of `R` has a **maximal** proper subideal, i.e. the
left module `_R R` is *semi-Noetherian*.  This passes to `eRe` for an **arbitrary** idempotent
`e` — no fullness — and the proof is the ideal correspondence
(`Corner.spanIdeal`/`Corner.cornerIdeal`, `DartLean/Slop/Matrix/CornerMorita.lean`) used only through
its two fullness-free halves:

* push `K ≤ eRe` up to `R·K` (nonzero by `Corner.spanIdeal_ne_bot`), take a maximal proper
  `M < R·K` from `P_176 R`, and push back down to `M ∩ eRe = cornerIdeal M`;
* `M ∩ eRe ≠ K` because `K ⊆ M` would force `R·K ⊆ M` (`M` is a left ideal), contradicting
  `M < R·K`;
* **maximality is where the argument has to be run by hand.**  Given `M ∩ eRe ≤ K'' ≤ K` with
  `K'' ≠ M ∩ eRe`, pick `q ∈ K''` with `q ∉ M`.  Then `M ⊔ Rq` sits strictly above `M` inside
  `R·K`, so maximality gives `M ⊔ Rq = R·K`.  Now every `y ∈ K` is `m + r q` with `m ∈ M`, and
  applying the Peirce projection — legitimate because every element of `R·K` already satisfies
  `x e = x` (`Corner.mul_e_of_mem_spanIdeal`) — rewrites `y = e m + (e r e) q`, whose first
  summand lies in `M ∩ eRe ≤ K''` and whose second lies in `K''` because `K''` is a left ideal
  of `eRe`.  Hence `K ≤ K''`, i.e. `K'' = K`.

Since no fullness is used, `MP_8_P_176` follows via `MP_8_of_MP_7`.  Classical context:
semi-Noetherian ("every nonzero submodule has a maximal submodule", the dual of semi-Artinian)
is a Morita-invariant condition — Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4 —
but none of that theory is needed here. -/
@[dart_metaproperty]
theorem MP_7_P_176 : MP_7 P_176 := by
  dsimp [MP_7, RingProperty.left, P_176]
  intro R _ e he h K hK
  obtain ⟨M, hMle, hMne, hmax⟩ := h (Corner.spanIdeal he K) (Corner.spanIdeal_ne_bot he hK)
  have hspan_le : ∀ (K' : Ideal he.Corner) (N : Ideal R),
      (∀ q ∈ K', q.val ∈ N) → Corner.spanIdeal he K' ≤ N := by
    intro K' N hsub
    rw [Corner.spanIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact hsub q hq
  refine ⟨Corner.cornerIdeal he M, ?_, ?_, ?_⟩
  · rw [← Corner.cornerIdeal_spanIdeal he K]
    exact Corner.cornerIdeal_mono he hMle
  · intro hEq
    refine hMne (le_antisymm hMle (hspan_le K M fun q hq ↦ ?_))
    have hq' : q ∈ Corner.cornerIdeal he M := hEq ▸ hq
    exact hq'
  · intro K'' h1 h2
    rcases eq_or_ne K'' (Corner.cornerIdeal he M) with hc | hc
    · exact Or.inl hc
    refine Or.inr (le_antisymm h2 fun y hy ↦ ?_)
    obtain ⟨q, hqK'', hqM⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne h1 (Ne.symm hc))
    have hqN : q.val ∈ Corner.spanIdeal he K := Corner.val_mem_spanIdeal he K (h2 hqK'')
    have hM'le : M ⊔ Ideal.span ({q.val} : Set R) ≤ Corner.spanIdeal he K :=
      sup_le hMle (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hqN)
    have hM'eq : M ⊔ Ideal.span ({q.val} : Set R) = Corner.spanIdeal he K := by
      rcases hmax _ le_sup_left hM'le with hcc | hcc
      · exact absurd (hcc ▸ (le_sup_right (a := M) (Ideal.mem_span_singleton_self q.val))) hqM
      · exact hcc
    have hyN : y.val ∈ M ⊔ Ideal.span ({q.val} : Set R) :=
      hM'eq ▸ Corner.val_mem_spanIdeal he K hy
    rw [Submodule.mem_sup] at hyN
    obtain ⟨m, hm, s, hs, hms⟩ := hyN
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    have hme : m * e = m := Corner.mul_e_of_mem_spanIdeal he K (hMle hm)
    have hmem1 : Corner.embed he m ∈ Corner.cornerIdeal he M := by
      change e * m * e ∈ M
      rw [mul_assoc, hme]
      exact M.mul_mem_left e hm
    have hsum : y = Corner.embed he m + Corner.embed he r * q := by
      apply Subtype.ext
      have hq1 : e * q.val = q.val := Corner.e_mul_coe he q
      have hy1 : e * y.val = y.val := Corner.e_mul_coe he y
      change y.val = e * m * e + e * r * e * q.val
      rw [mul_assoc e m e, hme, mul_assoc (e * r) e q.val, hq1, ← hy1, ← hms]
      rw [mul_add, mul_assoc]
    rw [hsum]
    exact K''.add_mem (h1 hmem1) (K''.mul_mem_left _ hqK'')


/-- **Full corners (`MP_8`).**  DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000176`) — free from `MP_7_P_176`, since the corner argument never uses fullness. -/
@[dart_metaproperty]
theorem MP_8_P_176 : MP_8 P_176 := MP_8_of_MP_7 MP_7_P_176

/-! ### Products (`MP_6`, and hence `MP_5`) — **TRUE**

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000176`).

**This is the one property of the chain-condition family that survives infinite products.**  Every
other member (`P_20`, `P_82`, `P_85`, `P_86`, `P_88`, `P_89`, `P_90`, `P_170`) is `MP_5`-true and
`MP_6`-false, because its defining condition bounds something uniformly over all coordinates and an
infinite product makes that bound unattainable.  Semi-Noetherianity asks for no such bound: to
produce a maximal proper subideal of `0 ≠ N ≤ ∏ R i` one only has to modify a **single**
coordinate — pick any `i` with `proj N i ≠ 0`, take a covering `M ⋖ proj N i` there, and leave all
the other coordinates of `N` untouched.  The number of untouched coordinates is irrelevant, so the
argument is insensitive to `Finite ι`.

Formally this is `P_176_of_surjective_family` (`SemiNoetherian.lean`) applied to the coordinate
projections `Pi.evalRingHom R i`, which are surjective and jointly separate points. -/
@[dart_metaproperty]
theorem MP_6_P_176 : MP_6.{u} P_176 := by
  dsimp [MP_6]
  intro ι _ R _ hR
  refine P_176_of_surjective_family (fun i => Pi.evalRingHom R i)
    (fun i => PiIdeal.evalRingHom_surjective i) (fun x hx => ?_) hR
  by_contra hc
  push Not at hc
  exact hx (by funext i; simpa using hc i)

/-- **Finite products.**  Free from `MP_6_P_176` via the generic bridge `MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_176 : MP_5.{u} P_176 := MP_5_of_MP_6 MP_6_P_176

/-! ### Matrix rings (`MP_2`) and Morita invariance (`MP_1`) — **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` has no record for `PROP_000176`). -/

/-- **`MP_2` for `PROP_000176` (semi-Noetherian)**: `Mₙ(R)` is semi-Noetherian whenever `R` is.
DART-unrecorded (`METAPROP_000002` has no record for `PROP_000176`).

`P_176` is a condition on the *lattice* `Ideal R` alone (`DartLean.HasMaximalBelow`), so the whole
`MP_2` is two order isomorphisms plus one module-theoretic fact:

* transport the hypothesis to the corner `S = E_{i₀i₀}Mₙ(R)E_{i₀i₀} ≅ R`
  (`Corner.matrixCornerEquiv`, via `P_176.well_defined`);
* `DartLean.hasMaximalBelow_pi` — semi-Noetherianity survives the free module `Sⁿ`.  One
  coordinate does all the work: for `0 ≠ U ≤ Sⁿ` pick `k` with `π_k(U) ≠ 0`, take a maximal
  `W < π_k(U)` in `Ideal S`, and `U ⊓ π_k⁻¹(W)` is maximal in `U`;
* carry the conclusion back along `Corner.matrixIdealPiOrderIso`
  (`Ideal (Mₙ R) ≃o Submodule S (Sⁿ)`, `DartLean/Slop/Matrix/MatrixIdealPiOrderIso.lean`).

Classical content: the semi-Noetherian modules are closed under submodules, quotients, extensions
and direct sums, hence semi-Noetherianity is a Morita invariant — Năstăsescu–Popescu, *Anneaux
semi-artiniens*, Bull. Soc. Math. France **96** (1968) 357–368 (for the dual, semi-Artinian, case);
Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4 (Loewy series).  None of that theory
is needed for the proof: only the single-coordinate argument above. -/
@[dart_metaproperty]
theorem MP_2_P_176 : MP_2.{u} P_176 := by
  dsimp [MP_2, P_176, RingProperty.left]
  intro R _ n hn hR
  have i₀ : Fin n := ⟨0, hn⟩
  have hC : P_176.left (Corner.matrixUnit_idem (R := R) i₀).Corner :=
    P_176.well_defined (Corner.matrixCornerEquiv i₀).symm hR
  exact HasMaximalBelow.of_orderIso (Corner.matrixIdealPiOrderIso i₀).symm
    (hasMaximalBelow_pi n hC)

/-- **`MP_1` for `PROP_000176` (semi-Noetherian)**: semi-Noetherianity is a Morita invariant.
DART-unrecorded (`METAPROP_000001` has no record for `PROP_000176`).

Free from `MP_2_P_176` and `MP_8_P_176` via the generic bridge `MP_1_of_MP_2_and_MP_8`
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is a full idempotent corner of some
`Mₙ(R)`.  The classical statement is that `P_176` is a property of the module category (every
nonzero submodule of the regular module has a maximal submodule, i.e. `_R R` has a Loewy-type
filtration from the top) — Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4. -/
@[dart_metaproperty]
theorem MP_1_P_176 : MP_1.{u} P_176 := MP_1_of_MP_2_and_MP_8 MP_2_P_176 MP_8_P_176

open Polynomial PowerSeries

/-! ## Polynomial and power series rings

**DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` has no record for `PROP_000176`).  Both true, by the same "bottom coefficient" argument.**

Let `N ≠ ⊥` be a left ideal of `R[X]` (resp. `R⟦X⟧`) and let `d` be the **least** index at which
some element of `N` has a nonzero coefficient.  Then:

* `π : f ↦ f.coeff d` sends `N` onto a nonzero left ideal `img N` of `R` (additivity is clear,
  and `π (C r · f) = r · π f`);
* `ker π ∩ N` is an `R[X]`-submodule of `N`, because every `f ∈ N` vanishes below `d`, so
  `(g · f).coeff d = g.coeff 0 · f.coeff d` (`polynomial_coeff_mul_of_lt_eq_zero` /
  `powerSeries_coeff_mul_of_lt_eq_zero` with `n = 0`) — this is where minimality of `d` is used,
  and it is the only place;
* consequently `π` induces an **order isomorphism** between the `R[X]`-submodules of `N` above
  `ker π ∩ N` and the `R`-submodules of `img N`, so a maximal proper `M₀ < img N` supplied by
  `P_176 R` pulls back to a maximal proper `π⁻¹(M₀) ∩ N < N`.

Nothing is assumed about `R` beyond `P_176 R` itself, and nothing about commutativity.  Note the
contrast with `MP_4` (quotients), which fails for this property: `Ideal (R/I)` is the *up-set*
above `I`, and semi-Noetherianity is a *down*-ward condition, whereas `R[X]`/`R⟦X⟧` reproduce the
whole ideal lattice of `R` at the bottom coefficient. -/

/-- **Polynomial rings.**  DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_12_P_176 : MP_12 P_176 := by
  dsimp [MP_12, P_176, RingProperty.left]
  intro R _ h N hN
  classical
  have hex : ∃ n, ∃ f ∈ N, (f : R[X]).coeff n ≠ 0 := by
    obtain ⟨f, hfN, hf⟩ : ∃ f ∈ N, f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hN (le_bot_iff.mp fun x hx => hc x hx)
    obtain ⟨n, hn⟩ : ∃ n, f.coeff n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun n => by simp [hc n])
    exact ⟨n, f, hfN, hn⟩
  set d := Nat.find hex with hd
  have hlow : ∀ f ∈ N, ∀ i < d, (f : R[X]).coeff i = 0 := by
    intro f hf i hi
    by_contra hc
    have hle : Nat.find hex ≤ i := Nat.find_le ⟨f, hf, hc⟩
    omega
  -- the image of a left ideal of `R[X]` under `f ↦ f.coeff d`
  let img : Ideal R[X] → Ideal R := fun K =>
    { carrier := {a : R | ∃ f ∈ K, (f : R[X]).coeff d = a}
      zero_mem' := ⟨0, K.zero_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, K.add_mem hf hg, by simp⟩
      smul_mem' := by
        rintro r a ⟨f, hf, rfl⟩
        exact ⟨Polynomial.C r * f, K.smul_mem _ hf, by simp⟩ }
  have hmem_img : ∀ (K : Ideal R[X]) (a : R), a ∈ img K ↔ ∃ f ∈ K, (f : R[X]).coeff d = a :=
    fun K a => Iff.rfl
  have himg_mono : ∀ K K' : Ideal R[X], K ≤ K' → img K ≤ img K' := by
    rintro K K' hKK' a ⟨f, hf, rfl⟩
    exact ⟨f, hKK' hf, rfl⟩
  -- the key multiplicativity fact, valid for every `f ∈ N`
  have hmul : ∀ (g : R[X]) (f : R[X]), f ∈ N → (g * f).coeff d = g.coeff 0 * f.coeff d := by
    intro g f hf
    have := polynomial_coeff_mul_of_lt_eq_zero (p := g) (q := f) (n := 0) (m := d)
      (by omega) (hlow f hf)
    simpa using this
  have hLne : img N ≠ ⊥ := by
    intro hc
    obtain ⟨f, hfN, hfc⟩ := Nat.find_spec hex
    exact hfc (by simpa [hc] using (hmem_img N _).mpr ⟨f, hfN, rfl⟩)
  obtain ⟨M₀, hM₀N, hM₀ne, hM₀max⟩ := h (img N) hLne
  -- pull `M₀` back
  let M : Ideal R[X] :=
    { carrier := {f : R[X] | f ∈ N ∧ f.coeff d ∈ M₀}
      zero_mem' := ⟨N.zero_mem, by simp⟩
      add_mem' := by
        rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
        exact ⟨N.add_mem hf hg, by rw [Polynomial.coeff_add]; exact M₀.add_mem hf' hg'⟩
      smul_mem' := by
        rintro g f ⟨hf, hf'⟩
        refine ⟨N.smul_mem _ hf, ?_⟩
        rw [smul_eq_mul, hmul g f hf]
        exact M₀.smul_mem _ hf' }
  have hmem_M : ∀ f : R[X], f ∈ M ↔ (f ∈ N ∧ f.coeff d ∈ M₀) := fun f => Iff.rfl
  have hMN : M ≤ N := fun f hf => hf.1
  refine ⟨M, hMN, ?_, ?_⟩
  · -- `M ≠ N`
    obtain ⟨a, haL, haM₀⟩ := (IsConcreteLE.lt_iff_le_and_exists.mp (lt_of_le_of_ne hM₀N hM₀ne)).2
    obtain ⟨f, hfN, rfl⟩ := (hmem_img N _).mp haL
    intro hc
    exact haM₀ (((hmem_M f).mp (hc ▸ hfN)).2)
  · -- maximality
    intro M' hMM' hM'N
    have hM₀le : M₀ ≤ img M' := by
      intro a ha
      obtain ⟨f, hfN, rfl⟩ := (hmem_img N _).mp (hM₀N ha)
      exact ⟨f, hMM' ((hmem_M f).mpr ⟨hfN, ha⟩), rfl⟩
    rcases hM₀max (img M') hM₀le (himg_mono _ _ hM'N) with hc | hc
    · refine Or.inl (le_antisymm (fun f hf => ?_) hMM')
      exact (hmem_M f).mpr ⟨hM'N hf, hc ▸ ((hmem_img M' _).mpr ⟨f, hf, rfl⟩)⟩
    · refine Or.inr (le_antisymm hM'N (fun f hfN => ?_))
      obtain ⟨g, hgM', hgc⟩ := (hmem_img M' _).mp (hc ▸ ((hmem_img N _).mpr ⟨f, hfN, rfl⟩))
      have hfg : f - g ∈ M := by
        refine (hmem_M _).mpr ⟨N.sub_mem hfN (hM'N hgM'), ?_⟩
        rw [Polynomial.coeff_sub, hgc, sub_self]
        exact M₀.zero_mem
      have := M'.add_mem (hMM' hfg) hgM'
      simpa using this

/-- **Power series rings.**  DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_14_P_176 : MP_14 P_176 := by
  dsimp [MP_14, P_176, RingProperty.left]
  intro R _ h N hN
  classical
  have hex : ∃ n, ∃ f ∈ N, PowerSeries.coeff n (f : R⟦X⟧) ≠ 0 := by
    obtain ⟨f, hfN, hf⟩ : ∃ f ∈ N, f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hN (le_bot_iff.mp fun x hx => hc x hx)
    obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (PowerSeries.ext fun n => by simp [hc n])
    exact ⟨n, f, hfN, hn⟩
  set d := Nat.find hex with hd
  have hlow : ∀ f ∈ N, ∀ i < d, PowerSeries.coeff i (f : R⟦X⟧) = 0 := by
    intro f hf i hi
    by_contra hc
    have hle : Nat.find hex ≤ i := Nat.find_le ⟨f, hf, hc⟩
    omega
  let img : Ideal R⟦X⟧ → Ideal R := fun K =>
    { carrier := {a : R | ∃ f ∈ K, PowerSeries.coeff d (f : R⟦X⟧) = a}
      zero_mem' := ⟨0, K.zero_mem, by simp⟩
      add_mem' := by
        rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, K.add_mem hf hg, by simp⟩
      smul_mem' := by
        rintro r a ⟨f, hf, rfl⟩
        exact ⟨PowerSeries.C r * f, K.smul_mem _ hf, by simp⟩ }
  have hmem_img : ∀ (K : Ideal R⟦X⟧) (a : R),
      a ∈ img K ↔ ∃ f ∈ K, PowerSeries.coeff d (f : R⟦X⟧) = a := fun K a => Iff.rfl
  have himg_mono : ∀ K K' : Ideal R⟦X⟧, K ≤ K' → img K ≤ img K' := by
    rintro K K' hKK' a ⟨f, hf, rfl⟩
    exact ⟨f, hKK' hf, rfl⟩
  have hmul : ∀ (g f : R⟦X⟧), f ∈ N →
      PowerSeries.coeff d (g * f) = PowerSeries.coeff 0 g * PowerSeries.coeff d f := by
    intro g f hf
    have := powerSeries_coeff_mul_of_lt_eq_zero (p := g) (q := f) (n := 0) (m := d)
      (by omega) (hlow f hf)
    simpa using this
  have hLne : img N ≠ ⊥ := by
    intro hc
    obtain ⟨f, hfN, hfc⟩ := Nat.find_spec hex
    exact hfc (by simpa [hc] using (hmem_img N _).mpr ⟨f, hfN, rfl⟩)
  obtain ⟨M₀, hM₀N, hM₀ne, hM₀max⟩ := h (img N) hLne
  let M : Ideal R⟦X⟧ :=
    { carrier := {f : R⟦X⟧ | f ∈ N ∧ PowerSeries.coeff d f ∈ M₀}
      zero_mem' := ⟨N.zero_mem, by simp⟩
      add_mem' := by
        rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
        exact ⟨N.add_mem hf hg, by simp only [map_add]; exact M₀.add_mem hf' hg'⟩
      smul_mem' := by
        rintro g f ⟨hf, hf'⟩
        refine ⟨N.smul_mem _ hf, ?_⟩
        rw [smul_eq_mul, hmul g f hf]
        exact M₀.smul_mem _ hf' }
  have hmem_M : ∀ f : R⟦X⟧, f ∈ M ↔ (f ∈ N ∧ PowerSeries.coeff d f ∈ M₀) := fun f => Iff.rfl
  have hMN : M ≤ N := fun f hf => hf.1
  refine ⟨M, hMN, ?_, ?_⟩
  · obtain ⟨a, haL, haM₀⟩ := (IsConcreteLE.lt_iff_le_and_exists.mp (lt_of_le_of_ne hM₀N hM₀ne)).2
    obtain ⟨f, hfN, rfl⟩ := (hmem_img N _).mp haL
    intro hc
    exact haM₀ (((hmem_M f).mp (hc ▸ hfN)).2)
  · intro M' hMM' hM'N
    have hM₀le : M₀ ≤ img M' := by
      intro a ha
      obtain ⟨f, hfN, rfl⟩ := (hmem_img N _).mp (hM₀N ha)
      exact ⟨f, hMM' ((hmem_M f).mpr ⟨hfN, ha⟩), rfl⟩
    rcases hM₀max (img M') hM₀le (himg_mono _ _ hM'N) with hc | hc
    · refine Or.inl (le_antisymm (fun f hf => ?_) hMM')
      exact (hmem_M f).mpr ⟨hM'N hf, hc ▸ ((hmem_img M' _).mpr ⟨f, hf, rfl⟩)⟩
    · refine Or.inr (le_antisymm hM'N (fun f hfN => ?_))
      obtain ⟨g, hgM', hgc⟩ := (hmem_img M' _).mp (hc ▸ ((hmem_img N _).mpr ⟨f, hfN, rfl⟩))
      have hfg : f - g ∈ M := by
        refine (hmem_M _).mpr ⟨N.sub_mem hfN (hM'N hgM'), ?_⟩
        rw [map_sub, hgc, sub_self]
        exact M₀.zero_mem
      have := M'.add_mem (hMM' hfg) hgM'
      simpa using this

/-! ## Localness (`MP_11`)

**TRUE** — DART-unrecorded.  For a commutative ring, "the nonzero ideal `N` has a
maximal subideal" is detected at one maximal ideal:

* (`P176_global_aux`) if `𝔪 N ≠ N` for some maximal `𝔪`, then `N/𝔪N` is a nonzero `R/𝔪`-vector
  space, a nonzero functional `N ↠ R/𝔪` has a coatom kernel (`R/𝔪` is a simple `R`-module), and
  that kernel is a maximal subideal of `N`;
* (`P176_local_aux`) in a local ring, an ideal `N'` with a maximal subideal `M` has `𝔪N' ≠ N'`
  (Nakayama-type step: for `x ∈ N' \ M`, `N' = M + Ax`, so `𝔪N' = N'` forces `x = y + ax` with
  `y ∈ M`, `a ∈ 𝔪`, and `1 - a` a unit puts `x ∈ M`).

Given `N ≠ 0`, pick `x ∈ N` nonzero and a maximal `𝔪 ⊇ ann x`; then `N_𝔪 ≠ 0`, the stalk hypothesis
gives `𝔪N_𝔪 ≠ N_𝔪`, hence `𝔪N ≠ N`, and the first bullet finishes. -/

/-- In a commutative local ring, an ideal having a maximal subideal is not fixed by the maximal
ideal. -/
theorem P176_local_aux {A : Type u} [CommRing A] [IsLocalRing A] {N M : Ideal A}
    (hMN : M ≤ N) (hne : M ≠ N)
    (hmax : ∀ M' : Ideal A, M ≤ M' → M' ≤ N → M' = M ∨ M' = N) :
    IsLocalRing.maximalIdeal A * N ≠ N := by
  intro hN
  obtain ⟨x, hxN, hxM⟩ : ∃ x ∈ N, x ∉ M := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hMN h)
  have hsup : M ⊔ Ideal.span {x} = N := by
    rcases hmax (M ⊔ Ideal.span {x}) le_sup_left
      (sup_le hMN ((Ideal.span_singleton_le_iff_mem _).mpr hxN)) with h | h
    · refine absurd ?_ hxM
      rw [← h]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
    · exact h
  have hx : x ∈ IsLocalRing.maximalIdeal A * (M ⊔ Ideal.span {x}) := by
    rw [hsup, hN]; exact hxN
  rw [Ideal.mul_sup] at hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  have hy' : y ∈ M := Ideal.mul_le_right hy
  obtain ⟨a, ha, rfl⟩ := Ideal.mem_mul_span_singleton.mp hz
  have h1 : (1 - a) * x = y := by linear_combination (-1 : A) * hyz
  have hu : IsUnit (1 - a) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits a ((IsLocalRing.mem_maximalIdeal a).mp ha)
  apply hxM
  obtain ⟨u, hu'⟩ := hu
  have : x = (u⁻¹ : Aˣ) * y := by
    rw [← h1, ← hu', ← mul_assoc]; simp
  rw [this]
  exact M.mul_mem_left _ hy'

/-- If `𝔪 N ≠ N` for a maximal ideal `𝔪` of a commutative ring, then `N` has a maximal subideal. -/
theorem P176_global_aux {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal] (N : Ideal R)
    (h : m * N ≠ N) :
    ∃ M : Ideal R, M ≤ N ∧ M ≠ N ∧ ∀ M' : Ideal R, M ≤ M' → M' ≤ N → M' = M ∨ M' = N := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let L : Submodule R N := m • ⊤
  have hL : L ≠ ⊤ := by
    intro hL
    apply h
    have := congrArg (Submodule.map N.subtype) hL
    rw [Submodule.map_smul'', Submodule.map_subtype_top] at this
    exact this
  have : Nontrivial (N ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hL
  obtain ⟨f, hf0, -⟩ := Submodule.exists_le_ker_of_lt_top (⊥ : Submodule (R ⧸ m) (N ⧸ L))
    bot_lt_top
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hc; push Not at hc; exact hf0 (LinearMap.ext hc)
  have hf : Function.Surjective f := fun c => ⟨(c * (f v)⁻¹) • v, by simp [hv]⟩
  let g : N →ₗ[R] R ⧸ m := (f.restrictScalars R).comp L.mkQ
  have hg : Function.Surjective g := hf.comp (Submodule.mkQ_surjective L)
  have : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp ‹_›)
  have hco : IsCoatom (LinearMap.ker g) := LinearMap.isCoatom_ker_of_surjective hg
  refine ⟨Submodule.map N.subtype (LinearMap.ker g), Submodule.map_subtype_le _ _, ?_, ?_⟩
  · intro heq
    apply hco.1
    apply Submodule.map_injective_of_injective N.injective_subtype
    rw [heq, Submodule.map_subtype_top]
  · intro M' h1 h2
    have hle : LinearMap.ker g ≤ Submodule.comap N.subtype M' :=
      Submodule.map_le_iff_le_comap.mp h1
    have hback : Submodule.map N.subtype (Submodule.comap N.subtype M') = M' := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.mpr h2
    rcases hle.eq_or_lt with heq | hlt
    · left; rw [heq, hback]
    · right; rw [← hback, hco.2 _ hlt, Submodule.map_subtype_top]

/-- **`MP_11` for `PROP_000176` (semi-Noetherian) — TRUE.**  DART-unrecorded.  See
the section docstring above. -/
@[dart_metaproperty]
theorem MP_11_P_176 : MP_11.{u} P_176 := by
  intro R _ _ H N hN
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  let I : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R x) ⊥
  have hI : I ≠ ⊤ := by
    intro h
    have : (1 : R) ∈ I := h ▸ Submodule.mem_top
    exact hx0 (by simpa [I] using this)
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hI
  have := hm.isPrime
  obtain ⟨M, hMN, hne, hmax⟩ := H m (N.map (algebraMap R (Localization.AtPrime m))) (by
    intro hbot
    have hmem := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime m)) hxN
    rw [hbot, Ideal.mem_bot] at hmem
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).mp hmem
    exact s.property (hIm (by simpa [I] using hs)))
  refine P176_global_aux m N fun hmN => P176_local_aux hMN hne hmax ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m, ← Ideal.map_mul, hmN]

end DartLean
