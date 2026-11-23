module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.Matrix.MatrixIdealPiOrderIso
public import DartLean.Slop.RingProperties.P_177.SemiArtinianCenter

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_177` (semi-Artinian rings)

DART records `MP_5` (finite products) only — *not* `MP_6` (arbitrary products), matching the fact
that the argument below genuinely needs `Finite ι` (see `Ideal.piOrderIso`, which carries that
hypothesis; an infinite product of semi-Artinian rings need not be semi-Artinian, e.g. an infinite
product of division rings has a proper ideal — the "eventually zero" functions — above which no
minimal ideal sits).

`P_177 ==> P_47` is what DART's logic table records to justify pairing `P_177` with the same
outstanding `MP_5` DART already tracks for `P_47`. But this has nothing to do with the actual
argument: `P_47`'s `MP_6_P_47` (arbitrary products of *exchange* rings are exchange) has no
specialization to finite products that would say anything about ideal lattices, and semi-Artinian
is a chain-condition-flavored property with no known relation to exchange rings' closure
properties. The proof here is a self-contained argument about the ideal lattice of a finite
product ring (`Ideal.piOrderIso : Ideal (∀ i, R i) ≃o (∀ i, Ideal (R i))`, for `[Finite ι]`) —
factoring through `P_47` would not have shortened this at all; if anything it would have been a
dead end, since `P_47`'s facts are about corners/exchange elements, not ideal lattices. -/

/-- **A finite product of semi-Artinian rings is semi-Artinian.**

Via `Ideal.piOrderIso`, a proper ideal `N` of `∀ i, R i` corresponds to a tuple `e N` that is not
`⊤` pointwise, hence fails to be `⊤` at some coordinate `i₀`. Semi-Artinianness of `R i₀` supplies
a minimal ideal `M₀` strictly above `(e N) i₀`; patch it into the tuple `e N` at `i₀` only
(`Function.update`) to get `f`, and pull back along `e.symm`. Squeezing any `M'` with
`N ≤ M' ≤ e.symm f` forces `e M'` to agree with `e N` off `i₀` and to be one of the two extremes at
`i₀` by minimality of `M₀`, giving `M' = N` or `M' = e.symm f`. -/
@[dart_metaproperty]
theorem MP_5_P_177 : MP_5 P_177 := by
  classical
  dsimp [MP_5, P_177, RingProperty.left]
  intro ι _ _ R _ hR N hN
  set e := Ideal.piOrderIso (R := R) with he
  have htop : e N ≠ (⊤ : ∀ i, Ideal (R i)) := by
    intro hc
    exact hN (e.injective (by rw [hc, ← e.map_top]))
  have hex : ∃ i, e N i ≠ ⊤ := by
    by_contra hc
    push Not at hc
    exact htop (funext hc)
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨M0, hM0le, hM0ne, hM0min⟩ := hR i0 (e N i0) hi0
  set f : ∀ i, Ideal (R i) := Function.update (e N) i0 M0 with hf
  have hfi0 : f i0 = M0 := Function.update_self i0 M0 (e N)
  have hfne : ∀ i, i ≠ i0 → f i = e N i := fun i hi => Function.update_of_ne hi M0 (e N)
  have hNM : N ≤ e.symm f := by
    apply e.le_symm_apply.mpr
    intro i
    by_cases h : i = i0
    · subst h; rw [hfi0]; exact hM0le
    · rw [hfne i h]
  refine ⟨e.symm f, hNM, ?_, ?_⟩
  · intro hc
    apply hM0ne
    have hfe : f = e N := by
      have := congrArg e hc
      rwa [e.apply_symm_apply] at this
    rw [hfe] at hfi0
    exact hfi0.symm
  · intro M' hNM' hM'M
    have h1 : e N ≤ e M' := e.map_rel_iff.mpr hNM'
    have h2 : e M' ≤ f := e.le_symm_apply.mp hM'M
    have h2i0 : e M' i0 ≤ f i0 := h2 i0
    rw [hfi0] at h2i0
    rcases hM0min (e M' i0) (h1 i0) h2i0 with heq | heq
    · left
      apply e.injective
      funext i
      by_cases h : i = i0
      · subst h; exact heq
      · have h2i : e M' i ≤ f i := h2 i
        rw [hfne i h] at h2i
        exact le_antisymm h2i (h1 i)
    · right
      apply e.injective
      rw [e.apply_symm_apply]
      funext i
      by_cases h : i = i0
      · subst h; rw [hfi0]; exact heq
      · have h1i : f i ≤ e M' i := by rw [hfne i h]; exact h1 i
        exact le_antisymm (h2 i) h1i

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000177`).

`P_177` says every proper left ideal `N` of `R` has a **cover** `M > N` (`M/N` simple), i.e. the
left module `_R R` is *semi-Artinian*.  This passes to `eRe` for an **arbitrary** idempotent `e`
— no fullness.

The dual argument of `MP_7_P_176` does *not* transport: for a cover `M ⊋ R·K` of the pushed-up
ideal, the "new part" of `M` can miss `eRe` entirely, so `M ∩ eRe = K` and the candidate cover
collapses.  What replaces it is a single application of Zorn's lemma.  Fix a proper left ideal
`K` of `eRe` and pick, among all left ideals `N` of `R` with `N ∩ eRe = K` (the family is
nonempty: `R·K` is one, by `Corner.cornerIdeal_spanIdeal`, and unions of chains stay in it since
`· ∩ eRe` commutes with directed unions), one that is **maximal**.  Maximality then does all the
work at once: *every* left ideal `S ⊋ N` has `S ∩ eRe ⊋ K` — so, unlike in the `P_176` direction,
there is no need to hunt for a subquotient whose `e`-part is nonzero, and in particular no need
for the transfinite Loewy series or the "nonzero module has nonzero socle" detour.

Now `N ≠ ⊤` (as `⊤ ∩ eRe = ⊤ ≠ K`), so `P_177 R` hands us a cover `S` of `N`, and
`L := S ∩ eRe` is the required cover of `K`:

* `K < L` is exactly the maximality remark above;
* for `K ≤ L' ≤ L` the ideal `T := N + R·L'` is squeezed between `N` and `S` (the right-hand
  inclusion because `L' ≤ L = S ∩ eRe` and `S` is a left ideal), so simplicity of `S/N` forces
  `T = N` or `T = S`.  If `T = N` then `L' ≤ N ∩ eRe = K`.  If `T = S` then every `q ∈ L` writes
  as `q = n + y` with `n ∈ N`, `y ∈ R·L'`; here `y e = y` (`Corner.mul_e_of_mem_spanIdeal`) and
  `q e = q`, hence `n e = n`, so the Peirce projection gives `e n e = e n ∈ N` and
  `q = proj n + proj y ∈ K + L' ≤ L'`.  Thus `L ≤ L'`.

Since no fullness is used, `MP_8_P_177` follows via `MP_8_of_MP_7`.  Classical context:
semi-Artinian is a Morita-invariant condition — Năstăsescu–Van Oystaeyen, *Dimensions of Ring
Theory*, Ch. 4; Năstăsescu, *Anneaux semi-artiniens*, Bull. SMF **96** (1968) 357–368 — but none
of that theory is needed here. -/
@[dart_metaproperty]
theorem MP_7_P_177 : MP_7 P_177 := by
  dsimp [MP_7, RingProperty.left, P_177]
  intro R _ e he h K hK
  -- The family of left ideals of `R` cutting `eRe` in exactly `K`.
  set 𝒮 : Set (Ideal R) := {N : Ideal R | Corner.cornerIdeal he N = K} with h𝒮
  have hbdd : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒮, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Corner.spanIdeal he K, Corner.cornerIdeal_spanIdeal he K, by simp⟩
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    obtain ⟨y₀, hy₀⟩ := hne
    refine le_antisymm (fun q hq => ?_) ?_
    · obtain ⟨y, hyc, hqy⟩ :=
        (Submodule.mem_sSup_of_directed ⟨y₀, hy₀⟩ hchain.directedOn).1
          ((Corner.mem_cornerIdeal he).1 hq)
      have : Corner.cornerIdeal he y = K := hc hyc
      exact this ▸ (Corner.mem_cornerIdeal he).2 hqy
    · have : Corner.cornerIdeal he y₀ = K := hc hy₀
      exact this ▸ Corner.cornerIdeal_mono he (le_sSup hy₀)
  obtain ⟨N, hNmem, hNmax⟩ := zorn_le₀ 𝒮 hbdd
  have hNK : Corner.cornerIdeal he N = K := hNmem
  -- `N` is proper, since `⊤ ∩ eRe = ⊤ ≠ K`.
  have hNtop : N ≠ ⊤ := by
    intro hc
    refine hK (hNK ▸ ?_)
    rw [hc]
    exact eq_top_iff.2 fun q _ => (Corner.mem_cornerIdeal he).2 Submodule.mem_top
  obtain ⟨S, hNS, hSne, hSmin⟩ := h N hNtop
  refine ⟨Corner.cornerIdeal he S, hNK ▸ Corner.cornerIdeal_mono he hNS, ?_, ?_⟩
  · -- Maximality of `N` forces `S ∩ eRe` to be strictly bigger than `K`.
    intro hcon
    exact hSne (le_antisymm (hNmax hcon hNS) hNS)
  · intro L' hKL' hL'L
    have hTS : N ⊔ Corner.spanIdeal he L' ≤ S := by
      refine sup_le hNS ?_
      rw [Corner.spanIdeal, Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      exact (Corner.mem_cornerIdeal he).1 (hL'L hq)
    rcases hSmin _ le_sup_left hTS with hcase | hcase
    · -- `N + R·L' = N`, so `L' ≤ N ∩ eRe = K`.
      refine Or.inl (le_antisymm (fun q hq => ?_) hKL')
      have hqN : q.val ∈ N :=
        hcase ▸ (le_sup_right (a := N) (Corner.val_mem_spanIdeal he L' hq))
      exact hNK ▸ (Corner.mem_cornerIdeal he).2 hqN
    · -- `N + R·L' = S`, so the Peirce projection pushes `S ∩ eRe` into `L'`.
      refine Or.inr (le_antisymm hL'L (fun q hq => ?_))
      have hqS : q.val ∈ N ⊔ Corner.spanIdeal he L' := by
        rw [hcase]; exact (Corner.mem_cornerIdeal he).1 hq
      obtain ⟨n, hn, y, hy, hny⟩ := Submodule.mem_sup.1 hqS
      have hye : y * e = y := Corner.mul_e_of_mem_spanIdeal he L' hy
      have hne : n * e = n := by
        have hn' : n = q.val - y := eq_sub_of_add_eq hny
        rw [hn', sub_mul, hye, Corner.val_mul he q]
      have hprojn : Corner.proj he n ∈ L' := by
        refine hKL' (hNK ▸ (Corner.mem_cornerIdeal he).2 ?_)
        change e * n * e ∈ N
        rw [mul_assoc, hne]
        exact N.mul_mem_left e hn
      have hprojy : Corner.proj he y ∈ L' := by
        have := Corner.proj_mem_of_mem_spanIdeal he L' hy 1
        rwa [one_mul] at this
      have hsum : q = Corner.proj he n + Corner.proj he y := by
        rw [← Corner.proj_add, hny, Corner.proj_apply_val]
      rw [hsum]
      exact L'.add_mem hprojn hprojy

/-- **Full corners (`MP_8`).**  DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000177`) — free from `MP_7_P_177`, since the corner argument never uses fullness. -/
@[dart_metaproperty]
theorem MP_8_P_177 : MP_8 P_177 := MP_8_of_MP_7 MP_7_P_177

/-! ### Localizations (`MP_9`) -/

/-- **`MP_9` for `PROP_000177` (semi-Artinian)** — DART-unrecorded (`METAPROP_000009` has no
record for `PROP_000177`).

**A direct argument; no dimension theory and no Loewy series.**  Write `f = algebraMap R T`,
`T = Localization S`.  Given a proper `N ≤ T`, its contraction `N' = f⁻¹(N)` is proper, so
`P_177 R` supplies `M' ⊋ N'` minimal over `N'`.  Pick `a ∈ M' ∖ N'` (so `f a ∉ N`) and take

  `M := N ⊔ (f a)`.

For `N ≤ M'' ≤ M`, the ideal `J := f⁻¹(M'') ⊓ M'` is squeezed between `N'` and `M'`, so
minimality gives `J = M'` or `J = N'`.

* `J = M'`: then `a ∈ f⁻¹(M'')`, i.e. `f a ∈ M''`, so `M = N ⊔ (f a) ≤ M''` and `M'' = M`.
* `J = N'`: then `M'' ≤ N`.  Indeed every `x ∈ M''` is `mk' y u`, so `f y = x · f u ∈ M''`; write
  `f y = n + c · f a` with `n ∈ N` and `c = mk' b v`, and clear the denominator:
  `f (v·y - b·a) = f v · n ∈ N`, so `v·y ∈ N' + R·a ⊆ M'`, while also `v·y ∈ f⁻¹(M'')`.  Hence
  `v·y ∈ J = N'`, so `f v · f y ∈ N`, and `f v` is a unit, so `f y ∈ N` and finally `x ∈ N`
  (cancelling the unit `f u`).

Both unit cancellations are the only place `S` is used; nothing about `Spec` or Krull dimension
enters.  A by-product of the same argument: *in a commutative
semi-Artinian ring every prime is maximal.*

Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4; Năstăsescu, *Anneaux
semi-artiniens*, Bull. SMF **96** (1968) 357–368. -/
@[dart_metaproperty]
theorem MP_9_P_177 : MP_9 P_177 := by
  classical
  dsimp [MP_9, P_177, RingProperty.left]
  intro R _ S _ h N hN
  have hN'top : Ideal.comap (algebraMap R (Localization S)) N ≠ ⊤ := by
    intro hc
    refine hN ((Ideal.eq_top_iff_one _).mpr ?_)
    have h1 : (1 : R) ∈ Ideal.comap (algebraMap R (Localization S)) N := by rw [hc]; trivial
    simpa using h1
  obtain ⟨M', hNM', hM'ne, hmin⟩ := h _ hN'top
  obtain ⟨a, haM', haN'⟩ :
      ∃ a ∈ M', a ∉ Ideal.comap (algebraMap R (Localization S)) N := by
    by_contra hc
    exact hM'ne (le_antisymm (fun x hx ↦ by
      by_contra hx'
      exact hc ⟨x, hx, hx'⟩) hNM')
  have hfa : algebraMap R (Localization S) a ∉ N := fun hc ↦ haN' (Ideal.mem_comap.mpr hc)
  refine ⟨N ⊔ Ideal.span {algebraMap R (Localization S) a}, le_sup_left, ?_, ?_⟩
  · intro hc
    refine hfa ?_
    rw [← hc]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  · intro M'' hNM'' hM''le
    have hN'J : Ideal.comap (algebraMap R (Localization S)) N ≤
        Ideal.comap (algebraMap R (Localization S)) M'' ⊓ M' :=
      le_inf (Ideal.comap_mono hNM'') hNM'
    rcases hmin _ hN'J inf_le_right with hcase | hcase
    · -- `J = N'` : `M''` collapses onto `N`
      left
      refine le_antisymm (fun x hx ↦ ?_) hNM''
      obtain ⟨y, u, rfl⟩ := IsLocalization.exists_mk'_eq S x
      have hfy : algebraMap R (Localization S) y ∈ M'' := by
        have hmul := Ideal.mul_mem_right (algebraMap R (Localization S) (u : R)) M'' hx
        rwa [IsLocalization.mk'_spec] at hmul
      have hmem := hM''le hfy
      rw [Submodule.mem_sup] at hmem
      obtain ⟨n, hnN, z, hz, hsum⟩ := hmem
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨b, v, rfl⟩ := IsLocalization.exists_mk'_eq S c
      have hspec : IsLocalization.mk' (Localization S) b v *
          algebraMap R (Localization S) (v : R) = algebraMap R (Localization S) b :=
        IsLocalization.mk'_spec _ _ _
      have hkey : algebraMap R (Localization S) ((v : R) * y - b * a)
          = algebraMap R (Localization S) (v : R) * n := by
        rw [map_sub, map_mul, map_mul, ← hsum, mul_add,
          show algebraMap R (Localization S) (v : R) *
              (IsLocalization.mk' (Localization S) b v * algebraMap R (Localization S) a)
            = (IsLocalization.mk' (Localization S) b v *
              algebraMap R (Localization S) (v : R)) * algebraMap R (Localization S) a by ring,
          hspec]
        ring
      have hdiff : (v : R) * y - b * a ∈ Ideal.comap (algebraMap R (Localization S)) N := by
        rw [Ideal.mem_comap, hkey]
        exact N.mul_mem_left _ hnN
      have hvyM' : (v : R) * y ∈ M' := by
        have hrw : (v : R) * y = ((v : R) * y - b * a) + b * a := by ring
        rw [hrw]
        exact M'.add_mem (hNM' hdiff) (M'.mul_mem_left _ haM')
      have hvyM'' : (v : R) * y ∈ Ideal.comap (algebraMap R (Localization S)) M'' := by
        rw [Ideal.mem_comap, map_mul]
        exact M''.mul_mem_left _ hfy
      have hvyN' : (v : R) * y ∈ Ideal.comap (algebraMap R (Localization S)) N := by
        rw [← hcase]
        exact Ideal.mem_inf.mpr ⟨hvyM'', hvyM'⟩
      have hfyN : algebraMap R (Localization S) y ∈ N := by
        obtain ⟨w, hw⟩ := IsLocalization.map_units (Localization S) v
        have h1 : algebraMap R (Localization S) ((v : R) * y) ∈ N := hvyN'
        rw [map_mul, ← hw] at h1
        have h2 := N.mul_mem_left ((w⁻¹ : (Localization S)ˣ) : Localization S) h1
        rwa [← mul_assoc, Units.inv_mul, one_mul] at h2
      obtain ⟨w, hw⟩ := IsLocalization.map_units (Localization S) u
      have h3 : algebraMap R (Localization S) y
          = IsLocalization.mk' (Localization S) y u * (w : Localization S) := by
        rw [hw]; exact (IsLocalization.mk'_spec _ _ _).symm
      have h2 := N.mul_mem_left ((w⁻¹ : (Localization S)ˣ) : Localization S) hfyN
      rw [h3, mul_comm (IsLocalization.mk' (Localization S) y u) (w : Localization S),
        ← mul_assoc, Units.inv_mul, one_mul] at h2
      exact h2
    · -- `J = M'` : `M''` is all of `M`
      right
      refine le_antisymm hM''le (sup_le hNM'' ?_)
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have haJ : a ∈ Ideal.comap (algebraMap R (Localization S)) M'' ⊓ M' := by
        rw [hcase]; exact haM'
      exact (Ideal.mem_inf.mp haJ).1

/-! ### The centre (`MP_10`) — **TRUE** -/

/-- **`MP_10` for `PROP_000177` (semi-Artinian)**: the centre of a left semi-Artinian ring is
semi-Artinian. DART-unrecorded (`METAPROP_000010` has no record for `PROP_000177`).

The proof is `SemiArtinianCenter.center` (`DartLean/Slop/RingProperties/P_177/SemiArtinianCenter.lean`). It is a
direct Zorn argument in `R` with one input:
* **Central elements are strongly π-regular.** Every central `z` has `zᵏ = zᵏ⁺¹ b`, by Zorn on
  the left ideals over the `z`-power torsion on which `z` is surjective. The weak inverse of
  `zᵏ⁺¹` can then be taken central, as in Drazin's pseudo-inverse argument (M. P. Drazin,
  *Pseudo-inverses in associative rings and semigroups*, Amer. Math. Monthly **65** (1958)
  506–514).
* **The cover.** Given a proper ideal `𝔫 ⊊ Z(R)`, take a left ideal `L₀` maximal with
  `L₀ ∩ Z ⊆ 𝔫`, and a cover `M ⋗ L₀`. Maximality puts a central `z ∉ 𝔫` in `M`, and π-regularity
  acting on the simple module `M/L₀` makes `(𝔫 : z)` maximal. So `𝔫 + Z z` covers `𝔫`.

The previous status note recorded the obstruction to refutation: a non-field domain centre
cannot occur. This is explained by π-regularity: a central non-nilpotent non-unit splits off a
central idempotent. -/
@[dart_metaproperty]
theorem MP_10_P_177 : MP_10.{u} P_177 := fun h => SemiArtinianCenter.center h

/-! ### Matrix rings (`MP_2`) and Morita invariance (`MP_1`) — **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` has no record for `PROP_000177`). -/

/-- **`MP_2` for `PROP_000177` (semi-Artinian)**: `Mₙ(R)` is semi-Artinian whenever `R` is.
DART-unrecorded (`METAPROP_000002` has no record for `PROP_000177`).

Like `P_176`, `P_177` is a condition on the *lattice* `Ideal R` alone
(`DartLean.HasCoverAbove`), so the `MP_2` is two order isomorphisms plus one module fact:

* transport the hypothesis to the corner `S = E_{i₀i₀}Mₙ(R)E_{i₀i₀} ≅ R`
  (`Corner.matrixCornerEquiv`, via `P_177.well_defined`);
* `DartLean.hasCoverAbove_pi` — semi-Artinianity survives the free module `Sⁿ`.  Dually to the
  `P_176` argument, one coordinate suffices: for `N ≠ ⊤` some contraction `J k = ι_k⁻¹(N)` is
  proper (else every `e_k`, hence every element of `Sⁿ`, lies in `N`), and `N ⊔ ι_k(L)` is a cover
  of `N` for any cover `L ⋗ J k` in `Ideal S`;
* carry the conclusion back along `Corner.matrixIdealPiOrderIso`
  (`Ideal (Mₙ R) ≃o Submodule S (Sⁿ)`, `DartLean/Slop/Matrix/MatrixIdealPiOrderIso.lean`).

Note this is *not* the `MP_5` argument specialized: `Mₙ(R)` is not a product of rings, and
`Ideal.piOrderIso` has nothing to say here.  Classical content: the semi-Artinian modules are
closed under submodules, quotients, extensions and direct sums (Năstăsescu–Popescu, *Anneaux
semi-artiniens*, Bull. Soc. Math. France **96** (1968) 357–368; Năstăsescu–Van Oystaeyen,
*Dimensions of Ring Theory*, Ch. 4, Loewy series), so semi-Artinianity is Morita invariant — but
the proof below uses none of that theory. -/
@[dart_metaproperty]
theorem MP_2_P_177 : MP_2.{u} P_177 := by
  dsimp [MP_2, P_177, RingProperty.left]
  intro R _ n hn hR
  have i₀ : Fin n := ⟨0, hn⟩
  have hC : P_177.left (Corner.matrixUnit_idem (R := R) i₀).Corner :=
    P_177.well_defined (Corner.matrixCornerEquiv i₀).symm hR
  exact HasCoverAbove.of_orderIso (Corner.matrixIdealPiOrderIso i₀).symm
    (hasCoverAbove_pi n hC)

/-- **`MP_1` for `PROP_000177` (semi-Artinian)**: semi-Artinianity is a Morita invariant.
DART-unrecorded (`METAPROP_000001` has no record for `PROP_000177`).

Free from `MP_2_P_177` and `MP_8_P_177` via the generic bridge `MP_1_of_MP_2_and_MP_8`
(`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is a full idempotent corner of some
`Mₙ(R)`.  Classically this is the standard fact that the Loewy length / semi-Artinian condition is
a property of the module category — Năstăsescu, *Anneaux semi-artiniens*, Bull. Soc. Math. France
**96** (1968) 357–368; Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4. -/
@[dart_metaproperty]
theorem MP_1_P_177 : MP_1.{u} P_177 := MP_1_of_MP_2_and_MP_8 MP_2_P_177 MP_8_P_177

/-! ### Quotients (`MP_4`) — **TRUE**

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000177`).

**A quotient of a left semi-Artinian ring is left semi-Artinian.**  Classically: the semi-Artinian
modules form a *Serre subcategory* (closed under submodules, quotients and extensions), and
`R ⧸ I` as a left module over itself is the `R`-module `R ⧸ I`, a quotient of `_R R`; so if `_R R`
is semi-Artinian so is `_{R⧸I}(R ⧸ I)`.  Năstăsescu, *Anneaux semi-artiniens*, Bull. Soc. Math.
France **96** (1968) 357–368; Năstăsescu–Van Oystaeyen, *Dimensions of Ring Theory*, Ch. 4;
Stenström, *Rings of Quotients*, Ch. VIII.

In this repo `P_177.left R` is the purely order-theoretic `HasCoverAbove (Ideal R)` — "every
`N ≠ ⊤` has a cover above it".  Along a surjection `f : R ↠ S` the lattice `Ideal S` is
order-isomorphic to the **up-set** `{J : Ideal R | ker f ≤ J}` (`Ideal.relIsoOfSurjective`), and a
cover of `N` in `Ideal R` computed at some `N ≥ ker f` automatically lies in that up-set — the
whole interval `[N, M]` does.  So the condition, being about intervals *above* a given ideal, is
inherited verbatim.

Note the sharp contrast with `P_176` (semi-Noetherian, "every `N ≠ ⊥` has a maximal proper
subideal"), whose condition is about intervals *below* a given ideal: there the correspondence
gives no control, and `MP_4 P_176` is in fact **false** (Kaplansky's `F + A·1` with `A` a
`ℚ`-valued valuation domain — see `not_MP_4_P_176` in `P_176/MetaRefutations.lean`).
The `⊥`/`⊤` asymmetry of the quotient correspondence is exactly what separates the two cells.

The proof below is written with `Ideal.map`/`Ideal.comap` rather than through
`Ideal.relIsoOfSurjective`, to avoid needing a `CompleteLattice` instance on the subtype.
`MP_4`'s properness hypothesis `I ≠ ⊤` is not used (over the zero ring `Ideal` is a singleton, so
`N ≠ ⊤` is never satisfiable). -/
@[dart_metaproperty]
theorem MP_4_P_177 : MP_4 P_177 := by
  dsimp [MP_4, P_177, RingProperty.left]
  intro R _ I _ hR
  set f := I.ringCon.mk' with hfdef
  have hsurj : Function.Surjective f := I.ringCon.mk'_surjective
  intro N hN
  -- pull the ideal back to `R`
  have hNtop : Ideal.comap f N ≠ ⊤ := by
    intro hc
    refine hN ?_
    rw [← Ideal.map_comap_of_surjective f hsurj N, hc, Ideal.map_top]
  obtain ⟨M, hNM, hMne, hmin⟩ := hR (Ideal.comap f N) hNtop
  have hker : Ideal.comap f ⊥ ≤ M := le_trans (Ideal.comap_mono bot_le) hNM
  -- the pullback of the pushforward of `M` is `M` again, since `M ⊇ ker f`
  have hMM : Ideal.comap f (Ideal.map f M) = M := by
    rw [Ideal.comap_map_of_surjective f hsurj, sup_eq_left.mpr hker]
  refine ⟨Ideal.map f M, ?_, ?_, ?_⟩
  · calc N = Ideal.map f (Ideal.comap f N) := (Ideal.map_comap_of_surjective f hsurj N).symm
      _ ≤ Ideal.map f M := Ideal.map_mono hNM
  · intro hc
    exact hMne (by rw [← hMM, hc])
  · intro M' h1 h2
    have h1' : Ideal.comap f N ≤ Ideal.comap f M' := Ideal.comap_mono h1
    have h2' : Ideal.comap f M' ≤ M := hMM ▸ Ideal.comap_mono h2
    rcases hmin (Ideal.comap f M') h1' h2' with hc | hc
    · left
      rw [← Ideal.map_comap_of_surjective f hsurj M', hc,
        Ideal.map_comap_of_surjective f hsurj N]
    · right
      rw [← Ideal.map_comap_of_surjective f hsurj M', hc]

end DartLean
