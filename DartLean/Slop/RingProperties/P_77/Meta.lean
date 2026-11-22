module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Distributive.AzumayaExchange
public import DartLean.Slop.Products.PiIdealLattice
public import DartLean.Slop.Matrix.MatrixHereditary
public import DartLean.Slop.RingProperties.P_75.Meta
public import DartLean.Slop.NCAdicCompletion.Chain

@[expose] public section

universe u

namespace DartLean

/-!
DART records a single positive metaproperty for `PROP_000077` ("serial"): `METAPROP_000004`
(passes to quotient rings). This is a classical fact for serial rings (a homomorphic image of a
serial ring is again serial, since a complete set of orthogonal idempotents witnessing the
decomposition survives modulo any two-sided ideal, and a quotient of a uniserial module is
uniserial) — see e.g. R. B. Warfield Jr., *Serial rings and finitely presented modules*, J.
Algebra 37 (1975) 187–222, or G. Puninski, *Serial Rings*, Kluwer 2001, Ch. 2.

We identify `I.ringCon.Quotient` with `S := R ⧸ I.asIdeal` via
`TwoSidedIdeal.ringConQuotientRingEquiv` and, given the decomposition `(ι, f)` witnessing `P_77`
for `R`, push it forward along the quotient map `π : R →+* S` to `g i := (f i).map π`.

* `⨆ i, g i = ⊤` is immediate: `Ideal.map` preserves arbitrary sups (`Ideal.map_iSup`) and sends
  `⊤` to `⊤` (`Ideal.map_top`), unconditionally (no surjectivity of `π` needed).
* The chain condition on ideals `≤ g i` transfers *without* needing any idempotent argument:
  given `J K : Ideal S` with `J, K ≤ g i`, set `J' := J.comap π ⊓ f i` and `K' := K.comap π ⊓ f i`
  (both `≤ f i`, so comparable by hypothesis on `R`). One checks `J = J'.map π` (and likewise for
  `K`) using only `Ideal.map_comap_le` (unconditional) for `≤` and `J ≤ g i = (f i).map π` to pull
  each element of `J` back into `f i` for `≥`; comparability of `J'`, `K'` then pushes forward to
  `J`, `K` via `Ideal.map_mono`.
* `iSupIndep g` (independence of the pushed-forward family) is the only step that genuinely needs
  `I` to be *two-sided* (not just a left ideal). It runs through the "coordinate idempotents" of
  the decomposition, isolated as `Corner.exists_idempotent_of_iSupIndep`
  (`DartLean/Slop/Matrix/CornerMorita.lean`): right-multiplication by `e_i` is the `R`-linear projection
  of `R` onto `f i` along `⨆ j ≠ i, f j`, and it preserves `I.asIdeal` exactly because `I.asIdeal`
  is closed under right multiplication.
-/

@[dart_metaproperty]
theorem MP_4_P_77 : MP_4 P_77 := by
  dsimp [MP_4]
  intro R _ I hI h
  apply P_77.well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
  dsimp [P_77] at h ⊢
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  set π := Ideal.Quotient.mk I.asIdeal with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  refine ⟨ι, fun i => (f i).map π, ?_, ?_, ?_⟩
  · -- Independence of the pushed-forward family. This is the step that uses two-sidedness of `I`.
    rw [iSupIndep_def]
    intro i
    obtain ⟨e, hei, heh, -⟩ := Corner.exists_idempotent_of_iSupIndep f hindep hsup i
    have hmapsup : (⨆ j, ⨆ (_ : j ≠ i), Ideal.map π (f j))
        = Ideal.map π (⨆ j, ⨆ (_ : j ≠ i), f j) := by
      simp only [Ideal.map_iSup]
    rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [hmapsup] at hx'
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hx
    obtain ⟨b, hb, hab⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hx'
    -- `a - b ∈ ker π = I.asIdeal`, and right multiplication by `e` fixes `a`, kills `b`,
    -- and preserves `I.asIdeal` (this is exactly where `I` being two-sided is used).
    have hsub : a - b ∈ I.asIdeal := by
      rw [hπ] at hab
      exact Ideal.Quotient.eq.mp hab.symm
    have haeq : a = (a - b) * e := by rw [sub_mul, hei a ha, heh b hb, sub_zero]
    have haI : a ∈ I.asIdeal := haeq ▸ Ideal.mul_mem_right e _ hsub
    rw [hπ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr haI
  · rw [← Ideal.map_iSup, hsup, Ideal.map_top]
  · intro i J K hJ hK
    set J' := J.comap π ⊓ f i with hJ'def
    set K' := K.comap π ⊓ f i with hK'def
    have hJeq : J = J'.map π := by
      apply le_antisymm
      · intro x hxJ
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp (hJ hxJ)
        exact Ideal.mem_map_of_mem π (Submodule.mem_inf.mpr ⟨hxJ, ha⟩)
      · calc J'.map π ≤ (J.comap π).map π := Ideal.map_mono inf_le_left
          _ ≤ J := Ideal.map_comap_le
    have hKeq : K = K'.map π := by
      apply le_antisymm
      · intro x hxK
        obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp (hK hxK)
        exact Ideal.mem_map_of_mem π (Submodule.mem_inf.mpr ⟨hxK, ha⟩)
      · calc K'.map π ≤ (K.comap π).map π := Ideal.map_mono inf_le_left
          _ ≤ K := Ideal.map_comap_le
    rcases hchain i J' K' inf_le_right inf_le_right with hle | hle
    · left; rw [hJeq, hKeq]; exact Ideal.map_mono hle
    · right; rw [hJeq, hKeq]; exact Ideal.map_mono hle

/-! ### Corners (`MP_7`/`MP_8`) — **CLOSED**; the wall was Azumaya's exchange theorem

Both cells are now proved below (`MP_7_P_77`, and `MP_8_P_77` for free through `MP_8_of_MP_7`).
The two ingredients that used to be missing, for the record:

* *A cyclic uniserial module has a local endomorphism ring*, `Module.End`-free as
  `IsLocalRing he.Corner`: `Corner.isLocalRing_corner_of_chain` /
  `Corner.exists_isIdempotentElem_isLocalRing` ("a serial ring is semiperfect"), in
  `DartLean/Slop/Matrix/CornerMorita.lean`'s `UniserialCorner` section.
* **Azumaya's exchange theorem** — a decomposition into summands with local endomorphism rings
  complements an arbitrary direct summand (Anderson–Fuller, GTM **13**, Thm. 12.6; Facchini,
  *Module Theory*, Progress in Math. **167**, Thm. 2.12) — now
  `AzumayaExchange.exists_decomposition` in `DartLean/Slop/Distributive/AzumayaExchange.lean`:
  *a direct summand `Rd` of a serial ring is a direct sum of uniserial left ideals*.  It is
  carried out entirely inside `R` (no `Module.End`, no `ModuleCat`, no Krull–Schmidt): the
  exchange step `AzumayaExchange.exchange` uses locality of `c₀Rc₀` on
  `c₀ d c₀ + c₀ (1-d) c₀ = c₀` to rotate `c₀` into an idempotent `u` with `R = Ru ⊕ R(1-c₀)`,
  `Ru` uniserial, and `Ru ⊆ Rd` or `Ru ⊆ R(1-d)`; the induction then either splits `Ru` off `Rd`
  and recurses on `Rd(1-u)` with the shorter family, or transports a decomposition of
  `Rd(1-u) ≅ Rd` back along right multiplication (`AzumayaExchange.RmulEquiv`).

Facchini's weak Krull–Schmidt machinery for general uniserial modules (endomorphism rings with up
to two maximal ideals) is **not** needed: the summands of a serial *ring* are cyclic projective,
so their endomorphism rings are local and plain Azumaya applies.

The corner half of the argument never uses fullness — `Corner.cornerIdeal_spanIdeal`
(`(R·J) ∩ eRe = J`) holds for any idempotent — which is why `MP_7` and `MP_8` closed together. -/

/-- **`MP_7` for `PROP_000077` (serial)** — DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000077`).  *Every corner `eRe` of a left serial ring is left
serial*, for an arbitrary (not necessarily full) idempotent `e`.

The two halves of the proof:

* **The module-theoretic half** is `AzumayaExchange.exists_decomposition`
  (`DartLean/Slop/Distributive/AzumayaExchange.lean`), the ring-theoretic form of **Azumaya's exchange theorem**: a decomposition of `_R R` into
  uniserial left ideals complements the direct summand `Re`, so `Re = ⨁ⱼ U j` with each `U j`
  uniserial.  See that file for the argument; it needs no fullness and no `Module.End`.
* **The corner half** is the fullness-free lattice correspondence
  `Corner.cornerIdeal`/`Corner.spanIdeal`: `cornerIdeal he (U j) = U j ∩ eRe` spans `eRe`
  (truncate a decomposition of `q ∈ eRe` by `e`), stays independent (`cornerIdeal` preserves `⊓`
  and `⊥`), and stays uniserial (`Corner.cornerIdeal_spanIdeal`, `(R·J) ∩ eRe = J`, makes
  `J ↦ spanIdeal he J` an order embedding of the ideals below `cornerIdeal he (U j)` into the
  ideals below `U j`, and a subposet of a chain is a chain).

Classical content: serial rings are Morita invariant, and a direct summand of a serial module over
a serial ring is serial — Facchini, *Module Theory*, Progress in Math. **167**, Ch. 9 needs the
weak Krull–Schmidt theorem for that in general, but for a *ring* the summands are cyclic
projective, hence have local endomorphism rings (`Corner.isLocalRing_corner_of_chain`), and plain
Azumaya suffices (Anderson–Fuller, GTM **13**, Thm. 12.6). -/
@[dart_metaproperty]
theorem MP_7_P_77 : MP_7 P_77 := by
  classical
  dsimp [MP_7, P_77, RingProperty.left]
  intro R _ e he h
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  obtain ⟨U, hUind, hUsup, hUuni⟩ := AzumayaExchange.exists_decomposition f hindep hsup hchain he
  -- `Re = ⨁ⱼ U j` with each `U j` uniserial; cut everything down to the corner.
  have hUle : ∀ j, U j ≤ Ideal.span ({e} : Set R) := fun j => hUsup ▸ le_iSup U j
  refine ⟨ULift ℕ, fun j => Corner.cornerIdeal he (U j.down), ?_, ?_, ?_⟩
  · -- independence
    intro i
    have hle : (⨆ j, ⨆ (_ : j ≠ i), Corner.cornerIdeal he (U j.down)) ≤
        Corner.cornerIdeal he (⨆ k, ⨆ (_ : k ≠ i.down), U k) := by
      refine iSup_le fun j => iSup_le fun hj => Corner.cornerIdeal_mono he ?_
      exact le_iSup_of_le j.down (le_iSup_of_le (fun h => hj (ULift.down_injective h)) le_rfl)
    rw [Submodule.disjoint_def]
    intro q hq hq'
    have h0 : q.val = 0 :=
      (Submodule.disjoint_def.1 (hUind i.down)) q.val hq (hle hq')
    exact Corner.val_inj he h0
  · -- the family spans `eRe`
    refine eq_top_iff.2 fun q _ => ?_
    have hq : q.val ∈ ⨆ j, U j := by
      rw [hUsup]; exact Corner.coe_mem_span_singleton_e he q
    obtain ⟨cc, hcc⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' U q.val).mp hq
    rw [DFinsupp.sum] at hcc
    set φ : he.Corner →+ R := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ with hφ
    have hqeq : q = ∑ l ∈ cc.support, Corner.embed he ((cc l : R)) := by
      refine Corner.val_inj he ?_
      have hmap : (∑ l ∈ cc.support, Corner.embed he ((cc l : R))).val
          = ∑ l ∈ cc.support, e * (cc l : R) * e :=
        map_sum φ (fun l => Corner.embed he ((cc l : R))) cc.support
      rw [hmap]
      have hcoe : ∀ l ∈ cc.support, e * (cc l : R) * e = e * (cc l : R) := by
        intro l _
        rw [mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hUle l (cc l).property)]
      rw [Finset.sum_congr rfl hcoe, ← Finset.mul_sum, hcc, Corner.e_mul_coe he q]
    rw [hqeq]
    refine Submodule.sum_mem _ fun l _ => ?_
    refine Submodule.mem_iSup_of_mem (ULift.up l) ?_
    change e * (cc l : R) * e ∈ U l
    rw [mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hUle l (cc l).property)]
    exact (U l).mul_mem_left e (cc l).property
  · -- each summand is uniserial
    intro j J K hJ hK
    have hJ' : Corner.spanIdeal he J ≤ U j.down :=
      Ideal.span_le.2 (by rintro _ ⟨p, hp, rfl⟩; exact hJ hp)
    have hK' : Corner.spanIdeal he K ≤ U j.down :=
      Ideal.span_le.2 (by rintro _ ⟨p, hp, rfl⟩; exact hK hp)
    rcases hUuni j.down _ _ hJ' hK' with hle | hle
    · refine Or.inl ?_
      rw [← Corner.cornerIdeal_spanIdeal he J, ← Corner.cornerIdeal_spanIdeal he K]
      exact Corner.cornerIdeal_mono he hle
    · refine Or.inr ?_
      rw [← Corner.cornerIdeal_spanIdeal he J, ← Corner.cornerIdeal_spanIdeal he K]
      exact Corner.cornerIdeal_mono he hle

/-- **`MP_8` for `PROP_000077` (serial)** — DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000077`).  Immediate from `MP_7_P_77`: a full idempotent is in
particular an idempotent. -/
@[dart_metaproperty]
theorem MP_8_P_77 : MP_8 P_77 := MP_8_of_MP_7 MP_7_P_77

/-! ### Localizations (`MP_9`) -/

/-- **`MP_9` for `PROP_000077` (serial)** — DART-unrecorded (`METAPROP_000009` has no record for
`PROP_000077`).

`P_77` is spelled *entirely inside the ideal lattice* (`iSupIndep f`, `⨆ f i = ⊤`, and "any two
ideals below `f i` are comparable"), so it transports along any map of ideal lattices that
preserves `⊥`, `⊤`, arbitrary `⨆` and binary `⊓` and is *surjective*.  The extension map
`I ↦ I · S⁻¹R` is exactly such a map:

* `⨆`, `⊥`, `⊤`: it is a left adjoint (`Ideal.map_iSup`, `Ideal.map_bot`, `Ideal.map_top`);
* `⊓`: this is the one place flatness of `R → S⁻¹R` is used, and Mathlib packages it as
  `Submodule.localized'_inf` (the extension of an ideal *is* its localization as a module,
  `Submodule.localized'_eq_span`);
* surjectivity: every ideal of `S⁻¹R` is extended from its contraction
  (`IsLocalization.map_under`).

The decomposition `_R R = ⨁ f i` therefore extends to `⨁ (f i · S⁻¹R)`.  For the uniseriality
clause the contraction has to be *trimmed*: given `J, K ≤ f i · S⁻¹R`, apply `P_77 R` to
`J ∩ R ⊓ f i` and `K ∩ R ⊓ f i`, whose extensions are `J ⊓ (f i · S⁻¹R) = J` and `K` by
`⊓`-preservation.  ~30 lines, no hypothesis on `S`.

Classical content: a localization of a serial ring is serial — Eisenbud–Griffith, Pacific J. Math.
**37** (1971) 205–213; Warfield, *Serial rings and finitely presented modules*, J. Algebra **37**
(1975) 187–222; Nakayama, Ann. of Math. **42** (1941) 1–21. -/
@[dart_metaproperty]
theorem MP_9_P_77 : MP_9 P_77 := by
  dsimp [MP_9, P_77, RingProperty.left]
  intro R _ S _ h
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  have hloc : ∀ I : Ideal R,
      I.localized' (Localization S) S (Algebra.linearMap R (Localization S))
        = Ideal.map (algebraMap R (Localization S)) I := by
    intro I
    rw [Submodule.localized'_eq_span]
    rfl
  have hinf : ∀ I J : Ideal R,
      Ideal.map (algebraMap R (Localization S)) (I ⊓ J)
        = Ideal.map (algebraMap R (Localization S)) I ⊓
          Ideal.map (algebraMap R (Localization S)) J := by
    intro I J
    rw [← hloc, ← hloc, ← hloc, Submodule.localized'_inf]
  refine ⟨ι, fun i ↦ Ideal.map (algebraMap R (Localization S)) (f i), ?_, ?_, ?_⟩
  · intro i
    have hd := hindep i
    have hsup2 : Ideal.map (algebraMap R (Localization S)) (⨆ j, ⨆ (_ : j ≠ i), f j)
        = ⨆ j, ⨆ (_ : j ≠ i), Ideal.map (algebraMap R (Localization S)) (f j) := by
      rw [Ideal.map_iSup]
      exact iSup_congr fun j ↦ Ideal.map_iSup (f := algebraMap R (Localization S)) _
    rw [disjoint_iff] at hd ⊢
    rw [← hsup2, ← hinf, hd, Ideal.map_bot]
  · rw [← Ideal.map_iSup, hsup, Ideal.map_top]
  · intro i J K hJ hK
    have hJe : Ideal.map (algebraMap R (Localization S)) ((J.under R) ⊓ f i) = J := by
      rw [hinf, IsLocalization.map_under (M := S) (S := Localization S) J]
      exact inf_eq_left.mpr hJ
    have hKe : Ideal.map (algebraMap R (Localization S)) ((K.under R) ⊓ f i) = K := by
      rw [hinf, IsLocalization.map_under (M := S) (S := Localization S) K]
      exact inf_eq_left.mpr hK
    rcases hchain i ((J.under R) ⊓ f i) ((K.under R) ⊓ f i) inf_le_right inf_le_right with
      hle | hle
    · exact Or.inl (by rw [← hJe, ← hKe]; exact Ideal.map_mono hle)
    · exact Or.inr (by rw [← hJe, ← hKe]; exact Ideal.map_mono hle)

/-! ### Finite products (`MP_5`) — **TRUE**

DART-unrecorded (`METAPROP_000005` has no record for `PROP_000077`).

Unlike `P_76` (uniserial *ring*), being serial is **not** an indecomposability condition: a serial
decomposition of a product is obtained by taking the disjoint union of the factors' decompositions.
Concretely, the whole argument happens in the ideal lattice, which for a **finite** product is the
product lattice `∀ i, Ideal (R i)` (`PiIdeal.piIdealOrderIso`, `DartLean/Slop/Products/PiIdealLattice.lean`).
There, given serial decompositions `f i : κ i → Ideal (R i)`, the family indexed by `Σ i, κ i`
sending `⟨i, k⟩` to the tuple that is `f i k` in coordinate `i` and `⊥` elsewhere is again
independent, sups to `⊤`, and each of its members has a linearly ordered set of ideals below it —
because a tuple below `⟨i, k⟩`'s member is `⊥` off `i` and `≤ f i k` at `i`, so comparability is
decided in the single factor `R i`.

Everything then transports along the order isomorphism, exactly as in `P_77.well_defined`. -/
@[dart_metaproperty]
theorem MP_5_P_77 : MP_5.{u} P_77 := by
  classical
  dsimp [MP_5, P_77, RingProperty.left]
  intro ι _ _ R _ hR
  choose κ f hindep hsup hchain using hR
  set G : (Σ i : ι, κ i) → (∀ i, Ideal (R i)) :=
    fun p => Function.update (fun j => (⊥ : Ideal (R j))) p.1 (f p.1 p.2) with hG
  have hGself : ∀ (i : ι) (k : κ i), G ⟨i, k⟩ i = f i k := by intro i k; simp [hG]
  have hGne : ∀ (i j : ι) (k : κ i), j ≠ i → G ⟨i, k⟩ j = ⊥ := by
    intro i j k hji; simp [hG, hji]
  -- (a) the disjoint-union family sups to `⊤`, coordinatewise
  have hsupG : (⨆ p, G p) = ⊤ := by
    refine le_antisymm le_top fun j => ?_
    rw [Pi.top_apply, iSup_apply, ← hsup j]
    refine iSup_le fun k => ?_
    rw [← hGself j k]
    exact le_iSup (fun p => G p j) (⟨j, k⟩ : Σ i, κ i)
  -- (b) it is independent
  have hindepG : iSupIndep G := by
    rintro ⟨i, k⟩
    set H : (∀ j, Ideal (R j)) :=
      Function.update (fun j => (⊤ : Ideal (R j))) i (⨆ k', ⨆ (_ : k' ≠ k), f i k') with hH
    have hHself : H i = ⨆ k', ⨆ (_ : k' ≠ k), f i k' := by simp [hH]
    have hHne : ∀ j, j ≠ i → H j = ⊤ := by intro j hj; simp [hH, hj]
    have hle : (⨆ q, ⨆ (_ : q ≠ (⟨i, k⟩ : Σ i, κ i)), G q) ≤ H := by
      refine iSup_le ?_
      rintro ⟨i', k'⟩
      refine iSup_le fun hq => fun j => ?_
      by_cases hj : j = i
      · subst hj
        by_cases hi : i' = j
        · subst hi
          have hkk : k' ≠ k := fun h => hq (by rw [h])
          rw [hGself, hHself]
          exact le_iSup_of_le k' (le_iSup_of_le hkk le_rfl)
        · rw [hGne i' j k' (Ne.symm hi)]
          exact bot_le
      · rw [hHne j hj]
        exact le_top
    refine Disjoint.mono_right hle ?_
    rw [disjoint_iff]
    refine funext fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [Pi.inf_apply, Pi.bot_apply, hGself, hHself]
      exact disjoint_iff.mp (hindep j k)
    · rw [Pi.inf_apply, Pi.bot_apply, hGne i j k hj, bot_inf_eq]
  -- (c) each member has a linearly ordered set of tuples below it
  have hchainG : ∀ (p : Σ i : ι, κ i) (S T : ∀ i, Ideal (R i)),
      S ≤ G p → T ≤ G p → S ≤ T ∨ T ≤ S := by
    rintro ⟨i, k⟩ S T hS hT
    have hSi : S i ≤ f i k := by rw [← hGself i k]; exact hS i
    have hTi : T i ≤ f i k := by rw [← hGself i k]; exact hT i
    have hSb : ∀ j, j ≠ i → S j = ⊥ := fun j hj =>
      le_bot_iff.mp (by rw [← hGne i j k hj]; exact hS j)
    have hTb : ∀ j, j ≠ i → T j = ⊥ := fun j hj =>
      le_bot_iff.mp (by rw [← hGne i j k hj]; exact hT j)
    rcases hchain i k (S i) (T i) hSi hTi with h | h
    · refine Or.inl fun j => ?_
      by_cases hj : j = i
      · subst hj; exact h
      · rw [hSb j hj]; exact bot_le
    · refine Or.inr fun j => ?_
      by_cases hj : j = i
      · subst hj; exact h
      · rw [hTb j hj]; exact bot_le
  -- transport the decomposition back along the ideal-lattice order isomorphism
  set e := PiIdeal.piIdealOrderIso (R := R) with he
  refine ⟨Σ i : ι, κ i, fun p => e.symm (G p), hindepG.map_orderIso e.symm, ?_, ?_⟩
  · rw [← OrderIso.map_iSup, hsupG, OrderIso.map_top]
  · intro p J K hJ hK
    have hJ' : e J ≤ G p := by
      have := e.le_iff_le.mpr hJ
      rwa [e.apply_symm_apply] at this
    have hK' : e K ≤ G p := by
      have := e.le_iff_le.mpr hK
      rwa [e.apply_symm_apply] at this
    rcases hchainG p (e J) (e K) hJ' hK' with h | h
    · exact Or.inl (e.le_iff_le.mp h)
    · exact Or.inr (e.le_iff_le.mp h)

/-! ### Morita / matrix rings (`MP_1`/`MP_2`) — both **TRUE**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000077`).

Serial rings are Morita invariant; classically this is part of the structure theory of serial
rings (Nakayama, Ann. of Math. **42** (1941) 1–21; Warfield, *Serial rings and finitely presented
modules*, J. Algebra **37** (1975) 187–222, §1; Eisenbud–Griffith, Pacific J. Math. **37** (1971)
205–213; Puninski, *Serial Rings*, Kluwer 2001, Ch. 1 — "`R` serial ⟹ `Mₙ(R)` serial" is the
`Rⁿ = ⨁ᵢ,ₖ Uᵢ` observation formalized below).

`MP_7`/`MP_8` are already true above, so by `MP_1_of_MP_2_and_MP_8` the whole Morita column
reduces to the single `MP_2` question, and that question is *purely lattice-theoretic*: `P_77`'s
predicate mentions only `iSupIndep`, `⨆`, `⊤` and `≤` in `Ideal R`, so it is really a property of
the complete lattice `Ideal R` (`IsSerialLattice` below).  Two order isomorphisms then do all the
work:

* `Corner.submoduleOrderIso` at the full idempotent `e = E_{i₀i₀}` of `A = Mₙ(R)`, applied to the
  left regular module `M = A`, gives `Ideal A ≃o Submodule (eAe) ↥(e • A)`;
* `Corner.matrixSubEquiv` (`DartLean/Slop/Matrix/MatrixHereditary.lean`) identifies `e • A` with the free
  module `(eAe)ⁿ`, and `eAe ≃+* R` (`Corner.matrixCornerEquiv`).

So `Ideal (Mₙ R) ≃o Submodule S (Fin n → S)` for `S = eAe ≅ R`, and the only real content is
`IsSerialLattice.pi`: **a free module of finite rank over a serial ring has a serial submodule
lattice**, because `Sⁿ = ⨁_{k<n} ⨁_{i∈ι} (Uᵢ in coordinate k)` and each `Uᵢ` in a coordinate is
still uniserial. -/

/-- The purely order-theoretic content of `P_77`: the complete lattice `L` is an internal direct
sum of an independent family of *chains* (down-sets that are linearly ordered).  `P_77.left R` is
literally `IsSerialLattice (Ideal R)`. -/
def IsSerialLattice (L : Type u) [CompleteLattice L] : Prop :=
  ∃ (ι : Type u) (g : ι → L), iSupIndep g ∧ (⨆ i, g i) = ⊤ ∧
    ∀ (i : ι) (J K : L), J ≤ g i → K ≤ g i → J ≤ K ∨ K ≤ J

/-- Being a serial lattice transports along any order isomorphism. -/
theorem IsSerialLattice.of_orderIso {L L' : Type u} [CompleteLattice L] [CompleteLattice L']
    (h : IsSerialLattice L) (φ : L ≃o L') : IsSerialLattice L' := by
  obtain ⟨ι, g, hindep, hsup, hchain⟩ := h
  refine ⟨ι, fun i => φ (g i), hindep.map_orderIso φ, ?_, ?_⟩
  · rw [← OrderIso.map_iSup, hsup, OrderIso.map_top]
  · intro i J K hJ hK
    have hJ' : φ.symm J ≤ g i := by
      have := φ.symm.monotone hJ
      rwa [φ.symm_apply_apply] at this
    have hK' : φ.symm K ≤ g i := by
      have := φ.symm.monotone hK
      rwa [φ.symm_apply_apply] at this
    rcases hchain i _ _ hJ' hK' with hle | hle
    · exact Or.inl (φ.symm.le_iff_le.mp hle)
    · exact Or.inr (φ.symm.le_iff_le.mp hle)

section SerialPi

variable {S : Type u} [Ring S] {n : ℕ}

/-- Membership in the `k`-th coordinate copy of a left ideal `I` inside `Sⁿ`: the elements of
`Sⁿ` supported at `k` with `k`-th entry in `I`. -/
theorem mem_map_single {I : Ideal S} {k : Fin n} {x : Fin n → S} :
    x ∈ Submodule.map (LinearMap.single S (fun _ : Fin n => S) k) I ↔
      x k ∈ I ∧ ∀ j, j ≠ k → x j = 0 := by
  classical
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa using hy, fun j hj => by simp [LinearMap.single_apply, hj]⟩
  · rintro ⟨hxk, hx0⟩
    refine ⟨x k, hxk, ?_⟩
    funext j
    by_cases hj : j = k
    · subst hj; simp [LinearMap.single_apply]
    · simp [LinearMap.single_apply, hj, hx0 j hj]

/-- **A finite free module over a serial ring has a serial submodule lattice.**

If `_S S = ⨁_{i ∈ ι} Uᵢ` with each `Uᵢ` uniserial then `Sⁿ = ⨁_{(k,i) ∈ Fin n × ι} kᵗʰ copy of Uᵢ`,
and each summand is still uniserial: a submodule `J` below the `k`-th copy of `Uᵢ` is supported in
coordinate `k` (so `J ↦ πₖ(J)` is injective on such submodules and lands below `Uᵢ`), whence
comparability is decided in `Ideal S`.  Independence is proved by applying the projection `πₖ`:
the other summands contribute `⊥` from a different coordinate and `Uᵢ'` (`i' ≠ i`) from the same
one, so `πₖ` of the competing supremum lands in `⨆_{i' ≠ i} Uᵢ'`, which meets `Uᵢ` in `⊥`. -/
theorem IsSerialLattice.pi (h : IsSerialLattice (Ideal S)) (n : ℕ) :
    IsSerialLattice (Submodule S (Fin n → S)) := by
  classical
  obtain ⟨ι, f, hindep, hsup, hchain⟩ := h
  set g : ULift.{u} (Fin n) × ι → Submodule S (Fin n → S) :=
    fun p => Submodule.map (LinearMap.single S (fun _ : Fin n => S) p.1.down) (f p.2) with hg
  refine ⟨ULift.{u} (Fin n) × ι, g, ?_, ?_, ?_⟩
  · -- independence
    rintro ⟨k, i⟩
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨hxk, hx0⟩ := mem_map_single.mp hx
    have hle : (⨆ q, ⨆ (_ : q ≠ (⟨k, i⟩ : ULift.{u} (Fin n) × ι)), g q) ≤
        Submodule.comap (LinearMap.proj (R := S) (φ := fun _ : Fin n => S) k.down)
          (⨆ i', ⨆ (_ : i' ≠ i), f i') := by
      refine iSup_le ?_
      rintro ⟨k', i'⟩
      refine iSup_le fun hq => fun y hy => ?_
      simp only [Submodule.mem_comap, LinearMap.proj_apply]
      by_cases hk : k' = k
      · subst hk
        have hi' : i' ≠ i := fun hc => hq (by rw [hc])
        have hsub : f i' ≤ (⨆ i'', ⨆ (_ : i'' ≠ i), f i'') :=
          le_iSup_of_le i' (le_iSup_of_le hi' le_rfl)
        exact hsub (mem_map_single.mp hy).1
      · have hz : y k.down = 0 :=
          (mem_map_single.mp hy).2 k.down (fun hc => hk (ULift.down_injective hc.symm))
        rw [hz]
        exact Submodule.zero_mem _
    have hmem : x k.down ∈ f i ⊓ (⨆ i', ⨆ (_ : i' ≠ i), f i') := ⟨hxk, hle hx'⟩
    rw [disjoint_iff.mp (hindep i), Submodule.mem_bot] at hmem
    funext j
    by_cases hj : j = k.down
    · subst hj; exact hmem
    · exact hx0 j hj
  · -- the family spans `Sⁿ`
    refine le_antisymm le_top fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h1 : (Pi.single k (x k) : Fin n → S) ∈
        Submodule.map (LinearMap.single S (fun _ : Fin n => S) k) (⨆ i, f i) := by
      rw [hsup]
      exact ⟨x k, Submodule.mem_top, by simp [LinearMap.single_apply]⟩
    rw [Submodule.map_iSup] at h1
    exact iSup_le (fun i => le_iSup g (⟨ULift.up k, i⟩ : ULift.{u} (Fin n) × ι)) h1
  · -- each summand is uniserial
    rintro ⟨k, i⟩ J K hJ hK
    have hJm : ∀ x ∈ J, x k.down ∈ f i ∧ ∀ j, j ≠ k.down → x j = 0 :=
      fun x hx => mem_map_single.mp (hJ hx)
    have hKm : ∀ x ∈ K, x k.down ∈ f i ∧ ∀ j, j ≠ k.down → x j = 0 :=
      fun x hx => mem_map_single.mp (hK hx)
    have hJ' : Submodule.map (LinearMap.proj (R := S) (φ := fun _ : Fin n => S) k.down) J
        ≤ f i := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hJm x hx).1
    have hK' : Submodule.map (LinearMap.proj (R := S) (φ := fun _ : Fin n => S) k.down) K
        ≤ f i := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hKm x hx).1
    rcases hchain i _ _ hJ' hK' with hle | hle
    · refine Or.inl fun x hx => ?_
      obtain ⟨z, hz, hzk⟩ := hle ⟨x, hx, rfl⟩
      have hzeq : z = x := by
        funext j
        by_cases hj : j = k.down
        · subst hj; exact hzk
        · rw [(hKm z hz).2 j hj, (hJm x hx).2 j hj]
      rwa [hzeq] at hz
    · refine Or.inr fun x hx => ?_
      obtain ⟨z, hz, hzk⟩ := hle ⟨x, hx, rfl⟩
      have hzeq : z = x := by
        funext j
        by_cases hj : j = k.down
        · subst hj; exact hzk
        · rw [(hJm z hz).2 j hj, (hKm x hx).2 j hj]
      rwa [hzeq] at hz

end SerialPi

/-- **`MP_2` for `PROP_000077` (serial)** — DART-unrecorded.

`Mₙ(R)` is left serial whenever `R` is.  See the section docstring above for the route: transport
`P_77 R` to the corner `S = E_{i₀i₀}Mₙ(R)E_{i₀i₀} ≅ R` (`Corner.matrixCornerEquiv`), run
`IsSerialLattice.pi` to get a serial decomposition of `Submodule S (Sⁿ)`, and carry it back to
`Ideal (Mₙ R)` along `Corner.matrixSubEquiv` and `Corner.submoduleOrderIso`.

Classical content: serial rings are Morita invariant (Warfield, J. Algebra **37** (1975) 187–222;
Puninski, *Serial Rings*, Kluwer 2001, Ch. 1). -/
@[dart_metaproperty]
theorem MP_2_P_77 : MP_2.{u} P_77 := by
  classical
  dsimp [MP_2, P_77, RingProperty.left]
  intro R _ n hn hR
  have hC : (P_77).left (Corner.matrixUnit_idem (R := R) ⟨0, hn⟩).Corner :=
    P_77.well_defined (Corner.matrixCornerEquiv (R := R) ⟨0, hn⟩).symm hR
  exact ((IsSerialLattice.pi hC n).of_orderIso
      (Submodule.orderIsoMapComap
        (Corner.matrixSubEquiv (R := R) (⟨0, hn⟩ : Fin n))).symm).of_orderIso
    (Corner.submoduleOrderIso (Corner.matrixUnit_idem (R := R) ⟨0, hn⟩)
      (Corner.matrixUnit_full (R := R) ⟨0, hn⟩)).symm

/-- **`MP_1` for `PROP_000077` (serial)** — DART-unrecorded.

Being left serial is a Morita invariant.  Free from `MP_2_P_77` and `MP_8_P_77` via the generic
bridge `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`): a ring Morita equivalent to `R` is a
full idempotent corner of some `Mₙ(R)`.  Warfield, J. Algebra **37** (1975) 187–222; Puninski,
*Serial Rings*, Kluwer 2001, Ch. 1. -/
@[dart_metaproperty]
theorem MP_1_P_77 : MP_1.{u} P_77 := MP_1_of_MP_2_and_MP_8 MP_2_P_77 MP_8_P_77

/-! ### Adic completions (`MP_13`) -/

/-- **`MP_13` for `P_77`** (left serial ring), over noncommutative rings; DART-unrecorded.
The decomposition `R = ⨁ fᵢ` has coordinate idempotents `gᵢ` (`Corner.exists_idempotent_of_iSupIndep`:
`fᵢ = R gᵢ`, `gⱼ gᵢ = 0` for `j ≠ i`, `∑ gᵢ = 1`); their images `Gᵢ ∈ R̂` decompose
`R̂ = ⨁ R̂ Gᵢ`, and each `R̂ Gᵢ` is uniserial by `NCAdicCompletion.Chain.comparable`. -/
@[dart_metaproperty]
theorem MP_13_P_77 : MP_13.{u} P_77 := by
  intro R _ I _ _ hR
  obtain ⟨ι, f, hind, hsup, hch⟩ := hR
  classical
  choose g hgfix hgkill hgmem using Corner.exists_idempotent_of_iSupIndep f hind hsup
  have hidem : ∀ i, IsIdempotentElem (g i) := fun i ↦ hgfix i _ (hgmem i)
  have hkill : ∀ {i j}, j ≠ i → ∀ y ∈ f j, y * g i = 0 := fun {i j} hji y hy ↦
    hgkill i y (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hy))
  have hfspan : ∀ i, f i = Ideal.span {g i} := fun i ↦
    le_antisymm (fun y hy ↦ Ideal.mem_span_singleton'.mpr ⟨y, hgfix i y hy⟩)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hgmem i))
  -- `1 = ∑ gᵢ` over a finite set
  have h1 : (1 : R) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum f 1).mp hs
  have hgsum : ∑ i ∈ s, g i = 1 := by
    rw [← hμ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    calc g i = (∑ l ∈ s, (μ l : R)) * g i := by rw [hμ, one_mul]
      _ = (μ i : R) * g i := by
        rw [Finset.sum_mul, Finset.sum_eq_single i (fun l _ hli ↦ hkill hli _ (μ l).property)
          (fun h ↦ absurd hi h)]
      _ = μ i := hgfix i _ (μ i).property
  set G : ι → NCAdicCompletion I R := fun i ↦ NCAdicCompletion.ofRingHom I (g i) with hG
  have hGidem : ∀ i, IsIdempotentElem (G i) := fun i ↦ (hidem i).map _
  have hGfix : ∀ i, ∀ y ∈ Ideal.span {G i}, y * G i = y := fun i y hy ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [mul_assoc, (hGidem i).eq]
  refine ⟨ι, fun i ↦ Ideal.span {G i}, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    have hK : (⨆ j, ⨆ (_ : j ≠ i), Ideal.span {G j}) ≤
        LinearMap.ker (LinearMap.toSpanSingleton (NCAdicCompletion I R) _ (G i)) := by
      refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.toSpanSingleton_apply, smul_eq_mul, hG, ← map_mul,
        hkill hji _ (hgmem j), map_zero]
    have h0 : y * G i = 0 := hK hy'
    rw [← hGfix i y hy, h0]
  · refine (Ideal.eq_top_iff_one _).mpr ?_
    have : (1 : NCAdicCompletion I R) = ∑ i ∈ s, G i := by
      rw [hG, ← map_sum, hgsum, map_one]
    rw [this]
    exact Ideal.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)
  · have hchain : ∀ J K : Ideal R, J ≤ Ideal.span {g i} → K ≤ Ideal.span {g i} →
        J ≤ K ∨ K ≤ J := fun J K hJ hK ↦ hch i J K (hfspan i ▸ hJ) (hfspan i ▸ hK)
    exact NCAdicCompletion.Chain.chain_of_elements _ fun a ha b hb ↦
      NCAdicCompletion.Chain.comparable I (hidem i) hchain a b (hGfix i a ha) (hGfix i b hb)

end DartLean
