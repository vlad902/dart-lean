module

public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Matrix.Morita

@[expose] public section

namespace DartLean

/-!
# Metaproperties of `P_81` (Kasch)

DART records `METAPROP_000003` (subrings), `_4` (quotients), `_6` (arbitrary products), `_12`
(polynomial rings) and `_16` all **false** for `PROP_000081`, and records nothing for
`METAPROP_000007`/`METAPROP_000008` (corners) — nor, for that matter, for `METAPROP_000001`/`_2`.

This file supplies `MP_8`.  Classical background: **left Kasch is a Morita invariant** (Kasch,
*Modules and Rings*, LMS Monographs **17** (1982), §14; Nicholson–Yousif, *Quasi-Frobenius
Rings*, CUP Tracts **158**, §8.3, where the Kasch condition is characterised module-theoretically
as "`R` cogenerates every simple left `R`-module").  Only the corner leg is proved here.
-/

universe u

/-- **`MP_8` for `P_81` (Kasch).**  DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000081`).

Let `e` be a full idempotent of a left Kasch ring `R`, `Q = eRe`, and `N` a simple `Q`-module.
The proof runs the corner equivalence in both directions and then uses the socle-style atom
machinery:

1. `M := Corner.coind he N = Hom_Q(eR, N)` is the `R`-module matching `N`, with counit
   `Corner.subCoindEquiv : e • M ≃ₗ[Q] N`.
2. **`M` is a simple `R`-module.**  A nonzero `P ≤ M` has `e • P ≠ 0`
   (`Corner.subSubmodule_ne_bot`, fullness), so `e • P = e • M` by simplicity of `N` transported
   along `Submodule.orderIsoMapComap (Corner.subCoindEquiv he)`; and a submodule containing all
   of `e • M` is everything (`Corner.eq_top_of_sub_le`, fullness again — this is `1 = ∑ aᵢ e bᵢ`).
3. `R` Kasch gives a minimal left ideal `I` of `R` with `M ≃ₗ[R] I`.
4. `I` need not lie inside `Re`, but **fullness produces an isomorphic copy that does**:
   `Corner.exists_isAtom_le_span_singleton_equiv` right-translates `I` by some `aᵢ e` occurring in
   `1 = ∑ aᵢ e bᵢ`, which is injective on the simple module `I`, giving `T ≤ Re` with `I ≃ₗ[R] T`.
5. `K := T ∩ eRe` (`Corner.cornerIdeal`) satisfies `R·K = T` (`Corner.spanIdeal_cornerIdeal`,
   fullness), so `Corner.spanIdealEquiv` gives `e • T ≃ₗ[Q] K`.

Chaining `N ≃ e • M ≃ e • I ≃ e • T ≃ K` (each `e • (-)` step is `Corner.subCongr`, the corner
functor applied to an isomorphism) exhibits `N` as a minimal left ideal of `Q`; simplicity of `K`
is then read back off the chain with `IsSimpleModule.congr`, so the atom bookkeeping of step 4 is
not even needed downstream. -/
@[dart_metaproperty]
theorem MP_8_P_81 : MP_8 P_81 := by
  dsimp [MP_8, P_81, RingProperty.left]
  intro R _ e he hfull h N _ _ hN
  have := hN
  -- Step 1: the matching `R`-module.
  have hNnt : Nontrivial N := IsSimpleModule.nontrivial he.Corner N
  have hMnt : Nontrivial (Corner.coind he N) := by
    obtain ⟨x, y, hxy⟩ := hNnt
    refine ⟨(((Corner.subCoindEquiv he).symm x : ↥(Corner.sub he (Corner.coind he N))) :
        Corner.coind he N),
      (((Corner.subCoindEquiv he).symm y : ↥(Corner.sub he (Corner.coind he N))) :
        Corner.coind he N), fun hcon => hxy ?_⟩
    have h1 : (Corner.subCoindEquiv he).symm x = (Corner.subCoindEquiv he).symm y :=
      Subtype.ext hcon
    simpa using congrArg (Corner.subCoindEquiv he) h1
  -- Step 2: it is simple.
  have hMsimple : IsSimpleModule R (Corner.coind he N) := by
    have := hMnt
    have hnt : Nontrivial (Submodule R (Corner.coind he N)) := inferInstance
    have hso : IsSimpleOrder (Submodule R (Corner.coind he N)) := by
      refine IsSimpleOrder.of_forall_eq_top fun P hP => ?_
      have hsub : Corner.subSubmodule he P ≠ ⊥ := Corner.subSubmodule_ne_bot he hfull hP
      set iso := Submodule.orderIsoMapComap (Corner.subCoindEquiv he (N := N)) with hiso
      have htop : Corner.subSubmodule he P = ⊤ := by
        rcases hN.toIsSimpleOrder.eq_bot_or_eq_top
            (iso (Corner.subSubmodule he P)) with hb | ht
        · exact absurd (iso.injective (by rw [hb, iso.map_bot])) hsub
        · exact iso.injective (by rw [ht, iso.map_top])
      refine Corner.eq_top_of_sub_le he hfull P fun x hx => ?_
      have hmem : (⟨x, hx⟩ : ↥(Corner.sub he (Corner.coind he N))) ∈
          Corner.subSubmodule he P := by
        rw [htop]; trivial
      exact hmem
    exact ⟨⟩
  -- Step 3: apply the Kasch property of `R`.
  obtain ⟨I, hIsimple, ⟨g⟩⟩ := h (Corner.coind he N) hMsimple
  -- Step 4: move `I` inside `Re`.
  obtain ⟨T, -, hTle, ⟨gIT⟩⟩ :=
    Corner.exists_isAtom_le_span_singleton_equiv hfull (isSimpleModule_iff_isAtom.mp hIsimple)
  -- Step 5: cut `T` down to a left ideal of the corner.
  set K : Ideal he.Corner := Corner.cornerIdeal he T with hK
  have hTK : Corner.spanIdeal he K = T := Corner.spanIdeal_cornerIdeal he hfull hTle
  -- Chain the equivalences.
  have chain : N ≃ₗ[he.Corner] ↥K :=
    ((Corner.subCoindEquiv he (N := N)).symm.trans
      ((Corner.subCongr he g).trans
        ((Corner.subCongr he gIT).trans
          ((Corner.subCongr he (LinearEquiv.ofEq T (Corner.spanIdeal he K) hTK.symm)).trans
            (Corner.spanIdealEquiv he K)))))
  exact ⟨K, IsSimpleModule.congr chain.symm, ⟨chain⟩⟩

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000081`).

Both directions go through the **annihilator form of the Kasch condition**: `R` is left Kasch iff
every maximal left ideal `m` has `r.ann(m) ≠ 0`.  The `⟸` half is already in the repo
(`p81_left_of_forall_isMaximal_ann`, `DartLean/Slop/ChainConditions/PFSymmetry.lean`, Nicholson–Yousif Prop. 1.44
(3)⇒(1)); `P81.forall_isMaximal_ann_of_p81` below supplies the converse, whose witness is the
image of the class of `1` under an embedding `R ⧸ m ↪ R`.

In this form the product question becomes elementary.

* **`MP_5` is TRUE.**  A maximal left ideal `m` of a *finite* product satisfies `m = ∏ᵢ proj m i`
  (`PiIdeal.pi_proj_eq`), so some coordinate `proj m i` is proper, and it is then maximal: for
  `proj m i < b` the ideal `m ⊔ singleI i b` strictly contains `m`, hence is `⊤`, and projecting
  back gives `b = ⊤`.  A right annihilator `a ≠ 0` of `proj m i` lifts to `Pi.single i a`.
* **`MP_6` is FALSE**, and the reason is the classical one: the simple modules of `∏_ℕ 𝔽₂` are the
  quotients by its maximal ideals, which correspond to **ultrafilters** on `ℕ`, whereas its
  minimal left ideals correspond only to the *principal* ones.  Concretely, any maximal ideal `m`
  containing the finitely supported tuples has `r.ann(m) = 0`: an annihilator `a` would have to
  satisfy `Pi.single k 1 * a = 0` for every `k`, i.e. `a = 0`.  This is the same
  "`Spec` of an infinite product is not the disjoint union" phenomenon recorded throughout the
  `MP_11` cells. -/

namespace P81

/-- **The converse of `p81_left_of_forall_isMaximal_ann`**: a left Kasch ring has a nonzero right
annihilator for each of its maximal left ideals.  The witness is the image of the class of `1`
under the embedding `R ⧸ m ↪ R` supplied by the Kasch condition. -/
theorem forall_isMaximal_ann_of_p81 {R : Type u} [Ring R] (h : P_81.left R)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0 := by
  have hsimple : IsSimpleModule R (R ⧸ m) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm)
  obtain ⟨I, hI, ⟨f⟩⟩ := h (R ⧸ m) hsimple
  refine ⟨(f (Submodule.Quotient.mk 1) : R), ?_, ?_⟩
  · intro hzero
    have h0 : f (Submodule.Quotient.mk (1 : R)) = 0 := Subtype.ext hzero
    have h1 : (Submodule.Quotient.mk (1 : R) : R ⧸ m) = 0 :=
      f.injective (by rw [h0, map_zero])
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · intro x hx
    have hzero : f (Submodule.Quotient.mk x) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
    have hmul : x • f (Submodule.Quotient.mk (1 : R)) = f (Submodule.Quotient.mk x) := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul]
      simp
    simpa using congrArg Subtype.val (hmul.trans hzero)

variable {ι : Type u} {R : ι → Type u} [∀ i, Ring (R i)]

/-- Some coordinate of a proper ideal of a **finite** product is proper. -/
theorem exists_proj_ne_top [Finite ι] {m : Ideal (∀ i, R i)} (hm : m ≠ ⊤) :
    ∃ i, PiIdeal.proj m i ≠ ⊤ := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  refine hm (le_antisymm le_top fun x _ => ?_)
  rw [← PiIdeal.pi_proj_eq m]
  exact (Ideal.mem_pi _ _).mpr fun i => by rw [hcon i]; exact Submodule.mem_top

/-- A proper coordinate of a **maximal** ideal of a finite product is itself maximal. -/
theorem isMaximal_proj [Finite ι] {m : Ideal (∀ i, R i)} (hm : m.IsMaximal) {i : ι}
    (hi : PiIdeal.proj m i ≠ ⊤) : (PiIdeal.proj m i).IsMaximal := by
  classical
  refine Ideal.isMaximal_def.mpr ⟨hi, fun b hb => ?_⟩
  obtain ⟨y, hyb, hym⟩ := IsConcreteLE.exists_of_lt hb
  have hlt : m < m ⊔ PiSocle.singleI i b := by
    refine lt_of_le_of_ne le_sup_left fun heq => hym ?_
    have hmem : (Pi.single i y : ∀ j, R j) ∈ m := by
      rw [heq]
      exact Submodule.mem_sup_right (PiSocle.piSingle_mem_singleI hyb)
    exact PiIdeal.mem_proj_iff.mpr ⟨_, hmem, by simp⟩
  have htop : m ⊔ PiSocle.singleI i b = ⊤ := (Ideal.isMaximal_def.mp hm).2 _ hlt
  have h1 : Ideal.map (Pi.evalRingHom R i) m
      ⊔ Ideal.map (Pi.evalRingHom R i) (PiSocle.singleI (R := R) i b) = ⊤ := by
    rw [← Ideal.map_sup, htop, Ideal.map_top]
  have h2 : Ideal.map (Pi.evalRingHom R i) (PiSocle.singleI (R := R) i b) = b :=
    PiSocle.proj_singleI i b
  have h3 : Ideal.map (Pi.evalRingHom R i) m ≤ b := le_of_lt hb
  rw [h2, sup_eq_right.mpr h3] at h1
  exact h1

end P81

/-- **`MP_5` is TRUE for `P_81`.**  A maximal left ideal of a finite product is maximal in exactly
one coordinate, and a right annihilator there lifts through `Pi.single`. -/
@[dart_metaproperty]
theorem MP_5_P_81 : MP_5.{u} P_81 := by
  dsimp [MP_5, RingProperty.left]
  intro ι _ _ R _ hR
  classical
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨i, hi⟩ := P81.exists_proj_ne_top hm.ne_top
  obtain ⟨a, ha0, hann⟩ :=
    P81.forall_isMaximal_ann_of_p81 (hR i) _ (P81.isMaximal_proj hm hi)
  refine ⟨Pi.single i a, fun hzero => ha0 (by simpa using congrFun hzero i), fun x hx => ?_⟩
  funext j
  by_cases hj : j = i
  · rw [hj]
    simpa using hann (x i) (PiIdeal.mem_proj_iff.mpr ⟨x, hx, rfl⟩)
  · simp [hj]

/-- **`∏_ℕ 𝔽₂` is not Kasch.**  Any maximal ideal containing the finitely supported tuples has
zero right annihilator, because `Pi.single k 1 * a = 0` for every `k` forces `a = 0`.  Such a
maximal ideal exists because `1` is not finitely supported; it is a non-principal ultrafilter on
`ℕ`, and the corresponding simple module embeds in no minimal left ideal. -/
theorem not_P_81_piBooleanWitness : ¬ P_81.left PiBooleanWitness.{u} := by
  classical
  intro h
  set B : Ideal PiBooleanWitness.{u} :=
    PiSocle.finsuppIdeal (R := fun _ : BoolIndex.{u} => F2Witness.{u}) with hB
  have hBne : B ≠ ⊤ := by
    intro htop
    have hone : (1 : PiBooleanWitness.{u}) ∈ B := htop ▸ Submodule.mem_top
    have hfin : ({k : BoolIndex.{u} | (1 : PiBooleanWitness.{u}) k ≠ 0}).Finite := hone
    exact Set.infinite_univ (α := BoolIndex.{u}) (hfin.subset fun k _ => by simp)
  obtain ⟨m, hm, hBm⟩ := Ideal.exists_le_maximal B hBne
  obtain ⟨a, ha0, hann⟩ := P81.forall_isMaximal_ann_of_p81 h m hm
  refine ha0 (funext fun k => ?_)
  have hsingle : (Pi.single k (1 : F2Witness.{u}) : PiBooleanWitness.{u}) ∈ B := by
    refine (Set.finite_singleton k).subset fun l hl => ?_
    rw [Set.mem_singleton_iff]
    by_contra hcon
    exact hl (by simp [hcon])
  have := congrFun (hann _ (hBm hsingle)) k
  simpa using this

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000081`).  **Both are TRUE.**

**The literature is unambiguous.**  Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts **158**,
§5.5, p. 116 (the paragraph immediately preceding Theorem 5.47) states: *"We remind the reader
that 'right Kasch' is a Morita invariant (a ring `R` is right Kasch if and only if every
semisimple right `R`-module embeds in a projective right module)."*  The proof of Theorem 5.47
itself uses the matrix case explicitly ("Write `S = Mₙ(R)` … `S` … is right Kasch").  The same
book's Lemma 3.19 / Theorem 3.20 carry out the parallel `Mₙ(R)`-and-corner computation for the
neighbouring socle conditions.  (What is *famously* **not** a Morita invariant is right
**P-injectivity** — same book, §5.5, p. 109 and the discussion around it — which is presumably
the source of any contrary recollection about Kasch.)

The reformulation quoted by N&Y is exactly why the property is Morita invariant: under an
equivalence with progenerator `P`, `Hom(S, R) ≠ 0` for simple `S` becomes `Hom(FS, P) ≠ 0`; and
`P` is a summand of a finite power of the regular module and vice versa, so the two conditions
"detected by `P`" and "detected by the regular module" agree.

**`MP_2` in Lean** runs the corner equivalence *backwards*, exactly as
`Corner.injective_matrix_of_index` does for `P_80`:

* `E_{i₀i₀}` is a **full** idempotent of `A = Mₙ(R)` with corner `≅ R` (`Corner.matrixUnit_full`,
  `Corner.matrixCornerEquiv`), so it suffices to prove `P81.p81_of_corner`: *if the corner `eAe`
  of a full idempotent is left Kasch, so is `A`*.
* `P81.sub_isSimpleModule`: the corner functor `M ↦ e • M` sends a simple `A`-module to a simple
  `eAe`-module.  Nontriviality is `Corner.eq_of_smul_eq`; for the lattice half, given a nonzero
  `eAe`-submodule `P ≤ e • M`, the set `W = {y ∈ M | ∀ t, (e t) • y ∈ P}` is an `A`-submodule
  containing `P` (because `(e t) • p = (e t e) • p` for `p ∈ e • M`, and `e t e ∈ eAe`), so
  simplicity of `M` forces `W = ⊤`, and `t = 1` then gives `P = ⊤`.
* The corner ring's Kasch condition yields a minimal left ideal `K ≤ eAe` with `e • M ≃ K`, and
  `Corner.spanIdealEquiv` identifies `K` with `e • (A·K)`; **fullness of the corner functor**
  (`Corner.functor_full` + `Corner.functor_faithful`, via `Functor.preimageIso`) lifts the
  resulting `eAe`-isomorphism `e • M ≃ e • (A·K)` to an `A`-isomorphism `M ≃ A·K`, exhibiting `M`
  inside `A`.  Simplicity of `A·K` is read back off that isomorphism.

`MP_1` is then free from `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) together with
`MP_8_P_81` above. -/

namespace P81

open Corner

/-- **The corner functor preserves simplicity.**  If `e` is a *full* idempotent of `A` and `M` is
a simple `A`-module then `e • M` is a simple `eAe`-module (Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP Tracts **158**, proof of Lemma 3.19; Anderson–Fuller, GTM **13**,
§21). -/
theorem sub_isSimpleModule {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span ({e} : Set A) = ⊤)
    {M : Type u} [AddCommGroup M] [Module A M] (hM : IsSimpleModule A M) :
    IsSimpleModule he.Corner ↥(sub he M) := by
  classical
  have hMnt : Nontrivial M := IsSimpleModule.nontrivial A M
  -- `e • M ≠ 0`.
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨t₀, ht₀⟩ : ∃ t : A, (e * t) • x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (eq_of_smul_eq hfull fun t => by rw [hcon t, smul_zero])
  have hnt : Nontrivial ↥(sub he M) :=
    ⟨⟨toSub he t₀ x, 0, fun h => ht₀ (by simpa using congrArg Subtype.val h)⟩⟩
  have hntl : Nontrivial (Submodule he.Corner ↥(sub he M)) := inferInstance
  have hso : IsSimpleOrder (Submodule he.Corner ↥(sub he M)) := by
    refine IsSimpleOrder.of_forall_eq_top fun P hP => ?_
    -- `P` pulled back: the elements of `M` all of whose `e`-components lie in `P`.
    let W : Submodule A M :=
      { carrier := {y : M | ∀ t : A, toSub he t y ∈ P}
        zero_mem' := fun t => by
          rw [show toSub he t (0 : M) = 0 from map_zero (toSubHom he t)]
          exact P.zero_mem
        add_mem' := fun {y y'} hy hy' t => by
          rw [show toSub he t (y + y') = toSub he t y + toSub he t y' from
            map_add (toSubHom he t) y y']
          exact P.add_mem (hy t) (hy' t)
        smul_mem' := fun a y hy t => by
          rw [show toSub he t (a • y) = toSub he (t * a) y from
            Subtype.ext (by rw [toSub_val, toSub_val, smul_smul, mul_assoc])]
          exact hy (t * a) }
    -- Every element of `P` lies in `W`, because `(e t) • p = (e t e) • p` there.
    have hPW : ∀ p : ↥(sub he M), p ∈ P → (p : M) ∈ W := by
      intro p hp t
      have hcalc : toSub he t (p : M) = proj he t • p := by
        refine Subtype.ext ?_
        rw [toSub_val, sub_smul_val, proj_val]
        conv_lhs => rw [← p.property]
        rw [smul_smul, mul_assoc]
      rw [hcalc]
      exact P.smul_mem _ hp
    -- The `A`-span of `P` is nonzero, hence everything, hence `W = ⊤`.
    obtain ⟨p, hpP, hp0⟩ := (Submodule.ne_bot_iff P).mp hP
    set X : Submodule A M := Submodule.span A (Subtype.val '' (P : Set ↥(sub he M))) with hX
    have hXne : X ≠ ⊥ := by
      intro hbot
      refine hp0 (Subtype.ext ?_)
      have : (p : M) ∈ X := Submodule.subset_span ⟨p, hpP, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact this
    have hXtop : X = ⊤ := (hM.toIsSimpleOrder.eq_bot_or_eq_top X).resolve_left hXne
    have hXW : X ≤ W := by
      rw [hX, Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      exact hPW q hq
    have hWtop : W = ⊤ := eq_top_iff.mpr (hXtop ▸ hXW)
    -- Reading `t = 1` off `W = ⊤` gives `P = ⊤`.
    refine eq_top_iff.mpr fun y _ => ?_
    have hy : (y : M) ∈ W := hWtop ▸ Submodule.mem_top
    have h1 : toSub he 1 (y : M) = y := Subtype.ext (by rw [toSub_val, mul_one]; exact y.property)
    exact h1 ▸ hy 1
  exact ⟨⟩

/-- **Reverse transfer of the Kasch condition along a full idempotent.**  If the corner `eAe` of a
full idempotent `e` of `A` is left Kasch, so is `A`.  (Nicholson–Yousif, *Quasi-Frobenius Rings*,
CUP Tracts **158**, §5.5 p. 116; Anderson–Fuller, GTM **13**, §§21–22.) -/
theorem p81_of_corner {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span ({e} : Set A) = ⊤)
    (hQ : P_81.left he.Corner) : P_81.left A := by
  intro M _ _ hM
  have := hM
  have hNsimple : IsSimpleModule he.Corner ↥(sub he M) := sub_isSimpleModule he hfull hM
  obtain ⟨K, hK, ⟨gK⟩⟩ := hQ ↥(sub he M) hNsimple
  set I : Ideal A := spanIdeal he K with hI
  let chain : ↥(sub he M) ≃ₗ[he.Corner] ↥(sub he ↥I) :=
    gK.trans (spanIdealEquiv he K).symm
  have hFull : (functor he).Full := functor_full he hfull
  have hFaith : (functor he).Faithful := functor_faithful he hfull
  let iso : ModuleCat.of A M ≅ ModuleCat.of A ↥I :=
    (functor he).preimageIso (X := ModuleCat.of A M) (Y := ModuleCat.of A ↥I)
      chain.toModuleIso
  exact ⟨I, IsSimpleModule.congr (iso.toLinearEquiv.symm), ⟨iso.toLinearEquiv⟩⟩

end P81

/-- **`MP_2` is TRUE for `P_81`**: `Mₙ(R)` is left Kasch whenever `R` is.  DART-unrecorded
(`METAPROP_000002` has no record for `PROP_000081`).
(Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts **158**, §5.5, p. 116 and Thm. 5.47.) -/
@[dart_metaproperty]
theorem MP_2_P_81 : MP_2 P_81 := by
  dsimp [MP_2]
  intro R _ n hn hR
  refine P81.p81_of_corner (Corner.matrixUnit_idem (R := R) ⟨0, hn⟩)
    (Corner.matrixUnit_full ⟨0, hn⟩) ?_
  exact P_81.well_defined (Corner.matrixCornerEquiv (R := R) ⟨0, hn⟩).symm hR

/-- **`MP_1` is TRUE for `P_81`**: left Kasch is a Morita invariant.  DART-unrecorded
(`METAPROP_000001` has no record for `PROP_000081`).  Immediate
from `MP_2_P_81` and `MP_8_P_81` via `MP_1_of_MP_2_and_MP_8`.  (Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP Tracts **158**, §5.5, p. 116.) -/
@[dart_metaproperty]
theorem MP_1_P_81 : MP_1 P_81 :=
  MP_1_of_MP_2_and_MP_8 MP_2_P_81 MP_8_P_81

end DartLean
