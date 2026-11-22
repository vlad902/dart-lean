module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_189.Def
public import DartLean.Slop.RingProperties.P_17.Def
public import Mathlib.Algebra.Algebra.Pi
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Regular.ArtinianStronglyPiRegular
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_189.Hereditary
public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.Rings.R_189.CohnPathPrimitive
public import DartLean.Slop.Rings.R_189.CSP

@[expose] public section

/-! # `R_189`: ring-property facts

Proofs of `P_m` facts about `R_189` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000189` is a prime ring (`PROP_000009`)

DART records `PROP_000009` as **true** for `RING_000189`, citing Abrams–Bell–Rangaswamy,
*On prime nonprimitive von Neumann regular algebras*, Trans. Amer. Math. Soc. **366** (2014)
2375–2392: their Theorem 2.4 says `L_K(E)` is prime iff `E` is *downward directed*, their
Proposition 6.3 observes that `E_{F(X)}` is downward directed (the union of two finite sets is
finite), and their Lemma 6.7(1) transports primeness to the unitization, which is the ring here.

The proof given here is the one in `DartLean.Slop.FreeAlgebra.CohnPathAlgebra`
(`CohnPath.prime_of_strongDD`), run on the normal form of `R_189`.  It needs downward
directedness in the reinforced form `StrongDD`: any two vertices have a common successor
*one edge away on each side*, with both connecting edges chosen outside any prescribed finite
set.  For `E_{F(ℝ)}` that is immediate: given `A₀, A₂ ∈ F(ℝ)`, the vertex `A₀ ∪ A₂ ∪ {x}` works
for every `x ∉ A₀ ∪ A₂`, and distinct `x` give distinct edges, so all but finitely many `x` avoid
any finite set of edges.

(The reinforcement is not cosmetic.  A Cohn path algebra of a downward directed graph need *not*
be prime — for the one-edge graph `u → v` it is `M₂(K) ⊕ K`.  What rules that out here is that
every vertex of `E_{F(ℝ)}` is an infinite emitter, which is also exactly why `(CK2)` is vacuous
and the Cohn and Leavitt path algebras of `E_{F(ℝ)}` coincide.)
-/

namespace R_189

open CohnPath

/-- `E_{F(ℝ)}` is strongly downward directed: `A₀ ∪ A₂ ∪ {x}` is a common successor of `A₀` and
`A₂` one edge away on each side, and distinct `x ∉ A₀ ∪ A₂` give distinct edges, so the two edges
can be chosen outside any finite set. -/
theorem strongDD_189 : CohnPath.StrongDD src189 rng189 := by
  classical
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  intro w₀ w₂ s
  set base : Finset ℝ := w₀.val ∪ w₂.val with hbase
  set F : ℝ → Finset ℝ := fun x => insert x base with hF
  have hFinj : Set.InjOn F ((base : Set ℝ)ᶜ) := by
    intro x hx y _ hxy
    have hxmem : x ∈ F y := by rw [← hxy]; simp [hF]
    rw [hF] at hxmem
    simp only [Finset.mem_insert] at hxmem
    rcases hxmem with h | h
    · exact h
    · exact absurd h hx
  have hbad1 : {e : Edge189 | [e] ∈ s}.Finite := by
    have himg : ((fun e : Edge189 => [e]) '' {e | [e] ∈ s}).Finite :=
      s.finite_toSet.subset (by rintro _ ⟨e, he, rfl⟩; exact he)
    exact Set.Finite.of_finite_image himg (fun a _ b _ h => by simpa using h)
  set BadSets : Set (Finset ℝ) := (fun e : Edge189 => (rng189 e).val) '' {e | [e] ∈ s} with hBad
  have hBadFin : BadSets.Finite := hbad1.image _
  set Sbad : Set ℝ := ((base : Set ℝ)ᶜ) ∩ F ⁻¹' BadSets with hSbad
  have hSbadFin : Sbad.Finite := by
    refine Set.Finite.of_finite_image (hBadFin.subset ?_) (hFinj.mono Set.inter_subset_left)
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have hinf : ((base : Set ℝ)ᶜ \ Sbad).Infinite :=
    (Set.Finite.infinite_compl base.finite_toSet).sdiff hSbadFin
  obtain ⟨x, hx⟩ := hinf.nonempty
  have hxb : x ∉ base := hx.1
  have hFx : F x ∉ BadSets := fun hc => hx.2 ⟨hx.1, hc⟩
  have hxF : x ∈ F x := by simp [hF]
  have hne : (F x).Nonempty := ⟨x, hxF⟩
  have hsub0 : (w₀.val : Finset ℝ) ⊆ F x := by
    intro y hy; rw [hF]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
  have hsub2 : (w₂.val : Finset ℝ) ⊆ F x := by
    intro y hy; rw [hF]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)
  have hss0 : (w₀.val : Finset ℝ) ⊂ F x :=
    (Finset.ssubset_iff_of_subset hsub0).2
      ⟨x, hxF, fun h => hxb (by rw [hbase]; exact Finset.mem_union_left _ h)⟩
  have hss2 : (w₂.val : Finset ℝ) ⊂ F x :=
    (Finset.ssubset_iff_of_subset hsub2).2
      ⟨x, hxF, fun h => hxb (by rw [hbase]; exact Finset.mem_union_right _ h)⟩
  refine ⟨⟨(w₀, ⟨F x, hne⟩), hss0⟩, ⟨(w₂, ⟨F x, hne⟩), hss2⟩, rfl, rfl, rfl, ?_, ?_⟩
  · exact fun hmem => hFx ⟨_, hmem, rfl⟩
  · exact fun hmem => hFx ⟨_, hmem, rfl⟩

/-- **`RING_000189` is prime** (`PROP_000009`, `has_on_left = true`). -/
@[dart_ring_property]
theorem P_9_R_189 : P_9 R_189 := by
  dsimp [P_9]
  intro a b hab
  exact CohnPath.prime_of_strongDD S189 rep189 rep189_pv rep189_pe rep189_ps
    adjoin_gens_eq_top strongDD_189 a b hab

end R_189

end

section

/-! ### The separating representation of `RING_000189`

`R_189` is defined as a `RingQuot`, so a priori every generator could die.  We separate the
singleton vertices with an explicit representation

`Ψ : R_189 →ₐ[ℚ] (ℝ → ℚ)`,  `vert v ↦ (fun x => if v.1 = {x} then 1 else 0)`,
`edge e, star e ↦ 0`.

This respects all eight relations.  The only non-vacuous check is `(CK1)` `e* · e = r(e)`, whose
left side is `0`: it holds because in `E_{F(ℝ)}` an edge goes from `s₁` to `s₂` only when
`s₁ ⊊ s₂` with `s₁` nonempty, so **the range of an edge always has at least two elements** and is
never a singleton — equivalently, singleton vertices are exactly the sources of the graph and
receive no edges.  Under `Ψ`, `mk189 (vert ⟨{x}, _⟩)` is the indicator of `x`, which is nonzero. -/

namespace R_189

/-- The separating representation on `ℝ → ℚ`: a singleton vertex `{x}` goes to the indicator of
`x`, every other generator goes to `0`. -/
noncomputable def sepGen : Gen189 → (ℝ → ℚ)
  | .vert v => fun x => if v.val = ({x} : Finset ℝ) then 1 else 0
  | .edge _ => 0
  | .star _ => 0

/-- The range of an edge of `E_{F(ℝ)}` is never a singleton: it strictly contains a nonempty
finite set, so it has at least two elements. -/
theorem rng_ne_singleton (e : Edge189) (x : ℝ) : (rng189 e).val ≠ ({x} : Finset ℝ) := by
  intro hx
  have hss : (src189 e).val ⊂ (rng189 e).val := e.property
  have h1 : 1 ≤ (src189 e).val.card := Finset.card_pos.2 (src189 e).property
  have h2 : (src189 e).val.card < (rng189 e).val.card := Finset.card_lt_card hss
  rw [hx, Finset.card_singleton] at h2
  omega

theorem sepGen_vert_rng (e : Edge189) : sepGen (.vert (rng189 e)) = 0 := by
  funext x
  simp only [sepGen]
  rw [ite_eq_right (rng_ne_singleton e x)]
  rfl

/-- `sepGen` respects the Leavitt relations. -/
theorem sepGen_rel ⦃a b : FreeAlgebra ℚ Gen189⦄ (h : Rel189 a b) :
    FreeAlgebra.lift ℚ sepGen a = FreeAlgebra.lift ℚ sepGen b := by
  induction h with
  | V_same v =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, g189]
      funext x
      simp only [Pi.mul_apply, sepGen]
      split <;> simp
  | V_diff v w hvw =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, g189]
      funext x
      simp only [Pi.mul_apply, Pi.zero_apply, sepGen]
      by_cases hv : v.val = ({x} : Finset ℝ)
      · by_cases hw : w.val = ({x} : Finset ℝ)
        · exact absurd (Subtype.ext (hv.trans hw.symm)) hvw
        · rw [ite_eq_right hw, mul_zero]
      · rw [ite_eq_right hv, zero_mul]
  | E1_src e => simp only [map_mul, FreeAlgebra.lift_ι_apply, g189, sepGen, mul_zero]
  | E1_rng e => simp only [map_mul, FreeAlgebra.lift_ι_apply, g189, sepGen, zero_mul]
  | E2_rng e => simp only [map_mul, FreeAlgebra.lift_ι_apply, g189, sepGen, mul_zero]
  | E2_src e => simp only [map_mul, FreeAlgebra.lift_ι_apply, g189, sepGen, zero_mul]
  | CK1_same e =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, g189, sepGen, zero_mul]
      funext x
      simp only [Pi.zero_apply]
      rw [ite_eq_right (rng_ne_singleton e x)]
  | CK1_diff e f hef =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, g189, sepGen, zero_mul]

/-- The separating `ℚ`-algebra map `R_189 →ₐ[ℚ] (ℝ → ℚ)`. -/
noncomputable def sep : R_189 →ₐ[ℚ] (ℝ → ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ sepGen, sepGen_rel⟩

theorem sep_vert (v : Vert189) :
    sep (mk189 (g189 (.vert v))) = fun x => if v.val = ({x} : Finset ℝ) then 1 else 0 := by
  rw [sep, mk189, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [g189, sepGen]

/-- The vertex idempotent of `R_189`. -/
noncomputable def vtx (v : Vert189) : R_189 := mk189 (g189 (.vert v))

end R_189

/-- **`RING_000189` is not fully prime** (`PROP_000017`).  The kernel of the separating
representation `sep : R_189 → (ℝ → ℚ)` is proper, and `a = [{0}]`, `b = [{1}]` satisfy
`sep a · sep r · sep b = 0` for all `r`, while `sep a, sep b ≠ 0`. -/
@[dart_ring_property]
theorem not_P_17_R_189 : ¬ P_17 R_189 := by
  intro h
  let I : TwoSidedIdeal R_189 := TwoSidedIdeal.ker (R_189.sep : R_189 →+* (ℝ → ℚ))
  have hI : I ≠ ⊤ := by
    intro hI
    have : (1 : R_189) ∈ I := hI ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker] at this
    change R_189.sep 1 = 0 at this
    rw [map_one] at this
    exact one_ne_zero this
  let v0 : Vert189 := ⟨{0}, Finset.singleton_nonempty _⟩
  let v1 : Vert189 := ⟨{1}, Finset.singleton_nonempty _⟩
  let a : R_189 := R_189.vtx v0
  let b : R_189 := R_189.vtx v1
  have sa : R_189.sep a = fun x => if x = 0 then 1 else 0 := by
    funext x
    rw [show a = mk189 (g189 (.vert v0)) from rfl, R_189.sep_vert]
    simp [v0, eq_comm]
  have sb : R_189.sep b = fun x => if x = 1 then 1 else 0 := by
    funext x
    rw [show b = mk189 (g189 (.vert v1)) from rfl, R_189.sep_vert]
    simp [v1, eq_comm]
  have hp := (prime_quotient_iff I).mp (h I hI) a b fun r => by
    rw [TwoSidedIdeal.mem_ker]
    change R_189.sep (a * r * b) = 0
    rw [map_mul, map_mul, sa, sb]
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  rcases hp with hp | hp <;> rw [TwoSidedIdeal.mem_ker] at hp
  · change R_189.sep a = 0 at hp
    have := congrFun hp 0
    rw [sa] at this
    simp at this
  · change R_189.sep b = 0 at hp
    have := congrFun hp 1
    rw [sb] at this
    simp at this

end

section

/-! ### `RING_000189` is strongly π-regular (`PROP_000045`)

Every element of `R_189` lies in the image of a finite-dimensional unital subalgebra
`B_H = ℚ·1 + span_ℚ {p q* : r(p) = r(q) ∈ H}` (`H` finite, predecessor-closed, receiving only
finitely many paths), where Fitting's lemma gives `xⁿ = xⁿ⁺¹ z`. -/

namespace CohnPath

universe uV uE uA

variable {V : Type uV} {Edg : Type uE} {sr rg : Edg → V}

/-- The unital subalgebra `B_H` of `End_ℚ(PMod ℚ V Edg)`. -/
noncomputable def cohnSubalg [DecidableEq V] [DecidableEq Edg] (sr rg : Edg → V) (H : Set V) :
    Subalgebra ℚ (Module.End ℚ (PMod ℚ V Edg)) where
  carrier := unitalSpan ℚ sr rg H
  mul_mem' ha hb := mul_mem_unitalSpan H ha hb
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  one_mem' := one_mem_unitalSpan ℚ sr rg H
  algebraMap_mem' c := by
    have := Submodule.smul_mem (unitalSpan ℚ sr rg H) c (one_mem_unitalSpan ℚ sr rg H)
    simpa [Algebra.algebraMap_eq_smul_one] using this

theorem finite_pairIdx_rngv {H : Set V}
    (hfin : {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H}.Finite) :
    {x : PairIdx sr rg | x.rngv ∈ H}.Finite := by
  refine ((hfin.prod hfin).preimage (f := fun x : PairIdx sr rg => ((x.v, x.l), (x.u, x.k))) ?_).subset ?_
  · rintro ⟨v, l, u, k, hl, hk, he⟩ - ⟨v', l', u', k', hl', hk', he'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    rfl
  · intro x hx
    exact ⟨⟨x.isPath_l, hx⟩, ⟨x.isPath_k, by rw [← x.endp_eq]; exact hx⟩⟩

theorem finiteDimensional_unitalSpan [DecidableEq V] [DecidableEq Edg] {H : Set V}
    (hfin : {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H}.Finite) :
    Module.Finite ℚ (unitalSpan ℚ sr rg H) := by
  have hf : (monoSet ℚ sr rg H).Finite := by
    have := (finite_pairIdx_rngv hfin).image
      (fun x : PairIdx sr rg =>
        (stdCK : CKSys (Module.End ℚ (PMod ℚ V Edg)) sr rg).basisFam (some x))
    refine this.subset ?_
    rintro T ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  exact Module.Finite.span_of_finite ℚ (hf.insert 1)

variable {A : Type uA} [Ring A] [Algebra ℚ A]

/-- **A Cohn path algebra over `ℚ` whose graph has only finitely many paths into "predecessor-closed
finite pieces" is strongly π-regular.** -/
theorem isStronglyPiRegular_of_finitePaths [Infinite V] [DecidableEq V] [DecidableEq Edg]
    (S : CKSys A sr rg) (Φ : A →ₐ[ℚ] Module.End ℚ (PMod ℚ V Edg))
    (hv : ∀ v, Φ (S.pv v) = stdV ℚ v) (he : ∀ e, Φ (S.pe e) = stdE ℚ sr rg e)
    (hs : ∀ e, Φ (S.ps e) = stdS ℚ sr rg e)
    (hgen : Algebra.adjoin ℚ (Set.range S.pv ∪ Set.range S.pe ∪ Set.range S.ps) = ⊤)
    (hH : ∀ F : Finset V, ∃ H : Set V, (↑F ⊆ H) ∧ H.Finite ∧
      (∀ (w : V) (k : List Edg), IsPath sr rg w k → endp rg w k ∈ H → w ∈ H) ∧
      {x : V × List Edg | IsPath sr rg x.1 x.2 ∧ endp rg x.1 x.2 ∈ H}.Finite) (a : A) :
    ∃ (n : ℕ) (y : A), 0 < n ∧ a ^ n = a ^ (n + 1) * y := by
  classical
  obtain ⟨c, hc⟩ := exists_finsupp_of_ckHom S Φ hv he hs hgen a
  obtain ⟨H, hFH, -, -, hpathfin⟩ :=
    hH (c.support.biUnion (fun i => Option.elim i (∅ : Finset V) (fun x => {x.rngv})))
  have hmem : Φ a ∈ unitalSpan ℚ sr rg H := by
    rw [hc, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    cases i with
    | none => exact one_mem_unitalSpan ℚ sr rg H
    | some x =>
        refine mono_mem_unitalSpan (H := H) (hFH ?_)
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨some x, hi, by simp⟩)
  have hfd : Module.Finite ℚ (cohnSubalg (V := V) (Edg := Edg) sr rg H) := by
    have h1 := finiteDimensional_unitalSpan (sr := sr) (rg := rg) hpathfin
    have h1' : Module.Finite ℚ (Subalgebra.toSubmodule (cohnSubalg (V := V) (Edg := Edg) sr rg H)) :=
      h1
    exact Module.Finite.equiv (Subalgebra.toSubmoduleEquiv _)
  have : IsArtinian ℚ (cohnSubalg (V := V) (Edg := Edg) sr rg H) :=
    isArtinian_of_fg_of_artinian' (R := ℚ) (M := cohnSubalg (V := V) (Edg := Edg) sr rg H)
  obtain ⟨n, y, hn, hy⟩ := isStronglyPiRegular_of_isArtinian ℚ
    (⟨Φ a, hmem⟩ : cohnSubalg (V := V) (Edg := Edg) sr rg H)
  obtain ⟨b, hb⟩ := exists_preimage_of_mem_unitalSpan S Φ hv he hs
    (show (y : Module.End ℚ (PMod ℚ V Edg)) ∈ unitalSpan ℚ sr rg H from y.property)
  refine ⟨n, b, hn, ?_⟩
  apply injective_of_ckHom S Φ hv he hs hgen
  have := congrArg Subtype.val hy
  simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul] at this
  rw [map_pow, map_mul, map_pow, hb, this]

end CohnPath

namespace R_189

/-- **`RING_000189` is strongly π-regular** (`PROP_000045`). -/
@[dart_ring_property]
theorem P_45_R_189 : P_45 R_189 := by
  change ∀ x : R_189, ∃ (n : ℕ) (y : R_189), 0 < n ∧ x ^ n = x ^ (n + 1) * y
  intro x
  refine CohnPath.isStronglyPiRegular_of_finitePaths S189 rep189 rep189_pv rep189_pe rep189_ps
    adjoin_gens_eq_top ?_ x
  intro F
  refine ⟨VH (F.sup (fun v : Vert189 => (v.val : Finset ℝ))), ?_, finite_VH _, VH_pred _,
    finite_pathsInto_VH _⟩
  intro v hv
  exact Finset.le_sup (f := fun v : Vert189 => (v.val : Finset ℝ)) (Finset.mem_coe.1 hv)

end R_189

end

section

/-! ### `RING_000189` is left hereditary (`PROP_000070`, left)

Source: P. Ara and K. R. Goodearl, *Leavitt path algebras of separated graphs*, J. reine angew.
Math. **669** (2012) 165–224, Theorem 3.7 (the unitization of any Cohn–Leavitt algebra is
hereditary). Their proof goes through Bergman's universal constructions. The proof here avoids
them and runs an Eklof/Kaplansky filtration instead, along closed sets of points of `ℝ`:

* `R_189.pi Y` retracts `R_189` onto `R_Y = ℚ + C(E_{F(Y)})` (`Retract.lean`);
* for a left ideal `L` of `R_Y`, the sets `W` with `π_W L ⊆ L` are closed under directed unions,
  and every set lies in one of no larger infinite cardinality (`Closure.lean`);
* for closed `Y₀ ⊆ Y₁` the left `R_{Y₁}`-ideal generated by `L ∩ R_{Y₀}` is a direct summand of
  `L ∩ R_{Y₁}` (`HereditaryStep.lean`, via the exit generators of `ExitGenerators.lean`);
* strong induction on `#Y`, with Kaplansky's countable case and Zorn's lemma, shows that every left
  ideal of every `R_Y` is an independent sum of principal left ideals with idempotent
  generators (`Hereditary.lean`).

For `Y = ℝ`, a left ideal of `R_189` is such a sum, so it is projective.
-/

namespace R_189

open R_189

/-- **`RING_000189` is left hereditary.** -/
@[dart_ring_property]
theorem P_70_left_R_189 : P_70.left R_189 := by
  intro L
  let Lq : Submodule ℚ R_189 := L.restrictScalars ℚ
  have hL : LId Set.univ Lq := by
    constructor
    · intro x _; exact pi_univ_apply x
    · intro s _ x hx; exact L.smul_mem s hx
  obtain ⟨E, hEL, hidem, hind, hspan⟩ := decomp_all Set.univ Lq hL
  refine projective_of_indepL hidem hind L (le_antisymm ?_ ?_)
  · exact Submodule.span_le.2 fun e he => hEL he
  · intro x hx
    have hx' := hspan hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨a, -, e, he, rfl⟩ := hz
        exact Submodule.smul_mem _ a (Submodule.subset_span he)
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
        rw [Algebra.smul_def]
        exact Submodule.smul_mem _ _ ha

end R_189

end

section

namespace R_189

/-! ### `RING_000189` is involutive

DART's recorded reason: *"The involution in the reference extends to the Dorroh extension by
`(q, a)^* = (q, a^*)`"* — i.e. the canonical involution of a Leavitt path algebra,
`v ↦ v`, `e ↦ e*`, `e* ↦ e`, extended anti-multiplicatively and then by `ℚ`-linearity to the
Dorroh unitalization.  Since `R_189` is *presented* as `ℚ⟨Gen189⟩/Rel189` (see `Def.lean`), this
is exactly `FreeAlgebraStar.starRing`: word reversal twisted by the involutive relabelling
`τ189` that swaps each edge with its ghost edge.

The one thing to check is that reversal-plus-`τ189` maps every Cuntz–Krieger relation to another
one.  It does, and the pairing is the expected one:

| relation | image under reversal + `τ189` |
| --- | --- |
| `(V)` `v·v = v` | itself |
| `(V)` `v·w = 0` | itself with `v`, `w` exchanged |
| `(E1)` `s(e)·e = e` | `(E2)` `e*·s(e) = e*` |
| `(E1)` `e·r(e) = e` | `(E2)` `r(e)·e* = e*` |
| `(CK1)` `e*·e = r(e)` | itself |
| `(CK1)` `e*·f = 0` | itself with `e`, `f` exchanged |
-/

/-- The relabelling of the generators: fix the vertices, swap each edge with its ghost. -/
def τ189 : Gen189 → Gen189
  | .vert v => .vert v
  | .edge e => .star e
  | .star e => .edge e

theorem τ189_involutive : Function.Involutive τ189 := by
  rintro (v | e | e) <;> rfl

private theorem revHom_gen_mul (x y : Gen189) :
    FreeAlgebraStar.revHom Rel189 τ189 (g189 x * g189 y) =
      MulOpposite.op (mk189 (g189 (τ189 y) * g189 (τ189 x))) := by
  rw [map_mul, FreeAlgebraStar.revHom_ι, FreeAlgebraStar.revHom_ι, ← MulOpposite.op_mul,
    ← map_mul]
  rfl

private theorem revHom_gen (x : Gen189) :
    FreeAlgebraStar.revHom Rel189 τ189 (g189 x) = MulOpposite.op (mk189 (g189 (τ189 x))) :=
  FreeAlgebraStar.revHom_ι Rel189 τ189 x

/-- Reversal twisted by `τ189` identifies the two sides of every Cuntz–Krieger relation. -/
theorem revHom_rel ⦃a b : FreeAlgebra ℚ Gen189⦄ (hab : Rel189 a b) :
    FreeAlgebraStar.revHom Rel189 τ189 a = FreeAlgebraStar.revHom Rel189 τ189 b := by
  induction hab with
  | V_same v =>
      rw [revHom_gen_mul, revHom_gen]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.V_same v))
  | V_diff v w h =>
      rw [revHom_gen_mul, map_zero]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.V_diff w v (Ne.symm h))
        |>.trans (map_zero _))
  | E1_src e =>
      rw [revHom_gen_mul, revHom_gen]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.E2_src e))
  | E1_rng e =>
      rw [revHom_gen_mul, revHom_gen]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.E2_rng e))
  | E2_rng e =>
      rw [revHom_gen_mul, revHom_gen]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.E1_rng e))
  | E2_src e =>
      rw [revHom_gen_mul, revHom_gen]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.E1_src e))
  | CK1_same e =>
      rw [revHom_gen_mul, revHom_gen]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.CK1_same e))
  | CK1_diff e f h =>
      rw [revHom_gen_mul, map_zero]
      exact congrArg MulOpposite.op (RingQuot.mkAlgHom_rel ℚ (Rel189.CK1_diff f e (Ne.symm h))
        |>.trans (map_zero _))

/-- **The Leavitt involution `v ↦ v`, `e ↦ e*`, `e* ↦ e` on `RING_000189`.** -/
@[instance_reducible]
noncomputable def starRing : StarRing R_189 :=
  FreeAlgebraStar.starRing Rel189 τ189 revHom_rel τ189_involutive

end R_189

/-- **`PROP_000163` ("involutive") for `RING_000189`**, the Dorroh extension of the Leavitt path
algebra of the finite-subsets graph. -/
@[dart_ring_property]
theorem P_163_R_189 : P_163 R_189 := ⟨R_189.starRing⟩

end

section

/-! ### `RING_000189` is **not** primitive (`PROP_000074`)

DART records `PROP_000074` as **false on both sides** for `RING_000189`, citing G. Abrams,
J. P. Bell, K. M. Rangaswamy, *On prime nonprimitive von Neumann regular algebras*, Trans. Amer.
Math. Soc. **366** (2014) 2375–2392, Theorem 6.8 — which is their Theorem 5.7 (`L_K(E)` is
primitive iff `E` is downward directed, satisfies Condition (L), **and** `E⁰` has the Countable
Separation Property) together with their Proposition 4.4 (`E_{F(X)}` has CSP iff `X` is at most
countable) and Lemma 6.7(2) (primitivity transfers across the unitization).

## What is proved here, and how it differs from the paper's route

`R_189` is *presented* as the unital Cohn path algebra of `E_{F(ℝ)}` (see `Def.lean`: no vertex
of this graph is a regular vertex, so `(CK2)` is vacuous and the unital Cohn path algebra *is*
the unitization `L̃_ℚ(E_{F(ℝ)})`).  So the whole of §5 of the paper can be run **directly on
`R_189`**, with no separate unitization step: ABR's Lemma 3.1/6.7(2) is not needed, because their
"unital overring `R₁`" is here the ring itself.  The chain actually formalized is

* `DartLean.Slop.Rings.R_189.CohnPathIdeal` — ABR **Lemma 5.5**: `A v A` lies in the span of the monomials
  `a b*` with `r(a) = r(b)` and `v ≥ r(a)`;
* `DartLean.Slop.Rings.R_189.CohnPathPrimitive` — ABR **Proposition 5.4** (the recursion into `[d]²` plus the
  pigeonhole) and **Proposition 5.6**;
* `DartLean.Slop.Framework.CountableSeparationProperty` — ABR Definition 4.1 and **Proposition 4.4**, i.e.
  the failure of the CSP for `E_{F(ℝ)}` (`R_189.not_hasCSP_189`).

A simplification specific to this graph: only finitely many vertices reach a given vertex
(`R_189.finite_reach_to_189`), so "has CSP" is *equivalent* to "is countable"
(`R_189.hasCSP_iff_countable_189`), and ABR's Remark 5.1(1)–(5) collapse to elementary facts
about countable sets.

## Both sides

`R_189` is involutive (`P_163_R_189`), i.e. anti-isomorphic to itself, so left and right
primitivity coincide here and `not_P_74_right_R_189` follows from the left statement by
`RingProperty.left_iff_right_of_antiAutomorphic`.  (This is also ABR Proposition 2.2:
`L_K(E)ᵒᵖ ≅ L_K(E)`.)
-/

namespace R_189

open CohnPath

/-- `R_189` is anti-automorphic: its Leavitt involution `v ↦ v`, `e ↦ e*`, `e* ↦ e` gives a ring
isomorphism onto the opposite ring (ABR Proposition 2.2). -/
theorem antiAutomorphic_R_189 : P_162 R_189 := by
  let := R_189.starRing
  exact ⟨starRingEquiv⟩

/-- **`RING_000189` is not left primitive** (`PROP_000074`, `has_on_left = false`).

The vertex set `F(ℝ)` is uncountable while every vertex is reached by only finitely many
vertices, so `E_{F(ℝ)}` fails the Countable Separation Property; every vertex idempotent of
`R_189` is nonzero (the basis theorem of `Basis.lean`); and `R_189` is generated by its
Cuntz–Krieger system.  ABR Proposition 5.6, in the form
`CohnPath.not_left_primitive_of_uncountable`, then applies. -/
@[dart_ring_property]
theorem not_P_74_left_R_189 : ¬ P_74.left R_189 :=
  CohnPath.not_left_primitive_of_uncountable (K := ℚ) S189 adjoin_gens_eq_top
    (fun x => (finite_reach_to_189 x).countable) not_countable_univ_189 pv_ne_zero

/-- **`RING_000189` is not right primitive** (`PROP_000074`, `has_on_right = false`), by the
involution. -/
@[dart_ring_property]
theorem not_P_74_right_R_189 : ¬ P_74.right R_189 := fun h =>
  not_P_74_left_R_189
    ((RingProperty.left_iff_right_of_antiAutomorphic antiAutomorphic_R_189).mpr h)

end R_189

end

end DartLean
