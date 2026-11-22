module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.Completion.AdicCompletionFGC

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_168` (FGC rings)

DART records `PROP_000168` as having only `METAPROP_000005` (finite products, `MP_5`) — the sole
positive fact in its `metaproperties.yaml` (no citation given); it is folklore.

## The argument

For `S := ∀ i, R i` (`ι` finite) write `e i := Pi.single i 1` for the coordinate idempotents.  They
are a *complete orthogonal family of central idempotents* (`Σ e i = 1`, `e i * e j = 0` for
`i ≠ j`, `e i * e i = e i`, and `r * e i = e i * r = Pi.single i (r i)`), so every `S`-module `M`
is the internal direct sum of the Peirce corners
`evalSubmodule R M i := {x | e i • x = x} (= e i • M)` — this is
`isInternal_evalSubmodule`, proved with no finiteness or commutativity hypothesis at all.

The `S`-action on the corner `evalSubmodule R M i` factors through the surjection
`Pi.evalRingHom R i : S →+* R i` (because `r • x = (r * e i) • x = Pi.single i (r i) • x` there),
so the corner carries an `R i`-module structure (`evalSubmoduleModule`) whose submodule lattice is
*literally* the `S`-submodule lattice (`submoduleOrderIsoOfSMulEq`); in particular finite
generation and principality mean the same thing over either ring.  Feeding the corner — finitely
generated, being the image of the `S`-linear idempotent `x ↦ e i • x` — to FGC of `R i` and
translating back gives a decomposition of each corner into `S`-principal submodules
(`exists_isInternal_isPrincipal_evalSubmodule`).

Finally the two-level decomposition is flattened over `Σ i, κ i`
(`iSupIndep_sigma_of_le` for independence, `iSup_sigma'` for the supremum), giving `fgc_pi` and
hence `MP_5_P_168`. -/

/-! ## Restriction of scalars along a surjection that the action already factors through -/

/-- If the `R`-action on `X` factors through a *surjective* ring hom `π : R →+* S` and a given
`S`-action, then the `R`-submodules and the `S`-submodules of `X` are literally the same subsets.
This packages that as an order isomorphism of the two lattices.

This is the "the action already factors" cousin of `compHomSubmoduleOrderIso`
(`DartLean/Slop/RingProperties/P_75/Def.lean`), which instead *defines* the `R`-action by
restriction along a ring isomorphism. -/
def submoduleOrderIsoOfSMulEq {R S X : Type u} [Ring R] [Ring S] [AddCommGroup X]
    [Module R X] [Module S X] (π : R →+* S) (hπ : Function.Surjective π)
    (hsmul : ∀ (r : R) (x : X), r • x = π r • x) :
    Submodule R X ≃o Submodule S X where
  toFun P :=
    { carrier := (P : Set X)
      add_mem' := fun ha hb => P.add_mem ha hb
      zero_mem' := P.zero_mem
      smul_mem' := fun s _ hx => by
        obtain ⟨r, rfl⟩ := hπ s
        rw [← hsmul]
        exact P.smul_mem r hx }
  invFun Q :=
    { carrier := (Q : Set X)
      add_mem' := fun ha hb => Q.add_mem ha hb
      zero_mem' := Q.zero_mem
      smul_mem' := fun r _ hx => by
        rw [hsmul]
        exact Q.smul_mem _ hx }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl
  map_rel_iff' := Iff.rfl

/-- `submoduleOrderIsoOfSMulEq` is the identity on underlying subsets. -/
theorem mem_submoduleOrderIsoOfSMulEq {R S X : Type u} [Ring R] [Ring S] [AddCommGroup X]
    [Module R X] [Module S X] (π : R →+* S) (hπ : Function.Surjective π)
    (hsmul : ∀ (r : R) (x : X), r • x = π r • x) (P : Submodule R X) (x : X) :
    x ∈ submoduleOrderIsoOfSMulEq π hπ hsmul P ↔ x ∈ P :=
  Iff.rfl

/-- The two lattices of `submoduleOrderIsoOfSMulEq` have the same spans. -/
theorem submoduleOrderIsoOfSMulEq_span {R S X : Type u} [Ring R] [Ring S] [AddCommGroup X]
    [Module R X] [Module S X] (π : R →+* S) (hπ : Function.Surjective π)
    (hsmul : ∀ (r : R) (x : X), r • x = π r • x) (T : Set X) :
    submoduleOrderIsoOfSMulEq π hπ hsmul (Submodule.span R T) = Submodule.span S T := by
  refine le_antisymm ?_ (Submodule.span_le.mpr Submodule.subset_span)
  intro x hx
  have hx' : x ∈ Submodule.span R T := hx
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span S T) ?_ ?_ ?_ ?_ hx'
  · exact fun y hy => Submodule.subset_span hy
  · exact (Submodule.span S T).zero_mem
  · exact fun y z _ _ hy hz => (Submodule.span S T).add_mem hy hz
  · intro r y _ hy
    rw [hsmul]
    exact (Submodule.span S T).smul_mem _ hy

/-! ## Flattening a two-level independent family -/

/-- **Independence composes.** If the outer family `X` is independent and, for each `i`, the inner
family `P i` is independent and lies inside `X i`, then the flattened `Σ i, κ i`-indexed family is
independent.

The module structure is used only through "`x ∈ X i` and `y ∈ X i` imply `x - y ∈ X i`", i.e. the
modular law. -/
theorem iSupIndep_sigma_of_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {ι : Type*} {κ : ι → Type*} {X : ι → Submodule R M} {P : ∀ i, κ i → Submodule R M}
    (hX : iSupIndep X) (hP : ∀ i, iSupIndep (P i)) (hle : ∀ i k, P i k ≤ X i) :
    iSupIndep fun p : Σ i, κ i => P p.1 p.2 := by
  rintro ⟨i, k⟩
  rw [Submodule.disjoint_def]
  intro x hx hmem
  have hsub : (⨆ q : Σ i, κ i, ⨆ _ : q ≠ (⟨i, k⟩ : Σ i, κ i), P q.1 q.2)
      ≤ (⨆ k' : κ i, ⨆ _ : k' ≠ k, P i k') ⊔ ⨆ j : ι, ⨆ _ : j ≠ i, X j := by
    refine iSup_le ?_
    rintro ⟨j, k'⟩
    refine iSup_le fun hne => ?_
    rcases eq_or_ne j i with rfl | hji
    · have hk : k' ≠ k := fun h => hne (by rw [h])
      exact le_sup_of_le_left (le_iSup_of_le k' (le_iSup_of_le hk le_rfl))
    · exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hji (hle j k')))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsub hmem)
  have hyX : y ∈ X i := (iSup_le fun k' => iSup_le fun _ => hle i k') hy
  have hxX : x ∈ X i := hle i k hx
  have hzX : z ∈ X i := by
    have hz' : z = x - y := by rw [← hyz]; abel
    rw [hz']
    exact (X i).sub_mem hxX hyX
  have hz0 : z = 0 := by
    have hd := hX i
    rw [Submodule.disjoint_def] at hd
    exact hd z hzX hz
  have hxy : x = y := by rw [← hyz, hz0, add_zero]
  have hd := hP i k
  rw [Submodule.disjoint_def] at hd
  have hy0 : y = 0 := hd y (hxy ▸ hx) hy
  rw [hxy, hy0]

/-! ## The Peirce corners of a module over a finite product of rings -/

section Corner

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, Ring (R i)]

/-- `r * e i = Pi.single i (r i)` for the coordinate idempotent `e i = Pi.single i 1`. -/
theorem mul_single_one (r : ∀ j, R j) (i : ι) :
    r * (Pi.single i 1 : ∀ j, R j) = Pi.single i (r i) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [Pi.single_eq_of_ne hj]

/-- `e i * r = Pi.single i (r i)` for the coordinate idempotent `e i = Pi.single i 1`; together
with `mul_single_one` this says the coordinate idempotents are central. -/
theorem single_one_mul (r : ∀ j, R j) (i : ι) :
    (Pi.single i 1 : ∀ j, R j) * r = Pi.single i (r i) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [Pi.single_eq_of_ne hj]

theorem single_one_mul_single_one_of_ne {i j : ι} (h : i ≠ j) :
    (Pi.single i 1 : ∀ k, R k) * (Pi.single j 1 : ∀ k, R k) = 0 := by
  rw [single_one_mul, Pi.single_eq_of_ne h, Pi.single_zero]

theorem sum_single_one [Fintype ι] : ∑ i : ι, (Pi.single i 1 : ∀ j, R j) = 1 :=
  Finset.univ_sum_single 1

variable (M : Type u) [AddCommGroup M] [Module (∀ j, R j) M]

/-- **The `i`-th Peirce corner** of a module over the product ring `∀ j, R j`: the fixed points of
the coordinate idempotent `e i = Pi.single i 1`, equivalently `e i • M`.  It is a submodule
because `e i` is central. -/
def evalSubmodule (i : ι) : Submodule (∀ j, R j) M where
  carrier := {x : M | (Pi.single i 1 : ∀ j, R j) • x = x}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq] at *
    conv_rhs => rw [← hx]
    rw [smul_smul, smul_smul, single_one_mul, mul_single_one]

variable {R M}

theorem mem_evalSubmodule {i : ι} {x : M} :
    x ∈ evalSubmodule R M i ↔ (Pi.single i 1 : ∀ j, R j) • x = x :=
  Iff.rfl

/-- Every element of the `i`-th corner is `e i`-fixed, hence acted on by `r : ∀ j, R j` exactly as
by its `i`-th coordinate. -/
theorem smul_coe_evalSubmodule {i : ι} (r : ∀ j, R j) (x : evalSubmodule R M i) :
    r • (x : M) = (Pi.single i (r i) : ∀ j, R j) • (x : M) := by
  have h1 : (Pi.single i 1 : ∀ j, R j) • (x : M) = (x : M) := x.property
  calc r • (x : M) = r • ((Pi.single i 1 : ∀ j, R j) • (x : M)) := by rw [h1]
    _ = (r * (Pi.single i 1 : ∀ j, R j)) • (x : M) := smul_smul _ _ _
    _ = (Pi.single i (r i) : ∀ j, R j) • (x : M) := by rw [mul_single_one]

variable (R M)

/-- **The `i`-th factor acts on the `i`-th corner.** The `∀ j, R j`-action on
`evalSubmodule R M i` factors through `Pi.evalRingHom R i`, so the corner is an `R i`-module, with
`a • x` given by `Pi.single i a • x`. -/
@[instance_reducible]
def evalSubmoduleModule (i : ι) : Module (R i) (evalSubmodule R M i) where
  smul a x := (Pi.single i a : ∀ j, R j) • x
  one_smul x := Subtype.ext x.property
  mul_smul a b x := by
    change (Pi.single i (a * b) : ∀ j, R j) • x
      = (Pi.single i a : ∀ j, R j) • ((Pi.single i b : ∀ j, R j) • x)
    rw [smul_smul, Pi.single_mul]
  smul_zero a := smul_zero (Pi.single i a : ∀ j, R j)
  smul_add a x y := smul_add (Pi.single i a : ∀ j, R j) x y
  add_smul a b x := by
    change (Pi.single i (a + b) : ∀ j, R j) • x
      = (Pi.single i a : ∀ j, R j) • x + (Pi.single i b : ∀ j, R j) • x
    rw [Pi.single_add, add_smul]
  zero_smul x := by
    change (Pi.single i (0 : R i) : ∀ j, R j) • x = 0
    rw [Pi.single_zero, zero_smul]

/-- **The coarse (ring-indexed) decomposition.** Any module over a finite product of (possibly
noncommutative) rings is the internal direct sum of its Peirce corners — no finite generation,
FGC or commutativity hypothesis needed anywhere. -/
theorem isInternal_evalSubmodule [Finite ι] :
    DirectSum.IsInternal (evalSubmodule R M) := by
  have : Fintype ι := Fintype.ofFinite ι
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · intro i
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxi, hxrest⟩
    have hxi' : (Pi.single i 1 : ∀ j, R j) • x = x := hxi
    rw [SetLike.mem_coe, ← iSup_subtype (p := fun j => j ≠ i)
      (f := fun j : {j // j ≠ i} => evalSubmodule R M j.val)] at hxrest
    obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp
      (fun j : {j // j ≠ i} => evalSubmodule R M j.val) x).mp hxrest
    have hstep : (Pi.single i 1 : ∀ j, R j) • x = 0 := by
      rw [← hfx, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hwj : (Pi.single j.val 1 : ∀ k, R k) • f j = f j := hf j
      rw [← hwj, smul_smul, single_one_mul_single_one_of_ne R (Ne.symm j.property)]
      simp
    change x ∈ (⊥ : Submodule (∀ j, R j) M)
    rw [Submodule.mem_bot, ← hxi', hstep]
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, (Pi.single i 1 : ∀ j, R j) • x := by
      conv_lhs => rw [← one_smul (∀ j, R j) x, ← sum_single_one R, Finset.sum_smul]
    rw [hx]
    refine Submodule.sum_mem_iSup fun i => ?_
    change (Pi.single i 1 : ∀ j, R j) • ((Pi.single i 1 : ∀ j, R j) • x)
      = (Pi.single i 1 : ∀ j, R j) • x
    rw [smul_smul, single_one_mul]
    simp

/-- Backwards-compatible existence form of `isInternal_evalSubmodule`. -/
theorem exists_isInternal_eval_submodules [Finite ι] :
    ∃ N : ι → Submodule (∀ j, R j) M, DirectSum.IsInternal N :=
  ⟨_, isInternal_evalSubmodule R M⟩

/-- Each corner is finitely generated whenever `M` is: it is the image of `M` under the
`∀ j, R j`-linear idempotent `x ↦ e i • x`. -/
theorem finite_evalSubmodule [Module.Finite (∀ j, R j) M] (i : ι) :
    Module.Finite (∀ j, R j) (evalSubmodule R M i) := by
  let f : M →ₗ[∀ j, R j] M :=
    { toFun := fun x => (Pi.single i 1 : ∀ j, R j) • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_smul, single_one_mul, mul_single_one] }
  have hmem : ∀ x : M, f x ∈ evalSubmodule R M i := by
    intro x
    change (Pi.single i 1 : ∀ j, R j) • ((Pi.single i 1 : ∀ j, R j) • x)
      = (Pi.single i 1 : ∀ j, R j) • x
    rw [smul_smul, single_one_mul]
    simp
  refine Module.Finite.of_surjective (f.codRestrict (evalSubmodule R M i) hmem) fun y => ?_
  exact ⟨(y : M), Subtype.ext y.property⟩

/-- **Each corner decomposes into principal submodules** if the corresponding factor is FGC.
Stated entirely in terms of `∀ j, R j`-submodules of the corner: the `R i`-module structure and
the identification of the two submodule lattices are internal to the proof. -/
theorem exists_isInternal_isPrincipal_evalSubmodule (i : ι)
    (hRi : ∀ (X : Type u) [AddCommGroup X] [Module (R i) X], Module.Finite (R i) X →
      ∃ (κ : Type u) (N : κ → Submodule (R i) X),
        (letI := Classical.decEq κ; DirectSum.IsInternal N) ∧ ∀ k, (N k).IsPrincipal)
    (hfin : Module.Finite (∀ j, R j) (evalSubmodule R M i)) :
    ∃ (κ : Type u) (P : κ → Submodule (∀ j, R j) (evalSubmodule R M i)),
      (letI := Classical.decEq κ; DirectSum.IsInternal P) ∧ ∀ k, (P k).IsPrincipal := by
  let _ : Module (R i) (evalSubmodule R M i) := evalSubmoduleModule R M i
  have hπ : Function.Surjective (Pi.evalRingHom R i) :=
    fun a => ⟨Pi.single i a, Pi.single_eq_same i a⟩
  have hsmul : ∀ (r : ∀ j, R j) (x : evalSubmodule R M i),
      r • x = (Pi.evalRingHom R i r) • x :=
    fun r x => Subtype.ext (smul_coe_evalSubmodule r x)
  set Φ := submoduleOrderIsoOfSMulEq (X := (evalSubmodule R M i : Type u))
    (Pi.evalRingHom R i) hπ hsmul with hΦ
  have hfinRi : Module.Finite (R i) (evalSubmodule R M i) := by
    obtain ⟨T, hT⟩ := Module.finite_def.mp hfin
    refine Module.finite_def.mpr ⟨T, ?_⟩
    rw [← submoduleOrderIsoOfSMulEq_span (X := (evalSubmodule R M i : Type u))
      (Pi.evalRingHom R i) hπ hsmul (T : Set _), hT]
    exact Φ.map_top
  obtain ⟨κ, N, hint, hprin⟩ := hRi _ hfinRi
  refine ⟨κ, fun k => Φ.symm (N k), ?_, ?_⟩
  · let _ := Classical.decEq κ
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    refine ⟨(iSupIndep_map_orderIso_iff Φ.symm).mpr hint.1, ?_⟩
    rw [← Φ.symm.map_iSup, hint.2, OrderIso.map_top]
  · intro k
    obtain ⟨y, hy⟩ := (hprin k).principal
    refine ⟨y, ?_⟩
    change Φ.symm (N k) = Submodule.span (∀ j, R j) {y}
    rw [hy, ← submoduleOrderIsoOfSMulEq_span (X := (evalSubmodule R M i : Type u))
      (Pi.evalRingHom R i) hπ hsmul ({y} : Set _)]
    exact Φ.symm_apply_apply _

end Corner

/-! ## Finite products of FGC rings -/

/-- **A finite product of FGC rings is FGC.** Commutativity is not needed for the argument: only
the *statement* of `P_168` is restricted to commutative rings. -/
theorem fgc_pi {ι : Type u} [Finite ι] (R : ι → Type u) [∀ i, Ring (R i)]
    (hR : ∀ (i : ι) (X : Type u) [AddCommGroup X] [Module (R i) X], Module.Finite (R i) X →
      ∃ (κ : Type u) (N : κ → Submodule (R i) X),
        (letI := Classical.decEq κ; DirectSum.IsInternal N) ∧ ∀ k, (N k).IsPrincipal)
    (M : Type u) [AddCommGroup M] [Module (∀ i, R i) M] (hfin : Module.Finite (∀ i, R i) M) :
    ∃ (κ : Type u) (N : κ → Submodule (∀ i, R i) M),
      (letI := Classical.decEq κ; DirectSum.IsInternal N) ∧ ∀ k, (N k).IsPrincipal := by
  classical
  have hint := isInternal_evalSubmodule R M
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
  have key : ∀ i : ι, ∃ (κ : Type u) (P : κ → Submodule (∀ j, R j) (evalSubmodule R M i)),
      (letI := Classical.decEq κ; DirectSum.IsInternal P) ∧ ∀ k, (P k).IsPrincipal :=
    fun i => exists_isInternal_isPrincipal_evalSubmodule R M i (hR i) (finite_evalSubmodule R M i)
  choose κ P hPint hPprin using key
  have hPint' : ∀ i, iSupIndep (P i) ∧ ⨆ k, P i k = ⊤ := by
    intro i
    have h := hPint i
    let _ := Classical.decEq (κ i)
    rwa [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h
  set N : (Σ i : ι, κ i) → Submodule (∀ j, R j) M :=
    fun p => Submodule.map (evalSubmodule R M p.1).subtype (P p.1 p.2) with hN
  have hle : ∀ (i : ι) (k : κ i), N ⟨i, k⟩ ≤ evalSubmodule R M i := by
    intro i k
    exact Submodule.map_subtype_le _ _
  have hindep : ∀ i : ι, iSupIndep fun k => N ⟨i, k⟩ := fun i =>
    LinearMap.iSupIndep_map _ (evalSubmodule R M i).injective_subtype (hPint' i).1
  have hsup : ∀ i : ι, ⨆ k, N ⟨i, k⟩ = evalSubmodule R M i := by
    intro i
    have hmap : (⨆ k, N ⟨i, k⟩)
        = Submodule.map (evalSubmodule R M i).subtype (⨆ k, P i k) := by
      rw [Submodule.map_iSup]
    rw [hmap, (hPint' i).2, Submodule.map_subtype_top]
  refine ⟨Σ i : ι, κ i, N, ?_, ?_⟩
  · let _ := Classical.decEq (Σ i : ι, κ i)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_sigma_of_le hint.1 hindep hle, ?_⟩
    rw [← iSup_sigma' (fun (i : ι) (k : κ i) => N ⟨i, k⟩)]
    simp_rw [hsup]
    exact hint.2
  · rintro ⟨i, k⟩
    obtain ⟨y, hy⟩ := (hPprin i k).principal
    refine ⟨(y : M), ?_⟩
    change Submodule.map (evalSubmodule R M i).subtype (P i k) = _
    rw [hy, Submodule.map_span, Set.image_singleton]
    rfl

/-- **Finite products.** DART `METAPROP_000005` for `PROP_000168`. -/
@[dart_metaproperty]
theorem MP_5_P_168 : MP_5 P_168 := by
  dsimp [MP_5, P_168, RingProperty.left]
  intro ι _ _ R _ hR
  classical
  choose hcomm hfgc using hR
  refine ⟨IsMulCommutative.of_comm fun a b =>
    funext fun i => @mul_comm' _ _ (hcomm i) (a i) (b i), ?_⟩
  intro M _ _ hfin
  exact fgc_pi R (fun i => hfgc i) M hfin

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000168`).

`PROP_000168` ("FGC") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_168.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_168 : MP_10 P_168 := MP_10_of_isMulCommutative P_168 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000168`).

`PROP_000168` ("FGC") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_168.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_168 : MP_8 P_168 := MP_8_of_isMulCommutative P_168 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000168`).

**A localization of an FGC ring is an FGC ring** — Brandal, *Commutative rings whose finitely
generated modules decompose*, LNM **723** (1979), Lemma 4.1(3); Shores–Wiegand, *Rings whose
finitely generated modules are direct sums of cyclics*, J. Algebra **32** (1974) 152–172.

This is `isFGCRing_of_isLocalization` (`DartLean/Slop/Valuation/AlmostMaximal.lean`), already proved in this
repo for the FGC classification, and `IsFGCRing` is `P_168`'s predicate verbatim — so `MP_9_P_168`
is a two-line application.  The mathematics: a f.g. `S⁻¹R`-module `M` is the localization of the
`R`-submodule `N` spanned by a finite generating set, `P_168 R` decomposes `N` into cyclics, and
the extended submodules stay independent because a relation can be cleared of denominators
(`mem_span_localization`, `span_iSup_localization`, ibid.).

Note the contrast within DART's "almost maximal / FGC" cluster on this metaproperty: `P_168` (FGC),
`P_164` and `P_165` (maximal / almost maximal *valuation* ring) are all `MP_9`-**true**, while
`P_171`, `P_174` and `P_169` (maximal / almost maximal *ring* and *domain*) are `MP_9`-**false** —
see the `MP_9` note in `P_171/Meta.lean`.  The dividing line is uniseriality: it forces every
localization to stay local, whereas an arbitrary linearly compact ring acquires infinitely many
maximal ideals when localized. -/
@[dart_metaproperty]
theorem MP_9_P_168 : MP_9 P_168 := by
  dsimp [MP_9, P_168, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hfgc⟩ := h
  exact ⟨inferInstance, isFGCRing_of_isLocalization hfgc S (Localization S)⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000168`).

`PROP_000168` (FGC) is `commutative_only`, so `eRe ≅ R ⧸ (1 - e) ≅ R[e⁻¹]`
(`Corner.commAwayEquiv`) and `MP_7` reduces to `MP_9` plus "the property holds on the zero ring".
Both halves are available: `MP_9_P_168` above is Brandal, *Commutative rings whose finitely
generated modules decompose*, LNM **723**, Lemma 4.1(3) (in the repo as
`isFGCRing_of_isLocalization`), and over the zero ring every module is trivial, hence is the
one-term direct sum `⊤ = span {0}` of a principal submodule.

Note this is genuinely stronger than the `MP_8` recorded above, which is vacuous for a
`commutative_only` property (a full central idempotent is `1`). -/
@[dart_metaproperty]
theorem MP_7_P_168 : MP_7 P_168 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_168 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_168
  intro R _ hs
  refine ⟨⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩, ?_⟩
  intro M _ _ _
  have hM : Subsingleton M := by
    refine ⟨fun a b ↦ ?_⟩
    have h10 : (1 : R) = 0 := Subsingleton.elim _ _
    rw [← one_smul R a, ← one_smul R b, h10, zero_smul, zero_smul]
  refine ⟨PUnit, fun _ ↦ ⊤, ⟨fun a b _ ↦ ?_, fun m ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact DFinsupp.ext fun _ ↦ Subsingleton.elim _ _

/-! ## Quotients (`MP_4`) — **TRUE**

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000168`).

**A homomorphic image of an FGC ring is an FGC ring.**  This is Brandal, *Commutative rings whose
finitely generated modules decompose*, LNM **723** (1979), Lemma 4.1(2) (companion of the
localization statement 4.1(3) already used for `MP_9_P_168`); also Shores–Wiegand, *Rings whose
finitely generated modules are direct sums of cyclics*, J. Algebra **32** (1974) 152–172, §1.

Unlike the localization half, this direction is formal and needs none of the FGC structure theory:
restriction of scalars along a **surjection** `f : R ↠ S` is fully faithful on modules and is the
identity on submodule lattices.  So an `S`-module is finitely generated over `S` iff over `R`, an
internal direct-sum decomposition over `R` *is* one over `S`, and an `R`-cyclic submodule *is* an
`S`-cyclic submodule.  Feeding a finitely generated `S`-module to `IsFGCRing R` and reading the
answer back over `S` is the whole proof.

Already in the repo as `IsFGCRing.quotient` / `isFGCRing_of_surjective`
(`DartLean/Slop/Valuation/FGCDecomposition.lean`, built for the FGC classification), so `MP_4_P_168` is a
two-line application — the same situation as `MP_9_P_168`.

Consistent with the FGC classification: FGC rings are finite products of maximal valuation rings,
almost maximal Bézout domains and torch rings (Brandal–Wiegand–Vámos), and each of the three
families is quotient-closed — cf. `MP_4_P_164`/`MP_4_P_165`/`MP_4_P_174` in the same cluster,
which are all true for the same "linear compactness descends along surjections" reason. -/

/-- **`MP_4` for `PROP_000168` (FGC) — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record
for `PROP_000168`).  See the section docstring above. -/
@[dart_metaproperty]
theorem MP_4_P_168 : MP_4 P_168 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I _ h
  obtain ⟨hcomm, hfgc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact (P_168 : RingProperty).well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
    ⟨inferInstance, IsFGCRing.quotient hfgc I.asIdeal⟩

/-! ### Adic completion (`MP_13`) — TRUE, formalized as `MP_13_P_168` below

**Claim.**  If `R` is FGC and `I ≠ R`, then `Ŝ = AdicCompletion I R = lim R ⧸ Iⁿ` is FGC.

*Reduction to indecomposable factors.*  By the classification (Brandal, *Commutative Rings whose
Finitely Generated Modules Decompose*, LNM 723 (1979), Main Thm 9.1; in this repo
`IsFGCRing.factor_induction`, `DartLean/Slop/Valuation/FGCStructure.lean`) `R = ∏ᵢ Rᵢ` (finite) with each `Rᵢ` an
almost maximal valuation ring, an almost maximal Bézout domain, or a torch ring.  With `I = ∏ Iᵢ`,
`R ⧸ Iⁿ = ∏ Rᵢ ⧸ Iᵢⁿ`, so `Ŝ = ∏ᵢ (Rᵢ)^_{Iᵢ}` (factors with `Iᵢ = Rᵢ` vanish).  `MP_5_P_168`
(above) reduces everything to one factor; `MP_4_P_168` (quotients) is used repeatedly.

1. **`R` maximal valuation ring** (linearly compact).  A compatible family `(rₙ + Iⁿ)` is a chain
   of cosets with the finite intersection property, so it has a common point: `R → Ŝ` is onto and
   `Ŝ = R ⧸ ⋂ₙ Iⁿ`, FGC by `MP_4_P_168`.
2. **`R` a local FGC ring**, i.e. an almost maximal valuation ring (Gill,
   `isAlmostMaximalValuation_of_isFGCRing`): `Ŝ` is an almost maximal valuation ring by
   `MP_13_P_165` (formalized, `P_165/Meta.lean`: `Ŝ` is uniserial, every nonzero ideal of `Ŝ`
   contains some `ker (Ŝ → R ⧸ Iⁿ)`, and `R ⧸ Iⁿ` is a maximal valuation ring when `Iⁿ ≠ 0`),
   hence FGC (`T_505`, `Kaplansky.isFGCRing_of_isAlmostMaximalValuation`).
3. **`R` a non-local almost maximal Bézout domain** (h-local, `IsFGCRing.isHLocal_of_isDomain`),
   `I ≠ 0`: `I` lies in finitely many maximal ideals and h-locality gives
   `R ⧸ Iⁿ ≅ ∏_{𝔪 ⊇ I} R_𝔪 ⧸ Iⁿ R_𝔪` (same finite index set for all `n`, E. Matlis, *Decomposable
   modules*, Trans. AMS 125 (1966) 147–179; in the repo `quotSatAtEquiv` + `isCoprime_satAt`,
   `DartLean/Slop/CommutativeAlgebra/HLocal.lean`), so `Ŝ = ∏_{𝔪 ⊇ I} (R_𝔪)^_{I R_𝔪}` (`AdicCompletionPi.bijective_of_level`,
   `DartLean/Slop/Completion/AdicCompletionProduct.lean`), a finite product of case-2 completions (each `R_𝔪` is an
   almost maximal valuation domain).
4. **`R` a torch** (`IsTorch`, `P_167/Def.lean`), with nil (`Torch.isNilpotent_of_mem`) uniserial
   minimal prime `P` which is a **waist** (`Torch.le_or_le`).
   * `I ⊄ P`: for every `n`, `Iⁿ ⊄ P` (`P` prime), so `Iⁿ ⊇ P` (waist).  Hence
     `Ŝ = (R ⧸ P)^_{I/P}` with `R ⧸ P` an h-local almost maximal Bézout domain and `I/P ≠ 0`:
     case 2/3.
   * `I ⊆ P`: **either `I² = I` or `I` is nilpotent.**  If `a ∈ I ∖ I²`, then for `b ∈ I` the ideals
     `(b²)`, `(a)` lie below `P`, hence are comparable, and `(a) ⊆ (b²)` would put `a ∈ I²`; so
     `b² ∈ (a)`, and for `b, c ∈ I` with (say) `(c) ⊆ (b)`, `bc ∈ (b²) ⊆ (a)`.  Thus `I² ⊆ (a)`
     and `I^{2k} ⊆ (aᵏ) = 0` for `aᵏ = 0`.  Either way the filtration stabilizes and
     `Ŝ = R ⧸ Iᴺ` (`adicCompletionEquivQuotientOfPowStable`), FGC by `MP_4_P_168`.

*Formalization:* `AdicFGC.isFGCRing_adicCompletion` (`DartLean/Slop/Completion/AdicCompletionFGC.lean`), by
`IsFGCRing.factor_induction` with the motive "FGC ⟹ every completion FGC": case 2 is `MP_13_P_165`
+ `T_505`; case 3 is done for every FGC domain via `AdicCompletionPi.bijective_of_level`; case 4
via `exists_pow_stable_of_le_waist` and the levelwise isomorphism `R ⧸ Iⁿ ≅ (R ⧸ P) ⧸ (I/P)ⁿ`. -/

/-- **`I`-adic completions (`MP_13`) — TRUE.**  DaRT-unrecorded.  See the section docstring above:
`AdicFGC.isFGCRing_adicCompletion`, transported along `NCAdicCompletion.equivAdicCompletion`. -/
@[dart_metaproperty]
theorem MP_13_P_168 : MP_13 P_168 := by
  intro R _ I _ _ hR
  obtain ⟨hcomm, hfgc⟩ := hR
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hc := NCAdicCompletion.Uniserial.isMulCommutative I hcomm
  refine ⟨hc, ?_⟩
  let _ : CommRing (NCAdicCompletion I R) := IsMulCommutative.instCommRing
  exact AdicFGC.isFGCRing_of_ringEquiv (NCAdicCompletion.equivAdicCompletion I).symm
    (AdicFGC.isFGCRing_adicCompletion hfgc I)

end DartLean
