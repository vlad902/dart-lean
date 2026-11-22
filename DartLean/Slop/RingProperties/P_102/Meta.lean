module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Products.PiModuleCoatom

@[expose] public section

universe u

namespace DartLean

open Corner

/-! # Metaproperties of `P_102` (cogenerator ring)

DART's `PROP_000102/metaproperties.yaml` records only `METAPROP_000003` (subrings),
`METAPROP_000004` (quotients) and `METAPROP_000012` (polynomial rings), all *false*.  `MP_8`
(the full-idempotent corner) is **unrecorded there and true**, and is proved here.

Classical background: "`R` is a cogenerator ring" is a Morita-invariant condition — the
cogenerator property of `R_R` transports along any category equivalence, and `eRe` is a
progenerator-image of `R` for a full idempotent `e` (Anderson–Fuller, *Rings and Categories of
Modules*, GTM 13, §§18, 22; Faith, *Algebra II*, §24; Nicholson–Yousif, *Quasi-Frobenius Rings*,
CUP Tracts **158**, §1.5).

**The proof, unwound.**  `P_102` says `Hom_R(-, R)` is faithful *pointwise*: every nonzero
element of every module is detected by some map into `R`.  Given a nonzero `m` in an
`eRe`-module `M`:

* `coind he M = Hom_{eRe}(eR, M)` is the `R`-module corresponding to `M` under the corner
  equivalence, and `subCoindEquiv` (evaluation at `e`) identifies `e • coind he M` with `M`.
  So `m` becomes a nonzero element `m''` of `coind he M`.
* `P_102 R` detects it: some `f' : coind he M →ₗ[R] R` has `f' m'' ≠ 0`.  Since `m''` lies in
  the `e`-part, `y := f' m''` lies in `eR` and is nonzero.
* `eR` is a **finitely generated projective left `eRe`-module** — concretely, fullness
  `1 = ∑ᵢ aᵢ e bᵢ` gives the dual basis `x = ∑ᵢ (x aᵢ e) · (e bᵢ)` with coordinate functionals
  `x ↦ x aᵢ e : eR →ₗ[eRe] eRe`.  So a nonzero `y ∈ eR` has `y aᵢ e ≠ 0` for some `i`, and that
  coordinate functional composed with `e • (-)` applied to `f'` is the required
  `M →ₗ[eRe] eRe` separating `m`.

The last bullet is exactly the step "`eR` embeds in a finite power of `eRe`, so a cogenerator of
`eRe`-Mod lying inside `eR` forces `eRe` itself to be a cogenerator".

**Universes.**  `P_102` carries two universe parameters — one for the ring, one for the
"every module `M`" quantifier — and the statement below pins them equal (`P_102.{u}`), the
same convention as every other use of `P_102` in this repo (`DartLean/Slop/QuasiFrobenius/CogeneratorRing.lean`,
`DartLean/Slop/QuasiFrobenius/OsofskyPF.lean`).  This is not a real restriction on the *property*:
`cogenerates_of_p102` (`DartLean/Slop/QuasiFrobenius/CogeneratorRing.lean`) shows `P_102.{u}.left R` already
implies that `R` cogenerates modules in *every* universe, via the cyclic embedding
`R ⧸ ann m ↪ M`. -/

/-- **`MP_8` for `P_102` (cogenerator ring)**: a full-idempotent corner `eRe` of a left
cogenerator ring `R` is a left cogenerator ring. -/
@[dart_metaproperty]
theorem MP_8_P_102 : MP_8 P_102.{u} := by
  dsimp [MP_8, P_102, RingProperty.left]
  intro R _ e he hfull hR M _ _ m hm
  classical
  -- Transport `m` to the `R`-module `coind he M = Hom_{eRe}(eR, M)`.
  set m'' : ↥(sub he (coind he M)) := (subCoindEquiv he).symm m with hm''
  have hm''0 : (m'' : coind he M) ≠ 0 := by
    intro h
    refine hm ?_
    have h0 : m'' = 0 := Subtype.ext h
    rw [← (subCoindEquiv he).apply_symm_apply m, ← hm'', h0, map_zero]
  obtain ⟨f', hf'⟩ := hR (coind he M) (m'' : coind he M) hm''0
  -- `y = f' m''` lies in `eR` and is nonzero.
  set y : ↥(sub he R) := subMap he f' m'' with hy
  have hy0 : (y : R) ≠ 0 := hf'
  -- Dual basis of `eR` over `eRe` coming from fullness.
  obtain ⟨n, a, b, hsum⟩ := exists_sum_mul_mul_eq_one hfull
  have hex : ∃ i, (y : R) * a i * e ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ i, (y : R) * a i * e = 0 := fun i => by
      by_contra h; exact hcon ⟨i, h⟩
    refine hy0 ?_
    calc (y : R) = (y : R) * ∑ i, a i * e * b i := by rw [hsum, mul_one]
      _ = ∑ i, ((y : R) * a i * e) * b i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by noncomm_ring
      _ = 0 := by simp [hcon']
  obtain ⟨i, hi⟩ := hex
  -- The `i`-th coordinate functional `eR →ₗ[eRe] eRe`.
  refine ⟨({ toFun := fun x => ⟨(x : R) * a i * e, (Subsemigroup.mem_corner_iff he).2
                ⟨by rw [← mul_assoc, ← mul_assoc, show e * (x : R) = (x : R) from x.property],
                  by rw [mul_assoc, he.eq]⟩⟩
             map_add' := fun x z => Subtype.ext (by
               change ((x : R) + (z : R)) * a i * e = (x : R) * a i * e + (z : R) * a i * e
               noncomm_ring)
             map_smul' := fun c x => Subtype.ext (by
               change ((c : he.Corner).val * (x : R)) * a i * e
                 = (c : he.Corner).val * ((x : R) * a i * e)
               noncomm_ring) } : ↥(sub he R) →ₗ[he.Corner] he.Corner).comp
      ((subMap he f').comp (subCoindEquiv he).symm.toLinearMap), ?_⟩
  intro hcontra
  exact hi (congrArg (fun q : he.Corner => q.val) hcontra)

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000102`).  The classic finiteness **split**.

*Finite products* reuse the module-splitting engine `DartLean/Slop/Products/PiModuleCoatom.lean`
(the same engine that settles `P_75` and `P_148`).  Given an `A`-module `M`, `A = ∏ᵢRᵢ`, and
`m ≠ 0`, finiteness of `ι` supplies a coordinate with `eᵢ • m ≠ 0` (`∑ᵢ eᵢ = 1`,
`PiCoatom.exists_piSingle_smul_ne_zero`).  The quotient `Q = M ⧸ Ann(eᵢ)` is then a module over
the *factor* `Rᵢ` with the **same** submodule lattice (`PiCoatom.smul_eq`: `a` acts as `aᵢ`), and
`m` survives into it, so `Rᵢ`'s cogenerator property yields `g : Q →ₗ[Rᵢ] Rᵢ` with `g m̄ ≠ 0`.
Pushing forward by `x ↦ Pi.single i (g x̄)` gives the required `A`-functional.

*Infinite products* fail, and `∑ᵢ eᵢ = 1` is exactly what is missing.  In `B = ∏_ℕ 𝔽₂` take
`M = B ⧸ (⊕_ℕ 𝔽₂)`, nonzero because `1` is not finitely supported.  Every coordinate idempotent
`eⱼ` *is* finitely supported, so `eⱼ • m̄ = 0` for the class `m̄` of `1`; hence for any
`f : M →ₗ[B] B`, `eⱼ · f(m̄) = f(eⱼ • m̄) = 0`, whose `j`-th coordinate reads `f(m̄)ⱼ = 0`.  So
`Hom_B(M, B) = 0` while `M ≠ 0`: `B` is not a cogenerator ring.  (Equivalently, and classically:
a cogenerator ring is self-injective *and* finitely cogenerated — it is a PF ring — and `∏_ℕ 𝔽₂`
fails the second half, cf. `not_MP_6_P_78`/`not_MP_6_P_103`.) -/

/-- **`MP_5` is TRUE for `P_102`**: a finite product of left cogenerator rings is a left
cogenerator ring. -/
@[dart_metaproperty]
theorem MP_5_P_102 : MP_5.{u} P_102.{u} := by
  classical
  dsimp [MP_5, P_102, RingProperty.left]
  intro ι _ _ R _ hR M _ _ m hm
  -- Some coordinate idempotent does not kill `m`; work in `Q = M ⧸ Ann(e i)`.
  obtain ⟨i, hi⟩ := PiCoatom.exists_piSingle_smul_ne_zero R M hm
  set q : PiCoatom.Q R M i := Submodule.Quotient.mk m with hq
  have hq0 : q ≠ 0 := by
    intro h
    exact hi ((PiCoatom.mem_ann R M i).mp ((Submodule.Quotient.mk_eq_zero _).mp h))
  obtain ⟨g, hg⟩ := hR i (PiCoatom.Q R M i) q hq0
  -- `a * Pi.single i y = Pi.single i (a i * y)`, so `x ↦ Pi.single i (g x̄)` is `A`-linear.
  have hmul : ∀ (a : ∀ j, R j) (y : R i),
      a * (Pi.single i y : ∀ j, R j) = Pi.single i (a i * y) := by
    intro a y
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  refine ⟨{ toFun := fun x => Pi.single i (g (Submodule.Quotient.mk x))
            map_add' := by intro x y; simp [Pi.single_add]
            map_smul' := by
              intro a x
              have hsm : (Submodule.Quotient.mk (a • x) : PiCoatom.Q R M i)
                  = (a i) • (Submodule.Quotient.mk x : PiCoatom.Q R M i) := by
                rw [← PiCoatom.smul_eq R M i a, Submodule.Quotient.mk_smul]
              simp only [RingHom.id_apply, hsm, map_smul, smul_eq_mul, hmul] }, ?_⟩
  intro hc
  exact hg (by simpa using congrFun hc i)

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000102`).  **Both are TRUE.**

Being a cogenerator ring is a **Morita invariant** (Anderson–Fuller, *Rings and Categories of
Modules*, GTM **13**, §§18, 21–22: a cogenerator is carried to a cogenerator by any category
equivalence, and cogenerator-ness of the regular module is detected by the pointwise faithfulness
of `Hom(-, R)`; see also Faith, *Algebra II*, §24, and Nicholson–Yousif, *Quasi-Frobenius Rings*,
CUP Tracts **158**, §1.5, where "`R` is a cogenerator ring" is `R` left PF).

`MP_2` is proved here by running the corner equivalence **backwards**, the same shape as
`Corner.injective_matrix_of_index` (`DartLean/Slop/Matrix/CornerMorita.lean`) uses for `P_80`:

* `E_{i₀i₀}` is a **full** idempotent of `A = Mₙ(R)` whose corner is `R` (`Corner.matrixUnit_full`,
  `Corner.matrixCornerEquiv`), so it suffices to prove the general statement
  `P102.p102_of_corner`: *if `eAe` is a left cogenerator ring for a full idempotent `e`, so is
  `A`*.
* Given `0 ≠ m` in an `A`-module `M`, fullness supplies `t` with `(e t) • m ≠ 0`
  (`Corner.eq_of_smul_eq`), i.e. a nonzero element `m'` of the `eAe`-module `e • M`.
* `eAe` cogenerates, so some `g : e•M →ₗ[eAe] eAe` has `g m' ≠ 0`.  Composing with
  `Corner.spanIdealEquiv he ⊤ : e • (Ae) ≃ₗ[eAe] eAe` turns `g` into a map `e•M → e•(Ae)`, and
  **fullness of the corner functor** (`Corner.functor_full`) lifts it to an honest `A`-linear
  `φ : M →ₗ[A] Ae`.
* `Ae ⊆ A`, so `φ` composed with the inclusion is the required functional: if it killed `m` it
  would kill `(e t) • m = m'`, hence `g m' = 0`.

Note that only *one* copy of the column ideal `Ae` is needed — no `A ≅ (Ae)ⁿ` decomposition —
because `Ae` is a *submodule* of `A`, and a functional into a submodule of `C` is a functional
into `C`.

`MP_1` is then free from `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) together with
`MP_8_P_102` above. -/

namespace P102

/-- **Reverse transfer of the cogenerator property along a full idempotent.**  If the corner
`eAe` of a full idempotent `e` is a left cogenerator ring, then so is `A`.  (Anderson–Fuller,
GTM **13**, §22: `Ae` is a progenerator with `End_A(Ae) ≅ eAe`, and a cogenerator of
`eAe`-Mod pulls back to the cogenerator `Ae` of `A`-Mod, which is a summand of `A`.) -/
theorem p102_of_corner {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)
    (hfull : TwoSidedIdeal.span ({e} : Set A) = ⊤)
    (hQ : P_102.{u}.left he.Corner) : P_102.{u}.left A := by
  classical
  intro M _ _ m hm
  -- Fullness: some `e`-component of `m` is nonzero.
  obtain ⟨t, ht⟩ : ∃ t : A, (e * t) • m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm (eq_of_smul_eq hfull fun t => by rw [hcon t, smul_zero])
  set m' : ↥(sub he M) := toSub he t m with hm'def
  have hm'0 : m' ≠ 0 := fun h => ht (by simpa [hm'def] using congrArg Subtype.val h)
  -- The corner ring cogenerates the `eAe`-module `e • M`.
  obtain ⟨g, hg⟩ := hQ ↥(sub he M) m' hm'0
  -- `e • (A e) ≅ eAe`, so `g` becomes a map into the `e`-part of the left ideal `Ae`.
  set I : Ideal A := spanIdeal he (⊤ : Ideal he.Corner) with hIdef
  let ψ : ↥(sub he ↥I) ≃ₗ[he.Corner] he.Corner :=
    (spanIdealEquiv he (⊤ : Ideal he.Corner)).trans Submodule.topEquiv
  let g' : ↥(sub he M) →ₗ[he.Corner] ↥(sub he ↥I) := ψ.symm.toLinearMap ∘ₗ g
  -- Fullness of the corner functor lifts it to an `A`-linear map `M → Ae`.
  have hFull : (functor he).Full := functor_full he hfull
  obtain ⟨φ, hφ⟩ := hFull.map_surjective (X := ModuleCat.of A M) (Y := ModuleCat.of A ↥I)
    (ModuleCat.ofHom g')
  have hsub : subMap he φ.hom = g' := by
    rw [← functor_map_hom he φ, hφ]
    rfl
  refine ⟨I.subtype ∘ₗ φ.hom, ?_⟩
  intro hzero
  have hφm : φ.hom m = 0 := Subtype.ext hzero
  have h1 : subMap he φ.hom m' = 0 := by
    refine Subtype.ext ?_
    rw [subMap_val]
    have : (m' : M) = (e * t) • m := rfl
    rw [this, map_smul, hφm, smul_zero]
    rfl
  rw [hsub] at h1
  refine hg ?_
  have := congrArg ψ h1
  simpa [g'] using this

end P102

/-- **`MP_2` is TRUE for `P_102`**: `Mₙ(R)` is a left cogenerator ring whenever `R` is.
DART-unrecorded (`METAPROP_000002` has no record for `PROP_000102`).  (Anderson–Fuller, GTM **13**, §§18, 22; Faith, *Algebra II*, §24.) -/
@[dart_metaproperty]
theorem MP_2_P_102 : MP_2 P_102.{u} := by
  dsimp [MP_2]
  intro R _ n hn hR
  refine P102.p102_of_corner (Corner.matrixUnit_idem (R := R) ⟨0, hn⟩)
    (Corner.matrixUnit_full ⟨0, hn⟩) ?_
  exact P_102.well_defined (Corner.matrixCornerEquiv (R := R) ⟨0, hn⟩).symm hR

/-- **`MP_1` is TRUE for `P_102`**: being a left cogenerator ring is a Morita invariant.
DART-unrecorded (`METAPROP_000001` has no record for `PROP_000102`).  Immediate from `MP_2_P_102` and `MP_8_P_102` via `MP_1_of_MP_2_and_MP_8`. -/
@[dart_metaproperty]
theorem MP_1_P_102 : MP_1 P_102.{u} :=
  MP_1_of_MP_2_and_MP_8 MP_2_P_102 MP_8_P_102

end DartLean
