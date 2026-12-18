module

public import DartLean.Slop.FPF.FPFOreHull
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Finite irreducible tests for zero left annihilators

A *test* of a ring `R` is a ring homomorphism `π : R →+* End_D(V)` with `V` a nonzero
finite-dimensional vector space over a division ring `D`, irreducible among `π(R)`-invariant
`D`-subspaces.

* `exists_tests`: when `R` has finite left uniform dimension, finitely many tests detect zero left
  annihilators. The left hull quotient `L = (End_R(E(_R R)) ⧸ Δ)ᵐᵒᵖ` is semisimple
  (`HullSemisimpleRep.isSemisimpleRing`, Lam, *Lectures on Modules and Rings*, Thm 13.1), and an
  element has zero left annihilator iff its image in `L` is a unit. Wedderburn–Artin writes `L` as a
  finite product of matrix rings; take a maximal flag of invariant subspaces in each row space.
* `Test.matrix n`: the amplification of a test to `Mₙ(R)` acting on `Vⁿ`.
* `prime_range`, `wellFoundedGT_leftAnnihilator`: the image of a test is prime and has ACC on left
  annihilators.
* `ker_eq_bot_of_clears`: an operator through which enough of the image factors is injective.
* `LeftOrder.isUnit_of_ker_eq`: a left order and a test with the same kernel have the same units. -/

namespace DartLean.CrossedFPFOre

open MulOpposite BilateralFPF

universe u

/-- A finite-dimensional irreducible representation of `R` over a division ring. -/
structure Test (R : Type u) [Ring R] where
  D : Type u
  [divisionRing : DivisionRing D]
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module D V]
  [finiteDimensional : FiniteDimensional D V]
  [nontrivial : Nontrivial V]
  π : R →+* Module.End D V
  irreducible : ∀ W : Submodule D V, (∀ r : R, ∀ v ∈ W, π r v ∈ W) → W = ⊥ ∨ W = ⊤

attribute [instance] Test.divisionRing Test.addCommGroup Test.module Test.finiteDimensional
  Test.nontrivial

variable {R : Type u} [Ring R]

namespace Test

variable (t : Test R)

/-- The kernel of a test, a two-sided ideal. -/
abbrev ker : TwoSidedIdeal R := TwoSidedIdeal.ker t.π

/-- The image of `x` has zero left annihilator in the image ring `π(R)`. -/
def LeftRegular (x : R) : Prop := ∀ y : R, t.π (y * x) = 0 → t.π y = 0

/-- Matrices of endomorphisms act on column vectors (Mathlib's `endVecRingEquivMatrixEnd`). -/
noncomputable def endVec (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] (n : ℕ) :
    Matrix (Fin n) (Fin n) (Module.End D V) ≃+* Module.End D (Fin n → V) :=
  (endVecRingEquivMatrixEnd (Fin n) D V).symm

theorem endVec_apply {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (Module.End D V)) (v : Fin n → V) (i : Fin n) :
    endVec D V n X v i = ∑ j, X i j (v j) :=
  rfl

/-- **Irreducibility of the amplified test.** If `W ⊆ Vⁿ` is invariant under `Mₙ(π(R))` and
contains `w ≠ 0` with `w_j ≠ 0`, the matrix units `E_{ij} r` put `π(r) w_j` in coordinate `i`;
the `D`-span of `π(R) w_j` is `V` by irreducibility, so `W = Vⁿ`. -/
theorem matrix_irreducible (n : ℕ) (W : Submodule t.D (Fin n → t.V))
    (hW : ∀ X : Matrix (Fin n) (Fin n) R, ∀ v ∈ W, endVec t.D t.V n (X.map t.π) v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw0 (funext h)
  have hsingle (i : Fin n) (r : R) : Pi.single i (t.π r (w j)) ∈ W := by
    have h := hW (Matrix.single i j r) w hwW
    convert h using 1
    funext k
    rw [endVec_apply]
    by_cases hk : k = i
    · subst hk
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
        (by simp)]
      simp
    · simp [hk, Ne.symm hk]
  let S := Submodule.span t.D (Set.range fun r : R => t.π r (w j))
  have hS : S = ⊤ := by
    refine (t.irreducible S fun r v hv => ?_).resolve_left fun h0 => hj ?_
    · have hle : S ≤ S.comap (t.π r) := Submodule.span_le.mpr (by
        rintro _ ⟨s, rfl⟩
        change t.π r (t.π s (w j)) ∈ S
        rw [← mul_apply_eq_comp, ← map_mul]
        exact Submodule.subset_span ⟨r * s, rfl⟩)
      exact hle hv
    · have : w j ∈ S := Submodule.subset_span ⟨1, by simp⟩
      rwa [h0, Submodule.mem_bot] at this
  have hall (i : Fin n) (v : t.V) : Pi.single i v ∈ W := by
    have hle : S ≤ W.comap (LinearMap.single t.D (fun _ : Fin n => t.V) i) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨r, rfl⟩
        exact hsingle i r)
    exact hle (hS ▸ Submodule.mem_top : v ∈ S)
  refine eq_top_iff.mpr fun u _ => ?_
  rw [← Finset.univ_sum_single u]
  exact W.sum_mem fun i _ => hall i (u i)

/-- The amplification of a test to `Mₙ(R)`, acting on `Vⁿ`. -/
noncomputable def matrix (n : ℕ) [NeZero n] : Test (Matrix (Fin n) (Fin n) R) where
  D := t.D
  V := Fin n → t.V
  π := (endVec t.D t.V n).toRingHom.comp t.π.mapMatrix
  irreducible W hW := t.matrix_irreducible n W hW

theorem matrix_π_apply (n : ℕ) [NeZero n] (X : Matrix (Fin n) (Fin n) R) :
    (t.matrix n).π X = endVec t.D t.V n (X.map t.π) :=
  rfl

end Test

section Rep

variable {D W : Type u} [DivisionRing D] [AddCommGroup W] [Module D W]

/-- The subrepresentation on an invariant subspace. -/
private noncomputable def restrictRep (ρ : R →+* Module.End D W) (W' : Submodule D W)
    (h : ∀ r : R, ∀ v ∈ W', ρ r v ∈ W') : R →+* Module.End D W' where
  toFun r := (ρ r).restrict (h r)
  map_one' := by ext; simp
  map_mul' r s := by ext; simp [mul_apply_eq_comp]
  map_zero' := by ext; simp
  map_add' r s := by ext; simp

/-- The quotient representation by an invariant subspace. -/
private noncomputable def quotRep (ρ : R →+* Module.End D W) (W' : Submodule D W)
    (h : ∀ r : R, ∀ v ∈ W', ρ r v ∈ W') : R →+* Module.End D (W ⧸ W') where
  toFun r := W'.mapQ W' (ρ r) (h r)
  map_one' := by ext; simp
  map_mul' r s := by ext; simp [mul_apply_eq_comp]
  map_zero' := by ext; simp
  map_add' r s := by ext; simp

omit [AddCommGroup W] [Module D W] in
private theorem isUnit_iff_injective' {U : Type*} [AddCommGroup U] [Module D U]
    [FiniteDimensional D U] (T : Module.End D U) : IsUnit T ↔ Function.Injective T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]

/-- Block triangularity: an endomorphism preserving `W'` is invertible iff it is invertible on
`W'` and on `W ⧸ W'`. -/
private theorem isUnit_iff_restrict_mapQ [FiniteDimensional D W] (T : Module.End D W)
    (W' : Submodule D W) (h : ∀ v ∈ W', T v ∈ W') :
    IsUnit T ↔ IsUnit (T.restrict h) ∧ IsUnit (W'.mapQ W' T h) := by
  rw [isUnit_iff_injective', isUnit_iff_injective', isUnit_iff_injective']
  constructor
  · intro hT
    have hres : Function.Injective (T.restrict h) := fun x y hxy =>
      Subtype.ext (hT (congrArg Subtype.val hxy))
    refine ⟨hres, ?_⟩
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W' q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hres ⟨T x, hq⟩
    have hxy : (y : W) = x := hT (congrArg Subtype.val hy)
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, ← hxy]
    exact y.property
  · rintro ⟨hres, hq⟩
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hxW : x ∈ W' := by
      rw [← Submodule.Quotient.mk_eq_zero]
      apply hq
      rw [Submodule.mapQ_apply, hx, Submodule.Quotient.mk_zero, map_zero]
    have h0 : T.restrict h ⟨x, hxW⟩ = 0 := Subtype.ext (by simpa using hx)
    have := hres (h0.trans (map_zero _).symm)
    exact (Submodule.mem_bot D).mpr (congrArg Subtype.val this)

private theorem exists_tests_of_rep_aux (n : ℕ) : ∀ {W : Type u} [AddCommGroup W] [Module D W]
    [FiniteDimensional D W] (ρ : R →+* Module.End D W), Module.finrank D W = n →
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Test R), ∀ c : R,
      IsUnit (ρ c) ↔ ∀ i, IsUnit ((t i).π c) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ _ ρ hn
  by_cases hW : Subsingleton W
  · refine ⟨Empty, inferInstance, Empty.elim, fun c => ?_⟩
    simp only [IsEmpty.forall_iff, iff_true]
    have : Subsingleton (Module.End D W) := inferInstance
    exact isUnit_of_subsingleton _
  rw [not_subsingleton_iff_nontrivial] at hW
  let S : Set (Submodule D W) := {U | U ≠ ⊥ ∧ ∀ r : R, ∀ v ∈ U, ρ r v ∈ U}
  obtain ⟨W', ⟨hW'0, hinv⟩, hmin⟩ := WellFounded.has_min wellFounded_lt S
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  have : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hW'0
  let t₀ : Test R :=
    { D := D, V := W', π := restrictRep ρ W' hinv
      irreducible := fun U hU => by
        by_cases hU0 : U = ⊥
        · exact Or.inl hU0
        right
        let U' := U.map W'.subtype
        have hU'le : U' ≤ W' := by
          rintro _ ⟨y, -, rfl⟩
          exact y.property
        have hU'S : U' ∈ S := by
          refine ⟨fun h0 => hU0 ?_, ?_⟩
          · exact Submodule.map_injective_of_injective W'.injective_subtype
              (h0.trans (Submodule.map_bot _).symm)
          · rintro r _ ⟨y, hy, rfl⟩
            exact ⟨_, hU r y hy, rfl⟩
        have heq : U' = W' := by
          by_contra hne
          exact hmin U' hU'S (lt_of_le_of_ne hU'le hne)
        refine eq_top_iff.mpr fun x _ => ?_
        have hx : (x : W) ∈ U' := by rw [heq]; exact x.property
        obtain ⟨y, hy, hyx⟩ := hx
        rwa [Subtype.ext hyx] at hy }
  have hlt : Module.finrank D (W ⧸ W') < n := by
    have h1 := W'.finrank_quotient_add_finrank
    have h2 : 0 < Module.finrank D W' := Module.finrank_pos
    omega
  obtain ⟨ι, _, t, ht⟩ := ih _ hlt (quotRep ρ W' hinv) rfl
  refine ⟨Option ι, inferInstance, fun o => o.elim t₀ t, fun c => ?_⟩
  rw [isUnit_iff_restrict_mapQ (ρ c) W' (hinv c), Option.forall]
  exact and_congr Iff.rfl (ht c)

end Rep

/-- **Flag refinement.** A representation on a finite-dimensional space decomposes into
finitely many tests detecting invertibility: choose a minimal nonzero invariant subspace `W'`
(it is irreducible), recurse on `W ⧸ W'` (smaller dimension), and use that an endomorphism
preserving `W'` is bijective iff it is bijective on `W'` and on `W ⧸ W'`. Strong induction on `finrank`. -/
theorem exists_tests_of_rep {D W : Type u} [DivisionRing D] [AddCommGroup W] [Module D W]
    [FiniteDimensional D W] (ρ : R →+* Module.End D W) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Test R), ∀ c : R,
      IsUnit (ρ c) ↔ ∀ i, IsUnit ((t i).π c) :=
  exists_tests_of_rep_aux _ ρ rfl

/-- **Tests of a semisimple representation.** By Wedderburn–Artin
(`IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing`), `Q ≃ ∏ₖ M_{dₖ}(Dₖ)`; a unit of
the product is a unit in each block, and `M_d(D)` (equivalently `M_d(D)ᵐᵒᵖ`) acts faithfully on
the row space `Fin d → D` by `v ↦ v ᵥ* M` (`Matrix.toLinearMapRight'`, left `D`-linear,
anti-multiplicative), with units acting bijectively. Apply `exists_tests_of_rep` to each block
and concatenate (a `Σ` index type). -/
theorem exists_tests_of_semisimple {Q : Type u} [Ring Q] [IsSemisimpleRing Q] (φ : R →+* Q) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Test R), ∀ c : R,
      IsUnit (φ c) ↔ ∀ i, IsUnit ((t i).π c) := by
  classical
  obtain ⟨n, D, d, _, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing Q
  have hfin (k : Fin n) : Module.Finite (D k)ᵐᵒᵖ (D k) :=
    ⟨⟨{1}, eq_top_iff.mpr fun x _ => by
      simpa using Submodule.mem_span_singleton.mpr ⟨op x, by simp⟩⟩⟩
  let ρ (k : Fin n) : R →+* Module.End (D k)ᵐᵒᵖ (Fin (d k) → D k) :=
    (Test.endVec (D k)ᵐᵒᵖ (D k) (d k)).toRingHom.comp
      ((RingEquiv.moduleEndSelfOp (D k)).mapMatrix.toRingHom.comp
        ((Pi.evalRingHom _ k).comp (e.toRingHom.comp φ)))
  have hρ (c : R) : IsUnit (φ c) ↔ ∀ k, IsUnit (ρ k c) := by
    rw [← MulEquiv.isUnit_map e, Pi.isUnit_iff]
    refine forall_congr' fun k => ?_
    change _ ↔ IsUnit ((Test.endVec (D k)ᵐᵒᵖ (D k) (d k))
      ((RingEquiv.moduleEndSelfOp (D k)).mapMatrix (e (φ c) k)))
    rw [MulEquiv.isUnit_map, MulEquiv.isUnit_map]
  choose ι hι t ht using fun k => exists_tests_of_rep (ρ k)
  refine ⟨Σ k, ι k, inferInstance, fun p => t p.1 p.2, fun c => ?_⟩
  rw [hρ, Sigma.forall]
  exact forall_congr' fun k => ht k c

/-- **The left hull detects zero left annihilators.** Take `ι : R → E` an injective hull of
`_R R`, `Q = End_R(E) ⧸ Δ` (semisimple by `HullSemisimpleRep.isSemisimpleRing`, hence Dedekind
finite) and `φ = (multiplierClass hι).op ∘ opOp : R →+* Qᵐᵒᵖ` as in
`BilateralFPF.exists_leftHull`. The unit criterion is
`BilateralFPF.isUnit_multiplierClass_iff`. -/
theorem exists_leftHull_semisimple (h85 : P_85.left R) :
    ∃ (Q : Type u) (_ : Ring Q) (_ : IsSemisimpleRing Q) (φ : R →+* Q), ∀ c : R,
      IsUnit (φ c) ↔ ∀ x : R, x * c = 0 → x = 0 := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hss : IsSemisimpleRing (Module.End R E ⧸ QCNonIBN.singularIdeal R E) :=
    HullSemisimpleRep.isSemisimpleRing hι h85
  refine ⟨_, inferInstance, inferInstance,
    (FPFHullTrace.multiplierClass hι).op.comp (RingEquiv.opOp R).toRingHom, fun c => ?_⟩
  exact isUnit_op.trans (BilateralFPF.isUnit_multiplierClass_iff hι inferInstance c)

/-- **Finitely many tests detect zero left annihilators** in a ring of finite left uniform
dimension. -/
theorem exists_tests (h85 : P_85.left R) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Test R), ∀ c : R,
      (∀ x : R, x * c = 0 → x = 0) ↔ ∀ i, IsUnit ((t i).π c) := by
  obtain ⟨Q, _, _, φ, hφ⟩ := exists_leftHull_semisimple h85
  obtain ⟨ι, _, t, ht⟩ := exists_tests_of_semisimple φ
  exact ⟨ι, inferInstance, t, fun c => (hφ c).symm.trans (ht c)⟩

/-- The `D`-span of the orbit `π(R) v` of a nonzero vector is `V` (irreducibility). -/
theorem orbit_span_eq_top (t : Test R) {v : t.V} (hv : v ≠ 0) :
    Submodule.span t.D (Set.range fun r : R => t.π r v) = ⊤ := by
  refine (t.irreducible _ fun r w hw => ?_).resolve_left fun h => hv ?_
  · have hle : Submodule.span t.D (Set.range fun r : R => t.π r v) ≤
        (Submodule.span t.D (Set.range fun r : R => t.π r v)).comap (t.π r) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨r', rfl⟩
        exact Submodule.subset_span ⟨r * r', by simp [map_mul]⟩)
    exact hle hw
  · have : v ∈ Submodule.span t.D (Set.range fun r : R => t.π r v) :=
      Submodule.subset_span ⟨1, by simp⟩
    rwa [h, Submodule.mem_bot] at this

/-- **Finite cyclic families.** For `v ≠ 0` the `D`-span of `π(R) v` is invariant, hence `V`;
by finite dimension finitely many `π(rᵢ) v` span, so `π(u)` killing all of them is zero. -/
theorem Test.exists_spanning (t : Test R) {v : t.V} (hv : v ≠ 0) :
    ∃ (k : ℕ) (r : Fin k → R), ∀ u : R, (∀ i, t.π (u * r i) v = 0) → t.π u = 0 := by
  classical
  let S : Set t.V := Set.range fun r : R => t.π r v
  have htop : Submodule.span t.D S = ⊤ := by
    refine (t.irreducible _ fun r w hw => ?_).resolve_left ?_
    · have hle : Submodule.span t.D S ≤ (Submodule.span t.D S).comap (t.π r) :=
        Submodule.span_le.mpr (by
          rintro _ ⟨r', rfl⟩
          exact Submodule.subset_span ⟨r * r', by simp [map_mul, mul_apply_eq_comp]⟩)
      exact hle hw
    · intro h
      have hmem : v ∈ Submodule.span t.D S := Submodule.subset_span ⟨1, by simp⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hv hmem
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent t.D S
  have : Fintype B := hBli.setFinite.fintype
  have hr (x : B) : ∃ r : R, t.π r v = x := hBS x.property
  choose r hr using hr
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B, fun i => r (e.symm i), fun u hu => ?_⟩
  have hker : Submodule.span t.D S ≤ LinearMap.ker (t.π u) := by
    rw [← hBspan]
    refine Submodule.span_le.mpr fun x hx => ?_
    have h := hu (e ⟨x, hx⟩)
    exact LinearMap.mem_ker.mpr
      (by simpa only [Equiv.symm_apply_apply, map_mul, mul_apply_eq_comp, hr] using h)
  rw [htop] at hker
  exact LinearMap.ext fun w => hker Submodule.mem_top

/-- For `a ∈ W` and `w ∈ ker x`, apply `hx` at `v = a w`:
`π(r) (a w) = y (x w) = 0`, so `a w = 0`. Hence `ker x` lies in the intersection `K₀` of the
kernels of all members of `W`. `K₀` is `π(R)`-invariant (`a π(r) ∈ W`) and proper (some `a ∈ W`
is nonzero), so `K₀ = 0`; no least-rank step is needed in this form of the hypothesis. -/
theorem ker_eq_bot_of_clears (t : Test R) (W : Set (Module.End t.D t.V))
    (hW0 : ∃ a ∈ W, a ≠ 0)
    (hWr : ∀ a ∈ W, ∀ r : R, a * t.π r ∈ W) (x : Module.End t.D t.V)
    (hx : ∀ a ∈ W, ∀ v ∈ LinearMap.range a, v ≠ 0 →
      ∃ (r : R) (y : Module.End t.D t.V), t.π r * a = y * x ∧ t.π r v ≠ 0) :
    LinearMap.ker x = ⊥ := by
  -- The minimum-rank step is not needed in this form of the hypothesis: for `a ∈ W` and
  -- `w ∈ ker x`, `hx` at `v = a w` gives `π(r) (a w) = y (x w) = 0`, so `ker x ⊆ ker a`.
  have hkey (a) (ha : a ∈ W) : LinearMap.ker x ≤ LinearMap.ker a := by
    intro w hw
    by_contra hw0
    obtain ⟨r, y, hry, hrv⟩ := hx a ha (a w) ⟨w, rfl⟩ hw0
    apply hrv
    have h := LinearMap.congr_fun hry w
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.mem_ker.mp hw, map_zero] at h
    exact h
  let K₀ : Submodule t.D t.V := ⨅ a : W, LinearMap.ker (a : Module.End t.D t.V)
  have hK₀ (v : t.V) : v ∈ K₀ ↔ ∀ a ∈ W, a v = 0 := by
    simp [K₀, Submodule.mem_iInf]
  have hK : K₀ = ⊥ := by
    refine (t.irreducible K₀ fun r v hv => ?_).resolve_right ?_
    · rw [hK₀] at hv ⊢
      intro a ha
      exact hv _ (hWr a ha r)
    · intro htop
      obtain ⟨a, ha, ha0⟩ := hW0
      apply ha0
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ K₀ := htop ▸ Submodule.mem_top
      exact (hK₀ v).mp hv a ha
  refine eq_bot_iff.mpr fun w hw => ?_
  rw [← hK, hK₀]
  exact fun a ha => hkey a ha hw

/-- **The image of a test is prime.** For `a, b ≠ 0` choose `v` with `b v ≠ 0`; the span of
`T b v` is `V`, so some `a t b v ≠ 0`. -/
theorem prime_range (t : Test R) (a b : t.π.range) (h : ∀ r : t.π.range, a * r * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  refine Or.inl ?_
  obtain ⟨v, hv⟩ : ∃ v, (b : Module.End t.D t.V) v ≠ 0 := by
    by_contra! h0
    exact hb (Subtype.ext (LinearMap.ext h0))
  apply Subtype.ext
  refine LinearMap.ext_on_range (orbit_span_eq_top t hv) fun r => ?_
  have := congrArg (fun x : t.π.range => (x : Module.End t.D t.V) v) (h ⟨t.π r, r, rfl⟩)
  simpa [mul_apply_eq_comp] using this

/-- **ACC on left annihilators in a ring of operators.** Send an annihilator `J` to
`K_J = ⨅_{x ∈ J} ker x`; then `J = {x | K_J ≤ ker x}` (it contains the images of the defining
set), so `J ↦ K_J` is strictly antitone and `Submodule D V` has DCC (finite dimension). -/
theorem wellFoundedGT_leftAnnihilator {D V : Type u} [DivisionRing D] [AddCommGroup V]
    [Module D V] [FiniteDimensional D V] (T : Subring (Module.End D V)) :
    WellFoundedGT {J : Ideal T // ∃ X : Set T, J = leftAnnihilator X} := by
  let φ : {J : Ideal T // ∃ X : Set T, J = leftAnnihilator X} → Submodule D V :=
    fun J => ⨅ (y : T) (_ : y ∈ J.val), LinearMap.ker (y : Module.End D V)
  have key (J : {J : Ideal T // ∃ X : Set T, J = leftAnnihilator X}) (y : T) :
      y ∈ J.val ↔ φ J ≤ LinearMap.ker (y : Module.End D V) := by
    refine ⟨fun hy => iInf₂_le y hy, fun hle => ?_⟩
    obtain ⟨X, hX⟩ := J.property
    rw [hX, mem_leftAnnihilator]
    intro x hx
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    have hw : (x : Module.End D V) w ∈ φ J := by
      simp only [φ, Submodule.mem_iInf]
      intro y' hy'
      rw [hX, mem_leftAnnihilator] at hy'
      have := congrArg (fun z : T => (z : Module.End D V) w) (hy' x hx)
      simpa [mul_apply_eq_comp] using this
    simpa [mul_apply_eq_comp] using hle hw
  have hanti : StrictAnti φ := by
    intro J J' hlt
    refine lt_of_le_of_ne (le_iInf₂ fun y hy => iInf₂_le y (hlt.le hy)) fun heq => ?_
    exact hlt.not_ge fun y hy => (key J y).mpr (heq ▸ (key J' y).mp hy)
  exact hanti.wellFoundedGT

namespace LeftOrder

variable (o : LeftOrder R)

/-- **A unit of a left order is invertible in every test with the same kernel.**
Let `U = {v | ∃ d, IsUnit (f d) ∧ π(d) v = 0}`. It is a `D`-subspace: for `d₁, d₂` clear
`f(d₂) f(d₁)⁻¹` on the left, `f(e) f(d₂) = f(b) f(d₁)`, so `π(e d₂) = π(b d₁)` kills both
vectors (the kernels agree). It is `π(R)`-invariant: clear `f(t) f(d)⁻¹`. If `U = V`, a common
denominator of a basis has `π(d) = 0`, hence `f(d) = 0`, contradicting `IsUnit (f d)` in the
nontrivial `A`. So `U = 0` by irreducibility and `π(c)` is injective, hence bijective. -/
theorem isUnit_of_ker_eq (t : Test R) (hker : o.ker = t.ker) {c : R} (hc : IsUnit (o.f c)) :
    IsUnit (t.π c) := by
  have hk (x y : R) (h : o.f x = o.f y) : t.π x = t.π y := by
    have hm : x - y ∈ o.ker := (TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, h, sub_self])
    rw [hker] at hm
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (TwoSidedIdeal.mem_ker _).mp hm)
  -- a common left multiple of two denominators
  have hcommon (d₁ d₂ : R) (h₁ : IsUnit (o.f d₁)) :
      ∃ e b : R, IsUnit (o.f e) ∧ t.π (e * d₂) = t.π (b * d₁) := by
    obtain ⟨e, b, he, hb⟩ := o.clears (o.f d₂ * ↑h₁.unit⁻¹)
    refine ⟨e, b, he, hk _ _ ?_⟩
    rw [map_mul, map_mul, ← hb, mul_assoc, mul_assoc, IsUnit.val_inv_mul, mul_one]
  -- a denominator with maximal kernel
  obtain ⟨K, ⟨d₀, hd₀, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian t.D t.V)
    {K | ∃ d : R, IsUnit (o.f d) ∧ LinearMap.ker (t.π d) = K} ⟨_, 1, by simp, rfl⟩
  have hsub (d : R) (hd : IsUnit (o.f d)) :
      LinearMap.ker (t.π d) ≤ LinearMap.ker (t.π d₀) := by
    obtain ⟨e, b, he, heb⟩ := hcommon d₀ d hd₀
    have hge : LinearMap.ker (t.π d₀) ≤ LinearMap.ker (t.π (e * d)) := fun v hv => by
      rw [LinearMap.mem_ker, heb, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hv,
        map_zero]
    have hge' : LinearMap.ker (t.π d) ≤ LinearMap.ker (t.π (e * d)) := fun v hv => by
      rw [LinearMap.mem_ker, map_mul, mul_apply_eq_comp, LinearMap.mem_ker.mp hv, map_zero]
    have heq : LinearMap.ker (t.π d₀) = LinearMap.ker (t.π (e * d)) := by
      by_contra hne
      exact hmax _ ⟨e * d, by rw [map_mul]; exact he.mul hd, rfl⟩ (lt_of_le_of_ne hge hne)
    exact heq ▸ hge'
  have hinv (r : R) (v : t.V) (hv : v ∈ LinearMap.ker (t.π d₀)) :
      t.π r v ∈ LinearMap.ker (t.π d₀) := by
    obtain ⟨e, b, he, heb⟩ := hcommon d₀ r hd₀
    apply hsub e he
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← map_mul, heb, map_mul,
      mul_apply_eq_comp, LinearMap.mem_ker.mp hv, map_zero]
  have hbot : LinearMap.ker (t.π d₀) = ⊥ := by
    refine (t.irreducible _ hinv).resolve_right fun htop => ?_
    have h0 : t.π d₀ = 0 := LinearMap.ker_eq_top.mp htop
    have hd : d₀ ∈ t.ker := (TwoSidedIdeal.mem_ker _).mpr h0
    rw [← hker] at hd
    have : o.f d₀ = 0 := (TwoSidedIdeal.mem_ker _).mp hd
    exact not_isUnit_zero (this ▸ hd₀)
  exact (LinearMap.isUnit_iff_ker_eq_bot _).mpr (le_bot_iff.mp (hbot ▸ hsub c hc))

/-- An element acting invertibly in a test is a unit of any left order with the same
kernel. -/
theorem isUnit_f_of_ker_eq (t : Test R) (hker : o.ker = t.ker) {c : R} (hc : IsUnit (t.π c)) :
    IsUnit (o.f c) := by
  have hk (x : R) : o.f x = 0 ↔ t.π x = 0 := by
    rw [← TwoSidedIdeal.mem_ker, ← TwoSidedIdeal.mem_ker]
    exact Iff.of_eq (congrArg (x ∈ ·) hker)
  refine (o.isUnit_iff c).mpr ⟨fun x hx => (hk x).mpr ?_, fun x hx => (hk x).mpr ?_⟩
  · have h := (hk _).mp hx
    rw [map_mul] at h
    exact hc.mul_right_eq_zero.mp h
  · have h := (hk _).mp hx
    rw [map_mul] at h
    exact hc.mul_left_eq_zero.mp h

end LeftOrder

end DartLean.CrossedFPFOre
