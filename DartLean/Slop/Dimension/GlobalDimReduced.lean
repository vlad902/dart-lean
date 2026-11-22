module

public import DartLean.Slop.Dimension.AuslanderFiltration
public import DartLean.RingProperties.P_70.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.RingTheorems.T_267
public import DartLean.Slop.RingTheorems.T_405
public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim
public import Mathlib.RingTheory.MvPolynomial.Localization
public import MathlibPRs.PR29703.RingTheory.RegularLocalRing.Syzygy
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization
import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Global dimensions of some reduced rings

* `globalDimension_eq_top_of_not_P_116`, `weakGlobalDim_eq_top_of_not_P_116` — a commutative
  Noetherian ring that is not regular has infinite global and weak global dimension (Serre:
  finite global dimension ⟹ regular, `isRegularRing_of_globalDimension_lt_top`, mathlib PR
  #29802; and `gl.dim = w.gl.dim` for Noetherian rings).
* `globalDimension_le_two_of_countable_of_P_71_left` — a **countable** left semihereditary ring
  has left global dimension `≤ 2`.  Every left ideal `I` is the union of the ascending chain of its
  finitely generated left ideals `⟨g 0, …, g (j - 1)⟩` (for an enumeration `g` of `I`); these
  and their partial unions are finitely generated, hence projective, so `pd I ≤ 1` by Auslander's
  filtration proposition (`hasProjectiveDimensionLE_one_of_wellOrderedChain`), and
  `pd (R ⧸ I) ≤ 2`.  This is the `n = 0` case of the Osofsky–Jensen bound (a ring all of whose
  left ideals are `ℵₙ`-generated and flat has `l.gl.dim ≤ n + 2`).
* `globalDimension_eq_two_of_countable_of_P_71_left` — the same, plus `¬ P_70.left`, gives `= 2`.
-/

/-! ## Commutative Noetherian non-regular rings -/

/-- **A commutative Noetherian ring that is not regular has infinite global dimension**
(Serre; `isRegularRing_of_globalDimension_lt_top`). -/
theorem globalDimension_eq_top_of_not_P_116 {R : Type u} [CommRing R] [IsNoetherianRing R]
    (h : ¬ P_116 R) : globalDimension.{u} R = ⊤ := by
  by_contra hne
  exact h ⟨inferInstance,
    isRegularRing_of_globalDimension_lt_top.{u, u} R (lt_top_iff_ne_top.mpr hne)⟩

/-- The weak global dimension of a commutative Noetherian non-regular ring is infinite too. -/
theorem weakGlobalDim_eq_top_of_not_P_116 {R : Type u} [CommRing R] [IsNoetherianRing R]
    (h : ¬ P_116 R) : weakGlobalDim R = ⊤ := by
  rw [← globalDimension_eq_weakGlobalDim R]
  exact globalDimension_eq_top_of_not_P_116 h

/-! ## Countable semihereditary rings -/

section Countable

variable {R : Type u} [Ring R]

/-- Over a left semihereditary ring, a finitely generated submodule of a left ideal is
projective. -/
theorem projective_of_fg_of_P_71_left (h : P_71.left R) {I : Ideal R} (P : Submodule R I)
    (hP : P.FG) : Module.Projective R P := by
  have hJ : (P.map I.subtype).FG := hP.map _
  have := h (P.map I.subtype) hJ
  exact projective_of_linearEquiv (Submodule.equivMapOfInjective I.subtype
    I.injective_subtype P).symm

/-- **Over a countable left semihereditary ring every left ideal has `pd ≤ 1`.** -/
theorem hasProjectiveDimensionLE_one_of_countable_of_P_71_left [Countable R] (h : P_71.left R)
    (I : Ideal R) : HasProjectiveDimensionLE (ModuleCat.of R I) 1 := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (I : Type u)
  let N : ULift.{u} ℕ → Submodule R I := fun j => Submodule.span R (g '' Set.Iio j.down)
  have hfg : ∀ j, (N j).FG := fun j => Submodule.fg_span ((Set.finite_Iio j.down).image g)
  have hmono : Monotone N := fun i j hij =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (ULift.down_le.mpr hij)))
  refine hasProjectiveDimensionLE_one_of_wellOrderedChain (R := R) (M := I) (ι := ULift.{u} ℕ)
    N hmono ?_ (fun j => projective_of_fg_of_P_71_left h (N j) (hfg j)) (fun j => ?_)
  · rw [eq_top_iff]
    intro x _
    obtain ⟨k, rfl⟩ := hg x
    exact Submodule.mem_iSup_of_mem (ULift.up (k + 1))
      (Submodule.subset_span ⟨k, Set.mem_Iio.mpr (Nat.lt_succ_self k), rfl⟩)
  · refine projective_of_fg_of_P_71_left h _ ?_
    have e : (⨆ i < j, N i) =
        ⨆ i ∈ (Finset.range j.down).map ⟨ULift.up, ULift.up_injective⟩, N i := by
      refine iSup_congr fun i => iSup_congr_Prop ?_ fun _ => rfl
      constructor
      · intro hi
        exact Finset.mem_map.mpr ⟨i.down, Finset.mem_range.mpr hi, rfl⟩
      · intro hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_range.mp ha
    rw [e]
    exact Submodule.fg_biSup _ N fun i _ => hfg i

/-- **A countable left semihereditary ring has left global dimension `≤ 2`.** -/
theorem globalDimension_le_two_of_countable_of_P_71_left [Countable R] (h : P_71.left R) :
    globalDimension.{u} R ≤ 2 := by
  simpa using globalDimension_le_succ_of_forall_ideal R 1
    (hasProjectiveDimensionLE_one_of_countable_of_P_71_left h)

/-- **A countable left semihereditary, not left hereditary ring has left global dimension `2`.** -/
theorem globalDimension_eq_two_of_countable_of_P_71_left [Countable R] (h : P_71.left R)
    (h70 : ¬ P_70.left R) : globalDimension.{u} R = 2 :=
  le_antisymm (globalDimension_le_two_of_countable_of_P_71_left h)
    (two_le_globalDimension_of_not_P_70_left h70)

end Countable

/-! ## Non-Dedekind commutative domains are not hereditary -/

section Dedekind

variable {R : Type u} [CommRing R]

/-- A commutative domain that is not Dedekind is not (left) hereditary (`T_267`). -/
theorem not_P_70_left_of_not_P_111 [IsDomain R] (h : ¬ P_111 R) : ¬ P_70.left R := fun h70 =>
  h (T_267.mpr ⟨(inferInstance : IsMulCommutative R), (inferInstance : IsDomain R), h70,
    RingProperty.right_of_isMulCommutative (inferInstance : IsMulCommutative R) h70⟩)

/-- A non-Noetherian commutative ring is not Dedekind (`T_405`). -/
theorem not_P_111_of_not_P_64_left (h : ¬ P_64.left R) : ¬ P_111 R := fun h' =>
  h (T_405_mirror.mp h').1

/-- A commutative ring that is not almost Dedekind is not Dedekind (`T_405`). -/
theorem not_P_111_of_not_P_153 (h : ¬ P_153 R) : ¬ P_111 R := fun h' =>
  h (T_405_mirror.mp h').2

/-- **A countable semihereditary commutative domain that is not Dedekind has global dimension
`2`.** -/
theorem globalDimension_eq_two_of_countable_of_not_P_111 [IsDomain R] [Countable R]
    (h71 : P_71.left R) (h : ¬ P_111 R) : globalDimension.{u} R = 2 :=
  globalDimension_eq_two_of_countable_of_P_71_left h71 (not_P_70_left_of_not_P_111 h)

end Dedekind

/-! ## Polynomial rings in countably many variables -/

section MvPolynomialNat

variable (D : Type u) [CommRing D] [IsDomain D]

/-- For every `n`, `D[x₀, x₁, …]` has a localization isomorphic to `K[x₁, …, xₙ]` for a field
`K` (invert the nonzero polynomials in the remaining variables). -/
theorem exists_localization_ringEquiv_mvPolynomial_fin (n : ℕ) :
    ∃ (S : Submonoid (MvPolynomial ℕ D)) (K : Type u) (_ : Field K),
      Nonempty (Localization S ≃+* MvPolynomial (Fin n) K) := by
  classical
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ Fin n ⊕ ℕ) := nonempty_equiv_of_countable
  let A := MvPolynomial ℕ D
  let K := FractionRing A
  let e : MvPolynomial ℕ D ≃+* MvPolynomial (Fin n) A :=
    ((MvPolynomial.renameEquiv D σ).trans (MvPolynomial.sumAlgEquiv D (Fin n) ℕ)).toRingEquiv
  let M : Submonoid (MvPolynomial (Fin n) A) := (nonZeroDivisors A).map MvPolynomial.C
  let _ : Algebra (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) K) :=
    MvPolynomial.algebraMvPolynomial
  have hloc : IsLocalization M (MvPolynomial (Fin n) K) := MvPolynomial.isLocalization _ _
  let _ : Algebra (MvPolynomial ℕ D) (MvPolynomial (Fin n) K) :=
    ((algebraMap (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) K)).comp
      e.symm.symm.toRingHom).toAlgebra
  have h2 : IsLocalization (M.map e.symm) (MvPolynomial (Fin n) K) :=
    IsLocalization.isLocalization_of_base_ringEquiv M (MvPolynomial (Fin n) K) e.symm
  exact ⟨M.map e.symm, K, inferInstance,
    ⟨(IsLocalization.algEquiv (M.map e.symm) (Localization (M.map e.symm))
      (MvPolynomial (Fin n) K)).toRingEquiv⟩⟩

/-- `n ≤ gl.dim D[x₀, x₁, …]` for every `n`. -/
theorem natCast_le_globalDimension_mvPolynomial_nat (n : ℕ) :
    (n : WithBot ℕ∞) ≤ globalDimension.{u} (MvPolynomial ℕ D) := by
  obtain ⟨S, K, _, ⟨φ⟩⟩ := exists_localization_ringEquiv_mvPolynomial_fin D n
  calc (n : WithBot ℕ∞) = globalDimension.{u} (MvPolynomial (Fin n) K) := by
        rw [Hilberts_Syzygy.{u, u} K]; simp
    _ = globalDimension.{u} (Localization S) := (globalDimension_eq_of_ringEquiv φ).symm
    _ ≤ globalDimension.{u} (MvPolynomial ℕ D) := globalDimension_localization_le S

/-- **`D[x₀, x₁, …]` has infinite global dimension** (it localizes to `K[x₁, …, xₙ]`, of global
dimension `n` by Hilbert's syzygy theorem, for every `n`). -/
theorem globalDimension_mvPolynomial_nat_eq_top :
    globalDimension.{u} (MvPolynomial ℕ D) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_natCast_ge_of_ne_top hne
  have := (natCast_le_globalDimension_mvPolynomial_nat D (m + 1)).trans hm
  norm_cast at this
  omega

/-- **`D[x₀, x₁, …]` has infinite weak global dimension**: weak global dimension does not grow
under localization, and the Noetherian localization `K[x₁, …, xₙ]` has weak global dimension
`= gl.dim = n`. -/
theorem weakGlobalDim_mvPolynomial_nat_eq_top :
    weakGlobalDim (MvPolynomial ℕ D) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_natCast_ge_of_ne_top hne
  obtain ⟨S, K, _, ⟨φ⟩⟩ := exists_localization_ringEquiv_mvPolynomial_fin D (m + 1)
  have hloc : weakGlobalDim (Localization S) ≤ m := weakGlobalDim_localization_le S hm
  have : IsNoetherianRing (Localization S) := isNoetherianRing_of_ringEquiv _ φ.symm
  rw [← globalDimension_eq_weakGlobalDim, globalDimension_eq_of_ringEquiv φ,
    Hilberts_Syzygy.{u, u} K] at hloc
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hloc
  norm_cast at hloc
  omega

end MvPolynomialNat

end DartLean
