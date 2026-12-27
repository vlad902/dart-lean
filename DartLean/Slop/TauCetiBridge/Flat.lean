module

public import DartLean.Slop.Dimension.GlobalDimension
public import TauCeti.RingTheory.Flat.Balanced.Basic
public import TauCeti.RingTheory.Flat.Balanced.Dimension
public import TauCeti.Algebra.Homology.BalancedTor.LongExact
public import TauCeti.RingTheory.GlobalDimension.Weak

@[expose] public section

/-! # Bridges between TauCeti's flatness and flat dimension and ours

* `isFlat_iff_balancedFlat`: `DartLean.IsFlat` is `TauCeti.Module.BalancedFlat`.
* `hasFlatDimensionLT_iff_tc` and `flatDimension_eq_tc`: our flat-resolution flat dimension agrees
  with TauCeti's `Tor`-based flat dimension.
* `weakGlobalDim_eq_tauCeti`: the weak global dimensions agree.
-/

universe u v w

open CategoryTheory Limits

namespace DartLean

theorem isFlat_iff_balancedFlat (R : Type u) [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] : IsFlat R M ↔ TauCeti.Module.BalancedFlat R M :=
  (TauCeti.Module.balancedFlat_iff_equational_criterion R M).symm

private theorem isZero_forget₂_iff (R : Type w) [Ring R] (X : ModuleCat.{u} R) :
    IsZero ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj X) ↔ IsZero X := by
  rw [AddCommGrpCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Iff.rfl

private theorem isZero_balancedTor_succ_iff_of_flat_shortExact {A : Type u} [Ring A]
    [Small.{u} A] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    [TauCeti.Module.BalancedFlat A S.X₂] (N : ModuleCat.{u} Aᵐᵒᵖ) (n : ℕ) (hn : 1 ≤ n) :
    IsZero (((TauCeti.BalancedTor ℤ A (n + 1)).obj N).obj S.X₃) ↔
      IsZero (((TauCeti.BalancedTor ℤ A n).obj N).obj S.X₁) := by
  have hTorF : ∀ m : ℕ, 1 ≤ m →
      IsZero (((TauCeti.BalancedTor ℤ A m).obj N).obj S.X₂) := by
    intro m hm
    have : TauCeti.HasFlatDimensionLT S.X₂ 1 := inferInstance
    exact TauCeti.HasFlatDimensionLT.isZero_balancedTor (R := ℤ) (n := 1) hm N
  have h₂ := hTorF (n + 1) (by omega)
  have hf : ((TauCeti.BalancedTor ℤ A n).obj N).map S.f = 0 :=
    (hTorF n hn).eq_of_tgt _ 0
  let e := hS.balancedTorSuccIso N n h₂ hf
  rw [← isZero_forget₂_iff ℤ (((TauCeti.BalancedTor ℤ A (n + 1)).obj N).obj S.X₃),
    ← isZero_forget₂_iff ℤ (((TauCeti.BalancedTor ℤ A n).obj N).obj S.X₁)]
  exact ⟨fun h ↦ (IsZero.of_iso h e.symm), fun h ↦ (IsZero.of_iso h e)⟩

theorem hasFlatDimensionLT_iff_tc (R : Type u) [Ring R] (M : ModuleCat.{u} R) (n : ℕ) :
    DartLean.HasFlatDimensionLT n M ↔ TauCeti.HasFlatDimensionLT M n := by
  induction n generalizing M with
  | zero =>
    exact (TauCeti.hasFlatDimensionLT_zero_iff_isZero M).symm
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : DartLean.HasFlatDimensionLT 1 M ↔ DartLean.IsFlat R M :=
        hasFlatDimensionLT_one_iff' M
      have h2 : TauCeti.HasFlatDimensionLT M 1 ↔
          TauCeti.Module.BalancedFlat R M := TauCeti.hasFlatDimensionLE_zero_iff M
      exact ⟨fun h ↦ h2.mpr ((isFlat_iff_balancedFlat R).mp (h1.mp h)),
        fun h ↦ h1.mpr ((isFlat_iff_balancedFlat R).mpr (h2.mp h))⟩
    | succ k =>
      constructor
      · rintro ⟨F, f, hF, hf, hk⟩
        have : Epi f := hf
        let S : ShortComplex (ModuleCat.{u} R) :=
          ShortComplex.mk (kernel.ι f) f (kernel.condition f)
        have hS : S.ShortExact := { exact := ShortComplex.exact_kernel f }
        have hF' : TauCeti.Module.BalancedFlat R S.X₂ :=
          (isFlat_iff_balancedFlat R).mp hF
        have hK : TauCeti.HasFlatDimensionLT (kernel f) (k + 1) := (ih (kernel f)).mp hk
        rw [show TauCeti.HasFlatDimensionLT M (k + 2) =
            TauCeti.HasFlatDimensionLE M (k + 1) from rfl,
          TauCeti.hasFlatDimensionLE_iff (R := ℤ) M (k + 1)]
        intro N
        have hKzero : IsZero (((TauCeti.BalancedTor ℤ R (k + 1)).obj N).obj (kernel f)) :=
          TauCeti.HasFlatDimensionLT.isZero_balancedTor (R := ℤ) (n := k + 1)
            (i := k + 1) le_rfl N
        -- `kernel f = S.X₁` definitionally.
        exact (isZero_balancedTor_succ_iff_of_flat_shortExact hS N (k + 1)
          (by omega)).mpr hKzero
      · intro hTC
        let F : ModuleCat.{u} R := ModuleCat.of R (M →₀ R)
        let f : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M))
        have hsurj : Function.Surjective (Finsupp.linearCombination R (id : M → M)) :=
          Finsupp.linearCombination_id_surjective R M
        have hf : Epi f := (ModuleCat.epi_iff_surjective f).mpr hsurj
        have : Epi f := hf
        have hFflat : DartLean.IsFlat R F := isFlat_finsupp (R := R) M
        let S : ShortComplex (ModuleCat.{u} R) :=
          ShortComplex.mk (kernel.ι f) f (kernel.condition f)
        have hS : S.ShortExact := { exact := ShortComplex.exact_kernel f }
        have hSflat : TauCeti.Module.BalancedFlat R S.X₂ :=
          (isFlat_iff_balancedFlat R).mp hFflat
        have hK : TauCeti.HasFlatDimensionLT (kernel f) (k + 1) := by
          rw [show TauCeti.HasFlatDimensionLT (kernel f) (k + 1) =
              TauCeti.HasFlatDimensionLE (kernel f) k from rfl,
            TauCeti.hasFlatDimensionLE_iff (R := ℤ) (kernel f) k]
          intro N
          have hMzero : IsZero (((TauCeti.BalancedTor ℤ R (k + 2)).obj N).obj M) :=
            (TauCeti.hasFlatDimensionLE_iff (R := ℤ) M (k + 1)).mp hTC N
          exact (isZero_balancedTor_succ_iff_of_flat_shortExact hS N (k + 1)
            (by omega)).mp hMzero
        refine ⟨F, f, hFflat, hf, (ih (kernel f)).mpr hK⟩

theorem flatDimension_eq_tc (R : Type u) [Ring R] (M : ModuleCat.{u} R) :
    DartLean.flatDimension M = TauCeti.flatDimension M := by
  rw [TauCeti.flatDimension_def]
  simp only [DartLean.flatDimension, hasFlatDimensionLT_iff_tc]

theorem weakGlobalDim_eq_tauCeti (R : Type u) [Ring R] :
    DartLean.weakGlobalDim R = TauCeti.weakGlobalDimension.{u} R := by
  rw [TauCeti.weakGlobalDimension_def]
  simp only [DartLean.weakGlobalDim, flatDimension_eq_tc]

end DartLean
