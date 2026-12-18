module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.RingProperties.P_86.Def

@[expose] public section

/-! # A semisimple representation of a ring of finite left uniform dimension

Let `R` have finite left uniform dimension, `ι : R → E` an injective hull of `_R R`,
`Λ = End_R(E)` and `Δ ⊆ Λ` the endomorphisms with essential kernel (`QCNonIBN.singularIdeal`).

* `Λ ⧸ Δ` is von Neumann regular (`QCNonIBN.exists_sub_mem`, Lam 13.1) and orthogonally finite:
  orthogonal idempotents `ē₀, …, ē_{n-1}` of `Λ ⧸ Δ` with lifts `eᵢ` give independent nonzero
  submodules `eᵢ(Wᵢ)` of `E`, `Wᵢ` the essential submodule on which `eⱼ eᵢ = δⱼᵢ eᵢ`, so
  `n ≤ udim E = udim R`.  Hence `Λ ⧸ Δ` is **semisimple**
  (`OrthLift.isSemisimpleRing_of_orthogonallyFinite`).
* Extending right multiplications `x ↦ x r` to `E` gives a ring homomorphism
  `rep : R →+* (Λ ⧸ Δ)ᵐᵒᵖ` whose kernel lies in the left singular ideal (`rep r = 0` makes the kernel of
  the extension essential, hence `l(r)` essential).
* For `R` left Goldie the left singular ideal is nilpotent (Mewborn–Winton), so `ker rep` lies in
  the prime radical (`exists_rep_primeRadical`).

Lam, *Lectures on Modules and Rings*, Thm 13.1 and §7D.  Used with
`SemisimpleRep` to show that `R ⧸ P` has ACC on right annihilators.
-/

universe u

open MulOpposite

namespace DartLean

namespace HullSemisimpleRep

/-- If `E` has finite uniform dimension, `End_B E ⧸ Δ` is orthogonally finite: it has no infinite
sequence of nonzero orthogonal idempotents. -/
theorem orthogonallyFinite_end_quotient {B E : Type u} [Ring B] [AddCommGroup E] [Module B E]
    (hdim : HasFiniteUniformDimension B E) :
    OrthogonallyFinite (Module.End B E ⧸ QCNonIBN.singularIdeal B E) := by
  classical
  rintro ⟨g, hg, hne⟩
  set n := (udim B E).toNat + 1 with hn
  choose e he using fun i => Ideal.Quotient.mk_surjective (I := QCNonIBN.singularIdeal B E) (g i)
  -- `eⱼ eᵢ ≡ δⱼᵢ eᵢ` modulo `Δ`
  have hrel : ∀ i j, e j * e i - (if j = i then e i else 0) ∈ QCNonIBN.singularIdeal B E := by
    intro i j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, he, he]
    split_ifs with hji
    · subst hji; rw [he, hg.idem j, sub_self]
    · rw [hg.ortho hji, map_zero, sub_zero]
  let W : ℕ → Submodule B E := fun i =>
    (Finset.range n).inf fun j => LinearMap.ker (e j * e i - (if j = i then e i else 0))
  have hW : ∀ i, IsEssential (W i) := fun i =>
    FPFDeltaStar.isEssential_finset_inf _ _ fun j _ => hrel i j
  have hWmem : ∀ i, ∀ w ∈ W i, ∀ j < n, e j (e i w) = if j = i then e i w else 0 := by
    intro i w hw j hj
    have := (Finset.inf_le (Finset.mem_range.mpr hj) : W i ≤ _) hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, mul_apply_eq_comp] at this
    rw [this]
    split_ifs <;> simp
  let Y : ℕ → Submodule B E := fun i => (W i).map (e i)
  have hY : ∀ i, ∀ y ∈ Y i, ∀ j < n, e j y = if j = i then y else 0 := by
    rintro i _ ⟨w, hw, rfl⟩ j hj
    exact hWmem i w hw j hj
  have hYne : ∀ i, Y i ≠ ⊥ := by
    intro i hY0
    apply hne i
    rw [← he, Ideal.Quotient.eq_zero_iff_mem]
    refine (hW i).mono fun w hw => ?_
    rw [LinearMap.mem_ker]
    have : e i w ∈ Y i := ⟨w, hw, rfl⟩
    rwa [hY0, Submodule.mem_bot] at this
  let C : ℕ → Submodule B E := fun k => ⨅ (j : ℕ) (_ : j < k), LinearMap.ker (e j)
  have hC : ∀ k y, y ∈ C k ↔ ∀ j < k, e j y = 0 := fun k y => by
    simp [C, Submodule.mem_iInf]
  have key : ∀ d, d ≤ n → HasIndepChain d (C (n - d)) := by
    intro d
    induction d with
    | zero => intro _; trivial
    | succ d ih =>
      intro hd
      have hk : n - (d + 1) < n := by omega
      refine ⟨Y (n - (d + 1)), C (n - d), hYne _, fun y hy => (hC _ y).mpr fun j hj => ?_,
        fun y hy => (hC _ y).mpr fun j hj => ((hC _ y).mp hy) j (by omega), ?_, ih (by omega)⟩
      · rw [hY _ y hy j (by omega)]
        simp [show j ≠ n - (d + 1) by omega]
      · refine Submodule.disjoint_def.mpr fun y hy hyC => ?_
        have h1 := hY _ y hy (n - (d + 1)) hk
        simp only [↓reduceIte] at h1
        rw [← h1]
        exact (hC _ y).mp hyC _ (by omega)
  have := hasIndepChain_le_udim ((key n le_rfl).mono le_top)
  rw [udim_eq_toNat hdim] at this
  norm_cast at this
  omega

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
  (hι : IsInjectiveHull ι)

/-- A chosen extension of the right multiplication `x ↦ x r` of `R` to `E`. -/
noncomputable def ext (r : R) : Module.End R E :=
  Classical.choose (hι.injective_module.out ι hι.injective_map (ι ∘ₗ LinearMap.mulRight R r))

theorem ext_apply (r x : R) : ext hι r (ι x) = ι (x * r) :=
  Classical.choose_spec (hι.injective_module.out ι hι.injective_map
    (ι ∘ₗ LinearMap.mulRight R r)) x

/-- **The ring homomorphism `R → (End_R E ⧸ Δ)ᵐᵒᵖ`.** -/
noncomputable def rep : R →+* (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ where
  toFun r := op (Ideal.Quotient.mk _ (ext hι r))
  map_one' := by
    change op _ = op 1
    congr 1
    rw [← map_one (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)), Ideal.Quotient.eq]
    refine QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
      fun x => ?_
    simp [ext_apply]
  map_mul' r r' := by
    rw [← op_mul, ← map_mul]
    congr 1
    rw [Ideal.Quotient.eq]
    refine QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
      fun x => ?_
    simp [ext_apply, mul_assoc]
  map_zero' := by
    change op _ = op 0
    congr 1
    rw [← map_zero (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)), Ideal.Quotient.eq]
    refine QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
      fun x => ?_
    simp [ext_apply]
  map_add' r r' := by
    rw [← op_add, ← map_add]
    congr 1
    rw [Ideal.Quotient.eq]
    refine QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range
      fun x => ?_
    simp [ext_apply, mul_add]

/-- `rep r = 0` forces `r` into the left singular ideal. -/
theorem mem_singularIdeal_of_rep_eq_zero {r : R} (hr : rep hι r = 0) : r ∈ DartLean.singularIdeal R := by
  have h : ext hι r ∈ QCNonIBN.singularIdeal R E := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hr' : op (Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) (ext hι r)) = op 0 := hr
    exact op_injective hr'
  rw [DartLean.mem_singularIdeal]
  refine (essential_comap ι h).mono fun x hx => ?_
  rw [Submodule.mem_comap, LinearMap.mem_ker, ext_apply] at hx
  rw [mem_leftAnnihilator_singleton]
  exact hι.injective_map (by rw [hx, map_zero])

include hι in
/-- `End_R E ⧸ Δ` is von Neumann regular. -/
theorem isVonNeumannRegular : IsVonNeumannRegular (Module.End R E ⧸ QCNonIBN.singularIdeal R E) := by
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨h, hh⟩ := QCNonIBN.exists_sub_mem hι.injective_module q
  refine ⟨Ideal.Quotient.mk _ h, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  exact hh

include hι in
/-- **`End_R E ⧸ Δ` is orthogonally finite** when `R` has finite left uniform dimension. -/
theorem orthogonallyFinite (h85 : HasFiniteUniformDimension R R) :
    OrthogonallyFinite (Module.End R E ⧸ QCNonIBN.singularIdeal R E) :=
  orthogonallyFinite_end_quotient
    (FPFDeltaStar.hasFiniteUniformDimension_of_isEssential h85 hι.injective_map hι.essential_range)

include hι in
/-- **`End_R E ⧸ Δ` is semisimple** when `R` has finite left uniform dimension. -/
theorem isSemisimpleRing (h85 : HasFiniteUniformDimension R R) :
    IsSemisimpleRing (Module.End R E ⧸ QCNonIBN.singularIdeal R E) :=
  OrthLift.isSemisimpleRing_of_orthogonallyFinite (isVonNeumannRegular hι) (orthogonallyFinite hι h85)

end HullSemisimpleRep

namespace HullSemisimpleRep

variable {R : Type u} [Ring R]

/-- **A ring of finite left uniform dimension maps to the opposite of a semisimple ring with
kernel inside the left singular ideal.** -/
theorem exists_rep (h85 : HasFiniteUniformDimension R R) :
    ∃ (T : Type u) (_ : Ring T) (_ : IsSemisimpleRing T) (φ : R →+* Tᵐᵒᵖ),
      ∀ r, φ r = 0 → r ∈ DartLean.singularIdeal R := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact ⟨_, inferInstance, isSemisimpleRing hι h85, rep hι,
    fun r hr => mem_singularIdeal_of_rep_eq_zero hι hr⟩

/-- In a left Goldie ring the left singular ideal lies in the prime radical (it is nilpotent,
Mewborn–Winton). -/
theorem singularIdeal_le_primeRadical (hg : P_86.left R) {r : R}
    (hr : r ∈ DartLean.singularIdeal R) : r ∈ primeRadical R := by
  have hnil : IsNilpotent (DartLean.singularIdeal R).asIdeal :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator hg.2
      (fun a ha s => TwoSidedIdeal.mem_asIdeal.mpr
        ((DartLean.singularIdeal R).mul_mem_right a s (TwoSidedIdeal.mem_asIdeal.mp ha)))
      (fun a ha => DartLean.mem_singularIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp ha))
  obtain ⟨k, hk⟩ := hnil
  rw [Ideal.zero_eq_bot] at hk
  exact mem_primeRadical_of_pow_eq_bot hk (TwoSidedIdeal.mem_asIdeal.mpr hr)

/-- **A left Goldie ring maps to the opposite of a semisimple ring with kernel inside the prime
radical.** -/
theorem exists_rep_primeRadical (hg : P_86.left R) :
    ∃ (T : Type u) (_ : Ring T) (_ : IsSemisimpleRing T) (φ : R →+* Tᵐᵒᵖ),
      ∀ r, φ r = 0 → r ∈ primeRadical R := by
  obtain ⟨T, _, hT, φ, hφ⟩ := exists_rep hg.1
  exact ⟨T, inferInstance, hT, φ, fun r hr => singularIdeal_le_primeRadical hg (hφ r hr)⟩

end HullSemisimpleRep

end DartLean
