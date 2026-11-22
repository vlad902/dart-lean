module

public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-! # Products of principal ideal domains are FPF (with `n = 1`)

Over a PID `S` every finitely generated faithful module `N` maps **onto** `S`: `N ⧸ torsion` is
free (`Module.free_of_finite_type_torsion_free'`) and nonzero (a f.g. torsion module has a
nonzero annihilator), and a coordinate function of a basis is onto.

For a product `R = ∏ᵢ Aᵢ` of PIDs and a f.g. faithful `R`-module `M`, apply this to each
`Nᵢ = M ⧸ Iᵢ M` over `R ⧸ Iᵢ ≅ Aᵢ` (`Iᵢ = ker evᵢ`), which is faithful because `Iᵢ M` is killed by
the coordinate idempotent `eᵢ`.  The resulting functionals `φᵢ` glue to an `R`-linear
`Φ : M → R`; and since `M` is finitely generated, elements `yᵢ` with `φᵢ(yᵢ) = 1` glue to a single
`x ∈ M` (glue the coefficients of `yᵢ` on a fixed generating set), with `Φ x = 1`.  So `M ↠ R`,
and `∏ᵢ Aᵢ` is FPF (`PROP_000079`) — a special case of the Faith–Page product theorem for
commutative FPF rings, with a uniform `n = 1`. -/

namespace DartLean

namespace PiPIDFPF

open Submodule

/-- **Over a PID, a finitely generated faithful module maps onto the ring.** -/
theorem exists_surjective_of_pid {S : Type*} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    (N : Type*) [AddCommGroup N] [Module S N] [Module.Finite S N] [FaithfulSMul S N] :
    ∃ φ : N →ₗ[S] S, Function.Surjective φ := by
  classical
  set Q := N ⧸ torsion S N
  have : Module.IsTorsionFree S Q :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mpr (Submodule.QuotientTorsion.torsion_eq_bot)
  let b := Module.Free.chooseBasis S Q
  by_cases hι : IsEmpty (Module.Free.ChooseBasisIndex S Q)
  · exfalso
    have hQ : ∀ q : Q, q = 0 := fun q => by
      rw [← b.linearCombination_repr q]
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Subsingleton.elim (b.repr q) 0]
    have htors : Module.IsTorsion S N := by
      intro n
      have h0 := hQ (Submodule.Quotient.mk n)
      rw [Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors htors
    have hkill : ∀ n : N, a • n = (0 : S) • n := fun n => by
      rw [zero_smul]
      exact Submodule.mem_annihilator.mp ha n Submodule.mem_top
    exact nonZeroDivisors.ne_zero ha0 (FaithfulSMul.eq_of_smul_eq_smul hkill)
  · rw [not_isEmpty_iff] at hι
    obtain ⟨i⟩ := hι
    refine ⟨(b.coord i).comp (torsion S N).mkQ, fun c => ?_⟩
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (b i)
    refine ⟨c • n, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, map_smul]
    rw [Submodule.mkQ_apply, hn, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

universe u

variable {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]

/-- `Iᵢ = ker evᵢ`. -/
abbrev I (i : ι) : Ideal (∀ j, A j) := RingHom.ker (Pi.evalRingHom A i)

/-- `R ⧸ Iᵢ ≅ Aᵢ`. -/
noncomputable def qEquiv (i : ι) : ((∀ j, A j) ⧸ I A i) ≃+* A i :=
  RingHom.quotientKerEquivOfSurjective (f := Pi.evalRingHom A i)
    (fun a => by classical exact ⟨Pi.single i a, by simp⟩)

theorem qEquiv_mk (i : ι) (r : ∀ j, A j) : qEquiv A i (Ideal.Quotient.mk (I A i) r) = r i := rfl

variable {A}

/-- Elements of `Iᵢ • M` are killed by the coordinate idempotent `eᵢ`. -/
theorem single_smul_eq_zero [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module (∀ j, A j) M] (i : ι) {x : M}
    (hx : x ∈ (I A i • ⊤ : Submodule (∀ j, A j) M)) : (Pi.single i 1 : ∀ j, A j) • x = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha m _ => ?_) (fun x y hx hy => ?_)
  · rw [smul_smul]
    have : (Pi.single i 1 : ∀ j, A j) * a = 0 := by
      funext j
      by_cases hj : j = i
      · subst hj
        have : a j = 0 := ha
        simp [this]
      · simp [Pi.single_eq_of_ne hj]
    rw [this, zero_smul]
  · rw [smul_add, hx, hy, add_zero]

variable [∀ i, IsDomain (A i)] [∀ i, IsPrincipalIdealRing (A i)]

/-- **A product of PIDs is left FPF.** -/
theorem P_79_left_pi : P_79.left (∀ i, A i) := by
  classical
  intro M _ _ hfin hfaith
  -- the factor modules `Nᵢ = M ⧸ Iᵢ M` over `Sᵢ = R ⧸ Iᵢ`
  have hS : ∀ i, ∃ φ : (M ⧸ (I A i • ⊤ : Submodule (∀ j, A j) M)) →ₗ[(∀ j, A j) ⧸ I A i]
      ((∀ j, A j) ⧸ I A i), Function.Surjective φ := by
    intro i
    have : (I A i).IsPrime := RingHom.ker_isPrime _
    have : IsPrincipalIdealRing ((∀ j, A j) ⧸ I A i) :=
      IsPrincipalIdealRing.of_surjective ((qEquiv A i).symm : A i →+* _) (qEquiv A i).symm.surjective
    have : IsScalarTower (∀ j, A j) ((∀ j, A j) ⧸ I A i) (M ⧸ (I A i • ⊤ : Submodule (∀ j, A j) M)) :=
      ⟨fun r s n => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
        change Ideal.Quotient.mk (I A i) (r • s) • _ = r • (Ideal.Quotient.mk (I A i) s • _)
        rw [Module.Quotient.mk_smul_mk, Module.Quotient.mk_smul_mk, smul_eq_mul, mul_smul]
        rfl⟩
    have : Module.Finite ((∀ j, A j) ⧸ I A i) (M ⧸ (I A i • ⊤ : Submodule (∀ j, A j) M)) :=
      Module.Finite.of_restrictScalars_finite (∀ j, A j) _ _
    have : FaithfulSMul ((∀ j, A j) ⧸ I A i) (M ⧸ (I A i • ⊤ : Submodule (∀ j, A j) M)) := by
      refine ⟨fun {s₁ s₂} h => ?_⟩
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (s₁ - s₂)
      have hkill : ∀ m : M, (Pi.single i 1 * r : ∀ j, A j) • m = (0 : ∀ j, A j) • m := by
        intro m
        have h1 := h (Submodule.Quotient.mk m)
        rw [← sub_eq_zero, ← sub_smul, ← hr, Module.Quotient.mk_smul_mk,
          Submodule.Quotient.mk_eq_zero] at h1
        rw [mul_smul, single_smul_eq_zero i h1, zero_smul]
      have h0 := FaithfulSMul.eq_of_smul_eq_smul hkill
      have hri : r i = 0 := by simpa using congrFun h0 i
      rw [← sub_eq_zero, ← hr, Ideal.Quotient.eq_zero_iff_mem]
      exact hri
    exact exists_surjective_of_pid _
  choose φ hφ using hS
  -- the glued functional
  let Φ : M →ₗ[∀ j, A j] (∀ j, A j) :=
    { toFun := fun m i => qEquiv A i (φ i (Submodule.Quotient.mk m))
      map_add' := fun m m' => by
        funext i
        simp only [Submodule.Quotient.mk_add, map_add, Pi.add_apply]
      map_smul' := fun r m => by
        funext i
        change qEquiv A i (φ i (Ideal.Quotient.mk (I A i) r • Submodule.Quotient.mk m)) = _
        rw [map_smul, smul_eq_mul, map_mul, qEquiv_mk]
        rfl }
  -- a single `x` with `Φ x = 1`
  choose y hy using fun i => hφ i 1
  choose z hz using fun i => Submodule.Quotient.mk_surjective _ (y i)
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hmem : ∀ i, z i ∈ Submodule.span (∀ j, A j) (s : Set M) := fun i => hs ▸ Submodule.mem_top
  choose c hc using fun i => (Submodule.mem_span_finset.mp (hmem i))
  let d : M → ∀ j, A j := fun m j => c j m j
  let x : M := ∑ m ∈ s, d m • m
  have hx : ∀ i, (Submodule.Quotient.mk x : M ⧸ (I A i • ⊤ : Submodule (∀ j, A j) M)) = y i := by
    intro i
    rw [← hz i, Submodule.Quotient.eq, ← (hc i).2, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [← sub_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    change (d m - c i m) i = 0
    simp [d]
  have hΦx : Φ x = 1 := by
    funext i
    change qEquiv A i (φ i (Submodule.Quotient.mk x)) = 1
    rw [hx i, hy i, map_one]
  refine ⟨1, Φ.comp (LinearMap.proj 0), fun r => ⟨fun _ => r • x, ?_⟩⟩
  simp [hΦx]

end PiPIDFPF

end DartLean
