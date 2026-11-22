module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.RingRelations.TriangularProjections

/-! # `MP_13` refutations from triangular rings

For an idempotent `f` of a ring `R`, the two-sided ideal `R f R` is idempotent, so the
`R f R`-adic completion of `R` is `R ⧸ R f R` (`not_MP_13_of_mul_self_eq`). For a triangular ring
`T = [[A, N], [0, B]]` both diagonal projections have idempotent kernels
(`[[0, N], [0, B]] = T E₂₂ T` and `[[A, N], [0, 0]] = T E₁₁ T`), so `T̂ ≅ A` resp. `T̂ ≅ B` for
suitable ideals. Hence **every corner refutation of `MP_7` witnessed by a triangular ring whose
bad corner is `A` or `B` also refutes `MP_13`** (`Triangular.not_MP_13_of_A`/`_of_B`).
-/

@[expose] public section

universe u v

namespace DartLean

open _root_.DartLean.NCAdicCompletion

/-- Idempotent-kernel `MP_13` refuter, `ULift` form: `f : R ↠ A` onto a nontrivial `A` such that
every `p ∈ ker f` factors as `p * q` or `q * p` with `q ∈ ker f` (so `ker f` is idempotent),
`P (ULift R)` and `¬ P (ULift A)`. -/
theorem not_MP_13_of_surjective_of_forall_mem_ker {P : RingProperty} {R A : Type v} [Ring R]
    [Ring A] [Nontrivial A] (f : R →+* A) (hf : Function.Surjective f)
    (hK : ∀ p ∈ RingHom.ker f, ∃ q ∈ RingHom.ker f, p = p * q ∨ p = q * p)
    (hR : P.left (ULift.{u} R)) (hA : ¬ P.left (ULift.{u} A)) : ¬ MP_13.{max v u} P := by
  let F : ULift.{u} R →+* ULift.{u} A :=
    (ULift.ringEquiv.symm : A ≃+* ULift.{u} A).toRingHom.comp (f.comp ULift.ringEquiv.toRingHom)
  have hF : Function.Surjective F := fun a ↦ by
    obtain ⟨r, hr⟩ := hf a.down
    exact ⟨ULift.up r, ULift.ext hr⟩
  have hmem : ∀ p : ULift.{u} R, p ∈ RingHom.ker F ↔ p.down ∈ RingHom.ker f := fun p ↦ by
    simp only [RingHom.mem_ker]
    exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ ULift.ext h⟩
  refine not_MP_13_of_surjective_ker_mul_self_eq F hF
    (le_antisymm Ideal.mul_le_right fun p hp ↦ ?_) hR hA
  obtain ⟨q, hq, hpq | hpq⟩ := hK p.down ((hmem p).mp hp)
  · have : p = p * ULift.up q := ULift.ext hpq
    rw [this]
    exact Submodule.mul_mem_mul hp ((hmem _).mpr hq)
  · have : p = ULift.up q * p := ULift.ext hpq
    rw [this]
    exact Submodule.mul_mem_mul ((hmem _).mpr hq) hp

namespace Triangular

variable {A B N : Type v} [Ring A] [Ring B] [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N]
  [SMulCommClass A Bᵐᵒᵖ N]

/-- **Triangular `MP_13` refuter (top-left corner).** If `[[A, N], [0, B]]` has `P` and `A` does
not, `P` fails `MP_13`: complete at `[[0, N], [0, B]]`, an idempotent ideal with quotient `A`. -/
theorem not_MP_13_of_A {P : RingProperty} [Nontrivial A]
    (hT : P.left (ULift.{u} (Triangular A B N))) (hA : ¬ P.left (ULift.{u} A)) :
    ¬ MP_13.{max v u} P := by
  refine not_MP_13_of_surjective_of_forall_mem_ker (R := Triangular A B N) (A := A) projA
    (fun a ↦ ⟨mk a 0 0, projA_mk _ _ _⟩)
    (fun p hp ↦ ⟨mk 0 1 0, by rw [RingHom.mem_ker, projA_mk], Or.inl ?_⟩) hT hA
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, p = (mk a b n : Triangular A B N) :=
    ⟨_, _, _, (mk_fst_snd p).symm⟩
  rw [RingHom.mem_ker, projA_mk] at hp
  rw [hp, mk_mul_mk]
  simp

/-- **Triangular `MP_13` refuter (bottom-right corner).** If `[[A, N], [0, B]]` has `P` and `B`
does not, `P` fails `MP_13`: complete at `[[A, N], [0, 0]]`, an idempotent ideal with quotient
`B`. -/
theorem not_MP_13_of_B {P : RingProperty} [Nontrivial B]
    (hT : P.left (ULift.{u} (Triangular A B N))) (hB : ¬ P.left (ULift.{u} B)) :
    ¬ MP_13.{max v u} P := by
  refine not_MP_13_of_surjective_of_forall_mem_ker (R := Triangular A B N) (A := B) projB
    (fun b ↦ ⟨mk 0 b 0, projB_mk _ _ _⟩)
    (fun p hp ↦ ⟨mk 1 0 0, by rw [RingHom.mem_ker, projB_mk], Or.inr ?_⟩) hT hB
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, p = (mk a b n : Triangular A B N) :=
    ⟨_, _, _, (mk_fst_snd p).symm⟩
  rw [RingHom.mem_ker, projB_mk] at hp
  rw [hp, mk_mul_mk]
  simp

end Triangular

/-- Idempotent-kernel `MP_13` refuter, `ULift` form with a **Peirce** criterion: `f : R ↠ A` onto
a nontrivial `A` such that every `p ∈ ker f` has some `q ∈ ker f` with `(1 - q) p (1 - q) = 0`
(e.g. `ker f = R q R` for an idempotent `q`); then `p = q p + (p - q p) q ∈ (ker f)²`. -/
theorem not_MP_13_of_surjective_of_forall_mem_ker_peirce {P : RingProperty} {R A : Type v}
    [Ring R] [Ring A] [Nontrivial A] (f : R →+* A) (hf : Function.Surjective f)
    (hK : ∀ p ∈ RingHom.ker f, ∃ q ∈ RingHom.ker f, (1 - q) * p * (1 - q) = 0)
    (hR : P.left (ULift.{u} R)) (hA : ¬ P.left (ULift.{u} A)) : ¬ MP_13.{max v u} P := by
  let F : ULift.{u} R →+* ULift.{u} A :=
    (ULift.ringEquiv.symm : A ≃+* ULift.{u} A).toRingHom.comp (f.comp ULift.ringEquiv.toRingHom)
  have hF : Function.Surjective F := fun a ↦ by
    obtain ⟨r, hr⟩ := hf a.down
    exact ⟨ULift.up r, ULift.ext hr⟩
  have hmem : ∀ p : ULift.{u} R, p ∈ RingHom.ker F ↔ p.down ∈ RingHom.ker f := fun p ↦ by
    simp only [RingHom.mem_ker]
    exact ⟨fun h ↦ congrArg ULift.down h, fun h ↦ ULift.ext h⟩
  refine not_MP_13_of_surjective_ker_mul_self_eq F hF
    (le_antisymm Ideal.mul_le_right fun p hp ↦ ?_) hR hA
  obtain ⟨q, hq, h0⟩ := hK p.down ((hmem p).mp hp)
  have hQ : ULift.up q ∈ RingHom.ker F := (hmem _).mpr hq
  have hdec : p = ULift.up q * p + (p - ULift.up q * p) * ULift.up q := by
    refine ULift.ext ?_
    have e : p.down = q * p.down + (p.down - q * p.down) * q + (1 - q) * p.down * (1 - q) := by
      noncomm_ring
    rw [h0, add_zero] at e
    exact e
  rw [hdec]
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hQ hp)
    (Submodule.mul_mem_mul (Submodule.sub_mem _ hp (Ideal.mul_mem_left _ _ hp)) hQ)

end DartLean
