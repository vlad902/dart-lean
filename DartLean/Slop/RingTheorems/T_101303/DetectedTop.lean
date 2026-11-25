module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Modules.QuotientModuleBridge
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-! # Reduction of maps from a finitely generated module to the regular module

The detected top is the quotient by the common inverse image of the Jacobson radical under
all maps to the regular module. Over a semilocal ring, every map from this quotient to the
semisimple top of the regular module lifts to a map to the regular module. -/

namespace DartLean.DetectedTop

open MulOpposite

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- Elements whose image under every map to the regular module belongs to the Jacobson radical. -/
def cutoff : Submodule R M := ⨅ f : M →ₗ[R] R, Submodule.comap f (Ring.jacobson R)

theorem mem_cutoff {x : M} :
    x ∈ cutoff R M ↔ ∀ f : M →ₗ[R] R, f x ∈ Ring.jacobson R := by
  simp [cutoff]

/-- The quotient detected by maps to the regular module modulo the Jacobson radical. -/
abbrev Top := M ⧸ cutoff R M

theorem isTorsionBySet : Module.IsTorsionBySet R (Top R M) (Ring.jacobson R : Set R) :=
  (Module.isTorsionBySet_quotient_iff _ _).mpr fun x r hr =>
    (mem_cutoff R M).mpr fun f => by
      rw [map_smul, smul_eq_mul]
      exact Ideal.IsTwoSided.mul_mem_of_left _ hr

instance : Module (R ⧸ Ring.jacobson R) (Top R M) := (isTorsionBySet R M).module

instance : IsScalarTower R (R ⧸ Ring.jacobson R) (Top R M) :=
  (isTorsionBySet R M).isScalarTower

private theorem map_eq_sum {A N : Type*} [Ring A] [AddCommGroup N] [Module A N]
    {n : ℕ} (f : (Fin n → A) →ₗ[A] N) (x : Fin n → A) :
    f x = ∑ i, x i • f ((Pi.basisFun A (Fin n)) i) := by
  simpa only [Pi.basisFun_repr, map_sum, map_smul] using
    (congrArg f ((Pi.basisFun A (Fin n)).sum_repr x)).symm

/-- Any map from the detected top to the residue ring lifts to a map into the ring. -/
theorem exists_lift [Module.Finite R M] (hsl : P_24 R)
    (g : Top R M →ₗ[R] (R ⧸ Ring.jacobson R)) :
    ∃ f : M →ₗ[R] R, ∀ x, Ideal.Quotient.mk _ (f x) = g ((cutoff R M).mkQ x) := by
  classical
  let J := Ring.jacobson R
  let S := R ⧸ J
  let π : R →+* S := Ideal.Quotient.mk J
  have : IsArtinianRing S := hsl
  have : IsSemisimpleRing S :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have : IsSemisimpleRing Sᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr inferInstance
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  let b := Pi.basisFun R (Fin n)
  let row (f : M →ₗ[R] R) : Fin n → Sᵐᵒᵖ := fun i => op (π (f (p (b i))))
  let H : Submodule Sᵐᵒᵖ (Fin n → Sᵐᵒᵖ) :=
    { carrier := Set.range row
      zero_mem' := ⟨0, by funext i; simp [row]⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨k, rfl⟩
        exact ⟨f + k, by funext i; simp [row]⟩
      smul_mem' := by
        rintro s _ ⟨f, rfl⟩
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective s.unop
        refine ⟨(LinearMap.mulRight R r).comp f, ?_⟩
        funext i
        change op (π (f (p (b i)) * r)) = s * op (π (f (p (b i))))
        rw [map_mul, op_mul, show π r = s.unop from hr, op_unop] }
  let q := (cutoff R M).mkQ
  let target : Fin n → Sᵐᵒᵖ := fun i => op (g (q (p (b i))))
  have htarget : target ∈ H := by
    by_contra hnot
    obtain ⟨K, hKH⟩ := exists_isCompl H
    let pr := K.projection H hKH.symm
    have hnz : pr target ≠ 0 := fun hz =>
      hnot ((Submodule.projection_apply_eq_zero_iff hKH.symm).mp hz)
    obtain ⟨j, hj⟩ : ∃ j, pr target j ≠ 0 := by
      by_contra! h
      exact hnz (funext h)
    let sep : (Fin n → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ := (LinearMap.proj j).comp pr
    have hsep : ∀ i, unop (sep i) =
        ∑ k, unop (sep ((Pi.basisFun Sᵐᵒᵖ (Fin n)) k)) * unop (i k) := by
      intro x
      simp [map_eq_sum sep x, smul_eq_mul]
    choose a ha using fun i : Fin n =>
      Ideal.Quotient.mk_surjective (unop (sep ((Pi.basisFun Sᵐᵒᵖ (Fin n)) i)))
    have heval (k : M →ₗ[R] S) :
        unop (sep (fun i => op (k (p (b i))))) = k (p a) := by
      change unop (sep (fun i => op (k (p (b i))))) = (k.comp p) a
      rw [hsep, map_eq_sum (k.comp p) a]
      simp only [LinearMap.comp_apply, ← ha]
      rfl
    let red : R →ₗ[R] S := J.mkQ
    have hx : p a ∈ cutoff R M := (mem_cutoff R M).mpr fun f => by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (red.comp f) (p a) = 0
      rw [← heval]
      change unop (sep (row f)) = 0
      have hr : row f ∈ H := ⟨f, rfl⟩
      change (pr (row f) j).unop = 0
      rw [Submodule.projection_apply_of_mem_right hKH.symm hr]
      rfl
    apply hj
    change sep target = 0
    apply unop_injective
    change unop (sep target) = 0
    rw [show unop (sep target) = (g.comp q) (p a) from heval (g.comp q)]
    simp only [LinearMap.comp_apply, q, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  obtain ⟨f, hf⟩ : target ∈ Set.range row := htarget
  refine ⟨f, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hp x
  have hmaps : ((J.mkQ.comp f).comp p : (Fin n → R) →ₗ[R] S) =
      (g.comp q).comp p := (Pi.basisFun R (Fin n)).ext fun i =>
    congrArg unop (congrFun hf i)
  exact LinearMap.congr_fun hmaps y

/-- A surjection between a power of the detected top and a finite free residue module
lifts to a surjection onto the corresponding finite free module. -/
theorem exists_surjective_lift [Module.Finite R M] (hsl : P_24 R) {k t : ℕ}
    (g : (Fin k → Top R M) →ₗ[R] (Fin t → R ⧸ Ring.jacobson R))
    (hg : Function.Surjective g) :
    ∃ f : (Fin k → M) →ₗ[R] (Fin t → R), Function.Surjective f ∧
      ∀ x j, Ideal.Quotient.mk _ (f x j) = g (fun i => (cutoff R M).mkQ (x i)) j := by
  classical
  let J := Ring.jacobson R
  let q := (cutoff R M).mkQ
  let qPi : (Fin k → M) →ₗ[R] (Fin k → Top R M) :=
    LinearMap.pi fun i => q.comp (LinearMap.proj i)
  choose a ha using fun (j : Fin t) (i : Fin k) =>
    exists_lift R M hsl ((LinearMap.proj j).comp
      (g.comp (LinearMap.single R (fun _ => Top R M) i)))
  let f : (Fin k → M) →ₗ[R] (Fin t → R) :=
    LinearMap.pi fun j => ∑ i, (a j i).comp (LinearMap.proj i)
  have hf (x : Fin k → M) (j : Fin t) : Ideal.Quotient.mk J (f x j) = g (qPi x) j := by
    change Ideal.Quotient.mk J ((∑ i, (a j i).comp (LinearMap.proj i)) x) =
      g (fun i => q (x i)) j
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    conv_rhs => rw [← Finset.univ_sum_single (fun i => q (x i)), map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact ha j i (x i)
  refine ⟨f, LinearMap.range_eq_top.mp ?_, hf⟩
  let N := LinearMap.range f
  let p := N.mkQ
  have hq : (⊤ : Submodule R ((Fin t → R) ⧸ N)) ≤ J • ⊤ := by
    intro y _
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective N y
    obtain ⟨z, hz⟩ := hg (fun j => Ideal.Quotient.mk J (v j))
    choose x hx using fun i => Submodule.mkQ_surjective (cutoff R M) (z i)
    have hred (j : Fin t) : Ideal.Quotient.mk J (f x j) = Ideal.Quotient.mk J (v j) := by
      rw [hf, show qPi x = z from funext hx, hz]
    have hd (j : Fin t) : (v - f x) j ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk J (v j - f x j) = 0
      rw [map_sub, hred, sub_self])
    have hmem : v - f x ∈ J • (⊤ : Submodule R (Fin t → R)) := by
      rw [← Finset.univ_sum_single (v - f x)]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [show Pi.single j ((v - f x) j) = (v - f x) j • Pi.single j (1 : R) by
        rw [← Pi.single_smul]; simp [smul_eq_mul]]
      exact Submodule.smul_mem_smul (hd j) Submodule.mem_top
    have hp : Submodule.map p ⊤ = ⊤ :=
      (Submodule.map_top p).trans (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective N))
    have hmap : p (v - f x) ∈ J • (⊤ : Submodule R ((Fin t → R) ⧸ N)) := by
      rw [← hp, ← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem hmem
    have hz : p (f x) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨x, rfl⟩
    change p v ∈ _
    simpa [map_sub, hz] using hmap
  have hb := (Module.Finite.fg_top (R := R) (M := (Fin t → R) ⧸ N)).eq_bot_of_le_jacobson_smul hq
  apply eq_top_iff.mpr
  intro v _
  apply (Submodule.Quotient.mk_eq_zero N).mp
  exact (Submodule.mem_bot R).mp (hb ▸ Submodule.mem_top)

end DartLean.DetectedTop
