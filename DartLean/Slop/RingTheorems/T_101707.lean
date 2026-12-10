module

public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers
public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # T_101707 — left FPF and left mininjectivity imply left simple-injectivity

Left mininjectivity makes the right orbit of every generator of a minimal left ideal simple (Nicholson and Yousif, *Quasi-Frobenius Rings*, Theorem 2.21(a),
mirrored). Finite annihilator tests for that simple right module, followed by a trace argument
in the injective hull, extend the simple-image map. No published source for the full
implication is known.  Left P-injective rings are left mininjective (`T_644_left`), so this
covers left FPF ∧ left P-injective.
-/

open MulOpposite IdealHomExtension MinInjKasch

variable {R : Type u} [Ring R]

private theorem extends_of_minInjective_and_fpf (hfpf : P_79.left R) (hmin : P_179.left R)
    {I : Ideal R} (f : I →ₗ[R] R) {s : R} (hs : IsAtom (Ideal.span {s}))
    (hfs : LinearMap.range f = Ideal.span {s}) : Extends f := by
  classical
  by_contra hno
  let V : Ideal Rᵐᵒᵖ := Ideal.span {op s}
  have : IsSimpleModule Rᵐᵒᵖ V := isSimpleModule_iff_isAtom.mpr (isAtom_op hmin hs)
  let inc := FPFKaschSemilocal.unopLin (R := R) ∘ₗ V.subtype
  obtain ⟨n, w, hw⟩ := FPFKaschSemilocal.exists_finite_ann hfpf V inc
    (unop_injective.comp V.injective_subtype)
  choose r hr using fun i => Ideal.mem_span_singleton'.mp (w i).property
  have hw' : ∀ i, (w i : Rᵐᵒᵖ).unop = s * (r i).unop := by
    intro i
    exact (congrArg unop (hr i)).symm
  obtain ⟨E, _, _, j, hj⟩ := exists_isInjectiveHull (R := R) R
  choose F hF using fun i => hj.injective_module.out I.subtype I.injective_subtype
    (j ∘ₗ LinearMap.mulRight R (r i).unop ∘ₗ f)
  let M := Submodule.span R (insert (j 1) (Set.range fun i => F i 1))
  have : Module.Finite R M := Module.Finite.iff_fg.mpr
    ⟨insert (j 1) (Finset.univ.image fun i => F i 1), by
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rfl⟩
  let ι := j.codRestrict M fun a => by
    have he : j a = a • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [he]
    exact M.smul_mem a (Submodule.subset_span (Set.mem_insert _ _))
  have : FaithfulSMul R M :=
    FPFDeltaStar.faithfulSMul_of_injective (show Function.Injective ι from
      fun _ _ h => hj.injective_map (congrArg Subtype.val h))
  have hι : ∀ (g : M →ₗ[R] R) (a : R), g (ι a) = a * g (ι 1) := by
    intro g a
    rw [show ι a = a • ι 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hkill : ∀ (g : M →ₗ[R] R) (v : V), (v : Rᵐᵒᵖ).unop * g (ι 1) = 0 := by
    intro g v
    have ha := hw (op (g (ι 1))) (fun i => ?_) v
    · exact congrArg (fun x : V => (x : Rᵐᵒᵖ).unop) ha
    apply Subtype.ext
    apply unop_injective
    change (w i : Rᵐᵒᵖ).unop * g (ι 1) = 0
    rw [hw']
    by_contra hn
    have hsV : (op s : Rᵐᵒᵖ) ∈ V := Ideal.mem_span_singleton_self _
    have hne : (op (g (ι 1)) • w i : V) ≠ 0 := by
      intro he
      have hh := congrArg (fun x : V => (x : Rᵐᵒᵖ).unop) he
      change (w i : Rᵐᵒᵖ).unop * g (ι 1) = 0 at hh
      exact hn (hw' i ▸ hh)
    obtain ⟨d, hd⟩ := IsSimpleModule.toSpanSingleton_surjective Rᵐᵒᵖ hne (⟨op s, hsV⟩ : V)
    have hds := congrArg (fun x : V => (x : Rᵐᵒᵖ).unop) hd
    change ((w i : Rᵐᵒᵖ).unop * g (ι 1)) * d.unop = s at hds
    rw [hw'] at hds
    let y : M := ⟨F i 1, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
    apply hno
    refine ⟨LinearMap.mulRight R (g y * d.unop), fun t ht => ?_⟩
    have hty : t • y = ι (f ⟨t, ht⟩ * (r i).unop) := by
      apply Subtype.ext
      change t • F i 1 = j (f ⟨t, ht⟩ * (r i).unop)
      rw [← map_smul, smul_eq_mul, mul_one]
      exact hF i ⟨t, ht⟩
    have hgt : t * g y = (f ⟨t, ht⟩ * (r i).unop) * g (ι 1) := by
      rw [← smul_eq_mul, ← map_smul, hty, hι]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hfs ▸ LinearMap.mem_range_self f ⟨t, ht⟩)
    change t * (g y * d.unop) = f ⟨t, ht⟩
    rw [← mul_assoc, hgt, ← hb, mul_assoc b, mul_assoc b, mul_assoc b, hds]
  have hs0 : s ≠ 0 := fun h => hs.ne_bot (Ideal.span_singleton_eq_bot.mpr h)
  have htrace : ∀ (g : M →ₗ[R] R) (m : M), s * g m = 0 := by
    intro g m
    by_cases hz : s • (m : E) = 0
    · have h0 : s • m = 0 := Subtype.ext hz
      rw [← smul_eq_mul, ← map_smul, h0, map_zero]
    obtain ⟨a, ⟨w, hw⟩, hne⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hj.essential_range.to_tc) _ hz
    have has : a * s ≠ 0 := fun h => hne (by rw [smul_smul, h, zero_smul])
    obtain ⟨b, hb⟩ := FPFSimpleInj.exists_mul_mul_eq hs has
    have hsw : s • (m : E) = j (b * w) := by
      rw [← smul_eq_mul, map_smul, hw, smul_smul, smul_smul, mul_assoc b, hb]
    have hl : ∀ x : R, x * s = 0 → x * (b * w) = 0 := by
      intro x hx
      apply hj.injective_map
      rw [map_zero, ← smul_eq_mul, map_smul, ← hsw, smul_smul, hx, zero_smul]
    obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmin s (b * w) hs hl
    have hsm : s • m = ι (s * c) := Subtype.ext (by rw [← hc]; exact hsw)
    have hmem : op (s * c) ∈ V := by
      rw [op_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [← smul_eq_mul, ← map_smul, hsm, hι]
    exact hkill g ⟨op (s * c), hmem⟩
  obtain ⟨m, G, hG⟩ := hfpf M inferInstance inferInstance
  obtain ⟨v, hv⟩ := hG 1
  apply hs0
  calc s = s * G v := by rw [hv, mul_one]
       _ = 0 := by
        rw [← Finset.univ_sum_single v, map_sum, Finset.mul_sum]
        exact Finset.sum_eq_zero fun i _ =>
          htrace (G ∘ₗ LinearMap.single R (fun _ => M) i) (v i)

@[dart_ring_theorem]
theorem T_101707 : P_79.left R ∧ P_179.left R → P_107.left R := by
  rintro ⟨hfpf, hmi⟩ I f hsimple
  have hA := isSimpleModule_iff_isAtom.mp hsimple
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.ne_bot
  have hle : Ideal.span {s} ≤ LinearMap.range f := Ideal.span_singleton_le_iff_mem _ |>.mpr hs
  have heq := (hA.le_iff.mp hle).resolve_left (fun h => hs0 (Ideal.span_singleton_eq_bot.mp h))
  exact extends_of_minInjective_and_fpf hfpf hmi f (heq ▸ hA) heq.symm

theorem T_101707_right : P_79.right R ∧ P_179.right R → P_107.right R :=
  T_101707 (R := Rᵐᵒᵖ)

end DartLean
