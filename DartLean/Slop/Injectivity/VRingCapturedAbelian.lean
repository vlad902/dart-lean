module

public import DartLean.Slop.Injectivity.VRingCapturedSupport

@[expose] public section

/-! # Abelian subidempotents below a captured idempotent

If an idempotent contains no nonzero abelian subidempotent, repeated halving
produces a simple module to which the summation obstruction applies. Every
finite prefix of the decreasing source idempotents still lies below the original
idempotent, so that idempotent acts nontrivially on the simple module.
-/

namespace DartLean.VRingCapturedAbelian

open MulOpposite

variable {Q : Type*} [Ring Q]

/-- Every nonzero subidempotent of an idempotent acting only on injective simples contains
a nonzero abelian subidempotent. -/
theorem exists_abelian_subidempotent
    (hreg : IsVonNeumannRegular Q) (hI : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    {p d : Q} (hd : IsIdempotentElem d) (hd₀ : d ≠ 0) (hpd : p * d = d)
    (hV : ∀ L : Ideal Q, L.IsMaximal → (∃ t : Q ⧸ (L : Submodule Q Q), p • t ≠ 0) →
      Module.Injective Q (Q ⧸ (L : Submodule Q Q))) :
    ∃ f : Q, IsIdempotentElem f ∧ f ≠ 0 ∧ d * f = f ∧ f * d = f ∧ IsAbelianIdem f := by
  classical
  by_contra! hno
  have hdop : IsIdempotentElem (op d) := congrArg op hd.eq
  have hno_op (f : Qᵐᵒᵖ) (hf : IsIdempotentElem f) (hfd : f * op d = f)
      (hab : IsAbelianIdem f) : f = 0 := by
    by_contra hf₀
    let k := op d * f
    have hfk : f * k = f := by rw [← mul_assoc, hfd, hf.eq]
    have hkf : k * f = k := by rw [mul_assoc, hf.eq]
    have hk : IsIdempotentElem k := by
      change (op d * f) * k = k
      rw [mul_assoc, hfk]
    have hk₀ : k ≠ 0 := fun h => hf₀ (by simpa [h] using hfk.symm)
    have hkd : k * op d = k := by rw [mul_assoc, hfd]
    have hdk : op d * k = k := by rw [← mul_assoc, hdop.eq]
    have hkab : IsAbelianIdem k :=
      isAbelianIdem_of_factor hab hkf hf.eq hkf.symm (by rw [hkf, hk.eq])
    refine hno k.unop (congrArg unop hk.eq) (fun h => hk₀ (unop_injective h))
      (congrArg unop hkd) (congrArg unop hdk) ?_
    intro g hg hkg hgk s
    have hh := hkab (op g) (show IsIdempotentElem (op g) from congrArg op hg.eq)
      (congrArg op hgk) (congrArg op hkg) (op s)
    simpa only [unop_mul, unop_op, mul_assoc] using (congrArg unop hh).symm
  have hregOp : IsVonNeumannRegular Qᵐᵒᵖ := by
    intro x
    obtain ⟨y, hy⟩ := hreg x.unop
    exact ⟨op y, by simpa only [op_mul, op_unop, mul_assoc] using congrArg op hy⟩
  obtain ⟨G, P, X, Y, hstep, horth, hPX, hGY, hYP, hXG, hYX, hfinite⟩ :=
    VRingCapturedSupport.exists_nested_copies hregOp (isCSRing_of_injective hI)
      hdop (fun h => hd₀ (op_injective h)) hno_op
  obtain ⟨L, hL, t, ht, hdt, hGt⟩ := VRingCapturedSupport.exists_simple_fixed d
    (fun i => (G i).unop) (fun n => by
      obtain ⟨r, hr, _, hrd, hGr⟩ := hfinite n
      exact ⟨r.unop, fun h => hr (unop_injective h), congrArg unop hrd,
        fun i hi => congrArg unop (hGr i hi).2⟩)
  let : IsSimpleModule Q (Q ⧸ (L : Submodule Q Q)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hL)
  have hpt : p • t ≠ 0 := by
    rw [← hdt, ← mul_smul, hpd, hdt]
    exact ht
  exact VRingSummation.not_injective_of_orthogonal_copies hreg hI
    (p := fun i => (P i).unop) (x := fun i => (Y i).unop) (v := fun i => (X i).unop) ht hGt
    (fun i => congrArg unop (hstep i).2)
    (fun i j hij => congrArg unop (horth j i (Ne.symm hij)))
    (fun i => congrArg unop (hYP i)) (fun i => congrArg unop (hXG i))
    (fun i => congrArg unop (hPX i)) (fun i => congrArg unop (hYX i)) (hV L hL ⟨t, hpt⟩)

end DartLean.VRingCapturedAbelian
