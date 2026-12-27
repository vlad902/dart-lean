module

public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers -- shake: keep
public import DartLean.Slop.FPF.FPFSocleFinite -- shake: keep
public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers -- shake: keep

/-!
# Two-sided minimal left ideals of a right FPF ring lie in the right socle

`FPFTwoSidedSimple.twoSidedSimple_le_rightSocle`: in a right FPF ring, if `S` is a minimal left
ideal that is also a right ideal, then every element of `S` lies in the right socle.  The proof
takes a basis of `S` over the division ring `End(_R S)` and uses right FPF to see that each
basis coordinate generates a minimal right ideal.
-/

@[expose] public section

universe u

namespace DartLean

open MulOpposite FPFSimpleInj FPFSocle FPFKaschSemilocal IdealHomExtension

namespace FPFTwoSidedSimple

variable {R : Type u} [Ring R]

private def rightMulEnd {S : Ideal R} (hS : ∀ x ∈ S, ∀ r : R, x * r ∈ S) (r : R) :
    Module.End R S where
  toFun x := ⟨x.val * r, hS x.val x.property r⟩
  map_add' x y := by
    apply Subtype.ext
    simp [add_mul]
  map_smul' a x := by
    apply Subtype.ext
    simp [mul_assoc]

/-- In a right FPF ring, every two-sided left-simple ideal is contained in the right socle. -/
theorem twoSidedSimple_le_rightSocle (hFPF : P_79.right R) {S : Ideal R}
    (hS : IsAtom S) [IsSimpleModule R S] [Nontrivial S]
    (hSright : ∀ x ∈ S, ∀ r : R, x * r ∈ S) :
    ∀ x ∈ S, op x ∈ Ring.socle Rᵐᵒᵖ := by
  classical
  let D := Module.End R S
  let b := Module.Free.chooseBasis D S
  let ρ : R →+* Dᵐᵒᵖ := {
    toFun r := op (rightMulEnd hSright r)
    map_one' := by
      apply congrArg op
      ext x
      simp [rightMulEnd]
    map_mul' r s := by
      apply congrArg op
      ext x
      simp [rightMulEnd, mul_assoc]
    map_zero' := by
      apply congrArg op
      ext x
      simp [rightMulEnd]
    map_add' r s := by
      apply congrArg op
      ext x
      change x.val * (r + s) = x.val * r + x.val * s
      rw [mul_add]
  }
  let Sop : Ideal Rᵐᵒᵖ := {
    carrier := {x | x.unop ∈ S}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change x.unop ∈ S at hx
      change y.unop ∈ S at hy
      simpa using S.add_mem hx hy
    smul_mem' := by
      intro a x hx
      change x.unop ∈ S at hx
      change x.unop * a.unop ∈ S
      exact hSright x.unop hx a.unop
  }
  let W : Ideal Rᵐᵒᵖ := Ideal.span (Set.range fun i => op ((b i : S) : R))
  have hWle : W ≤ Sop := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (b i).property
  have hWeq : W = Sop := by
    apply le_antisymm hWle
    by_contra hWnot
    have hcore : ∀ a : Rᵐᵒᵖ, (∀ s : Rᵐᵒᵖ, a * s ∈ W) → a = 0 := by
      intro a ha
      by_contra ha0
      have haW : a ∈ W := by simpa using ha 1
      have haS : a.unop ∈ S := hWle haW
      have haS0 : a.unop ≠ 0 := fun h => ha0 (by simpa using congrArg op h)
      have hspan : Ideal.span {a.unop} = S := by
        have hle : Ideal.span {a.unop} ≤ S :=
          span_singleton_le_iff.mpr haS
        exact (hS.le_iff.mp hle).resolve_left (span_singleton_ne_bot haS0)
      have hSleW : Sop ≤ W := by
        intro x hx
        change x.unop ∈ S at hx
        obtain ⟨c, hc⟩ := (mem_span_singleton_iff.mp (hspan ▸ hx))
        have hm : a * op c ∈ W := ha (op c)
        change op (c * a.unop) ∈ W at hm
        change op x.unop ∈ W
        rw [← hc]
        exact hm
      exact hWnot hSleW
    obtain ⟨n, x, y, hy, hsum⟩ :=
      FPFSocle.exists_one_eq_sum (R := Rᵐᵒᵖ)
        ((RingProperty.right_iff_left_op R).mp hFPF)
        W hcore
    let leftMul (a : R) : S →ₗ[D] S := {
      toFun z := ⟨a * z.val, S.mul_mem_left a z.property⟩
      map_add' z w := by
        apply Subtype.ext
        change a * (z.val + w.val) = a * z.val + a * w.val
        rw [mul_add]
      map_smul' f z := by
        apply Subtype.ext
        change (a • f z).val = (f (a • z)).val
        exact congrArg Subtype.val (map_smul f a z).symm
    }
    have hkill (j : Fin n) (i : Module.Free.ChooseBasisIndex D S) :
      leftMul (y j).unop (b i) = 0 := by
      apply Subtype.ext
      have hw : op ((b i : S) : R) ∈ W := by
        apply Submodule.subset_span
        exact ⟨i, rfl⟩
      have h := hy j (op ((b i : S) : R)) hw
      change (y j).unop * (b i).val = 0
      exact congrArg unop h
    have hkillS (i : Fin n) : ∀ z ∈ S, (y i).unop * z = 0 := by
      have hzero : leftMul (y i).unop = 0 := by
        apply b.ext
        intro j
        exact hkill i j
      intro z hz
      have hz' := congrArg (fun f : S →ₗ[D] S => f ⟨z, hz⟩) hzero
      exact congrArg Subtype.val hz'
    have hsumR : (∑ i, (y i).unop * (x i).unop) = 1 := by
      have h := congrArg unop hsum
      simpa only [Finset.unop_sum, unop_one, unop_mul] using h
    obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
    have hkillone : (∑ i, (y i).unop * (x i).unop) * k = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      simpa [mul_assoc] using
        hkillS i ((x i).unop * k) (S.mul_mem_left (x i).unop hk)
    apply hk0
    calc
      k = 1 * k := by simp
      _ = (∑ i, (y i).unop * (x i).unop) * k := by rw [hsumR]
      _ = 0 := hkillone
  have hρsurj : Function.Surjective ρ := by
    intro d
    let f : D := d.unop
    obtain ⟨i₀⟩ := b.index_nonempty
    have hmem : op ((f (b i₀)).val) ∈ W := by
      rw [hWeq]
      exact (f (b i₀)).property
    obtain ⟨m, c, g, heq⟩ := Submodule.mem_span_set'.mp hmem
    choose idx hidx using fun j => (g j).property
    have heqS : (∑ j, (g j).val.unop * (c j).unop) = (f (b i₀)).val := by
      have h := congrArg unop heq
      simpa only [Finset.unop_sum, smul_eq_mul, unop_mul, unop_op] using h
    have hidx' (j : Fin m) : (g j).val.unop = (b (idx j)).val := by
      have h := congrArg unop (hidx j)
      simpa using h.symm
    have hvec : (∑ j, rightMulEnd hSright (c j).unop (b (idx j))) = f (b i₀) := by
      apply Subtype.ext
      simpa [rightMulEnd, hidx'] using heqS
    have hcoord :
        f = ∑ j, if idx j = i₀ then rightMulEnd hSright (c j).unop else 0 := by
      have h := congrArg (fun z : S => (b.repr z) i₀) hvec
      have hfcoord : (b.repr (f (b i₀))) i₀ = f := by
        change (b.repr (f • b i₀)) i₀ = f
        rw [map_smul, b.repr_self]
        simp
      have h' := h.trans hfcoord
      simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply, eq_comm,
        ← Module.End.smul_def] using h'.symm
    let r : R := Finset.univ.sum fun j : Fin m =>
      if idx j = i₀ then (c j).unop else 0
    have hr :
        rightMulEnd hSright r =
          ∑ j, if idx j = i₀ then rightMulEnd hSright (c j).unop else 0 := by
      ext z
      have hApp :
          ((∑ j : Fin m, if idx j = i₀ then rightMulEnd hSright (c j).unop else 0) z).val =
            ∑ j, ((if idx j = i₀ then rightMulEnd hSright (c j).unop else 0) z).val := by
        rw [LinearMap.sum_apply]
        exact Submodule.coe_sum S
          (fun j => (if idx j = i₀ then rightMulEnd hSright (c j).unop else 0) z)
          Finset.univ
      rw [hApp]
      simp only [rightMulEnd]
      change z.val * (Finset.univ.sum fun j : Fin m =>
          if idx j = i₀ then (c j).unop else 0) =
        ∑ j, ((if idx j = i₀ then rightMulEnd hSright (c j).unop else 0) z).val
      rw [Finset.mul_sum]
      change (Finset.univ : Finset (Fin m)).sum
          (fun j => z.val * (if idx j = i₀ then (c j).unop else 0)) =
        (Finset.univ : Finset (Fin m)).sum
          (fun j => ((if idx j = i₀ then rightMulEnd hSright (c j).unop else 0) z).val)
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hji : idx j = i₀ <;> simp [hji, rightMulEnd]
    refine ⟨r, ?_⟩
    apply MulOpposite.unop_injective
    change rightMulEnd hSright r = d.unop
    exact (hcoord.trans hr.symm).symm
  have lineAtom (i : Module.Free.ChooseBasisIndex D S) :
      IsAtom (Ideal.span {op ((b i : S) : R)} : Ideal Rᵐᵒᵖ) := by
    have hbi : (b i : S) ≠ 0 := b.ne_zero i
    apply MinInjKasch.isAtom_span_of_forall (R := Rᵐᵒᵖ) (by simpa using hbi)
    intro y hy
    obtain ⟨a, rfl⟩ := op_surjective y
    have hba : (b i : S).val * a ≠ 0 := by
      intro h
      apply hy
      simpa only [op_mul, op_zero] using congrArg op h
    have hmul0 : rightMulEnd hSright a ≠ 0 := by
      intro hm
      have he := congrArg (fun g : D => (g (b i)).val) hm
      exact hba (by
        change (b i : S).val * a = 0 at he
        exact he)
    obtain ⟨t, ht⟩ := hρsurj (op ((rightMulEnd hSright a)⁻¹))
    have htinverse : rightMulEnd hSright t = (rightMulEnd hSright a)⁻¹ :=
      MulOpposite.op_injective ht
    have hback : ((b i : S).val * a) * t = (b i : S).val := by
      have h := congrArg (fun g : D => (g (b i)).val)
        (inv_mul_cancel₀ hmul0)
      calc
        ((b i : S).val * a) * t =
            (rightMulEnd hSright t (rightMulEnd hSright a (b i))).val := by
              simp [rightMulEnd]
        _ = ((rightMulEnd hSright a)⁻¹ (rightMulEnd hSright a (b i))).val := by
              rw [htinverse]
        _ = (b i).val := h
    refine ⟨op t, ?_⟩
    calc
      op t * (op a * op ((b i : S) : R)) =
          op (((b i : S).val * a) * t) := by simp [op_mul, mul_assoc]
      _ = op ((b i : S) : R) := congrArg op hback
  have line_le_socle (i : Module.Free.ChooseBasisIndex D S) :
      Ideal.span {op ((b i : S) : R)} ≤ Ring.socle Rᵐᵒᵖ := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup (lineAtom i)
  have hterm (i : Module.Free.ChooseBasisIndex D S) (c : D) :
      op ((c • b i : S) : R) ∈ Ring.socle Rᵐᵒᵖ := by
    obtain ⟨r, hr⟩ := hρsurj (op c)
    have hcr : c = rightMulEnd hSright r := by
      apply MulOpposite.op_injective
      exact hr.symm
    have hmem : op ((rightMulEnd hSright r (b i) : S) : R) ∈
        Ideal.span {op ((b i : S) : R)} := by
      change op r * op ((b i : S) : R) ∈ _
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [hcr, Module.End.smul_def]
    exact (line_le_socle i) hmem
  intro z hz
  have hsum : ∀ v : Module.Free.ChooseBasisIndex D S →₀ D,
      op ((b.repr.symm v : S) : R) ∈ Ring.socle Rᵐᵒᵖ := by
    intro v
    induction v using Finsupp.induction with
    | zero => simp
    | single_add i c v hi hc ih =>
      have heq : b.repr.symm (Finsupp.single i c + v) =
          c • b i + b.repr.symm v := by
        rw [map_add, Module.Basis.repr_symm_single]
      rw [heq]
      change op ((c • b i).val + (b.repr.symm v).val) ∈ Ring.socle Rᵐᵒᵖ
      rw [op_add]
      exact (Ring.socle Rᵐᵒᵖ).add_mem (hterm i c) ih
  have hzrepr : b.repr.symm (b.repr (⟨z, hz⟩ : S)) = (⟨z, hz⟩ : S) :=
    b.repr.symm_apply_apply ⟨z, hz⟩
  have := hsum (b.repr ⟨z, hz⟩)
  rw [hzrepr] at this
  exact this

end FPFTwoSidedSimple

end DartLean
