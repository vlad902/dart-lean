module

public import DartLean.Slop.FPF.FPFSimpleInjectiveHelpers
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers
public import DartLean.Slop.RingTheorems.T_101704
public import DartLean.Slop.RingProperties.P_107.Def

/-!
# T_101705 — bilateral FPF and right quasi-duo imply left simple-injectivity

For a minimal left ideal `Rk`, the helper from `FPFSimpleInjectiveHelpers` shows that
`kR ⊆ Rk` under left FPF and right quasi-duo, so `Rk` is two-sided. The private
`twoSidedSimple_le_rightSocle` argument then uses a basis over the endomorphism division
ring and right FPF to put `Rk` in the right socle. Finally, the proof copies the
target-specific right-socle extension argument: a simple-image map is extended over the
left socle by the FPF trace argument.

This is a direct proof.  No published source is known, so this theorem has no external
citation.
-/

@[expose] public section

universe u

namespace DartLean

open MulOpposite FPFSimpleInj FPFSocle FPFKaschSemilocal IdealHomExtension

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
private theorem twoSidedSimple_le_rightSocle (hFPF : P_79.right R) {S : Ideal R}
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
      simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply,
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

/-- Bilateral FPF and right quasi-duo imply left simple-injectivity. -/
@[dart_ring_theorem]
theorem T_101705 :
    P_79.left R ∧ P_79.right R ∧ P_96.right R → P_107.left R := by
  classical
  rintro ⟨h79l, h79r, h96r⟩ T f hsimple
  have hA : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hsimple
  obtain ⟨k, ⟨t₀, rfl⟩, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.ne_bot
  let k := f t₀
  have hspan : Ideal.span {k} = LinearMap.range f :=
    (hA.le_iff.mp ((Submodule.span_singleton_le_iff_mem ..).mpr
      (LinearMap.mem_range_self f t₀))).resolve_left
      (fun h => hk0 (show k ∈ (⊥ : Ideal R) from
        h ▸ Ideal.mem_span_singleton_self k))
  have hk : IsAtom (Ideal.span {k} : Ideal R) := hspan ▸ hA
  have hk_mem : k ∈ Ideal.span {k} := Ideal.mem_span_singleton_self _
  have hkr (r : R) : k * r ∈ Ideal.span {k} :=
    mul_mem_span_of_quasiDuo h79l h96r hk (fun _ hx => hx) r
  have hSright : ∀ x ∈ Ideal.span {k}, ∀ r : R, x * r ∈ Ideal.span {k} := by
    intro x hx r
    obtain ⟨a, rfl⟩ := mem_span_singleton_iff.mp hx
    simpa [mul_assoc] using (Ideal.span {k}).mul_mem_left a (hkr r)
  have hsimpleS : IsSimpleModule R (Ideal.span {k}) :=
    isSimpleModule_iff_isAtom.mpr hk
  have hntrivS : Nontrivial (Ideal.span {k}) := by
    refine ⟨⟨0, ⟨k, hk_mem⟩, ?_⟩⟩
    intro h
    have hval := congrArg Subtype.val h
    exact hk0 (by simpa [k] using hval.symm)
  have hkRightSocle :
      ∀ x ∈ Ideal.span {k}, op x ∈ Ring.socle Rᵐᵒᵖ :=
    @twoSidedSimple_le_rightSocle R _ h79r (Ideal.span {k}) hk
      hsimpleS hntrivS hSright
  obtain ⟨C, hCL, hTC, hLC⟩ := exists_compl_in_socle T
  let p : R →ₗ.[R] R := ⟨T, f⟩
  let q : R →ₗ.[R] R := ⟨C, 0⟩
  have hpq : ∀ (x : p.domain) (y : q.domain), (x : R) = y → p x = q y := by
    intro x y heq
    have hm : (x : R) ∈ T ⊓ C := ⟨x.property, heq ▸ y.property⟩
    rw [hTC, Submodule.mem_bot] at hm
    have : x = 0 := Subtype.ext hm
    simp [p, q, this]
  let g := p.sup q hpq
  have hT : T ≤ g.domain := le_sup_left
  have hL : Ring.socle R ≤ g.domain := hLC
  have hg (x : T) : g ⟨x, hT x.property⟩ = f x :=
    ((p.left_le_sup q hpq).2 (x := x) (y := ⟨x, hT x.property⟩) rfl).symm
  let x₀ : g.domain := ⟨t₀, hT t₀.property⟩
  have hx₀ : g x₀ = k := hg t₀
  have hcyc (x : g.domain) : ∃ r : R, g x = r * k := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.property
    rw [LinearPMap.sup_apply hpq ⟨a, ha⟩ ⟨b, hb⟩ x hab]
    change ∃ r : R, f ⟨a, ha⟩ + 0 = r * k
    rw [add_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ LinearMap.mem_range_self f ⟨a, ha⟩ : f ⟨a, ha⟩ ∈ Ideal.span {k})
    exact ⟨r, hr.symm⟩
  let c := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op k)
  let E : Ideal Rᵐᵒᵖ := {
    carrier := {a | ∃ b : R, ∀ x : g.domain, g x * a.unop = (x : R) * b}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro a d ⟨b, hb⟩ ⟨e, he⟩
      exact ⟨b + e, fun x => by rw [unop_add, mul_add, mul_add, hb, he]⟩
    smul_mem' := by
      rintro a d ⟨b, hb⟩
      refine ⟨b * a.unop, fun x => ?_⟩
      change g x * (d.unop * a.unop) = _
      rw [← mul_assoc, hb, mul_assoc]
  }
  have hkL : k ∈ Ring.socle R :=
    TauCeti.le_socle hsimple (LinearMap.mem_range_self f t₀)
  have hc : LinearMap.range c ≤ Ring.socle Rᵐᵒᵖ := by
    rw [LinearMap.range_toSpanSingleton]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (hkRightSocle k hk_mem)
  have hatom (J : Ideal Rᵐᵒᵖ) (hJ : IsAtom J) (hJc : J ≤ LinearMap.range c) :
      J ≤ Submodule.map c E := by
    intro z hz
    obtain ⟨a, ha⟩ := hJc hz
    refine Submodule.mem_map.mpr ⟨a, ?_, ha⟩
    by_cases hz0 : z = 0
    · refine ⟨0, fun x => ?_⟩
      obtain ⟨r, hr⟩ := hcyc x
      have hka : k * a.unop = 0 := by
        change op (k * a.unop) = z at ha
        simpa [hz0] using congrArg unop ha
      rw [hr, mul_assoc, hka, mul_zero, mul_zero]
    let F : g.domain →ₗ[R] R :=
      LinearMap.toSpanSingleton R R a.unop ∘ₗ g.toFun
    have hz' : op (k * a.unop) = z := ha
    have hF₀ : F x₀ = k * a.unop := by
      change g x₀ * a.unop = _
      rw [hx₀]
    apply extends_of_simple_right h79l F J hJ ?_ x₀ ?_ ?_ ?_
    · intro w hw
      obtain ⟨d, hd⟩ := hJc hw
      change op (k * d.unop) = w at hd
      rw [← hd, unop_op]
      exact hL (rightClosed_socle k hkL d.unop)
    · rw [hF₀, hz']
      exact hz
    · intro hFzero
      apply hz0
      rw [← hz', ← hF₀, hFzero, op_zero]
    · intro x
      obtain ⟨r, hr⟩ := hcyc x
      apply Submodule.mem_span_singleton.mpr
      refine ⟨r, ?_⟩
      change r * F x₀ = g x * a.unop
      rw [hF₀, hr, mul_assoc]
  have hcle : LinearMap.range c ≤ Submodule.map c E := by
    let V := LinearMap.range c
    let : IsSemisimpleModule Rᵐᵒᵖ V :=
      TauCeti.le_socle_iff_isSemisimpleModule.mp hc
    have htop : (⊤ : Submodule Rᵐᵒᵖ V) ≤
        Submodule.comap V.subtype (Submodule.map c E) := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top]
      refine sSup_le fun M hM => ?_
      apply Submodule.map_le_iff_le_comap.mp
      let : IsSimpleModule Rᵐᵒᵖ M := hM
      have he := M.equivMapOfInjective V.subtype V.subtype_injective
      exact hatom _ (isSimpleModule_iff_isAtom.mp (he.isSimpleModule_iff.mp hM))
        (Submodule.map_subtype_le _ _)
    exact fun x hx => htop
      (show (⟨x, hx⟩ : V) ∈ (⊤ : Submodule Rᵐᵒᵖ V) from trivial)
  obtain ⟨a, haE, hak⟩ := Submodule.mem_map.mp (hcle (LinearMap.mem_range_self c 1))
  obtain ⟨b, hb⟩ := (show ∃ b : R, ∀ x : g.domain, g x * a.unop = (x : R) * b from haE)
  have hka : k * a.unop = k := by
    simpa [c, LinearMap.toSpanSingleton_apply, smul_eq_mul] using congrArg unop hak
  refine ⟨LinearMap.toSpanSingleton R R b, fun x hx => ?_⟩
  let y : g.domain := ⟨x, hT hx⟩
  obtain ⟨r, hr⟩ := hcyc y
  have hy : g y * a.unop = g y := by rw [hr, mul_assoc, hka]
  exact (hb y).symm.trans (hy.trans (hg ⟨x, hx⟩))

end DartLean
