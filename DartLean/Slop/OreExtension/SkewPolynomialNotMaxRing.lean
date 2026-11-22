module

public import DartLean.Slop.OreExtension.SkewPolynomialPrimitive
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

namespace DartLean

open Finset Multiplicative _root_.SkewPolynomial

/-! # `D[x; σ]` (σ injective) is not a right max ring

The "shift-down Prüfer module": `M = ⊕_{i ≥ 0} eᵢ D` (a right `D`-space, here `ℕ →₀ D`), with
constants acting coordinatewise by right multiplication and `x` by
`(v · x)ᵢ = T(v_{i+1})`, where `T : D → D` is additive with `T(v σ(a)) = T(v) a` and `T(1) = 1`
(`SkewPolynomial.exists_shift`). Its submodules containing a vector with top index `m` contain all
of `M_{m+1} = e₀D ⊕ ⋯ ⊕ e_mD` (apply `x` to reach lower indices, then subtract), so a proper
submodule lies in some `M_n`, hence equals it, and `M_n < M_{n+1} < M`: there is no maximal
submodule.
-/

namespace SkewPolynomial

variable {D : Type*} [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D]

/-- A general right representation: given a right `D`-action `act` on an abelian group `V` and an
additive `S` with `S(v · σ(a)) = S(v) · a`, `x ↦ S` extends to `D[x; σ] → (End V)ᵐᵒᵖ`. -/
noncomputable def rightRepGen {V : Type*} [AddCommMonoid V] (act : D →+* (AddMonoid.End V)ᵐᵒᵖ)
    (S : AddMonoid.End V)
    (hS : ∀ a : D, S * (act ((φ : D →+* D) a)).unop = (act a).unop * S) :
    SkewPolynomial D →+* (AddMonoid.End V)ᵐᵒᵖ :=
  SkewMonoidAlgebra.liftNCRingHom act (powersHom (AddMonoid.End V)ᵐᵒᵖ (MulOpposite.op S))
    (by
      intro x y
      have hSn : ∀ n (a : D), S ^ n * (act ((⇑(φ : D →+* D))^[n] a)).unop
          = (act a).unop * S ^ n := by
        intro n
        induction n with
        | zero => intro a; simp
        | succ n ih =>
            intro a
            rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hS, ← mul_assoc, ih,
              mul_assoc]
      apply MulOpposite.unop_injective
      change S ^ y.toAdd * (act (y • x)).unop = (act x).unop * S ^ y.toAdd
      rw [show y • x = (⇑(φ : D →+* D))^[y.toAdd] x from (φ_iterate_apply _ _).symm, hSn])

theorem rightRepGen_monomial {V : Type*} [AddCommMonoid V] (act : D →+* (AddMonoid.End V)ᵐᵒᵖ)
    (S : AddMonoid.End V)
    (hS : ∀ a : D, S * (act ((φ : D →+* D) a)).unop = (act a).unop * S) (n : ℕ) (r : D)
    (v : V) : (rightRepGen act S hS (monomial n r)).unop v = (⇑S)^[n] ((act r).unop v) := by
  have h : rightRepGen act S hS (monomial n r) = act r *
      powersHom (AddMonoid.End V)ᵐᵒᵖ (MulOpposite.op S) (ofAdd n) := by
    change SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single (ofAdd n) r) = _
    rw [SkewMonoidAlgebra.liftNC_single]
    rfl
  rw [h]
  change (S ^ n) ((act r).unop v) = _
  rw [AddMonoid.End.coe_pow]

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem mapRange_mulRight_apply (c : D) (v : ℕ →₀ D) (i : ℕ) :
    (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight c)) v i = v i * c := by
  simp

/-- Coordinatewise right multiplication on `ℕ →₀ D`. -/
noncomputable def finsuppAct : D →+* (AddMonoid.End (ℕ →₀ D))ᵐᵒᵖ where
  toFun c := MulOpposite.op (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight c))
  map_one' := by
    apply MulOpposite.unop_injective
    ext v i
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight 1)) v i = v i
    rw [mapRange_mulRight_apply, mul_one]
  map_mul' a b := by
    apply MulOpposite.unop_injective
    ext v i
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight (a * b))) v i
      = (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight b))
          ((Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight a)) v) i
    rw [mapRange_mulRight_apply, mapRange_mulRight_apply, mapRange_mulRight_apply, mul_assoc]
  map_zero' := by
    apply MulOpposite.unop_injective
    ext v i
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight 0)) v i = 0
    rw [mapRange_mulRight_apply, mul_zero]
  map_add' a b := by
    apply MulOpposite.unop_injective
    ext v i
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight (a + b))) v i
      = (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight a)) v i
        + (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight b)) v i
    rw [mapRange_mulRight_apply, mapRange_mulRight_apply, mapRange_mulRight_apply, mul_add]

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem finsuppAct_apply (c : D) (v : ℕ →₀ D) (i : ℕ) :
    (finsuppAct c).unop v i = v i * c :=
  mapRange_mulRight_apply c v i

/-- The shift down `(S v)ᵢ = T(v_{i+1})`. -/
noncomputable def shiftDown (T : D →+ D) : AddMonoid.End (ℕ →₀ D) :=
  (Finsupp.mapRange.addMonoidHom T).comp
    (Finsupp.comapDomain.addMonoidHom (f := fun i : ℕ => i + 1) (add_left_injective 1))

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem shiftDown_apply (T : D →+ D) (v : ℕ →₀ D) (i : ℕ) :
    shiftDown T v i = T (v (i + 1)) := by
  change (Finsupp.mapRange.addMonoidHom T) (Finsupp.comapDomain (fun i : ℕ => i + 1) v _) i = _
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.comapDomain_apply]

/-- A type synonym for `ℕ →₀ D`, carrying the shift-down module structure (kept apart from the
coordinatewise `Finsupp` actions). -/
def Pruf (D : Type*) [DivisionRing D] : Type _ := ℕ →₀ D

noncomputable instance (D : Type*) [DivisionRing D] : AddCommGroup (Pruf D) := by
  unfold Pruf; infer_instance

/-- The underlying finitely supported sequence. -/
def Pruf.get (v : Pruf D) : ℕ →₀ D := v

/-- **`D[x; σ]` is not a right max ring** for `σ` injective. -/
theorem not_P_148_right_of_injective (hinj : Function.Injective (φ : D →+* D)) :
    ¬ P_148.right (SkewPolynomial D) := by
  classical
  obtain ⟨T, hT, hT1⟩ := exists_shift hinj
  have hS : ∀ a : D, shiftDown T * (finsuppAct ((φ : D →+* D) a)).unop
      = (finsuppAct a).unop * shiftDown T := by
    intro a
    ext v i
    change shiftDown T ((finsuppAct ((φ : D →+* D) a)).unop v) i
      = (finsuppAct a).unop (shiftDown T v) i
    rw [shiftDown_apply, finsuppAct_apply, finsuppAct_apply, shiftDown_apply, hT]
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = rightRepGen finsuppAct (shiftDown T) hS := ⟨_, rfl⟩
  let ρ : (SkewPolynomial D)ᵐᵒᵖ →+* AddMonoid.End (Pruf D) :=
    { toFun := fun p => (rr p.unop).unop
      map_one' := by rw [MulOpposite.unop_one, map_one, MulOpposite.unop_one]; rfl
      map_mul' := fun p q => by
        rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]; rfl
      map_zero' := by rw [MulOpposite.unop_zero, map_zero, MulOpposite.unop_zero]; rfl
      map_add' := fun p q => by
        rw [MulOpposite.unop_add, map_add, MulOpposite.unop_add]; rfl }
  let _ : Module (SkewPolynomial D)ᵐᵒᵖ (Pruf D) := Module.compHom (Pruf D) ρ
  have hsmul : ∀ (n : ℕ) (r : D) (v : Pruf D),
      (MulOpposite.op (monomial n r) • v).get = (⇑(shiftDown T))^[n] ((finsuppAct r).unop v.get) :=
    fun n r v => by
      change ((rr (monomial n r)).unop v : ℕ →₀ D) = _
      rw [hrr]
      exact rightRepGen_monomial finsuppAct (shiftDown T) hS n r v
  have hadd : ∀ v w : Pruf D, (v + w).get = v.get + w.get := fun _ _ => rfl
  have hsub : ∀ v w : Pruf D, (v - w).get = v.get - w.get := fun _ _ => rfl
  have hzero : (0 : Pruf D).get = 0 := rfl
  have hget_inj : ∀ v w : Pruf D, v.get = w.get → v = w := fun _ _ h => h
  -- action of constants and of `x`
  have hC : ∀ (c : D) (v : Pruf D) (i : ℕ),
      (MulOpposite.op (C c) • v).get i = v.get i * c := by
    intro c v i
    rw [← monomial_zero_left, hsmul, Function.iterate_zero_apply, finsuppAct_apply]
  have hX : ∀ (v : Pruf D) (i : ℕ),
      (MulOpposite.op (X : SkewPolynomial D) • v).get i = T (v.get (i + 1)) := by
    intro v i
    rw [← monomial_one_one_eq_X, hsmul, Function.iterate_one, shiftDown_apply, finsuppAct_apply,
      mul_one]
  -- the submodules `M_n`
  let Mn : ℕ → Submodule (SkewPolynomial D)ᵐᵒᵖ (Pruf D) := fun n =>
    { carrier := {v | ∀ i, n ≤ i → v.get i = 0}
      add_mem' := fun {a b} ha hb i hi => by
        rw [hadd, Finsupp.add_apply, ha i hi, hb i hi, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun p v hv => by
        induction p using MulOpposite.rec' with | _ p => ?_
        induction p using SkewPolynomial.induction with
        | h0 => intro i _; rw [MulOpposite.op_zero, zero_smul]; rfl
        | ha m r q _ _ ih =>
            intro i hi
            rw [MulOpposite.op_add, add_smul, hadd, Finsupp.add_apply, ih i hi, add_zero, hsmul]
            have key : ∀ k (w : ℕ →₀ D), (∀ j, n ≤ j → w j = 0) →
                ∀ j, n ≤ j → (⇑(shiftDown T))^[k] w j = 0 := by
              intro k
              induction k with
              | zero => intro w hw j hj; exact hw j hj
              | succ k ihk =>
                  intro w hw j hj
                  rw [Function.iterate_succ_apply]
                  refine ihk _ (fun j' hj' => ?_) j hj
                  rw [shiftDown_apply, hw _ (by omega), map_zero]
            exact key m _ (fun j hj => by rw [finsuppAct_apply, hv j hj, zero_mul]) i hi }
  have memMn : ∀ {n v}, v ∈ Mn n ↔ ∀ i, n ≤ i → Pruf.get v i = 0 := Iff.rfl
  -- key lemma: a vector with top index `m` regenerates `M_{m+1}`
  have keyN : ∀ (N : Submodule (SkewPolynomial D)ᵐᵒᵖ (Pruf D)) (m : ℕ) (v : Pruf D),
      v ∈ N → v.get m ≠ 0 → (∀ i, m < i → v.get i = 0) → Mn (m + 1) ≤ N := by
    intro N m
    induction m with
    | zero =>
        intro v hv hv0 htop u hu
        have h := N.smul_mem (MulOpposite.op (C ((v.get 0)⁻¹ * u.get 0))) hv
        convert h using 1
        refine hget_inj _ _ (Finsupp.ext fun i => ?_)
        rw [hC]
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
        · rw [memMn.mp hu i hi, htop i hi, zero_mul]
    | succ m ih =>
        intro v hv hv0 htop u hu
        set c := (v.get (m + 1))⁻¹ with hc
        have hw : MulOpposite.op (X : SkewPolynomial D) • (MulOpposite.op (C c) • v) ∈ N :=
          N.smul_mem _ (N.smul_mem _ hv)
        have hlow : Mn (m + 1) ≤ N := by
          refine ih _ hw ?_ ?_
          · rw [hX, hC, hc, mul_inv_cancel₀ hv0, hT1]; exact one_ne_zero
          · intro i hi
            rw [hX, hC, htop _ (by omega), zero_mul, map_zero]
        have hv' := N.smul_mem (MulOpposite.op (C (c * u.get (m + 1)))) hv
        have hdiff : u - MulOpposite.op (C (c * u.get (m + 1))) • v ∈ N := by
          refine hlow (memMn.mpr fun i hi => ?_)
          rw [hsub, Finsupp.sub_apply, hC]
          rcases (show m + 1 ≤ i from hi).lt_or_eq with h | rfl
          · rw [memMn.mp hu i (by omega), htop i h, zero_mul, sub_zero]
          · rw [hc, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul, sub_self]
        have := N.add_mem hdiff hv'
        rwa [sub_add_cancel] at this
  let e : ℕ → Pruf D := fun n => (Finsupp.single n (1 : D) : ℕ →₀ D)
  have hsingle : ∀ n, (e n).get n ≠ 0 := fun n => by
    change (Finsupp.single n (1 : D)) n ≠ 0
    simp
  have hMn_ne_top : ∀ n, Mn n ≠ ⊤ := fun n h => by
    have : e n ∈ Mn n := h ▸ Submodule.mem_top
    exact hsingle n (memMn.mp this n le_rfl)
  have hMn_lt : ∀ n, Mn n < Mn (n + 1) := by
    intro n
    refine lt_of_le_of_ne (fun v hv i hi => hv i (by omega)) fun h => ?_
    have : e n ∈ Mn (n + 1) := memMn.mpr fun i hi => by
      change (Finsupp.single n (1 : D)) i = 0
      rw [Finsupp.single_apply, ite_eq_right (by omega)]
    rw [← h] at this
    exact hsingle n (memMn.mp this n le_rfl)
  intro h
  have : Nontrivial (Pruf D) := inferInstanceAs (Nontrivial (ℕ →₀ D))
  obtain ⟨N, hN⟩ := h (Pruf D) inferInstance
  -- `N` lies in some `M_n`
  have hbound : ∃ n, N ≤ Mn n := by
    by_contra hcon
    push Not at hcon
    apply hN.1
    rw [eq_top_iff]
    intro u _
    obtain ⟨v, hvN, hvn⟩ := IsConcreteLE.not_le_iff_exists.mp (hcon (u.get.support.sup id + 1))
    rw [memMn] at hvn
    push Not at hvn
    obtain ⟨i, hi, hvi⟩ := hvn
    set t := v.get.support.sup id with ht
    have hvt : v.get t ≠ 0 := by
      have hne : v.get.support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr hvi⟩
      obtain ⟨j, hj, hjt⟩ := Finset.exists_mem_eq_sup v.get.support hne id
      rw [ht, hjt]
      exact Finsupp.mem_support_iff.mp hj
    have htop : ∀ j, t < j → v.get j = 0 := fun j hj => by
      by_contra hc
      have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hc)
      simp only [id] at this
      omega
    have hit : i ≤ t := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hvi)
    refine keyN N t v hvN hvt htop (memMn.mpr fun j hj => ?_)
    by_contra hc
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hc)
    simp only [id] at this
    omega
  obtain ⟨n, hn⟩ := hbound
  have hNn : N = Mn n := by
    rcases hn.lt_or_eq with hlt | heq
    · exact absurd (hN.2 _ hlt) (hMn_ne_top n)
    · exact heq
  exact hMn_ne_top (n + 1) (hN.2 _ (hNn ▸ hMn_lt n))

end SkewPolynomial

end DartLean
