module

public import DartLean.Slop.FPF.FPFKaschSemilocalHelpers
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

/-! # Left FPF with essential right socle implies left simple-injectivity

A faithful cyclic quotient forces the left socle into the right socle. For a
simple-image map, the finite graph argument can then be applied separately to
each simple constituent of the right orbit of an image generator.
-/

namespace DartLean

open MulOpposite FPFSocle IdealHomExtension

universe u

variable {R : Type u} [Ring R]

private theorem leftSocle_le_right (hfpf : P_79.left R) (hess : P_101.right R) :
    ∀ x ∈ Ring.socle R, op x ∈ Ring.socle Rᵐᵒᵖ := by
  let D : Ideal R := {
    carrier := {x | op x ∈ Ring.socle Rᵐᵒᵖ}
    add_mem' hx hy := (Ring.socle Rᵐᵒᵖ).add_mem hx hy
    zero_mem' := by simp
    smul_mem' r x hx := rightClosed_socle (op x) hx (op r) }
  have hD : RightClosed D := fun x hx r => (Ring.socle Rᵐᵒᵖ).mul_mem_left (op r) hx
  obtain ⟨W, hWL, hinf, hsup⟩ := exists_compl_in_socle D
  let K : Ideal Rᵐᵒᵖ := {
    carrier := {a | a.unop ∈ core W}
    add_mem' ha hb := (core W).add_mem ha hb
    zero_mem' := (core W).zero_mem
    smul_mem' a b hb := rightClosed_core W b.unop hb a.unop }
  have hess' : IsEssential (Ring.socle Rᵐᵒᵖ) := hess
  have hK : K = ⊥ := by
    by_contra h
    apply hess' K h
    rw [eq_bot_iff]
    intro a ha
    have hm : a.unop ∈ D ⊓ W := ⟨op_unop a ▸ ha.1, core_le W ha.2⟩
    rw [hinf, Submodule.mem_bot] at hm
    simpa using congrArg op hm
  obtain ⟨n, s, a, t, b, ha, hb, hone⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf W W (fun r hr _ => by
      have hm : op r ∈ K := hr
      rw [hK, Submodule.mem_bot] at hm
      exact op_injective (hm.trans op_zero.symm))
  have hmul (a : R) (ha : ∀ w ∈ W, w * a = 0) : ∀ x ∈ Ring.socle R, x * a ∈ D := by
    intro x hx
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp (hsup hx)
    rw [add_mul, ha w hw, add_zero]
    exact hD y hy a
  intro x hx
  change x ∈ D
  suffices x * (∑ i : Fin n, (s i * a i + t i * b i)) ∈ D by simpa only [hone, mul_one] using this
  rw [Finset.mul_sum]
  refine D.sum_mem fun i _ => ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact D.add_mem (hmul (a i) (ha i) _ (rightClosed_socle x hx (s i)))
    (hmul (b i) (hb i) _ (rightClosed_socle x hx (t i)))

/-- Extend a cyclic-image map whose image generator lies in a simple right ideal
contained in the domain. -/
theorem extends_of_simple_right (hfpf : P_79.left R) {T : Ideal R}
    (f : T →ₗ[R] R) (J : Ideal Rᵐᵒᵖ) (hJ : IsAtom J)
    (hT : ∀ a ∈ J, unop a ∈ T)
    (x₀ : T) (hf : op (f x₀) ∈ J) (hx₀ : f x₀ ≠ 0) (hcyc : ∀ t, f t ∈ Ideal.span {f x₀}) :
    ∃ b : R, ∀ x : T, f x = (x : R) * b := by
  classical
  let : IsSimpleModule Rᵐᵒᵖ J := isSimpleModule_iff_isAtom.mpr hJ
  obtain ⟨n, w, hw⟩ := FPFKaschSemilocal.exists_finite_ann hfpf J
    (FPFKaschSemilocal.unopLin ∘ₗ J.subtype)
    (unop_injective.comp J.subtype_injective)
  have gen : ∀ z ∈ J, ∃ d : R, op (f x₀ * d) = z := by
    intro z hz
    have hspan : Ideal.span {op (f x₀)} = J :=
      (hJ.le_iff.mp ((Submodule.span_singleton_le_iff_mem ..).mpr (hf))).resolve_left
        (fun h => hx₀ (op_injective (by simpa [h] using Ideal.mem_span_singleton_self (op (f x₀)))))
    have hz' : z ∈ Ideal.span {op (f x₀)} := hspan ▸ hz
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hz'
    exact ⟨d.unop, hd⟩
  choose d hd using fun i => gen (w i : Rᵐᵒᵖ) (w i).property
  let g : Fin n → T →ₗ[R] R := fun i => LinearMap.toSpanSingleton R R (d i) ∘ₗ f
  let graph : (Fin n → T) →ₗ[R] R × (Fin n → R) :=
    (-∑ i, (g i).comp (LinearMap.proj i)).prod (LinearMap.pi fun i => T.subtype.comp (LinearMap.proj i))
  let K := LinearMap.range graph
  let q := K.mkQ
  let j : R →ₗ[R] (R × (Fin n → R)) ⧸ K := q ∘ₗ LinearMap.inl R R _
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro r hr
    change q (r, 0) = 0 at hr
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero K).mp hr
    have hv0 : v = 0 := by
      funext i
      apply Subtype.ext
      exact congrFun (congrArg Prod.snd hv) i
    rw [hv0, map_zero] at hv
    exact (congrArg Prod.fst hv).symm
  let x : Fin n → (R × (Fin n → R)) ⧸ K := fun i => q (0, Pi.single i 1)
  have hrel (i) (v : T) : (v : R) • x i = j (g i v) := by
    change (v : R) • q (0, Pi.single i 1) = q (g i v, 0)
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    let v₁ : Fin n → T := Pi.single i v
    refine ⟨v₁, ?_⟩
    ext1
    · suffices (∑ l, (g l) (v₁ l)) = g i v by
        simpa [graph] using congrArg Neg.neg this
      rw [Finset.sum_eq_single i]
      · simp [v₁]
      · intro l _ hl
        simp [v₁, Pi.single_eq_of_ne hl]
      · simp
    · ext l
      by_cases h : l = i
      · subst l; simp [graph, v₁, smul_eq_mul]
      · simp [graph, v₁, Pi.single_eq_of_ne h]
  by_contra hno
  have kills (F : (R × (Fin n → R)) ⧸ K →ₗ[R] R) (v : (R × (Fin n → R)) ⧸ K)
      (z : J) : z.val.unop * F v = 0 := by
    let a := F (j 1)
    let b := fun i => F (x i)
    have hFa (r : R) : F (j r) = r * a := by
      simpa [a, smul_eq_mul] using (map_smul (F.comp j) r 1)
    have hFb (i) (t : T) : (t : R) * b i = g i t * a := by
      rw [← hFa, ← hrel, map_smul]; rfl
    have ha (i) : op a • w i = 0 := by
      by_contra hi
      have hmem : op ((f x₀ * d i) * a) ∈ J := J.mul_mem_left (op a) (show op (f x₀ * d i) ∈ J by rw [hd]; exact (w i).property)
      have hne : op ((f x₀ * d i) * a) ≠ 0 := fun h =>
        hi (Subtype.ext (by change op a * (w i : Rᵐᵒᵖ) = 0; rw [← hd i]; exact h))
      have hs : Ideal.span {op ((f x₀ * d i) * a)} = J :=
        (hJ.le_iff.mp ((Submodule.span_singleton_le_iff_mem ..).mpr hmem)).resolve_left
          (fun h => hne (show op ((f x₀ * d i) * a) ∈ (⊥ : Ideal Rᵐᵒᵖ) from
            h ▸ Ideal.mem_span_singleton_self _))
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hs ▸ hf :
        op (f x₀) ∈ Ideal.span {op ((f x₀ * d i) * a)})
      have he : f x₀ * (d i * a * c.unop) = f x₀ := by
        simpa [op_mul, smul_eq_mul, mul_assoc] using congrArg unop hc
      apply hno
      refine ⟨b i * c.unop, fun t => ?_⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hcyc t)
      rw [← mul_assoc, hFb]
      change f t = (f t * d i * a) * c.unop
      rw [← hr, smul_eq_mul]
      simpa only [mul_assoc] using (congrArg (r * ·) he).symm
    have hza (z : J) : z.val.unop * a = 0 := by
      simpa using congrArg (fun y : J => y.val.unop) (hw (op a) ha z)
    have hzb (z : J) (i) : z.val.unop * b i = 0 := by
      let t : T := ⟨z.val.unop, hT _ z.property⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hcyc t)
      change (t : R) * b i = 0
      rw [hFb i t]
      change (f t * d i) * a = 0
      have h := hza (w i)
      change (w i : Rᵐᵒᵖ).unop * a = 0 at h
      rw [← hd i, unop_op] at h
      rw [← hr, smul_eq_mul, mul_assoc r, mul_assoc r, h, mul_zero]
    obtain ⟨⟨r, v⟩, rfl⟩ := Submodule.mkQ_surjective K v
    have hv : q (r, v) = j r + ∑ i, v i • x i := by
      change q (r, v) = q (r, 0) + _
      simp only [x, ← map_smul, ← map_sum, ← map_add]
      congr 1
      have hterm (i : Fin n) : v i • ((0, Pi.single i 1) : R × (Fin n → R)) =
          LinearMap.inr R R (Fin n → R) (Pi.single i (v i)) := by
        ext1
        · simp
        · ext l
          by_cases h : l = i
          · subst l; simp [smul_eq_mul]
          · simp [Pi.single_eq_of_ne h]
      simp_rw [hterm]
      rw [← map_sum, Finset.univ_sum_single]
      simp
    rw [hv, map_add, hFa, map_sum, mul_add, Finset.mul_sum]
    rw [← add_zero (0 : R)]
    congr 1
    · rw [← mul_assoc]
      exact hza ⟨op (z.val.unop * r), J.mul_mem_left (op r) z.property⟩
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul, ← mul_assoc]
      exact hzb ⟨op (z.val.unop * v i), J.mul_mem_left (op (v i)) z.property⟩ i
  obtain ⟨m, G, hG⟩ := hfpf _ (Module.Finite.of_surjective q (Submodule.mkQ_surjective K))
    (FPFDeltaStar.faithfulSMul_of_injective hj)
  obtain ⟨v, hv⟩ := hG 1
  have hs : ∑ i, (G ∘ₗ LinearMap.single R _ i) (v i) = 1 := by
    rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    rfl
  apply hx₀
  calc
    f x₀ = f x₀ * ∑ i, (G ∘ₗ LinearMap.single R _ i) (v i) := by rw [hs, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => kills _ _ ⟨op (f x₀), hf⟩

/-- Left FPF plus `Soc(_R R) ⊆ Soc(R_R)` gives left simple-injectivity. -/
theorem P_107_left_of_leftSocle_le_right {R : Type u} [Ring R] (hfpf : P_79.left R)
    (hsoc : ∀ x ∈ Ring.socle R, op x ∈ Ring.socle Rᵐᵒᵖ) : P_107.left R := by
  classical
  intro T f hsimple
  have hS : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hsimple
  obtain ⟨k, ⟨t₀, rfl⟩, hk⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.1
  let k := f t₀
  have hspan : Ideal.span {k} = LinearMap.range f :=
    (hS.le_iff.mp ((Submodule.span_singleton_le_iff_mem ..).mpr (LinearMap.mem_range_self f t₀)))
      |>.resolve_left (fun h => hk (show k ∈ (⊥ : Ideal R) from h ▸ Ideal.mem_span_singleton_self k))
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
      rw [← mul_assoc, hb, mul_assoc] }
  have hkL : k ∈ Ring.socle R :=
    TauCeti.le_socle hsimple (LinearMap.mem_range_self f t₀)
  have hc : LinearMap.range c ≤ Ring.socle Rᵐᵒᵖ := by
    rw [LinearMap.range_toSpanSingleton]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (hsoc k hkL)
  have hatom (J : Ideal Rᵐᵒᵖ) (hJ : IsAtom J) (hJc : J ≤ LinearMap.range c) : J ≤ Submodule.map c E := by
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
    let F : g.domain →ₗ[R] R := LinearMap.toSpanSingleton R R a.unop ∘ₗ g.toFun
    have hz' : op (k * a.unop) = z := ha
    have hF₀ : F x₀ = k * a.unop := by
      change g x₀ * a.unop = _
      rw [hx₀]
    apply extends_of_simple_right hfpf F J hJ ?_ x₀ ?_ ?_ ?_
    · intro w hw
      obtain ⟨d, hd⟩ := hJc hw
      change op (k * d.unop) = w at hd
      rw [← hd, unop_op]
      exact hL (rightClosed_socle k hkL d.unop)
    · rw [hF₀, hz']
      exact hz
    · intro h
      rw [hF₀] at h
      exact hz0 (by rw [← hz', h, op_zero])
    · intro x
      obtain ⟨r, hr⟩ := hcyc x
      apply Submodule.mem_span_singleton.mpr
      refine ⟨r, ?_⟩
      change r * F x₀ = g x * a.unop
      rw [hF₀, hr, mul_assoc]
  have hcle : LinearMap.range c ≤ Submodule.map c E := by
    let V := LinearMap.range c
    let : IsSemisimpleModule Rᵐᵒᵖ V := TauCeti.le_socle_iff_isSemisimpleModule.mp hc
    have htop : (⊤ : Submodule Rᵐᵒᵖ V) ≤ Submodule.comap V.subtype (Submodule.map c E) := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top]
      refine sSup_le fun M hM => ?_
      apply Submodule.map_le_iff_le_comap.mp
      let : IsSimpleModule Rᵐᵒᵖ M := hM
      have he := M.equivMapOfInjective V.subtype V.subtype_injective
      exact hatom _ (isSimpleModule_iff_isAtom.mp (he.isSimpleModule_iff.mp hM)) (Submodule.map_subtype_le _ _)
    exact fun x hx => htop (show (⟨x, hx⟩ : V) ∈ (⊤ : Submodule Rᵐᵒᵖ V) from trivial)
  obtain ⟨a, haE, hak⟩ := Submodule.mem_map.mp (hcle (LinearMap.mem_range_self c 1))
  obtain ⟨b, hb⟩ := (show ∃ b : R, ∀ x : g.domain, g x * a.unop = (x : R) * b from haE)
  have hka : k * a.unop = k := by simpa [c, LinearMap.toSpanSingleton_apply, smul_eq_mul] using congrArg unop hak
  refine ⟨LinearMap.toSpanSingleton R R b, fun x hx => ?_⟩
  let y : g.domain := ⟨x, hT hx⟩
  obtain ⟨r, hr⟩ := hcyc y
  have hy : g y * a.unop = g y := by rw [hr, mul_assoc, hka]
  exact (hb y).symm.trans (hy.trans (hg ⟨x, hx⟩))

@[dart_ring_theorem]
theorem T_101704 {R : Type u} [Ring R] :
    P_79.left R ∧ P_101.right R → P_107.left R := fun ⟨hfpf, hess⟩ =>
  P_107_left_of_leftSocle_le_right hfpf (leftSocle_le_right hfpf hess)

/-- The opposite-ring form. -/
theorem T_101704_mirror : P_79.right R ∧ P_101.left R → P_107.right R := by
  rintro ⟨hfpf, hess⟩
  exact T_101704 (R := Rᵐᵒᵖ) ⟨hfpf, (RingProperty.left_iff_right_op R).mp hess⟩

end DartLean
