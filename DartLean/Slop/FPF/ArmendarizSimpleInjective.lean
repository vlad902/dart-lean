module

public import DartLean.Slop.RingTheorems.T_101594
public import DartLean.Slop.CSContinuous.CSRegularClosureChain
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Annihilators.ArmendarizAbelian

@[expose] public section

/-! # Simple right images over Armendariz left FPF rings

The trace of a quotient by one relation supplies a common multiple with a
coefficient outside the annihilator of the simple image. A CS summand containing
the image essentially eliminates torsion in that summand.
-/

namespace DartLean.ArmendarizFPF

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem graph (ha : P_155 R) (hf : P_79.left R) (I : Ideal R)
    (hI : I ≠ ⊤) (x y : R) :
    ∃ p q : R, x * p = y * q ∧ (p ∉ I ∨ q ∉ I) := by
  by_contra! h
  let L : Submodule R (R × R) := Submodule.span R {(x, -y)}
  let : FaithfulSMul R ((R × R) ⧸ L) := faithful_relation ha x (-y)
  apply hI ((Ideal.eq_top_iff_one _).mpr (FPFKasch.one_mem_of_trace hf (N := (R × R) ⧸ L) I ?_))
  intro f z
  obtain ⟨⟨a, b⟩, rfl⟩ := L.mkQ_surjective z
  let g := f.comp L.mkQ
  let p := g (1, 0)
  let q := g (0, 1)
  have hg (a b : R) : g (a, b) = a * p + b * q := by
    have hab : (a, b) = a • (1, 0) + b • (0, 1) := by
      simp [Prod.smul_mk, smul_eq_mul]
    conv_lhs => rw [hab, map_add, map_smul, map_smul]
    rfl
  have hpq : x * p = y * q := by
    have hz : g (x, -y) = 0 := by
      change f (L.mkQ (x, -y)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr
        (Submodule.subset_span (by simp)), map_zero]
    rw [hg, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz
  change g (a, b) ∈ I
  rw [hg]
  obtain ⟨hp, hq⟩ := h p q hpq
  exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hq)

private theorem right_generate {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {z : R}
    (hz : op z ∈ S) (hz0 : z ≠ 0) {w : R} (hw : op w ∈ S) :
    ∃ c : R, z * c = w := by
  rw [← CSRegSocle.span_eq_of_isAtom hS hz (by simpa using hz0)] at hw
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c.unop, congrArg unop hc⟩

private theorem eq_zero_mul_of_simple (ha : P_155 R) {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S)
    {v w d : R} (hv : op v ∈ S) (hw : op w ∈ S) (hv0 : v ≠ 0) (hvd : v * d = 0) :
    w * d = 0 := by
  by_contra hwd
  have hwdS : op (w * d) ∈ S := S.mul_mem_left (op d) hw
  obtain ⟨c, hc⟩ := right_generate hS hwdS hwd hv
  have hV : IsSimpleModule Rᵐᵒᵖ S := isSimpleModule_iff_isAtom.mpr hS
  have hmax (z : R) (hz : op z ∈ S) (hz0 : z ≠ 0) :
      Ideal.IsMaximal (LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ S ⟨op z, hz⟩)) :=
    IsSimpleModule.ker_toSpanSingleton_isMaximal _ (fun h => hz0 (by simpa using congrArg Subtype.val h))
  let V : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ S ⟨op v, hv⟩)
  let W : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ S ⟨op w, hw⟩)
  have hVmax : V.IsMaximal := hmax v hv hv0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hwd
  have hWmax : W.IsMaximal := hmax w hw hw0
  have hdV : op d ∈ V := by
    change (⟨op (v * d), _⟩ : S) = 0
    exact Subtype.ext (by simp [hvd])
  have hdW : op d ∉ W := by
    intro hd
    exact hwd (by simpa using congrArg (fun z : S => z.val.unop) hd)
  have hWV : ¬ W ≤ V := by
    intro hle
    have heq : W = V := hWmax.eq_of_le hVmax.ne_top hle
    exact hdW (heq ▸ hdV)
  obtain ⟨b, hbW, hbV⟩ := not_le_iff_exists_mem_notMem.mp hWV
  have hwb : w * b.unop = 0 := by
    simpa using congrArg (fun z : S => z.val.unop) hbW
  have hvb : v * b.unop ≠ 0 := by
    intro h
    apply hbV
    change (⟨op (v * b.unop), _⟩ : S) = 0
    exact Subtype.ext (by simp [h])
  obtain ⟨a, hac⟩ := right_generate hS (S.mul_mem_left b hv) hvb hv
  have hab : v * (b.unop * a) = v := by rwa [← mul_assoc]
  have hwbc : w * (b.unop * a) = 0 := by rw [← mul_assoc, hwb, zero_mul]
  exact P155.not_P_155_of_linearWitness v w (d * c) (-(b.unop * a))
    (by rw [← mul_assoc, hvd, zero_mul])
    (by rw [mul_neg, hab, ← mul_assoc, hc, neg_add_cancel])
    (by rw [mul_neg, hwbc, neg_zero])
    (by rw [mul_neg, hab]; exact neg_ne_zero.mpr hv0) ha

private def rightAnn (S : Ideal Rᵐᵒᵖ) : Ideal R where
  carrier := {d | ∀ z ∈ S, z.unop * d = 0}
  zero_mem' := fun _ _ => mul_zero _
  add_mem' hx hy := fun z hz => by rw [mul_add, hx z hz, hy z hz, add_zero]
  smul_mem' r _ hd := fun z hz => by
    change z.unop * (r * _) = 0
    rw [← mul_assoc]
    exact hd (op r * z) (S.mul_mem_left _ hz)

private theorem mem_rightAnn_iff (ha : P_155 R) {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S)
    {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0) (d : R) :
    d ∈ rightAnn S ↔ s * d = 0 := by
  refine ⟨fun h => h _ hs, fun h z hz => ?_⟩
  exact eq_zero_mul_of_simple ha hS hs hz hs0 h

private theorem rightAnn_ne_top {S : Ideal Rᵐᵒᵖ} {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0) :
    rightAnn S ≠ ⊤ := fun h =>
  hs0 (by simpa using ((Ideal.eq_top_iff_one _).mp h) _ hs)

private theorem mul_mem_of_simple (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {s : R} (hs : op s ∈ S) (a : R) :
    op (a * s) ∈ S := by
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases hy0 : a * s = 0
  · simp [hy0]
  obtain ⟨p, q, hpq, houtside⟩ := graph ha hf (rightAnn S) (rightAnn_ne_top hs hs0) s (a * s)
  have hyq : q ∉ rightAnn S := by
    intro hq
    have hz : s * q = 0 := hq _ hs
    have hsp : s * p = 0 := by rw [hpq, mul_assoc, hz, mul_zero]
    exact houtside.elim (fun hp => hp ((mem_rightAnn_iff ha hS hs hs0 p).mpr hsp)) (fun h => h hq)
  have hsq : s * q ≠ 0 := fun h => hyq ((mem_rightAnn_iff ha hS hs hs0 q).mpr h)
  obtain ⟨c, hc⟩ := right_generate hS (S.mul_mem_left (op q) hs) hsq hs
  change s * q * c = s at hc
  have hsc : (a * s) * q * c = a * s := by rw [mul_assoc a s q, mul_assoc, hc]
  rw [← hsc, ← hpq]
  exact S.mul_mem_left (op c) (S.mul_mem_left (op p) hs)

private def leftImage (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) : Ideal R where
  carrier := {x | op x ∈ S}
  zero_mem' := S.zero_mem
  add_mem' hx hy := S.add_mem hx hy
  smul_mem' r _ hx := mul_mem_of_simple ha hf hS hx r

private theorem leftImage_atom (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) : IsAtom (leftImage ha hf hS) := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
  have hSne : leftImage ha hf hS ≠ ⊥ := by
    intro h
    have hm : s.unop ∈ leftImage ha hf hS := by exact (op_unop s) ▸ hs
    rw [h, Submodule.mem_bot] at hm
    exact hs0 (by simpa using congrArg op hm)
  refine ⟨hSne, fun H hH => ?_⟩
  by_contra hH0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH0
  have hcore (r : R) (hr : ∀ t, r * t ∈ H) : r = 0 := by
    by_contra hr0
    have hrH : r ∈ H := by simpa using hr 1
    have hrS : op r ∈ S := hH.le hrH
    apply hH.ne
    refine le_antisymm hH.le fun w hw => ?_
    obtain ⟨c, rfl⟩ := right_generate hS hrS hr0 hw
    exact hr c
  obtain ⟨n, x, p, y, q, hp, hq, hone⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hf H H (fun r hr _ => hcore r hr)
  apply (rightAnn_ne_top (hH.le hv) hv0)
  rw [Ideal.eq_top_iff_one, ← hone]
  exact (rightAnn S).sum_mem fun i _ =>
    (rightAnn S).add_mem ((rightAnn S).mul_mem_left _
      ((mem_rightAnn_iff ha hS (hH.le hv) hv0 _).mpr (hp i v hv)))
      ((rightAnn S).mul_mem_left _
        ((mem_rightAnn_iff ha hS (hH.le hv) hv0 _).mpr (hq i v hv)))

private theorem common_denominator (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0)
    {d x : R} (hd : d ∉ rightAnn S) :
    ∃ p q : R, x * p = d * q ∧ p ∉ rightAnn S := by
  obtain ⟨p, q, hpq, hout⟩ := graph ha hf (rightAnn S) (rightAnn_ne_top hs hs0) x d
  refine ⟨p, q, hpq, fun hp => ?_⟩
  have hsd0 : s * d ≠ 0 := fun h => hd ((mem_rightAnn_iff ha hS hs hs0 d).mpr h)
  have hsq : (s * d) * q = 0 := by
    rw [mul_assoc, ← hpq, ← mul_assoc]
    exact hp _ (S.mul_mem_left (op x) hs)
  exact hout.elim (fun h => h hp) (fun hq => hq
    ((mem_rightAnn_iff ha hS (S.mul_mem_left (op d) hs) hsd0 q).mpr hsq))

private theorem mul_not_mem_rightAnn {S : Ideal Rᵐᵒᵖ} {d e : R}
    (ha : P_155 R) (hS : IsAtom S) {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0)
    (hd : d ∉ rightAnn S) (he : e ∉ rightAnn S) : d * e ∉ rightAnn S := by
  intro hde
  have hsd : s * d ≠ 0 := fun h => hd ((mem_rightAnn_iff ha hS hs hs0 d).mpr h)
  exact he ((mem_rightAnn_iff ha hS (S.mul_mem_left (op d) hs) hsd e).mpr
    (by rw [mul_assoc]; exact hde _ hs))

private def torsionLeft (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0) : Ideal R where
  carrier := {x | ∃ d ∉ rightAnn S, x * d = 0}
  zero_mem' := ⟨1, fun h => hs0 (by simpa using h _ hs), zero_mul _⟩
  add_mem' := by
    rintro a b ⟨d, hd, had⟩ ⟨e, he, hbe⟩
    obtain ⟨p, q, hpq, hp⟩ := common_denominator ha hf hS hs hs0 hd (x := e)
    refine ⟨e * p, mul_not_mem_rightAnn ha hS hs hs0 he hp, ?_⟩
    rw [add_mul, hpq, ← mul_assoc, had, zero_mul, zero_add, ← hpq, ← mul_assoc, hbe, zero_mul]
  smul_mem' := by
    rintro r a ⟨d, hd, had⟩
    exact ⟨d, hd, by change (r * a) * d = 0; rw [mul_assoc, had, mul_zero]⟩

private def torsionRight (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0) : Ideal Rᵐᵒᵖ where
  carrier := {x | ∃ d ∉ rightAnn S, x.unop * d = 0}
  zero_mem' := (torsionLeft ha hf hS hs hs0).zero_mem
  add_mem' := (torsionLeft ha hf hS hs hs0).add_mem
  smul_mem' := by
    rintro r a ⟨d, hd, had⟩
    obtain ⟨p, q, hpq, hp⟩ := common_denominator ha hf hS hs hs0 hd (x := r.unop)
    refine ⟨p, hp, ?_⟩
    change (a.unop * r.unop) * p = 0
    rw [mul_assoc, hpq, ← mul_assoc, had, zero_mul]

private theorem leftSpan_contains_of_not_torsion (ha : P_155 R) (hf : P_79.left R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {s x : R} (hs : op s ∈ S) (hs0 : s ≠ 0)
    (hx : ∀ d ∉ rightAnn S, x * d ≠ 0) : s ∈ Ideal.span {x} := by
  let L : Ideal R := Ideal.span {x}
  let A := leftImage ha hf hS
  have hA := leftImage_atom ha hf hS
  by_contra hn
  have hdis : Disjoint L A := by
    rw [disjoint_iff]
    refine (hA.le_iff.mp (show L ⊓ A ≤ A from inf_le_right)).resolve_right fun h => ?_
    have hle : L ⊓ A ≤ L := inf_le_left
    rw [h] at hle
    exact hn (hle hs)
  have hfaith (r : R) (hL : ∀ t, r * t ∈ L) (hA : ∀ t, r * t ∈ A) : r = 0 := by
    simpa using hdis.le_bot ⟨hL 1, hA 1⟩
  obtain ⟨n, a, p, b, q, hp, hq, hone⟩ := FPFRegular.exists_sum_eq_one_of_faithful hf L A hfaith
  apply (rightAnn_ne_top hs hs0)
  rw [Ideal.eq_top_iff_one, ← hone]
  exact (rightAnn S).sum_mem fun i _ =>
    (rightAnn S).add_mem ((rightAnn S).mul_mem_left _ (by
      by_contra hpi
      exact hx (p i) hpi (hp i x (Ideal.subset_span (by simp)))))
      ((rightAnn S).mul_mem_left _ ((mem_rightAnn_iff ha hS hs hs0 _).mpr (hq i s hs)))

private theorem cs_summand {B : Type*} [Ring B] (hcs : P_110.left B) {A T : Ideal B}
    (hA : A ≠ ⊥) (hd : Disjoint A T) :
    ∃ e : B, IsIdempotentElem e ∧ (∀ z ∈ A, z * e = z) ∧
      ∀ z ∈ T, z * e = z → z = 0 := by
  obtain ⟨D, ⟨D', hDD'⟩, hAD, hess⟩ := hcs A hA
  obtain ⟨e, he, rfl, _⟩ := exists_isIdempotentElem_of_isCompl hDD'
  refine ⟨e, he, fun z hz => (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hAD hz), ?_⟩
  have hzero : T ⊓ Ideal.span {e} = ⊥ := by
    by_contra hn
    have hne := hess _ inf_le_right hn
    apply hne
    exact disjoint_iff.mp (hd.mono_right inf_le_left)
  intro z hz hze
  have hmem : z ∈ T ⊓ Ideal.span {e} :=
    ⟨hz, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hze⟩
  rwa [hzero, Submodule.mem_bot] at hmem

private theorem simple_summand (ha : P_155 R) (hf : P_79.left R)
    (hcs : P_110.left R ∨ P_110.right R)
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) {s : R} (hs : op s ∈ S) (hs0 : s ≠ 0) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ z : R, op z ∈ S → z * e = z) ∧
      ∀ z : R, z * e = z → ∀ d ∉ rightAnn S, z * d = 0 → z = 0 := by
  rcases hcs with hl | hr
  · have hA := leftImage_atom ha hf hS
    have hd : Disjoint (leftImage ha hf hS) (torsionLeft ha hf hS hs hs0) := by
      rw [disjoint_iff_inf_le]
      rintro z ⟨hz, d, hd, hzd⟩
      change z = 0
      by_contra hz0
      exact hd ((mem_rightAnn_iff ha hS hz hz0 d).mpr hzd)
    obtain ⟨e, he, heA, heT⟩ := cs_summand hl hA.ne_bot hd
    exact ⟨e, he, heA, fun z hze d hd hz => heT z ⟨d, hd, hz⟩ hze⟩
  · have hd : Disjoint S (torsionRight ha hf hS hs hs0) := by
      rw [disjoint_iff_inf_le]
      rintro z ⟨hz, d, hd, hzd⟩
      change z = 0
      by_contra hz0
      exact hd ((mem_rightAnn_iff ha hS (by simpa using hz)
        (fun h => hz0 (by simpa using congrArg op h)) d).mpr hzd)
    obtain ⟨e, he, heA, heT⟩ := cs_summand hr hS.ne_bot hd
    have he' : IsIdempotentElem e.unop := congrArg unop he
    have hec := P155.commute_of_P_155 ha he'
    refine ⟨e.unop, he', fun z hz => (hec z).symm.trans (congrArg unop (heA (op z) hz)),
      fun z hze d hd hz => ?_⟩
    have hz' : op z * e = op z := unop_injective ((hec z).trans hze)
    exact congrArg unop (heT (op z) ⟨d, hd, hz⟩ hz')

/-- Either CS hypothesis makes every simple right image extend over the regular module. -/
theorem right_simple_injective (ha : P_155 R) (hf : P_79.left R)
    (hcs : P_110.left R ∨ P_110.right R) : P_107.right R := by
  intro U f hfS
  let S : Ideal Rᵐᵒᵖ := LinearMap.range f
  have hS : IsAtom S := isSimpleModule_iff_isAtom.mp hfS
  obtain ⟨s', ⟨x, hxs'⟩, hs0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
  let s := s'.unop
  have hs : op s ∈ S := ⟨x, by simpa [s] using hxs'⟩
  have hs0 : s ≠ 0 := fun h => hs0' (by simpa [s] using congrArg op h)
  obtain ⟨e, he, hfix, hfree⟩ := simple_summand ha hf hcs hS hs hs0
  have hec := P155.commute_of_P_155 ha he
  have hsmul (r : R) (z : U) : (f (op r • z)).unop = (f z).unop * r := by
    rw [map_smul]
    rfl
  let x₀ : U := op e • x
  have hx₀ : (f x₀).unop = s := by
    rw [hsmul, hxs', hfix s hs]
  have hx_not_torsion : ∀ d ∉ rightAnn S, x₀.val.unop * d ≠ 0 := by
    intro d hd hxd
    apply hd ((mem_rightAnn_iff ha hS hs hs0 d).mpr ?_)
    rw [← hx₀, ← hsmul]
    have hz : op d • x₀ = 0 := Subtype.ext (unop_injective hxd)
    rw [hz, map_zero, unop_zero]
  obtain ⟨a, haeq⟩ := Submodule.mem_span_singleton.mp
    (leftSpan_contains_of_not_torsion ha hf hS hs hs0 hx_not_torsion)
  change a * x₀.val.unop = s at haeq
  have hfixed (z : U) : (op e • z).val.unop * e = (op e • z).val.unop := by
    change z.val.unop * e * e = z.val.unop * e
    rw [mul_assoc, he]
  have hfactor (z : U) : (f (op e • z)).unop = a * (op e • z).val.unop := by
    let z₀ : U := op e • z
    have hzS : f z₀ ∈ S := ⟨z₀, rfl⟩
    obtain ⟨p, q, hpq, hpqout⟩ :=
      graph ha hf (rightAnn S) (rightAnn_ne_top hs hs0) x₀.val.unop z₀.val.unop
    have hqf : s * p = (f z₀).unop * q := by
      rw [← hx₀, ← hsmul, ← hsmul]
      congr 2
      exact Subtype.ext (unop_injective hpq)
    have hq : q ∉ rightAnn S := by
      intro hq
      have hp := (mem_rightAnn_iff ha hS hs hs0 p).mpr (hqf.trans (hq _ hzS))
      exact hpqout.elim (fun h => h hp) (fun h => h hq)
    change (f z₀).unop = a * z₀.val.unop
    apply sub_eq_zero.mp
    refine hfree _ ?_ q hq ?_
    · rw [sub_mul, mul_assoc, hfixed z, hfix _ (op_unop (f z₀) ▸ hzS)]
    · rw [sub_mul, mul_assoc, ← hpq, ← mul_assoc, haeq, hqf, sub_self]
  refine ⟨LinearMap.mulRight Rᵐᵒᵖ (op (a * e)), fun z hz => ?_⟩
  apply unop_injective
  let w : U := ⟨z, hz⟩
  change a * e * z.unop = (f w).unop
  rw [mul_assoc, hec]
  change a * (op e • w).val.unop = (f w).unop
  rw [← hfactor w, hsmul]
  exact hfix _ (op_unop (f w) ▸ (show f w ∈ S from ⟨w, rfl⟩))

/-- Over an Armendariz left FPF ring, right annihilator containment
forces an element to belong to the simple left ideal generated by a
generator of a minimal right ideal. -/
theorem right_mininjective (ha : P_155 R) (hf : P_79.left R) : P_179.right R := by
  change P_179.left Rᵐᵒᵖ
  rw [P_179_left_iff_elementwise]
  intro s hS y hy
  let S : Ideal Rᵐᵒᵖ := Ideal.span {s}
  have hs : s ∈ S := Ideal.mem_span_singleton_self _
  have hs' : op s.unop ∈ S := by simpa only [op_unop] using hs
  have hs0 : s.unop ≠ 0 := by
    intro h
    exact hS.ne_bot (Ideal.span_singleton_eq_bot.mpr (unop_injective (by simpa using h)))
  have hkill (d : R) (hd : s.unop * d = 0) : y.unop * d = 0 :=
    congrArg unop (hy (op d) (unop_injective (by simpa using hd)))
  obtain ⟨p, q, hpq, hout⟩ :=
    graph ha hf (rightAnn S) (rightAnn_ne_top hs' hs0) s.unop y.unop
  have hq : q ∉ rightAnn S := by
    intro hq
    have hsq := hq s hs
    have hsp : s.unop * p = 0 := hpq.trans (hkill q hsq)
    exact hout.elim (fun h => h ((mem_rightAnn_iff ha hS hs' hs0 p).mpr hsp))
      (fun h => h hq)
  have hsq : s.unop * q ≠ 0 := fun h => hq ((mem_rightAnn_iff ha hS hs' hs0 q).mpr h)
  have hsqmem : op (s.unop * q) ∈ S := S.mul_mem_left (op q) hs
  obtain ⟨c, hc⟩ := right_generate hS hsqmem hsq hs'
  have hyqc : y.unop * q * c = y.unop := by
    have h := hkill (q * c - 1) (by rw [mul_sub, ← mul_assoc, hc, mul_one, sub_self])
    simpa only [mul_sub, ← mul_assoc, mul_one, sub_eq_zero] using h
  have hyS : y.unop ∈ leftImage ha hf hS := by
    change op y.unop ∈ S
    rw [← hyqc, ← hpq]
    exact S.mul_mem_left (op c) (S.mul_mem_left (op p) hs)
  have hspan := CSRegSocle.span_eq_of_isAtom (leftImage_atom ha hf hS)
    (show s.unop ∈ leftImage ha hf hS from hs') hs0
  rw [← hspan] at hyS
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hyS
  exact ⟨op a, unop_injective (by simpa using ha.symm)⟩

end DartLean.ArmendarizFPF
