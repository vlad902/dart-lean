module

public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.PI.PIChainDomainUniserialEnd
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

/-! # Annihilator layers in a stalk

The annihilator layers of a two-sided ideal, viewed as modules over the quotient, and the
comparison of such a layer with left principal ideals in a local stalk.
-/

namespace DartLean.PIDistribSI

/-! ## Annihilator layers over a quotient -/

section AnnihilatorLayers

open MulOpposite

variable {R : Type*} [Ring R]

theorem compare_right (h : P_76.right R) (a b : R) :
    (∃ q, a = b * q) ∨ ∃ q, b = a * q := by
  rcases h (Ideal.span {op a}) (Ideal.span {op b}) with hab | hba
  · left
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hab (Ideal.mem_span_singleton_self _))
    exact ⟨q.unop, (congrArg unop hq).symm⟩
  · right
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (hba (Ideal.mem_span_singleton_self _))
    exact ⟨q.unop, (congrArg unop hq).symm⟩

/-- The left annihilator of an ideal, viewed as a right module. -/
def leftAnnIdeal (N : TwoSidedIdeal R) : Ideal Rᵐᵒᵖ where
  carrier := {x | ∀ n ∈ N, x.unop * n = 0}
  add_mem' {x y} hx hy := fun n hn => by rw [unop_add, add_mul, hx n hn, hy n hn, zero_add]
  zero_mem' := fun n _ => zero_mul n
  smul_mem' r x hx := fun n hn => by
    change x.unop * r.unop * n = 0
    rw [mul_assoc, hx _ ((N).mul_mem_left _ _ hn)]

section Quotient

variable (N : TwoSidedIdeal R)

private theorem leftAnn_torsion : Module.IsTorsionBySet Rᵐᵒᵖ
    (leftAnnIdeal N) (N).op.asIdeal := by
  intro x r
  apply Subtype.ext
  apply unop_injective
  change x.val.unop * r.val.unop = 0
  exact x.property _ (by simpa using r.property)

private abbrev A := Rᵐᵒᵖ ⧸ (N).op.asIdeal
private abbrev D := (A N)ᵐᵒᵖ
private abbrev K := leftAnnIdeal N

private abbrev π : R →+* D N :=
  (RingHom.op (Ideal.Quotient.mk (N).op.asIdeal)).comp (RingEquiv.opOp R).toRingHom

private theorem π_surjective : Function.Surjective (π N) := by
  intro q
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q.unop
  exact ⟨r.unop, unop_injective hr⟩

private theorem π_eq_zero {x : R} : π N x = 0 ↔ x ∈ N := by
  change op (Ideal.Quotient.mk (N).op.asIdeal (op x)) = 0 ↔ _
  rw [← op_zero, op_inj, Ideal.Quotient.eq_zero_iff_mem]
  simp

private noncomputable instance : Module (A N) (K N) := (leftAnn_torsion N).module

private noncomputable instance : Module (D N)ᵐᵒᵖ (K N) :=
  Module.compHom (K N) (RingEquiv.opOp (A N)).symm.toRingHom

private theorem op_π_smul (r : R) (x : K N) :
    (op (π N r) • x : K N).val.unop = x.val.unop * r := by
  change (((Ideal.Quotient.mk (N).op.asIdeal (op r)) • x : K N).val).unop = _
  rw [Module.IsTorsionBySet.mk_smul (leftAnn_torsion N)]
  rfl

end Quotient

section Layer

variable (N : TwoSidedIdeal R)

private def leftMul (n : R) : Module.End (D N)ᵐᵒᵖ (K N) where
  toFun x := ⟨op (n * x.val.unop), fun a ha => by
    change (n * x.val.unop) * a = 0
    rw [mul_assoc, x.property _ ha, mul_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    apply unop_injective
    exact mul_add n x.val.unop y.val.unop
  map_smul' a x := by
    obtain ⟨r, hr⟩ := π_surjective N a.unop
    have hr' : op (π N r) = a := op_injective (by rw [hr]; rfl)
    rw [← hr']
    apply Subtype.ext
    apply unop_injective
    change n * ((op (π N r) • x : K N).val.unop) =
      (op (π N r) • (⟨op (n * x.val.unop), _⟩ : K N) : K N).val.unop
    rw [op_π_smul N, op_π_smul N]
    exact (mul_assoc _ _ _).symm

private theorem leftMul_apply (n : R) (x : K N) :
    ((leftMul N n x).val.unop) = n * x.val.unop := rfl

private theorem leftMul_isNilpotent {n : R} (hn : IsNilpotent n) : IsNilpotent (leftMul N n) := by
  obtain ⟨k, hk⟩ := hn
  refine ⟨k, LinearMap.ext (fun x => ?_)⟩
  have hp (m : ℕ) : ((leftMul N n ^ m) x).val.unop = n ^ m * x.val.unop := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, leftMul_apply N, ih, pow_succ' n, mul_assoc]
  apply Subtype.ext
  apply unop_injective
  rw [hp, hk, zero_mul]
  rfl

/-- A nilpotent element acts trivially on the left of the faithful right
annihilator layer of a completely prime ideal in a PI right chain ring. -/
theorem nilpotent_mul_leftAnnIdeal (hc : P_76.right R) (hpi : P_51 R) (hprime : N.asIdeal.IsPrime)
    (hfaith : ∀ a : R, (∀ x : leftAnnIdeal N, x.val.unop * a = 0) → a ∈ N)
    {j : R} (hjJ : j ∈ Ring.jacobson R) (hjN : j ∉ N)
    {n : R} (hn : IsNilpotent n) (x : leftAnnIdeal N) : n * x.val.unop = 0 := by
  have hp : N.op.asIdeal.IsPrime := by
    apply Ideal.isPrime_iff.mpr
    refine ⟨(asIdeal_ne_top_iff _).mpr ((op_ne_top_iff _).mpr
      ((asIdeal_ne_top_iff _).mp hprime.ne_top)), fun {a b} hab => ?_⟩
    have hmem : b.unop * a.unop ∈ N := by simpa using hab
    rcases hprime.mem_or_mem (show b.unop * a.unop ∈ N.asIdeal from hmem) with ha | hb
    · exact Or.inr (by simpa using ha)
    · exact Or.inl (by simpa using hb)
  have : IsDomain (A N) := Ideal.Quotient.isDomain _
  have : FaithfulSMul (D N)ᵐᵒᵖ (K N) := ⟨fun {a b} hab => by
    obtain ⟨u, hu⟩ := π_surjective N a.unop
    obtain ⟨v, hv⟩ := π_surjective N b.unop
    have hu' : op (π N u) = a := by rw [hu, op_unop]
    have hv' : op (π N v) = b := by rw [hv, op_unop]
    have hz : u - v ∈ N := hfaith _ fun y => by
      have hy := congrArg (fun z : K N => z.val.unop) (hab y)
      rw [← hu', ← hv', op_π_smul N, op_π_smul N] at hy
      rw [mul_sub, hy, sub_self]
    apply unop_injective
    rw [← hu, ← hv, ← sub_eq_zero, ← map_sub, π_eq_zero N]
    exact hz⟩
  have hD (a b : D N) : (∃ q, a = b * q) ∨ ∃ q, b = a * q := by
    obtain ⟨u, rfl⟩ := π_surjective N a
    obtain ⟨v, rfl⟩ := π_surjective N b
    exact (compare_right hc u v).imp (fun ⟨w, hw⟩ => ⟨π N w, by rw [← map_mul, hw]⟩)
      (fun ⟨w, hw⟩ => ⟨π N w, by rw [← map_mul, hw]⟩)
  have hK (a b : K N) :
      (∃ q : D N, a = op q • b) ∨ ∃ q : D N, b = op q • a := by
    exact (compare_right hc a.val.unop b.val.unop).imp
      (fun ⟨w, hw⟩ => ⟨π N w, Subtype.ext (unop_injective (by rw [op_π_smul N, hw]))⟩)
      (fun ⟨w, hw⟩ => ⟨π N w, Subtype.ext (unop_injective (by rw [op_π_smul N, hw]))⟩)
  have hpiD : P_51 (D N) := P51.P_51_of_surjective (π N) (π_surjective N) hpi
  have hjD : π N j ∈ Ring.jacobson (D N) := by
    rw [mem_jacobson_iff_isUnit] at hjJ ⊢
    intro a b
    obtain ⟨a, rfl⟩ := π_surjective N a
    obtain ⟨b, rfl⟩ := π_surjective N b
    simpa only [map_add, map_one, map_mul] using (hjJ a b).map (π N)
  have ht := eq_zero_of_isNilpotent_end_of_pi hD hK hpiD
    (fun hz => hjN ((π_eq_zero N).mp hz)) hjD (leftMul_isNilpotent N hn)
  have hz := congrArg (fun f : Module.End (D N)ᵐᵒᵖ (K N) => (f x).val.unop) ht
  exact hz

end Layer

/-- The right annihilator of a two-sided ideal, viewed as a left module. -/
def rightAnnIdeal (N : TwoSidedIdeal R) : Ideal R where
  carrier := {x | ∀ n ∈ N, n * x = 0}
  add_mem' {x y} hx hy := fun n hn => by rw [mul_add, hx n hn, hy n hn, zero_add]
  zero_mem' := fun n _ => mul_zero n
  smul_mem' r x hx := fun n hn => by
    change n * (r * x) = 0
    rw [← mul_assoc, hx _ (N.mul_mem_right _ _ hn)]

section Quotient

variable (N : TwoSidedIdeal R)

theorem rightAnn_torsion : Module.IsTorsionBySet R (rightAnnIdeal N) N.asIdeal :=
  fun x n => Subtype.ext (x.property _ (TwoSidedIdeal.mem_asIdeal.mp n.property))

abbrev AnnQuotient := R ⧸ N.asIdeal

abbrev annMk : R →+* AnnQuotient N := Ideal.Quotient.mk _

noncomputable instance : Module (AnnQuotient N) (rightAnnIdeal N) := (rightAnn_torsion N).module

theorem annMk_smul (x : R) (y : rightAnnIdeal N) :
    ((annMk N x • y : rightAnnIdeal N) : R) = x * y := by
  rw [Module.IsTorsionBySet.mk_smul (rightAnn_torsion N)]
  rfl

theorem annMk_eq_zero {x : R} : annMk N x = 0 ↔ x ∈ N :=
  Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal

end Quotient

end AnnihilatorLayers

/-! ## Comparison of the annihilator layer and left principal ideals in a stalk -/

section StalkComparison

open MulOpposite

variable {S : Type*} [Ring S]

/-- Every compatible pair of values on two left generators extends by a single
right multiplier. -/
def ExtendsPair (S : Type*) [Ring S] : Prop :=
  ∀ x y u v : S, (∀ a b : S, a * x + b * y = 0 → a * u + b * v = 0) →
    ∃ z, x * z = u ∧ y * z = v

theorem uniform_of_extendsPair [IsLocalRing S] (hext : ExtendsPair S)
    {x y : S} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ a b : S, a * x = b * y ∧ a * x ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨z, hxz, hyz⟩ := hext x y x 0 fun a b hab => by
    rw [mul_zero, add_zero]
    exact hn a (-b) (by rw [neg_mul, ← eq_neg_of_add_eq_zero_left hab])
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self z with hu | hu
  · exact hy (hu.mul_left_eq_zero.mp hyz)
  · exact hx (hu.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, hxz, sub_self]))

private theorem colon_faithful_pair (hext : ExtendsPair S) {u v w : S}
    (huv : ∀ x, u * x = 0 → v * x = 0)
    (hw : ∀ b : S, (∃ c, b * v = c * u) → b * w = 0) : w = 0 := by
  obtain ⟨z, hzv, hzu⟩ := hext v u w 0 fun a b hab => by
    rw [mul_zero, add_zero]
    exact hw a ⟨-b, by rw [neg_mul, ← eq_neg_of_add_eq_zero_left hab]⟩
  exact hzv.symm.trans (huv z hzu)

theorem compare_rightAnnIdeal_of_divisible [IsLocalRing S] (N : TwoSidedIdeal S)
    (hleft : P_76.left (AnnQuotient N)) (hright : P_76.right S)
    (hext : ExtendsPair S)
    (hdiv : ∀ a : S, a ∉ N → ∀ w : rightAnnIdeal N, ∃ z : rightAnnIdeal N, a * z.val = w.val)
    (x y : rightAnnIdeal N) : (∃ a : S, x.val = a * y.val) ∨ ∃ a : S, y.val = a * x.val := by
  classical
  have cmp (a b : S) : (∃ t : S, annMk N a = annMk N (t * b)) ∨
      ∃ t : S, annMk N b = annMk N (t * a) := by
    rcases hleft (Ideal.span {annMk N a}) (Ideal.span {annMk N b}) with h | h
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact Or.inl ⟨t, by rw [map_mul, ht]⟩
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact Or.inr ⟨t, by rw [map_mul, ht]⟩
  have scalar_eq {a b : S} (hab : annMk N a = annMk N b) (z : rightAnnIdeal N) :
      a * z.val = b * z.val := by
    rw [← annMk_smul N a z, ← annMk_smul N b z, hab]
  have cyclic (a b : S) (z : rightAnnIdeal N) :
      (∃ c : S, a * z.val = c * (b * z.val)) ∨ ∃ c : S, b * z.val = c * (a * z.val) :=
    (cmp a b).imp
      (fun ⟨c, hc⟩ => ⟨c, (scalar_eq hc z).trans (mul_assoc _ _ _)⟩)
      (fun ⟨c, hc⟩ => ⟨c, (scalar_eq hc z).trans (mul_assoc _ _ _)⟩)
  by_cases htor : ∃ (b : S) (n : rightAnnIdeal N), b ∉ N ∧ n.val ≠ 0 ∧ b * n.val = 0
  · obtain ⟨b, n, hb, hn, hbn⟩ := htor
    by_contra H
    obtain ⟨X, hX⟩ := hdiv b hb x
    obtain ⟨Y, hY⟩ := hdiv b hb y
    have Hx : ¬ ∃ t : S, x.val = t * Y.val := by
      rintro ⟨t, ht⟩
      exact H (by simpa only [← hY, ht] using cyclic t b Y)
    have Hy : ¬ ∃ t : S, y.val = t * X.val := by
      rintro ⟨t, ht⟩
      exact H (by simpa only [← hX, ht] using cyclic b t X)
    have sep (U V : rightAnnIdeal N) (hs : ¬ ∃ t : S, b * V.val = t * U.val) :
        ∃ c : S, U.val * c = 0 ∧ V.val * c = n.val := by
      apply hext U.val V.val 0 n.val
      intro r s hrel
      rw [mul_zero, zero_add]
      rcases cmp s b with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [scalar_eq ht n, mul_assoc, hbn, mul_zero]
      · exfalso
        apply hs
        refine ⟨t * (-r), ?_⟩
        have Heq : s * V.val = (-r) * U.val := by
          rw [neg_mul, eq_neg_of_add_eq_zero_right hrel]
        rw [scalar_eq ht V, mul_assoc, Heq, mul_assoc]
    obtain ⟨f, hfX, hfY⟩ := sep X Y (by rw [hY]; exact Hy)
    obtain ⟨g, hgY, hgX⟩ := sep Y X (by rw [hX]; exact Hx)
    rcases compare_right hright f g with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hn (by rw [← hfY, ht, ← mul_assoc, hgY, zero_mul])
    · exact hn (by rw [← hgX, ht, ← mul_assoc, hfX, zero_mul])
  · have hfree (b : S) (n : rightAnnIdeal N) (hb : b ∉ N) (hn : b * n.val = 0) : n.val = 0 :=
      by_contra fun hn' => htor ⟨b, n, hb, hn', hn⟩
    by_cases hx : x.val = 0
    · exact Or.inl ⟨0, hx.trans (zero_mul _).symm⟩
    by_cases hy : y.val = 0
    · exact Or.inr ⟨0, hy.trans (zero_mul _).symm⟩
    obtain ⟨a, b, hab, hne⟩ := uniform_of_extendsPair hext hx hy
    have ha : a ∉ N := fun h => hne (x.property a h)
    have hb : b ∉ N := fun h => hne (hab.trans (y.property b h))
    rcases compare_right hright a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine Or.inr ⟨c, (sub_eq_zero.mp (hfree b (c • x - y) hb ?_)).symm⟩
      change b * (c * x.val - y.val) = 0
      rw [mul_sub, ← mul_assoc, hab, sub_self]
    · refine Or.inl ⟨c, sub_eq_zero.mp (hfree a (x - c • y) ha ?_)⟩
      change a * (x.val - c * y.val) = 0
      rw [mul_sub, ← mul_assoc, hab, sub_self]

theorem compare_left_of_annihilator_layer [IsLocalRing S] (N : TwoSidedIdeal S)
    [IsDomain (AnnQuotient N)] (hpi : P_51 (AnnQuotient N))
    (hquo : ∀ a b : AnnQuotient N, (∃ c, a = b * c) ∨ ∃ c, b = a * c)
    {j : AnnQuotient N} (hj0 : j ≠ 0) (hjJ : j ∈ Ring.jacobson (AnnQuotient N))
    (hright : P_76.right S) (hext : ExtendsPair S)
    (hNdiv : ∀ a : S, a ∉ N → ∀ n ∈ N, ∃ z ∈ N, n = a * z)
    (hHdiv : ∀ a : S, a ∉ N → ∀ w : rightAnnIdeal N, ∃ z : rightAnnIdeal N, a * z.val = w.val)
    (hcmp : ∀ x y : rightAnnIdeal N, (∃ a : S, x.val = a * y.val) ∨ ∃ a : S, y.val = a * x.val)
    (w : rightAnnIdeal N) (hw : w.val ≠ 0) (u v : S) :
    (∃ b : S, u = b * v) ∨ ∃ b : S, v = b * u := by
  classical
  let H := rightAnnIdeal N
  have hpre (a z : S) (ha : a ∉ N) (haz : a * z ∈ H) : z ∈ H := by
    have hker (y : S) (hy : a * y = 0) : y ∈ H := by
      obtain ⟨t, ht⟩ := hHdiv a ha w
      rcases compare_right hright y t.val with ⟨b, hb⟩ | ⟨b, hb⟩
      · rw [hb]
        intro n hn
        rw [← mul_assoc, t.property n hn, zero_mul]
      · exact (hw (by rw [← ht, hb, ← mul_assoc, hy, zero_mul])).elim
    obtain ⟨t, ht⟩ := hHdiv a ha (⟨a * z, haz⟩ : H)
    have he : z - t.val ∈ H := hker _ (by rw [mul_sub, ht, sub_self])
    exact (sub_add_cancel z t.val) ▸ H.add_mem he t.property
  have absorb (x : S) (hx : x ∉ H) (k : H) : ∃ n ∈ N, k.val = n * x := by
    by_contra hk
    obtain ⟨n, hn, hnx⟩ : ∃ n ∈ N, n * x ≠ 0 := by
      change ¬ (∀ n ∈ N, n * x = 0) at hx
      push Not at hx
      exact hx
    obtain ⟨a, b, hab, hne⟩ := uniform_of_extendsPair hext hnx hw
    have hz0 : (a * n) * x ∈ H := by
      rw [mul_assoc, hab]
      exact H.mul_mem_left _ w.property
    let z : H := ⟨(a * n) * x, hz0⟩
    have hz : z ≠ 0 := by
      intro he
      apply hne
      rw [← mul_assoc]
      exact congrArg Subtype.val he
    have hW (v : H) (hv : ∃ n ∈ N, v.val = n * x) :
        ∃ d : AnnQuotient N, v = d • k := by
      rcases hcmp v k with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨annMk N a, Subtype.ext (ha.trans (annMk_smul N a k).symm)⟩
      · obtain ⟨n, hn, hv⟩ := hv
        rw [hv, ← mul_assoc] at ha
        exact (hk ⟨a * n, N.mul_mem_left _ _ hn, ha⟩).elim
    have hWdiv (c : AnnQuotient N) (hc0 : c ≠ 0) :
        ∃ t : H, (∃ n ∈ N, t.val = n * x) ∧ c • t = z := by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hsN : s ∉ N := fun h => hc0 ((annMk_eq_zero N).mpr h)
      obtain ⟨l, hl, hsl⟩ := hNdiv s hsN (a * n) (N.mul_mem_left a n hn)
      have htx : s * (l * x) ∈ H := by rw [← mul_assoc, ← hsl]; exact z.property
      refine ⟨⟨l * x, hpre s (l * x) hsN htx⟩, ⟨l, hl, rfl⟩, Subtype.ext ?_⟩
      rw [annMk_smul, ← mul_assoc, ← hsl]
    have hfaith (d : AnnQuotient N) (hd : d • k = 0) : d = 0 := by
      by_contra hd0
      obtain ⟨c, hc0, b, hcb⟩ := exists_central_multiple hpi hd0
      have hcomm : Commute d b := by
        change d * b = b * d
        apply mul_left_cancel₀ hd0
        rw [← mul_assoc d b d, ← hcb, Subring.mem_center_iff.mp c.property d]
      have hck : (c : AnnQuotient N) • k = 0 := by
        rw [hcb, hcomm.eq, mul_smul, hd, smul_zero]
      obtain ⟨t, ht, hct⟩ := hWdiv c (fun h => hc0 (Subtype.ext h))
      obtain ⟨s, hs⟩ := hW t ht
      apply hz
      rw [← hct, hs, ← mul_smul, ← Subring.mem_center_iff.mp c.property s, mul_smul, hck, smul_zero]
    obtain ⟨d, hd⟩ := hW z ⟨a * n, N.mul_mem_left a n hn, rfl⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hz (hd.trans (zero_smul _ _))
    obtain ⟨c, hc0, hcut⟩ := exists_central_cutoff hquo hpi hd0 hj0 hjJ
    obtain ⟨r, hrJ, hcr⟩ := hcut 1 1
    simp only [mul_one, one_mul] at hcr
    obtain ⟨t, ht, hct⟩ := hWdiv c (fun h => hc0 (Subtype.ext h))
    obtain ⟨s, hs⟩ := hW t ht
    have hds : d = (c : AnnQuotient N) * s := sub_eq_zero.mp (hfaith _ (by
      rw [sub_smul, mul_smul, ← hd, ← hs, hct, sub_self]))
    have hrs : r * s = 1 := mul_left_cancel₀ hd0 (by
      rw [mul_one, ← mul_assoc, ← hcr]
      exact hds.symm)
    exact (Ring.jacobson_lt_top _).ne
      ((Ideal.eq_top_iff_one _).mpr (hrs ▸ (Ring.jacobson _).mul_mem_right s hrJ))
  have cmp (x y : S) (hxy : ∀ z, x * z = 0 → y * z = 0) :
      (∃ q, x = q * y) ∨ ∃ q, y = q * x := by
    by_cases hx : x ∈ H
    · by_cases hy : y ∈ H
      · exact hcmp ⟨x, hx⟩ ⟨y, hy⟩
      · obtain ⟨n, _, hn⟩ := absorb y hy ⟨x, hx⟩
        exact Or.inl ⟨n, hn⟩
    · by_cases hy : y ∈ H
      · obtain ⟨n, _, hn⟩ := absorb x hx ⟨y, hy⟩
        exact Or.inr ⟨n, hn⟩
      · have hb : ∃ b : S, b ∉ N ∧ ∃ c : S, b * y = c * x := by
          by_contra H'
          push Not at H'
          exact hw (colon_faithful_pair hext hxy (fun b ⟨c, hc⟩ => w.property b (by
            by_contra hb
            exact H' b hb c hc)))
        obtain ⟨b, hbN, c, he⟩ := hb
        rcases compare_right hright c b with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hz : y - t * x ∈ H := hpre b _ hbN
            (by rw [mul_sub, he, ht, mul_assoc, sub_self]; exact H.zero_mem)
          obtain ⟨n, _, hn⟩ := absorb x hx ⟨y - t * x, hz⟩
          exact Or.inr ⟨n + t, by rw [add_mul, ← hn, sub_add_cancel]⟩
        · have hcN : c ∉ N := fun h => hbN (ht ▸ N.mul_mem_right _ _ h)
          have hz : x - t * y ∈ H := hpre c _ hcN
            (by rw [mul_sub, ← he, ht, mul_assoc, sub_self]; exact H.zero_mem)
          obtain ⟨n, _, hn⟩ := absorb y hy ⟨x - t * y, hz⟩
          exact Or.inl ⟨n + t, by rw [add_mul, ← hn, sub_add_cancel]⟩
  rcases hright (leftAnnihilator {op u}) (leftAnnihilator {op v}) with h | h
  · exact cmp u v (fun x hx => congrArg unop
      (mem_leftAnnihilator_singleton.mp (h (mem_leftAnnihilator_singleton.mpr (unop_injective hx)))))
  · exact (cmp v u (fun x hx => congrArg unop
      (mem_leftAnnihilator_singleton.mp (h (mem_leftAnnihilator_singleton.mpr (unop_injective hx)))))).symm

end StalkComparison

end DartLean.PIDistribSI
