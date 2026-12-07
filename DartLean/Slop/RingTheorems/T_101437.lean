module

public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingTheorems.T_100229
public import DartLean.Slop.RingTheorems.T_101355

@[expose] public section

namespace DartLean

/-! # Semiprime opposite serial continuous rings are principally injective

Split the problem into primitive summands on the continuous side. In each summand,
match the homogeneous component with smallest opposite-side annihilator. Relative
injectivity then places the residual image in the largest two-sided ideal contained
in the summand. In a semiprime ring, a uniform summand with nonzero such ideal is
central, so its elements are already comparable on the opposite side.

The two-sided serial result is Puninski–Wisbauer–Yousif, *On p-injective rings*, Theorem 2.1;
no published source is known for this one-sided rule.
-/

open MulOpposite NoethSerial QuasiContIC

universe u

variable {S : Type u} [Ring S]

private theorem principal_multiplier_of_qc (hq : IsQC S S) {e a b : S}
    (he : IsIdempotentElem e) (hbe : b * e = b)
    (hker : ∀ r : S, r * a = 0 → r * b = 0) :
    ∃ p : S, p * e = p ∧ (1 - e) * p = p ∧
      ∀ r : S, r * (a * e) = 0 → r * b = r * a * p := by
  let A : Ideal S := Ideal.span {a}
  let E : Ideal S := Ideal.span {e}
  let D : Ideal S := Ideal.span {1 - e}
  have hD : IsCompl E D := IsIdempotentElem.isCompl_span_singleton_one_sub he
  have hRI := relInj_of_isSummand hq (A := D) (B := E) ⟨_, hD⟩ hD.disjoint.symm
  obtain ⟨f, hf⟩ := SerialContPInj.exists_map a b hker
  have hle : A ⊓ D ≤ A := inf_le_left
  let F : ↥(A ⊓ D) →ₗ[S] E :=
    (f.comp (Submodule.inclusion hle)).codRestrict E (by
      rintro ⟨y, hy, _⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
      change f ⟨y, hy⟩ ∈ E
      rw [hf _ r hr.symm]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, hbe]))
  obtain ⟨g, hg⟩ := hRI _ inf_le_right F
  let v : D := ⟨1 - e, Ideal.mem_span_singleton_self _⟩
  let p : S := (g v : E)
  have hp : p * e = p := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (g v).property
  have hd : (1 - e) * p = p := by
    have H := congrArg Subtype.val (g.map_smul (1 - e) v)
    have hv : (1 - e) • v = v := Subtype.ext he.one_sub.eq
    rw [hv] at H
    exact H.symm
  refine ⟨p, hp, hd, fun r hr => ?_⟩
  have hra : (r * a) * (1 - e) = r * a := by
    rw [mul_sub, mul_one, mul_assoc, hr, sub_zero]
  have hA : r * a ∈ A := Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hDmem : r * a ∈ D := (TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub).mpr hra
  have hh := congrArg Subtype.val (hg ⟨r * a, hA, hDmem⟩)
  have heq : (Submodule.inclusion inf_le_right ⟨r * a, hA, hDmem⟩ : D) = (r * a) • v :=
    Subtype.ext hra.symm
  rw [heq, map_smul] at hh
  change r * a * p = f ⟨r * a, hA⟩ at hh
  rw [hf _ r rfl] at hh
  exact hh.symm

private theorem homogeneous_multiplier (hc : P_92.left S) {e f a b : S}
    (he : IsLocalIdempotent e) (hru : RU f)
    (hfa : f * a = a) (hfb : f * b = b) (hae : a * e = a) (hbe : b * e = b)
    (hl : ∀ r : S, r * a = 0 → r * b = 0) :
    ∃ c : S, e * c = c ∧ c * e = c ∧ b = a * c := by
  rcases hru b a hfb hfa with ⟨c, h⟩ | ⟨t, h⟩
  · refine ⟨e * c * e, by simp only [← mul_assoc, he.isIdempotentElem.eq],
      by simp only [mul_assoc, he.isIdempotentElem.eq], ?_⟩
    calc b = b * e := hbe.symm
      _ = a * (e * c * e) := by rw [h, ← mul_assoc a (e * c) e, ← mul_assoc a e c, hae]
  · let t' := e * t * e
    have htL : e * t' = t' := by dsimp [t']; rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
    have htR : t' * e = t' := by dsimp [t']; rw [mul_assoc, he.isIdempotentElem.eq]
    have ha : a = b * t' := by
      calc a = a * e := hae.symm
        _ = b * (e * t * e) := by rw [h, ← mul_assoc b (e * t) e, ← mul_assoc b e t, hbe]
    rcases he.mem_jacobson_or_isUnit t' htL htR with hJ | ⟨c, hec, hce, htc, _⟩
    · have hess := isEssential_leftAnnihilator_of_mem_jacobson_of_p92 hc hJ
      have hb : b = 0 := by
        by_contra hb
        obtain ⟨w, ⟨hwt, hwb⟩, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (hess _ (fun h => hb (Ideal.span_singleton_eq_bot.mp h)))
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hwb
        exact hw (hl r (by rw [ha, ← mul_assoc]; exact mem_leftAnnihilator_singleton.mp hwt))
      exact ⟨0, mul_zero _, zero_mul _, by rw [hb, mul_zero]⟩
    · exact ⟨c, hec, hce, by rw [ha, mul_assoc, htc, hbe]⟩

private theorem opposite_summand_multiplier (h11 : P_11 S) (hc : P_92.left S) (hq : IsQC S S)
    {ι : Type u} [Fintype ι] [Nonempty ι] {f : ι → Sᵐᵒᵖ}
    (hf : CompleteOrthogonalIdempotents f) (hch : ∀ i, CU (f i)) (i : ι)
    {a b : S} (ha : a * (f i).unop = a) (hb : b * (f i).unop = b)
    (hl : ∀ r : S, r * a = 0 → r * b = 0) :
    ∃ c : S, b = a * c := by
  classical
  let e := (f i).unop
  change a * e = a at ha
  change b * e = b at hb
  by_cases h0 : e = 0
  · exact ⟨0, by rw [← hb, h0, mul_zero, mul_zero]⟩
  have hfo : f i ≠ 0 := fun h => h0 (congrArg unop h)
  have hlop := isLocalIdempotent_of_chain (hf.idem i) hfo
    (SerialHelpers.chain_of_cu (hf.idem i) (hch i))
  have he : IsLocalIdempotent e := by
    refine ⟨congrArg unop (hf.idem i).eq, h0, fun a hea hae => ?_⟩
    rcases hlop.mem_jacobson_or_isUnit (op a) (unop_injective hae) (unop_injective hea) with
      h | ⟨b, hb₁, hb₂, hb₃, hb₄⟩
    · exact Or.inl (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp h)
    · exact Or.inr ⟨b.unop, congrArg unop hb₂, congrArg unop hb₁,
        congrArg unop hb₄, congrArg unop hb₃⟩
  have hprim : TauCeti.IsPrimitiveIdempotent e := by
    exact SemiprimaryINDual.isPrimitive he
  have heI := he.isIdempotentElem
  have hru (j : ι) : RU (f j).unop := ru_unop (hch j)
  have hom (j : ι) : ∃ c : S, e * c = c ∧ c * e = c ∧
      (f j).unop * b = ((f j).unop * a) * c := by
    have hfj : IsIdempotentElem (f j).unop := congrArg unop (hf.idem j).eq
    exact homogeneous_multiplier hc he (hru j) (by rw [← mul_assoc, hfj.eq])
      (by rw [← mul_assoc, hfj.eq]) (by rw [mul_assoc, ha]) (by rw [mul_assoc, hb])
      (fun r hr => by rw [← mul_assoc] at hr ⊢; exact hl _ hr)
  let N (j : ι) : Ideal Sᵐᵒᵖ :=
    leftAnnihilator {op ((f j).unop * a)} ⊓ Ideal.span {f i}
  have hchain (j k : ι) : N j ≤ N k ∨ N k ≤ N j :=
    SerialHelpers.chain_of_cu (hf.idem i) (hch i) _ _ inf_le_right inf_le_right
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_minimalFor N Finset.univ_nonempty
  have hmin (j : ι) : N m ≤ N j := (hchain m j).elim id (hm (Finset.mem_univ _))
  obtain ⟨c, hec, hce, hmc⟩ := hom m
  let y := b - a * c
  have hye : y * e = y := by change (b - a * c) * e = _; rw [sub_mul, hb, mul_assoc, hce]
  have hym : (f m).unop * y = 0 := by
    change (f m).unop * (b - a * c) = 0
    rw [mul_sub, ← mul_assoc, hmc, sub_self]
  have hs (r : S) (hr : r * a = 0) : r * y = 0 := by
    change r * (b - a * c) = 0
    rw [mul_sub, hl r hr, ← mul_assoc, hr, zero_mul, sub_self]
  have hy_zero (r : S) : y * r * (1 - e) = 0 := by
    let v := y * r * (1 - e)
    have hv : v * (1 - e) = v := by
      change (y * r * (1 - e)) * (1 - e) = _
      rw [mul_assoc, heI.one_sub.eq]
    obtain ⟨p, -, hp, hpa⟩ := principal_multiplier_of_qc hq heI.one_sub hv (a := a)
      (fun t ht => by change t * (y * r * (1 - e)) = 0; rw [← mul_assoc, ← mul_assoc, hs _ ht, zero_mul, zero_mul])
    have hep : e * p = p := by simpa using hp
    have hap (t : S) : t * v = t * a * p :=
      hpa t (by rw [mul_sub, mul_one, ha, sub_self, mul_zero])
    have hm0 : (f m).unop * a * p = 0 := by
      rw [← hap]
      change (f m).unop * (y * r * (1 - e)) = 0
      rw [← mul_assoc, ← mul_assoc, hym, zero_mul, zero_mul]
    have hmem : op p ∈ N m := ⟨mem_leftAnnihilator_singleton.mpr (unop_injective hm0),
      (TauCeti.mem_span_singleton_iff_mul_eq_self (hf.idem i)).mpr (unop_injective hep)⟩
    have hpart (j : ι) : (f j).unop * a * p = 0 :=
      congrArg unop (mem_leftAnnihilator_singleton.mp (hmin j hmem).1)
    have hsum : ∑ j, (f j).unop = 1 := by simpa using congrArg unop hf.complete
    have hzero : a * p = 0 := calc
      a * p = (∑ j, (f j).unop) * a * p := by rw [hsum, one_mul]
      _ = ∑ j, (f j).unop * a * p := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = 0 := by simp [hpart]
    change v = 0
    simpa [hzero] using hap 1
  by_cases hy : y = 0
  · exact ⟨c, sub_eq_zero.mp hy⟩
  have hE (z : S) (hz : z * e = z) : Ideal.span {z} ≤ Ideal.span {e} :=
    (Ideal.span_singleton_le_iff_mem _).mpr ((TauCeti.mem_span_singleton_iff_mul_eq_self heI).mpr hz)
  have hz0 (r : S) : (1 - e) * r * e = 0 := by
    let w := (1 - e) * r * e
    by_contra hw
    have hwe : w * e = w := by change ((1 - e) * r * e) * e = _; rw [mul_assoc, heI.eq]
    obtain ⟨z, ⟨hzy, hzw⟩, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (CSOrthFinite.inf_ne_bot_of_le_span hc.1 hprim (hE y hye) (hE w hwe)
        (fun h => hy (Ideal.span_singleton_eq_bot.mp h)) (fun h => hw (Ideal.span_singleton_eq_bot.mp h)))
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hzy
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hzw
    apply hz (h11 z fun t => ?_)
    calc z * t * z = p * (y * (t * q) * (1 - e)) * r * e := by
          nth_rewrite 1 [← hp]
          rw [← hq]
          dsimp [w]
          noncomm_ring
      _ = 0 := by rw [hy_zero, mul_zero, zero_mul, zero_mul]
  have hae : e * a = a := by
    have H := hz0 a
    rwa [mul_assoc, ha, sub_mul, one_mul, sub_eq_zero, eq_comm] at H
  have hbe : e * b = b := by
    have H := hz0 b
    rwa [mul_assoc, hb, sub_mul, one_mul, sub_eq_zero, eq_comm] at H
  obtain ⟨d, -, -, hd⟩ := homogeneous_multiplier hc he (hru i) hae hbe ha hb hl
  exact ⟨d, hd⟩

private theorem pinjective_of_opSerial_of_semiprime_of_continuous
    (h11 : P_11 S) (hs : P_77.right S) (hc : P_92.left S) : P_95.left S := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact (P_95_iff S).mpr fun a b _ => ⟨0, Subsingleton.elim _ _⟩
  have hq : IsQC S S := isQC_of_P_109 (T_138 hc)
  obtain ⟨ι, _, e, he, hch⟩ := exists_family_left hs
  have hsum : ∑ i, (e i).unop = 1 := by simpa using congrArg unop he.complete
  have hι : Nonempty ι := by
    by_contra! h
    simp at hsum
  refine (P_95_iff S).mpr fun a b hl => ?_
  have hrow (i : ι) : ∃ c, b * (e i).unop = a * c := by
    let f := (e i).unop
    have hf : IsIdempotentElem f := congrArg unop (he.idem i).eq
    obtain ⟨p, hp, -, hpa⟩ := principal_multiplier_of_qc hq hf
      (a := a) (b := b * f) (by rw [mul_assoc, hf.eq])
      (fun r hr => by rw [← mul_assoc, hl r hr, zero_mul])
    obtain ⟨c, h⟩ := opposite_summand_multiplier h11 hc hq he hch i
      (a := a * f) (b := b * f - a * p)
      (by change a * f * f = _; rw [mul_assoc, hf.eq])
      (by change (b * f - a * p) * f = _; rw [sub_mul, mul_assoc, hf.eq, mul_assoc, hp])
      (fun r hr => by rw [mul_sub, hpa _ hr, mul_assoc, sub_self])
    exact ⟨f * c + p, by change b * f = _; rw [mul_add, ← mul_assoc, ← h]; abel⟩
  choose c hc' using hrow
  refine ⟨∑ i, c i, ?_⟩
  calc b = b * (∑ i, (e i).unop) := by rw [hsum, mul_one]
    _ = a * (∑ i, c i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hc' i

@[dart_ring_theorem]
theorem T_101437 :
    P_92.right S ∧ P_77.left S ∧ P_11 S → P_95.right S :=
  fun ⟨hc, hs, h11⟩ => pinjective_of_opSerial_of_semiprime_of_continuous (P_11.symmetric h11)
    (RingProperty.right_op_of_left S hs) hc

theorem T_101437_mirror :
    P_92.left S ∧ P_77.right S ∧ P_11 S → P_95.left S :=
  fun ⟨hc, hs, h11⟩ => pinjective_of_opSerial_of_semiprime_of_continuous h11 hs hc

end DartLean
