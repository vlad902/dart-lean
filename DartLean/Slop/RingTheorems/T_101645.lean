module

public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # Abelian FPF rings with both CS conditions are Ore on the opposite side

The faithful graph quotient gives a trace identity for pairs solving the Ore equation.
Central summands enclosing the denominators' annihilators yield left and right regular
denominators separately. A second patch combines them. The search of Faticoni's work on
localization of finite-dimensional FPF rings found no exact source for this proof.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem exists_denominators (hfpf : P_79.{u}.left R) (a s : R)
    (hs : s ∈ nonZeroDivisors R) :
    ∃ (n : ℕ) (d : Fin n → R), ∃ (b c k : Fin n → R),
      (∀ i, a * d i = s * b i) ∧ (∑ i, (c i * d i + k i * b i)) = 1 := by
  classical
  have hsL := (mem_nonZeroDivisors_iff.mp hs).2
  let K : Submodule R (R × R) := R ∙ ((a, -s) : R × R)
  let q := K.mkQ
  have hinj (r : R) (hr : q (r, 0) = 0) : r = 0 := by
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero K).mp hr)
    have hzs : z * s = 0 := by simpa using congrArg Prod.snd hz
    simpa [hsL z hzs] using (congrArg Prod.fst hz).symm
  have hfaith : FaithfulSMul R ((R × R) ⧸ K) := ⟨fun {r₁ r₂} h => by
    have h' := h (q (1, 0))
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at h'
    exact sub_eq_zero.mp (hinj _ (by simpa using h'))⟩
  obtain ⟨n, f, hf⟩ := hfpf _ inferInstance hfaith
  obtain ⟨w, hw⟩ := hf 1
  let F (i : Fin n) : R × R →ₗ[R] R := f.comp ((LinearMap.single R _ i).comp q)
  let d (i : Fin n) := F i (1, 0)
  let b (i : Fin n) := F i (0, 1)
  have hF (i : Fin n) (r t : R) : F i (r, t) = r * d i + t * b i := by
    rw [show (r, t) = r • ((1, 0) : R × R) + t • ((0, 1) : R × R) by simp,
      map_add, map_smul, map_smul]
    rfl
  have hab (i : Fin n) : a * d i = s * b i := by
    have hzero : q (a, -s) = 0 :=
      (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_span_singleton_self _)
    have hi := hF i a (-s)
    have hFi : F i (a, -s) = 0 := by simp [F, hzero]
    rw [hFi, neg_mul, ← sub_eq_add_neg] at hi
    exact sub_eq_zero.mp hi.symm
  choose p hp using fun i => Submodule.mkQ_surjective K (w i)
  refine ⟨n, d, b, fun i => (p i).1, fun i => (p i).2, hab, ?_⟩
  calc
    _ = ∑ i, f (Pi.single i (w i)) := Finset.sum_congr rfl fun i _ => by
      rw [← hF i]
      change f (Pi.single i (q (p i))) = _
      rw [hp i]
    _ = 1 := by rw [← map_sum, Finset.univ_sum_single, hw]

/-- If a left annihilator is essential in a central summand, multiplying the element by
any coefficient supported in that summand gives a left singular element. -/
private theorem mem_singular_of_supported {e d r : R} (he : IsIdempotentElem e)
    (hess : IsEssentialIn (leftAnnihilator {d}) (Ideal.span {e})) (hr : r * e = r) :
    r * d ∈ singularIdeal R := by
  refine mem_singularIdeal.mpr (isEssential_of_forall_exists_mul fun x hx => ?_)
  by_cases hxr : x * r = 0
  · exact ⟨1, by simpa using hx, mem_leftAnnihilator_singleton.mpr (by simp [← mul_assoc, hxr])⟩
  · obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hess
      ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, hr])) hxr
    refine ⟨t, fun h => ht0 (by rw [smul_eq_mul, ← mul_assoc, h, zero_mul]), ?_⟩
    exact mem_leftAnnihilator_singleton.mpr (by
      rw [← mul_assoc, mul_assoc t x]
      exact mem_leftAnnihilator_singleton.mp ht)

private theorem essential_span_of_regular (hcs : IsCSRing R) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) : IsEssential (Ideal.span {s}) := by
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs (Ideal.span {s})
  have hse := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
    (hess.le (Ideal.mem_span_singleton_self s))
  have h : e = 1 := sub_eq_zero.mp (hs (e - 1) (by rw [mul_sub, hse, mul_one, sub_self]))
  subst e
  simpa only [Ideal.span_singleton_one, isEssentialIn_top_iff] using hess

private theorem singular_of_mul_regular (hcs : IsCSRing R) {s z : R}
    (hsR : ∀ x : R, s * x = 0 → x = 0) (hsL : ∀ x : R, x * s = 0 → x = 0)
    (hz : s * z ∈ singularIdeal R) : z ∈ singularIdeal R := by
  have hess := isEssentialIn_top_iff.mpr (essential_span_of_regular hcs hsR)
  have hz' := isEssentialIn_top_iff.mpr (mem_singularIdeal.mp hz)
  refine mem_singularIdeal.mpr (isEssential_of_forall_exists_mul fun x hx => ?_)
  obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hess (Submodule.mem_top) hx
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ht
  have hr0 : r ≠ 0 := fun h => ht0 (hr.symm.trans (by simp [h]))
  obtain ⟨w, hw0, hw⟩ := exists_smul_mem_of_isEssentialIn hz' Submodule.mem_top hr0
  refine ⟨w * t, fun h => hw0 (hsL _ ?_), mem_leftAnnihilator_singleton.mpr ?_⟩
  · simpa only [smul_eq_mul, mul_assoc w r s, hr, ← mul_assoc w t x] using h
  · rw [mul_assoc w t x, ← smul_eq_mul t x, ← hr, ← mul_assoc]
    rw [mul_assoc (w * r)]
    exact mem_leftAnnihilator_singleton.mp hw

private theorem splice_kernel {e u v x : R} (he : IsIdempotentElem e)
    (hc : ∀ y : R, e * y = y * e)
    (h : x * ((1 - e) * u + e * v) = 0) :
    (x * (1 - e)) * u = 0 ∧ (x * e) * v = 0 := by
  have h' (y : R) : e * (y * ((1 - e) * u + e * v)) = (y * e) * v := by
    calc
      _ = y * (e * ((1 - e) * u + e * v)) := by rw [← mul_assoc, hc, mul_assoc]
      _ = _ := by
        rw [mul_add, ← mul_assoc e, mul_sub, mul_one, he.eq, sub_self, zero_mul,
          zero_add, ← mul_assoc e, he.eq, mul_assoc]
  have hv : (x * e) * v = 0 := by rw [← h', h, mul_zero]
  exact ⟨by simpa only [mul_add, ← mul_assoc x, hv, add_zero] using h, hv⟩

private theorem patch_annihilators (h40 : P_40 R)
    (D : Set R) (h0 : 0 ∈ D)
    (hadd : ∀ {a b}, a ∈ D → b ∈ D → a + b ∈ D)
    (hmul : ∀ {e z}, IsIdempotentElem e → z ∈ D → e * z ∈ D)
    {ι : Type*} [Finite ι] (d e : ι → R) (hd : ∀ i, d i ∈ D)
    (he : ∀ i, IsIdempotentElem (e i))
    (hspan : ∀ i, leftAnnihilator ({d i} : Set R) ≤ Ideal.span {e i}) :
    ∃ z ∈ D, ∀ x : R, x * z = 0 → ∀ i, x * e i = x := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι), ∃ z ∈ D, ∀ x : R, x * z = 0 → ∀ i ∈ s, x * e i = x by
    obtain ⟨z, hz, hz'⟩ := this Finset.univ
    exact ⟨z, hz, fun x hx i => hz' x hx i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, h0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hzann⟩ := ih
    let p := e i
    have hp : IsIdempotentElem p := he i
    have hc : IsIdempotentElem (1 - p) := hp.one_sub
    let g : R := (1 - p) * d i + p * z
    refine ⟨g, hadd (hmul hc (hd i)) (hmul hp hz), fun x hx j hj => ?_⟩
    have hpc : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.eq, sub_self]
    obtain ⟨hleft, hright⟩ := splice_kernel hp (h40 _ hp) hx
    have hzero : x * (1 - p) = 0 := by
      have h := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp
        (hspan i (mem_leftAnnihilator_singleton.mpr hleft))
      rwa [mul_assoc, hpc, mul_zero, eq_comm] at h
    have hxp : x * p = x := by
      rw [mul_sub, mul_one, sub_eq_zero] at hzero
      exact hzero.symm
    have hxz : x * z = 0 := by simpa only [hxp] using hright
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hxp
    · exact hzann x hxz j hj

private theorem annihilator_intersection {ι : Type*} (d e : ι → R)
    (he : ∀ i, IsIdempotentElem (e i))
    (hess : ∀ i, IsEssentialIn (leftAnnihilator {d i}) (Ideal.span {e i}))
    (s : Finset ι) (x : R) (hx : x ≠ 0) (hxe : ∀ i ∈ s, x * e i = x) :
    ∃ t : R, t * x ≠ 0 ∧ ∀ i ∈ s, (t * x) * d i = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨1, by simpa using hx, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn (hess i)
      ((TauCeti.mem_span_singleton_iff_mul_eq_self (he i)).mpr (hxe i (Finset.mem_insert_self _ _))) hx
    obtain ⟨w, hw0, hw⟩ := ih (t * x) ht0 fun j hj => by
      rw [mul_assoc, hxe j (Finset.mem_insert_of_mem hj)]
    refine ⟨w * t, by simpa only [mul_assoc] using hw0, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc w, mul_assoc w, show (t * x) * d j = 0 from mem_leftAnnihilator_singleton.mp ht, mul_zero]
    · simpa only [mul_assoc w t x] using hw j hj

/-- On an essential annihilator summand for one summand, its sum with a left regular
element is left regular. -/
private theorem add_regular_on {u v f x : R} (hf : IsIdempotentElem f)
    (hess : IsEssentialIn (leftAnnihilator {v}) (Ideal.span {f}))
    (hu : ∀ x : R, x * u = 0 → x = 0)
    (hxf : x * f = x) (h : x * (u + v) = 0) : x = 0 := by
  by_contra hx
  obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hess
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr hxf) hx
  apply ht0
  apply hu
  have ht' : (t * x) * v = 0 := mem_leftAnnihilator_singleton.mp ht
  have h' : (t * x) * (u + v) = 0 := by rw [mul_assoc, h, mul_zero]
  rwa [mul_add, ht', add_zero] at h'

private theorem splice_kernel_right {e u v x : R} (he : IsIdempotentElem e)
    (hc : ∀ y : R, e * y = y * e)
    (h : ((1 - e) * u + e * v) * x = 0) :
    u * ((1 - e) * x) = 0 ∧ v * (e * x) = 0 := by
  have he' : IsIdempotentElem (op e) := by simpa [IsIdempotentElem] using congrArg op he.eq
  have hc' (y : Rᵐᵒᵖ) : op e * y = y * op e :=
    unop_injective ((hc y.unop).symm)
  have hec (y : R) : (1 - e) * y = y * (1 - e) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h' : op x * ((1 - op e) * op u + op e * op v) = 0 := by
    apply unop_injective
    simpa only [unop_mul, unop_add, unop_sub, unop_one, unop_op, unop_zero, ← hec u, ← hc v]
      using h
  obtain ⟨hu, hv⟩ := splice_kernel he' hc' h'
  exact ⟨by simpa using congrArg unop hu, by simpa using congrArg unop hv⟩

private theorem regular_splice (h40 : P_40 R) (hL : IsCSRing R) (hR : IsCSRing Rᵐᵒᵖ)
    (D : Set R) (hadd : ∀ {a b}, a ∈ D → b ∈ D → a + b ∈ D)
    (hmul : ∀ {e z}, IsIdempotentElem e → z ∈ D → e * z ∈ D)
    {u v : R} (hDu : u ∈ D) (hDv : v ∈ D)
    (hu : ∀ x : R, x * u = 0 → x = 0) (hv : ∀ x : R, v * x = 0 → x = 0) :
    ∃ z ∈ D, z ∈ nonZeroDivisors R := by
  obtain ⟨e', he', heess⟩ := exists_idem_isEssentialIn hR (leftAnnihilator {op u})
  obtain ⟨f, hf, hfess⟩ := exists_idem_isEssentialIn hL (leftAnnihilator {v})
  let e := e'.unop
  have he : IsIdempotentElem e := by simpa [e, IsIdempotentElem] using congrArg unop he'.eq
  have hc := h40 _ he
  have hfc := h40 _ hf
  let w := (1 - f) * v + f * (u + v)
  let z := (1 - e) * u + e * w
  refine ⟨z, hadd (hmul he.one_sub hDu)
    (hmul he (hadd (hmul hf.one_sub hDv) (hmul hf (hadd hDu hDv)))),
    mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := splice_kernel_right he hc hx
    have huxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he').mp
      (heess.le (mem_leftAnnihilator_singleton.mpr (unop_injective hx₁)))
    have hx₀ : (1 - e) * x = 0 := by
      have hh : e * ((1 - e) * x) = (1 - e) * x := congrArg unop huxe
      rwa [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul, eq_comm] at hh
    obtain ⟨hy₁, hy₂⟩ := splice_kernel_right hf hfc hx₂
    have hy₀ := hv _ hy₁
    have hy : f * (e * x) = e * x := by rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hy₀
    rw [hy] at hy₂
    have hxₑ : e * x = 0 := by
      have h := add_regular_on he' heess (fun y hy => unop_injective (hv _ (congrArg unop hy)))
        (x := op (e * x))
        (unop_injective (by change e * (e * x) = e * x; rw [← mul_assoc, he.eq]))
        (by
          change op (e * x) * (op v + op u) = (0 : Rᵐᵒᵖ)
          rw [add_comm]
          exact unop_injective hy₂)
      exact op_injective h
    simpa only [sub_mul, one_mul, hxₑ, sub_zero] using hx₀
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := splice_kernel he hc hx
    obtain ⟨hy₁, hy₂⟩ := splice_kernel hf hfc hx₂
    have hyf := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp
      (hfess.le (mem_leftAnnihilator_singleton.mpr hy₁))
    have hy₀ : (x * e) * (1 - f) = 0 := by
      rwa [mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero, eq_comm] at hyf
    have hy₁' : (x * e) * f = x * e := by
      rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hy₀
    have hxₑ : x * e = 0 := add_regular_on hf hfess hu
      (by rw [mul_assoc (x * e), hf.eq]) hy₂ |> fun h => hy₁'.symm.trans h
    simpa only [mul_sub, mul_one, hxₑ, sub_zero] using hu _ hx₁

@[dart_ring_theorem]
theorem T_101645 :
    P_79.left R ∧ P_110.left R ∧ P_110.right R ∧ P_40 R → P_94.right R := by
  rintro ⟨hfpf, hleft, hright, h40⟩
  have hL := isCSRing_of_P_110 hleft
  have hR := isCSRing_of_P_110 hright
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  let D : Set R := {z | ∃ b : R, a.unop * z = s.val.unop * b}
  have h0 : 0 ∈ D := ⟨0, by simp⟩
  have hadd {x y : R} (hx : x ∈ D) (hy : y ∈ D) : x + y ∈ D := by
    obtain ⟨b, hb⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨b + c, by rw [mul_add, hb, hc, ← mul_add]⟩
  have hrightMul {x : R} (hx : x ∈ D) (t : R) : x * t ∈ D := by
    obtain ⟨b, hb⟩ := hx
    exact ⟨b * t, by rw [← mul_assoc, hb, mul_assoc]⟩
  have hmul {e z : R} (he : IsIdempotentElem e) (hz : z ∈ D) : e * z ∈ D := by
    rw [h40 _ he]
    exact hrightMul hz e
  have hs := unop_mem_nonZeroDivisors s.property
  obtain ⟨hsR, hsL⟩ := mem_nonZeroDivisors_iff.mp hs
  obtain ⟨n, d, b, c, k, hab, hsum⟩ := exists_denominators hfpf a.unop s.val.unop hs
  have hd (i : Fin n) : d i ∈ D := ⟨b i, hab i⟩
  choose e he hess using fun i => exists_idem_isEssentialIn hL (leftAnnihilator {d i})
  obtain ⟨u, hDu, hu'⟩ := patch_annihilators h40 D h0 (@hadd) (@hmul) d e hd he
    (fun i => (hess i).le)
  have hu (x : R) (hx : x * u = 0) : x = 0 := by
    have hb (i : Fin n) : e i * b i ∈ singularIdeal R := by
      apply singular_of_mul_regular hL hsR hsL
      rw [← mul_assoc, ← h40 _ (he i) s.val.unop, mul_assoc, ← hab i, ← mul_assoc]
      exact mem_singular_of_supported (he i) (hess i) (by
        rw [mul_assoc, ← h40 _ (he i) a.unop, ← mul_assoc, (he i).eq])
    have all_singular (y : R) (hy : ∀ i, y * e i = y) : y ∈ singularIdeal R := by
      have hi (i : Fin n) : y * (c i * d i + k i * b i) ∈ singularIdeal R := by
        rw [mul_add]
        apply (singularIdeal R).add_mem
        · rw [← mul_assoc]
          exact mem_singular_of_supported (he i) (hess i)
            (by rw [mul_assoc, ← h40 _ (he i), ← mul_assoc, hy i])
        · have hk : (y * k i) * e i = y * k i := by
            rw [mul_assoc, ← h40 _ (he i), ← mul_assoc, hy i]
          rw [← mul_assoc, ← hk, mul_assoc]
          exact (singularIdeal R).mul_mem_left _ _ (hb i)
      have := (singularSubmodule R R).sum_mem fun i (_ : i ∈ Finset.univ) =>
        (mem_singularSubmodule_self.mpr (mem_singularIdeal.mp (hi i)))
      rw [mem_singularIdeal]
      rw [mem_singularSubmodule_self] at this
      rwa [← Finset.mul_sum, hsum, mul_one] at this
    obtain ⟨g, hg, hgess⟩ := exists_idem_isEssentialIn hL (Ideal.span {x})
    have hgfix (i : Fin n) : g * e i = g := by
      by_contra hgi
      have hgi' : g * (1 - e i) ≠ 0 := by
        rwa [mul_sub, mul_one, sub_ne_zero, ne_comm]
      have hmem : g * (1 - e i) ∈ Ideal.span {g} := by
        rw [h40 _ hg]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
      obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn hgess hmem hgi'
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ht
      apply ht0
      change t * (g * (1 - e i)) = 0
      have hh : (t * (g * (1 - e i))) * e i = t * (g * (1 - e i)) := by
        change r * x = t * (g * (1 - e i)) at hr
        rw [← hr, mul_assoc, hu' x hx i]
      rwa [mul_assoc, mul_assoc, sub_mul, one_mul, (he i).eq, sub_self, mul_zero,
        mul_zero, eq_comm] at hh
    by_cases hg0 : g = 0
    · have h := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp
        (hgess.le (Ideal.mem_span_singleton_self x))
      simpa [hg0] using h.symm
    · obtain ⟨t, ht0, ht⟩ := exists_smul_mem_of_isEssentialIn
        (isEssentialIn_top_iff.mpr (mem_singularIdeal.mp (all_singular g hgfix)))
        Submodule.mem_top hg0
      exact False.elim (ht0 (by
        have h : (t * g) * g = 0 := mem_leftAnnihilator_singleton.mp ht
        rwa [mul_assoc, hg.eq] at h))
  choose f hf hfess using fun i => exists_idem_isEssentialIn hR (leftAnnihilator {op (d i)})
  obtain ⟨v', hDv, hv'⟩ := patch_annihilators (P_40.symmetric h40) (unop ⁻¹' D) h0
    (fun hx hy => hadd hx hy) (fun {e z} _ hz => hrightMul hz e.unop)
    (fun i => op (d i)) f hd hf (fun i => (hfess i).le)
  have hv (x : R) (hx : v'.unop * x = 0) : x = 0 := by
    by_contra hx0
    obtain ⟨t, ht0, ht⟩ := annihilator_intersection (fun i => op (d i)) f hf hfess Finset.univ
      (op x) (fun h => hx0 (congrArg unop h))
      (fun i _ => hv' (op x) (unop_injective hx) i)
    let y := (t * op x).unop
    have hy (i : Fin n) : d i * y = 0 := congrArg unop (ht i (Finset.mem_univ _))
    have hyb (i : Fin n) : b i * y = 0 := hsR _ (by rw [← mul_assoc, ← hab i, mul_assoc, hy, mul_zero])
    apply ht0
    apply unop_injective
    change y = 0
    rw [← one_mul y, ← hsum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [add_mul, mul_assoc, mul_assoc, hy, hyb, mul_zero,
      mul_zero, add_zero]
  obtain ⟨z, ⟨b', hb'⟩, hz⟩ := regular_splice h40 hL hR D (@hadd) (@hmul) hDu hDv hu hv
  exact ⟨⟨op z, op_mem_nonZeroDivisors hz⟩, op b', unop_injective hb'⟩

theorem T_101645_mirror :
    P_79.right R ∧ P_110.left R ∧ P_110.right R ∧ P_40 R → P_94.left R := by
  rintro ⟨hfpf, hleft, hright, h40⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101645 ⟨hfpf, hright, RingProperty.right_op_of_left R hleft, P_40.symmetric h40⟩)

end DartLean
