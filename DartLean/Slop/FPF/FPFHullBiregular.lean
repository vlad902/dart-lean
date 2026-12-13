module

public import DartLean.Slop.Regular.CuntzRegularHelpers
public import DartLean.Slop.Injectivity.RegularSelfInjectiveTypes
public import DartLean.Slop.FPF.FPFHullTrace
public import DartLean.Slop.FPF.FPFN0Helpers
public import Mathlib.Algebra.Ring.Subring.MulOpposite
public import DartLean.Slop.Injectivity.InjectiveEndQuotient

@[expose] public section

/-! # Biregularity of FPF hull quotients -/

/-! ## Invariant summands and central support -/

section

namespace DartLean

namespace FPFHullInvariant

variable {R : Type*} [Ring R]

/-- A left ideal stable under right multiplication by a subring retains this stability
in its essential closure inside an idempotent summand. -/
theorem stable_of_isEssentialIn_span (hns : IsLeftNonsingular R) (S : Subring R)
    {T : Ideal R} {e : R} (he : IsIdempotentElem e)
    (hess : IsEssentialIn T (Ideal.span {e}))
    (hT : ∀ x ∈ T, ∀ s ∈ S, x * s ∈ T) :
    ∀ x ∈ (Ideal.span {e} : Ideal R), ∀ s ∈ S, x * s ∈ (Ideal.span {e} : Ideal R) := by
  intro x hx s hs
  let D : Ideal R := Ideal.span {e}
  let f : D →ₗ[R] R := (LinearMap.mulRight R (s * (1 - e))) ∘ₗ D.subtype
  have hf : Submodule.comap D.subtype T ≤ LinearMap.ker f := by
    intro t ht
    have hts := hT (t : R) ht s hs
    have hfix := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hess.le hts)
    change (t : R) * (s * (1 - e)) = 0
    rw [← mul_assoc, mul_sub, mul_one, hfix, sub_self]
  have hz : f = 0 :=
    eq_zero_of_isEssential_le_ker hns hess.isEssential_comap_subtype hf
  have hxz : x * (s * (1 - e)) = 0 := LinearMap.congr_fun hz ⟨x, hx⟩
  rw [← mul_assoc, mul_sub, mul_one, sub_eq_zero] at hxz
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hxz.symm

/-- Among the left ideals within an idempotent summand that are invariant under
right multiplication by a subring, the largest one is itself an idempotent summand. -/
theorem exists_greatest_invariant (hns : IsLeftNonsingular R) (hcs : IsCSRing R)
    (S : Subring R) {p : R} (hp : IsIdempotentElem p) :
    ∃ e : R, IsIdempotentElem e ∧ (Ideal.span {e} : Ideal R) ≤ Ideal.span {p} ∧
      (∀ x ∈ (Ideal.span {e} : Ideal R), ∀ s ∈ S, x * s ∈ (Ideal.span {e} : Ideal R)) ∧
      ∀ T : Ideal R, T ≤ Ideal.span {p} → (∀ x ∈ T, ∀ s ∈ S, x * s ∈ T) →
        T ≤ Ideal.span {e} := by
  let Candidates := {T : Ideal R // T ≤ Ideal.span {p} ∧ ∀ x ∈ T, ∀ s ∈ S, x * s ∈ T}
  let U : Ideal R := ⨆ T : Candidates, T.val
  have hUp : U ≤ Ideal.span {p} := iSup_le fun T => T.property.1
  have hU : ∀ x ∈ U, ∀ s ∈ S, x * s ∈ U := by
    intro x hx s hs
    refine Submodule.iSup_induction (motive := fun y => y * s ∈ U)
      (fun T : Candidates => T.val) hx ?_ ?_ ?_
    · intro T y hy
      exact Submodule.mem_iSup_of_mem T (T.property.2 y hy s hs)
    · rw [zero_mul]; exact U.zero_mem
    · intro y z hy hz
      rw [add_mul]; exact U.add_mem hy hz
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs U
  refine ⟨e, he, le_span_of_isEssentialIn hns hess hp hUp,
    stable_of_isEssentialIn_span hns S he hess hU, ?_⟩
  intro T hTp hT
  exact (le_iSup (fun T : Candidates => T.val) ⟨T, hTp, hT⟩).trans hess.le

/-- Successive halvings of the remaining corner give infinitely many orthogonal
idempotents, each with the same central support as the initial block. -/
theorem exists_orthogonal_of_no_abelian (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R) {d : R} (hd : IsIdempotentElem d)
    (hd0 : d ≠ 0)
    (hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0) :
    ∃ p : ℕ → R, (∀ n, IsIdempotentElem (p n) ∧ p n ≠ 0 ∧ p n * d = p n ∧
      ∀ r : R, (∀ s : R, r * s * p n = 0) → r * d = 0) ∧
      ∀ i j, i ≠ j → p i * p j = 0 := by
  classical
  let Good := {u : R // IsIdempotentElem u ∧ u * d = u ∧
    ∀ r : R, (∀ s : R, r * s * u = 0) → r * d = 0}
  have split : ∀ u : Good, ∃ p q : Good,
      p.val * u.val = p.val ∧ u.val * p.val = p.val ∧
      q.val * u.val = q.val ∧ u.val * q.val = q.val ∧
      p.val * q.val = 0 ∧ q.val * p.val = 0 := by
    intro u
    obtain ⟨p, q, a, b, hp, hq, hpq, hqp, hup, hpu, huq, hqu, -, haq, -, -, hab, -, hf⟩ :=
      exists_halving hreg hcs hns hno u.property.1 u.property.2.1
    have hpF : ∀ r : R, (∀ s : R, r * s * p = 0) → r * d = 0 := by
      intro r hr
      apply u.property.2.2
      intro s
      exact hf (r * s) (fun t => by simpa only [mul_assoc] using hr (s * t))
    have hqF : ∀ r : R, (∀ s : R, r * s * q = 0) → r * d = 0 := by
      intro r hr
      apply hpF r
      intro s
      have hsq : (r * s * a) * q = 0 := by simpa only [mul_assoc r s a] using hr (s * a)
      rw [mul_assoc, haq] at hsq
      rw [← hab, ← mul_assoc, hsq, zero_mul]
    exact ⟨⟨p, hp, by rw [← hpu, mul_assoc, u.property.2.1], hpF⟩,
      ⟨q, hq, by rw [← hqu, mul_assoc, u.property.2.1], hqF⟩,
      hpu, hup, hqu, huq, hpq, hqp⟩
  choose p q hpair using split
  let u : ℕ → Good := Nat.rec ⟨d, hd, hd.eq, fun r hr => by simpa using hr 1⟩ (fun _ x => q x)
  have hu : ∀ i j, i ≤ j → (u j).val * (u i).val = (u j).val ∧
      (u i).val * (u j).val = (u j).val := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨(u i).property.1.eq, (u i).property.1.eq⟩
    | succ j _ ih =>
      change (q (u j)).val * (u i).val = (q (u j)).val ∧
        (u i).val * (q (u j)).val = (q (u j)).val
      obtain ⟨_, _, h₁, h₂, _, _⟩ := hpair (u j)
      constructor
      · calc
          _ = ((q (u j)).val * (u j).val) * (u i).val := by rw [h₁]
          _ = _ := by rw [mul_assoc, ih.1, h₁]
      · calc
          _ = (u i).val * ((u j).val * (q (u j)).val) := by rw [h₂]
          _ = _ := by rw [← mul_assoc, ih.2, h₂]
  refine ⟨fun n => (p (u n)).val, fun n => ⟨(p (u n)).property.1, ?_,
    (p (u n)).property.2.1, (p (u n)).property.2.2⟩, ?_⟩
  · intro hn
    apply hd0
    simpa using (p (u n)).property.2.2 1 (by simp [hn])
  · intro i j hij
    have hboth : ∀ a b, a < b → (p (u a)).val * (p (u b)).val = 0 ∧
        (p (u b)).val * (p (u a)).val = 0 := by
      intro a b hab
      obtain ⟨_, _, _, _, hpq, hqp⟩ := hpair (u a)
      obtain ⟨hb₁, hb₂, _, _, _, _⟩ := hpair (u b)
      have hqu₁ : (q (u a)).val * (u b).val = (u b).val := (hu (a + 1) b hab).2
      have hqu₂ : (u b).val * (q (u a)).val = (u b).val := (hu (a + 1) b hab).1
      constructor
      · calc
          _ = (p (u a)).val * ((u b).val * (p (u b)).val) := by rw [hb₂]
          _ = ((p (u a)).val * (q (u a)).val) * ((u b).val * (p (u b)).val) := by
            rw [mul_assoc, ← mul_assoc (q (u a)).val, hqu₁]
          _ = 0 := by rw [hpq, zero_mul]
      · calc
          _ = ((p (u b)).val * (u b).val) * (p (u a)).val := by rw [hb₁]
          _ = ((p (u b)).val * (u b).val) * ((q (u a)).val * (p (u a)).val) := by
            rw [show (p (u b)).val * (u b).val * ((q (u a)).val * (p (u a)).val) =
              (p (u b)).val * (((u b).val * (q (u a)).val) * (p (u a)).val) by noncomm_ring, hqu₂, mul_assoc (p (u b)).val]
          _ = 0 := by rw [hqp, mul_zero]
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hboth i j h).1
    · exact (hboth j i h).2

/-- Abelian idempotents with disjoint central supports can be assembled by taking the
essential closure of the sum of their left ideals. -/
theorem exists_faithful_abelianIdem (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    (hle : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c ≠ 0 →
      ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * c = f ∧ IsAbelianIdem f) :
    ∃ e : R, IsIdempotentElem e ∧ IsAbelianIdem e ∧
      ∀ r : R, (∀ s : R, r * s * e = 0) → r = 0 := by
  classical
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  choose cov hcov hcovc hcovx hcovmin hcovf using exists_centralCover hsemi hns hcs
  obtain ⟨F, hF1, hF2, hsep⟩ := exists_orthogonal_central_family hsemi hns hcs
    (Q := fun v => ∃ f : R, (IsIdempotentElem f ∧ f ≠ 0 ∧ IsAbelianIdem f) ∧ cov f = v)
    (by
      rintro v ⟨f, ⟨-, hf0, -⟩, rfl⟩
      exact ⟨hcovc f, fun h0 => hf0 (by rw [← hcovx f, h0, zero_mul])⟩)
    fun c hc hcc hc0 => by
      obtain ⟨f, hf, hf0, hfc, hfab⟩ := hle c hc hcc hc0
      exact ⟨cov f, ⟨f, ⟨hf, hf0, hfab⟩, rfl⟩,
        hcovmin f c hc hcc (by rw [← Semigroup.mem_center_iff.mp hcc f, hfc])⟩
  choose g hg hgc using fun i : F => hF1 i.val i.property
  have hid (i : F) : IsIdempotentElem i.val := hgc i ▸ hcov (g i)
  have hc (i : F) : i.val ∈ Set.center R := hgc i ▸ hcovc (g i)
  have hfix (i : F) : i.val * g i = g i := hgc i ▸ hcovx (g i)
  let U : Ideal R := ⨆ i : F, Ideal.span {g i}
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcs U
  have hge (i : F) : g i * e = g i :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp
      (hess.le (Submodule.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)))
  have hegi (i : F) : (i.val * e) * g i = i.val * e := by
    have hcut := CuntzRegular.isEssentialIn_mul_central he (hid i) (hc i) hess
    have hle' : (⨆ j : F, (Ideal.span {i.val * g j} : Ideal R)) ≤ Ideal.span {g i} := by
      refine iSup_le fun j => (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
      by_cases hij : i = j
      · subst j
        rw [hfix]
        exact Ideal.mem_span_singleton_self _
      · have ho := hF2 i.val i.property j.val j.property (fun h => hij (Subtype.ext h))
        rw [← hfix j, ← mul_assoc, ho, zero_mul]
        exact (Ideal.span {g i}).zero_mem
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hg i).1).mp
      (le_span_of_isEssentialIn hns hcut (hg i).1 hle'
        (Ideal.mem_span_singleton_self _))
  have hlocal (i : F) : IsAbelianIdem (i.val * e) := by
    have hgi : g i * i.val = g i := by
      rw [Semigroup.mem_center_iff.mp (hc i), hfix]
    have hgei : g i * (i.val * e) = g i := by rw [← mul_assoc, hgi, hge]
    exact isAbelianIdem_of_factor (hg i).2.2 (hegi i) (hg i).1.eq
      (hegi i).symm (by rw [hegi, CuntzRegular.central_mul_mul (hc i) (hid i), he.eq])
  refine ⟨e, he, ?_, ?_⟩
  · intro f hf hef hfe x
    apply sub_eq_zero.mp
    refine hsep _ fun c hcF => ?_
    let i : F := ⟨c, hcF⟩
    change (f * (e * x * e) - e * x * e * f) * i.val = 0
    rw [Semigroup.mem_center_iff.mp (hc i), mul_sub]
    have H (a b : R) := (CuntzRegular.central_mul_mul (hc i) (hid i)
      (a := a) (b := b)).symm
    rw [H f, H (e * x * e), H (e * x), H e x]
    have hf' := CuntzRegular.isIdempotentElem_central_mul (hc i) (hid i) hf
    have h' := hlocal i (i.val * f) hf'
      (by rw [← H, hef]) (by rw [← H, hfe]) (i.val * x)
    exact sub_eq_zero.mpr h'
  · intro r hr
    refine hsep r fun c hcF => ?_
    let i : F := ⟨c, hcF⟩
    have hrc : (r * i.val) * cov (g i) = r * i.val := by rw [hgc, mul_assoc, (hid i).eq]
    refine hcovf (g i) _ hrc fun a b => ?_
    calc
      (r * i.val) * (a * g i * b) = (r * (i.val * a * g i) * e) * b := by
        conv_lhs => rw [← hge i]
        noncomm_ring
      _ = 0 := by rw [hr, zero_mul]

end FPFHullInvariant

namespace SemiArtinianComparability

/-- A split embedding between principal summands places the source idempotent
in the two-sided ideal generated by the target idempotent. -/
theorem Embeds.mem_twoSidedIdeal_span {R : Type*} [Ring R] {e f : R} (h : Embeds e f) :
    e ∈ TwoSidedIdeal.span {f} := by
  obtain ⟨a, b, -, haf, -, -, hab⟩ := h
  have hf : f ∈ TwoSidedIdeal.span ({f} : Set R) := TwoSidedIdeal.subset_span rfl
  have hprod : a * f * b = e := by rw [haf, hab]
  rw [← hprod]
  exact (TwoSidedIdeal.span {f}).mul_mem_right _ _
    ((TwoSidedIdeal.span {f}).mul_mem_left _ _ hf)

end SemiArtinianComparability

end DartLean

end

/-! ## Two-sided cores and columns in the endomorphism quotient of an injective hull -/

section

namespace DartLean.FPFHullTrace

open MulOpposite QCNonsingular

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

/-- Maps agreeing on an essential submodule of the hull give the same class. -/
theorem eq_class_of_agree_on {D : Submodule R E} (hD : IsEssential D)
    {f g : A} (h : ∀ x ∈ D, f x = g x) : π f = π g :=
  Ideal.Quotient.eq.mpr (QCNonIBN.mem_singularIdeal.mpr
    (hD.mono (fun x hx => sub_eq_zero.mpr (h x hx))))

/-- A nonzero core element produces a nonzero projection class whose left multiples by
the multiplier image lie in the prescribed right ideal. The support hypothesis is pointwise,
so a different projection may be chosen for each translate of the core element. -/
theorem exists_column_of_mem_core (U : Submodule R E) (T : Ideal Qᵐᵒᵖ) {x : R}
    (hx : x ∈ FPFN0.core (U.comap ι)) (hx0 : x ≠ 0)
    (hsupp : ∀ y ∈ U, ∃ P : A, P y = y ∧ op (π P) ∈ T) :
    ∃ p : Q, p ≠ 0 ∧ IsIdempotentElem p ∧
      ∀ a : Rᵐᵒᵖ, op (multiplierClass hι a * p) ∈ T := by
  let L := Submodule.span R ({ι x} : Set E)
  have hxL : ι x ∈ L := Submodule.subset_span (by simp)
  have hL0 : L ≠ ⊥ := fun h =>
    hx0 (hι.injective_map (by simpa [h] using hxL))
  obtain ⟨D, hLD, -, ⟨C, hDC⟩, -⟩ :=
    exists_isCompl_isEssentialIn_of_injective hι.injective_module L
  let P := proj hDC
  have hP : IsIdempotentElem P := by
    ext y
    change P (P y) = P y
    exact proj_of_mem hDC (proj_mem hDC y)
  have hess : IsEssential (L ⊔ C) := by
    have hCC : IsEssentialIn C C := ⟨le_rfl, fun K hK hK0 => by rwa [inf_eq_right.mpr hK]⟩
    have h := hLD.sup_disjoint hCC hDC.disjoint
    rw [hDC.sup_eq_top] at h
    exact fun K hK => h.2 K le_top hK
  refine ⟨π P, ?_, hP.map π, ?_⟩
  · intro hp
    have hker := QCNonIBN.mem_singularIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    apply hker L hL0
    rw [eq_bot_iff]
    intro y hy
    exact (Submodule.mem_bot R).mpr ((proj_of_mem hDC (hLD.le hy.2)).symm.trans hy.1)
  · intro a
    have hy : ι (x * a.unop) ∈ U := FPFN0.mem_core.mp hx a.unop
    obtain ⟨F, hF, hFT⟩ := hsupp _ hy
    have hmul : π (F * (multiplier hι a * P)) = π (multiplier hι a * P) := by
      apply eq_class_of_agree_on hess
      intro y hy
      obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
      have hl' : F (multiplier hι a (P l)) = multiplier hι a (P l) := by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hl
        rw [proj_of_mem hDC (hLD.le hl), ← hr, map_smul, map_smul,
          multiplier_apply, hF]
      have hc' : P c = 0 := by
        simp [P, proj, Submodule.projectionOnto_apply_right hDC ⟨c, hc⟩]
      simpa only [mul_apply_eq_comp, map_add, hc', map_zero, add_zero] using hl'
    have hmul' : π F * (multiplierClass hι a * π P) = multiplierClass hι a * π P := by
      simp only [map_mul] at hmul
      exact hmul
    rw [← hmul', op_mul]
    exact T.mul_mem_left _ hFT

/-- The cyclic quotient is faithful when the two-sided core of its defining left
ideal is zero. -/
theorem faithfulSMul_of_core_eq_bot (K : Submodule R R) (hK : FPFN0.core K = ⊥) :
    FaithfulSMul R (R ⧸ K) := by
  refine ⟨fun {a b} h => sub_eq_zero.mp ?_⟩
  have hab : a - b ∈ FPFN0.core K := FPFN0.mem_core.mpr fun r => by
    have hr := h (Submodule.Quotient.mk r)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq] at hr
    simpa [sub_mul, smul_eq_mul] using hr
  simpa [hK] using hab

include hι

/-- If the left ideal cut out by a hull endomorphism has zero core, its quotient trace
writes the identity as a sum of terms with left factors annihilating the endomorphism class. -/
theorem exists_trace_mul_class_eq_zero_of_isEssentialIn (h79 : P_79.left R) (W : A)
    {U : Submodule R E} (hU : IsEssentialIn U (LinearMap.range W))
    (hcore : FPFN0.core (U.comap ι) = ⊥) :
    ∃ (n : ℕ) (d a : Fin n → Q), (∀ i, d i * π W = 0) ∧ ∑ i, d i * a i = 1 := by
  let K := U.comap ι
  have := faithfulSMul_of_core_eq_bot K hcore
  obtain ⟨n, a, d, hd, hsum⟩ := FPFN0.exists_sum_eq_one h79 K
  refine ⟨n, fun i => multiplierClass hι (op (d i)),
    fun i => multiplierClass hι (op (a i)), ?_, ?_⟩
  · intro i
    change π (multiplier hι (op (d i))) * π W = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, QCNonIBN.mem_singularIdeal]
    have hess := essential_inf (essential_comap W hι.essential_range)
      (isEssential_comap_of_isEssentialIn W hU (LinearMap.mem_range_self W))
    refine hess.mono ?_
    rintro y ⟨⟨r, hr⟩, hy⟩
    change multiplier hι (op (d i)) (W y) = 0
    have hKr : r ∈ K := by
      change ι r ∈ U
      rw [hr]
      exact hy
    rw [← hr, multiplier_apply, unop_op, hd i r hKr, map_zero]
  · simp only [← map_mul, ← op_mul, ← map_sum]
    change multiplierClass hι (∑ x, opAddEquiv (a x * d x)) = 1
    rw [← map_sum opAddEquiv, hsum]
    exact map_one (multiplierClass hι)

/-- The trace identity for the full inverse image of the range. -/
theorem exists_trace_mul_class_eq_zero (h79 : P_79.left R) (W : A)
    (hcore : FPFN0.core ((LinearMap.range W).comap ι) = ⊥) :
    ∃ (n : ℕ) (d a : Fin n → Q), (∀ i, d i * π W = 0) ∧ ∑ i, d i * a i = 1 :=
  exists_trace_mul_class_eq_zero_of_isEssentialIn hι h79 W (isEssentialIn_self _) hcore

/-- Every nonzero central hull endomorphism class cuts out a left ideal of the original ring
with nonzero two-sided core. -/
theorem core_ne_bot_of_class_ne_zero (h79 : P_79.left R) {W : A} (hW : π W ≠ 0)
    (hc : π W ∈ Set.center Q) :
    FPFN0.core ((LinearMap.range W).comap ι) ≠ ⊥ := by
  intro hcore
  obtain ⟨n, d, a, hd, hsum⟩ := exists_trace_mul_class_eq_zero hι h79 W hcore
  apply hW
  rw [← one_mul (π W), ← hsum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_assoc, Semigroup.mem_center_iff.mp hc (a i), ← mul_assoc, hd i, zero_mul]

end DartLean.FPFHullTrace

end

/-! ## Biregularity of the endomorphism quotient of an FPF hull -/

section

namespace DartLean.FPFHullTrace

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

private theorem of_op_mem_span {S : Type*} [Ring S] {p x : S}
    (h : op x ∈ TwoSidedIdeal.span {op p}) : x ∈ TwoSidedIdeal.span {p} := by
  apply TwoSidedIdeal.mem_op_iff.mp
  apply TwoSidedIdeal.mem_span_iff.mp h
  intro y hy
  have hpy := Set.mem_singleton_iff.mp hy
  subst y
  exact TwoSidedIdeal.mem_op_iff.mpr (TwoSidedIdeal.subset_span rfl)

include hι

/-- In the hull quotient, the central cover of an idempotent lies in the two-sided
ideal generated by that idempotent. -/
theorem mem_span_of_centralCover (h79 : P_79.left R) {p e : Qᵐᵒᵖ}
    (hp : IsIdempotentElem p) (he : IsIdempotentElem e) (hec : e ∈ Set.center Qᵐᵒᵖ)
    (hep : e * p = p)
    (hfaith : ∀ c : Qᵐᵒᵖ, c * e = c → (∀ a b, c * (a * p * b) = 0) → c = 0) :
    e ∈ TwoSidedIdeal.span {p} := by
  classical
  let S := (multiplierClass hι).range.op
  let k := e - p
  have hecomm := Semigroup.mem_center_iff.mp hec
  have hpe : p * e = p := (hecomm p).trans hep
  have hk : IsIdempotentElem k := by
    change (e - p) * (e - p) = e - p
    rw [sub_mul, mul_sub, mul_sub, he.eq, hep, hpe, hp.eq]
    abel
  have hpk : p * k = 0 := by simp [k, mul_sub, hpe, hp.eq]
  have hkp : k * p = 0 := by simp [k, sub_mul, hep, hp.eq]
  have hke : k * e = k := by simp [k, sub_mul, hpe, he.eq]
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  have hcs := InjectiveEndQuotient.isCSRing_op hι.injective_module
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  obtain ⟨v', hv', hv'k, hv's, hmax⟩ := FPFHullInvariant.exists_greatest_invariant hns hcs S hk
  let v := k * v'
  have hv'fix := (TauCeti.mem_span_singleton_iff_mul_eq_self hk).mp
    (hv'k (Ideal.mem_span_singleton_self v'))
  have hvk : v * k = v := by simp [v, mul_assoc, hv'fix]
  have hkv : k * v = v := by rw [show k * v = (k * k) * v' by simp [v, mul_assoc], hk.eq]
  have hv : IsIdempotentElem v := by
    change k * v' * (k * v') = k * v'
    rw [show k * v' * (k * v') = k * (v' * k) * v' by noncomm_ring, hv'fix,
      mul_assoc, hv'.eq]
  have hV : (Ideal.span {v} : Ideal Qᵐᵒᵖ) = Ideal.span {v'} := by
    apply le_antisymm
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self v')))
    · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr _)
      apply (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mpr
      change v' * (k * v') = v'
      rw [← mul_assoc, hv'fix, hv'.eq]
  have hpv : p * v = 0 := by simp [v, ← mul_assoc, hpk]
  have hvp : v * p = 0 := by rw [← hvk, mul_assoc, hkp, mul_zero]
  let w := k - v
  have hw : IsIdempotentElem w := by
    change (k - v) * (k - v) = k - v
    rw [sub_mul, mul_sub k k v, mul_sub v k v, hk.eq, hkv, hvk, hv.eq]
    abel
  have hwk : w * k = w := by simp [w, sub_mul, hk.eq, hvk]
  have hwv : w * v = 0 := by simp [w, sub_mul, hkv, hv.eq]
  have hvw : v * w = 0 := by simp [w, mul_sub, hvk, hv.eq]
  have hsum : e = p + v + w := by dsimp [w, k]; abel
  have hzero (f : Qᵐᵒᵖ) (hfc : f ∈ Set.center Qᵐᵒᵖ)
      (hf : f ∈ (Ideal.span {v} : Ideal Qᵐᵒᵖ)) : f = 0 := by
    have hff := (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mp hf
    apply hfaith f
    · rw [← hff, mul_assoc, ← hvk, mul_assoc, hke]
    · have hfp : f * p = 0 := by rw [← hff, mul_assoc, hvp, mul_zero]
      have hfc' := Semigroup.mem_center_iff.mp hfc
      intro a b
      rw [← mul_assoc, ← mul_assoc, ← hfc' a, mul_assoc a, hfp, mul_zero, zero_mul]
  have hVzero (f : Qᵐᵒᵖ) (hfc : f ∈ Set.center Qᵐᵒᵖ)
      (hf : f ∈ TwoSidedIdeal.span {v}) : f = 0 := by
    apply hzero f hfc
    have hT (s : Rᵐᵒᵖ) : op (multiplierClass hι s * v.unop) ∈ (Ideal.span {v} : Ideal Qᵐᵒᵖ) := by
      rw [op_mul, op_unop, hV]
      exact hv's _ (hV ▸ Ideal.mem_span_singleton_self v) _ ⟨s, rfl⟩
    exact central_mem_right_ideal hι h79 _ hT (unop_mem_center_iff.mpr hfc)
      (of_op_mem_span (show op f.unop ∈ TwoSidedIdeal.span {op v.unop} by
        rw [op_unop, op_unop]; exact hf))
  obtain ⟨W₀, hW₀⟩ := Ideal.Quotient.mk_surjective w.unop
  obtain ⟨W, hW, hWπ⟩ := InjectiveEndQuotient.lift_idempotent hι.injective_module W₀
    (hW₀.symm ▸ (show IsIdempotentElem w.unop from congrArg unop hw.eq))
  have hWπ' : op (π W) = w := by rw [hWπ, hW₀, op_unop]
  have hcore : FPFN0.core ((LinearMap.range W).comap ι) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hx0
    have hx0' : x ≠ 0 := fun h => hx0 (h ▸ TwoSidedIdeal.zero_mem _)
    obtain ⟨q, hq0, -, hq⟩ := exists_column_of_mem_core hι (LinearMap.range W)
      (Ideal.span {w}) hx hx0' (by
        rintro _ ⟨y, rfl⟩
        exact ⟨W, congrArg (fun f : A => f y) hW.eq,
          hWπ'.symm ▸ Ideal.mem_span_singleton_self w⟩)
    let T : Ideal Qᵐᵒᵖ := Ideal.span (Set.range fun s : Rᵐᵒᵖ => op (multiplierClass hι s * q))
    have hTw : T ≤ Ideal.span {w} := Ideal.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hq s)
    have hTk : T ≤ Ideal.span {k} := hTw.trans
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        ((TauCeti.mem_span_singleton_iff_mul_eq_self hk).mpr hwk)))
    have hTs : ∀ y ∈ T, ∀ s ∈ S, y * s ∈ T := by
      intro y hy s hs
      obtain ⟨r, hr⟩ : ∃ r : Rᵐᵒᵖ, multiplierClass hι r = s.unop := hs
      have hrs : op (multiplierClass hι r) = s := by rw [hr, op_unop]
      rw [← hrs]
      refine Submodule.span_induction (p := fun y _ => y * op (multiplierClass hι r) ∈ T)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a, rfl⟩
        rw [← op_mul, ← mul_assoc, ← map_mul]
        exact Ideal.subset_span ⟨r * a, rfl⟩
      · simp
      · intro a b _ _ ha hb
        rw [add_mul]
        exact T.add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_mul, mul_assoc]
        exact T.mul_mem_left _ hb
    have hqT : op q ∈ T := by
      apply Ideal.subset_span
      exact ⟨1, by simp only [map_one, one_mul]⟩
    have hqv := (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mp
      (hV.symm ▸ hmax T hTk hTs hqT)
    have hqw := (TauCeti.mem_span_singleton_iff_mul_eq_self hw).mp (hTw hqT)
    apply hq0
    apply op_injective
    rw [op_zero, ← hqw, ← hqv, mul_assoc, hvw, mul_zero]
  obtain ⟨n, d, a, hd, htr⟩ := exists_trace_mul_class_eq_zero hι h79 W hcore
  have hdw (i : Fin n) : w * op (d i) = 0 := by
    rw [← hWπ', ← op_mul, hd, op_zero]
  have htr' : ∑ i, op (a i) * op (d i) = (1 : Qᵐᵒᵖ) := by
    change ∑ i, opAddEquiv (d i * a i) = 1
    rw [← map_sum, htr]
    rfl
  have hE (c : Qᵐᵒᵖ) (hc : c ∈ Set.center Qᵐᵒᵖ) (I : TwoSidedIdeal Qᵐᵒᵖ)
      (hpI : c * p ∈ I) (hvI : c * v ∈ I) : c * e ∈ I := by
    have hcc := Semigroup.mem_center_iff.mp hc
    have hetr : c * e = ∑ i, op (a i) * (c * (p + v)) * op (d i) := by
      calc
        c * e = (c * e) * (∑ i, op (a i) * op (d i)) := by rw [htr', mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hsplit : e * op (d i) = (p + v) * op (d i) := by
            rw [hsum, add_mul, hdw, add_zero]
          calc
            (c * e) * (op (a i) * op (d i)) = op (a i) * (c * (e * op (d i))) := by
              rw [← mul_assoc, mul_assoc c, ← hecomm, ← mul_assoc c, ← hcc, mul_assoc, mul_assoc]
            _ = _ := by rw [hsplit]; noncomm_ring
    rw [hetr]
    apply sum_mem
    intro i _
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (by rw [mul_add]; exact I.add_mem hpI hvI))
  have hdis : Disjoint (Ideal.span {p} : Ideal Qᵐᵒᵖ) (Ideal.span {v}) := by
    rw [Submodule.disjoint_def]
    intro x hxp hxv
    have hp' := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp hxp
    have hv' := (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mp hxv
    rw [← hp', ← hv', mul_assoc, hvp, mul_zero]
  obtain ⟨u, -, huc, hu1, hu2⟩ :=
    CuntzRegular.exists_central_comparison hreg hcs hns hp hv hdis
  let Ip := TwoSidedIdeal.span ({p} : Set Qᵐᵒᵖ)
  let Iv := TwoSidedIdeal.span ({v} : Set Qᵐᵒᵖ)
  have hup : (1 - u) * p ∈ Iv := by
    apply TwoSidedIdeal.mem_span_iff.mp hu1.mem_twoSidedIdeal_span
    exact Set.singleton_subset_iff.mpr (Iv.mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl))
  have huv : u * v ∈ Ip := by
    apply TwoSidedIdeal.mem_span_iff.mp hu2.mem_twoSidedIdeal_span
    exact Set.singleton_subset_iff.mpr (Ip.mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl))
  have hu1c : 1 - u ∈ Set.center Qᵐᵒᵖ := one_sub_mem_center huc
  have hz : (1 - u) * e = 0 := hVzero _ ((Subring.center _).mul_mem hu1c hec)
    (hE _ hu1c Iv hup (Iv.mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl)))
  have he1 : u * e = e := by simpa [sub_mul, sub_eq_zero, eq_comm] using hz
  rw [← he1]
  exact hE _ huc Ip (Ip.mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl)) huv

/-- Every element of the hull quotient has a central support in its generated ideal. -/
theorem exists_central_support (h79 : P_79.left R) (x : Q) :
    ∃ c : Q, IsIdempotentElem c ∧ c ∈ Set.center Q ∧
      c * x = x ∧ c ∈ TwoSidedIdeal.span {x} := by
  have hregQ := InjectiveEndQuotient.regular hι.injective_module
  obtain ⟨y, hy⟩ := hregQ x
  let p := x * y
  have hp : IsIdempotentElem p := by
    change x * y * (x * y) = x * y
    rw [← mul_assoc, ← hy]
  have hpx : p * x = x := hy.symm
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ := (P_14.symmetric_iff Q).mp hregQ
  obtain ⟨e, he, hec, hep, -, hfaith⟩ := exists_centralCover
    (isSemiprime_of_isVonNeumannRegular hreg)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
    (InjectiveEndQuotient.isCSRing_op hι.injective_module) (op p)
  have hec' := unop_mem_center_iff.mpr hec
  have hep' : e.unop * p = p :=
    (Semigroup.mem_center_iff.mp hec' p).symm.trans (congrArg unop hep)
  have hm := mem_span_of_centralCover hι h79 (congrArg op hp.eq) he hec hep hfaith
  refine ⟨e.unop, congrArg unop he.eq, hec', ?_, ?_⟩
  · rw [← hpx, ← mul_assoc, hep']
  · apply TwoSidedIdeal.mem_span_iff.mp
      (of_op_mem_span (show op e.unop ∈ TwoSidedIdeal.span {op p} by rwa [op_unop]))
    exact Set.singleton_subset_iff.mpr
      ((TwoSidedIdeal.span {x}).mul_mem_right _ _ (TwoSidedIdeal.subset_span rfl))

end DartLean.FPFHullTrace

end
