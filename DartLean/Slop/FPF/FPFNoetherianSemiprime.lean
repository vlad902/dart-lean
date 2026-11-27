module

public import DartLean.Slop.FPF.FPFSemiprimeGoldie
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.RingProperties.P_11.Meta
public import DartLean.Slop.RingProperties.P_64.Meta
public import DartLean.Slop.RingProperties.P_38.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime Noetherian FPF rings (Faticoni 1985, Thm 2.4, semiprime half)

A ring that is semiprime, Noetherian on both sides and FPF on both sides is a finite product of
prime rings, each again Noetherian and FPF on both sides; each factor is hereditary on both sides
(`FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime`), hence so is the ring.

* `FPFNoetherianSemiprime.prime_of_directlyIrreducible` — directly irreducible ∧ semiprime ∧
  FPF ∧ Noetherian ⟹ prime.  This is Faith–Page 3.4(1) (`FPFGoldie.P_9_of_fpf_of_P_38`), which
  needs only *left* FPF and no chain condition; the two-sided Noetherian hypotheses are carried
  only to match the statement of Faticoni's Theorem 2.4.
* `FPFNoetherianSemiprime.P_79_left_corner` — left FPF passes to the factor ring `eRe = Re` at
  a central idempotent `e` (an `eRe`-module `M` gives the faithful `R`-module `M × R ⧸ Re`).
* `FPFNoetherianSemiprime.exists_blocks` — a left Noetherian ring has a complete orthogonal finite
  family of nonzero central idempotents whose corners are directly irreducible (well-founded
  induction on the left ideal `R (1 - e)`).
* `FPFNoetherianSemiprime.hereditary_of_fpf_noetherian_semiprime` — the main theorem (T_100549).
-/

namespace FPFNoetherianSemiprime

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Directly irreducible ⟹ prime** for a semiprime ring that is FPF and Noetherian on both
sides (Faith–Page 3.4(1); the Noetherian and right FPF hypotheses are not used). -/
theorem prime_of_directlyIrreducible (h38 : P_38 R) (hsp : P_11 R) (hl : P_79.{u}.left R)
    (_hr : P_79.{u}.right R) (_hNl : P_64.left R) (_hNr : P_64.right R) : P_9 R :=
  FPFGoldie.P_9_of_fpf_of_P_38 hsp hl h38

section Central

variable {e : R} (he : IsIdempotentElem e) (hc : e ∈ Set.center R)
include he hc

/-- **Left FPF passes to the factor ring `eRe` at a central idempotent `e`.**  For a f.g.
faithful `eRe`-module `M`, the `R`-module `M × R ⧸ Re` (with `r` acting on `M` as `e r`) is f.g.
and faithful; a surjection `(M × R ⧸ Re)ⁿ ↠ R` composed with `x ↦ e x` restricts to a surjection
`Mⁿ ↠ eRe`, because `e` kills `R ⧸ Re`. -/
theorem P_79_left_corner (h : P_79.{u}.left R) : P_79.{u}.left he.Corner := by
  intro M _ _ hfin hfaith
  let π : R →+* he.Corner := PIRegularSI.cproj he hc
  let _ : Module R M := Module.compHom M π
  have hsm : ∀ (r : R) (m : M), r • m = π r • m := fun _ _ => rfl
  have hcorner : ∀ (c : he.Corner) (m : M), c • m = (c.val : R) • m := fun c m => by
    rw [hsm, PIRegularSI.cproj_corner]
  let I : Submodule R R := Submodule.span R {e}
  have hemem : ∀ x : R, e * x ∈ I := fun x => by
    rw [← Semigroup.mem_center_iff.mp hc x]
    exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
  have hfinM : Module.Finite R M := by
    obtain ⟨s, hs⟩ := hfin.fg_top
    refine ⟨⟨s, ?_⟩⟩
    let S' : Submodule he.Corner M :=
      { carrier := Submodule.span R (s : Set M)
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun c x hx => by
          change c • x ∈ Submodule.span R (s : Set M)
          rw [hcorner]
          exact Submodule.smul_mem _ _ hx }
    have hle : Submodule.span he.Corner (s : Set M) ≤ S' :=
      Submodule.span_le.mpr fun x hx => Submodule.subset_span hx
    rw [hs] at hle
    exact eq_top_iff.mpr fun x _ => hle trivial
  have hfaithN : FaithfulSMul R (M × (R ⧸ I)) := by
    refine ⟨fun {r₁ r₂} h12 => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hr : ∀ n : M × (R ⧸ I), r • n = 0 := fun n => by rw [sub_smul, h12, sub_self]
    have h1 : e * r = 0 := by
      have hπ : π r = 0 := by
        refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => ?_
        have := congrArg Prod.fst (hr (m, 0))
        exact (by simpa [hsm] using this : π r • m = 0).trans (zero_smul he.Corner m).symm
      exact congrArg Subtype.val hπ
    have h2 : r ∈ I := by
      have := congrArg Prod.snd (hr (0, Submodule.Quotient.mk 1))
      simp only [Prod.smul_snd, Prod.snd_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        mul_one, Submodule.Quotient.mk_eq_zero] at this
      exact this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h2
    have hre : r * e = r := by rw [← ha, smul_eq_mul, mul_assoc, he.eq]
    rw [← hre, Semigroup.mem_center_iff.mp hc r, h1]
  obtain ⟨n, φ, hφ⟩ := h (M × (R ⧸ I)) inferInstance hfaithN
  -- `φ` restricted to the `M`-coordinates.
  let φ₀ : (Fin n → M) →ₗ[R] R :=
    φ.comp (LinearMap.pi fun k => (LinearMap.inl R M (R ⧸ I)).comp (LinearMap.proj k))
  have hφ₀ : ∀ v : Fin n → M, φ₀ v = φ (fun k => (v k, 0)) := fun _ => rfl
  let ψ : (Fin n → M) →ₗ[he.Corner] he.Corner :=
    { toFun := fun v => π (φ₀ v)
      map_add' := fun v w => by rw [map_add, map_add]
      map_smul' := fun c v => by
        have hcv : c • v = (c.val : R) • v := funext fun k => hcorner c (v k)
        rw [hcv, map_smul, smul_eq_mul, map_mul, PIRegularSI.cproj_corner]
        rfl }
  refine ⟨n, ψ, fun c => ?_⟩
  obtain ⟨w, hw⟩ := hφ c.val
  refine ⟨fun k => (w k).1, ?_⟩
  have hsplit : φ w = φ (fun k => ((w k).1, 0)) + φ (fun k => ((0 : M), (w k).2)) := by
    rw [← map_add]
    congr 1
    funext k
    exact Prod.ext (by simp) (by simp)
  have hkill : e • (fun k => ((0 : M), (w k).2)) = 0 := funext fun k => by
    refine Prod.ext (by simp) ?_
    change e • (w k).2 = 0
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective I (w k).2
    rw [← hx, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hemem x
  have hzero : π (φ (fun k => ((0 : M), (w k).2))) = 0 := Subtype.ext <| by
    change e * φ _ = 0
    rw [← smul_eq_mul, ← map_smul, hkill, map_zero]
  change π (φ₀ _) = c
  rw [hφ₀]
  have : φ (fun k => ((w k).1, 0)) = c.val - φ (fun k => ((0 : M), (w k).2)) := by
    rw [← hw, hsplit, add_sub_cancel_right]
  rw [this, map_sub, hzero, sub_zero, PIRegularSI.cproj_corner]

omit he in
theorem op_center : op e ∈ Set.center Rᵐᵒᵖ := by
  rw [Semigroup.mem_center_iff]
  intro x
  apply MulOpposite.unop_injective
  simp [Semigroup.mem_center_iff.mp hc (unop x)]

/-- Right FPF passes to the factor ring at a central idempotent. -/
theorem P_79_right_corner (h : P_79.{u}.right R) : P_79.{u}.right he.Corner :=
  P_79.well_defined (opCornerEquiv' he (DartLean.RingRelationMeta.idemOp he)).symm
    (P_79_left_corner (DartLean.RingRelationMeta.idemOp he) (op_center hc) h)

omit hc in
/-- Right Noetherian passes to every corner. -/
theorem P_64_right_corner (h : P_64.right R) : P_64.right he.Corner :=
  P_64.well_defined (opCornerEquiv' he (DartLean.RingRelationMeta.idemOp he)).symm (MP_7_P_64 (DartLean.RingRelationMeta.idemOp he) h)

/-- A central idempotent of the corner `eRe` (`e` central) is a central idempotent of `R`. -/
theorem val_mem_center (q : he.Corner) (hq : ∀ x : he.Corner, q * x = x * q) :
    q.val ∈ Set.center R := by
  rw [Semigroup.mem_center_iff]
  intro x
  let π : R →+* he.Corner := PIRegularSI.cproj he hc
  have h1 := congrArg Subtype.val (hq (π x))
  change q.val * (e * x) = e * x * q.val at h1
  have hqe : q.val * e = q.val := Corner.val_mul he q
  have heq : e * q.val = q.val := Corner.mul_val he q
  calc x * q.val = x * (e * q.val) := by rw [heq]
    _ = e * x * q.val := by rw [← mul_assoc, Semigroup.mem_center_iff.mp hc x]
    _ = q.val * (e * x) := h1.symm
    _ = q.val * x := by rw [← mul_assoc, hqe]

/-- The corner at a central idempotent `e` is directly irreducible as soon as every central
idempotent `c` of `R` has `c e ∈ {0, e}`. -/
theorem P_38_corner
    (hblock : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c * e = 0 ∨ c * e = e) :
    P_38 he.Corner := by
  intro q hq hqc
  have hqe : q.val * e = q.val := Corner.val_mul he q
  have hqi : IsIdempotentElem q.val := congrArg Subtype.val hq
  rcases hblock q.val hqi (val_mem_center he hc q hqc) with h0 | h1
  · exact Or.inl (Subtype.ext (by rw [← hqe, h0]; rfl))
  · exact Or.inr (Subtype.ext (by rw [← hqe, h1]; rfl))

end Central

/-- The block property of a central idempotent: every central idempotent `c` has `c x ∈ {0, x}`. -/
def IsBlock (x : R) : Prop :=
  IsIdempotentElem x ∧ x ∈ Set.center R ∧ x ≠ 0 ∧
    ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c * x = 0 ∨ c * x = x

/-- A map to a left Noetherian ring that detects nonzero idempotents gives a finite
orthogonal decomposition of each central idempotent into blocks. -/
theorem exists_blocks_le_of_ringHom {S : Type*} [Ring S] [IsNoetherianRing S]
    (φ : R →+* S) (hφ : ∀ x, IsIdempotentElem x → φ x = 0 → x = 0)
    (e : R) (he : IsIdempotentElem e) (hc : e ∈ Set.center R) :
    ∃ s : Finset R, (∀ x ∈ s, IsBlock x ∧ x * e = x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x * y = 0) ∧ ∑ x ∈ s, x = e := by
  classical
  let measure (e : R) := Submodule.span S ({φ (1 - e)} : Set S)
  have hwf : WellFounded (InvImage (· > ·) measure) :=
    InvImage.wf _ wellFounded_gt
  induction e using hwf.induction with
  | _ e ih =>
  by_cases h0 : e = 0
  · exact ⟨∅, by simp, by simp, by simp [h0]⟩
  by_cases hb : ∀ c : R, IsIdempotentElem c → c ∈ Set.center R → c * e = 0 ∨ c * e = e
  · exact ⟨{e}, by simpa using ⟨⟨he, hc, h0, hb⟩, he.eq⟩, by simp, by simp⟩
  push Not at hb
  obtain ⟨c, hci, hcc, hf0, hfe⟩ := hb
  have cm : ∀ {a : R}, a ∈ Set.center R → ∀ x : R, a * x = x * a :=
    fun ha x => (Semigroup.mem_center_iff.mp ha x).symm
  set f := c * e with hfdef
  set g := e - c * e with hgdef
  have hfc : f ∈ Set.center R := Set.mul_mem_center hcc hc
  have hgc : g ∈ Set.center R := Semigroup.mem_center_iff.mpr fun x => by
    rw [hgdef, ← hfdef, sub_mul, mul_sub, cm hc, cm hfc]
  have hfe' : f * e = f := by rw [hfdef, mul_assoc, he.eq]
  have hef : e * f = f := by rw [cm hc, hfe']
  have hfi : IsIdempotentElem f := by
    rw [IsIdempotentElem, hfdef, mul_assoc, ← mul_assoc e c e, ← cm hcc e, mul_assoc, he.eq,
      ← mul_assoc, hci.eq]
  have hgi : IsIdempotentElem g := by
    rw [IsIdempotentElem, hgdef, sub_mul, mul_sub, mul_sub, he.eq, ← hfdef, hef, hfe', hfi.eq]
    abel
  have hge : g * e = g := by rw [hgdef, sub_mul, he.eq, ← hfdef, hfe']
  have hfg : f * g = 0 := by rw [hgdef, mul_sub, ← hfdef, hfe', hfi.eq, sub_self]
  have hgf : g * f = 0 := by rw [cm hgc, hfg]
  have hg0 : g ≠ 0 := fun h => hfe (by rw [hgdef, sub_eq_zero] at h; exact h.symm)
  have hsum : f + g = e := by rw [hgdef]; abel
  have hlt : ∀ x : R, IsIdempotentElem x → x * e = x → x ≠ e → measure e < measure x := by
    intro x hxi hx hxe
    refine lt_of_le_of_ne (Submodule.span_le.mpr ?_) fun heq => ?_
    · rw [Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨φ (1 - e), ?_⟩
      rw [smul_eq_mul, ← map_mul, mul_sub, mul_one, sub_mul, one_mul, cm hc x, hx, sub_self, sub_zero]
    · have hmem : φ (1 - x) ∈ measure e := heq ▸ Submodule.mem_span_singleton_self _
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      have ha' := congrArg (· * φ e) ha
      simp only [smul_eq_mul, mul_assoc, ← map_mul, sub_mul, one_mul, he.eq, sub_self, map_zero,
        mul_zero, hx] at ha'
      have hid : IsIdempotentElem (e - x) := by
        rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, he.eq, cm hc x, hx, hxi.eq, sub_self,
          sub_zero]
      exact hxe (sub_eq_zero.mp (hφ _ hid ha'.symm)).symm
  obtain ⟨sf, hsf1, hsf2, hsf3⟩ := ih f (hlt f hfi hfe' hfe) hfi hfc
  have hge' : g ≠ e := fun h => hf0 (by rw [h] at hsum; simpa using hsum)
  obtain ⟨sg, hsg1, hsg2, hsg3⟩ := ih g (hlt g hgi hge hge') hgi hgc
  have hfx : ∀ x ∈ sf, x * g = 0 := fun x hx => by
    rw [← (hsf1 x hx).2, mul_assoc, hfg, mul_zero]
  have hgx : ∀ x ∈ sg, x * f = 0 := fun x hx => by
    rw [← (hsg1 x hx).2, mul_assoc, hgf, mul_zero]
  have hdisj : Disjoint sf sg := Finset.disjoint_left.mpr fun x hxf hxg =>
    (hsf1 x hxf).1.2.2.1 (by have := hfx x hxf; rwa [(hsg1 x hxg).2] at this)
  refine ⟨sf ∪ sg, fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨(hsf1 x hx).1, by rw [← (hsf1 x hx).2, mul_assoc, hfe']⟩
    · exact ⟨(hsg1 x hx).1, by rw [← (hsg1 x hx).2, mul_assoc, hge]⟩
  · rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hsf2 x hx y hy hxy
    · rw [← (hsg1 y hy).2, ← cm hgc y, ← mul_assoc, hfx x hx, zero_mul]
    · rw [← (hsf1 y hy).2, ← cm hfc y, ← mul_assoc, hgx x hx, zero_mul]
    · exact hsg2 x hx y hy hxy
  · rw [Finset.sum_union hdisj, hsf3, hsg3, hsum]

/-- Every central idempotent of a left Noetherian ring is a finite orthogonal sum of blocks. -/
theorem exists_blocks_le [IsNoetherianRing R] (e : R) (he : IsIdempotentElem e)
    (hc : e ∈ Set.center R) :
    ∃ s : Finset R, (∀ x ∈ s, IsBlock x ∧ x * e = x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x * y = 0) ∧ ∑ x ∈ s, x = e :=
  exists_blocks_le_of_ringHom (RingHom.id R) (fun _ _ h => h) e he hc


/-- **Left hereditary half of T_100549.** -/
theorem P_70_left_of_fpf_noetherian_semiprime (hl : P_79.{u}.left R) (hr : P_79.{u}.right R)
    (hNl : P_64.left R) (hNr : P_64.right R) (hsp : P_11 R) : P_70.left R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fun I => FPFNoetherianPrime.projective_of_subsingleton I
  have : IsNoetherianRing R := hNl
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_blocks_le (1 : R) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem := fun i => (hs1 i i.property).1.1
      ortho := fun i j hij => hs2 i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hs3 }
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hs, Finset.sum_empty] at hs3
    exact zero_ne_one hs3
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  have hcorner : ∀ i : s, P_70.left (hco.idem i).Corner := fun i => by
    have hb := (hs1 i i.property).1
    have hic := hb.2.1
    have h38 := P_38_corner (hco.idem i) hic hb.2.2.2
    have hcl := P_79_left_corner (hco.idem i) hic hl
    have hcr := P_79_right_corner (hco.idem i) hic hr
    have hnl := MP_7_P_64 (hco.idem i) hNl
    have hnr := P_64_right_corner (hco.idem i) hNr
    have hsp' := MP_7_P_11 (hco.idem i) hsp
    exact (FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime hcl hcr hnl hnr
      (prime_of_directlyIrreducible h38 hsp' hcl hcr hnl hnr)).1
  exact P_70.well_defined Φ.symm (MP_5_P_70 _ hcorner)

/-- **T_100549 (Faticoni 1985, Thm 2.4, semiprime half).**  A semiprime ring that is FPF and
Noetherian on both sides is hereditary on both sides. -/
theorem hereditary_of_fpf_noetherian_semiprime (hl : P_79.{u}.left R) (hr : P_79.{u}.right R)
    (hNl : P_64.left R) (hNr : P_64.right R) (hsp : P_11 R) : P_70.left R ∧ P_70.right R :=
  ⟨P_70_left_of_fpf_noetherian_semiprime hl hr hNl hNr hsp,
    P_70_left_of_fpf_noetherian_semiprime (R := Rᵐᵒᵖ) hr
      (P_79.well_defined (RingEquiv.opOp R) hl) hNr
      (P_64.well_defined (RingEquiv.opOp R) hNl) (P_11.symmetric hsp)⟩

end FPFNoetherianSemiprime

end DartLean
