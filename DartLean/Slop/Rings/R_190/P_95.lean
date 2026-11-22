module

public import DartLean.Slop.Rings.R_190.Degree
public import DartLean.Slop.RingProperties.P_95.Def

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

namespace R_190

/-- Normal-form indices of words ending in `a` (`δ = false`). -/
def Sf (prm : R_190.Param) : Set (Idx190 prm) := {ω | ∃ ε l s, ω = some (ε, l, false, s)}

/-- Normal forms supported on words ending in `a`. -/
noncomputable def Vf (prm : R_190.Param) : Submodule ℚ (W190 prm) := Finsupp.supported (RatFunc ℚ) ℚ (Sf prm)

/-- Append `b` to a word: `δ ↦ true`. -/
def flip (prm : R_190.Param) : Idx190 prm → Idx190 prm
  | none => none
  | some (ε, l, _, s) => some (ε, l, true, s)

/-- Right multiplication by `b` on words ending in `a`, read on normal forms. -/
noncomputable def Ψ (prm : R_190.Param) : W190 prm →ₗ[ℚ] (W190 prm) := Finsupp.lmapDomain (RatFunc ℚ) ℚ (flip prm)

theorem Ψ_single (ω : Idx190 prm) (c : RatFunc ℚ) :
    Ψ prm (Finsupp.single ω c) = Finsupp.single (flip prm ω) c := Finsupp.mapDomain_single

theorem single_mem_Vf (ε : Bool) (l : GL190) (s : SIdx190 prm) (c : RatFunc ℚ) :
    Finsupp.single (some (ε, l, false, s)) c ∈ Vf prm :=
  Finsupp.single_mem_supported ℚ c ⟨ε, l, s, rfl⟩

/-- The invariance-and-commutation property of an operator. -/
def Good (φ : W190 prm →ₗ[ℚ] (W190 prm)) : Prop := ∀ w ∈ Vf prm, φ w ∈ Vf prm ∧ Ψ prm (φ w) = φ (Ψ prm w)

theorem good_of_single {φ : W190 prm →ₗ[ℚ] (W190 prm)}
    (h : ∀ ε l s c, φ (Finsupp.single (some (ε, l, false, s)) c) ∈ Vf prm ∧
      Ψ prm (φ (Finsupp.single (some (ε, l, false, s)) c))
        = φ (Ψ prm (Finsupp.single (some (ε, l, false, s)) c))) : Good φ := by
  intro w hw
  have hw' := (Finsupp.mem_supported' ℚ w).mp hw
  rw [← Finsupp.sum_single w, Finsupp.sum]
  simp only [map_sum]
  constructor
  · refine Submodule.sum_mem _ fun ω hω => ?_
    obtain ⟨ε, l, s, rfl⟩ : ω ∈ Sf prm := by
      by_contra hc; exact (Finsupp.mem_support_iff.mp hω) (hw' ω hc)
    exact (h ε l s _).1
  · refine Finset.sum_congr rfl fun ω hω => ?_
    obtain ⟨ε, l, s, rfl⟩ : ω ∈ Sf prm := by
      by_contra hc; exact (Finsupp.mem_support_iff.mp hω) (hw' ω hc)
    exact (h ε l s _).2

theorem good_alpha (prm : R_190.Param) : Good (alphaOp190 prm) := by
  refine good_of_single fun ε l s c => ?_
  cases ε
  · rw [alphaOp_false_190, Ψ_single, Ψ_single, flip, flip, alphaOp_false_190]
    exact ⟨single_mem_Vf _ _ _ _, rfl⟩
  · rw [alphaOp_true_190, Ψ_single, flip, alphaOp_true_190, map_zero]
    exact ⟨Submodule.zero_mem _, rfl⟩

theorem Ψ_consW (j : ℕ) (l : GL190) (s : SIdx190 prm) :
    Ψ prm (consW190 j l false s) = consW190 j l true s := by
  classical
  rw [consW190, consW190]
  split_ifs with h
  · rw [Ψ_single]; rfl
  · exact map_zero _

theorem consW_mem_Vf (j : ℕ) (l : GL190) (s : SIdx190 prm) : consW190 j l false s ∈ Vf prm := by
  classical
  rw [consW190]
  split_ifs with h
  · exact single_mem_Vf _ _ _ _
  · exact Submodule.zero_mem _

theorem good_beta (prm : R_190.Param) : Good (betaOp190 prm) := by
  refine good_of_single fun ε l s c => ?_
  cases ε
  · rw [betaOp_false_190, Ψ_single, flip, betaOp_false_190, map_zero]
    exact ⟨Submodule.zero_mem _, rfl⟩
  · rw [betaOp_true_190, Ψ_single, flip, betaOp_true_190, map_lsumOf190]
    refine ⟨lsumOf190_mem (fun t => ?_) c, ?_⟩
    · rcases blockIdx190 t with _ | j
      · exact Submodule.zero_mem _
      · exact consW_mem_Vf j l s
    · refine congrArg (fun g => lsumOf190 g c) (funext fun t => ?_)
      rcases blockIdx190 t with _ | j
      · exact map_zero _
      · exact Ψ_consW j l s

theorem good_scal (prm : R_190.Param) (e : RatFunc ℚ) : Good (scalOp190 prm e) := by
  refine good_of_single fun ε l s c => ?_
  change e • Finsupp.single _ c ∈ Vf prm ∧ Ψ prm (e • Finsupp.single _ c) = e • Ψ prm (Finsupp.single _ c)
  rw [Finsupp.smul_single, Ψ_single, Ψ_single, Finsupp.smul_single]
  exact ⟨single_mem_Vf _ _ _ _, rfl⟩

/-- The subring of elements whose action is `Good`. -/
noncomputable def goodSub (prm : R_190.Param) : Subring (R_190 prm) where
  carrier := {x | Good (rhoR_190 prm x)}
  mul_mem' {x y} hx hy w hw := by
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    obtain ⟨h1, h2⟩ := hy w hw
    obtain ⟨h3, h4⟩ := hx _ h1
    exact ⟨h3, by rw [h4, h2]⟩
  one_mem' w hw := by rw [map_one]; exact ⟨hw, rfl⟩
  add_mem' {x y} hx hy w hw := by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
    exact ⟨add_mem (hx w hw).1 (hy w hw).1, by rw [(hx w hw).2, (hy w hw).2]⟩
  zero_mem' w _ := by rw [map_zero]; exact ⟨Submodule.zero_mem _, by simp⟩
  neg_mem' {x} hx w hw := by
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    exact ⟨neg_mem (hx w hw).1, by rw [(hx w hw).2]⟩

theorem good_rhoR (x : (R_190 prm)) : Good (rhoR_190 prm x) := by
  have h : goodSub prm = ⊤ := by
    rw [eq_top_iff, ← R_190_gen, Subring.closure_le]
    rintro x (⟨e, rfl⟩ | hx)
    · change Good (rhoR_190 prm (ιR_190 prm e)); rw [rhoR_190_ιR]; exact good_scal prm e
    · rcases hx with rfl | rfl
      · change Good (rhoR_190 prm (a_R190 prm)); rw [rhoR_190_a]; exact good_alpha prm
      · change Good (rhoR_190 prm (b_R190 prm)); rw [rhoR_190_b]; exact good_beta prm
  have hx : x ∈ goodSub prm := by rw [h]; trivial
  exact hx

theorem evL_ab (prm : R_190.Param) : evL_190 prm (a_R190 prm * b_R190 prm)
    = Finsupp.single (some (true, nilGL190, true, one_S190 prm)) 1 := by
  have h := evL_word_true_190 nilGL190 true (one_S190 prm)
  have heq : core_190 prm 1 nilGL190.val (cond true 1 0) * ιR_190 prm ((one_S190 prm : SIdx190 prm) : RatFunc ℚ)
      = a_R190 prm * b_R190 prm := by
    rw [show ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) = 1 from rfl, map_one, mul_one]
    simp [core_190, coreProd_190, nilGL190]
  rwa [heq] at h

/-- **`l(ab) = l(a)`**: right multiplication by `b` is injective on `R a`. -/
theorem mul_a_eq_zero_of_mul_ab {y : (R_190 prm)} (h : y * (a_R190 prm * b_R190 prm) = 0) : y * a_R190 prm = 0 := by
  have hwa : evL_190 prm (a_R190 prm) ∈ Vf prm := by rw [evL_190_a]; exact single_mem_Vf _ _ _ _
  obtain ⟨hV, hΨ⟩ := good_rhoR y _ hwa
  have h1 : evL_190 prm (y * (a_R190 prm * b_R190 prm)) = Ψ prm (evL_190 prm (y * a_R190 prm)) := by
    rw [evL_mul_190 y (a_R190 prm * b_R190 prm), evL_ab, evL_mul_190 y (a_R190 prm), hΨ, evL_190_a, Ψ_single]
    rfl
  rw [h, map_zero] at h1
  have hinj := Finsupp.mapDomain_injOn (M := RatFunc ℚ) (Sf prm) (f := flip prm) (by
    rintro _ ⟨ε, l, s, rfl⟩ _ ⟨ε', l', s', rfl⟩ he
    simp only [flip, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, rfl⟩ := he
    rfl)
  have h0 : evL_190 prm (y * a_R190 prm) = 0 := by
    have hV' : evL_190 prm (y * a_R190 prm) ∈ Vf prm := by rw [evL_mul_190]; exact hV
    refine hinj ?_ ?_ (h1.symm.trans (map_zero (Ψ prm)).symm)
    · intro ω hω
      by_contra hc
      exact (Finsupp.mem_support_iff.mp hω) ((Finsupp.mem_supported' ℚ _).mp hV' ω hc)
    · simp
  exact evL_190_injective prm (by rw [h0, map_zero])

end R_190

open R_190 in
/-- **`PROP_000095` (principally injective) fails on the left for `RING_000190`** (Rowen's
ring).  Since `l(ab) = l(a)`, `y·ab ↦ y·a` is a well-defined left-linear map `R ab → R`; an
extension would be right multiplication by some `c`, giving `a = ab·c`, but `ab·c = a(bc)` has
letter length `≥ 2` while `a` has letter length `1`. -/
@[dart_ring_property]
theorem not_P_95_left_R_190 (prm : R_190.Param) : ¬ P_95.left (R_190 prm) := by
  classical
  intro hP
  set ab := a_R190 prm * b_R190 prm with hab
  have hspan : ∀ x ∈ Ideal.span {ab}, ∃ y : (R_190 prm), y * ab = x :=
    fun x hx => Ideal.mem_span_singleton'.mp hx
  have wd : ∀ y y' : (R_190 prm), y * ab = y' * ab → y * a_R190 prm = y' * a_R190 prm := by
    intro y y' h
    have : (y - y') * a_R190 prm = 0 :=
      mul_a_eq_zero_of_mul_ab (by rw [sub_mul, h, sub_self])
    rwa [sub_mul, sub_eq_zero] at this
  let f : (Ideal.span {ab} : Ideal (R_190 prm)) →ₗ[(R_190 prm)] (R_190 prm) :=
    { toFun := fun x => (hspan x.val x.property).choose * a_R190 prm
      map_add' := fun x z => by
        change (hspan (x + z).val (x + z).property).choose * a_R190 prm
          = (hspan x.val x.property).choose * a_R190 prm + (hspan z.val z.property).choose * a_R190 prm
        rw [← add_mul]
        apply wd
        rw [add_mul, (hspan (x + z).val (x + z).property).choose_spec, (hspan x.val x.property).choose_spec,
          (hspan z.val z.property).choose_spec]
        rfl
      map_smul' := fun r x => by
        change (hspan (r • x).val (r • x).property).choose * a_R190 prm
          = r * ((hspan x.val x.property).choose * a_R190 prm)
        rw [← mul_assoc]
        apply wd
        rw [mul_assoc, (hspan (r • x).val (r • x).property).choose_spec, (hspan x.val x.property).choose_spec]
        rfl }
  obtain ⟨g, hg⟩ := hP ab f
  have h1 := hg ab (Ideal.mem_span_singleton_self ab)
  have hfab : f ⟨ab, Ideal.mem_span_singleton_self ab⟩ = a_R190 prm := by
    change (hspan ab (Ideal.mem_span_singleton_self ab)).choose * a_R190 prm = a_R190 prm
    have := wd _ 1 (by rw [(hspan ab (Ideal.mem_span_singleton_self ab)).choose_spec, one_mul])
    rwa [one_mul] at this
  rw [hfab] at h1
  have h2 : g ab = ab * g 1 := by
    rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
  rw [h2, hab, mul_assoc] at h1
  have hbc : b_R190 prm * g 1 ∈ F190 prm 1 :=
    mul_mem_F190_succ (by simp [b_R190]) (by rw [F190_zero]; trivial)
  have hmem : a_R190 prm * (b_R190 prm * g 1) ∈ F190 prm 2 :=
    mul_mem_F190_succ (by simp [a_R190]) hbc
  rw [h1, mem_F190, evL_190_a, mem_DegSub190] at hmem
  have := hmem (some (true, nilGL190, false, one_S190 prm)) (by simp)
  simp [deg190, nilGL190] at this

end DartLean
