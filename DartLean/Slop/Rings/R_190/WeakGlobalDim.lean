module

public import DartLean.Slop.Rings.R_190.Degree
public import DartLean.Slop.Rings.R_190.DualQuotient
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-! # Rowen's ring `R_190` has infinite weak global dimension

Let `L = l(a) = {x | x a = 0}`.  Then `R ⧸ L ≅ R a ⊆ L` (`a² = 0`), and `R a` is a **direct
summand** of `L`: in the normal form (`NormalForm.lean`) every word is `e · w · s` with a left
coefficient `e ∈ ℚ(X)` and a right basis coefficient `s ∈ S`, and left multiplication only touches
the left end of a word.  So the coordinate projection `Π` onto the words that end in the letter
`a` with right coefficient `s = 1` commutes with the action of `R` on all words of positive
length (`pi_rhoR`), and its image is exactly `R a` (`exists_evL_mul_a`).  Since `L ⊆ J` has
positive length, `x ↦ Π x` is an `R`-linear retraction `L → R a ≅ R ⧸ L`.  Finally `a ∉ a L`
(letter length: `a L ⊆ J²`), so `R ⧸ L` is not flat and reproduces itself as a summand of its own
syzygy: `w.gl.dim R_190 = ∞` (`GlobalDimNonReduced.weakGlobalDim_eq_top_of_retract`). -/

namespace DartLean

variable {prm : R_190.Param}

namespace R_190

/-- The words ending in `a` (`δ = false`) with right coefficient `1`. -/
def Sel (prm : R_190.Param) : Idx190 prm → Prop
  | none => False
  | some (_, _, d, s) => d = false ∧ s = one_S190 prm

open Classical in
/-- The coordinate projection onto `Sel`. -/
noncomputable def Pi (prm : R_190.Param) : W190 prm →ₗ[ℚ] (W190 prm) :=
  Finsupp.lsum ℚ fun i => if (Sel prm) i then Finsupp.lsingle i else 0

open Classical in
theorem Pi_single (i : Idx190 prm) (c : RatFunc ℚ) :
    Pi prm (Finsupp.single i c) = if (Sel prm) i then Finsupp.single i c else 0 := by
  rw [Pi, Finsupp.lsum_single]
  split_ifs <;> simp

theorem Pi_smul (e : RatFunc ℚ) (w : W190 prm) : Pi prm (e • w) = e • Pi prm w := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]
  | single i c =>
    rw [Finsupp.smul_single, Pi_single, Pi_single]
    split_ifs <;> simp

theorem Pi_Pi (w : W190 prm) : Pi prm (Pi prm w) = Pi prm w := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single i c =>
    rw [Pi_single]
    split_ifs with h
    · rw [Pi_single]; simp only [h, ↓reduceIte]
    · simp

theorem Pi_mem_DegSub {n : ℕ} {w : W190 prm} (hw : w ∈ DegSub190 prm n) : Pi prm w ∈ DegSub190 prm n := by
  classical
  refine map_mem_DegSub190_of_single (fun ω c hω => ?_) hw
  rw [Pi_single]
  split_ifs
  · exact single_mem_DegSub190 c hω
  · exact Submodule.zero_mem _

/-- Vectors supported on words with fixed right end `(d, s)`. -/
noncomputable def EndSub (d : Bool) (s : SIdx190 prm) : Submodule ℚ (W190 prm) :=
  Finsupp.supported (RatFunc ℚ) ℚ {ω | ∃ ε l, ω = some (ε, l, d, s)}

open Classical in
theorem Pi_of_mem_EndSub {d : Bool} {s : SIdx190 prm} {w : W190 prm} (hw : w ∈ EndSub d s) :
    Pi prm w = if d = false ∧ s = one_S190 prm then w else 0 := by
  rw [EndSub, Finsupp.mem_supported] at hw
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  have hterm : ∀ ω ∈ w.support, Pi prm (Finsupp.single ω (w ω)) =
      if d = false ∧ s = one_S190 prm then Finsupp.single ω (w ω) else 0 := by
    intro ω hω
    obtain ⟨ε, l, rfl⟩ := hw hω
    rw [Pi_single]
    exact if_congr Iff.rfl rfl rfl
  rw [Finset.sum_congr rfl hterm]
  split_ifs
  · exact Finsupp.sum_single w
  · simp

theorem single_mem_EndSub (ε : Bool) (l : GL190) (d : Bool) (s : SIdx190 prm) (c : RatFunc ℚ) :
    Finsupp.single (some (ε, l, d, s)) c ∈ EndSub d s :=
  Finsupp.single_mem_supported ℚ c ⟨ε, l, rfl⟩

theorem alpha_single_mem (ε : Bool) (l : GL190) (d : Bool) (s : SIdx190 prm) (c : RatFunc ℚ) :
    alphaOp190 prm (Finsupp.single (some (ε, l, d, s)) c) ∈ EndSub d s := by
  rw [alphaOp190_single]
  cases ε
  · simp only [alphaTgt190, mu1Of190_apply]
    exact Submodule.smul_mem _ _ (single_mem_EndSub _ _ _ _ _)
  · simp only [alphaTgt190, LinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem beta_single_mem (ε : Bool) (l : GL190) (d : Bool) (s : SIdx190 prm) (c : RatFunc ℚ) :
    betaOp190 prm (Finsupp.single (some (ε, l, d, s)) c) ∈ EndSub d s := by
  classical
  rw [betaOp190_single]
  cases ε
  · simp only [betaTgt190, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · simp only [betaTgt190]
    refine lsumOf190_mem (fun t => ?_) c
    rcases blockIdx190 t with _ | j
    · exact Submodule.zero_mem _
    · simp only [Option.elim_some]
      rw [consW190]
      split_ifs
      · exact single_mem_EndSub _ _ _ _ _
      · exact Submodule.zero_mem _

/-- An operator that preserves the right end of every word commutes with `Π` on words of
positive length. -/
theorem Pi_comm_of {φ : W190 prm →ₗ[ℚ] (W190 prm)}
    (hφ : ∀ ε l d s c, φ (Finsupp.single (some (ε, l, d, s)) c) ∈ EndSub d s)
    {w : W190 prm} (hw : w ∈ DegSub190 prm 1) : Pi prm (φ w) = φ (Pi prm w) := by
  classical
  rw [mem_DegSub190] at hw
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rcases ω with _ | ⟨ε, l, d, s⟩
  · exact absurd (hw _ hω) (by simp [deg190])
  · rw [Pi_of_mem_EndSub (hφ ε l d s _), Pi_single]
    by_cases h : d = false ∧ s = one_S190 prm
    · have h' : Sel prm (some (ε, l, d, s)) := h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (Sel prm) (some (ε, l, d, s)) := h
      rw [ite_eq_right h, ite_eq_right h', map_zero]

/-- The elements of `R_190` whose action commutes with `Π` on words of positive length. -/
noncomputable def commSub (prm : R_190.Param) : Subring (R_190 prm) where
  carrier := {x | ∀ w, w ∈ DegSub190 prm 1 → Pi prm (rhoR_190 prm x w) = rhoR_190 prm x (Pi prm w)}
  mul_mem' {x y} hx hy w hw := by
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hx _ (rhoR_190_mem_DegSub190 y hw), hy w hw]
  one_mem' w _ := by rw [map_one, one_apply_eq_self, one_apply_eq_self]
  add_mem' {x y} hx hy w hw := by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx w hw, hy w hw]
  zero_mem' w _ := by simp
  neg_mem' {x} hx w hw := by
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hx w hw]

theorem commSub_eq_top (prm : R_190.Param) : commSub prm = ⊤ := by
  rw [eq_top_iff, ← R_190_gen, Subring.closure_le]
  rintro x (⟨e, rfl⟩ | hx)
  · intro w _
    rw [rhoR_190_ιR, scalOp190_apply, scalOp190_apply, Pi_smul]
  · rcases hx with rfl | rfl
    · intro w hw
      rw [rhoR_190_a]
      exact Pi_comm_of alpha_single_mem hw
    · intro w hw
      rw [rhoR_190_b]
      exact Pi_comm_of beta_single_mem hw

/-- **`Π` is `R`-linear on words of positive length.** -/
theorem pi_rhoR (x : (R_190 prm)) {w : W190 prm} (hw : w ∈ DegSub190 prm 1) :
    Pi prm (rhoR_190 prm x w) = rhoR_190 prm x (Pi prm w) := by
  have hx : x ∈ commSub prm := by rw [commSub_eq_top]; trivial
  exact hx w hw

theorem evL_a_mem (prm : R_190.Param) : evL_190 prm (a_R190 prm) ∈ DegSub190 prm 1 := by
  rw [evL_190_a]
  exact single_mem_DegSub190 _ (by simp [deg190])

theorem Pi_evL_a (prm : R_190.Param) : Pi prm (evL_190 prm (a_R190 prm)) = evL_190 prm (a_R190 prm) := by
  rw [evL_190_a, Pi_single]
  have h : Sel prm (some (true, nilGL190, false, one_S190 prm)) := ⟨rfl, rfl⟩
  simp only [h, ↓reduceIte]

/-- `Π` fixes `R a`. -/
theorem Pi_evL_mul_a (x : (R_190 prm)) : Pi prm (evL_190 prm (x * a_R190 prm)) = evL_190 prm (x * a_R190 prm) := by
  rw [DartLean.evL_mul_190, pi_rhoR x (evL_a_mem prm), Pi_evL_a]

/-- Core words ending in `a`. -/
theorem core_eq_mul_a (prm : R_190.Param) (ε : ℕ) (l : List ℕ) (h : ε = 1 ∨ l ≠ []) :
    ∃ r, core_190 prm ε l 0 = r * a_R190 prm := by
  rcases List.eq_nil_or_concat l with rfl | ⟨init, k, rfl⟩
  · rcases h with rfl | h
    · exact ⟨1, by simp [core_190]⟩
    · exact absurd rfl h
  · refine ⟨a_R190 prm ^ ε * coreProd_190 prm init * b_R190 prm *
      ιR_190 prm ((RatFunc.X : RatFunc ℚ) ^ (-(k : ℤ))), ?_⟩
    rw [List.concat_eq_append, core_190, pow_zero, mul_one, coreProd_190_append, coreProd_190_cons, coreProd_190_nil,
      mul_one, beta_190_eq]
    simp only [mul_assoc]

open Classical in
theorem Pi_apply (w : W190 prm) (ω : Idx190 prm) : Pi prm w ω = if (Sel prm) ω then w ω else 0 := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
    split_ifs <;> simp
  | single i c =>
    rw [Pi_single]
    by_cases hi : Sel prm i
    · simp only [hi, ↓reduceIte]
      by_cases hω : Sel prm ω
      · simp only [hω, ↓reduceIte]
      · simp only [hω, ↓reduceIte]
        rw [Finsupp.single_apply]
        simp only [ite_eq_right_iff]
        rintro rfl; exact absurd hi hω
    · simp only [hi, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hω : Sel prm ω
      · simp only [hω, ↓reduceIte]
        rw [Finsupp.single_apply]
        simp only [eq_comm (a := (0 : RatFunc ℚ)), ite_eq_right_iff]
        rintro rfl; exact absurd hω hi
      · simp only [hω, ↓reduceIte]

/-- **The image of `Π` (on words of positive length) is `R a`.** -/
theorem exists_evL_mul_a {w : W190 prm} (hPw : Pi prm w = w) (hw : w ∈ DegSub190 prm 1) :
    ∃ r, evL_190 prm (r * a_R190 prm) = w := by
  classical
  let S : Submodule ℚ (W190 prm) :=
    LinearMap.range (((evL_190 prm).restrictScalars ℚ).comp (LinearMap.mulRight ℚ (a_R190 prm)))
  have hmemS : ∀ r, evL_190 prm (r * a_R190 prm) ∈ S := fun r => ⟨r, rfl⟩
  suffices w ∈ S by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  rw [mem_DegSub190] at hw
  rw [← Finsupp.sum_single w, Finsupp.sum]
  refine Submodule.sum_mem _ fun ω hω => ?_
  have hsel : Sel prm ω := by
    by_contra hns
    have h1 := congrArg (fun v : W190 prm => v ω) hPw
    rw [Pi_apply, ite_eq_right hns] at h1
    exact (Finsupp.mem_support_iff.mp hω) h1.symm
  have hdeg := hw ω hω
  rcases ω with _ | ⟨ε, l, d, s⟩
  · exact absurd hsel id
  · obtain ⟨rfl, rfl⟩ := hsel
    set c := w (some (ε, l, false, one_S190 prm))
    have h1 : ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) = 1 := rfl
    cases ε
    · have hl : l.val ≠ [] := by
        intro hl
        simp [deg190, hl] at hdeg
      have hw' := evL_word_false_false_190 l hl (one_S190 prm)
      obtain ⟨r, hr⟩ := core_eq_mul_a prm 0 l.val (Or.inr hl)
      have := hmemS (ιR_190 prm c * r)
      have hc : core_190 prm 0 l.val 0 * ιR_190 prm ((one_S190 prm : SIdx190 prm) : RatFunc ℚ)
          = core_190 prm 0 l.val 0 := by rw [h1, map_one, mul_one]
      rw [hc] at hw'
      rw [mul_assoc, ← hr, evL_mul_ιR_190, hw', Finsupp.smul_single, smul_eq_mul,
        mul_one] at this
      exact this
    · have hw' := evL_word_true_190 l false (one_S190 prm)
      obtain ⟨r, hr⟩ := core_eq_mul_a prm 1 l.val (Or.inl rfl)
      have := hmemS (ιR_190 prm c * r)
      have hc : core_190 prm 1 l.val (cond false 1 0) * ιR_190 prm ((one_S190 prm : SIdx190 prm) : RatFunc ℚ)
          = core_190 prm 1 l.val 0 := by rw [h1, map_one, mul_one]; rfl
      rw [hc] at hw'
      rw [mul_assoc, ← hr, evL_mul_ιR_190, hw', Finsupp.smul_single, smul_eq_mul,
        mul_one] at this
      exact this

/-- `L = l(a)`. -/
noncomputable def L (prm : R_190.Param) : Ideal (R_190 prm) := LinearMap.ker (LinearMap.toSpanSingleton (R_190 prm) (R_190 prm) (a_R190 prm))

theorem mem_L (prm : R_190.Param) {x : (R_190 prm)} : x ∈ (L prm) ↔ x * a_R190 prm = 0 := by
  simp [L]

theorem augQ_of_mem_L {x : (R_190 prm)} (hx : x ∈ (L prm)) : augQ_190 prm x = 0 := by
  by_contra h
  obtain ⟨u, rfl⟩ := isUnit_of_augQ_ne_zero_190 h
  apply a_R190_ne_zero prm
  have h2 : (u : (R_190 prm)) * a_R190 prm = 0 := (mem_L prm).mp hx
  calc a_R190 prm = ((u⁻¹ : (R_190 prm)ˣ) : (R_190 prm)) * ((u : (R_190 prm)) * a_R190 prm) := by
        rw [← mul_assoc, u.inv_mul, one_mul]
    _ = 0 := by rw [h2, mul_zero]

theorem evL_mem_DegSub_one {x : (R_190 prm)} (hx : augQ_190 prm x = 0) : evL_190 prm x ∈ DegSub190 prm 1 := by
  rw [evL_190_apply]
  exact rhoR_190_mem_DegSub190_succ hx (mem_DegSub190_zero _)

theorem exists_r (l : (L prm)) : ∃ r, evL_190 prm (r * a_R190 prm) = Pi prm (evL_190 prm l) :=
  exists_evL_mul_a (Pi_Pi _) (Pi_mem_DegSub (evL_mem_DegSub_one (augQ_of_mem_L l.property)))

/-- A choice of `r` with `r a = Π l`. -/
noncomputable def rOf (l : (L prm)) : (R_190 prm) := (exists_r l).choose

theorem rOf_spec (l : (L prm)) : evL_190 prm (rOf l * a_R190 prm) = Pi prm (evL_190 prm l) := (exists_r l).choose_spec

theorem mk_eq_iff (prm : R_190.Param) {x y : (R_190 prm)} :
    (Submodule.Quotient.mk x : (R_190 prm) ⧸ (L prm)) = Submodule.Quotient.mk y ↔
      evL_190 prm (x * a_R190 prm) = evL_190 prm (y * a_R190 prm) := by
  rw [Submodule.Quotient.eq, mem_L, sub_mul, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => evL_190_injective prm h⟩

/-- The retraction `L → R ⧸ L`, `l ↦ [r]` where `Π l = r a`. -/
noncomputable def φ (prm : R_190.Param) : (L prm) →ₗ[(R_190 prm)] (R_190 prm) ⧸ (L prm) where
  toFun l := Submodule.Quotient.mk (rOf l)
  map_add' l₁ l₂ := by
    rw [← Submodule.Quotient.mk_add, mk_eq_iff, rOf_spec, add_mul, map_add, rOf_spec, rOf_spec,
      Submodule.coe_add, map_add, map_add]
  map_smul' s l := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, mk_eq_iff, rOf_spec, smul_eq_mul,
      mul_assoc, DartLean.evL_mul_190, rOf_spec, Submodule.coe_smul, smul_eq_mul, DartLean.evL_mul_190,
      pi_rhoR s (evL_mem_DegSub_one (augQ_of_mem_L l.property))]

theorem a_mem_L (prm : R_190.Param) : a_R190 prm ∈ (L prm) := (mem_L prm).mpr (a_R190_sq prm)

/-- `R ⧸ L → L`, `[x] ↦ x a`. -/
noncomputable def ι (prm : R_190.Param) : ((R_190 prm) ⧸ (L prm)) →ₗ[(R_190 prm)] (L prm) :=
  (L prm).liftQ (LinearMap.toSpanSingleton (R_190 prm) (L prm) ⟨a_R190 prm, a_mem_L prm⟩) fun x hx => by
    rw [LinearMap.mem_ker]
    exact Subtype.ext (by simpa using (mem_L prm).mp hx)

theorem φ_ι (x : (R_190 prm) ⧸ (L prm)) : (φ prm) ((ι prm) x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (L prm) x
  change Submodule.Quotient.mk (rOf ((ι prm) (Submodule.Quotient.mk y))) = Submodule.Quotient.mk y
  rw [mk_eq_iff, rOf_spec]
  have : (((ι prm) (Submodule.Quotient.mk y) : (L prm)) : (R_190 prm)) = y * a_R190 prm := by
    simp [ι]
  rw [this, Pi_evL_mul_a]

theorem a_mul_ne (l : (R_190 prm)) (hl : l ∈ (L prm)) : a_R190 prm * l ≠ a_R190 prm := by
  intro h
  have h2 : evL_190 prm (a_R190 prm * l) ∈ DegSub190 prm 2 := by
    rw [DartLean.evL_mul_190]
    exact rhoR_190_mem_DegSub190_succ (augQ_190_a prm) (evL_mem_DegSub_one (augQ_of_mem_L hl))
  rw [h, evL_190_a, mem_DegSub190] at h2
  have := h2 (some (true, nilGL190, false, one_S190 prm)) (by simp)
  simp [deg190, nilGL190] at this

end R_190

end DartLean
