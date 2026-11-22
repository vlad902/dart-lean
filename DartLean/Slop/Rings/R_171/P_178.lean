module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_171.NormalForm

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000171` is not subdirectly irreducible (`PROP_000178`)

Work in the normal form (`R_171/NormalForm.lean`).  Let `qₙ = (e x₀)ⁿ e`, a normal word of length
`2n + 1`.  The span `Wₙ` of the normal words containing `qₙ` as a factor is stable under the left
action of every generator (a generator only ever deletes the *first* letter of a word, and `qₙ`
starts with `e`, which is never deleted except in `ee → e`), hence under all of `R_171`.  So

  `Kₙ = {s | s · NV ⊆ Wₙ}`

is a two-sided ideal; it contains `qₙ ≠ 0`.  A nonzero `h` has some normal word `w` in its
support, and `h ∉ Kₙ` once `2n + 1 > |w|`.  So the nonzero ideals `Kₙ` have zero intersection and
there is no monolith. -/

namespace R_171

/-- `qₙ = (e x₀)ⁿ e`. -/
def qw : ℕ → List Gen
  | 0 => [.e]
  | n + 1 => .e :: .x 0 :: qw n

theorem qw_length (n : ℕ) : (qw n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qw, ih]; ring

theorem qw_cons (n : ℕ) : ∃ r, qw n = .e :: r := by
  cases n <;> exact ⟨_, rfl⟩

/-- Drop a leading `e`. -/
def dropE : List Gen → List Gen
  | .e :: l => l
  | l => l

theorem eCons_eq (l : List Gen) : eCons l = .e :: dropE l := by
  match l with
  | [] => rfl
  | .e :: l => rfl
  | .x _ :: _ => rfl
  | .y _ :: _ => rfl

theorem infix_of_cons {P l : List Gen} {a : Gen} (hP : ∃ r, P = .e :: r) (ha : a ≠ .e)
    (h : P <:+: a :: l) : P <:+: l := by
  obtain ⟨r, rfl⟩ := hP
  rcases List.infix_cons_iff.mp h with h | h
  · exact absurd (List.cons_prefix_cons.mp h).1.symm ha
  · exact h

variable (prm : R_171.Param.{u})

/-- The span of the normal words containing `P` as a factor. -/
noncomputable def Wsp (P : List Gen) : Submodule (K prm) (NV prm) :=
  Finsupp.supported (K prm) (K prm) {w : NW | P <:+: w.val}

theorem sgl_mem_Wsp {P l : List Gen} (h : P <:+: l) : sgl prm l ∈ Wsp prm P := by
  by_cases hl : normalB l = true
  · rw [sgl_of_normal prm hl]
    exact Finsupp.single_mem_supported (K prm) _ h
  · simp [sgl, hl]

theorem actW_mem_Wsp {P : List Gen} (hP : ∃ r, P = .e :: r) (t : Gen) {l : List Gen}
    (h : P <:+: l) : actW prm t l ∈ Wsp prm P := by
  match t, l with
  | .e, l => rw [actW, eCons_eq]; exact sgl_mem_Wsp prm (h.trans (by
      match l with
      | [] => simp [dropE]
      | .e :: l => simp [dropE]
      | .x _ :: _ => exact List.infix_cons (List.infix_refl _)
      | .y _ :: _ => exact List.infix_cons (List.infix_refl _)))
  | .x i, .y j :: l =>
      simp only [actW]
      split_ifs
      · have h' := infix_of_cons hP (by simp) h
        exact Submodule.sub_mem _ (sgl_mem_Wsp prm h')
          (sgl_mem_Wsp prm (List.infix_cons (List.infix_cons h')))
      · exact sgl_mem_Wsp prm (List.infix_cons h)
  | .x i, [] => rw [actW_x_of_not prm (by simp)]; exact sgl_mem_Wsp prm (List.infix_cons h)
  | .x i, .e :: l => rw [actW_x_of_not prm (by simp)]; exact sgl_mem_Wsp prm (List.infix_cons h)
  | .x i, .x j :: l =>
      rw [actW_x_of_not prm (by simp)]; exact sgl_mem_Wsp prm (List.infix_cons h)
  | .y i, .x j :: l =>
      rw [actW_y_x]
      split_ifs
      · exact sgl_mem_Wsp prm (infix_of_cons hP (by simp) h)
      · exact Submodule.zero_mem _
  | .y i, [] => rw [actW_y_of_not prm (by simp)]; exact sgl_mem_Wsp prm (List.infix_cons h)
  | .y i, .e :: l => rw [actW_y_of_not prm (by simp)]; exact sgl_mem_Wsp prm (List.infix_cons h)
  | .y i, .y j :: l =>
      rw [actW_y_of_not prm (by simp)]; exact sgl_mem_Wsp prm (List.infix_cons h)

theorem act_mem_Wsp {P : List Gen} (hP : ∃ r, P = .e :: r) (t : Gen) {v : NV prm}
    (hv : v ∈ Wsp prm P) : act prm t v ∈ Wsp prm P := by
  rw [act, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun w hw => Submodule.smul_mem _ _ ?_
  exact actW_mem_Wsp prm hP t ((Finsupp.mem_supported _ _).mp hv (Finsupp.mem_support_iff.mpr hw))

end R_171

namespace R_171

open R_171

variable (prm : R_171.Param.{u})

theorem nfRep_mem_Wsp {P : List Gen} (hP : ∃ r, P = .e :: r) (s : R_171 prm) {v : NV prm}
    (hv : v ∈ Wsp prm P) : nfRep prm s v ∈ Wsp prm P := by
  obtain ⟨X, rfl⟩ := mk_surjective prm s
  rw [nfRep_mk]
  induction X using FreeAlgebra.induction generalizing v with
  | grade0 r =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ hv
  | grade1 t =>
      rw [show FreeAlgebra.ι (K prm) t = g prm t from rfl, nfRepFree_g]
      exact act_mem_Wsp prm hP t hv
  | add X Y hX hY => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hX hv) (hY hv)
  | mul X Y hX hY => rw [map_mul, mul_apply_eq_comp]; exact hX (hY hv)

/-- `Kₙ = {s | s · NV ⊆ Wₙ}`. -/
noncomputable def Kq (n : ℕ) : TwoSidedIdeal (R_171 prm) :=
  TwoSidedIdeal.mk' {s | ∀ v, nfRep prm s v ∈ Wsp prm (qw n)}
    (fun v => by simp)
    (fun ha hb v => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (ha v) (hb v))
    (fun ha v => by rw [map_neg, LinearMap.neg_apply]; exact Submodule.neg_mem _ (ha v))
    (fun {r s} hs v => by
      rw [map_mul, mul_apply_eq_comp]; exact nfRep_mem_Wsp prm (qw_cons n) r (hs v))
    (fun {s r} hs v => by rw [map_mul, mul_apply_eq_comp]; exact hs _)

theorem mem_Kq (n : ℕ) (s : R_171 prm) :
    s ∈ Kq prm n ↔ ∀ v, nfRep prm s v ∈ Wsp prm (qw n) := by
  simp [Kq]

theorem qw_dropE_normal (n : ℕ) {l : List Gen} (hl : normalB l = true) :
    normalB (qw n ++ dropE l) = true := by
  induction n with
  | zero => have := eCons_normal hl; rwa [eCons_eq] at this
  | succ n ih =>
      obtain ⟨r, hr⟩ := qw_cons n
      simp only [qw, List.cons_append]
      rw [hr, List.cons_append] at ih ⊢
      exact normalB_cons (normalB_cons ih (by simp [badPair])) (by simp [badPair])

theorem nfRep_word_qw (n : ℕ) {l : List Gen} (hl : normalB l = true) :
    nfRep prm (word prm (qw n)) (sgl prm l) = sgl prm (qw n ++ dropE l) := by
  induction n with
  | zero =>
      simp only [qw, word_cons, word_nil, mul_one, nfRep_gen, act_sgl prm _ hl, actW,
        eCons_eq, List.singleton_append]
  | succ n ih =>
      have hn := qw_dropE_normal n hl
      obtain ⟨r, hr⟩ := qw_cons n
      rw [hr, List.cons_append] at hn ih
      simp only [qw, word_cons, map_mul, mul_apply_eq_comp, nfRep_gen, List.cons_append]
      rw [hr, List.cons_append, ih]
      have h1 : normalB (.x 0 :: .e :: (r ++ dropE l)) = true :=
        normalB_cons hn (by simp [badPair])
      rw [act_sgl prm _ hn, actW_of_normal_cons prm h1, act_sgl prm _ h1, actW]
      rfl

theorem word_qw_mem_Kq (n : ℕ) : word prm (qw n) ∈ Kq prm n := by
  rw [mem_Kq]
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | single w c =>
      rw [show Finsupp.single w c = c • Finsupp.single w (1 : K prm) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, ← sgl_val,
        nfRep_word_qw prm n w.property]
      exact Submodule.smul_mem _ _ (sgl_mem_Wsp prm (List.infix_append [] _ _))

theorem Kq_ne_bot (n : ℕ) : Kq prm n ≠ ⊥ := by
  intro h
  have hm := word_qw_mem_Kq prm n
  rw [h, TwoSidedIdeal.mem_bot] at hm
  refine word_ne_zero prm ?_ hm
  have := qw_dropE_normal n (l := []) rfl
  simpa [dropE] using this

end R_171

/-- **`PROP_000178` (subdirectly irreducible) fails for `RING_000171`.** -/
@[dart_ring_property]
theorem not_P_178_R_171 (prm : R_171.Param.{u}) : ¬ P_178 (R_171 prm) := by
  rintro ⟨H, hH, hmin⟩
  obtain ⟨h, hh, h0⟩ : ∃ h ∈ H, h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hH (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (hc x hx))
  have hc : R_171.coefVec prm h ≠ 0 := fun hc => h0 ((R_171.coefVec_eq_zero prm).mp hc)
  obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp hc
  have hmem := (R_171.mem_Kq prm w.val.length h).mp (hmin _ (R_171.Kq_ne_bot prm _) hh)
    (R_171.sgl prm [])
  have hinf : R_171.qw w.val.length <:+: w.val :=
    (Finsupp.mem_supported _ _).mp hmem (Finsupp.mem_support_iff.mpr hw)
  have := hinf.length_le
  rw [R_171.qw_length] at this
  omega

end DartLean
