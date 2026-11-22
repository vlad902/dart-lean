module

public import DartLean.Slop.Rings.R_171.Def

@[expose] public section

namespace DartLean

universe u

/-! # A normal form for `RING_000171`

`R_171 = k⟨e, x₀, x₁, y₀, y₁ ∣ e² = e, yᵢxⱼ = δᵢⱼ, x₀y₀ + x₁y₁ = 1⟩`.  Orient the relations as
the rewriting rules `ee → e`, `yᵢxⱼ → δᵢⱼ`, `x₁y₁ → 1 - x₀y₀`.  All overlaps
(`eee`, `yᵢx₁y₁`, `x₁y₁xⱼ`) resolve, so (Bergman's diamond lemma) the **normal words** — words in
`e, x₀, x₁, y₀, y₁` containing none of `ee`, `yᵢxⱼ`, `x₁y₁` — form a `k`-basis of `R_171`.

We prove this directly, without the diamond lemma:

* `R_171` acts on `NV = NW →₀ k` (`NW` the normal words): each generator acts on a normal word by
  prepending itself and reducing once (`actW`).  The relations hold for these operators, giving
  `nfRep : R_171 →ₐ[k] End_k(NV)` (lower bound).
* `toS : NV → R_171` sends a normal word to its product; `mk X * toS v = toS (nfRep X v)`
  (`mk_mul_toS`), which is the spanning half (upper bound).

So `toS` is a linear isomorphism with inverse `coefVec s = nfRep s (sgl [])`
(`toS_coefVec`, `coefVec_toS`).  The coefficient of `s` on the normal word `w` is `coefVec s w`.
-/

deriving instance DecidableEq for R_171.Gen

namespace R_171

/-- The forbidden adjacent pairs `ee`, `yᵢxⱼ`, `x₁y₁`. -/
def badPair : Gen → Gen → Bool
  | .e, .e => true
  | .y _, .x _ => true
  | .x i, .y j => decide (i = 1 ∧ j = 1)
  | _, _ => false

/-- A word is normal if it contains no forbidden adjacent pair. -/
def normalB : List Gen → Bool
  | a :: b :: l => !badPair a b && normalB (b :: l)
  | _ => true

@[simp] theorem normalB_nil : normalB [] = true := rfl
@[simp] theorem normalB_single (a : Gen) : normalB [a] = true := rfl
theorem normalB_cons_cons (a b : Gen) (l : List Gen) :
    normalB (a :: b :: l) = (!badPair a b && normalB (b :: l)) := rfl

theorem normalB_tail {a : Gen} {l : List Gen} (h : normalB (a :: l) = true) :
    normalB l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
      rw [normalB_cons_cons] at h
      simp only [Bool.and_eq_true] at h
      exact h.2

theorem normalB_cons {a : Gen} {l : List Gen} (h : normalB l = true)
    (hab : ∀ b ∈ l.head?, badPair a b = false) : normalB (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b l =>
      rw [normalB_cons_cons, hab b (by simp), h]
      rfl

/-- Normality of a concatenation: both pieces normal and the junction allowed. -/
theorem normalB_append {u v : List Gen} (hu : normalB u = true) (hv : normalB v = true)
    (hj : ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, badPair a b = false) : normalB (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons a u ih =>
      cases u with
      | nil => exact normalB_cons hv (hj a (by simp))
      | cons b u =>
          rw [List.cons_append, List.cons_append, normalB_cons_cons]
          rw [normalB_cons_cons] at hu
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hu
          rw [hu.1, ← List.cons_append, ih hu.2 (fun a' ha' => hj a' (by
            simpa [List.getLast?_cons_cons] using ha'))]
          rfl

/-- Normal words. -/
abbrev NW : Type := {w : List Gen // normalB w = true}

variable (prm : R_171.Param.{u})

/-- The coefficient space `k^{(normal words)}`. -/
abbrev NV : Type u := NW →₀ K prm

/-- The basis vector of a word (`0` if the word is not normal). -/
noncomputable def sgl (l : List Gen) : NV prm :=
  if h : normalB l = true then Finsupp.single ⟨l, h⟩ 1 else 0

theorem sgl_of_normal {l : List Gen} (h : normalB l = true) :
    sgl prm l = Finsupp.single ⟨l, h⟩ 1 := by
  simp [sgl, h]

theorem sgl_val (w : NW) : sgl prm w.val = Finsupp.single w 1 := sgl_of_normal prm w.property

theorem sgl_ne_zero {l : List Gen} (h : normalB l = true) : sgl prm l ≠ 0 := by
  rw [sgl_of_normal prm h]; simp

/-- Absorb a leading `e`: `e·w`. -/
def eCons : List Gen → List Gen
  | .e :: l => .e :: l
  | l => .e :: l

/-- One generator acting on a word (prepend, then reduce once). -/
noncomputable def actW : Gen → List Gen → NV prm
  | .e, l => sgl prm (eCons l)
  | .x i, .y j :: l =>
      if i = 1 ∧ j = 1 then sgl prm l - sgl prm (.x 0 :: .y 0 :: l)
      else sgl prm (.x i :: .y j :: l)
  | .x i, l => sgl prm (.x i :: l)
  | .y i, .x j :: l => if i = j then sgl prm l else 0
  | .y i, l => sgl prm (.y i :: l)

theorem actW_x_of_not {i : Fin 2} {l : List Gen} (h : ∀ l', l ≠ .y 1 :: l' ∨ i ≠ 1) :
    actW prm (.x i) l = sgl prm (.x i :: l) := by
  match l with
  | [] => rfl
  | .e :: l => rfl
  | .x j :: l => rfl
  | .y j :: l =>
      simp only [actW]
      split_ifs with hh
      · obtain ⟨rfl, rfl⟩ := hh
        rcases h l with h | h <;> exact absurd rfl h
      · rfl

theorem actW_x1_y1 (l : List Gen) :
    actW prm (.x 1) (.y 1 :: l) = sgl prm l - sgl prm (.x 0 :: .y 0 :: l) := by
  simp [actW]

theorem actW_y_x (i j : Fin 2) (l : List Gen) :
    actW prm (.y i) (.x j :: l) = if i = j then sgl prm l else 0 := rfl

theorem actW_y_of_not {i : Fin 2} {l : List Gen} (h : ∀ j l', l ≠ .x j :: l') :
    actW prm (.y i) l = sgl prm (.y i :: l) := by
  match l with
  | [] => rfl
  | .e :: l => rfl
  | .y j :: l => rfl
  | .x j :: l => exact absurd rfl (h j l)

/-- The action of a generator on `NV`. -/
noncomputable def act (t : Gen) : NV prm →ₗ[K prm] NV prm :=
  Finsupp.linearCombination (K prm) fun w : NW => actW prm t w.val

theorem act_sgl (t : Gen) {l : List Gen} (h : normalB l = true) :
    act prm t (sgl prm l) = actW prm t l := by
  rw [sgl_of_normal prm h, act, Finsupp.linearCombination_single, one_smul]

theorem eCons_normal {l : List Gen} (h : normalB l = true) : normalB (eCons l) = true := by
  match l with
  | [] => rfl
  | .e :: l => exact h
  | .x i :: l => exact normalB_cons h (by simp [badPair])
  | .y i :: l => exact normalB_cons h (by simp [badPair])

theorem eCons_eCons (l : List Gen) : eCons (eCons l) = eCons l := by
  match l with
  | [] => rfl
  | .e :: l => rfl
  | .x i :: l => rfl
  | .y i :: l => rfl

/-- If `a :: l` is normal, `a` acts on `l` by plain prepending. -/
theorem actW_of_normal_cons {a : Gen} {l : List Gen} (h : normalB (a :: l) = true) :
    actW prm a l = sgl prm (a :: l) := by
  match a, l with
  | .e, [] => rfl
  | .e, .e :: l => simp [normalB_cons_cons, badPair] at h
  | .e, .x _ :: _ => rfl
  | .e, .y _ :: _ => rfl
  | .x i, [] => rfl
  | .x i, .e :: _ => rfl
  | .x i, .x _ :: _ => rfl
  | .x i, .y j :: l =>
      simp only [actW]
      split_ifs with hh
      · obtain ⟨rfl, rfl⟩ := hh
        simp [normalB_cons_cons, badPair] at h
      · rfl
  | .y i, [] => rfl
  | .y i, .e :: _ => rfl
  | .y i, .y _ :: _ => rfl
  | .y i, .x _ :: _ => simp [normalB_cons_cons, badPair] at h

/-! ### The relations hold for the operators -/

theorem act_e_e : act prm .e * act prm .e = act prm .e := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [← sgl_val, act_sgl prm _ w.property, actW, act_sgl prm _ (eCons_normal w.property), actW, eCons_eCons]

theorem act_y_x (i j : Fin 2) :
    act prm (.y i) * act prm (.x j) = if i = j then 1 else 0 := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
  obtain ⟨l, hl⟩ := w
  rw [← sgl_of_normal prm hl, act_sgl prm _ hl]
  by_cases hc : j = 1 ∧ ∃ l', l = .y 1 :: l'
  · obtain ⟨rfl, l', rfl⟩ := hc
    have hl' := normalB_tail hl
    have hxy : normalB (.x 0 :: .y 0 :: l') = true := by
      refine normalB_cons (normalB_cons hl' ?_) (by simp [badPair])
      intro b hb
      match l', hb with
      | b :: l'', rfl =>
          rw [normalB_cons_cons] at hl
          cases b <;> simp_all [badPair]
    have hy : actW prm (.y i) l' = sgl prm (.y i :: l') := by
      refine actW_y_of_not prm fun k l'' he => ?_
      subst he
      simp [normalB_cons_cons, badPair] at hl
    rw [actW_x1_y1, map_sub, act_sgl prm _ hl', act_sgl prm _ hxy, actW_y_x, hy]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp
    · simp
  · have hx : actW prm (.x j) l = sgl prm (.x j :: l) := by
      refine actW_x_of_not prm fun l' => ?_
      by_contra hh
      push Not at hh
      exact hc ⟨hh.2, l', hh.1⟩
    have hn : normalB (.x j :: l) = true := by
      refine normalB_cons hl fun b hb => ?_
      match l, hb with
      | b :: l'', rfl =>
          cases b with
          | e => rfl
          | x k => rfl
          | y k =>
              simp only [badPair, decide_eq_false_iff_not]
              rintro ⟨rfl, rfl⟩
              exact hc ⟨rfl, l'', rfl⟩
    rw [hx, act_sgl prm _ hn]
    simp only [actW]
    split_ifs <;> simp [sgl_of_normal prm hl]

theorem act_x_y_add :
    act prm (.x 0) * act prm (.y 0) + act prm (.x 1) * act prm (.y 1) = 1 := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    mul_apply_eq_comp, one_apply_eq_self]
  obtain ⟨l, hl⟩ := w
  rw [← sgl_of_normal prm hl, act_sgl prm _ hl, act_sgl prm _ hl]
  by_cases hx : ∃ j l', l = .x j :: l'
  · obtain ⟨j, l', rfl⟩ := hx
    have hl' := normalB_tail hl
    rw [actW_y_x, actW_y_x]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [show ((1 : Fin 2) = 0) = False from eq_false (by decide), ↓reduceIte, map_zero, add_zero]
      rw [act_sgl prm _ hl', actW_of_normal_cons prm hl]
    · simp only [show ((0 : Fin 2) = 1) = False from eq_false (by decide), ↓reduceIte, map_zero, zero_add]
      rw [act_sgl prm _ hl', actW_of_normal_cons prm hl]
  · have hnx : ∀ (j : Fin 2) (l' : List Gen), l ≠ .x j :: l' := fun j l' he => hx ⟨j, l', he⟩
    have hb : ∀ (k : Fin 2), ∀ b ∈ l.head?, badPair (.y k) b = false := by
      intro k b hb
      match l, hb with
      | b :: l'', rfl =>
          cases b with
          | e => rfl
          | y m => rfl
          | x m => exact absurd rfl (hnx m l'')
    have h0 : normalB (.y 0 :: l) = true := normalB_cons hl (hb 0)
    have h1 : normalB (.y 1 :: l) = true := normalB_cons hl (hb 1)
    have h00 : normalB (.x 0 :: .y 0 :: l) = true := normalB_cons h0 (by simp [badPair])
    rw [actW_y_of_not prm hnx, actW_y_of_not prm hnx, act_sgl prm _ h0, act_sgl prm _ h1,
      actW_of_normal_cons prm h00, actW_x1_y1]
    abel

/-! ### Words with a fixed suffix

Left multiplication only rewrites the front of a word, so for a pattern `P` starting with `e`
the span of the normal words ending in `P` is stable under the left action. -/

theorem suffix_of_cons {P l : List Gen} {a : Gen} (hP : ∃ r, P = .e :: r) (ha : a ≠ .e)
    (h : P <:+ a :: l) : P <:+ l := by
  obtain ⟨r, rfl⟩ := hP
  rcases List.suffix_cons_iff.mp h with h | h
  · exact absurd (List.cons.inj h).1.symm ha
  · exact h

/-- The span of the normal words ending in `P`. -/
noncomputable def SufW (P : List Gen) : Submodule (K prm) (NV prm) :=
  Finsupp.supported (K prm) (K prm) {w : NW | P <:+ w.val}

theorem sgl_mem_SufW {P l : List Gen} (h : P <:+ l) : sgl prm l ∈ SufW prm P := by
  by_cases hl : normalB l = true
  · rw [sgl_of_normal prm hl]
    exact Finsupp.single_mem_supported (K prm) _ h
  · simp [sgl, hl]

theorem suffix_eCons {P l : List Gen} (hP : ∃ r, P = .e :: r) (h : P <:+ l) : P <:+ eCons l := by
  match l with
  | [] =>
      obtain ⟨r, rfl⟩ := hP
      exact absurd h.length_le (by simp)
  | .e :: l => exact h
  | .x _ :: _ => exact h.trans (List.suffix_cons _ _)
  | .y _ :: _ => exact h.trans (List.suffix_cons _ _)

theorem eCons_head (l : List Gen) : (eCons l).head? = some .e := by
  match l with
  | [] => rfl
  | .e :: _ => rfl
  | .x _ :: _ => rfl
  | .y _ :: _ => rfl

theorem actW_mem_SufW {P : List Gen} (hP : ∃ r, P = .e :: r) (t : Gen) {l : List Gen}
    (h : P <:+ l) : actW prm t l ∈ SufW prm P := by
  match t, l with
  | .e, l => rw [actW]; exact sgl_mem_SufW prm (suffix_eCons hP h)
  | .x i, .y j :: l =>
      simp only [actW]
      split_ifs
      · have h' := suffix_of_cons hP (by simp) h
        exact Submodule.sub_mem _ (sgl_mem_SufW prm h')
          (sgl_mem_SufW prm ((h'.trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)))
      · exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))
  | .x i, [] =>
      rw [actW_x_of_not prm (by simp)]; exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))
  | .x i, .e :: l =>
      rw [actW_x_of_not prm (by simp)]; exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))
  | .x i, .x j :: l =>
      rw [actW_x_of_not prm (by simp)]; exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))
  | .y i, .x j :: l =>
      rw [actW_y_x]
      split_ifs
      · exact sgl_mem_SufW prm (suffix_of_cons hP (by simp) h)
      · exact Submodule.zero_mem _
  | .y i, [] =>
      rw [actW_y_of_not prm (by simp)]; exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))
  | .y i, .e :: l =>
      rw [actW_y_of_not prm (by simp)]; exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))
  | .y i, .y j :: l =>
      rw [actW_y_of_not prm (by simp)]; exact sgl_mem_SufW prm (h.trans (List.suffix_cons _ _))

theorem act_mem_SufW {P : List Gen} (hP : ∃ r, P = .e :: r) (t : Gen) {v : NV prm}
    (hv : v ∈ SufW prm P) : act prm t v ∈ SufW prm P := by
  rw [act, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun w hw => Submodule.smul_mem _ _ ?_
  exact actW_mem_SufW prm hP t ((Finsupp.mem_supported _ _).mp hv (Finsupp.mem_support_iff.mpr hw))

/-- The coefficient of `sgl l` on a normal word. -/
theorem sgl_apply (l : List Gen) (T : NW) : sgl prm l T = if l = T.val then 1 else 0 := by
  by_cases hl : normalB l = true
  · rw [sgl_of_normal prm hl, Finsupp.single_apply]
    simp only [Subtype.ext_iff, eq_comm]
  · have : l ≠ T.val := fun h => hl (h ▸ T.property)
    simp [sgl, hl, this]

/-- A vector is the sum of its coefficients times the basis words. -/
theorem vec_eq_sum (V : NV prm) : V = ∑ w ∈ V.support, V w • sgl prm w.val := by
  conv_lhs => rw [← Finsupp.sum_single V]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [sgl_val, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- If the words `φ w` are normal and pairwise distinct, `∑ V w • φ w = 0` forces `V = 0`. -/
theorem eq_zero_of_sum_sgl {V : NV prm} {φ : List Gen → List Gen}
    (hφ : ∀ w ∈ V.support, normalB (φ w.val) = true)
    (hinj : ∀ w ∈ V.support, ∀ w' ∈ V.support, φ w.val = φ w'.val → w = w')
    (h : ∑ w ∈ V.support, V w • sgl prm (φ w.val) = 0) : V = 0 := by
  by_contra hne
  obtain ⟨w₀, hw₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hc := congrArg (fun v : NV prm => v ⟨φ w₀.val, hφ w₀ hw₀⟩) h
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, sgl_apply,
    Finsupp.coe_zero, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single w₀] at hc
  · simp only [↓reduceIte, mul_one] at hc
    exact (Finsupp.mem_support_iff.mp hw₀) hc
  · intro b hb hne'
    split_ifs with he
    · exact absurd (hinj b hb w₀ hw₀ he) hne'
    · rw [mul_zero]
  · intro h'; exact absurd hw₀ h'

/-- The generators' operators. -/
noncomputable def nfRepFree : Free prm →ₐ[K prm] Module.End (K prm) (NV prm) :=
  FreeAlgebra.lift (K prm) (act prm)

@[simp] theorem nfRepFree_g (t : Gen) : nfRepFree prm (g prm t) = act prm t := by
  simp [nfRepFree, g, FreeAlgebra.lift_ι_apply]

theorem nfRepFree_rel : ∀ ⦃a b : Free prm⦄, Rel prm a b → nfRepFree prm a = nfRepFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq => rw [map_mul, nfRepFree_g]; exact act_e_e prm
  | y_x_same i =>
      rw [map_mul, nfRepFree_g, nfRepFree_g, map_one, act_y_x]; simp
  | y_x_diff i j hij =>
      rw [map_mul, nfRepFree_g, nfRepFree_g, map_zero, act_y_x]; simp [hij]
  | x_y_sum =>
      rw [map_add, map_mul, map_mul, nfRepFree_g, nfRepFree_g, nfRepFree_g, nfRepFree_g,
        map_one]
      exact act_x_y_add prm

end R_171

namespace R_171

open R_171

variable (prm : R_171.Param.{u})

/-- The normal-form representation `R_171 →ₐ[k] End_k(k^{(normal words)})`. -/
noncomputable def nfRep : R_171 prm →ₐ[R_171.K prm] Module.End (R_171.K prm) (NV prm) :=
  RingQuot.liftAlgHom (R_171.K prm) ⟨nfRepFree prm, nfRepFree_rel prm⟩

theorem nfRep_mk (a : Free prm) : nfRep prm (mk prm a) = nfRepFree prm a := by
  rw [nfRep, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The image of a generator. -/
noncomputable abbrev gen (t : Gen) : R_171 prm := mk prm (g prm t)

@[simp] theorem nfRep_gen (t : Gen) : nfRep prm (gen prm t) = act prm t := by
  rw [nfRep_mk, nfRepFree_g]

theorem gen_e : gen prm .e = e prm := rfl
theorem gen_x (i : Fin 2) : gen prm (.x i) = x prm i := rfl
theorem gen_y (i : Fin 2) : gen prm (.y i) = y prm i := rfl

/-- The product of a word. -/
noncomputable def word (l : List Gen) : R_171 prm := (l.map (gen prm)).prod

@[simp] theorem word_nil : word prm [] = 1 := rfl
@[simp] theorem word_cons (a : Gen) (l : List Gen) : word prm (a :: l) = gen prm a * word prm l :=
  by simp [word]

theorem word_append (l₁ l₂ : List Gen) : word prm (l₁ ++ l₂) = word prm l₁ * word prm l₂ := by
  simp [word]

/-- The normal-form coefficients `→` the ring. -/
noncomputable def toS : NV prm →ₗ[R_171.K prm] R_171 prm :=
  Finsupp.linearCombination (R_171.K prm) fun w : NW => word prm w.val

theorem toS_sgl {l : List Gen} (h : normalB l = true) : toS prm (sgl prm l) = word prm l := by
  rw [sgl_of_normal prm h, toS, Finsupp.linearCombination_single, one_smul]

theorem toS_sgl_any (l : List Gen) : toS prm (sgl prm l) = if normalB l = true then word prm l
    else 0 := by
  by_cases h : normalB l = true
  · simp [toS_sgl prm h, h]
  · simp [sgl, h]

theorem word_eCons (l : List Gen) : word prm (eCons l) = gen prm .e * word prm l := by
  match l with
  | [] => simp [eCons]
  | .e :: l => simp [eCons, ← mul_assoc, gen_e, e_mul_e]
  | .x i :: l => simp [eCons]
  | .y i :: l => simp [eCons]

/-- **The spanning step**: `toS (a · w) = a * w` for a generator `a` and a normal word `w`. -/
theorem toS_actW (t : Gen) {l : List Gen} (h : normalB l = true) :
    toS prm (actW prm t l) = gen prm t * word prm l := by
  match t, l with
  | .e, l => rw [actW, toS_sgl prm (eCons_normal h), word_eCons]
  | .x i, .y j :: l =>
      simp only [actW]
      split_ifs with hij
      · obtain ⟨rfl, rfl⟩ := hij
        have hl := normalB_tail h
        have hxy : normalB (.x 0 :: .y 0 :: l) = true := by
          refine normalB_cons (normalB_cons hl ?_) (by simp [badPair])
          intro b hb
          match l, hb with
          | b :: l'', rfl =>
              rw [normalB_cons_cons] at h
              cases b <;> simp_all [badPair]
        rw [map_sub, toS_sgl prm hl, toS_sgl prm hxy]
        simp only [word_cons, gen_x, gen_y, ← mul_assoc]
        have := x_mul_y_add prm
        rw [show x prm 1 * y prm 1 = 1 - x prm 0 * y prm 0 by rw [← this]; abel]
        rw [sub_mul, one_mul]
      · have hn : normalB (.x i :: .y j :: l) = true := normalB_cons h (by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', badPair,
            decide_eq_false_iff_not]
          exact hij)
        rw [toS_sgl prm hn, word_cons]
  | .x i, [] => rw [actW_x_of_not prm (by simp), toS_sgl prm (by rfl)]; simp
  | .x i, .e :: l =>
      rw [actW_x_of_not prm (by simp), toS_sgl prm (normalB_cons h (by simp [badPair])),
        word_cons]
  | .x i, .x j :: l =>
      rw [actW_x_of_not prm (by simp), toS_sgl prm (normalB_cons h (by simp [badPair])),
        word_cons]
  | .y i, .x j :: l =>
      simp only [actW, word_cons, ← mul_assoc, gen_x, gen_y, y_mul_x]
      split_ifs with hij
      · rw [toS_sgl prm (normalB_tail h), one_mul]
      · rw [map_zero, zero_mul]
  | .y i, [] => rw [actW_y_of_not prm (by simp), toS_sgl prm (by rfl)]; simp
  | .y i, .e :: l =>
      rw [actW_y_of_not prm (by simp), toS_sgl prm (normalB_cons h (by simp [badPair])),
        word_cons]
  | .y i, .y j :: l =>
      rw [actW_y_of_not prm (by simp), toS_sgl prm (normalB_cons h (by simp [badPair])),
        word_cons]

theorem gen_mul_toS (t : Gen) (v : NV prm) : gen prm t * toS prm v = toS prm (act prm t v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, mul_add, hv, hw, map_add, map_add]
  | single w c =>
      rw [show Finsupp.single w c = c • Finsupp.single w (1 : K prm) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
        mul_smul_comm, ← sgl_val, toS_sgl prm w.property, act_sgl prm t w.property, toS_actW prm t w.property]

theorem mk_mul_toS (X : Free prm) (v : NV prm) :
    mk prm X * toS prm v = toS prm (nfRepFree prm X v) := by
  induction X using FreeAlgebra.induction generalizing v with
  | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, Module.algebraMap_end_apply,
        map_smul]
  | grade1 t =>
      rw [show FreeAlgebra.ι (K prm) t = g prm t from rfl, nfRepFree_g]
      exact gen_mul_toS prm t v
  | add X Y hX hY => rw [map_add, add_mul, hX, hY, map_add, LinearMap.add_apply, map_add]
  | mul X Y hX hY => rw [map_mul, mul_assoc, hY, hX, map_mul, mul_apply_eq_comp]

/-- The normal-form coefficients of an element. -/
noncomputable def coefVec (s : R_171 prm) : NV prm := nfRep prm s (sgl prm [])

theorem toS_coefVec (s : R_171 prm) : toS prm (coefVec prm s) = s := by
  obtain ⟨X, rfl⟩ := mk_surjective prm s
  rw [coefVec, nfRep_mk, ← mk_mul_toS, toS_sgl prm (by rfl), word_nil, mul_one]

theorem nfRep_word {l : List Gen} (h : normalB l = true) :
    nfRep prm (word prm l) (sgl prm []) = sgl prm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [word_cons, map_mul, mul_apply_eq_comp, ih (normalB_tail h), nfRep_gen,
        act_sgl prm a (normalB_tail h), actW_of_normal_cons prm h]

/-- Left multiplication by a word that stays normal is concatenation. -/
theorem nfRep_word_append {u v : List Gen} (h : normalB (u ++ v) = true) :
    nfRep prm (word prm u) (sgl prm v) = sgl prm (u ++ v) := by
  induction u with
  | nil => simp
  | cons a u ih =>
      rw [List.cons_append] at h
      rw [word_cons, map_mul, mul_apply_eq_comp, ih (normalB_tail h), nfRep_gen,
        act_sgl prm a (normalB_tail h), actW_of_normal_cons prm h, List.cons_append]

theorem nfRep_mem_SufW {P : List Gen} (hP : ∃ r, P = .e :: r) (s : R_171 prm) {v : NV prm}
    (hv : v ∈ SufW prm P) : nfRep prm s v ∈ SufW prm P := by
  obtain ⟨X, rfl⟩ := mk_surjective prm s
  rw [nfRep_mk]
  induction X using FreeAlgebra.induction generalizing v with
  | grade0 r =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ hv
  | grade1 t =>
      rw [show FreeAlgebra.ι (K prm) t = g prm t from rfl, nfRepFree_g]
      exact act_mem_SufW prm hP t hv
  | add X Y hX hY => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hX hv) (hY hv)
  | mul X Y hX hY => rw [map_mul, mul_apply_eq_comp]; exact hX (hY hv)

/-- A normal word ending in `e` merged with a normal word starting with `e` is normal. -/
theorem normalB_merge {w v : List Gen} (hw : normalB w = true) (hlast : w.getLast? = some .e)
    (hv : normalB (.e :: v) = true) : normalB (w ++ v) = true := by
  refine normalB_append hw (normalB_tail hv) fun a ha b hb => ?_
  rw [hlast, Option.mem_some_iff] at ha
  subst ha
  match v, hb, hv with
  | b :: l'', rfl, hv =>
      rw [normalB_cons_cons] at hv
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
      exact hv.1

/-- **Merging product**: a normal word ending in `e` times a normal word starting with `e` is
their concatenation with the two `e`'s merged. -/
theorem nfRep_word_merge {w v : List Gen} (hw : normalB w = true) (hlast : w.getLast? = some .e)
    (hv : normalB (.e :: v) = true) :
    nfRep prm (word prm w) (sgl prm (.e :: v)) = sgl prm (w ++ v) := by
  have hn := normalB_merge hw hlast hv
  obtain ⟨w₀, rfl⟩ : ∃ w₀, w = w₀ ++ [.e] := List.getLast?_eq_some_iff.mp hlast
  rw [word_append, map_mul, mul_apply_eq_comp]
  have e2 : nfRep prm (word prm [.e]) (sgl prm (.e :: v)) = sgl prm (.e :: v) := by
    rw [word_cons, word_nil, mul_one, nfRep_gen, act_sgl prm _ hv]
    rfl
  rw [e2, nfRep_word_append prm (by simpa using hn)]
  simp

/-- `toS V` acts as the corresponding combination of words. -/
theorem nfRep_toS_apply (V : NV prm) (u : NV prm) :
    nfRep prm (toS prm V) u = ∑ w ∈ V.support, V w • nfRep prm (word prm w.val) u := by
  rw [toS, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]

theorem coefVec_word {l : List Gen} (h : normalB l = true) :
    coefVec prm (word prm l) = sgl prm l := nfRep_word prm h

theorem coefVec_toS (v : NV prm) : coefVec prm (toS prm v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [coefVec]
  | add v w hv hw => rw [map_add, coefVec, map_add, LinearMap.add_apply, ← coefVec, ← coefVec,
      hv, hw]
  | single w c =>
      rw [show Finsupp.single w c = c • Finsupp.single w (1 : K prm) by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, coefVec, map_smul,
        LinearMap.smul_apply, ← coefVec, ← sgl_val, toS_sgl prm w.property, coefVec_word prm w.property]

theorem coefVec_injective : Function.Injective (coefVec prm) := fun a b h => by
  rw [← toS_coefVec prm a, h, toS_coefVec]

theorem coefVec_eq_zero {s : R_171 prm} : coefVec prm s = 0 ↔ s = 0 := by
  constructor
  · intro h; rw [← toS_coefVec prm s, h, map_zero]
  · rintro rfl; simp [coefVec]

theorem coefVec_mul (a b : R_171 prm) : coefVec prm (a * b) = nfRep prm a (coefVec prm b) := by
  rw [coefVec, map_mul, mul_apply_eq_comp, ← coefVec]

/-- The normal words are linearly independent: a normal word is nonzero. -/
theorem word_ne_zero {l : List Gen} (h : normalB l = true) : word prm l ≠ 0 := by
  intro h0
  have := coefVec_word prm h
  rw [h0, (coefVec_eq_zero prm).mpr rfl] at this
  exact sgl_ne_zero prm h this.symm

end R_171

end DartLean
