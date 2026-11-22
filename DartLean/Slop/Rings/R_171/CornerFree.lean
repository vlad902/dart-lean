module

public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Rings.R_171.NormalForm

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000171` is prime, and its corner `eSe` is a free algebra

`S = R_171 = k⟨e, x₀, x₁, y₀, y₁ ∣ e² = e, yᵢxⱼ = δᵢⱼ, x₀y₀ + x₁y₁ = 1⟩`, with the normal-word
basis of `DartLean/Slop/Rings/R_171/NormalForm.lean` (words avoiding `ee`, `yᵢxⱼ`, `x₁y₁`).

* **Prime** (`R_171.prime`): for `a, b ≠ 0` put `c = y₀ e x₀`.  Every concatenation
  `w · y₀ e x₀ · v` of normal words is normal (`y₀` may follow, and `x₀` may precede, any letter),
  so `a c b = ∑ αʷ βᵛ (w y₀ e x₀ v)`; the coefficient of `w₀ y₀ e x₀ v₀` for `w₀`, `v₀` of maximal
  length in the supports is `αʷ⁰ βᵛ⁰ ≠ 0`.
* **`eSe` is free** (`R_171.cornerEquiv`): let `B` be the set of nonempty normal words without `e`
  (countably infinite, `σ : ℕ ≃ B`).  `zₙ ↦ e σ(n) e` gives a ring isomorphism
  `k⟨z₀, z₁, …⟩ = MonoidAlgebra k (FreeMonoid ℕ) ≃+* eSe`: the monomial `zₙ₁ ⋯ zₙᵣ` goes to the
  normal word `e σ(n₁) e ⋯ e σ(nᵣ) e` (`encW`), and these are distinct (injectivity); a normal
  word `w` has `e w e` equal to the product of the `z`'s of its maximal `e`-free blocks
  (surjectivity).
-/

namespace R_171

/-! ### Word lemmas -/

theorem normalB_of_append_left : ∀ {u v : List Gen}, normalB (u ++ v) = true → normalB u = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: u, v, h => by
      rw [List.cons_append, List.cons_append, normalB_cons_cons] at h
      rw [normalB_cons_cons]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, normalB_of_append_left (u := b :: u) (v := v) h.2⟩

theorem normalB_of_append_right : ∀ {u v : List Gen}, normalB (u ++ v) = true → normalB v = true
  | [], _, h => h
  | _ :: u, _, h => normalB_of_append_right (u := u) (normalB_tail h)

theorem badPair_ne_e_e {a : Gen} (ha : a ≠ .e) : badPair a .e = false := by
  cases a <;> simp_all [badPair]

theorem badPair_e_ne_e {b : Gen} (hb : b ≠ .e) : badPair .e b = false := by
  cases b <;> simp_all [badPair]

theorem badPair_any_y0 (a : Gen) : badPair a (.y 0) = false := by
  cases a <;> simp [badPair]

theorem badPair_x0_any (b : Gen) : badPair (.x 0) b = false := by
  cases b <;> simp [badPair]

/-- The connector `y₀ e x₀`. -/
def cw : List Gen := [.y 0, .e, .x 0]

theorem normalB_sandwich {w v : List Gen} (hw : normalB w = true) (hv : normalB v = true) :
    normalB (w ++ (cw ++ v)) = true := by
  refine normalB_append hw (normalB_append rfl hv ?_) ?_
  · intro a ha b _
    have ha' : a = .x 0 := by simpa [cw, eq_comm] using ha
    subst ha'
    exact badPair_x0_any b
  · intro a _ b hb
    have hb' : b = .y 0 := by simpa [cw, eq_comm] using hb
    subst hb'
    exact badPair_any_y0 a

theorem sandwich_inj {w w₀ v v₀ : List Gen} (hw : w.length ≤ w₀.length)
    (hv : v.length ≤ v₀.length) (h : w ++ (cw ++ v) = w₀ ++ (cw ++ v₀)) : w = w₀ ∧ v = v₀ := by
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hlw : w.length = w₀.length := by omega
  obtain ⟨h1, h2⟩ := List.append_inj h hlw
  exact ⟨h1, List.append_cancel_left h2⟩

end R_171

namespace R_171

open R_171

variable (prm : R_171.Param.{u})

/-! ### Primeness -/

theorem toS_eq_sum (A : NV prm) : toS prm A = ∑ w ∈ A.support, A w • word prm w.val := by
  rw [toS, Finsupp.linearCombination_apply, Finsupp.sum]

/-- **`R_171` is prime**: `a · (y₀ e x₀) · b ≠ 0` for `a, b ≠ 0`. -/
theorem prime (a b : R_171 prm) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ c, a * c * b ≠ 0 := by
  set A := coefVec prm a
  set B := coefVec prm b
  have hA : A.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => ha ((coefVec_eq_zero prm).mp h)
  have hB : B.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hb ((coefVec_eq_zero prm).mp h)
  obtain ⟨w₀, hw₀, hw₀max⟩ := A.support.exists_max_image (fun w : NW => w.val.length) hA
  obtain ⟨v₀, hv₀, hv₀max⟩ := B.support.exists_max_image (fun w : NW => w.val.length) hB
  refine ⟨word prm cw, fun h0 => ?_⟩
  -- coefficient vector of `a * c * b`
  have hcb : coefVec prm (word prm cw * b) = ∑ v ∈ B.support, B v • sgl prm (cw ++ v.val) := by
    rw [coefVec_mul]
    change nfRep prm (word prm cw) B = _
    conv_lhs => rw [vec_eq_sum prm B]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, nfRep_word_append prm (normalB_append rfl v.property fun x hx y _ => by
      have hx' : x = .x 0 := by simpa [cw, eq_comm] using hx
      subst hx'; exact badPair_x0_any y)]
  have hacb : coefVec prm (a * word prm cw * b) =
      ∑ v ∈ B.support, B v • ∑ w ∈ A.support, A w • sgl prm (w.val ++ (cw ++ v.val)) := by
    rw [mul_assoc, coefVec_mul, hcb, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, ← toS_coefVec prm a, DartLean.R_171.nfRep_toS_apply]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nfRep_word_append prm (normalB_sandwich w.property v.property)]
  rw [h0, (coefVec_eq_zero prm).mpr rfl] at hacb
  have hc := congrArg (fun V : NV prm => V ⟨w₀.val ++ (cw ++ v₀.val), normalB_sandwich w₀.property v₀.property⟩)
    hacb
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, sgl_apply] at hc
  rw [Finset.sum_eq_single v₀, Finset.sum_eq_single w₀] at hc
  · simp only [↓reduceIte, mul_one] at hc
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hv₀) (Finsupp.mem_support_iff.mp hw₀) hc.symm
  · intro w hw hne
    rw [ite_eq_right_iff.mpr fun heq => absurd (Subtype.ext (sandwich_inj (hw₀max w hw)
      le_rfl heq).1) hne, mul_zero]
  · intro h; exact absurd hw₀ h
  · intro v hv hne
    rw [Finset.sum_eq_zero, mul_zero]
    intro w hw
    rw [ite_eq_right_iff.mpr fun heq => absurd (Subtype.ext (sandwich_inj (hw₀max w hw)
      (hv₀max v hv) heq).2) hne, mul_zero]
  · intro h; exact absurd hv₀ h

end R_171

/-! ### The corner `eSe` is the free algebra on the `e`-free normal words -/

namespace R_171

/-- The `e`-free nonempty normal words: the letters `b` of `eSe = k⟨e b e⟩`. -/
def Blk : Type := {l : List Gen // normalB l = true ∧ l ≠ [] ∧ Gen.e ∉ l}

/-- A code for the generators. -/
def genCode : Gen → ℕ
  | .e => 0
  | .x i => 1 + i.val
  | .y i => 3 + i.val

theorem genCode_injective : Function.Injective genCode := by
  intro a b h
  rcases a with _ | i | i <;> rcases b with _ | j | j <;> simp only [genCode] at h <;>
    first | rfl | omega | (congr 1; exact Fin.ext (by omega))

instance : Countable Gen := genCode_injective.countable

instance : Countable Blk :=
  inferInstanceAs (Countable {l : List Gen // normalB l = true ∧ l ≠ [] ∧ Gen.e ∉ l})

theorem normalB_replicate_x0 (n : ℕ) : normalB (List.replicate n (Gen.x 0)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact normalB_cons ih fun b _ => badPair_x0_any b

instance : Infinite Blk :=
  Infinite.of_injective (fun n : ℕ => (⟨List.replicate (n + 1) (Gen.x 0),
      normalB_replicate_x0 _, by simp, by simp⟩ : Blk))
    fun a b h => by
      have := congrArg (fun l : Blk => l.val.length) h
      simpa using this

/-- An enumeration of the letters `b`. -/
noncomputable def σ : ℕ ≃ Blk := Classical.choice nonempty_equiv_of_countable

/-- The normal word `e σ(n₁) e ⋯ e σ(nᵣ) e` of the monomial `zₙ₁ ⋯ zₙᵣ`. -/
noncomputable def encW : List ℕ → List Gen
  | [] => [.e]
  | n :: l => .e :: ((σ n).val ++ encW l)

theorem encW_head (l : List ℕ) : (encW l).head? = some .e := by
  cases l <;> rfl

theorem normalB_encW (l : List ℕ) : normalB (encW l) = true := by
  induction l with
  | nil => rfl
  | cons n l ih =>
      obtain ⟨hn, hne, he⟩ := (σ n).property
      refine normalB_cons (normalB_append hn ih fun a ha b hb => ?_) fun b hb => ?_
      · have hb' : b = .e := by rw [encW_head] at hb; simpa [eq_comm] using hb
        rw [hb']
        exact badPair_ne_e_e fun h => he (by have := List.mem_of_getLast? ha; rwa [h] at this)
      · obtain ⟨c, l', hc⟩ := List.exists_cons_of_ne_nil hne
        have hbc : b = c := by rw [hc] at hb; simpa [eq_comm] using hb
        have hcm : c ∈ (σ n).val := by rw [hc]; exact List.mem_cons_self
        exact badPair_e_ne_e fun h => he (by rw [hbc] at h; rwa [h] at hcm)

theorem split_e : ∀ (u u' X Y : List Gen), Gen.e ∉ u → Gen.e ∉ u' → X.head? = some .e →
    Y.head? = some .e → u ++ X = u' ++ Y → u = u' ∧ X = Y
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], b :: u', X, _, _, hu', hX, _, h => by
      rw [List.nil_append] at h; subst h
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hX
      exact absurd (hX ▸ List.mem_cons_self) hu'
  | a :: u, [], _, Y, hu, _, _, hY, h => by
      rw [List.nil_append] at h; subst h
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hY
      exact absurd (hY ▸ List.mem_cons_self) hu
  | a :: u, b :: u', X, Y, hu, hu', hX, hY, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := split_e u u' X Y (fun hm => hu (List.mem_cons_of_mem _ hm))
        (fun hm => hu' (List.mem_cons_of_mem _ hm)) hX hY h.2
      exact ⟨by rw [h.1, h1], h2⟩

theorem encW_injective : Function.Injective encW := by
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l' with
      | nil => rfl
      | cons n l' =>
          simp only [encW, List.cons.injEq, true_and] at h
          exact absurd (List.append_eq_nil_iff.mp h.symm).1 (σ n).property.2.1
  | cons n l ih =>
      intro l' h
      cases l' with
      | nil =>
          simp only [encW, List.cons.injEq, true_and] at h
          exact absurd (List.append_eq_nil_iff.mp h).1 (σ n).property.2.1
      | cons n' l' =>
          simp only [encW, List.cons.injEq, true_and] at h
          obtain ⟨h1, h2⟩ := split_e _ _ _ _ (σ n).property.2.2 (σ n').property.2.2 (encW_head l)
            (encW_head l') h
          rw [σ.injective (Subtype.ext h1), ih h2]

end R_171

namespace R_171

open R_171 Corner

variable (prm : R_171.Param.{u})

/-- The corner `eSe`. -/
abbrev C : Type u := (e_isIdempotentElem prm).Corner

theorem one_C_val : (1 : C prm).val = e prm := rfl

theorem smul_e_mem (c : K prm) : c • e prm ∈ Subsemigroup.corner (e prm) :=
  (Subsemigroup.mem_corner_iff (e_isIdempotentElem prm)).mpr
    ⟨by rw [mul_smul_comm, e_mul_e], by rw [smul_mul_assoc, e_mul_e]⟩

/-- Scalars of the corner: `c ↦ c e`. -/
noncomputable def fK : K prm →+* C prm where
  toFun c := ⟨c • e prm, smul_e_mem prm c⟩
  map_one' := Subtype.ext (by simp [one_C_val])
  map_mul' a b := Subtype.ext (by
    change (a * b) • e prm = (a • e prm) * (b • e prm)
    rw [smul_mul_smul_comm, e_mul_e, mul_smul])
  map_zero' := Subtype.ext (by simp; rfl)
  map_add' a b := Subtype.ext (by
    change (a + b) • e prm = a • e prm + b • e prm
    rw [add_smul])

theorem fK_val (c : K prm) : (fK prm c).val = c • e prm := rfl

/-- The generator `zₙ = e σ(n) e`. -/
noncomputable def z (n : ℕ) : C prm := proj (e_isIdempotentElem prm) (word prm (σ n).val)

/-- `zₙ ↦ e σ(n) e` on monomials. -/
noncomputable def gHom : FreeMonoid ℕ →* C prm := FreeMonoid.lift (z prm)

theorem fK_commute (c : K prm) (u : FreeMonoid ℕ) : Commute (fK prm c) (gHom prm u) := by
  refine Subtype.ext ?_
  change (c • e prm) * (gHom prm u).val = (gHom prm u).val * (c • e prm)
  rw [smul_mul_assoc, mul_smul_comm, mul_val, val_mul]

/-- **The isomorphism** `k⟨z₀, z₁, …⟩ → eSe`. -/
noncomputable def Φ : MonoidAlgebra (K prm) (FreeMonoid ℕ) →+* C prm :=
  MonoidAlgebra.liftNCRingHom (fK prm) (gHom prm) (fK_commute prm)

theorem word_encW (l : List ℕ) : word prm (encW l) = e prm * word prm (encW l) := by
  cases l <;> simp [encW, ← mul_assoc, ← gen_e, show gen prm .e * gen prm .e = gen prm .e from
    e_mul_e prm]

theorem prod_z_val (l : List ℕ) : ((l.map (z prm)).prod).val = word prm (encW l) := by
  induction l with
  | nil => simp [encW, one_C_val, gen_e]
  | cons n l ih =>
      rw [List.map_cons, List.prod_cons]
      change (z prm n).val * ((l.map (z prm)).prod).val = _
      rw [ih, z, proj_val]
      simp only [encW, word_cons, word_append, gen_e]
      conv_rhs => rw [word_encW prm l]
      simp only [mul_assoc]

theorem gHom_val (u : FreeMonoid ℕ) : (gHom prm u).val = word prm (encW u.toList) := by
  rw [gHom, FreeMonoid.lift_apply, prod_z_val]

theorem Φ_single_val (u : FreeMonoid ℕ) (c : K prm) :
    (Φ prm (MonoidAlgebra.single u c)).val = c • word prm (encW u.toList) := by
  rw [Φ, MonoidAlgebra.liftNCRingHom_single]
  change (c • e prm) * (gHom prm u).val = _
  rw [smul_mul_assoc, mul_val, gHom_val]

/-- The coefficient vector of the image of `a`. -/
noncomputable def Ψ (a : MonoidAlgebra (K prm) (FreeMonoid ℕ)) : NV prm :=
  Finsupp.linearCombination (K prm) (fun u : FreeMonoid ℕ => sgl prm (encW u.toList)) a.coeff

theorem coefVec_add (x y : R_171 prm) : coefVec prm (x + y) = coefVec prm x + coefVec prm y := by
  simp [coefVec, map_add]

theorem coefVec_smul (c : K prm) (x : R_171 prm) : coefVec prm (c • x) = c • coefVec prm x := by
  simp [coefVec, map_smul]

theorem coefVec_Φ (a : MonoidAlgebra (K prm) (FreeMonoid ℕ)) :
    coefVec prm (Φ prm a).val = Ψ prm a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
      rw [map_zero, show (Subtype.val (0 : C prm) : R_171 prm) = 0 from rfl,
        (coefVec_eq_zero prm).mpr rfl]
      simp [Ψ]
  | add a b ha hb =>
      rw [map_add]
      change coefVec prm ((Φ prm a).val + (Φ prm b).val) = _
      rw [coefVec_add, ha, hb, Ψ, Ψ, Ψ, MonoidAlgebra.coeff_add, map_add]
  | single u c =>
      rw [Φ_single_val, coefVec_smul, coefVec_word prm (normalB_encW _), Ψ,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

theorem Φ_injective : Function.Injective (Φ prm) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hΨ : Ψ prm a = 0 := by
    rw [← coefVec_Φ, ha]; exact (coefVec_eq_zero prm).mpr rfl
  refine MonoidAlgebra.coeff_injective ?_
  change a.coeff = 0
  by_contra hne
  obtain ⟨u₀, hu₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hc := congrArg (fun V : NV prm => V ⟨encW u₀.toList, normalB_encW _⟩) hΨ
  simp only [Ψ, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, sgl_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single u₀] at hc
  · simp only [↓reduceIte] at hc
    exact (Finsupp.mem_support_iff.mp hu₀) hc
  · intro b _ hb
    rw [ite_eq_right_iff.mpr fun h => absurd (FreeMonoid.ext
      (encW_injective h)) hb]
  · intro h; exact absurd hu₀ h

theorem proj_smul (c : K prm) (s : R_171 prm) :
    proj (e_isIdempotentElem prm) (c • s) = fK prm c * proj (e_isIdempotentElem prm) s := by
  refine Subtype.ext ?_
  change e prm * (c • s) * e prm = (c • e prm) * (e prm * s * e prm)
  simp only [smul_mul_assoc, mul_smul_comm, ← mul_assoc, e_mul_e]

theorem fK_mem_range (c : K prm) : fK prm c ∈ (Φ prm).range :=
  ⟨MonoidAlgebra.single 1 c, by rw [Φ, MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]⟩

/-- `e w e` for an `e`-free normal word. -/
theorem proj_word_mem_of_e_free {w : List Gen} (hw : normalB w = true) (he : Gen.e ∉ w) :
    proj (e_isIdempotentElem prm) (word prm w) ∈ (Φ prm).range := by
  rcases eq_or_ne w [] with rfl | hne
  · refine ⟨1, ?_⟩
    rw [map_one]
    exact Subtype.ext (by simp [proj_val, one_C_val, e_mul_e])
  · let b : Blk := ⟨w, hw, hne, he⟩
    refine ⟨MonoidAlgebra.single (FreeMonoid.of (σ.symm b)) 1, ?_⟩
    rw [Φ, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul, gHom, FreeMonoid.lift_eval_of,
      z, Equiv.apply_symm_apply]

theorem proj_word_append_e (u w : List Gen) :
    proj (e_isIdempotentElem prm) (word prm (u ++ .e :: w)) =
      proj (e_isIdempotentElem prm) (word prm u) * proj (e_isIdempotentElem prm) (word prm w) := by
  refine Subtype.ext ?_
  change e prm * word prm (u ++ .e :: w) * e prm =
    (e prm * word prm u * e prm) * (e prm * word prm w * e prm)
  rw [word_append, word_cons, gen_e]
  have h := e_mul_e prm
  calc e prm * (word prm u * (e prm * word prm w)) * e prm
      = e prm * word prm u * e prm * word prm w * e prm := by noncomm_ring
    _ = e prm * word prm u * (e prm * e prm) * word prm w * e prm := by rw [h]
    _ = _ := by noncomm_ring

theorem proj_word_mem : ∀ (w : List Gen) (u : List Gen), Gen.e ∉ u →
    normalB (u ++ w) = true → proj (e_isIdempotentElem prm) (word prm (u ++ w)) ∈ (Φ prm).range
  | [], u, hu, h => by
      rw [List.append_nil] at h ⊢; exact proj_word_mem_of_e_free prm h hu
  | g :: w, u, hu, h => by
      by_cases hg : g = .e
      · subst hg
        rw [proj_word_append_e]
        refine Subring.mul_mem _ (proj_word_mem_of_e_free prm (normalB_of_append_left h) hu) ?_
        have hw : normalB w = true := normalB_tail (normalB_of_append_right h)
        simpa using proj_word_mem w [] (by simp) hw
      · have := proj_word_mem w (u ++ [g]) (by simp [hu, Ne.symm hg]) (by simpa using h)
        simpa using this

theorem Φ_surjective : Function.Surjective (Φ prm) := by
  intro q
  have hq : q = proj (e_isIdempotentElem prm) q.val := (proj_apply_val _ q).symm
  rw [hq, ← toS_coefVec prm q.val, toS_eq_sum]
  let P : R_171 prm →+ C prm :=
    { toFun := proj (e_isIdempotentElem prm)
      map_zero' := proj_zero _
      map_add' := proj_add _ }
  change P _ ∈ (Φ prm).range
  rw [map_sum]
  refine Subring.sum_mem _ fun w _ => ?_
  change proj (e_isIdempotentElem prm) _ ∈ _
  rw [proj_smul]
  exact Subring.mul_mem _ (fK_mem_range prm _) (proj_word_mem prm w.val [] (by simp) w.property)

/-- **FREE**: `eSe ≅ k⟨z₀, z₁, …⟩`. -/
noncomputable def cornerEquiv : MonoidAlgebra (K prm) (FreeMonoid ℕ) ≃+* C prm :=
  RingEquiv.ofBijective (Φ prm) ⟨Φ_injective prm, Φ_surjective prm⟩

end R_171

end DartLean
