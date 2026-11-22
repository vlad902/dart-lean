module

public import DartLean.Slop.Rings.R_189.P_14
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace DartLean

/-! # The point-set retractions `π_Y` of `RING_000189`

For `Y ⊆ ℝ` let `F(Y)` be the vertices of `E_{F(ℝ)}` contained in `Y`. The algebra map
`π_Y : R_189 → R_189` keeps a vertex `v` (an edge `e`, a ghost edge `e*`) when `v ⊆ Y`
(`r(e) ⊆ Y`) and kills it otherwise. It is the retraction of `R_189` onto its subalgebra
`ℚ + C(E_{F(Y)})`, and its kernel is the ideal spanned by the monomials `p q*` whose common range
leaves `Y`.

Main facts:
* `pi_comp` : `π_Y ∘ π_Z = π_{Y ∩ Z}`, and `pi_univ` : `π_univ = id`;
* `pi_basisFam` : `π_Y` fixes a monomial whose range lies in `Y` and kills the others;
* `exists_finite_pi_eq` : every element is fixed by `π_T` for some finite `T`;
* `mul_eq_zero_of_pi` : the orthogonality of the two "new" parts over disjoint extensions;
* `countable_fix` : the subalgebra `{x | π_T x = x}` is countable for countable `T`;
* `exists_mul_mul_of_pi` : that subalgebra is von Neumann regular.
-/

namespace R_189

open CohnPath

/-- A vertex lies in `F(Y)`. -/
def VIn (Y : Set ℝ) (v : Vert189) : Prop := ∀ a ∈ (v.val : Finset ℝ), a ∈ Y

theorem VIn.mono {Y Z : Set ℝ} {v : Vert189} (h : VIn Y v) (hYZ : Y ⊆ Z) : VIn Z v :=
  fun a ha => hYZ (h a ha)

theorem VIn.of_subset {Y : Set ℝ} {v w : Vert189} (h : VIn Y w)
    (hvw : (v.val : Finset ℝ) ⊆ w.val) : VIn Y v :=
  fun a ha => h a (hvw ha)

theorem VIn_inter {Y Z : Set ℝ} {v : Vert189} : VIn (Y ∩ Z) v ↔ VIn Y v ∧ VIn Z v :=
  ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

theorem VIn_univ (v : Vert189) : VIn Set.univ v := fun _ _ => trivial

theorem VIn_src {Y : Set ℝ} {e : Edge189} (h : VIn Y (rng189 e)) : VIn Y (src189 e) :=
  h.of_subset (src_ssubset_rng e).subset

open scoped Classical in
/-- The generator map defining `π_Y`. -/
noncomputable def genPi (Y : Set ℝ) : Gen189 → R_189
  | .vert v => if VIn Y v then S189.pv v else 0
  | .edge e => if VIn Y (rng189 e) then S189.pe e else 0
  | .star e => if VIn Y (rng189 e) then S189.ps e else 0

open scoped Classical in
/-- **The retraction `π_Y`.** -/
noncomputable def pi (Y : Set ℝ) : R_189 →ₐ[ℚ] R_189 :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (genPi Y), by
    intro a b h
    induction h with
    | V_same v =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi]
        split_ifs
        · exact S189.v_same v
        · exact mul_zero 0
    | V_diff v w hvw =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi, map_zero]
        split_ifs <;> try simp only [mul_zero, zero_mul]
        exact S189.v_diff v w hvw
    | E1_src e =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi]
        by_cases h : VIn Y (rng189 e)
        · simp only [h, VIn_src h, ↓reduceIte]; exact S189.e1_src e
        · simp only [h, ↓reduceIte, mul_zero]
    | E1_rng e =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi]
        split_ifs
        · exact S189.e1_rng e
        · exact mul_zero 0
    | E2_rng e =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi]
        split_ifs
        · exact S189.e2_rng e
        · exact mul_zero 0
    | E2_src e =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi]
        by_cases h : VIn Y (rng189 e)
        · simp only [h, VIn_src h, ↓reduceIte]; exact S189.e2_src e
        · simp only [h, ↓reduceIte, zero_mul]
    | CK1_same e =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi]
        split_ifs
        · exact S189.ck1_same e
        · exact mul_zero 0
    | CK1_diff e f hef =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, genPi, map_zero]
        split_ifs <;> try simp only [mul_zero, zero_mul]
        exact S189.ck1_diff e f hef⟩

theorem pi_mk (Y : Set ℝ) (a : FreeAlgebra ℚ Gen189) :
    pi Y (mk189 a) = FreeAlgebra.lift ℚ (genPi Y) a :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ a

open scoped Classical in
theorem pi_pv (Y : Set ℝ) (v : Vert189) :
    pi Y (S189.pv v) = if VIn Y v then S189.pv v else 0 := by
  simp [pi_mk, g189, genPi]

open scoped Classical in
theorem pi_pe (Y : Set ℝ) (e : Edge189) :
    pi Y (S189.pe e) = if VIn Y (rng189 e) then S189.pe e else 0 := by
  simp [pi_mk, g189, genPi]

open scoped Classical in
theorem pi_ps (Y : Set ℝ) (e : Edge189) :
    pi Y (S189.ps e) = if VIn Y (rng189 e) then S189.ps e else 0 := by
  simp [pi_mk, g189, genPi]

/-- Two algebra maps out of `R_189` agreeing on the Cuntz–Krieger generators are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra ℚ A] {f g : R_189 →ₐ[ℚ] A}
    (hv : ∀ v, f (S189.pv v) = g (S189.pv v)) (he : ∀ e, f (S189.pe e) = g (S189.pe e))
    (hs : ∀ e, f (S189.ps e) = g (S189.ps e)) : f = g := by
  have h1 : f.comp mk189 = g.comp mk189 := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    cases x with
    | vert v => exact hv v
    | edge e => exact he e
    | star e => exact hs e
  exact RingQuot.ringQuot_ext' ℚ f g h1

theorem pi_comp (Y Z : Set ℝ) : (pi Y).comp (pi Z) = pi (Y ∩ Z) := by
  classical
  refine algHom_ext (fun v => ?_) (fun e => ?_) (fun e => ?_)
  · rw [AlgHom.comp_apply, pi_pv Z, pi_pv (Y ∩ Z), VIn_inter]
    by_cases hY : VIn Y v <;> by_cases hZ : VIn Z v <;>
      simp only [hY, hZ, and_true, and_false, ↓reduceIte, map_zero, pi_pv]
  · rw [AlgHom.comp_apply, pi_pe Z, pi_pe (Y ∩ Z), VIn_inter]
    by_cases hY : VIn Y (rng189 e) <;> by_cases hZ : VIn Z (rng189 e) <;>
      simp only [hY, hZ, and_true, and_false, ↓reduceIte, map_zero, pi_pe]
  · rw [AlgHom.comp_apply, pi_ps Z, pi_ps (Y ∩ Z), VIn_inter]
    by_cases hY : VIn Y (rng189 e) <;> by_cases hZ : VIn Z (rng189 e) <;>
      simp only [hY, hZ, and_true, and_false, ↓reduceIte, map_zero, pi_ps]

theorem pi_pi (Y Z : Set ℝ) (x : R_189) : pi Y (pi Z x) = pi (Y ∩ Z) x := by
  rw [← pi_comp]; rfl

theorem pi_idem (Y : Set ℝ) (x : R_189) : pi Y (pi Y x) = pi Y x := by
  rw [pi_pi, Set.inter_self]

theorem pi_univ : pi Set.univ = AlgHom.id ℚ R_189 := by
  classical
  refine algHom_ext (fun v => ?_) (fun e => ?_) (fun e => ?_)
  · rw [pi_pv]; simp only [VIn_univ, ↓reduceIte, AlgHom.id_apply]
  · rw [pi_pe]; simp only [VIn_univ, ↓reduceIte, AlgHom.id_apply]
  · rw [pi_ps]; simp only [VIn_univ, ↓reduceIte, AlgHom.id_apply]

theorem pi_univ_apply (x : R_189) : pi Set.univ x = x := by
  rw [pi_univ]; rfl

/-- If `Y ⊆ Z` then `π_Y` factors through `π_Z`. -/
theorem pi_pi_of_subset {Y Z : Set ℝ} (h : Y ⊆ Z) (x : R_189) : pi Y (pi Z x) = pi Y x := by
  rw [pi_pi, Set.inter_eq_left.2 h]

theorem pi_pi_of_subset' {Y Z : Set ℝ} (h : Y ⊆ Z) (x : R_189) : pi Z (pi Y x) = pi Y x := by
  rw [pi_pi, Set.inter_eq_right.2 h]

/-! ### `π_Y` on monomials -/

open scoped Classical in
theorem pi_pth (Y : Set ℝ) {v : Vert189} {l : List Edge189} (hl : IsPath src189 rng189 v l) :
    pi Y (S189.pth v l) = if VIn Y (endp rng189 v l) then S189.pth v l else 0 := by
  induction l generalizing v with
  | nil => rw [CKSys.pth_nil, pi_pv]; rfl
  | cons e l ih =>
      obtain ⟨rfl, hl'⟩ := hl
      rw [CKSys.pth_cons, map_mul, map_mul, pi_pv, pi_pe, ih hl', endp_cons]
      by_cases h : VIn Y (endp rng189 (rng189 e) l)
      · have h1 : VIn Y (rng189 e) := h.of_subset (subset_endp hl')
        simp only [VIn_src h1, h1, h, ↓reduceIte]
      · simp only [h, ↓reduceIte, mul_zero]

open scoped Classical in
theorem pi_pths (Y : Set ℝ) {v : Vert189} {l : List Edge189} (hl : IsPath src189 rng189 v l) :
    pi Y (S189.pths v l) = if VIn Y (endp rng189 v l) then S189.pths v l else 0 := by
  induction l generalizing v with
  | nil => rw [CKSys.pths_nil, pi_pv]; rfl
  | cons e l ih =>
      obtain ⟨rfl, hl'⟩ := hl
      rw [CKSys.pths_cons, map_mul, map_mul, pi_pv, pi_ps, ih hl', endp_cons]
      by_cases h : VIn Y (endp rng189 (rng189 e) l)
      · have h1 : VIn Y (rng189 e) := h.of_subset (subset_endp hl')
        simp only [VIn_src h1, h1, h, ↓reduceIte]
      · simp only [h, ↓reduceIte, zero_mul]

/-- The range of a monomial index (`none`, the unit, has "range" `∅`, so it lies in every `Y`). -/
def IIn (Y : Set ℝ) : Option (PairIdx src189 rng189) → Prop
  | none => True
  | some x => VIn Y (endp rng189 x.v x.l)

theorem IIn_inter {Y Z : Set ℝ} {i : Option (PairIdx src189 rng189)} :
    IIn (Y ∩ Z) i ↔ IIn Y i ∧ IIn Z i := by
  cases i with
  | none => simp [IIn]
  | some x => exact VIn_inter

open scoped Classical in
theorem pi_basisFam (Y : Set ℝ) (i : Option (PairIdx src189 rng189)) :
    pi Y (S189.basisFam i) = if IIn Y i then S189.basisFam i else 0 := by
  cases i with
  | none => simp [IIn]
  | some x =>
      have hx := x.endp_eq
      simp only [CKSys.basisFam_some, map_mul]
      rw [pi_pth Y x.isPath_l, pi_pths Y x.isPath_k, ← hx]
      by_cases h : VIn Y (endp rng189 x.v x.l)
      · have h' : IIn Y (some x) := h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ IIn Y (some x) := h
        simp only [h, h', ↓reduceIte, mul_zero]

/-- A property that is additive, `ℚ`-homogeneous and true on monomials is true everywhere. -/
theorem induction_basis {motive : R_189 → Prop} (x : R_189)
    (hb : ∀ i, motive (S189.basisFam i)) (h0 : motive 0)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hsmul : ∀ (c : ℚ) a, motive a → motive (c • a)) : motive x := by
  have hx : x ∈ Submodule.span ℚ (Set.range S189.basisFam) := by
    rw [span_basisFam_eq_top]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hb i
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

/-! ### Finite support -/

/-- The finite set of reals carried by a monomial index. -/
def supp : Option (PairIdx src189 rng189) → Finset ℝ
  | none => ∅
  | some x => (endp rng189 x.v x.l).val

theorem IIn_supp (i : Option (PairIdx src189 rng189)) : IIn (supp i : Set ℝ) i := by
  cases i with
  | none => trivial
  | some x => exact fun a ha => ha

theorem IIn_iff_supp {Y : Set ℝ} {i : Option (PairIdx src189 rng189)} :
    IIn Y i ↔ (supp i : Set ℝ) ⊆ Y := by
  cases i with
  | none => simp [IIn, supp]
  | some x => exact ⟨fun h a ha => h a ha, fun h a ha => h ha⟩

/-- **Finite support**: every element is fixed by `π_T` for a finite `T`. -/
theorem exists_finite_pi_eq (x : R_189) : ∃ T : Finset ℝ, pi T x = x := by
  classical
  refine induction_basis (motive := fun x => ∃ T : Finset ℝ, pi (T : Set ℝ) x = x) x
    (fun i => ⟨supp i, ?_⟩) ⟨∅, map_zero _⟩ ?_ ?_
  · rw [pi_basisFam]; simp only [IIn_supp i, ↓reduceIte]
  · rintro a b ⟨T, hT⟩ ⟨T', hT'⟩
    refine ⟨T ∪ T', ?_⟩
    rw [map_add, ← hT, ← hT', pi_pi_of_subset' (by simp), pi_pi_of_subset' (by simp)]
  · rintro c a ⟨T, hT⟩
    exact ⟨T, by rw [map_smul, hT]⟩

/-- `π_Y x = π_{Y ∩ T} x` when `x` is carried by `T`. -/
theorem pi_eq_pi_inter {Y T : Set ℝ} {x : R_189} (hx : pi T x = x) :
    pi Y x = pi (Y ∩ T) x := by
  rw [← hx, pi_pi, pi_pi, Set.inter_assoc, Set.inter_self]

/-! ### Regularity of the fixed subalgebras -/

/-- `{x | π_Y x = x}` is von Neumann regular, with the quasi-inverse taken inside it. -/
theorem exists_mul_mul_of_pi {Y : Set ℝ} {a : R_189} (ha : pi Y a = a) :
    ∃ z, pi Y z = z ∧ a * z * a = a := by
  obtain ⟨z, hz⟩ := P_14_R_189 a
  refine ⟨pi Y z, pi_idem Y z, ?_⟩
  have := congrArg (pi Y) hz
  rw [map_mul, map_mul, ha] at this
  exact this.symm

/-! ### Orthogonality of the new parts -/

/-- Two monomials, the first with range inside `P` but not `Q`, the second with range inside `Q`
but not `P`, multiply to zero: a nonzero product `q* p'` would put one range on the other path,
hence inside the other range. -/
theorem basisFam_mul_eq_zero {P Q : Set ℝ} {i j : Option (PairIdx src189 rng189)}
    (hi : IIn P i) (hi' : ¬ IIn Q i) (hj : IIn Q j) (hj' : ¬ IIn P j) :
    S189.basisFam i * S189.basisFam j = 0 := by
  cases i with
  | none => exact absurd trivial hi'
  | some x =>
    cases j with
    | none => exact absurd trivial hj'
    | some y =>
      obtain ⟨xv, xl, xu, xk, hxl, hxk, hxe⟩ := x
      obtain ⟨yv, yl, yu, yk, hyl, hyk, hye⟩ := y
      simp only [IIn] at hi hi' hj hj'
      simp only [CKSys.basisFam_some]
      rw [mul_assoc, ← mul_assoc (S189.pths xu xk)]
      by_cases huv : xu = yv
      · subst huv
        by_cases hp : xk <+: yl
        · obtain ⟨t, rfl⟩ := hp
          exfalso
          apply hi'
          have h1 := subset_endp (hyl.of_append_right (l := xk) (m := t))
          rw [← endp_append, hye] at h1
          rw [hxe]
          rw [hye] at hj
          exact hj.of_subset h1
        · by_cases hq : yl <+: xk
          · obtain ⟨t, rfl⟩ := hq
            exfalso
            apply hj'
            have h1 := subset_endp (hxk.of_append_right (l := yl) (m := t))
            rw [← endp_append, ← hxe] at h1
            exact hi.of_subset h1
          · rw [S189.pths_mul_pth_eq_zero xu hp hq, zero_mul, mul_zero]
      · rw [S189.pths_mul_pth_of_ne xk yl huv, zero_mul, mul_zero]

/-- The "part of `x` new to `P` over `P ∩ Q`". -/
theorem pi_sub_pi_basisFam_mul {P Q : Set ℝ} (i j : Option (PairIdx src189 rng189)) :
    (pi P (S189.basisFam i) - pi (P ∩ Q) (S189.basisFam i)) *
      (pi Q (S189.basisFam j) - pi (P ∩ Q) (S189.basisFam j)) = 0 := by
  classical
  simp only [pi_basisFam, IIn_inter]
  by_cases hiP : IIn P i
  · by_cases hiQ : IIn Q i
    · simp [hiP, hiQ]
    · by_cases hjQ : IIn Q j
      · by_cases hjP : IIn P j
        · simp [hjP, hjQ]
        · simp only [hiP, hiQ, hjQ, hjP, ↓reduceIte, and_false, and_true, sub_zero]
          exact basisFam_mul_eq_zero hiP hiQ hjQ hjP
      · simp [hjQ]
  · simp [hiP]

/-- **Orthogonality.** If `a` lives over `P` and dies over `P ∩ Q`, and `b` lives over `Q` and
dies over `P ∩ Q`, then `a b = 0`. -/
theorem mul_eq_zero_of_pi {P Q : Set ℝ} {a b : R_189} (ha : pi P a = a)
    (ha' : pi (P ∩ Q) a = 0) (hb : pi Q b = b) (hb' : pi (P ∩ Q) b = 0) : a * b = 0 := by
  have key : ∀ x y : R_189,
      (pi P x - pi (P ∩ Q) x) * (pi Q y - pi (P ∩ Q) y) = 0 := by
    intro x y
    refine induction_basis
      (motive := fun x => (pi P x - pi (P ∩ Q) x) * (pi Q y - pi (P ∩ Q) y) = 0) x ?_
      (by simp) ?_ ?_
    · intro i
      refine induction_basis
        (motive := fun y => (pi P (S189.basisFam i) - pi (P ∩ Q) (S189.basisFam i)) *
          (pi Q y - pi (P ∩ Q) y) = 0) y (fun j => pi_sub_pi_basisFam_mul i j) (by simp) ?_ ?_
      · intro c d hc hd
        simp only [map_add] at hc hd ⊢
        rw [show pi Q c + pi Q d - (pi (P ∩ Q) c + pi (P ∩ Q) d)
            = (pi Q c - pi (P ∩ Q) c) + (pi Q d - pi (P ∩ Q) d) by abel, mul_add, hc, hd,
          add_zero]
      · intro r c hc
        simp only [map_smul] at hc ⊢
        rw [← smul_sub, mul_smul_comm, hc, smul_zero]
    · intro c d hc hd
      simp only [map_add] at hc hd ⊢
      rw [show pi P c + pi P d - (pi (P ∩ Q) c + pi (P ∩ Q) d)
          = (pi P c - pi (P ∩ Q) c) + (pi P d - pi (P ∩ Q) d) by abel, add_mul, hc, hd,
        add_zero]
    · intro r c hc
      simp only [map_smul] at hc ⊢
      rw [← smul_sub, smul_mul_assoc, hc, smul_zero]
  have := key a b
  rwa [ha, ha', hb, hb', sub_zero, sub_zero] at this

/-! ### Countability -/

/-- Every edge of a path ends inside the range of the path. -/
theorem rng_subset_endp {v : Vert189} {l : List Edge189} (hl : IsPath src189 rng189 v l) :
    ∀ e ∈ l, ((rng189 e).val : Finset ℝ) ⊆ (endp rng189 v l).val := by
  induction l generalizing v with
  | nil => simp
  | cons f l ih =>
      obtain ⟨rfl, hl'⟩ := hl
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact subset_endp hl'
      · exact ih hl' e he

theorem countable_VIn {T : Set ℝ} (hT : T.Countable) : {v : Vert189 | VIn T v}.Countable := by
  classical
  have : Countable T := hT.to_subtype
  have h1 : {t : Finset ℝ | ∀ a ∈ t, a ∈ T}.Countable := by
    refine (Set.countable_range (fun t : Finset T => t.map (Function.Embedding.subtype _))).mono ?_
    intro t ht
    refine ⟨t.subtype (· ∈ T), ?_⟩
    ext a
    simp only [Finset.mem_map, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨b, hb, hba⟩ => hba ▸ Finset.mem_subtype.1 hb,
      fun ha => ⟨⟨a, ht a ha⟩, Finset.mem_subtype.2 ha, rfl⟩⟩
  exact h1.preimage Subtype.val_injective

theorem countable_edges {T : Set ℝ} (hT : T.Countable) :
    {e : Edge189 | VIn T (rng189 e)}.Countable := by
  have h := (countable_VIn hT).prod (countable_VIn hT)
  refine (h.preimage (f := fun e : Edge189 => (e.val : Vert189 × Vert189))
    (fun a b hab => Subtype.ext hab)).mono ?_
  intro e he
  exact ⟨VIn_src he, he⟩

theorem countable_lists {α : Type*} {S : Set α} (hS : S.Countable) :
    {l : List α | ∀ x ∈ l, x ∈ S}.Countable := by
  have : Countable S := hS.to_subtype
  refine (Set.countable_range (fun l : List S => l.map Subtype.val)).mono ?_
  intro l hl
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
      obtain ⟨m, hm⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      exact ⟨⟨a, hl a List.mem_cons_self⟩ :: m, by simp [hm]⟩

/-- Only countably many monomials live over a countable `T`. -/
theorem countable_IIn {T : Set ℝ} (hT : T.Countable) :
    {i : Option (PairIdx src189 rng189) | IIn T i}.Countable := by
  let f : Option (PairIdx src189 rng189) →
      Option (Vert189 × List Edge189 × Vert189 × List Edge189) :=
    Option.map fun x => (x.v, x.l, x.u, x.k)
  have hf : Function.Injective f := by
    refine Option.map_injective ?_
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact PairIdx.ext h.1 h.2.1 h.2.2.1 h.2.2.2
  have hL := countable_lists (countable_edges hT)
  have hC : (Set.range (some : Vert189 × List Edge189 × Vert189 × List Edge189 → _) ∩
      (Option.some '' ({v | VIn T v} ×ˢ {l | ∀ e ∈ l, VIn T (rng189 e)} ×ˢ {v | VIn T v} ×ˢ
        {l | ∀ e ∈ l, VIn T (rng189 e)})) ∪ {none}).Countable := by
    refine Set.Countable.union (Set.Countable.mono Set.inter_subset_right ?_)
      (Set.countable_singleton _)
    exact (((countable_VIn hT).prod (hL.prod ((countable_VIn hT).prod hL)))).image _
  refine (hC.preimage hf).mono ?_
  intro i hi
  cases i with
  | none => exact Or.inr rfl
  | some x =>
      refine Or.inl ⟨⟨_, rfl⟩, ⟨(x.v, x.l, x.u, x.k), ⟨?_, ?_, ?_, ?_⟩, rfl⟩⟩
      · exact (hi : VIn T _).of_subset (subset_endp x.isPath_l)
      · exact fun e he => (hi : VIn T _).of_subset (rng_subset_endp x.isPath_l e he)
      · have h2 : VIn T (endp rng189 x.u x.k) := x.endp_eq ▸ hi
        exact h2.of_subset (subset_endp x.isPath_k)
      · have h2 : VIn T (endp rng189 x.u x.k) := x.endp_eq ▸ hi
        exact fun e he => h2.of_subset (rng_subset_endp x.isPath_k e he)

/-- The image of `π_T` lies in the span of the monomials over `T`. -/
theorem pi_mem_span (T : Set ℝ) (x : R_189) :
    pi T x ∈ Submodule.span ℚ (S189.basisFam '' {i | IIn T i}) := by
  classical
  refine induction_basis (motive := fun x =>
    pi T x ∈ Submodule.span ℚ (S189.basisFam '' {i | IIn T i})) x ?_ (by simp) ?_ ?_
  · intro i
    rw [pi_basisFam]
    split_ifs with h
    · exact Submodule.subset_span ⟨i, h, rfl⟩
    · exact Submodule.zero_mem _
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **The subalgebra over a countable `T` is countable.** -/
theorem countable_fix {T : Set ℝ} (hT : T.Countable) : {x : R_189 | pi T x = x}.Countable := by
  have hI := countable_IIn hT
  have hspan : (Submodule.span ℚ (S189.basisFam '' {i | IIn T i}) : Set R_189).Countable := by
    rw [Set.image_eq_range, ← Finsupp.range_linearCombination, LinearMap.coe_range]
    have : Countable {i | IIn T i} := hI.to_subtype
    exact Set.countable_range _
  refine hspan.mono ?_
  intro x hx
  have hx' : pi T x = x := hx
  rw [← hx']
  exact pi_mem_span T x

end R_189

end DartLean
