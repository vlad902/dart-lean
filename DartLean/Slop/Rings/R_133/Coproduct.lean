module

public import DartLean.Slop.Matrix.MatrixUnitsAlgHom
public import DartLean.Slop.Rings.R_133.Basis
public import Mathlib.RingTheory.MatrixAlgebra
public import DartLean.Slop.FreeAlgebra.CoproductWords
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic

@[expose] public section

/-! # `M₂(R_133)` as a coproduct over `k²`

Let `R = R_133 prm` and `T = M₂(R)`.  Over `R₀ = k² = k e₀₀ ⊕ k e₁₁`, `T` is the coproduct of

* the factor `A_X = span {e₀₀, e₁₁, a_x = x e₀₁, b_x = x* e₁₀, c_xy = xy* e₀₀}` (the unitized
  finitary matrices over `X ⊔ {∗}`; letters `a_x, b_x, c_xy`), and
* `M₂(k) = span {e₀₀, e₁₁, e₀₁, e₁₀}` (letters `u = e₀₁`, `u' = e₁₀`).

This is the standard presentation of the Cohn algebra as a corner of `A_X * M₂(k)`
(Ara–Goodearl, *Leavitt path algebras of separated graphs*, §2).  The representation `γ` on
Bergman's module comes from `R_133.lift` with `x ↦ A_x U' + U' A_x U' U`, `x* ↦ U B_x + U' U B_x U`.
-/

namespace DartLean

namespace R_133

open CoprodWords Matrix R_133

universe u

variable (prm : R_133.Param.{u})

/-- `T = M₂(R_133)`. -/
abbrev TT : Type u := Matrix (Fin 2) (Fin 2) (R_133 prm)

/-! ### The alphabet -/

/-- Letters: `a_x`, `b_x`, `c_xy` (factor `false`) and `u`, `u'` (factor `true`). -/
abbrev Let : Type u := (prm.X ⊕ prm.X ⊕ (prm.X × prm.X)) ⊕ Bool

/-- Left index of a letter. -/
def lsrc : Let prm → Fin 2
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => 0
  | .inr true => 0
  | .inr false => 1

/-- Right index of a letter. -/
def ltgt : Let prm → Fin 2
  | .inl (.inl _) => 1
  | .inl (.inr (.inl _)) => 0
  | .inl (.inr (.inr _)) => 0
  | .inr true => 1
  | .inr false => 0

/-- The alphabet. -/
def alph : Alph (Fin 2) Bool (Let prm) where
  fac := Sum.elim (fun _ => false) (fun _ => true)
  src := lsrc prm
  tgt := ltgt prm

/-- The `R`-entry of a letter. -/
noncomputable def lent : Let prm → R_133 prm
  | .inl (.inl x) => gE prm x
  | .inl (.inr (.inl x)) => gS prm x
  | .inl (.inr (.inr p)) => gE prm p.1 * gS prm p.2
  | .inr _ => 1

/-- A letter as a matrix. -/
noncomputable def lval (x : Let prm) : TT prm := single (lsrc prm x) (ltgt prm x) (lent prm x)

/-- The entry of a basis element. -/
noncomputable def bent {l : Bool} : NF.BIdx (alph prm) l → R_133 prm
  | .inl _ => 1
  | .inr x => lent prm x.val

/-- The basis vectors of the factors. -/
noncomputable def bv (l : Bool) (τ : NF.BIdx (alph prm) l) : TT prm :=
  single (NF.lIdx τ) (NF.rIdx τ) (bent prm τ)

theorem bv_inl (l : Bool) (i : Fin 2) : bv prm l (.inl i) = single i i 1 := rfl

theorem bv_inr (l : Bool) (x : {x : Let prm // (alph prm).fac x = l}) :
    bv prm l (.inr x) = lval prm x.val := rfl

variable {prm}

open scoped Classical in
theorem gS_mul_gE (x y : prm.X) : gS prm x * gE prm y = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h; exact gS_mul_gE_self prm x
  · exact gS_mul_gE_of_ne prm h

theorem single_mul_single' {R : Type*} [Semiring R] (a b c d : Fin 2) (e f : R) :
    (single a b e : Matrix (Fin 2) (Fin 2) R) * single c d f =
      if b = c then single a d (e * f) else 0 := by
  split_ifs with h
  · subst h; exact single_mul_single_same (c := e) a b d f
  · exact single_mul_single_of_ne (c := e) a b c h f

variable (prm)

/-! ### The factors -/

theorem fac_eq_false {x : Let prm} (h : (alph prm).fac x = false) :
    ∃ y, x = .inl y := by
  rcases x with y | b
  · exact ⟨y, rfl⟩
  · simp [alph] at h

theorem single_mem_span_true (a d : Fin 2) :
    (single a d 1 : TT prm) ∈ Submodule.span prm.K (Set.range (bv prm true)) := by
  have h : ∀ τ, bv prm true τ ∈ Submodule.span prm.K (Set.range (bv prm true)) :=
    fun τ => Submodule.subset_span ⟨τ, rfl⟩
  fin_cases a <;> fin_cases d
  · exact h (.inl 0)
  · exact h (.inr ⟨.inr true, rfl⟩)
  · exact h (.inr ⟨.inr false, rfl⟩)
  · exact h (.inl 1)

theorem lval_mul_lval_mem (V : Submodule prm.K (TT prm)) (hv : ∀ z, lval prm (.inl z) ∈ V)
    (hE1 : (single 1 1 1 : TT prm) ∈ V) (x y : prm.X ⊕ prm.X ⊕ (prm.X × prm.X)) :
    lval prm (.inl x) * lval prm (.inl y) ∈ V := by
  classical
  have hE : ∀ i, i = 1 → (single i i 1 : TT prm) ∈ V := fun i hi => hi ▸ hE1
  simp only [lval, single_mul_single']
  rcases x with x | x | ⟨x, x'⟩ <;> rcases y with y | y | ⟨y, y'⟩ <;>
    simp only [lsrc, ltgt, lent, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      zero_mem, mul_assoc]
  · exact hv (.inr (.inr (x, y)))
  · rw [gS_mul_gE]
    split_ifs
    · exact hE 1 rfl
    · simp
  · rw [← mul_assoc, gS_mul_gE]
    split_ifs
    · simpa [lval, lsrc, ltgt, lent] using hv (.inr (.inl y'))
    · simp
  · rw [gS_mul_gE]
    split_ifs
    · simpa [lval, lsrc, ltgt, lent] using hv (.inl x)
    · simp
  · rw [← mul_assoc (gS prm x') (gE prm y), gS_mul_gE]
    split_ifs
    · simpa [lval, lsrc, ltgt, lent] using hv (.inr (.inr (x, y')))
    · simp

theorem bent_true (τ : NF.BIdx (alph prm) true) : bent prm τ = 1 := by
  rcases τ with i | ⟨x | b, hx⟩
  · rfl
  · simp [alph] at hx
  · rfl

/-- The factors, as subalgebras of `T`. -/
noncomputable def sub (l : Bool) : Subalgebra prm.K (TT prm) :=
  (Submodule.span prm.K (Set.range (bv prm l))).toSubalgebra
    (by
      have : (1 : TT prm) = single 0 0 1 + single 1 1 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this]
      exact add_mem (Submodule.subset_span ⟨.inl 0, rfl⟩) (Submodule.subset_span ⟨.inl 1, rfl⟩))
    (by
      intro a b ha hb
      have key : ∀ τ σ, bv prm l τ * bv prm l σ ∈
          Submodule.span prm.K (Set.range (bv prm l)) := by
        intro τ σ
        cases l
        · rcases τ with i | ⟨x, hx⟩ <;> rcases σ with j | ⟨y, hy⟩
          · simp only [bv_inl, single_mul_single', one_mul]
            split_ifs with h
            · subst h; exact Submodule.subset_span ⟨.inl i, rfl⟩
            · exact zero_mem _
          · rw [bv_inl, bv_inr, lval, single_mul_single', one_mul]
            split_ifs with h
            · subst h; exact Submodule.subset_span ⟨.inr ⟨y, hy⟩, rfl⟩
            · exact zero_mem _
          · rw [bv_inl, bv_inr, lval, single_mul_single', mul_one]
            split_ifs with h
            · subst h; exact Submodule.subset_span ⟨.inr ⟨x, hx⟩, rfl⟩
            · exact zero_mem _
          · obtain ⟨x', rfl⟩ := fac_eq_false prm hx
            obtain ⟨y', rfl⟩ := fac_eq_false prm hy
            exact lval_mul_lval_mem prm (Submodule.span prm.K (Set.range (bv prm false)))
              (fun z => Submodule.subset_span ⟨.inr ⟨.inl z, rfl⟩, rfl⟩)
              (Submodule.subset_span ⟨.inl 1, rfl⟩) x' y'
        · simp only [bv, single_mul_single', bent_true, one_mul]
          split_ifs
          · exact single_mem_span_true prm _ _
          · exact zero_mem _
      induction ha using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨τ, rfl⟩ := hg
          induction hb using Submodule.span_induction with
          | mem g' hg' => obtain ⟨σ, rfl⟩ := hg'; exact key τ σ
          | zero => simp
          | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
          | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h)

theorem bv_mem_sub (l : Bool) (τ : NF.BIdx (alph prm) l) : bv prm l τ ∈ sub prm l :=
  Submodule.subset_span ⟨τ, rfl⟩

/-! ### Linear independence of the factor bases -/

omit prm in
theorem linearIndependent_of_sep {K M I : Type*} [Field K] [AddCommGroup M] [Module K M]
    [DecidableEq I]
    (F : I → M) (Z : M) (hZ : Z ≠ 0)
    (h : ∀ s : Finset I, ∀ i ∈ s, ∃ φ : M →ₗ[K] M, ∀ j ∈ s, φ (F j) = if j = i then Z else 0) :
    LinearIndependent K F := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨φ, hφ⟩ := h s i hi
  have := congrArg φ hg
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j hj hji => by
    rw [map_smul, hφ j hj, ite_eq_right hji, smul_zero]) (fun h => absurd hi h),
    map_smul, hφ i hi, ite_eq_left rfl] at this
  exact (smul_eq_zero.1 this).resolve_right hZ

/-- The sandwich map `M ↦ e₁ₚ ℓ · M · e_q₁ r`. -/
noncomputable def sand (p q : Fin 2) (ℓ r : R_133 prm) : TT prm →ₗ[prm.K] TT prm :=
  (LinearMap.mulLeft prm.K (single 1 p ℓ)).comp (LinearMap.mulRight prm.K (single q 1 r))

theorem sand_single (p q a b : Fin 2) (ℓ r e : R_133 prm) :
    sand prm p q ℓ r (single a b e) =
      if p = a ∧ b = q then single 1 1 (ℓ * e * r) else 0 := by
  simp only [sand, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    single_mul_single']
  by_cases hb : b = q
  · subst hb
    by_cases hp : p = a
    · subst hp; simp [mul_assoc]
    · simp [hp]
  · simp [hb]

theorem single_one_one_ne_zero : (single 1 1 1 : TT prm) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp at this

theorem cases_true (τ : NF.BIdx (alph prm) true) :
    τ = .inl 0 ∨ τ = .inl 1 ∨ τ = .inr ⟨.inr true, rfl⟩ ∨ τ = .inr ⟨.inr false, rfl⟩ := by
  rcases τ with i | ⟨x | b, hx⟩
  · fin_cases i <;> simp
  · simp [alph] at hx
  · cases b <;> simp

theorem linearIndependent_bv_true : LinearIndependent prm.K (bv prm true) := by
  classical
  refine linearIndependent_of_sep _ _ (single_one_one_ne_zero prm) fun s i _ => ?_
  refine ⟨sand prm (NF.lIdx i) (NF.rIdx i) 1 1, fun j _ => ?_⟩
  rw [bv, sand_single, bent_true, mul_one, mul_one]
  rcases cases_true prm i with rfl | rfl | rfl | rfl <;>
    rcases cases_true prm j with rfl | rfl | rfl | rfl <;>
    simp [NF.lIdx, NF.rIdx, alph, lsrc, ltgt, Subtype.ext_iff]

theorem cases_false (τ : NF.BIdx (alph prm) false) :
    τ = .inl 0 ∨ τ = .inl 1 ∨ (∃ x, τ = .inr ⟨.inl (.inl x), rfl⟩) ∨
      (∃ x, τ = .inr ⟨.inl (.inr (.inl x)), rfl⟩) ∨
      ∃ x y, τ = .inr ⟨.inl (.inr (.inr (x, y))), rfl⟩ := by
  rcases τ with i | ⟨(x | x | ⟨x, y⟩) | b, hx⟩
  · fin_cases i <;> simp
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, rfl⟩)))
  · simp [alph] at hx

open scoped Classical in
/-- The letters of `X` occurring in a basis index. -/
noncomputable def xs : NF.BIdx (alph prm) false → Finset prm.X
  | .inr ⟨.inl (.inl x), _⟩ => {x}
  | .inr ⟨.inl (.inr (.inl x)), _⟩ => {x}
  | .inr ⟨.inl (.inr (.inr (x, y))), _⟩ => {x, y}
  | _ => ∅

open scoped Classical in
theorem gS_mul_gE_mul (x y : prm.X) (r : R_133 prm) :
    gS prm x * (gE prm y * r) = if x = y then r else 0 := by
  rw [← mul_assoc, gS_mul_gE]; split_ifs <;> simp

theorem single_ite (a b : Fin 2) (p : Prop) [Decidable p] (r : R_133 prm) :
    (single a b (if p then r else 0) : TT prm) = if p then single a b r else 0 := by
  split_ifs <;> simp

theorem linearIndependent_bv_false : LinearIndependent prm.K (bv prm false) := by
  classical
  refine linearIndependent_of_sep _ _ (single_one_one_ne_zero prm) fun s i _ => ?_
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (s.biUnion (xs prm))
  have hzj : ∀ j ∈ s, ∀ w ∈ xs prm j, z ≠ w := by
    intro j hj w hw hzw
    exact hz (Finset.mem_biUnion.2 ⟨j, hj, hzw ▸ hw⟩)
  have hne := (single_one_one_ne_zero prm).symm
  have hE0 : ∀ j ∈ s, sand prm 0 0 (gS prm z) (gE prm z) (bv prm false j) =
      if j = .inl 0 then single 1 1 1 else 0 := by
    intro j hj
    rcases cases_false prm j with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, bent, gS_mul_gE_self]
    · simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, bent]
    · simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt]
    · simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt]
    · have hzx : z ≠ x := hzj _ hj x (by simp [xs])
      simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, bent, lent, gS_mul_gE_mul,
        hzx]
  rcases cases_false prm i with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
  · exact ⟨_, fun j hj => by convert hE0 j hj⟩
  · refine ⟨sand prm 1 1 1 1, fun j _ => ?_⟩
    rcases cases_false prm j with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;>
      simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, bent]
  · refine ⟨sand prm 0 1 (gS prm x) 1, fun j _ => ?_⟩
    rcases cases_false prm j with rfl | rfl | ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨x', y, rfl⟩ <;>
      simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, bent, lent, Subtype.ext_iff,
        gS_mul_gE, single_ite, eq_comm]
  · refine ⟨sand prm 1 0 1 (gE prm x), fun j _ => ?_⟩
    rcases cases_false prm j with rfl | rfl | ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨x', y, rfl⟩ <;>
      simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, bent, lent, Subtype.ext_iff,
        gS_mul_gE, single_ite]
  · refine ⟨sand prm 0 0 (gS prm x) (gE prm y) -
      (if x = y then sand prm 0 0 (gS prm z) (gE prm z) else 0), fun j hj => ?_⟩
    rw [LinearMap.sub_apply]
    have h0 : (if x = y then sand prm 0 0 (gS prm z) (gE prm z) else 0) (bv prm false j) =
        if x = y then (if j = .inl 0 then single 1 1 1 else 0) else 0 := by
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left hxy]; convert hE0 j hj
      · rw [ite_eq_right hxy, ite_eq_right hxy, LinearMap.zero_apply]
    rw [h0]
    clear h0 hE0 hzj hz
    rcases cases_false prm j with rfl | rfl | ⟨x', rfl⟩ | ⟨x', rfl⟩ | ⟨x', y', rfl⟩
    · simp only [bv, sand_single, NF.lIdx, NF.rIdx, bent, mul_one, gS_mul_gE]
      by_cases hxy : x = y <;> simp [hxy]
    · simp [bv, sand_single, NF.lIdx, NF.rIdx]
    · simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, Subtype.ext_iff]
    · simp [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, Subtype.ext_iff]
    · simp only [bv, sand_single, NF.lIdx, NF.rIdx, alph, lsrc, ltgt, bent, lent, true_and,
        ↓reduceIte, gS_mul_gE_mul]
      by_cases h1 : x = x'
      · by_cases h2 : y' = y
        · subst h1 h2; simp [gS_mul_gE_self]
        · simp [h1, h2, Subtype.ext_iff, gS_mul_gE_of_ne prm h2]
      · simp [h1, Subtype.ext_iff, Ne.symm h1]

/-! ### The factor algebras and their homogeneous bases -/

/-- The factor algebras. -/
abbrev A (l : Bool) : Type u := ↥(sub prm l)

theorem linearIndependent_bv (l : Bool) : LinearIndependent prm.K (bv prm l) := by
  cases l
  · exact linearIndependent_bv_false prm
  · exact linearIndependent_bv_true prm

/-- The homogeneous basis of a factor. -/
noncomputable def B (l : Bool) : Module.Basis (NF.BIdx (alph prm) l) prm.K (A prm l) :=
  Module.Basis.mk (v := fun τ => ⟨bv prm l τ, bv_mem_sub prm l τ⟩)
    (LinearIndependent.of_comp (sub prm l).val.toLinearMap (linearIndependent_bv prm l))
    (by
      rintro ⟨a, ha⟩ -
      change a ∈ Submodule.span prm.K (Set.range (bv prm l)) at ha
      induction ha using Submodule.span_induction with
      | mem g hg =>
          obtain ⟨τ, rfl⟩ := hg
          exact Submodule.subset_span ⟨τ, rfl⟩
      | zero => exact zero_mem _
      | add a b ha hb iha ihb => exact Submodule.add_mem _ iha ihb
      | smul c a ha iha => exact Submodule.smul_mem _ c iha)

theorem B_coe (l : Bool) (τ : NF.BIdx (alph prm) l) : (B prm l τ : TT prm) = bv prm l τ := by
  simp [B]

/-- The homogeneous bases. -/
noncomputable def H : NF.HomBasis (alph prm) prm.K (A prm) where
  B := B prm
  inl_mul l i τ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, B_coe, B_coe, bv_inl, bv, single_mul_single', one_mul]
    split_ifs with h
    · rw [B_coe, bv, h]
    · rfl
  mul_inl l j τ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, B_coe, B_coe, bv_inl, bv, single_mul_single', mul_one]
    by_cases h : NF.rIdx τ = j
    · rw [ite_eq_left h, ite_eq_left h.symm, B_coe, bv, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; rfl
  sum_inl l := by
    apply Subtype.ext
    rw [Fin.sum_univ_two, Subalgebra.coe_add, B_coe, B_coe, bv_inl, bv_inl,
      Subalgebra.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The algebra maps of the factors into `T`. -/
noncomputable def β (l : Bool) : A prm l →ₐ[prm.K] TT prm := (sub prm l).val

/-- The idempotents of `R₀`. -/
noncomputable def E (i : Fin 2) : TT prm := single i i 1

theorem hE (l : Bool) (i : Fin 2) : β prm l ((H prm).B l (.inl i)) = E prm i := by
  change ((B prm l (.inl i) : A prm l) : TT prm) = _
  rw [B_coe]; rfl

/-! ### The representation on Bergman's module -/

/-- Bergman's module. -/
abbrev NN : Type u := NF.N (alph prm) prm.K

/-- The factor actions. -/
noncomputable abbrev ρ (l : Bool) : A prm l →ₐ[prm.K] Module.End prm.K (NN prm) :=
  NF.rho (H prm) l

/-- Matrix units of the `M₂(k)` factor. -/
noncomputable def mT (i j : Fin 2) : A prm true :=
  ⟨single i j 1, single_mem_span_true prm i j⟩

theorem mT_mul (i j j' l : Fin 2) :
    mT prm i j * mT prm j' l = if j = j' then mT prm i l else 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul]
  simp only [mT, single_mul_single', mul_one]
  split_ifs <;> rfl

/-- The images of the matrix units. -/
noncomputable def uu (i j : Fin 2) : Module.End prm.K (NN prm) := ρ prm true (mT prm i j)

theorem uu_isSys : MatrixUnits.IsSys (uu prm) := by
  intro i j j' l
  rw [uu, uu, ← map_mul, mT_mul]
  split_ifs <;> simp [uu]

theorem uu_sum : ∑ i, uu prm i i = 1 := by
  rw [Fin.sum_univ_two, uu, uu, ← map_add, ← map_one (ρ prm true)]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_add, Subalgebra.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mT]

/-- `ε : M₂(k) → End N`. -/
noncomputable def ε : Matrix (Fin 2) (Fin 2) prm.K →ₐ[prm.K] Module.End prm.K (NN prm) :=
  MatrixUnits.algHom (uu_isSys prm) (uu_sum prm)

theorem ε_single (i j : Fin 2) : ε prm (single i j 1) = uu prm i j :=
  MatrixUnits.algHom_single _ _ i j

theorem mT_eq_B (i : Fin 2) : mT prm i i = B prm true (.inl i) :=
  Subtype.ext (by rw [B_coe]; rfl)

/-- `ρ_true (εᵢ) = ρ_false (εᵢ)`. -/
theorem uu_diag (i : Fin 2) : uu prm i i = ρ prm false (B prm false (.inl i)) := by
  rw [uu, mT_eq_B]
  exact NF.rho_inl_eq (H prm) true false i

/-- The letters `a_x`, `b_x` in the factor `A_X`. -/
noncomputable def aL (x : prm.X) : A prm false := B prm false (.inr ⟨.inl (.inl x), rfl⟩)
noncomputable def bL (x : prm.X) : A prm false := B prm false (.inr ⟨.inl (.inr (.inl x)), rfl⟩)
noncomputable def cL (x y : prm.X) : A prm false :=
  B prm false (.inr ⟨.inl (.inr (.inr (x, y))), rfl⟩)
noncomputable def eL (i : Fin 2) : A prm false := B prm false (.inl i)

theorem aL_coe (x : prm.X) : (aL prm x : TT prm) = single 0 1 (gE prm x) := by
  rw [aL, B_coe]; rfl
theorem bL_coe (x : prm.X) : (bL prm x : TT prm) = single 1 0 (gS prm x) := by
  rw [bL, B_coe]; rfl
theorem cL_coe (x y : prm.X) : (cL prm x y : TT prm) = single 0 0 (gE prm x * gS prm y) := by
  rw [cL, B_coe]; rfl
theorem eL_coe (i : Fin 2) : (eL prm i : TT prm) = single i i 1 := by
  rw [eL, B_coe]; rfl

/-! ### The relations used to build `γ` (in any ring) -/

omit prm in
open scoped Classical in
/-- The relations among `P₀, P₁, U, U', A_x, B_x` in `End N`. -/
structure Rels {Z X : Type*} [Ring Z] (P0 P1 U U' : Z) (Ax Bx : X → Z) : Prop where
  UU' : U * U' = P0
  U'U : U' * U = P1
  UU : U * U = 0
  U'U' : U' * U' = 0
  P0U : P0 * U = U
  UP1 : U * P1 = U
  P1U' : P1 * U' = U'
  U'P0 : U' * P0 = U'
  UP0 : U * P0 = 0
  sum : P0 + P1 = 1
  BA : ∀ x y, Bx x * Ax y = if x = y then P1 else 0
  AP1 : ∀ x, Ax x * P1 = Ax x
  P0A : ∀ x, P0 * Ax x = Ax x
  BP0 : ∀ x, Bx x * P0 = Bx x
  P1B : ∀ x, P1 * Bx x = Bx x
  BU' : ∀ x, Bx x * U' = 0
  UA : ∀ x, U * Ax x = 0

namespace Rels

variable {Z X : Type*} [Ring Z]

theorem t (a b c : Z) (hab : a * b = c) (r : Z) : a * (b * r) = c * r := by
  rw [← mul_assoc, hab]

/-- `Φ(x)`. -/
def Φa (U U' : Z) (Ax : X → Z) (x : X) : Z := Ax x * U' + U' * (Ax x * (U' * U))
/-- `Φ(x*)`. -/
def Φb (U U' : Z) (Bx : X → Z) (x : X) : Z := U * Bx x + U' * (U * (Bx x * U))

variable {P0 P1 U U' : Z} {Ax Bx : X → Z} (h : Rels P0 P1 U U' Ax Bx)
include h

open scoped Classical in
theorem ba (x y : X) : Φb U U' Bx x * Φa U U' Ax y = if x = y then 1 else 0 := by
  simp only [Φb, Φa, mul_add, add_mul, mul_assoc]
  rw [t _ _ _ (h.BA x y), t _ _ _ (h.BU' x), zero_mul, mul_zero, t _ _ _ (h.UA y), zero_mul,
    mul_zero, mul_zero, t _ _ _ h.UU', t _ _ _ (h.BP0 x), t _ _ _ (h.BA x y)]
  split_ifs
  · rw [h.P1U', h.UU', t _ _ _ h.P1U', h.U'U, h.UP1, h.U'U, mul_zero, add_zero, zero_add,
      h.sum]
  · simp

theorem a_U (x : X) : Φa U U' Ax x * U = Ax x := by
  simp only [Φa, add_mul, mul_assoc]
  rw [h.U'U, h.AP1, h.UU, mul_zero, mul_zero, mul_zero, add_zero]

theorem U_a (x : X) : U * Φa U U' Ax x = Ax x := by
  simp only [Φa, mul_add]
  rw [← mul_assoc, h.UA, zero_mul, zero_add, t _ _ _ h.UU', t _ _ _ (h.P0A x), h.U'U, h.AP1]

theorem a_U' (x : X) : Φa U U' Ax x * U' = U' * (Ax x * U') := by
  simp only [Φa, add_mul, mul_assoc]
  rw [h.U'U', mul_zero, zero_add, h.UU', h.U'P0]

theorem U'_a (x : X) : U' * Φa U U' Ax x = U' * (Ax x * U') := by
  simp only [Φa, mul_add]
  rw [t _ _ _ h.U'U', zero_mul, add_zero]

theorem b_U (x : X) : Φb U U' Bx x * U = U * (Bx x * U) := by
  simp only [Φb, add_mul, mul_assoc]
  rw [h.UU, mul_zero, mul_zero, mul_zero, add_zero]

theorem U_b (x : X) : U * Φb U U' Bx x = U * (Bx x * U) := by
  simp only [Φb, mul_add]
  rw [t _ _ _ h.UU, zero_mul, zero_add, t _ _ _ h.UU', t _ _ _ h.P0U]

theorem b_U' (x : X) : Φb U U' Bx x * U' = Bx x := by
  simp only [Φb, add_mul, mul_assoc]
  rw [h.BU', mul_zero, zero_add, h.UU', h.BP0, t _ _ _ h.U'U, h.P1B]

theorem U'_b (x : X) : U' * Φb U U' Bx x = Bx x := by
  simp only [Φb, mul_add]
  rw [t _ _ _ h.U'U, h.P1B, t _ _ _ h.U'U', zero_mul, add_zero]

theorem ab_P0 (x y : X) : Φa U U' Ax x * Φb U U' Bx y * (U * U') = Ax x * Bx y := by
  rw [h.UU']
  simp only [Φb, Φa, mul_add, add_mul, mul_assoc]
  rw [h.UP0]
  simp only [mul_zero, add_zero]
  rw [t _ _ _ h.UU, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, t _ _ _ h.U'U,
    t _ _ _ (h.P1B y), h.BP0]

end Rels

/-! ### `γ : T → End N` -/

theorem rhoF_mul (a b c : A prm false) (hc : (a : TT prm) * b = c) :
    ρ prm false a * ρ prm false b = ρ prm false c := by
  rw [← map_mul]; congr 1; exact Subtype.ext hc

theorem uu_mul (i j j' l : Fin 2) :
    uu prm i j * uu prm j' l = if j = j' then uu prm i l else 0 := uu_isSys prm i j j' l

theorem rels : Rels (uu prm 0 0) (uu prm 1 1) (uu prm 0 1) (uu prm 1 0)
    (fun x => ρ prm false (aL prm x)) (fun x => ρ prm false (bL prm x)) := by
  classical
  have hP : ∀ i, uu prm i i = ρ prm false (eL prm i) := uu_diag prm
  have h01 : uu prm 0 0 * uu prm 1 1 = 0 := by rw [uu_mul]; simp
  have h10 : uu prm 1 1 * uu prm 0 0 = 0 := by rw [uu_mul]; simp
  have hBP0 : ∀ x, ρ prm false (bL prm x) * uu prm 0 0 = ρ prm false (bL prm x) := fun x => by
    rw [hP, rhoF_mul]; rw [bL_coe, eL_coe, single_mul_single']; simp
  have hP1U' : uu prm 1 1 * uu prm 1 0 = uu prm 1 0 := by rw [uu_mul]; simp
  have hUP1 : uu prm 0 1 * uu prm 1 1 = uu prm 0 1 := by rw [uu_mul]; simp
  have hP0A : ∀ x, uu prm 0 0 * ρ prm false (aL prm x) = ρ prm false (aL prm x) := fun x => by
    rw [hP, rhoF_mul]; rw [aL_coe, eL_coe, single_mul_single']; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, hUP1, hP1U', ?_, ?_, ?_, ?_, ?_, hP0A, hBP0, ?_, ?_, ?_⟩
  · rw [uu_mul]; simp
  · rw [uu_mul]; simp
  · rw [uu_mul]; simp
  · rw [uu_mul]; simp
  · rw [uu_mul]; simp
  · rw [uu_mul]; simp
  · rw [uu_mul]; simp
  · have := uu_sum prm; rwa [Fin.sum_univ_two] at this
  · intro x y
    rw [hP]
    split_ifs with hxy
    · rw [rhoF_mul]; rw [bL_coe, aL_coe, eL_coe, single_mul_single', gS_mul_gE]; simp [hxy]
    · rw [rhoF_mul prm _ _ 0, map_zero]
      rw [bL_coe, aL_coe, single_mul_single', gS_mul_gE]; simp [hxy]
  · intro x
    rw [hP, rhoF_mul]; rw [aL_coe, eL_coe, single_mul_single']; simp
  · intro x
    rw [hP, rhoF_mul]; rw [eL_coe, bL_coe, single_mul_single']; simp
  · intro x
    rw [← hBP0, ← hP1U', mul_assoc, ← mul_assoc (uu prm 0 0), h01, zero_mul, mul_zero]
  · intro x
    rw [← hP0A, ← hUP1, mul_assoc, ← mul_assoc (uu prm 1 1), h10, zero_mul, mul_zero]

open scoped Classical in
/-- `Φ : R → End N`. -/
noncomputable def Φ : R_133 prm →ₐ[prm.K] Module.End prm.K (NN prm) :=
  R_133.lift (Rels.Φa (uu prm 0 1) (uu prm 1 0) fun x => ρ prm false (aL prm x))
    (Rels.Φb (uu prm 0 1) (uu prm 1 0) fun x => ρ prm false (bL prm x))
    (fun x => by rw [(rels prm).ba]; simp)
    (fun x y hxy => by rw [(rels prm).ba]; simp [hxy])

theorem Φ_gE (x : prm.X) :
    Φ prm (gE prm x) = Rels.Φa (uu prm 0 1) (uu prm 1 0) (fun x => ρ prm false (aL prm x)) x :=
  lift_gE _ _ _ _ x

theorem Φ_gS (x : prm.X) :
    Φ prm (gS prm x) = Rels.Φb (uu prm 0 1) (uu prm 1 0) (fun x => ρ prm false (bL prm x)) x :=
  lift_gS _ _ _ _ x

theorem Φ_commute (r : R_133 prm) :
    Commute (Φ prm r) (uu prm 0 1) ∧ Commute (Φ prm r) (uu prm 1 0) := by
  have h := rels prm
  let C : Subalgebra prm.K (R_133 prm) :=
    (Subalgebra.centralizer prm.K {uu prm 0 1, uu prm 1 0}).comap (Φ prm)
  have hC : C = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← R_133.adjoin_eq_top prm (C : Set (R_133 prm)) (fun x => ?_) (fun x => ?_)]
    · exact Algebra.adjoin_le le_rfl
    · change Φ prm (gE prm x) ∈ Subalgebra.centralizer prm.K _
      rw [Subalgebra.mem_centralizer_iff, Φ_gE]
      rintro g (rfl | rfl)
      · rw [h.U_a, h.a_U]
      · rw [h.U'_a, h.a_U']
    · change Φ prm (gS prm x) ∈ Subalgebra.centralizer prm.K _
      rw [Subalgebra.mem_centralizer_iff, Φ_gS]
      rintro g (rfl | rfl)
      · rw [h.U_b, h.b_U]
      · rw [h.U'_b, h.b_U']
  have hr : r ∈ C := hC ▸ trivial
  have := (Subalgebra.mem_centralizer_iff prm.K).1 hr
  exact ⟨(this _ (Or.inl rfl)).symm, (this _ (Or.inr rfl)).symm⟩

theorem Φ_commute_uu (r : R_133 prm) (i j : Fin 2) : Commute (Φ prm r) (uu prm i j) := by
  obtain ⟨h1, h2⟩ := Φ_commute prm r
  have h := rels prm
  fin_cases i <;> fin_cases j
  · change Commute _ (uu prm 0 0)
    rw [show uu prm 0 0 = uu prm 0 1 * uu prm 1 0 from h.UU'.symm]; exact h1.mul_right h2
  · exact h1
  · exact h2
  · change Commute _ (uu prm 1 1)
    rw [show uu prm 1 1 = uu prm 1 0 * uu prm 0 1 from h.U'U.symm]; exact h2.mul_right h1

theorem Φ_commute_ε (r : R_133 prm) (M : Matrix (Fin 2) (Fin 2) prm.K) :
    Commute (Φ prm r) (ε prm M) := by
  have key : (LinearMap.mulLeft prm.K (Φ prm r)).comp (ε prm).toLinearMap =
      (LinearMap.mulRight prm.K (Φ prm r)).comp (ε prm).toLinearMap := by
    refine (Matrix.stdBasis prm.K (Fin 2) (Fin 2)).ext fun p => ?_
    rw [Matrix.stdBasis_eq_single]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ε_single]
    exact Φ_commute_uu prm r p.1 p.2
  exact LinearMap.congr_fun key M

/-- **`γ : M₂(R) → End N`.** -/
noncomputable def γ : TT prm →ₐ[prm.K] Module.End prm.K (NN prm) :=
  (Algebra.TensorProduct.lift (Φ prm) (ε prm) (Φ_commute_ε prm)).comp
    (matrixEquivTensor (Fin 2) prm.K (R_133 prm)).toAlgHom

theorem γ_single (i j : Fin 2) (r : R_133 prm) :
    γ prm (single i j r) = Φ prm r * uu prm i j := by
  simp [γ, ε_single]

theorem B_true_inr (b : Bool) :
    B prm true (.inr ⟨.inr b, rfl⟩) = mT prm (lsrc prm (.inr b)) (ltgt prm (.inr b)) :=
  Subtype.ext (by rw [B_coe]; rfl)

theorem γ_β_B (l : Bool) (τ : NF.BIdx (alph prm) l) :
    γ prm (β prm l (B prm l τ)) = ρ prm l (B prm l τ) := by
  have h := rels prm
  change γ prm ((B prm l τ : A prm l) : TT prm) = _
  cases l
  · rcases cases_false prm τ with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · rw [B_coe, bv_inl, γ_single, map_one, one_mul, uu_diag]
    · rw [B_coe, bv_inl, γ_single, map_one, one_mul, uu_diag]
    · rw [show B prm false _ = aL prm x from rfl, aL_coe, γ_single, Φ_gE, h.a_U]
    · rw [show B prm false _ = bL prm x from rfl, bL_coe, γ_single, Φ_gS, h.b_U']
    · rw [show B prm false _ = cL prm x y from rfl, cL_coe, γ_single, map_mul, Φ_gE, Φ_gS,
        show uu prm 0 0 = uu prm 0 1 * uu prm 1 0 from h.UU'.symm, h.ab_P0, rhoF_mul]
      rw [aL_coe, bL_coe, cL_coe, single_mul_single']; simp
  · rcases cases_true prm τ with rfl | rfl | rfl | rfl
    · rw [B_coe, bv_inl, γ_single, map_one, one_mul, uu, mT_eq_B]
    · rw [B_coe, bv_inl, γ_single, map_one, one_mul, uu, mT_eq_B]
    · rw [B_true_inr, show ((mT prm _ _ : A prm true) : TT prm) = single _ _ 1 from rfl,
        γ_single, map_one, one_mul]; rfl
    · rw [B_true_inr, show ((mT prm _ _ : A prm true) : TT prm) = single _ _ 1 from rfl,
        γ_single, map_one, one_mul]; rfl

theorem hγ (l : Bool) (a : A prm l) : γ prm (β prm l a) = NF.rho (H prm) l a := by
  have key : ((γ prm).comp (β prm l)).toLinearMap = (ρ prm l).toLinearMap :=
    (B prm l).ext fun τ => γ_β_B prm l τ
  exact LinearMap.congr_fun key a

/-! ### Generation -/

theorem hgen : Algebra.adjoin prm.K (⋃ l, Set.range (β prm l)) = ⊤ := by
  set G := Algebra.adjoin prm.K (⋃ l, Set.range (β prm l))
  have hmem : ∀ l (a : A prm l), (a : TT prm) ∈ G := fun l a =>
    Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, a, rfl⟩)
  have hunit : ∀ i j : Fin 2, (single i j 1 : TT prm) ∈ G := fun i j => hmem true (mT prm i j)
  let C : Subalgebra prm.K (R_133 prm) :=
    { carrier := {r | (single 0 0 r : TT prm) ∈ G}
      mul_mem' := fun {a b} ha hb => by
        change (single 0 0 (a * b) : TT prm) ∈ G
        have e : (single 0 0 (a * b) : TT prm) = single 0 0 a * single 0 0 b := by
          rw [single_mul_single']; simp
        rw [e]; exact G.mul_mem ha hb
      add_mem' := fun ha hb => by
        change single 0 0 _ ∈ G
        rw [single_add]; exact G.add_mem ha hb
      algebraMap_mem' := fun c => by
        change single 0 0 _ ∈ G
        rw [Algebra.algebraMap_eq_smul_one, ← smul_single]; exact G.smul_mem (hunit 0 0) c }
  have hC : C = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← R_133.adjoin_eq_top prm (C : Set (R_133 prm)) (fun x => ?_) (fun x => ?_)]
    · exact Algebra.adjoin_le le_rfl
    · change single 0 0 (gE prm x) ∈ G
      rw [show (single 0 0 (gE prm x) : TT prm) = single 0 1 (gE prm x) * single 1 0 1 by
        rw [single_mul_single_same, mul_one], ← aL_coe]
      exact G.mul_mem (hmem false _) (hunit 1 0)
    · change single 0 0 (gS prm x) ∈ G
      rw [show (single 0 0 (gS prm x) : TT prm) = single 0 1 1 * single 1 0 (gS prm x) by
        rw [single_mul_single_same, one_mul], ← bL_coe]
      exact G.mul_mem (hunit 0 1) (hmem false _)
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine G.sum_mem fun i _ => G.sum_mem fun j _ => ?_
  have hr : M i j ∈ C := hC ▸ trivial
  rw [show (single i j (M i j) : TT prm) = single i 0 1 * single 0 0 (M i j) * single 0 j 1 by
    rw [single_mul_single_same, single_mul_single_same, one_mul, mul_one]]
  exact G.mul_mem (G.mul_mem (hunit i 0) hr) (hunit 0 j)

end R_133

end DartLean
