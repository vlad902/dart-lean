module

public import DartLean.Slop.PI.PIPrimeUniformDimension
public import DartLean.Slop.PI.PISurjective
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

/-! # Semiprime PI rings with ACC on annihilator ideals

Infrastructure for **T_100431/T_100432** (Rowen, *Polynomial Identities in Ring Theory*, Thm 1.7.34):

* `PIRules.ann I` — the (left) annihilator `{a | a I = 0}` of a two-sided ideal, a two-sided
  ideal; in a semiprime ring it is also the right annihilator (`mem_ann_iff'`).
* `PIRules.IsAnnIdeal` — the annihilator ideals.  With ACC on them (`AccAnn`), a semiprime ring
  has finitely many prime ideals with zero intersection (`exists_finset_primes_inf_eq_bot`), each
  of the form `ann A` for a minimal nonzero annihilator ideal `A`.
* `PIRules.P_85_left_of_accAnn` — semiprime + PI + ACC on annihilator ideals ⟹ finite left uniform
  dimension (`R ↪ ∏ R ⧸ Pᵢ`, each factor a prime PI ring, finite udim by Posner).
* the ACC hypothesis follows from ACC on left or on right annihilators (`accAnn_of_P_89_left`,
  `accAnn_of_P_89_right`) and is left–right symmetric for semiprime rings (`accAnn_op`).
-/

namespace DartLean

namespace PIRules

universe u

open MulOpposite

variable {R : Type u} [Ring R]

/-! ### Annihilator ideals -/

/-- The left annihilator `{a | ∀ x ∈ I, a * x = 0}` of a two-sided ideal, as a two-sided ideal. -/
def ann (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {a | ∀ x ∈ I, a * x = 0}
    (fun x _ => zero_mul x)
    (fun ha hb x hx => by rw [add_mul, ha x hx, hb x hx, add_zero])
    (fun ha x hx => by rw [neg_mul, ha x hx, neg_zero])
    (fun {s a} ha x hx => by rw [mul_assoc, ha x hx, mul_zero])
    (fun {a s} ha x hx => by rw [mul_assoc, ha _ (I.mul_mem_left s x hx)])

theorem mem_ann {I : TwoSidedIdeal R} {a : R} : a ∈ ann I ↔ ∀ x ∈ I, a * x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- In a semiprime ring the left and right annihilators of a two-sided ideal agree. -/
theorem mem_ann_iff' (hR : P_11 R) {I : TwoSidedIdeal R} {a : R} :
    a ∈ ann I ↔ ∀ x ∈ I, x * a = 0 := by
  rw [mem_ann]
  constructor
  · intro h x hx
    refine hR _ fun r => ?_
    rw [show x * a * r * (x * a) = x * (a * (r * x)) * a by noncomm_ring,
      h _ (I.mul_mem_left r x hx), mul_zero, zero_mul]
  · intro h x hx
    refine hR _ fun r => ?_
    rw [show a * x * r * (a * x) = a * (x * r * a) * x by noncomm_ring,
      h _ (I.mul_mem_right x r hx), mul_zero, zero_mul]

theorem ann_antitone {I J : TwoSidedIdeal R} (h : I ≤ J) : ann J ≤ ann I := fun _ ha =>
  mem_ann.mpr fun x hx => mem_ann.mp ha x (h hx)

theorem le_ann_ann (hR : P_11 R) (I : TwoSidedIdeal R) : I ≤ ann (ann I) := fun _ hx =>
  mem_ann.mpr fun _ ha => (mem_ann_iff' hR).mp ha _ hx

theorem ann_ann_ann (hR : P_11 R) (I : TwoSidedIdeal R) : ann (ann (ann I)) = ann I :=
  le_antisymm (ann_antitone (le_ann_ann hR I)) (le_ann_ann hR _)

theorem inf_ann_eq_bot (I : TwoSidedIdeal R) (hR : P_11 R) : I ⊓ ann I = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  rw [TwoSidedIdeal.mem_inf] at hx
  rw [TwoSidedIdeal.mem_bot]
  exact hR x fun r => by rw [mul_assoc, mem_ann.mp hx.2 _ (I.mul_mem_left r x hx.1)]

theorem ann_sup (I J : TwoSidedIdeal R) : ann (I ⊔ J) = ann I ⊓ ann J := by
  refine le_antisymm (le_inf (ann_antitone le_sup_left) (ann_antitone le_sup_right)) ?_
  intro a ha
  rw [TwoSidedIdeal.mem_inf] at ha
  refine mem_ann.mpr fun x hx => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := TwoSidedIdeal.mem_sup.mp hx
  rw [mul_add, mem_ann.mp ha.1 y hy, mem_ann.mp ha.2 z hz, add_zero]

/-- The annihilator ideals `ann I` of a ring. -/
def IsAnnIdeal (A : TwoSidedIdeal R) : Prop := ∃ I, A = ann I

variable (R) in
/-- ACC on annihilator ideals. -/
abbrev AccAnn : Prop := WellFoundedGT {A : TwoSidedIdeal R // IsAnnIdeal A}

theorem isAnnIdeal_ann (I : TwoSidedIdeal R) : IsAnnIdeal (ann I) := ⟨I, rfl⟩

theorem IsAnnIdeal.ann_ann (hR : P_11 R) {A : TwoSidedIdeal R} (h : IsAnnIdeal A) :
    ann (ann A) = A := by
  obtain ⟨I, rfl⟩ := h
  exact ann_ann_ann hR I

theorem IsAnnIdeal.inf {A B : TwoSidedIdeal R} (hA : IsAnnIdeal A) (hB : IsAnnIdeal B) :
    IsAnnIdeal (A ⊓ B) := by
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  exact ⟨I ⊔ J, (ann_sup I J).symm⟩

theorem isAnnIdeal_top : IsAnnIdeal (⊤ : TwoSidedIdeal R) :=
  ⟨⊥, le_antisymm (fun a _ => mem_ann.mpr fun x hx => by
    rw [show x = 0 from hx, mul_zero]) le_top⟩

/-- ACC on annihilator ideals gives DCC on them (`ann` is an order-reversing involution). -/
theorem wellFoundedLT_of_accAnn (hR : P_11 R) (h : AccAnn R) :
    WellFoundedLT {A : TwoSidedIdeal R // IsAnnIdeal A} := by
  let φ : {A : TwoSidedIdeal R // IsAnnIdeal A} → {A : TwoSidedIdeal R // IsAnnIdeal A} :=
    fun A => ⟨ann A.val, isAnnIdeal_ann _⟩
  refine Subrelation.wf (r := InvImage (· > ·) φ) ?_ (InvImage.wf φ h)
  intro A B hAB
  change (⟨ann B.val, _⟩ : {A : TwoSidedIdeal R // IsAnnIdeal A}) < ⟨ann A.val, _⟩
  refine lt_of_le_of_ne (show ann B.val ≤ ann A.val from ann_antitone hAB.le) fun he => hAB.ne ?_
  apply Subtype.ext
  have he' : ann B.val = ann A.val := congrArg Subtype.val he
  rw [← A.property.ann_ann hR, ← B.property.ann_ann hR, he']

/-- `{y | a R y = 0}`, a two-sided ideal. -/
def sandwichAnn (a : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y | ∀ r, a * r * y = 0}
    (fun r => mul_zero _)
    (fun hx hy r => by rw [mul_add, hx r, hy r, add_zero])
    (fun hx r => by rw [mul_neg, hx r, neg_zero])
    (fun {s y} hy r => by rw [← mul_assoc, mul_assoc a, hy])
    (fun {y s} hy r => by rw [← mul_assoc, hy, zero_mul])

theorem mem_sandwichAnn {a y : R} : y ∈ sandwichAnn a ↔ ∀ r, a * r * y = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y

/-- In a semiprime ring `{y | a R y = 0} = ann (RaR)` is an annihilator ideal. -/
theorem isAnnIdeal_sandwichAnn (hR : P_11 R) (a : R) : IsAnnIdeal (sandwichAnn a) := by
  refine ⟨TwoSidedIdeal.span {a}, ?_⟩
  ext y
  rw [mem_sandwichAnn, mem_ann_iff' hR]
  constructor
  · intro h x hx
    let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | ∀ r, x * r * y = 0}
      (fun r => by rw [zero_mul, zero_mul])
      (fun hx hy r => by rw [add_mul, add_mul, hx r, hy r, add_zero])
      (fun hx r => by rw [neg_mul, neg_mul, hx r, neg_zero])
      (fun {s x} hx r => by rw [mul_assoc s, mul_assoc s, hx r, mul_zero])
      (fun {x s} hx r => by rw [mul_assoc x, hx])
    have hK : ∀ z, z ∈ K ↔ ∀ r, z * r * y = 0 := fun z => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z
    have hle : TwoSidedIdeal.span {a} ≤ K :=
      TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ((hK a).mpr h))
    simpa using (hK x).mp (hle hx) 1
  · intro h r
    exact h (a * r) (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl))

/-- **The annihilator of a minimal nonzero annihilator ideal is prime** (semiprime ring). -/
theorem isPrimeIdeal_ann_of_minimal (hR : P_11 R) {A : TwoSidedIdeal R} (hA : IsAnnIdeal A)
    (hA0 : A ≠ ⊥) (hmin : ∀ B, IsAnnIdeal B → B ≤ A → B = ⊥ ∨ B = A) :
    IsPrimeIdeal (ann A) := by
  refine ⟨fun htop => hA0 ?_, fun a b hab => ?_⟩
  · refine le_bot_iff.mp fun x hx => ?_
    have h1 : (1 : R) ∈ ann A := by rw [htop]; trivial
    simpa using mem_ann.mp h1 x hx
  · rcases hmin _ (hA.inf (isAnnIdeal_sandwichAnn hR a)) inf_le_left with h | h
    · right
      refine mem_ann.mpr fun x hx => ?_
      have hbx : b * x ∈ A ⊓ sandwichAnn a := (TwoSidedIdeal.mem_inf _).mpr
        ⟨A.mul_mem_left _ _ hx, mem_sandwichAnn.mpr fun r => by
          rw [← mul_assoc]; exact mem_ann.mp (hab r) x hx⟩
      rw [h] at hbx
      exact hbx
    · left
      refine mem_ann.mpr fun x hx => ?_
      have hx' : x ∈ A ⊓ sandwichAnn a := h.symm ▸ hx
      simpa using mem_sandwichAnn.mp ((TwoSidedIdeal.mem_inf _).mp hx').2 1

/-- **Finitely many primes with zero intersection**: a semiprime ring with ACC on annihilator
ideals has finitely many prime ideals (each an annihilator ideal) meeting in `0`. -/
theorem exists_finset_primes (hR : P_11 R) (hacc : AccAnn R) :
    ∃ F : Finset (TwoSidedIdeal R), (∀ P ∈ F, IsPrimeIdeal P) ∧
      ∀ x, (∀ P ∈ F, x ∈ P) → x = 0 := by
  classical
  have hwf : WellFounded (α := {A : TwoSidedIdeal R // IsAnnIdeal A}) (· < ·) :=
    wellFoundedLT_of_accAnn hR hacc
  let S : Set {A : TwoSidedIdeal R // IsAnnIdeal A} := {B | ∃ F : Finset (TwoSidedIdeal R),
    (∀ P ∈ F, IsPrimeIdeal P) ∧ B.val = F.inf id}
  obtain ⟨B, ⟨F, hF, hBF⟩, hmin⟩ := hwf.has_min S ⟨⟨⊤, isAnnIdeal_top⟩, ∅, by simp, by simp⟩
  refine ⟨F, hF, fun x hx => ?_⟩
  have hB : B.val = ⊥ := by
    by_contra hne
    let T : Set {A : TwoSidedIdeal R // IsAnnIdeal A} := {A | A.val ≠ ⊥ ∧ A ≤ B}
    obtain ⟨A, ⟨hA0, hAB⟩, hAmin⟩ := hwf.has_min T ⟨B, hne, le_rfl⟩
    have hprime := isPrimeIdeal_ann_of_minimal hR A.property hA0 fun C hC hCA => by
      by_contra h
      push Not at h
      exact hAmin ⟨C, hC⟩ ⟨h.1, (show C ≤ A.val from hCA).trans hAB⟩
        (lt_of_le_of_ne hCA fun he => h.2 (congrArg Subtype.val he))
    refine hmin ⟨B.val ⊓ ann A.val, B.property.inf (isAnnIdeal_ann _)⟩
      ⟨insert (ann A.val) F, ?_, ?_⟩ ?_
    · intro P hP
      rcases Finset.mem_insert.mp hP with rfl | hP
      · exact hprime
      · exact hF P hP
    · simp [Finset.inf_insert, hBF, inf_comm]
    · refine lt_of_le_of_ne (show B.val ⊓ ann A.val ≤ B.val from inf_le_left) fun he => hA0 ?_
      have he' : B.val ⊓ ann A.val = B.val := congrArg Subtype.val he
      have hAA : A.val ≤ ann A.val := fun y hy => by
        have hyB : y ∈ B.val := (show A.val ≤ B.val from hAB) hy
        rw [← he'] at hyB
        exact ((TwoSidedIdeal.mem_inf _).mp hyB).2
      rw [← inf_ann_eq_bot A.val hR, inf_eq_left.mpr hAA]
  have hxB : x ∈ B.val := by
    rw [hBF]
    exact Finset.inf_induction (p := (x ∈ ·)) trivial
      (fun _ h1 _ h2 => (TwoSidedIdeal.mem_inf _).mpr ⟨h1, h2⟩) hx
  rw [hB] at hxB
  exact hxB

/-! ### Finite uniform dimension -/

section FUD

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Finite uniform dimension pulls back along an injective linear map. -/
theorem hasFiniteUniformDimension_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f)
    (h : HasFiniteUniformDimension R N) : HasFiniteUniformDimension R M := by
  rintro ⟨g, hg0, hgi⟩
  exact udim_ne_top h (udim_eq_top_of_forall_hasIndepChain fun n =>
    ((hasIndepChain_top_of_iSupIndep hg0 hgi n).map hf).mono le_top)

/-- `M ⧸ (N₁ ⊓ N₂) ↪ M ⧸ N₁ × M ⧸ N₂`. -/
theorem hasFiniteUniformDimension_quotient_inf (N₁ N₂ : Submodule R M)
    (h1 : HasFiniteUniformDimension R (M ⧸ N₁)) (h2 : HasFiniteUniformDimension R (M ⧸ N₂)) :
    HasFiniteUniformDimension R (M ⧸ (N₁ ⊓ N₂)) := by
  have hker : N₁ ⊓ N₂ = LinearMap.ker (N₁.mkQ.prod N₂.mkQ) := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  refine hasFiniteUniformDimension_of_injective
    ((N₁ ⊓ N₂).liftQ (N₁.mkQ.prod N₂.mkQ) hker.le) ?_ (hasFiniteUniformDimension_prod h1 h2)
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.ker_liftQ_eq_bot' _ _ hker

/-- A quotient ring of finite left uniform dimension has finite uniform dimension as a left
`R`-module. -/
theorem hasFiniteUniformDimension_quotient (I : Ideal R) [I.IsTwoSided]
    (h : P_85.left (R ⧸ I)) : HasFiniteUniformDimension R (R ⧸ I) := by
  have hsmul : ∀ (r : R) (m : R ⧸ I), Ideal.Quotient.mk I r • m = r • m := by
    intro r m
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
    rfl
  let E : Submodule R (R ⧸ I) ≃o Submodule (R ⧸ I) (R ⧸ I) :=
    { toFun := fun N =>
        { toAddSubmonoid := N.toAddSubmonoid
          smul_mem' := fun q m hm => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            rw [hsmul]
            exact N.smul_mem r hm }
      invFun := fun N =>
        { toAddSubmonoid := N.toAddSubmonoid
          smul_mem' := fun r m hm => by
            rw [← hsmul]
            exact N.smul_mem _ hm }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rintro ⟨f, hf0, hfi⟩
  exact h ⟨fun n => E (f n), fun n hn => hf0 n (E.injective (hn.trans E.map_bot.symm)),
    hfi.map_orderIso E⟩

end FUD

/-- **Semiprime + PI + ACC on annihilator ideals ⟹ finite left uniform dimension.**
`R ↪ ∏ R ⧸ Pᵢ` for the finitely many primes of `exists_finset_primes`, and each `R ⧸ Pᵢ` is a
prime PI ring, of finite uniform dimension by Posner (`P51.P_85_left_of_P_9_of_P_51`). -/
theorem P_85_left_of_accAnn (hR : P_11 R) (hpi : P_51 R) (hacc : AccAnn R) : P_85.left R := by
  classical
  obtain ⟨F, hF, h0⟩ := exists_finset_primes hR hacc
  have hfac : ∀ P ∈ F, HasFiniteUniformDimension R (R ⧸ P.asIdeal) := by
    intro P hP
    have h9 : P_9 (R ⧸ P.asIdeal) := (prime_quotient_iff P).mpr (hF P hP).2
    have h51 : P_51 (R ⧸ P.asIdeal) :=
      P51.P_51_of_surjective _ Ideal.Quotient.mk_surjective hpi
    exact hasFiniteUniformDimension_quotient _ (P51.P_85_left_of_P_9_of_P_51 h9 h51)
  have key : ∀ G ⊆ F, HasFiniteUniformDimension R (R ⧸ G.inf fun P => P.asIdeal) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      have : Subsingleton (R ⧸ (Finset.inf ∅ fun P : TwoSidedIdeal R => P.asIdeal)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact hasFiniteUniformDimension_of_subsingleton
    | insert P G _ ih =>
      intro hG
      rw [Finset.inf_insert]
      exact hasFiniteUniformDimension_quotient_inf _ _ (hfac P (hG (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hG))
  have hbot : (F.inf fun P => P.asIdeal) = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    rw [Submodule.mem_bot]
    refine h0 x fun P hP => ?_
    exact TwoSidedIdeal.mem_asIdeal.mp (Finset.inf_le (f := fun P : TwoSidedIdeal R => P.asIdeal)
      hP hx)
  have := key F subset_rfl
  rw [hbot] at this
  exact hasFiniteUniformDimension_congr (Submodule.quotEquivOfEqBot ⊥ rfl) this

/-! ### Where the ACC hypothesis comes from -/

/-- ACC on left annihilators gives ACC on annihilator ideals. -/
theorem accAnn_of_P_89_left (h : P_89.left R) : AccAnn R := by
  refine wellFoundedGT_of_forall_not_strictMono fun g hg => ?_
  have hann : ∀ n, ∃ X : Set R, ((g n).val : Set R) = {a : R | ∀ x ∈ X, a * x = 0} := by
    intro n
    obtain ⟨I, hI⟩ := (g n).property
    exact ⟨I, by rw [hI]; ext a; exact mem_ann⟩
  obtain ⟨n, hn⟩ := h (fun n => ((g n).val : Set R)) hann
    (fun n x hx => (show (g n).val ≤ (g (n + 1)).val from (hg (Nat.lt_succ_self n)).le) hx)
  exact (hg (Nat.lt_succ_self n)).not_ge (show (g (n + 1)).val ≤ (g n).val from fun x hx => hn hx)

/-- In a semiprime ring, ACC on right annihilators gives ACC on annihilator ideals. -/
theorem accAnn_of_P_89_right (hR : P_11 R) (h : P_89.right R) : AccAnn R := by
  refine wellFoundedGT_of_forall_not_strictMono fun g hg => ?_
  have hann : ∀ n, ∃ X : Set Rᵐᵒᵖ,
      unop ⁻¹' ((g n).val : Set R) = {a : Rᵐᵒᵖ | ∀ x ∈ X, a * x = 0} := by
    intro n
    obtain ⟨I, hI⟩ := (g n).property
    refine ⟨op '' (I : Set R), ?_⟩
    ext a
    simp only [Set.mem_preimage, SetLike.mem_coe, hI, mem_ann_iff' hR, Set.mem_ofPred_eq,
      Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ => ?_
    rw [← op_injective.eq_iff, op_mul, op_unop, op_zero]
  obtain ⟨n, hn⟩ := h (fun n => unop ⁻¹' ((g n).val : Set R)) hann
    (fun n x hx => (show (g n).val ≤ (g (n + 1)).val from (hg (Nat.lt_succ_self n)).le) hx)
  exact (hg (Nat.lt_succ_self n)).not_ge (show (g (n + 1)).val ≤ (g n).val from fun x hx =>
    hn (show unop (op x) ∈ ((g (n + 1)).val : Set R) from hx))

/-- For a semiprime ring, ACC on annihilator ideals passes to `Rᵐᵒᵖ`. -/
theorem accAnn_op (hR : P_11 R) (hacc : AccAnn R) : AccAnn Rᵐᵒᵖ := by
  refine wellFoundedGT_of_forall_not_strictMono fun g hg => ?_
  have hmem : ∀ n, IsAnnIdeal (g n).val.unop := fun n => by
    obtain ⟨J, hJ⟩ := (g n).property
    refine ⟨J.unop, ?_⟩
    ext a
    rw [TwoSidedIdeal.mem_unop_iff, hJ, mem_ann, mem_ann_iff' hR]
    constructor
    · intro h x hx
      have := h (op x) (TwoSidedIdeal.mem_unop_iff.mp hx)
      exact op_injective (by simpa using this)
    · intro h y hy
      have := h y.unop (TwoSidedIdeal.mem_unop_iff.mpr (by simpa using hy))
      exact unop_injective (by simpa using this)
  have : WellFoundedGT {A : TwoSidedIdeal R // IsAnnIdeal A} := hacc
  refine not_strictMono_of_wellFoundedGT (fun n => (⟨(g n).val.unop, hmem n⟩ :
    {A : TwoSidedIdeal R // IsAnnIdeal A})) fun m n hmn => ?_
  have h := hg hmn
  change (g m).val < (g n).val at h
  change (g m).val.unop < (g n).val.unop
  exact (TwoSidedIdeal.opOrderIso (R := R)).symm.strictMono h

end PIRules

end DartLean
