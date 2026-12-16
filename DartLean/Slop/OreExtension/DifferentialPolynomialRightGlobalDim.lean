module

public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import MathlibPRs.PR29558.RingTheory.GlobalDimension
public import DartLean.Slop.OreExtension.SkewPolynomialRightGlobalDim

@[expose] public section

/-! # Right global dimension of differential polynomial rings -/

open CategoryTheory MulOpposite

namespace DartLean.DiffPoly

universe u

variable {A : Type u} [Ring A] (d : RingDerivation A)

private def Q (N : Type u) [AddCommGroup N] := ℕ →₀ N

private noncomputable instance {N : Type u} [AddCommGroup N] : AddCommGroup (Q N) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ N))

private noncomputable def sg {N : Type u} [AddCommGroup N] (i : ℕ) (n : N) : Q N :=
  Finsupp.single i n

private noncomputable def assemble {N B : Type u} [AddCommGroup N] [AddCommGroup B]
    (f : ℕ → N →+ B) : Q N →+ B := Finsupp.liftAddHom f

@[simp] private theorem assemble_sg {N B : Type u} [AddCommGroup N] [AddCommGroup B]
    (f : ℕ → N →+ B) (i : ℕ) (n : N) : assemble f (sg i n) = f i n :=
  Finsupp.liftAddHom_apply_single _ _ _

private theorem q_ext {N B : Type u} [AddCommGroup N] [AddCommGroup B]
    {f g : Q N →+ B} (h : ∀ i n, f (sg i n) = g (sg i n)) : f = g :=
  Finsupp.addHom_ext h

private theorem q_induction {N : Type u} [AddCommGroup N] {P : Q N → Prop}
    (q : Q N) (zero : P 0) (add : ∀ p q, P p → P q → P (p + q))
    (single : ∀ i n, P (sg i n)) : P q :=
  Finsupp.induction_linear q zero add single

private theorem poly_induction {P : DiffPoly d → Prop} (p : DiffPoly d)
    (h0 : P 0) (ha : ∀ p q, P p → P q → P (p + q))
    (hm : ∀ i a, P (monomial d i a)) : P p :=
  Finsupp.induction_linear p h0 ha hm

private def scalar {R B : Type u} [Ring R] [AddCommGroup B] [Module R B] (r : R) : B →+ B :=
  ⟨⟨(r • ·), smul_zero _⟩, smul_add _⟩

section Induction

variable {N : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N]

private noncomputable def put (n : N) : DiffPoly d →+ Q N :=
  Finsupp.liftAddHom fun i => (Finsupp.singleAddHom i).comp
    ((Module.toAddMonoidEnd Aᵐᵒᵖ N).toAddMonoidHom.comp
      MulOpposite.opAddEquiv.toAddMonoidHom |>.flip n)

@[simp] private theorem put_monomial (n : N) (i : ℕ) (a : A) :
    put d n (monomial d i a) = sg i (op a • n) :=
  Finsupp.liftAddHom_apply_single _ _ _

private theorem put_C_mul (n : N) (a : A) (p : DiffPoly d) :
    put d n (C d a * p) = put d (op a • n) p := by
  induction p using poly_induction d with
  | h0 => simp
  | ha p q hp hq => simp only [mul_add, map_add, hp, hq]
  | hm i b =>
    rw [monomial_eq d i b, ← mul_assoc, ← map_mul, ← monomial_eq, ← monomial_eq,
      put_monomial, put_monomial, op_mul, mul_smul]

private noncomputable def actQ (p : DiffPoly d) : AddMonoid.End (Q N) :=
  assemble fun i =>
    { toFun := fun n => put d n (X d ^ i * p)
      map_zero' := by
        induction X d ^ i * p using poly_induction d <;> simp_all [sg, Finsupp.single_zero] ; rfl
      map_add' := fun n m => by
        induction X d ^ i * p using poly_induction d <;>
          simp_all [smul_add, sg, Finsupp.single_add, add_add_add_comm] ; rfl }

@[simp] private theorem actQ_sg (p : DiffPoly d) (i : ℕ) (n : N) :
    actQ d p (sg i n) = put d n (X d ^ i * p) := assemble_sg _ _ _

private theorem actQ_put (p q : DiffPoly d) (n : N) :
    actQ d q (put d n p) = put d n (p * q) := by
  induction p using poly_induction d with
  | h0 => simp
  | ha a b ha hb => simp [add_mul, ha, hb]
  | hm i a =>
    rw [put_monomial, actQ_sg, monomial_eq, mul_assoc, put_C_mul]

private noncomputable def rep : (DiffPoly d)ᵐᵒᵖ →+* AddMonoid.End (Q N) where
  toFun p := actQ d p.unop
  map_zero' := q_ext fun i n => by change actQ d 0 (sg i n) = 0; simp
  map_one' := q_ext fun i n => by change actQ d 1 (sg i n) = sg i n; simp
  map_add' p q := q_ext fun i n => by
    change actQ d (p.unop + q.unop) (sg i n) = actQ d p.unop (sg i n) + actQ d q.unop (sg i n)
    simp [mul_add]
  map_mul' p q := q_ext fun i n => by
    change actQ d (q.unop * p.unop) (sg i n) = actQ d p.unop (actQ d q.unop (sg i n))
    rw [actQ_sg, actQ_sg, actQ_put, mul_assoc]

private noncomputable instance : Module (DiffPoly d)ᵐᵒᵖ (Q N) :=
  Module.compHom (Q N) (rep (N := N) d)

private theorem smul_sg (p : DiffPoly d) (i : ℕ) (n : N) :
    op p • sg i n = put d n (X d ^ i * p) := actQ_sg d p i n

private theorem smul_sg_zero (p : DiffPoly d) (n : N) :
    op p • sg 0 n = put d n p := by rw [smul_sg, pow_zero, one_mul]

end Induction

private def Res (_ : RingDerivation A) (M : Type u) := M
private def unres {M : Type u} (m : Res d M) : M := m

private instance {M : Type u} [AddCommGroup M] : AddCommGroup (Res d M) := ‹AddCommGroup M›

private noncomputable instance restrict {M : Type u} [AddCommGroup M] [Module (DiffPoly d)ᵐᵒᵖ M] :
    Module Aᵐᵒᵖ (Res d M) := Module.compHom M (RingHom.op (C d))


section Extend

variable {N B : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N] [AddCommGroup B]
  [Module (DiffPoly d)ᵐᵒᵖ B]

private noncomputable def extendAdd (f : N →ₗ[Aᵐᵒᵖ] Res d B) : Q N →+ B :=
  assemble fun i => (scalar (op (X d ^ i))).comp f.toAddMonoidHom

@[simp] private theorem extendAdd_sg (f : N →ₗ[Aᵐᵒᵖ] Res d B) (i : ℕ) (n : N) :
    extendAdd d f (sg i n) = op (X d ^ i) • (unres d (f n)) :=
  assemble_sg _ _ _

private theorem extendAdd_put (f : N →ₗ[Aᵐᵒᵖ] Res d B) (p : DiffPoly d) (n : N) :
    extendAdd d f (put d n p) = op p • (unres d (f n)) := by
  induction p using poly_induction d with
  | h0 => simp
  | ha p q hp hq => rw [map_add, map_add, hp, hq, MulOpposite.op_add, add_smul]
  | hm i a =>
    rw [put_monomial, extendAdd_sg, f.map_smul, monomial_eq, op_mul, mul_smul]
    rfl

private noncomputable def extend (f : N →ₗ[Aᵐᵒᵖ] Res d B) :
    Q N →ₗ[(DiffPoly d)ᵐᵒᵖ] B where
  __ := extendAdd d f
  map_smul' r q := DFunLike.congr_fun
    (q_ext (f := (extendAdd d f).comp (scalar r)) (g := (scalar r).comp (extendAdd d f))
      fun i n => by
        change extendAdd d f (op r.unop • sg i n) = r • extendAdd d f (sg i n)
        rw [smul_sg, extendAdd_put, extendAdd_sg, op_mul, mul_smul, op_unop]) q

@[simp] private theorem extend_sg (f : N →ₗ[Aᵐᵒᵖ] Res d B) (i : ℕ) (n : N) :
    extend d f (sg i n) = op (X d ^ i) • (unres d (f n)) := extendAdd_sg d f i n

end Extend

section Projective

variable {N : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N]

private theorem projective_Q [Module.Projective Aᵐᵒᵖ N] :
    Module.Projective (DiffPoly d)ᵐᵒᵖ (Q N) := by
  refine Module.Projective.of_lifting_property (fun {P B} _ _ _ _ f g hf => ?_)
  let fA : Res d P →ₗ[Aᵐᵒᵖ] Res d B :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c a => f.map_smul _ a }
  let g₀ : N →ₗ[Aᵐᵒᵖ] Res d B :=
    { toFun := fun n => g (sg 0 n)
      map_add' := fun n n' => by rw [show sg 0 (n + n') = sg 0 n + sg 0 n' from Finsupp.single_add 0 n n', map_add]; rfl
      map_smul' := fun c n => by
        change g (sg 0 (op c.unop • n)) = op (C d c.unop) • g (sg 0 n)
        rw [← map_smul, smul_sg_zero, C_apply, put_monomial] }
  obtain ⟨h₀, hh₀⟩ := Module.projective_lifting_property fA g₀ hf
  refine ⟨extend d h₀, ?_⟩
  apply LinearMap.toAddMonoidHom_injective
  apply q_ext
  intro i n
  change f (extend d h₀ (sg i n)) = g (sg i n)
  rw [extend_sg, map_smul]
  have h := DFunLike.congr_fun hh₀ n
  change f (unres d (h₀ n)) = g (sg 0 n) at h
  rw [h, ← map_smul, smul_sg_zero, X_pow, put_monomial, op_one, one_smul]

end Projective


section Resolution

variable {M : Type u} [AddCommGroup M] [Module (DiffPoly d)ᵐᵒᵖ M]

private def toRes (m : M) : Res d M := m

private noncomputable def augmentation : Q (Res d M) →ₗ[(DiffPoly d)ᵐᵒᵖ] M :=
  extend d LinearMap.id

private theorem augmentation_sg (i : ℕ) (m : M) :
    augmentation d (sg i (toRes d m)) = op (X d ^ i) • m := extend_sg d _ _ _

private noncomputable def differentialGenerator :
    Res d M →ₗ[Aᵐᵒᵖ] Res d (Q (Res d M)) where
  toFun m := toRes d (sg 1 m - sg 0 (toRes d (op (X d) • unres d m)))
  map_add' m n := by
    change sg 1 (m + n) - sg 0 (toRes d (op (X d) • (unres d m + unres d n))) =
      (sg 1 m - sg 0 (toRes d (op (X d) • unres d m))) +
      (sg 1 n - sg 0 (toRes d (op (X d) • unres d n)))
    rw [smul_add]
    change sg 1 (m + n) -
      sg 0 (toRes d (op (X d) • unres d m) + toRes d (op (X d) • unres d n)) = _
    simp only [sg, Finsupp.single_add]
    abel
  map_smul' c m := by
    let a := c.unop
    change sg 1 (op a • m) - sg 0 (toRes d (op (X d) • op (C d a) • unres d m)) =
      op (C d a) • (sg 1 m - sg 0 (toRes d (op (X d) • unres d m)))
    rw [smul_sub, smul_sg, smul_sg_zero, pow_one, X_mul_C, map_add, show C d a * X d = monomial d 1 a by rw [monomial_eq, pow_one],
      C_apply d (d a), put_monomial, put_monomial, C_apply, put_monomial]
    change sg 1 (op a • m) - sg 0 (toRes d (op (X d) • op (C d a) • unres d m)) =
      sg 1 (op a • m) + sg 0 (toRes d (op (C d (d a)) • unres d m)) -
        sg 0 (toRes d (op (C d a) • op (X d) • unres d m))
    rw [← mul_smul (op (C d a)) (op (X d)), ← op_mul, X_mul_C,
      MulOpposite.op_add, add_smul]
    change _ = _ + sg 0 (toRes d (op (C d (d a)) • unres d m)) -
      sg 0 (toRes d (op (C d a * X d) • unres d m) +
        toRes d (op (C d (d a)) • unres d m))
    rw [show ∀ x y : Res d M, sg 0 (x + y) = sg 0 x + sg 0 y from Finsupp.single_add 0]
    rw [op_mul, mul_smul]
    abel

private noncomputable def differential : Q (Res d M) →ₗ[(DiffPoly d)ᵐᵒᵖ] Q (Res d M) :=
  extend d (differentialGenerator d)

private theorem differential_sg (i : ℕ) (m : M) :
    differential d (sg i (toRes d m)) =
      sg (i + 1) (toRes d m) - sg i (toRes d (op (X d) • m)) := by
  rw [differential, extend_sg]
  change op (X d ^ i) • (sg 1 (toRes d m) - sg 0 (toRes d (op (X d) • m))) = _
  rw [smul_sub, smul_sg, smul_sg_zero, ← pow_add, X_pow, X_pow, put_monomial, put_monomial,
    op_one, one_smul, one_smul, Nat.add_comm]

private theorem augmentation_comp_differential :
    (augmentation (M := M) d).comp (differential d) = 0 := by
  apply LinearMap.toAddMonoidHom_injective
  apply q_ext
  intro i m
  change augmentation d (differential d (sg i (toRes d (unres d m)))) = 0
  rw [differential_sg, map_sub, augmentation_sg, augmentation_sg, ← mul_smul, ← op_mul,
    ← pow_succ', sub_self]

private theorem differential_exact :
    Function.Exact (differential (M := M) d) (augmentation d) := by
  have h : ∀ (i : ℕ) (m : M),
      sg i (toRes d m) - sg 0 (toRes d (op (X d ^ i) • m)) ∈
        LinearMap.range (differential d) := by
    intro i
    induction i with
    | zero => intro m; simp
    | succ i ih =>
      intro m
      have h₁ := LinearMap.mem_range_self (differential d) (sg i (toRes d m))
      rw [differential_sg] at h₁
      have h₂ := (LinearMap.range (differential d)).add_mem h₁ (ih (op (X d) • m))
      rwa [← mul_smul, ← op_mul, ← pow_succ', sub_add_sub_cancel] at h₂
  intro q
  constructor
  · intro hq
    have H : q - sg 0 (toRes d (augmentation d q)) ∈ LinearMap.range (differential d) := by
      clear hq
      induction q using q_induction with
      | zero =>
        rw [map_zero, show sg 0 (toRes d (0 : M)) = 0 from Finsupp.single_zero _, sub_zero]
        exact (LinearMap.range (differential (M := M) d)).zero_mem
      | add p q hp hq =>
        rw [map_add]
        change p + q - sg 0 (toRes d (augmentation d p) + toRes d (augmentation d q)) ∈ _
        rw [show ∀ x y : Res d M, sg 0 (x + y) = sg 0 x + sg 0 y from Finsupp.single_add 0,
          add_sub_add_comm]
        exact (LinearMap.range (differential d)).add_mem hp hq
      | single i m =>
        change sg i (toRes d (unres d m)) - sg 0 (toRes d
          (augmentation d (sg i (toRes d (unres d m))))) ∈ _
        rw [augmentation_sg]
        exact h i (unres d m)
    rwa [hq, show sg 0 (toRes d (0 : M)) = 0 from Finsupp.single_zero _, sub_zero] at H
  · rintro ⟨p, rfl⟩
    exact DFunLike.congr_fun (augmentation_comp_differential d) p

private noncomputable def back : ℕ → Res d M →+ Q (Res d M)
  | 0 => 0
  | i + 1 => Finsupp.singleAddHom i +
    (back i).comp (show Res d M →+ Res d M from scalar (B := M) (op (X d)))

private theorem differential_injective : Function.Injective (differential (M := M) d) := by
  refine Function.LeftInverse.injective (g := assemble (back (M := M) d)) ?_
  intro q
  exact DFunLike.congr_fun
    (q_ext (f := (assemble (back (M := M) d)).comp (differential d).toAddMonoidHom)
      (g := AddMonoidHom.id _) fun i m => by
        change assemble (back (M := M) d)
          (differential d (sg i (toRes d (unres d m)))) = sg i m
        rw [differential_sg, map_sub, assemble_sg, assemble_sg, back]
        change sg i m + back d i (toRes d (op (X d) • unres d m)) -
          back d i (toRes d (op (X d) • unres d m)) = sg i m
        exact add_sub_cancel_right _ _) q

end Resolution

section Dimension

open ShortComplex

variable {N P : Type u} [AddCommGroup N] [AddCommGroup P] [Module Aᵐᵒᵖ N] [Module Aᵐᵒᵖ P]

private noncomputable def qMap (f : N →ₗ[Aᵐᵒᵖ] P) :
    Q N →ₗ[(DiffPoly d)ᵐᵒᵖ] Q P :=
  extend d
    { toFun := fun n => toRes d (sg 0 (f n))
      map_add' := fun n m => by
        change sg 0 (f (n + m)) = sg 0 (f n) + sg 0 (f m)
        rw [map_add]
        exact Finsupp.single_add _ _ _
      map_smul' := fun a n => by
        change sg 0 (f (a • n)) = op (C d a.unop) • sg 0 (f n)
        rw [map_smul, smul_sg_zero, C_apply, put_monomial, op_unop] }

private theorem qMap_eq (f : N →ₗ[Aᵐᵒᵖ] P) :
    (qMap d f).toAddMonoidHom =
      (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom : Q N →+ Q P) := by
  apply q_ext
  intro i n
  change qMap d f (sg i n) = Finsupp.mapRange f f.map_zero (Finsupp.single i n)
  rw [Finsupp.mapRange_single]
  rw [qMap, extend_sg]
  change op (X d ^ i) • sg 0 (f n) = sg i (f n)
  rw [smul_sg_zero, X_pow, put_monomial, op_one, one_smul]

private theorem qMap_coe (f : N →ₗ[Aᵐᵒᵖ] P) :
    (⇑(qMap d f) : Q N → Q P) = Finsupp.mapRange f f.map_zero := by
  funext q
  exact DFunLike.congr_fun (qMap_eq d f) q

private theorem qMap_exact {L : Type u} [AddCommGroup L] [Module Aᵐᵒᵖ L]
    (f : N →ₗ[Aᵐᵒᵖ] P) (g : P →ₗ[Aᵐᵒᵖ] L) (h : Function.Exact f g) :
    Function.Exact (qMap d f) (qMap d g) := by
  rw [qMap_coe, qMap_coe]
  exact SkewRightGlobalDim.finsupp_exact (φ := f.toAddMonoidHom) (ψ := g.toAddMonoidHom) h

private theorem qMap_injective (f : N →ₗ[Aᵐᵒᵖ] P) (h : Function.Injective f) :
    Function.Injective (qMap d f) := by
  rw [qMap_coe]
  exact Finsupp.mapRange_injective _ f.map_zero h

private theorem qMap_surjective (f : N →ₗ[Aᵐᵒᵖ] P) (h : Function.Surjective f) :
    Function.Surjective (qMap d f) := by
  rw [qMap_coe]
  exact Finsupp.mapRange_surjective _ f.map_zero h

private theorem pd_Q_of_exact {L : Type u} [AddCommGroup L] [Module Aᵐᵒᵖ L]
    (f : N →ₗ[Aᵐᵒᵖ] P) (g : P →ₗ[Aᵐᵒᵖ] L) (hex : Function.Exact f g)
    (hi : Function.Injective f) (hs : Function.Surjective g) (n : ℕ)
    (hN : HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q N)) n)
    (hP : HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q P)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q L)) (n + 1) := by
  have he := qMap_exact d f g hex
  have h0 : (qMap d g).comp (qMap d f) = 0 :=
    LinearMap.ext fun q => he.apply_apply_eq_zero q
  exact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ h0) he
    (qMap_injective d f hi) (qMap_surjective d g hs)).hasProjectiveDimensionLT_X₃ n hN hP

noncomputable local instance {ι : Type u} : AddCommGroup (ι →₀ Aᵐᵒᵖ) :=
  Finsupp.instAddCommGroup

private theorem pd_Q_succ (n : ℕ) (N : Type u) [AddCommGroup N] [Module Aᵐᵒᵖ N]
    (ih : ∀ (P : Type u) [AddCommGroup P] [Module Aᵐᵒᵖ P],
      HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ P) (n + 1) →
        HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q P)) (n + 1))
    (h : HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ N) (n + 2)) :
      HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q N)) (n + 2) := by
  let p : (N →₀ Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] N := Finsupp.linearCombination Aᵐᵒᵖ id
  have hp : Function.Surjective p := fun y => ⟨Finsupp.single y 1, by simp [p]⟩
  have hS := LinearMap.shortExact_shortComplexKer hp
  have hF : HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (N →₀ Aᵐᵒᵖ)) (n + 1) := by
    have hP := (IsProjective.iff_projective (R := Aᵐᵒᵖ) (N →₀ Aᵐᵒᵖ)).mp inferInstance
    have := projective_iff_hasProjectiveDimensionLT_one.mp hP
    exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
  have hK : HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p)) (n + 1) :=
    hS.hasProjectiveDimensionLT_X₁ (n + 1) hF h
  have ihK := ih (LinearMap.ker p) hK
  have hQF : HasProjectiveDimensionLT
      (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q (N →₀ Aᵐᵒᵖ))) (n + 2) := by
    have hP := (IsProjective.iff_projective (R := (DiffPoly d)ᵐᵒᵖ) (Q (N →₀ Aᵐᵒᵖ))).mp
      (projective_Q d)
    have := projective_iff_hasProjectiveDimensionLT_one.mp hP
    exact hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
  exact pd_Q_of_exact (N := LinearMap.ker p) d (LinearMap.ker p).subtype p
    (LinearMap.exact_subtype_ker_map p) (LinearMap.ker p).injective_subtype hp (n + 1) ihK hQF

private theorem hasProjectiveDimensionLT_Q : ∀ (n : ℕ) (N : Type u)
    [AddCommGroup N] [Module Aᵐᵒᵖ N],
    HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ N) (n + 1) →
      HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q N)) (n + 1)
  | 0, N, _, _, h => by
    have := (IsProjective.iff_projective (R := Aᵐᵒᵖ) N).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := (DiffPoly d)ᵐᵒᵖ) (Q N)).mp (projective_Q d))
  | n + 1, N, _, _, h => pd_Q_succ d n N (hasProjectiveDimensionLT_Q n) h

/-- Adjoining a differential polynomial variable raises right global dimension by at most one. -/
theorem globalDimension_op_le (n : ℕ) (h : globalDimension.{u} Aᵐᵒᵖ ≤ n) :
    globalDimension.{u} (DiffPoly d)ᵐᵒᵖ ≤ (n + 1 : ℕ) := by
  rw [globalDimension_le_iff] at h ⊢
  intro M
  have h₁ := hasProjectiveDimensionLT_Q d n (Res d M) (h (ModuleCat.of Aᵐᵒᵖ (Res d M)))
  have h₂ : HasProjectiveDimensionLT (ModuleCat.of (DiffPoly d)ᵐᵒᵖ (Q (Res d M))) (n + 2) :=
    hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega)
  have hs : Function.Surjective (augmentation (M := M) d) := fun m =>
    ⟨sg 0 (toRes d m), by rw [augmentation_sg, pow_zero, op_one, one_smul]⟩
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero _ _ (augmentation_comp_differential (M := M) d))
    (differential_exact d) (differential_injective d) hs
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h₁ h₂

end Dimension

end DartLean.DiffPoly
