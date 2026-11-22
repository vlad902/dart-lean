module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import MathlibPRs.PR29558.RingTheory.GlobalDimension

@[expose] public section

/-!
# Global dimension of a free algebra: `gl.dim R⟨X⟩ ≤ gl.dim R + 1`

Let `T = R⟨X⟩` be the free algebra over a commutative ring `R` on an alphabet `X`.  For an
`R`-module `N` let `Q N = FreeMonoid X →₀ N` (`= T ⊗_R N`), a left `T`-module through left
translation of words (`xᵢ · (w ⊗ n) = xᵢw ⊗ n`).

* `projective_Q` : `Q N` is a projective `T`-module when `N` is a projective `R`-module (`Q` is
  left adjoint to restriction of scalars, `Hom_T(Q N, A) = Hom_R(N, A)`).
* `hasProjectiveDimensionLT_Q` : `pd_T (Q N) ≤ pd_R N` (`Q` is exact).
* For every left `T`-module `M` there is a short exact sequence of `T`-modules
  `0 → Q (X →₀ M) →ᵈ Q M →ᵉ M → 0`, `d(w ⊗ (x, m)) = wx ⊗ m - w ⊗ xm`, `ε(w ⊗ m) = wm`
  (the standard resolution of a module over a tensor algebra).  `ε ∘ d = 0` and
  `ker ε ⊆ im d` because `w ⊗ m ≡ 1 ⊗ wm` modulo `im d`; `d` is injective because it has the
  additive left inverse `s(a₁⋯a_k ⊗ m) = ∑ⱼ a₁⋯a_{j-1} ⊗ (aⱼ, a_{j+1}⋯a_k m)`.
* `globalDimension_le` : `gl.dim R ≤ n ⟹ gl.dim R⟨X⟩ ≤ n + 1`.

This is the standard resolution of a module over a tensor ring (P. M. Cohn, *Free Rings and
Their Relations*, 2nd ed., Academic Press, 1985; W. Dicks, *Mayer–Vietoris presentations over
colimits of rings*, Proc. London Math. Soc. (3) 34 (1977) 557–576).
-/

universe u

open CategoryTheory

namespace DartLean

namespace FreeAlgebraGlobalDim

variable {R : Type u} [CommRing R] {X : Type u}

variable (R) in
/-- Words of the free monoid as elements of the free algebra. -/
noncomputable def wd : FreeMonoid X →* FreeAlgebra R X := FreeMonoid.lift (FreeAlgebra.ι R)

@[simp] theorem wd_of (x : X) : wd R (FreeMonoid.of x) = FreeAlgebra.ι R x := by simp [wd]

section mkT

variable {A B : Type*} [AddCommGroup A] [Module (FreeAlgebra R X) A] [AddCommGroup B]
  [Module (FreeAlgebra R X) B]

/-- An additive map commuting with the scalars of `R` and with each generator is `R⟨X⟩`-linear. -/
noncomputable def mkT (f : A →+ B)
    (h0 : ∀ (r : R) a, f (algebraMap R (FreeAlgebra R X) r • a) =
      algebraMap R (FreeAlgebra R X) r • f a)
    (h1 : ∀ (x : X) a, f (FreeAlgebra.ι R x • a) = FreeAlgebra.ι R x • f a) :
    A →ₗ[FreeAlgebra R X] B where
  toFun := f
  map_add' := f.map_add
  map_smul' t a := by
    induction t using FreeAlgebra.induction generalizing a with
    | grade0 r => exact h0 r a
    | grade1 x => exact h1 x a
    | mul s t hs ht =>
      simp only [RingHom.id_apply] at hs ht ⊢
      rw [mul_smul, hs, ht, mul_smul]
    | add s t hs ht =>
      simp only [RingHom.id_apply] at hs ht ⊢
      rw [add_smul, map_add, hs, ht, add_smul]

@[simp] theorem mkT_apply (f : A →+ B) (h0) (h1) (a : A) :
    mkT (R := R) (X := X) f h0 h1 a = f a := rfl

end mkT

section Q

variable (X) in
/-- `Q N = R⟨X⟩ ⊗_R N`, realized as `FreeMonoid X →₀ N`. -/
def Q (N : Type u) [AddCommGroup N] : Type u := FreeMonoid X →₀ N

variable {N : Type u} [AddCommGroup N] [Module R N]

noncomputable instance : AddCommGroup (Q X N) := inferInstanceAs (AddCommGroup (FreeMonoid X →₀ N))

noncomputable instance : Module R (Q X N) := inferInstanceAs (Module R (FreeMonoid X →₀ N))

/-- Left translation by a letter. -/
noncomputable def shift (x : X) : Q X N →ₗ[R] Q X N :=
  Finsupp.lmapDomain N R (FreeMonoid.of x * ·)

variable (R N) in
/-- The action of `R⟨X⟩` on `Q N`. -/
noncomputable def act : FreeAlgebra R X →ₐ[R] Module.End R (Q X N) :=
  FreeAlgebra.lift R (shift (R := R) (N := N))

noncomputable instance : Module (FreeAlgebra R X) (Q X N) :=
  Module.compHom (Q X N) (act R N).toRingHom

/-- The single word `w ⊗ n`. -/
noncomputable def sg (w : FreeMonoid X) (n : N) : Q X N := Finsupp.single w n

theorem smul_def (t : FreeAlgebra R X) (q : Q X N) : t • q = act R N t q := rfl

theorem ι_smul_sg (x : X) (w : FreeMonoid X) (n : N) :
    FreeAlgebra.ι R x • sg w n = sg (FreeMonoid.of x * w) n := by
  rw [smul_def, act, FreeAlgebra.lift_ι_apply]
  exact Finsupp.mapDomain_single

theorem algebraMap_smul (r : R) (q : Q X N) :
    algebraMap R (FreeAlgebra R X) r • q = r • q := by
  rw [smul_def, AlgHom.commutes]; rfl

theorem wd_smul_sg (w v : FreeMonoid X) (n : N) : wd R w • sg v n = sg (w * v) n := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x w ih => rw [map_mul, mul_smul, ih, wd_of, ι_smul_sg, mul_assoc]

theorem sg_add (w : FreeMonoid X) (n n' : N) : sg w (n + n') = sg w n + sg w n' :=
  Finsupp.single_add _ _ _

theorem sg_sub (w : FreeMonoid X) (n n' : N) : sg w (n - n') = sg w n - sg w n' :=
  Finsupp.single_sub _ _ _

theorem sg_zero (w : FreeMonoid X) : sg w (0 : N) = 0 := Finsupp.single_zero _

theorem smul_sg (r : R) (w : FreeMonoid X) (n : N) : r • sg w n = sg w (r • n) :=
  Finsupp.smul_single _ _ _

/-- Induction principle for `Q N`. -/
theorem Q_induction {P : Q X N → Prop} (q : Q X N) (h0 : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q)) (hsg : ∀ w n, P (sg w n)) : P q :=
  Finsupp.induction_linear (motive := P) q h0 hadd hsg

/-- An additive map out of `Q N` is determined by its values on the `sg w n`. -/
noncomputable def liftQ {B : Type*} [AddCommGroup B] (F : FreeMonoid X → N →+ B) : Q X N →+ B :=
  Finsupp.liftAddHom F

theorem liftQ_sg {B : Type*} [AddCommGroup B] (F : FreeMonoid X → N →+ B) (w : FreeMonoid X)
    (n : N) : liftQ F (sg w n) = F w n :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- `w ⊗ -` as an additive map. -/
noncomputable def sgHom (w : FreeMonoid X) : N →+ Q X N := Finsupp.singleAddHom w

@[simp] theorem sgHom_apply (w : FreeMonoid X) (n : N) : sgHom w n = sg w n := rfl

/-- Scalar multiplication as an additive map. -/
def smulHom {S A : Type*} [Ring S] [AddCommGroup A] [Module S A] (t : S) : A →+ A :=
  AddMonoidHom.mk' (t • ·) (smul_add t)

@[simp] theorem smulHom_apply {S A : Type*} [Ring S] [AddCommGroup A] [Module S A] (t : S)
    (a : A) : smulHom t a = t • a := rfl

variable {N' : Type u} [AddCommGroup N'] [Module R N']

/-- `Q` on morphisms, additively. -/
noncomputable def QmapAdd (φ : N →ₗ[R] N') : Q X N →+ Q X N' :=
  liftQ fun w => (sgHom w).comp φ.toAddMonoidHom

theorem QmapAdd_sg (φ : N →ₗ[R] N') (w : FreeMonoid X) (n : N) :
    QmapAdd φ (sg w n) = sg w (φ n) := liftQ_sg _ _ _

/-- `Q` on morphisms. -/
noncomputable def Qmap (φ : N →ₗ[R] N') : Q X N →ₗ[FreeAlgebra R X] Q X N' :=
  mkT (QmapAdd φ)
    (fun r q => by
      induction q using Q_induction with
      | h0 => simp
      | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
      | hsg w n =>
        rw [algebraMap_smul, algebraMap_smul, smul_sg, QmapAdd_sg, QmapAdd_sg, smul_sg,
          φ.map_smul])
    (fun x q => by
      induction q using Q_induction with
      | h0 => simp
      | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
      | hsg w n => rw [ι_smul_sg, QmapAdd_sg, QmapAdd_sg, ι_smul_sg])

theorem Qmap_sg (φ : N →ₗ[R] N') (w : FreeMonoid X) (n : N) : Qmap φ (sg w n) = sg w (φ n) :=
  QmapAdd_sg _ _ _

end Q

section Projective

variable {N : Type u} [AddCommGroup N] [Module R N]

/-- **`Q N` is projective over `R⟨X⟩` when `N` is projective over `R`.** -/
theorem projective_Q [Module.Projective R N] :
    Module.Projective (FreeAlgebra R X) (Q X N) := by
  refine Module.Projective.of_lifting_property (fun {A B} _ _ _ _ f g hf => ?_)
  let _ : Module R A := Module.compHom A (algebraMap R (FreeAlgebra R X))
  let _ : Module R B := Module.compHom B (algebraMap R (FreeAlgebra R X))
  let fR : A →ₗ[R] B :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun r a => f.map_smul _ a }
  let g₀ : N →ₗ[R] B :=
    { toFun := fun n => g (sg 1 n)
      map_add' := fun n n' => by rw [sg_add, map_add]
      map_smul' := fun r n => by
        rw [← smul_sg, ← algebraMap_smul, map_smul]
        rfl }
  obtain ⟨h₀, hh₀⟩ := Module.projective_lifting_property fR g₀ hf
  let H : Q X N →+ A := liftQ fun w => (smulHom (wd R w)).comp h₀.toAddMonoidHom
  have Hsg : ∀ w n, H (sg w n) = wd R w • h₀ n := fun w n => liftQ_sg _ _ _
  refine ⟨mkT H (fun r q => ?_) (fun x q => ?_), ?_⟩
  · induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
    | hsg w n =>
      rw [algebraMap_smul, smul_sg, Hsg, Hsg, h₀.map_smul]
      change wd R w • (algebraMap R (FreeAlgebra R X) r • h₀ n) =
        algebraMap R (FreeAlgebra R X) r • (wd R w • h₀ n)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]
  · induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
    | hsg w n =>
      rw [ι_smul_sg, Hsg, Hsg, map_mul, wd_of, mul_smul]
  · refine LinearMap.ext fun q => ?_
    induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [map_add, map_add, hp, hq]
    | hsg w n =>
      change f (H (sg w n)) = g (sg w n)
      rw [Hsg, map_smul]
      have := congrArg (fun φ : N →ₗ[R] B => φ n) hh₀
      change f (h₀ n) = g (sg 1 n) at this
      rw [this, ← map_smul, wd_smul_sg, mul_one]

end Projective

section Exactness

variable {N₁ N₂ N₃ : Type u} [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]

theorem finsupp_exact {φ : N₁ →+ N₂} {ψ : N₂ →+ N₃} (h : Function.Exact φ ψ) :
    Function.Exact (Finsupp.mapRange.addMonoidHom φ : (FreeMonoid X →₀ N₁) →+ (FreeMonoid X →₀ N₂))
      (Finsupp.mapRange.addMonoidHom ψ : (FreeMonoid X →₀ N₂) →+ (FreeMonoid X →₀ N₃)) := by
  classical
  intro q
  constructor
  · intro hq
    have hq' : ∀ w, ψ (q w) = 0 := fun w => by
      simpa using congrArg (fun f : FreeMonoid X →₀ N₃ => f w) hq
    let s : N₂ → N₁ := fun y => if y = 0 then 0 else if hy : ∃ x, φ x = y then hy.choose else 0
    have hs0 : s 0 = 0 := by simp [s]
    have hs : ∀ y, ψ y = 0 → φ (s y) = y := fun y hy => by
      by_cases h0 : y = 0
      · simp [s, h0]
      · have hy' : ∃ x, φ x = y := (h y).mp hy
        simp only [s, h0, hy', dite_true, ite_false]
        exact hy'.choose_spec
    refine ⟨Finsupp.mapRange s hs0 q, ?_⟩
    ext w
    simp [hs _ (hq' w)]
  · rintro ⟨p, rfl⟩
    ext w
    simpa using h.apply_apply_eq_zero (p w)

variable [Module R N₁] [Module R N₂] [Module R N₃]

theorem Qmap_eq (φ : N₁ →ₗ[R] N₂) :
    (⇑(Qmap (X := X) φ) : Q X N₁ → Q X N₂) =
      ⇑(Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom :
        (FreeMonoid X →₀ N₁) →+ (FreeMonoid X →₀ N₂)) := by
  funext q
  induction q using Q_induction with
  | h0 => rw [map_zero]; exact (map_zero _).symm
  | hadd p q hp hq => rw [map_add, hp, hq]; exact (map_add _ _ _).symm
  | hsg w n => rw [Qmap_sg]; exact (Finsupp.mapRange_single (hf := φ.map_zero)).symm

theorem Qmap_injective {φ : N₁ →ₗ[R] N₂} (h : Function.Injective φ) :
    Function.Injective (Qmap (X := X) φ) := by
  rw [Qmap_eq]; exact Finsupp.mapRange_injective _ φ.map_zero h

theorem Qmap_surjective {φ : N₁ →ₗ[R] N₂} (h : Function.Surjective φ) :
    Function.Surjective (Qmap (X := X) φ) := by
  rw [Qmap_eq]; exact Finsupp.mapRange_surjective _ φ.map_zero h

theorem Qmap_exact {φ : N₁ →ₗ[R] N₂} {ψ : N₂ →ₗ[R] N₃} (h : Function.Exact φ ψ) :
    Function.Exact (Qmap (X := X) φ) (Qmap (X := X) ψ) := by
  rw [Qmap_eq, Qmap_eq]; exact finsupp_exact (X := X) (φ := φ.toAddMonoidHom) (ψ := ψ.toAddMonoidHom) h

end Exactness

section Resolution

variable {M : Type u} [AddCommGroup M] [Module R M] [Module (FreeAlgebra R X) M]
  [IsScalarTower R (FreeAlgebra R X) M]

theorem r_smul_eq (r : R) (m : M) : r • m = algebraMap R (FreeAlgebra R X) r • m :=
  (_root_.algebraMap_smul (FreeAlgebra R X) r m).symm

omit [Module R M] [IsScalarTower R (FreeAlgebra R X) M] in
theorem smul_comm_algebraMap (t : FreeAlgebra R X) (r : R) (m : M) :
    t • (algebraMap R (FreeAlgebra R X) r • m) = algebraMap R (FreeAlgebra R X) r • (t • m) := by
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- Induction principle for `Q (X →₀ M)`. -/
theorem Q2_induction {P : Q X (X →₀ M) → Prop} (q : Q X (X →₀ M)) (h0 : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q))
    (hsg : ∀ w x m, P (sg w (Finsupp.single x m))) : P q := by
  induction q using Q_induction with
  | h0 => exact h0
  | hadd p q hp hq => exact hadd p q hp hq
  | hsg w v =>
    induction v using Finsupp.induction_linear with
    | zero => rw [sg_zero]; exact h0
    | add v v' hv hv' => rw [sg_add]; exact hadd _ _ hv hv'
    | single x m => exact hsg w x m

variable (R X M) in
/-- `d(w ⊗ (x, m)) = wx ⊗ m - w ⊗ xm`, additively. -/
noncomputable def dAdd : Q X (X →₀ M) →+ Q X M :=
  liftQ fun w => Finsupp.liftAddHom fun x =>
    sgHom (w * FreeMonoid.of x) - (sgHom w).comp (smulHom (FreeAlgebra.ι R x))

omit [Module R M] [IsScalarTower R (FreeAlgebra R X) M] in
theorem dAdd_sg (w : FreeMonoid X) (x : X) (m : M) :
    dAdd R X M (sg w (Finsupp.single x m)) =
      sg (w * FreeMonoid.of x) m - sg w (FreeAlgebra.ι R x • m) := by
  rw [dAdd, liftQ_sg, Finsupp.liftAddHom_apply_single]
  rfl

variable (R X M) in
/-- The `R⟨X⟩`-linear map `d : Q (X →₀ M) → Q M`. -/
noncomputable def d : Q X (X →₀ M) →ₗ[FreeAlgebra R X] Q X M :=
  mkT (R := R) (dAdd R X M)
    (fun r q => by
      induction q using Q2_induction with
      | h0 => simp
      | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
      | hsg w x m =>
        rw [algebraMap_smul, smul_sg, Finsupp.smul_single, dAdd_sg, dAdd_sg, smul_sub,
          algebraMap_smul, algebraMap_smul, smul_sg, smul_sg, r_smul_eq (X := X), r_smul_eq (X := X),
          smul_comm_algebraMap])
    (fun y q => by
      induction q using Q2_induction with
      | h0 => simp
      | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
      | hsg w x m =>
        rw [ι_smul_sg, dAdd_sg, dAdd_sg, smul_sub, ι_smul_sg, ι_smul_sg, mul_assoc])

theorem d_sg (w : FreeMonoid X) (x : X) (m : M) :
    d R X M (sg w (Finsupp.single x m)) =
      sg (w * FreeMonoid.of x) m - sg w (FreeAlgebra.ι R x • m) := dAdd_sg w x m

variable (R X M) in
/-- `ε(w ⊗ m) = wm`, additively. -/
noncomputable def εAdd : Q X M →+ M := liftQ fun w => smulHom (wd R w)

omit [Module R M] [IsScalarTower R (FreeAlgebra R X) M] in
theorem εAdd_sg (w : FreeMonoid X) (m : M) : εAdd R X M (sg w m) = wd R w • m := liftQ_sg _ _ _

variable (R X M) in
/-- The augmentation `ε : Q M → M`. -/
noncomputable def ε : Q X M →ₗ[FreeAlgebra R X] M :=
  mkT (R := R) (εAdd R X M)
    (fun r q => by
      induction q using Q_induction with
      | h0 => simp
      | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
      | hsg w m =>
        rw [algebraMap_smul, smul_sg, εAdd_sg, εAdd_sg, r_smul_eq (X := X), smul_comm_algebraMap])
    (fun y q => by
      induction q using Q_induction with
      | h0 => simp
      | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
      | hsg w m => rw [ι_smul_sg, εAdd_sg, εAdd_sg, map_mul, wd_of, mul_smul])

theorem ε_sg (w : FreeMonoid X) (m : M) : ε R X M (sg w m) = wd R w • m := εAdd_sg w m

theorem ε_surjective : Function.Surjective (ε R X M) := fun m => ⟨sg 1 m, by rw [ε_sg]; simp⟩

theorem ε_comp_d : (ε R X M).comp (d R X M) = 0 := by
  refine LinearMap.ext fun q => ?_
  induction q using Q2_induction with
  | h0 => simp
  | hadd p q hp hq => simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hp hq ⊢
                      rw [map_add, map_add, hp, hq, add_zero]
  | hsg w x m =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [d_sg, map_sub, ε_sg, ε_sg, map_mul, wd_of, mul_smul, sub_self]

/-- `u·L ⊗ m ≡ u ⊗ L·m` modulo the image of `d`. -/
theorem sg_sub_mem_range (L : List X) : ∀ (u : FreeMonoid X) (m : M),
    sg (u * FreeMonoid.ofList L) m - sg u (wd R (FreeMonoid.ofList L) • m) ∈
      LinearMap.range (d R X M) := by
  induction L with
  | nil => intro u m; simp [FreeMonoid.ofList_nil]
  | cons a L ih =>
    intro u m
    have key : sg (u * FreeMonoid.ofList (a :: L)) m - sg u (wd R (FreeMonoid.ofList (a :: L)) • m)
        = (sg (u * FreeMonoid.of a * FreeMonoid.ofList L) m -
            sg (u * FreeMonoid.of a) (wd R (FreeMonoid.ofList L) • m)) +
          d R X M (sg u (Finsupp.single a (wd R (FreeMonoid.ofList L) • m))) := by
      rw [d_sg, FreeMonoid.ofList_cons, map_mul, wd_of, mul_smul, mul_assoc]
      abel
    rw [key]
    exact add_mem (ih _ _) ⟨_, rfl⟩

theorem sub_sg_ε_mem_range (q : Q X M) : q - sg 1 (ε R X M q) ∈ LinearMap.range (d R X M) := by
  induction q using Q_induction with
  | h0 => simp [sg_zero]
  | hadd p q hp hq =>
    have : p + q - sg 1 (ε R X M (p + q)) = (p - sg 1 (ε R X M p)) + (q - sg 1 (ε R X M q)) := by
      rw [map_add, sg_add]; abel
    rw [this]; exact add_mem hp hq
  | hsg w m =>
    have := sg_sub_mem_range (R := R) (M := M) (FreeMonoid.toList w) 1 m
    rwa [FreeMonoid.ofList_toList, one_mul, ← ε_sg] at this

theorem exact_d_ε : Function.Exact (d R X M) (ε R X M) := by
  intro q
  constructor
  · intro hq
    have := sub_sg_ε_mem_range (R := R) q
    rwa [hq, sg_zero, sub_zero] at this
  · rintro ⟨p, rfl⟩
    exact LinearMap.congr_fun (ε_comp_d (R := R) (X := X) (M := M)) p

variable (R X M) in
/-- The contracting homotopy: `s(a₁⋯a_k ⊗ m) = ∑ⱼ a₁⋯a_{j-1} ⊗ (aⱼ, a_{j+1}⋯a_k m)`. -/
noncomputable def sv : List X → (M →+ Q X (X →₀ M))
  | [] => 0
  | a :: L => (sgHom 1).comp ((Finsupp.singleAddHom a).comp
      (smulHom (wd R (FreeMonoid.ofList L)))) + (smulHom (FreeAlgebra.ι R a)).comp (sv L)

omit [IsScalarTower R (FreeAlgebra R X) M] in
theorem sv_append (x : X) (L : List X) (m : M) :
    sv R X M (L ++ [x]) m =
      sg (FreeMonoid.ofList L) (Finsupp.single x m) + sv R X M L (FreeAlgebra.ι R x • m) := by
  induction L generalizing m with
  | nil =>
    simp [sv, FreeMonoid.ofList_nil]
  | cons a L ih =>
    simp only [sv, List.cons_append, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      sgHom_apply, Finsupp.singleAddHom_apply, smulHom_apply]
    rw [ih, smul_add, ι_smul_sg, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton, map_mul,
      wd_of, mul_smul, FreeMonoid.ofList_cons]
    abel

variable (R X M) in
/-- The additive left inverse of `d`. -/
noncomputable def sAdd : Q X M →+ Q X (X →₀ M) := liftQ fun w => sv R X M (FreeMonoid.toList w)

theorem sAdd_d (q : Q X (X →₀ M)) : sAdd R X M (d R X M q) = q := by
  induction q using Q2_induction with
  | h0 => simp
  | hadd p q hp hq => rw [map_add, map_add, hp, hq]
  | hsg w x m =>
    rw [d_sg, map_sub, sAdd, liftQ_sg, liftQ_sg, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      sv_append, FreeMonoid.ofList_toList, add_sub_cancel_right]

theorem d_injective : Function.Injective (d R X M) :=
  Function.LeftInverse.injective (g := sAdd R X M) sAdd_d

end Resolution

section Dimension

open ShortComplex

/-- **`pd_{R⟨X⟩} (Q N) ≤ pd_R N`.** -/
theorem hasProjectiveDimensionLT_Q : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N],
    HasProjectiveDimensionLT (ModuleCat.of R N) (n + 1) →
      HasProjectiveDimensionLT (ModuleCat.of (FreeAlgebra R X) (Q X N)) (n + 1)
  | 0, N, _, _, h => by
    have h1 : CategoryTheory.Projective (ModuleCat.of R N) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective R N := (IsProjective.iff_projective (R := R) N).mpr h1
    have := projective_Q (R := R) (X := X) (N := N)
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := FreeAlgebra R X) (Q X N)).mp this)
  | n + 1, N, _, _, h => by
    let p : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R id
    have hp : Function.Surjective p := fun y => ⟨Finsupp.single y 1, by simp [p]⟩
    have hS := LinearMap.shortExact_shortComplexKer hp
    have hF : HasProjectiveDimensionLT (ModuleCat.of R (N →₀ R)) (n + 1) := by
      have : CategoryTheory.Projective (ModuleCat.of R (N →₀ R)) :=
        (IsProjective.iff_projective (R := R) (N →₀ R)).mp inferInstance
      have := projective_iff_hasProjectiveDimensionLT_one.mp this
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker p)) (n + 1) :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) hF h
    have ihK := hasProjectiveDimensionLT_Q n (LinearMap.ker p) hK
    have hQF : HasProjectiveDimensionLT (ModuleCat.of (FreeAlgebra R X) (Q X (N →₀ R))) (n + 2) := by
      have := projective_Q (R := R) (X := X) (N := N →₀ R)
      have := projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective (R := FreeAlgebra R X) (Q X (N →₀ R))).mp this)
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
    have h0 : (Qmap (X := X) p).comp
        (Qmap (N := LinearMap.ker p) (X := X) (LinearMap.ker p).subtype) = 0 := by
      refine LinearMap.ext fun q => ?_
      induction q using Q_induction with
      | h0 => simp
      | hadd a b ha hb =>
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ha hb ⊢
        rw [map_add, map_add, ha, hb, add_zero]
      | hsg w k =>
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        rw [Qmap_sg, Qmap_sg, Submodule.subtype_apply, LinearMap.mem_ker.mp k.property, sg_zero]
    have hS' := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero _ _ h0)
      (Qmap_exact (LinearMap.exact_subtype_ker_map p))
      (Qmap_injective (N₁ := LinearMap.ker p) (LinearMap.ker p).injective_subtype)
      (Qmap_surjective hp)
    exact hS'.hasProjectiveDimensionLT_X₃ (n + 1) ihK hQF

/-- **`gl.dim R ≤ n ⟹ gl.dim R⟨X⟩ ≤ n + 1`.** -/
theorem globalDimension_le (n : ℕ) (h : globalDimension.{u} R ≤ n) :
    globalDimension.{u} (FreeAlgebra R X) ≤ (n + 1 : ℕ) := by
  rw [globalDimension_le_iff] at h ⊢
  intro M
  let _ : Module R M := Module.compHom M (algebraMap R (FreeAlgebra R X))
  have : IsScalarTower R (FreeAlgebra R X) M :=
    ⟨fun r t m => by
      change (r • t) • m = algebraMap R (FreeAlgebra R X) r • (t • m)
      rw [Algebra.smul_def, mul_smul]⟩
  have h1 : HasProjectiveDimensionLT
      (ModuleCat.of (FreeAlgebra R X) (Q X (X →₀ M))) (n + 1) :=
    hasProjectiveDimensionLT_Q n (X →₀ M) (h (ModuleCat.of R (X →₀ M)))
  have h2 : HasProjectiveDimensionLT (ModuleCat.of (FreeAlgebra R X) (Q X M)) (n + 2) := by
    have := hasProjectiveDimensionLT_Q (X := X) n M (h (ModuleCat.of R M))
    exact hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega)
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (d R X M) (ε R X M) ε_comp_d) exact_d_ε d_injective
    ε_surjective
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2

end Dimension

end FreeAlgebraGlobalDim

end DartLean
