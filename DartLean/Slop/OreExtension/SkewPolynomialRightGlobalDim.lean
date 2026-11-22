module

public import DartLean.Slop.OreExtension.SkewPolynomialKrullDimTwo
public import MathlibPRs.PR29558.RingTheory.GlobalDimension
public import DartLean.Slop.Rings.R_73.SkewPolynomialNotSemihereditary

@[expose] public section

/-!
# Right global dimension of a skew polynomial ring: `r.gl.dim A[Y; α] ≤ gl.dim A + 1`

Let `A` be a commutative ring with an endomorphism `α` (no injectivity needed) and
`T = A[Y; α]` (`Y·c = α(c)·Y`).  Right `T`-modules are left `Tᵐᵒᵖ`-modules.  A right `T`-module
`M` is an `A`-module through `c ↦ C c` (`Res M`), and also through `c ↦ C (α c)` (`Tw M`).

For an `A`-module `N` let `Q N = ℕ →₀ N` (`= N ⊗_A T`, since `T = ⊕ᵢ A·Yⁱ` is free as a left
`A`-module), a right `T`-module by `(n ⊗ Yⁱ)·(c Yʲ) = αⁱ(c) n ⊗ Yⁱ⁺ʲ`.

* `projective_Q` : `Q N` is projective when `N` is (`Hom_T(Q N, B) = Hom_A(N, B)`).
* `Q` is exact, so `pd_T (Q N) ≤ pd_A N` (`hasProjectiveDimensionLT_Q`).
* For every right `T`-module `M` there is a short exact sequence
  `0 → Q (Tw M) →ᵈ Q (Res M) →ᵉ M → 0`, `d(m ⊗ Yⁱ) = m ⊗ Yⁱ⁺¹ − mY ⊗ Yⁱ`, `ε(m ⊗ Yⁱ) = mYⁱ`
  (the standard sequence `0 → M^α ⊗_A T → M ⊗_A T → M → 0` for an Ore extension; `d` has the
  additive left inverse `s(m ⊗ Yᵏ) = ∑_{j<k} mYᵏ⁻¹⁻ʲ ⊗ Yʲ`).
* `globalDimension_op_le` : `gl.dim A ≤ n ⟹ gl.dim Tᵐᵒᵖ ≤ n + 1`.

This is the skew analogue of `FreeAlgebraGlobalDim`; cf. McConnell–Robson, *Noncommutative
Noetherian Rings*, 7.5.3 and 7.5.6.
-/

universe u

open CategoryTheory MulOpposite

namespace DartLean

namespace SkewRightGlobalDim

variable {A : Type u} [CommRing A] [MulSemiringAction (Multiplicative ℕ) A]

local notation "α" => (SkewPolynomial.φ : A →+* A)

/-- `αⁱ`. -/
abbrev αi (i : ℕ) (c : A) : A := (⇑(SkewPolynomial.φ : A →+* A))^[i] c

/-- Scalar multiplication as an additive map. -/
def smulHom {S B : Type*} [Ring S] [AddCommGroup B] [Module S B] (t : S) : B →+ B :=
  AddMonoidHom.mk' (t • ·) (smul_add t)

@[simp] theorem smulHom_apply {S B : Type*} [Ring S] [AddCommGroup B] [Module S B] (t : S)
    (b : B) : smulHom t b = t • b := rfl

section Q

/-- `Q N = N ⊗_A A[Y; α]`, realized as `ℕ →₀ N`. -/
def Q (N : Type u) [AddCommGroup N] : Type u := ℕ →₀ N

variable {N : Type u} [AddCommGroup N] [Module A N]

noncomputable instance (N : Type u) [AddCommGroup N] : AddCommGroup (Q N) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ N))

/-- The element `n ⊗ Yⁱ`. -/
noncomputable def sg (i : ℕ) (n : N) : Q N := Finsupp.single i n

theorem sg_add (i : ℕ) (n n' : N) : sg i (n + n') = sg i n + sg i n' :=
  Finsupp.single_add _ _ _

theorem sg_sub (i : ℕ) (n n' : N) : sg i (n - n') = sg i n - sg i n' :=
  Finsupp.single_sub _ _ _

theorem sg_zero (i : ℕ) : sg i (0 : N) = 0 := Finsupp.single_zero _

/-- Induction principle for `Q N`. -/
theorem Q_induction {P : Q N → Prop} (q : Q N) (h0 : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q)) (hsg : ∀ i n, P (sg i n)) : P q :=
  Finsupp.induction_linear (motive := P) q h0 hadd hsg

/-- An additive map out of `Q N` is determined by its values on the `sg i n`. -/
noncomputable def liftQ {B : Type*} [AddCommGroup B] (F : ℕ → N →+ B) : Q N →+ B :=
  Finsupp.liftAddHom F

theorem liftQ_sg {B : Type*} [AddCommGroup B] (F : ℕ → N →+ B) (i : ℕ) (n : N) :
    liftQ F (sg i n) = F i n :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- `- ⊗ Yⁱ` as an additive map. -/
noncomputable def sgHom (i : ℕ) : N →+ Q N := Finsupp.singleAddHom i

@[simp] theorem sgHom_apply (i : ℕ) (n : N) : sgHom i n = sg i n := rfl

theorem addHom_ext {B : Type*} [AddCommGroup B] {F G : Q N →+ B}
    (h : ∀ i n, F (sg i n) = G (sg i n)) : F = G :=
  Finsupp.addHom_ext h

theorem αi_mul (i : ℕ) (c c' : A) : αi i (c * c') = αi i c * αi i c' := iterate_map_mul _ _ _ _
theorem αi_add (i : ℕ) (c c' : A) : αi i (c + c') = αi i c + αi i c' := iterate_map_add _ _ _ _
theorem αi_one (i : ℕ) : αi i (1 : A) = 1 := iterate_map_one _ _
theorem αi_zero (i : ℕ) : αi i (0 : A) = 0 := iterate_map_zero _ _
theorem αi_zero_left (c : A) : αi 0 c = c := rfl
theorem αi_succ (i : ℕ) (c : A) : αi (i + 1) c = α (αi i c) := Function.iterate_succ_apply' _ _ _
theorem αi_αi (i j : ℕ) (c : A) : αi i (αi j c) = αi (i + j) c :=
  (Function.iterate_add_apply _ _ _ _).symm
theorem smul_eq_αi (y : Multiplicative ℕ) (c : A) : y • c = αi y.toAdd c :=
  (SkewPolynomial.φ_iterate_apply _ _).symm

/-- `sc c`: multiply the `i`-th coefficient by `αⁱ(c)`. -/
noncomputable def sc (c : A) : AddMonoid.End (Q N) :=
  liftQ fun i => (sgHom i).comp (smulHom (αi i c))

theorem sc_sg (c : A) (i : ℕ) (n : N) : sc c (sg i n) = sg i (αi i c • n) :=
  liftQ_sg _ _ _

/-- `sh j`: shift the index by `j`. -/
noncomputable def sh (j : ℕ) : AddMonoid.End (Q N) := liftQ fun i => sgHom (i + j)

theorem sh_sg (j i : ℕ) (n : N) : sh j (sg i n) = sg (i + j) n := liftQ_sg _ _ _

theorem endExt {F G : AddMonoid.End (Q N)} (h : ∀ i n, F (sg i n) = G (sg i n)) : F = G :=
  Finsupp.addHom_ext h

variable (N) in
/-- The scalars, acting on `Q N`. -/
noncomputable def fQ : A →+* (AddMonoid.End (Q N))ᵐᵒᵖ where
  toFun c := op (sc c)
  map_one' := by
    refine congrArg op (endExt fun i n => ?_)
    change sc 1 (sg i n) = sg i n
    rw [sc_sg, αi_one, one_smul]
  map_mul' c c' := by
    rw [← MulOpposite.op_mul]
    refine congrArg op (endExt fun i n => ?_)
    change sc (c * c') (sg i n) = sc c' (sc c (sg i n))
    rw [sc_sg, sc_sg, sc_sg, αi_mul, mul_comm, mul_smul]
  map_zero' := by
    refine congrArg op (endExt fun i n => ?_)
    change sc 0 (sg i n) = 0
    rw [sc_sg, αi_zero, zero_smul, sg_zero]
  map_add' c c' := by
    rw [← MulOpposite.op_add]
    refine congrArg op (endExt fun i n => ?_)
    change sc (c + c') (sg i n) = sc c (sg i n) + sc c' (sg i n)
    rw [sc_sg, sc_sg, sc_sg, αi_add, add_smul, sg_add]

variable (N) in
/-- The powers of `Y`, acting on `Q N`. -/
noncomputable def gQ : Multiplicative ℕ →* (AddMonoid.End (Q N))ᵐᵒᵖ where
  toFun j := op (sh j.toAdd)
  map_one' := by
    refine congrArg op (endExt fun i n => ?_)
    change sh (1 : Multiplicative ℕ).toAdd (sg i n) = sg i n
    rw [toAdd_one, sh_sg, add_zero]
  map_mul' a b := by
    rw [← MulOpposite.op_mul]
    refine congrArg op (endExt fun i n => ?_)
    change sh (a * b).toAdd (sg i n) = sh b.toAdd (sh a.toAdd (sg i n))
    rw [sh_sg, sh_sg, sh_sg, toAdd_mul, add_assoc]

theorem fQ_gQ_comm (x : A) (y : Multiplicative ℕ) :
    fQ N (y • x) * gQ N y = gQ N y * fQ N x := by
  change op (sc (y • x)) * op (sh y.toAdd) = op (sh y.toAdd) * op (sc x)
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
  refine congrArg op (endExt fun i n => ?_)
  change sh y.toAdd (sc (y • x) (sg i n)) = sc x (sh y.toAdd (sg i n))
  rw [sc_sg, sh_sg, sh_sg, sc_sg, smul_eq_αi, αi_αi]

variable (N) in
/-- The anti-homomorphism `T → End(Q N)`. -/
noncomputable def ρQ : SkewPolynomial A →+* (AddMonoid.End (Q N))ᵐᵒᵖ :=
  SkewMonoidAlgebra.liftNCRingHom (fQ N) (gQ N) fun {x y} => fQ_gQ_comm x y

variable (N) in
/-- The action of `Tᵐᵒᵖ` on `Q N`. -/
noncomputable def actQ : (SkewPolynomial A)ᵐᵒᵖ →+* AddMonoid.End (Q N) :=
  (RingEquiv.opOp (AddMonoid.End (Q N))).symm.toRingHom.comp (RingHom.op (ρQ N))

noncomputable instance : Module (SkewPolynomial A)ᵐᵒᵖ (Q N) :=
  Module.compHom (Q N) (actQ N)

theorem ρQ_monomial (j : ℕ) (c : A) :
    ρQ N (SkewPolynomial.monomial j c) =
      op (sh j * sc c) := by
  change SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single (Multiplicative.ofAdd j) c) = _
  rw [SkewMonoidAlgebra.liftNC_single, MulOpposite.op_mul]
  rfl

/-- **The action on generators**: `(n ⊗ Yⁱ)·(c Yʲ) = αⁱ(c) n ⊗ Yⁱ⁺ʲ`. -/
theorem monomial_smul_sg (j : ℕ) (c : A) (i : ℕ) (n : N) :
    op (SkewPolynomial.monomial j c) • sg i n = sg (i + j) (αi i c • n) := by
  change unop (ρQ N (SkewPolynomial.monomial j c)) (sg i n) = _
  rw [ρQ_monomial]
  change sh j (sc c (sg i n)) = _
  rw [sc_sg, sh_sg]

end Q

section mkT

variable {B C : Type*} [AddCommGroup B] [Module (SkewPolynomial A)ᵐᵒᵖ B] [AddCommGroup C]
  [Module (SkewPolynomial A)ᵐᵒᵖ C]

/-- An additive map commuting with every monomial is `Tᵐᵒᵖ`-linear. -/
noncomputable def mkT (F : B →+ C)
    (h : ∀ (j : ℕ) (c : A) (b : B), F (op (SkewPolynomial.monomial j c) • b) =
      op (SkewPolynomial.monomial j c) • F b) : B →ₗ[(SkewPolynomial A)ᵐᵒᵖ] C where
  toFun := F
  map_add' := F.map_add
  map_smul' t b := by
    induction t using MulOpposite.rec' with
    | _ t =>
      rw [RingHom.id_apply, SkewKrullTwo.eq_sum_monomial t, Finset.op_sum, Finset.sum_smul,
        map_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => h j _ b

@[simp] theorem mkT_apply (F : B →+ C) (h) (b : B) : mkT (A := A) F h b = F b := rfl

end mkT

section Res

variable (A) in
/-- `c ↦ C c`, as a ring map `A → Tᵐᵒᵖ` (`A` is commutative). -/
noncomputable def ιA : A →+* (SkewPolynomial A)ᵐᵒᵖ where
  toFun c := op (SkewPolynomial.C c)
  map_one' := by rw [SkewPolynomial.C_1, MulOpposite.op_one]
  map_mul' c c' := by
    rw [← MulOpposite.op_mul, mul_comm c c', SkewPolynomial.C_mul]
  map_zero' := by rw [SkewPolynomial.C_0, MulOpposite.op_zero]
  map_add' c c' := by rw [SkewPolynomial.C_add, MulOpposite.op_add]

/-- A right `T`-module, as an `A`-module through `c ↦ C c`. -/
def Res (M : Type u) : Type u := M

/-- A right `T`-module, as an `A`-module through `c ↦ C (α c)`. -/
def Tw (M : Type u) : Type u := M

variable {M : Type u} [AddCommGroup M] [Module (SkewPolynomial A)ᵐᵒᵖ M]

instance : AddCommGroup (Res M) := ‹AddCommGroup M›
instance : AddCommGroup (Tw M) := ‹AddCommGroup M›

noncomputable instance : Module A (Res M) := Module.compHom M (ιA A)
noncomputable instance : Module A (Tw M) := Module.compHom M ((ιA A).comp α)

/-- `Res M → M`. -/
def toM (m : Res M) : M := m

/-- `Tw M → M`. -/
def twToM (m : Tw M) : M := m

theorem res_smul (c : A) (m : Res M) :
    toM (c • m) = op (SkewPolynomial.C c) • toM m := by
  rfl

theorem tw_smul (c : A) (m : Tw M) :
    twToM (c • m) = op (SkewPolynomial.C (α c)) • twToM m := by
  rfl

end Res

section Projective

variable {N : Type u} [AddCommGroup N] [Module A N]

theorem C_smul_sg (c : A) (n : N) :
    op (SkewPolynomial.C c) • sg 0 n = sg 0 (c • n) := by
  rw [← SkewPolynomial.monomial_zero_left, monomial_smul_sg]
  rfl

theorem X_pow_smul_sg (i : ℕ) (n : N) :
    op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • sg 0 n = sg i n := by
  rw [← SkewPolynomial.monomial_one_right_eq_X_pow, monomial_smul_sg, zero_add,
    αi_zero_left, one_smul]

/-- **`Q N` is projective over `Tᵐᵒᵖ` when `N` is projective over `A`.** -/
theorem projective_Q [Module.Projective A N] :
    Module.Projective (SkewPolynomial A)ᵐᵒᵖ (Q N) := by
  refine Module.Projective.of_lifting_property (fun {P B} _ _ _ _ f g hf => ?_)
  let _ : Module A P := Module.compHom P (ιA A)
  let _ : Module A B := Module.compHom B (ιA A)
  let fA : P →ₗ[A] B :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun c a => f.map_smul _ a }
  let g₀ : N →ₗ[A] B :=
    { toFun := fun n => g (sg 0 n)
      map_add' := fun n n' => by rw [sg_add, map_add]
      map_smul' := fun c n => by
        rw [← C_smul_sg, map_smul]
        rfl }
  obtain ⟨h₀, hh₀⟩ := Module.projective_lifting_property fA g₀ hf
  let H : Q N →+ P := liftQ fun i =>
    (smulHom (op ((SkewPolynomial.X : SkewPolynomial A) ^ i))).comp h₀.toAddMonoidHom
  have Hsg : ∀ i n, H (sg i n) = op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • h₀ n :=
    fun i n => liftQ_sg _ _ _
  refine ⟨mkT H fun j c q => ?_, ?_⟩
  · induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
    | hsg i n =>
      rw [monomial_smul_sg, Hsg, Hsg, h₀.map_smul]
      change op (SkewPolynomial.X ^ (i + j)) • op (SkewPolynomial.C (αi i c)) • h₀ n =
        op (SkewPolynomial.monomial j c) • op (SkewPolynomial.X ^ i) • h₀ n
      rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        SkewKrullTwo.C_mul_X_pow, SkewPolynomial.X_pow_mul_monomial, add_comm j i]
  · refine LinearMap.ext fun q => ?_
    induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [map_add, map_add, hp, hq]
    | hsg i n =>
      change f (H (sg i n)) = g (sg i n)
      rw [Hsg, map_smul]
      have := congrArg (fun φ : N →ₗ[A] B => φ n) hh₀
      change f (h₀ n) = g (sg 0 n) at this
      rw [this, ← map_smul, X_pow_smul_sg]

end Projective

section Exactness

variable {N₁ N₂ N₃ : Type u} [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]

theorem finsupp_exact {φ : N₁ →+ N₂} {ψ : N₂ →+ N₃} (h : Function.Exact φ ψ) :
    Function.Exact (Finsupp.mapRange.addMonoidHom φ : (ℕ →₀ N₁) →+ (ℕ →₀ N₂))
      (Finsupp.mapRange.addMonoidHom ψ : (ℕ →₀ N₂) →+ (ℕ →₀ N₃)) := by
  classical
  intro q
  constructor
  · intro hq
    have hq' : ∀ w, ψ (q w) = 0 := fun w => by
      simpa using congrArg (fun f : ℕ →₀ N₃ => f w) hq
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

variable [Module A N₁] [Module A N₂] [Module A N₃]

/-- `Q` on morphisms, additively. -/
noncomputable def QmapAdd (φ : N₁ →ₗ[A] N₂) : Q N₁ →+ Q N₂ :=
  liftQ fun i => (sgHom i).comp φ.toAddMonoidHom

omit [MulSemiringAction (Multiplicative ℕ) A] in
theorem QmapAdd_sg (φ : N₁ →ₗ[A] N₂) (i : ℕ) (n : N₁) : QmapAdd φ (sg i n) = sg i (φ n) :=
  liftQ_sg _ _ _

/-- `Q` on morphisms. -/
noncomputable def Qmap (φ : N₁ →ₗ[A] N₂) : Q N₁ →ₗ[(SkewPolynomial A)ᵐᵒᵖ] Q N₂ :=
  mkT (QmapAdd φ) fun j c q => by
    induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
    | hsg i n => rw [monomial_smul_sg, QmapAdd_sg, QmapAdd_sg, monomial_smul_sg, φ.map_smul]

theorem Qmap_sg (φ : N₁ →ₗ[A] N₂) (i : ℕ) (n : N₁) : Qmap φ (sg i n) = sg i (φ n) :=
  QmapAdd_sg _ _ _

theorem Qmap_eq (φ : N₁ →ₗ[A] N₂) :
    (⇑(Qmap φ) : Q N₁ → Q N₂) =
      ⇑(Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom : (ℕ →₀ N₁) →+ (ℕ →₀ N₂)) := by
  funext q
  induction q using Q_induction with
  | h0 => rw [map_zero]; exact (map_zero _).symm
  | hadd p q hp hq => rw [map_add, hp, hq]; exact (map_add _ _ _).symm
  | hsg w n => rw [Qmap_sg]; exact (Finsupp.mapRange_single (hf := φ.map_zero)).symm

theorem Qmap_injective {φ : N₁ →ₗ[A] N₂} (h : Function.Injective φ) :
    Function.Injective (Qmap φ) := by
  rw [Qmap_eq]; exact Finsupp.mapRange_injective _ φ.map_zero h

theorem Qmap_surjective {φ : N₁ →ₗ[A] N₂} (h : Function.Surjective φ) :
    Function.Surjective (Qmap φ) := by
  rw [Qmap_eq]; exact Finsupp.mapRange_surjective _ φ.map_zero h

theorem Qmap_exact {φ : N₁ →ₗ[A] N₂} {ψ : N₂ →ₗ[A] N₃} (h : Function.Exact φ ψ) :
    Function.Exact (Qmap φ) (Qmap ψ) := by
  rw [Qmap_eq, Qmap_eq]; exact finsupp_exact (φ := φ.toAddMonoidHom) (ψ := ψ.toAddMonoidHom) h

end Exactness

section Resolution

variable {M : Type u} [AddCommGroup M] [Module (SkewPolynomial A)ᵐᵒᵖ M]

/-- `M → Res M`. -/
def ofM (m : M) : Res M := m

/-- `Tw M → Res M`. -/
def twToRes (m : Tw M) : Res M := m

/-- `M → Tw M`. -/
def toTw (m : M) : Tw M := m

theorem op_X_C (a : A) (x : M) :
    op (SkewPolynomial.X : SkewPolynomial A) • op (SkewPolynomial.C (α a)) • x
      = op (SkewPolynomial.C a) • op (SkewPolynomial.X : SkewPolynomial A) • x := by
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, DartLean.R_73.X_mul_C]

theorem op_X_pow_X (i : ℕ) (x : M) :
    op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • op (SkewPolynomial.X : SkewPolynomial A) • x
      = op ((SkewPolynomial.X : SkewPolynomial A) ^ (i + 1)) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, pow_succ']

variable (A M) in
/-- `ε(m ⊗ Yⁱ) = mYⁱ`, additively. -/
noncomputable def εAdd : Q (Res M) →+ M :=
  liftQ fun i => AddMonoidHom.mk'
    (fun m : Res M => op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • toM m)
    fun a b => smul_add _ (toM a) (toM b)

theorem εAdd_sg (i : ℕ) (m : Res M) :
    εAdd A M (sg i m) = op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • toM m :=
  liftQ_sg _ _ _

theorem key_comm {P : Type*} [AddCommGroup P] [Module (SkewPolynomial A)ᵐᵒᵖ P] (i j : ℕ) (c : A)
    (x : P) :
    op ((SkewPolynomial.X : SkewPolynomial A) ^ (i + j)) • op (SkewPolynomial.C (αi i c)) • x
      = op (SkewPolynomial.monomial j c) • op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • x := by
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    SkewKrullTwo.C_mul_X_pow, SkewPolynomial.X_pow_mul_monomial, add_comm j i]

variable (A M) in
/-- The augmentation `ε : Q (Res M) → M`. -/
noncomputable def ε : Q (Res M) →ₗ[(SkewPolynomial A)ᵐᵒᵖ] M :=
  mkT (εAdd A M) fun j c q => by
    induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
    | hsg i m =>
      rw [monomial_smul_sg, εAdd_sg, εAdd_sg, res_smul]
      exact key_comm i j c (toM m)

theorem ε_sg (i : ℕ) (m : Res M) :
    ε A M (sg i m) = op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • toM m := εAdd_sg i m

theorem ε_surjective : Function.Surjective (ε A M) := fun m =>
  ⟨sg 0 (ofM m), by rw [ε_sg, pow_zero, MulOpposite.op_one, one_smul]; rfl⟩

variable (A M) in
/-- `d(m ⊗ Yⁱ) = m ⊗ Yⁱ⁺¹ − mY ⊗ Yⁱ`, additively. -/
noncomputable def dAdd : Q (Tw M) →+ Q (Res M) :=
  liftQ fun i => AddMonoidHom.mk'
    (fun m : Tw M => sg (i + 1) (twToRes m) -
      sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • twToM m)))
    fun a b => by
      change sg (i + 1) (twToRes a + twToRes b) -
          sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • (twToM a + twToM b))) = _
      rw [smul_add]
      change sg (i + 1) (twToRes a + twToRes b) -
          sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • twToM a) +
            ofM (op (SkewPolynomial.X : SkewPolynomial A) • twToM b)) = _
      rw [sg_add, sg_add]
      abel

theorem dAdd_sg (i : ℕ) (m : Tw M) :
    dAdd A M (sg i m) = sg (i + 1) (twToRes m) -
      sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • twToM m)) :=
  liftQ_sg _ _ _

variable (A M) in
/-- The `Tᵐᵒᵖ`-linear map `d : Q (Tw M) → Q (Res M)`. -/
noncomputable def d : Q (Tw M) →ₗ[(SkewPolynomial A)ᵐᵒᵖ] Q (Res M) :=
  mkT (dAdd A M) fun j c q => by
    induction q using Q_induction with
    | h0 => simp
    | hadd p q hp hq => rw [smul_add, map_add, map_add, hp, hq, smul_add]
    | hsg i m =>
      rw [monomial_smul_sg, dAdd_sg, dAdd_sg, smul_sub, monomial_smul_sg, monomial_smul_sg,
        show i + j + 1 = i + 1 + j by omega]
      congr 2
      · change op (SkewPolynomial.C (α (αi i c))) • twToM m =
          op (SkewPolynomial.C (αi (i + 1) c)) • twToM m
        rw [αi_succ]
      · change op (SkewPolynomial.X : SkewPolynomial A) •
            op (SkewPolynomial.C (α (αi i c))) • twToM m =
          op (SkewPolynomial.C (αi i c)) • op (SkewPolynomial.X : SkewPolynomial A) • twToM m
        exact op_X_C _ _

theorem d_sg (i : ℕ) (m : Tw M) :
    d A M (sg i m) = sg (i + 1) (twToRes m) -
      sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • twToM m)) := dAdd_sg i m

theorem ε_comp_d : (ε A M).comp (d A M) = 0 := by
  refine LinearMap.ext fun q => ?_
  induction q using Q_induction with
  | h0 => simp
  | hadd p q hp hq =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hp hq ⊢
    rw [map_add, map_add, hp, hq, add_zero]
  | hsg i m =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [d_sg, map_sub, ε_sg, ε_sg]
    change op ((SkewPolynomial.X : SkewPolynomial A) ^ (i + 1)) • twToM m -
      op ((SkewPolynomial.X : SkewPolynomial A) ^ i) •
        op (SkewPolynomial.X : SkewPolynomial A) • twToM m = 0
    rw [op_X_pow_X, sub_self]

theorem sg_sub_mem_range : ∀ (i : ℕ) (m : M),
    sg i (ofM m) - sg 0 (ofM (op ((SkewPolynomial.X : SkewPolynomial A) ^ i) • m)) ∈
      LinearMap.range (d A M)
  | 0, m => by simp [ofM]
  | i + 1, m => by
    have key : sg (i + 1) (ofM m) - sg 0 (ofM (op ((SkewPolynomial.X : SkewPolynomial A) ^ (i + 1)) • m))
        = d A M (sg i (toTw m)) + (sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • m)) -
          sg 0 (ofM (op ((SkewPolynomial.X : SkewPolynomial A) ^ i) •
            op (SkewPolynomial.X : SkewPolynomial A) • m))) := by
      rw [d_sg, op_X_pow_X]
      change _ = sg (i + 1) (ofM m) - sg i (ofM (op (SkewPolynomial.X : SkewPolynomial A) • m)) + _
      abel
    rw [key]
    exact add_mem ⟨_, rfl⟩ (sg_sub_mem_range i _)

theorem sub_sg_ε_mem_range (q : Q (Res M)) :
    q - sg 0 (ofM (ε A M q)) ∈ LinearMap.range (d A M) := by
  induction q using Q_induction with
  | h0 =>
    rw [map_zero]
    change 0 - sg 0 (0 : Res M) ∈ _
    rw [sg_zero, sub_zero]
    exact zero_mem _
  | hadd p q hp hq =>
    have : p + q - sg 0 (ofM (ε A M (p + q))) =
        (p - sg 0 (ofM (ε A M p))) + (q - sg 0 (ofM (ε A M q))) := by
      rw [map_add]
      change _ - sg 0 (ofM (ε A M p) + ofM (ε A M q)) = _
      rw [sg_add]; abel
    rw [this]; exact add_mem hp hq
  | hsg i m =>
    rw [ε_sg]
    exact sg_sub_mem_range (A := A) i (toM m)

theorem exact_d_ε : Function.Exact (d A M) (ε A M) := by
  intro q
  constructor
  · intro hq
    have := sub_sg_ε_mem_range (A := A) q
    rwa [hq, show ofM (0 : M) = 0 from rfl, sg_zero, sub_zero] at this
  · rintro ⟨p, rfl⟩
    exact LinearMap.congr_fun (ε_comp_d (A := A) (M := M)) p

variable (A M) in
/-- `s(m ⊗ Yᵏ) = ∑_{j<k} mYᵏ⁻¹⁻ʲ ⊗ Yʲ`, additively. -/
noncomputable def sv (k : ℕ) : Res M →+ Q (Tw M) :=
  ∑ j ∈ Finset.range k, AddMonoidHom.mk'
    (fun m : Res M => sg j
      (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (k - 1 - j)) • toM m)))
    fun a b => by
      change sg j (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (k - 1 - j)) •
        (toM a + toM b))) = _
      rw [smul_add]
      exact sg_add (N := Tw M) _ _ _

theorem sv_apply (k : ℕ) (m : Res M) :
    sv A M k m = ∑ j ∈ Finset.range k,
      sg j (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (k - 1 - j)) • toM m)) := by
  rw [sv, AddMonoidHom.finsetSum_apply]
  rfl

variable (A M) in
/-- The additive left inverse of `d`. -/
noncomputable def sAdd : Q (Res M) →+ Q (Tw M) := liftQ fun k => sv A M k

theorem sAdd_d (q : Q (Tw M)) : sAdd A M (d A M q) = q := by
  induction q using Q_induction with
  | h0 => simp
  | hadd p q hp hq => rw [map_add, map_add, hp, hq]
  | hsg i m =>
    rw [d_sg, map_sub, sAdd, liftQ_sg, liftQ_sg, sv_apply, sv_apply, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, MulOpposite.op_one, one_smul]
    have : ∑ j ∈ Finset.range i,
        sg j (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (i - j)) • toM (twToRes m)))
        = ∑ j ∈ Finset.range i,
          sg j (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (i - 1 - j)) •
            toM (ofM (op (SkewPolynomial.X : SkewPolynomial A) • twToM m)))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < i := Finset.mem_range.mp hj
      change sg j (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (i - j)) • twToM m)) =
        sg j (toTw (op ((SkewPolynomial.X : SkewPolynomial A) ^ (i - 1 - j)) •
          op (SkewPolynomial.X : SkewPolynomial A) • twToM m))
      rw [op_X_pow_X, show i - 1 - j + 1 = i - j by omega]
    rw [← this, add_sub_cancel_left]
    rfl

theorem d_injective : Function.Injective (d A M) :=
  Function.LeftInverse.injective (g := sAdd A M) sAdd_d

end Resolution

section Dimension

open ShortComplex

/-- **`pd_{Tᵐᵒᵖ} (Q N) ≤ pd_A N`.** -/
theorem hasProjectiveDimensionLT_Q : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N],
    HasProjectiveDimensionLT (ModuleCat.of A N) (n + 1) →
      HasProjectiveDimensionLT (ModuleCat.of (SkewPolynomial A)ᵐᵒᵖ (Q N)) (n + 1)
  | 0, N, _, _, h => by
    have h1 : CategoryTheory.Projective (ModuleCat.of A N) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective A N := (IsProjective.iff_projective (R := A) N).mpr h1
    have := projective_Q (A := A) (N := N)
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := (SkewPolynomial A)ᵐᵒᵖ) (Q N)).mp this)
  | n + 1, N, _, _, h => by
    let p : (N →₀ A) →ₗ[A] N := Finsupp.linearCombination A id
    have hp : Function.Surjective p := fun y => ⟨Finsupp.single y 1, by simp [p]⟩
    have hS := LinearMap.shortExact_shortComplexKer hp
    have hF : HasProjectiveDimensionLT (ModuleCat.of A (N →₀ A)) (n + 1) := by
      have : CategoryTheory.Projective (ModuleCat.of A (N →₀ A)) :=
        (IsProjective.iff_projective (R := A) (N →₀ A)).mp inferInstance
      have := projective_iff_hasProjectiveDimensionLT_one.mp this
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    have hK : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.ker p)) (n + 1) :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) hF h
    have ihK := hasProjectiveDimensionLT_Q n (LinearMap.ker p) hK
    have hQF : HasProjectiveDimensionLT
        (ModuleCat.of (SkewPolynomial A)ᵐᵒᵖ (Q (N →₀ A))) (n + 2) := by
      have := projective_Q (A := A) (N := N →₀ A)
      have := projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective (R := (SkewPolynomial A)ᵐᵒᵖ) (Q (N →₀ A))).mp this)
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
    have h0 : (Qmap p).comp (Qmap (N₁ := LinearMap.ker p) (LinearMap.ker p).subtype) = 0 := by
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

/-- **`gl.dim A ≤ n ⟹ r.gl.dim A[Y; α] ≤ n + 1`.** -/
theorem globalDimension_op_le (n : ℕ) (h : globalDimension.{u} A ≤ n) :
    globalDimension.{u} (SkewPolynomial A)ᵐᵒᵖ ≤ (n + 1 : ℕ) := by
  rw [globalDimension_le_iff] at h ⊢
  intro M
  have h1 : HasProjectiveDimensionLT
      (ModuleCat.of (SkewPolynomial A)ᵐᵒᵖ (Q (Tw M))) (n + 1) :=
    hasProjectiveDimensionLT_Q n (Tw M) (h (ModuleCat.of A (Tw M)))
  have h2 : HasProjectiveDimensionLT
      (ModuleCat.of (SkewPolynomial A)ᵐᵒᵖ (Q (Res M))) (n + 2) := by
    have := hasProjectiveDimensionLT_Q n (Res M) (h (ModuleCat.of A (Res M)))
    exact hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega)
  have hS := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (d A M) (ε A M) ε_comp_d) exact_d_ε d_injective
    ε_surjective
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2

end Dimension

end SkewRightGlobalDim

end DartLean
