module

public import DartLean.Slop.Completion.AdicCompletion
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Linter.Style

@[expose] public section

namespace DartLean

universe u

open TensorProduct

/-! # Completion of a quotient, and completion of a finite algebra

Machinery for Grothendieck's theorem that a complete Noetherian local ring is a G-ring
(Stacks [07PS](https://stacks.math.columbia.edu/tag/07PS)); the assembly is in
`DartLean/Slop/Excellence/GeomRegularFibre.lean`.

## Main results

* `AdicCompletionBase.tensorEquiv` — **Stacks [00MA](https://stacks.math.columbia.edu/tag/00MA)(3)**
  in algebra form: for `R` Noetherian, `I : Ideal R` and `B` a finite `R`-algebra,
  `R^∧ ⊗[R] B ≃ₐ[R] B^∧`, the right-hand completion being `I·B`-adic.
* `quotientAdicCompletionEquiv` — **completion of a quotient**: `(R ⧸ J)^∧ ≃+* R^∧ ⧸ J R^∧`
  for `R` Noetherian, with `localQuotientAdicCompletionEquiv` the local form.
* `AdicCompletionCofinal.equiv` — two **cofinal** adic topologies (`Iˡ ≤ J`, `Jᵏ ≤ I`) have the
  same completion.
* `tensorEquivLocal` — **the local case of Stacks
  [07N9](https://stacks.math.columbia.edu/tag/07N9)** (Algebra Lemma 10.97.8): for `R` Noetherian
  local and `B` a finite `R`-algebra which is itself local, `R^∧ ⊗[R] B ≃ₐ[R] B^∧`, where the
  right-hand completion is taken at the maximal ideal of `B`.

Supporting general-purpose API: `AdicCompletionBase.baseEquiv` (the `I`-adic completion of an
`R`-algebra `B`, as an `R`-module, *is* its `I·B`-adic completion as a ring) and
`AdicCompletionMap.ringHom` (functoriality of `AdicCompletion` along a ring homomorphism).
-/

namespace AdicCompletionBase

variable {R : Type u} [CommRing R] (I : Ideal R) (B : Type u) [CommRing B] [Algebra R B]

/-- The `n`-th step of the `I`-adic filtration of `B` *as an `R`-module* is the restriction of
scalars of the `n`-th step of the `I·B`-adic filtration of `B` *as a `B`-module*. -/
theorem pow_smul_top_eq (n : ℕ) : ((I ^ n) • (⊤ : Submodule R B)) =
    Submodule.restrictScalars R (((I.map (algebraMap R B)) ^ n) • (⊤ : Ideal B)) := by
  simp [Ideal.smul_top_eq_map, Ideal.map_pow]

/-- Level `n` of the identification of the two filtrations. -/
def quotLevelEquiv (n : ℕ) : (B ⧸ ((I ^ n) • (⊤ : Submodule R B))) ≃ₗ[R]
    (B ⧸ (((I.map (algebraMap R B)) ^ n) • (⊤ : Ideal B))) :=
  { Quotient.congrRight (fun a b ↦ by
      rw [Submodule.quotientRel_def, Submodule.quotientRel_def, pow_smul_top_eq I B n]
      exact Iff.rfl) with
    map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun _ _ ↦ rfl
    map_smul' := fun _ x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl }

@[simp]
theorem quotLevelEquiv_mk (n : ℕ) (b : B) :
    quotLevelEquiv I B n (Submodule.Quotient.mk b) = Submodule.Quotient.mk b := rfl

theorem transitionMap_quotLevelEquiv {m n : ℕ} (h : m ≤ n)
    (x : B ⧸ ((I ^ n) • (⊤ : Submodule R B))) :
    AdicCompletion.transitionMap (I.map (algebraMap R B)) B h (quotLevelEquiv I B n x) =
      quotLevelEquiv I B m (AdicCompletion.transitionMap I B h x) := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- **The `I`-adic completion of an `R`-algebra `B` is its `I·B`-adic completion.**
This is a bijection of the underlying types (in fact an `R`-linear isomorphism); the two sides
differ only in whether the filtration `Iⁿ B` is regarded as a family of `R`-submodules or of
ideals of `B`. -/
def baseEquiv : AdicCompletion I B ≃ₗ[R] AdicCompletion (I.map (algebraMap R B)) B where
  toFun x := ⟨fun n ↦ quotLevelEquiv I B n (x.val n), fun {m n} h ↦ by
    rw [transitionMap_quotLevelEquiv I B h, x.property h]⟩
  invFun y := ⟨fun n ↦ (quotLevelEquiv I B n).symm (y.val n), fun {m n} h ↦
    (quotLevelEquiv I B m).injective <| by
      rw [← transitionMap_quotLevelEquiv I B h, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, y.property h]⟩
  left_inv x := Subtype.ext <| funext fun n ↦ (quotLevelEquiv I B n).symm_apply_apply _
  right_inv y := Subtype.ext <| funext fun n ↦ (quotLevelEquiv I B n).apply_symm_apply _
  map_add' x y := Subtype.ext <| funext fun n ↦ map_add (quotLevelEquiv I B n) _ _
  map_smul' r x := Subtype.ext <| funext fun n ↦ map_smul (quotLevelEquiv I B n) r _

@[simp]
theorem baseEquiv_val (x : AdicCompletion I B) (n : ℕ) :
    (baseEquiv I B x).val n = quotLevelEquiv I B n (x.val n) := rfl

@[simp]
theorem baseEquiv_of (b : B) :
    baseEquiv I B (AdicCompletion.of I B b) =
      AdicCompletion.of (I.map (algebraMap R B)) B b :=
  Subtype.ext <| funext fun _ ↦ rfl

end AdicCompletionBase

/-! ### Functoriality of adic completion along a ring homomorphism -/

namespace AdicCompletionMap

variable {R B : Type*} [CommRing R] [CommRing B] (f : R →+* B) {I : Ideal R} {J : Ideal B}

/-- Level `n` of the map induced on completions by a ring hom `f` with `I·B ≤ J`. -/
def level (h : I.map f ≤ J) (n : ℕ) :
    (R ⧸ ((I ^ n) • (⊤ : Ideal R))) →+* (B ⧸ ((J ^ n) • (⊤ : Ideal B))) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp f) <| by
    intro a ha
    rw [pow_smul_top_eq_pow] at ha
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [pow_smul_top_eq_pow]
    have : (I ^ n).map f ≤ J ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono h n
    exact this (Ideal.mem_map_of_mem f ha)

@[simp]
theorem level_mk (h : I.map f ≤ J) (n : ℕ) (a : R) :
    level f h n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := rfl

theorem transitionMap_level (h : I.map f ≤ J) {m n : ℕ} (hmn : m ≤ n)
    (x : R ⧸ ((I ^ n) • (⊤ : Ideal R))) :
    AdicCompletion.transitionMap J B hmn (level f h n x) =
      level f h m (AdicCompletion.transitionMap I R hmn x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The underlying map of `AdicCompletionMap.ringHom`. -/
def apply (h : I.map f ≤ J) (x : AdicCompletion I R) : AdicCompletion J B :=
  ⟨fun n ↦ level f h n (x.val n), fun {m n} hmn ↦ by
    rw [transitionMap_level f h hmn, x.property hmn]⟩

@[simp]
theorem apply_val (h : I.map f ≤ J) (x : AdicCompletion I R) (n : ℕ) :
    (apply f h x).val n = level f h n (x.val n) := rfl

/-- **Functoriality of adic completion along a ring homomorphism.**  A ring map `f : R →+* B`
with `I·B ≤ J` induces a ring map on the `I`-adic and `J`-adic completions. -/
def ringHom (h : I.map f ≤ J) : AdicCompletion I R →+* AdicCompletion J B where
  toFun := apply f h
  map_one' := AdicCompletion.ext fun n ↦ by
    simp [AdicCompletion.val_one]
  map_mul' x y := AdicCompletion.ext fun n ↦ by
    simp [AdicCompletion.val_mul]
  map_zero' := AdicCompletion.ext fun n ↦ by simp
  map_add' x y := AdicCompletion.ext fun n ↦ by simp

@[simp]
theorem ringHom_val (h : I.map f ≤ J) (x : AdicCompletion I R) (n : ℕ) :
    (ringHom f h x).val n = level f h n (x.val n) := rfl

@[simp]
theorem ringHom_of (h : I.map f ≤ J) (a : R) :
    ringHom f h (AdicCompletion.of I R a) = AdicCompletion.of J B (f a) :=
  AdicCompletion.ext fun _ ↦ rfl

end AdicCompletionMap

/-! ### The completion of a finite algebra as a base change -/

namespace AdicCompletionBase

variable {R : Type u} [CommRing R] (I : Ideal R) (B : Type u) [CommRing B] [Algebra R B]

/-- The canonical ring map `R^∧ →+* B^∧` (`I`-adic on the left, `I·B`-adic on the right),
as an `R`-algebra map. -/
def algHom : AdicCompletion I R →ₐ[R] AdicCompletion (I.map (algebraMap R B)) B where
  __ := AdicCompletionMap.ringHom (algebraMap R B) le_rfl
  commutes' r := by
    change AdicCompletionMap.ringHom (algebraMap R B) le_rfl (algebraMap R _ r) = _
    rw [AdicCompletion.algebraMap_apply, AdicCompletionMap.ringHom_of,
      AdicCompletion.algebraMap_apply]
    simp

@[simp]
theorem algHom_val (x : AdicCompletion I R) (n : ℕ) :
    (algHom I B x).val n = AdicCompletionMap.level (algebraMap R B) le_rfl n (x.val n) := rfl

/-- The structure map `B →ₐ[R] B^∧`. -/
noncomputable def incl : B →ₐ[R] AdicCompletion (I.map (algebraMap R B)) B where
  __ := algebraMap B (AdicCompletion (I.map (algebraMap R B)) B)
  commutes' _ := rfl

/-- The base-change identification is `algHom`-semilinear. -/
theorem baseEquiv_smul (s : AdicCompletion I R) (x : AdicCompletion I B) :
    baseEquiv I B (s • x) = algHom I B s * baseEquiv I B x := by
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hsm : (Ideal.Quotient.mk (I ^ n • ⊤) a •
      Submodule.Quotient.mk (p := (I ^ n • (⊤ : Submodule R B))) b) =
      Submodule.Quotient.mk (a • b) := rfl
  rw [AdicCompletion.val_mul, baseEquiv_val, baseEquiv_val, algHom_val,
    AdicCompletion.smul_eval, ← ha, ← hb, hsm, quotLevelEquiv_mk, quotLevelEquiv_mk,
    AdicCompletionMap.level_mk, Algebra.smul_def a b]
  rfl

/-- The `R`-algebra map `R^∧ ⊗[R] B →ₐ[R] B^∧`. -/
noncomputable def tensorAlgHom :
    (AdicCompletion I R) ⊗[R] B →ₐ[R] AdicCompletion (I.map (algebraMap R B)) B :=
  Algebra.TensorProduct.lift (algHom I B) (incl I B) (fun _ _ ↦ mul_comm _ _)

@[simp]
theorem tensorAlgHom_tmul (s : AdicCompletion I R) (b : B) :
    tensorAlgHom I B (s ⊗ₜ b) = algHom I B s * incl I B b := rfl

variable [IsNoetherianRing R] [Module.Finite R B]

omit [IsNoetherianRing R] [Module.Finite R B] in
theorem tensorAlgHom_eq :
    ⇑(tensorAlgHom I B) = (baseEquiv I B) ∘ (AdicCompletion.ofTensorProduct I B) := by
  funext x
  induction x with
  | tmul s b =>
      simp only [tensorAlgHom_tmul, Function.comp_apply, AdicCompletion.ofTensorProduct_tmul,
        baseEquiv_smul]
      rfl
  | add x y hx hy => simp only [map_add, Function.comp_apply] at hx hy ⊢; rw [hx, hy]

theorem tensorAlgHom_bijective : Function.Bijective (tensorAlgHom I B) := by
  rw [tensorAlgHom_eq]
  exact (baseEquiv I B).bijective.comp
    (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I B)

/-- **Base change of adic completion along a finite algebra.**  For `R` Noetherian, `I` an ideal
of `R` and `B` a finite `R`-algebra, the `I·B`-adic completion of `B` is the base change of `B`
to the `I`-adic completion of `R`:
`R^∧ ⊗[R] B ≃ₐ[R] B^∧`.  (Stacks [00MA](https://stacks.math.columbia.edu/tag/00MA)(3), Algebra Lemma 10.97.1(3),
upgraded from a module isomorphism to an algebra isomorphism.) -/
@[stacks 00MA]
noncomputable def tensorEquiv :
    (AdicCompletion I R) ⊗[R] B ≃ₐ[R] AdicCompletion (I.map (algebraMap R B)) B :=
  AlgEquiv.ofBijective (tensorAlgHom I B) (tensorAlgHom_bijective I B)

@[simp]
theorem tensorEquiv_tmul (s : AdicCompletion I R) (b : B) :
    tensorEquiv I B (s ⊗ₜ b) = algHom I B s * incl I B b := rfl

end AdicCompletionBase

/-! ### Comparison of two cofinal adic topologies -/

namespace AdicCompletionCofinal

variable {A : Type*} [CommRing A] {I J : Ideal A}

theorem le_of_pow_le {l : ℕ} (hl : I ^ l ≤ J) (n : ℕ) :
    ((I ^ (l * n)) • (⊤ : Ideal A)) ≤ ((J ^ n) • (⊤ : Ideal A)) := by
  rw [pow_smul_top_eq_pow, pow_smul_top_eq_pow, pow_mul]
  exact Ideal.pow_right_mono hl n

/-- The underlying map of `AdicCompletionCofinal.hom`. -/
def apply (l : ℕ) (hl : I ^ l ≤ J) (x : AdicCompletion I A) : AdicCompletion J A :=
  ⟨fun n ↦ Ideal.Quotient.factor (le_of_pow_le hl n) (x.val (l * n)), by
    intro m n hmn
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (l * n))
    have hx : x.val (l * m) = Ideal.Quotient.mk _ a := by
      rw [← x.property (Nat.mul_le_mul_left l hmn), ← ha]; rfl
    change AdicCompletion.transitionMap J A hmn
        (Ideal.Quotient.factor (le_of_pow_le hl n) (x.val (l * n))) =
      Ideal.Quotient.factor (le_of_pow_le hl m) (x.val (l * m))
    rw [← ha, hx]
    rfl⟩

@[simp]
theorem apply_val (l : ℕ) (hl : I ^ l ≤ J) (x : AdicCompletion I A) (n : ℕ) :
    (apply l hl x).val n = Ideal.Quotient.factor (le_of_pow_le hl n) (x.val (l * n)) := rfl

/-- The comparison map between the `I`-adic and the `J`-adic completion of `A`, available whenever
`Iˡ ≤ J`. -/
def hom (l : ℕ) (hl : I ^ l ≤ J) : AdicCompletion I A →+* AdicCompletion J A where
  toFun := apply l hl
  map_one' := AdicCompletion.ext fun n ↦ by
    rw [apply_val, AdicCompletion.val_one, AdicCompletion.val_one, map_one]
  map_mul' x y := AdicCompletion.ext fun n ↦ by
    rw [apply_val, AdicCompletion.val_mul, AdicCompletion.val_mul, map_mul, apply_val, apply_val]
  map_zero' := AdicCompletion.ext fun n ↦ by
    rw [apply_val, AdicCompletion.val_zero_apply, AdicCompletion.val_zero_apply, map_zero]
  map_add' x y := AdicCompletion.ext fun n ↦ by
    rw [apply_val, AdicCompletion.val_add_apply, AdicCompletion.val_add_apply, map_add,
      apply_val, apply_val]

@[simp]
theorem hom_val (l : ℕ) (hl : I ^ l ≤ J) (x : AdicCompletion I A) (n : ℕ) :
    (hom l hl x).val n = Ideal.Quotient.factor (le_of_pow_le hl n) (x.val (l * n)) := rfl

@[simp]
theorem hom_of (l : ℕ) (hl : I ^ l ≤ J) (a : A) :
    hom l hl (AdicCompletion.of I A a) = AdicCompletion.of J A a :=
  AdicCompletion.ext fun _ ↦ rfl

theorem hom_hom {l k : ℕ} (hl : I ^ l ≤ J) (hk : J ^ k ≤ I) (h1 : 1 ≤ k * l)
    (x : AdicCompletion I A) : hom k hk (hom l hl x) = x := by
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (l * (k * n)))
  have hn : n ≤ l * (k * n) := by
    calc n = 1 * n := (one_mul n).symm
    _ ≤ (k * l) * n := Nat.mul_le_mul_right n h1
    _ = l * (k * n) := by ring
  have hx : x.val n = Ideal.Quotient.mk _ a := by
    rw [← x.property hn, ← ha]; rfl
  rw [hom_val, hom_val, ← ha, hx]
  rfl

/-- **Two cofinal adic topologies give the same completion.**  If `Iˡ ≤ J` and `Jᵏ ≤ I`, then the
`I`-adic and `J`-adic completions of `A` are canonically isomorphic. -/
noncomputable def equiv {l k : ℕ} (hl : I ^ l ≤ J) (hk : J ^ k ≤ I) (h1 : 1 ≤ k * l) :
    AdicCompletion I A ≃+* AdicCompletion J A where
  __ := hom l hl
  invFun := hom k hk
  left_inv x := hom_hom hl hk h1 x
  right_inv y := hom_hom hk hl (by lia) y

@[simp]
theorem equiv_apply {l k : ℕ} (hl : I ^ l ≤ J) (hk : J ^ k ≤ I) (h1 : 1 ≤ k * l)
    (x : AdicCompletion I A) : equiv hl hk h1 x = hom l hl x := rfl

@[simp]
theorem equiv_of {l k : ℕ} (hl : I ^ l ≤ J) (hk : J ^ k ≤ I) (h1 : 1 ≤ k * l) (a : A) :
    equiv hl hk h1 (AdicCompletion.of I A a) = AdicCompletion.of J A a := hom_of l hl a

end AdicCompletionCofinal

/-! ### Completion of a quotient -/

section Quotient

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I J : Ideal R)

/-- **Completion of a quotient.**  For a Noetherian ring `R` and ideals `I`, `J`, the `I`-adic
completion of `R ⧸ J` is `R^∧ ⧸ J R^∧`.  This is Stacks
[00MA](https://stacks.math.columbia.edu/tag/00MA)(3) (Algebra Lemma 10.97.1(3)) applied to the
finite `R`-module `R ⧸ J`, combined with `R^∧ ⊗_R R/J = R^∧/J R^∧`. -/
@[stacks 00MA]
noncomputable def quotientAdicCompletionEquiv :
    (AdicCompletion I R) ⧸ (J.map (algebraMap R (AdicCompletion I R))) ≃+*
      AdicCompletion (I.map (algebraMap R (R ⧸ J))) (R ⧸ J) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (AdicCompletion I R) J).toRingEquiv.trans
    (AdicCompletionBase.tensorEquiv I (R ⧸ J)).toRingEquiv

@[simp]
theorem quotientAdicCompletionEquiv_mk (s : AdicCompletion I R) :
    quotientAdicCompletionEquiv I J (Ideal.Quotient.mk _ s) =
      AdicCompletionBase.algHom I (R ⧸ J) s := by
  change AdicCompletionBase.tensorEquiv I (R ⧸ J)
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (AdicCompletion I R) J
      (Ideal.Quotient.mk _ s)) = _
  rw [show Algebra.TensorProduct.quotIdealMapEquivTensorQuot (AdicCompletion I R) J
      (Ideal.Quotient.mk _ s) = s ⊗ₜ[R] (1 : R ⧸ J) from rfl,
    AdicCompletionBase.tensorEquiv_tmul]
  simp [AdicCompletionBase.incl]

/-- Equal ideals give equal completions. -/
noncomputable def congrIdeal {A : Type*} [CommRing A] {I₁ I₂ : Ideal A} (h : I₁ = I₂) :
    AdicCompletion I₁ A ≃+* AdicCompletion I₂ A :=
  AdicCompletionCofinal.equiv (l := 1) (k := 1) (by rw [pow_one, h]) (by rw [pow_one, h]) (by lia)

variable [IsLocalRing R]

omit [IsNoetherianRing R] in
/-- The maximal ideal of a local quotient of a local ring is the image of the maximal ideal. -/
theorem map_maximalIdeal_quotient [IsLocalRing (R ⧸ J)] :
    (IsLocalRing.maximalIdeal R).map (algebraMap R (R ⧸ J)) = IsLocalRing.maximalIdeal (R ⧸ J) := by
  have hJ : J ≠ ⊤ := fun h ↦ (Ideal.Quotient.nontrivial_iff.1 inferInstance) h
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show _ ↔ _
  rw [show (algebraMap R (R ⧸ J)) = Ideal.Quotient.mk J from rfl]
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  simp only [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ hu ↦ hy (isUnit_of_map_unit (Ideal.Quotient.mk J) y (hxy ▸ hu)),
    fun h ↦ ⟨x, fun hu ↦ h (hu.map _), rfl⟩⟩

/-- **Completion of a quotient, local form.**  For a Noetherian local ring `R` and a proper ideal
`J` with `R ⧸ J` local, the `𝔪`-adic completion of `R ⧸ J` is `R^∧ ⧸ J R^∧`. -/
noncomputable def localQuotientAdicCompletionEquiv [IsLocalRing (R ⧸ J)] :
    (AdicCompletion (IsLocalRing.maximalIdeal R) R) ⧸
        (J.map (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))) ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal (R ⧸ J)) (R ⧸ J) :=
  (quotientAdicCompletionEquiv (IsLocalRing.maximalIdeal R) J).trans
    (congrIdeal (map_maximalIdeal_quotient J))


end Quotient

/-! ### The local case of Stacks 07N9 -/

section LocalFinite

open IsLocalRing

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable (B : Type u) [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B]

omit [IsNoetherianRing R] in
/-- For a finite algebra `B` over a local ring `R` which is itself local, the maximal ideal of
`B` lies over the maximal ideal of `R`. -/
theorem comap_maximalIdeal_eq :
    (maximalIdeal B).comap (algebraMap R B) = maximalIdeal R :=
  haveI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R B)
      (algebraMap_isIntegral_iff.mpr inferInstance) (maximalIdeal B))

omit [IsNoetherianRing R] in
theorem map_maximalIdeal_le : (maximalIdeal R).map (algebraMap R B) ≤ maximalIdeal B :=
  Ideal.map_le_iff_le_comap.2 (le_of_eq (comap_maximalIdeal_eq B).symm)

omit [IsNoetherianRing R] in
/-- `𝔯 = √(𝔪 B)`: the only prime of `B` containing `𝔪 B` is the maximal ideal. -/
theorem maximalIdeal_le_radical_map :
    maximalIdeal B ≤ ((maximalIdeal R).map (algebraMap R B)).radical := by
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro P ⟨hPle, hPp⟩
  have : P.IsPrime := hPp
  have h1 : maximalIdeal R ≤ P.comap (algebraMap R B) := Ideal.map_le_iff_le_comap.1 hPle
  have hc : P.comap (algebraMap R B) = maximalIdeal R :=
    ((maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.ne_top inferInstance) h1).symm
  have : (P.comap (algebraMap R B)).IsMaximal := hc ▸ maximalIdeal.isMaximal R
  have : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R B)
    (algebraMap_isIntegral_iff.mpr inferInstance) P this
  exact le_of_eq (IsLocalRing.eq_maximalIdeal this).symm

/-- The `𝔪·B`-adic and the `𝔯`-adic topologies on `B` agree: some power of `𝔯` is contained in
`𝔪 B`. -/
theorem exists_pow_maximalIdeal_le :
    ∃ k : ℕ, 1 ≤ k ∧ (maximalIdeal B) ^ k ≤ (maximalIdeal R).map (algebraMap R B) := by
  have : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (maximalIdeal_le_radical_map (R := R) B)
    (maximalIdeal B).fg_of_isNoetherianRing
  refine ⟨k + 1, by lia, le_trans ?_ hk⟩
  exact Ideal.pow_le_pow_right (by lia)

/-- **The local case of Stacks [07N9](https://stacks.math.columbia.edu/tag/07N9)**
(= Algebra Lemma 10.97.8).  Let `R` be a Noetherian local ring with maximal ideal `𝔪` and let `B`
be a finite `R`-algebra which is itself a local ring, with maximal ideal `𝔯` (necessarily lying
over `𝔪`).  Then
`R^∧ ⊗[R] B ≃ₐ[R] B^∧`,
where the left completion is `𝔪`-adic and the right one is `𝔯`-adic.

(In general 07N9 gives a *product* of the completions of `B` at the finitely many primes over
`𝔪`; when `B` is local that product has a single factor.) -/
@[stacks 07N9]
noncomputable def tensorEquivLocal :
    (AdicCompletion (maximalIdeal R) R) ⊗[R] B ≃ₐ[R] AdicCompletion (maximalIdeal B) B :=
  (AdicCompletionBase.tensorEquiv (maximalIdeal R) B).trans <|
    AlgEquiv.ofRingEquiv
      (f := AdicCompletionCofinal.equiv (l := 1)
        (k := (exists_pow_maximalIdeal_le (R := R) B).choose)
        (by simpa using map_maximalIdeal_le (R := R) B)
        (exists_pow_maximalIdeal_le (R := R) B).choose_spec.2
        (by simpa using (exists_pow_maximalIdeal_le (R := R) B).choose_spec.1))
      (fun r ↦ by
        rw [AdicCompletion.algebraMap_apply, AdicCompletionCofinal.equiv_of,
          AdicCompletion.algebraMap_apply])

end LocalFinite

end DartLean
