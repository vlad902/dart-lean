module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.NoncommRing
public import DartLean.Attributes
public import Mathlib.RingTheory.LocalRing.Defs
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraCoeff
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2CentralInvolution

@[expose] public section

open Cardinal

namespace DartLean

-- `RING_000025` is $F_2[\mathcal Q_8]$, the group algebra of the (generalised) quaternion group
-- `QuaternionGroup n` (order `4n`) over `F_2`; `n = 2` gives `Q_8` (order 8) and is fixed by
-- DART's own notation, so this is exact (no representative choice beyond DART's fixed `n`).
@[implicit_reducible]
def R_25 := MonoidAlgebra (ZMod 2) (QuaternionGroup 2)

noncomputable instance : Ring R_25 := by unfold R_25; exact MonoidAlgebra.ring

instance : Nontrivial R_25 := inferInstanceAs (Nontrivial (MonoidAlgebra (ZMod 2) (QuaternionGroup 2)))

noncomputable instance : Fintype R_25 := by
  dsimp [R_25]
  exact Fintype.ofEquiv (QuaternionGroup 2 →₀ ZMod 2)
    ⟨MonoidAlgebra.ofCoeff, MonoidAlgebra.coeff, fun _ => rfl, fun _ => rfl⟩

-- `M_2(k)`-style noncommutative ring: `MonoidAlgebra (ZMod 2) (QuaternionGroup 2)` is
-- noncommutative since `QuaternionGroup 2` is a nonabelian group, so `ringKrullDim` (which
-- requires `[CommSemiring R]`) isn't statable for it here — omitted rather than sorried, matching
-- how prior noncommutative rings (e.g. `R_11`, `R_12`) were handled.

/-! ### The augmentation ideal of `F₂[Q₈]`

`Q₈` is a `2`-group and `F₂` has characteristic `2`, so `F₂[Q₈]` is a local Artinian ring whose
maximal ideal is the (nilpotent) augmentation ideal — the kernel of the ring hom
`ε : F₂[Q₈] → F₂` sending every group element to `1`.

`Q₈` has the central involution `z := a 2`, every square lies in `{1, z}` and `Q₈/⟨z⟩` is
abelian, so this is an instance of `GroupAlgebraF2`
(`DartLean/Slop/MonoidAlgebra/GroupAlgebraF2CentralInvolution.lean`), which proves it with
`τ := 1 + z` (central, `τ² = 0`): `x² ≡ ε(x)` modulo `τ`, so `ε x = 0 ⟹ x⁴ = 0`.  The
declarations below restate that file's results under their `R_25.Aux` names. -/

namespace R_25.Aux

open MonoidAlgebra

/-- The central involution of `Q₈`. -/
def z : QuaternionGroup 2 := QuaternionGroup.a 2

lemma z_mul_comm : ∀ g : QuaternionGroup 2, z * g = g * z := by decide

lemma z_mul_z : z * z = 1 := by decide

lemma mul_self_cases : ∀ g : QuaternionGroup 2, g * g = 1 ∨ g * g = z := by decide

lemma mul_comm_cases : ∀ g h : QuaternionGroup 2, h * g = g * h ∨ h * g = g * h * z := by decide

/-- `Q₈` with its central involution `z`. -/
def data : GroupAlgebraF2.CentralInvolutionData (QuaternionGroup 2) :=
  ⟨z, z_mul_comm, z_mul_z, mul_self_cases, mul_comm_cases⟩

/-- Notation for the group algebra underlying `R_25`. -/
abbrev A : Type := MonoidAlgebra (ZMod 2) (QuaternionGroup 2)

lemma add_self (x : A) : x + x = 0 := GroupAlgebraF2.add_self x

/-- The central square-zero element `1 + z` of `F₂[Q₈]` (`= GroupAlgebraF2.τ data`). -/
noncomputable def τ : A := 1 + single z 1

lemma τ_commute (x : A) : Commute τ x := GroupAlgebraF2.τ_commute data x

lemma τ_mul_τ : τ * τ = 0 := GroupAlgebraF2.τ_mul_τ data

/-- `divτ w` says that `w` is a multiple of `τ`. -/
def divτ (w : A) : Prop := ∃ v, w = τ * v

lemma divτ_zero : divτ 0 := GroupAlgebraF2.divτ_zero data

lemma divτ_add {w₁ w₂ : A} (h₁ : divτ w₁) (h₂ : divτ w₂) : divτ (w₁ + w₂) :=
  GroupAlgebraF2.divτ_add data h₁ h₂

lemma divτ_smul (r : ZMod 2) {w : A} (h : divτ w) : divτ (r • w) :=
  GroupAlgebraF2.divτ_smul data r h

/-- `Q₈` is abelian modulo its centre, so `xy + yx` is always a multiple of `τ = 1 + z`. -/
lemma divτ_mul_add_mul (x y : A) : divτ (x * y + y * x) :=
  GroupAlgebraF2.divτ_mul_add_mul data x y

/-- The augmentation map `ε : F₂[Q₈] → F₂` (`= GroupAlgebraF2.aug`). -/
noncomputable def aug : A →ₐ[ZMod 2] ZMod 2 :=
  MonoidAlgebra.lift (ZMod 2) (ZMod 2) (QuaternionGroup 2) 1

lemma aug_apply (x : A) : aug x = x.coeff.sum fun _ c => c := GroupAlgebraF2.aug_apply x

@[simp] lemma aug_single (m : QuaternionGroup 2) (c : ZMod 2) :
    aug (single m c : A) = c := GroupAlgebraF2.aug_single m c

lemma sq_mul_self : ∀ r : ZMod 2, r * r = r := GroupAlgebraF2.sq_mul_self

/-- Modulo `τ · F₂[Q₈]`, squaring is the augmentation. -/
lemma sq_eq (x : A) : ∃ w, x * x = aug x • (1 : A) + τ * w := GroupAlgebraF2.sq_eq data x

lemma pow_four_eq_zero {x : A} (h : aug x = 0) : x ^ 4 = 0 :=
  GroupAlgebraF2.pow_four_eq_zero data h

lemma isNilpotent_iff_aug (x : A) : IsNilpotent x ↔ aug x = 0 :=
  GroupAlgebraF2.isNilpotent_iff_aug data x

lemma isUnit_iff_aug (x : A) : IsUnit x ↔ aug x ≠ 0 := GroupAlgebraF2.isUnit_iff_aug data x

instance instIsLocalRing : IsLocalRing A := GroupAlgebraF2.isLocalRing data

/-- The augmentation ideal of `F₂[Q₈]`. -/
noncomputable def augIdeal : Ideal A := RingHom.ker (aug : A →+* ZMod 2)

lemma mem_augIdeal {x : A} : x ∈ augIdeal ↔ aug x = 0 := RingHom.mem_ker

lemma augIdeal_isMaximal : augIdeal.IsMaximal := GroupAlgebraF2.augIdeal_isMaximal data

/-- Every maximal ideal of `F₂[Q₈]` is the augmentation ideal. -/
lemma eq_augIdeal_of_isMaximal (J : Ideal A) (hJ : J.IsMaximal) : J = augIdeal :=
  GroupAlgebraF2.eq_augIdeal_of_isMaximal data J hJ

lemma jacobson_eq_augIdeal : Ring.jacobson A = augIdeal := GroupAlgebraF2.jacobson_eq_augIdeal data

end R_25.Aux

/- DART records the Jacobson radical, nilpotents, and zero divisors of `F_2[Q_8]` as all equal to
"elements of even weight" (i.e. the kernel of the augmentation map `ε : F_2[Q_8] → F_2`, the ring
hom sending each group element to `1`), and the idempotents as `{0, 1}`. All four agree with the
proofs below; they all reduce to `R_25.Aux.pow_four_eq_zero` (`ε x = 0 → x ^ 4 = 0`) and
`R_25.Aux.isUnit_iff_aug` (`IsUnit x ↔ ε x ≠ 0`) from the section above. -/

attribute [dart_ring] R_25

/-! ## `𝔽₂[Q₈]` in coordinates

`Q₈` is finite, so an element of `A = 𝔽₂[Q₈]` is just its coefficient vector
`QuaternionGroup 2 → ZMod 2`, and multiplication is convolution.  This reduces universally
quantified identities in `A` to **decidable** statements about the `2⁸ = 256` coefficient
vectors, which is how `P_35_R_25` (reversible) and `P_84_left_R_25` (duo) are certified below:
Marks's Example 7 argument is a finite case analysis, and this is the same case analysis run by
the kernel. -/

namespace R_25.Aux

theorem coeff_mul_univ (x y : A) (g : QuaternionGroup 2) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) :=
  DartLean.coeff_mul_univ x y g

theorem eq_zero_iff (x : A) : x = 0 ↔ ∀ g, x.coeff g = 0 := DartLean.eq_zero_iff_coeff x

theorem ext_coeff {x y : A} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

/-! ### Coefficient vectors as eight scalars

Quantifying a `decide` over the function type `QuaternionGroup 2 → ZMod 2` makes the kernel
enumerate `Fintype.piFinset`, which is expensive in both time and memory.  `mkQ` presents the
same `256` vectors as eight independent `ZMod 2` arguments, so the enumeration is eight nested
two-element `Fintype`s instead. -/

/-- The coefficient vector with the given eight values. -/
def mkQ (a0 a1 a2 a3 a4 a5 a6 a7 : ZMod 2) : QuaternionGroup 2 → ZMod 2
  | .a i => if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else a3
  | .xa i => if i = 0 then a4 else if i = 1 then a5 else if i = 2 then a6 else a7

@[simp] theorem mkQ_eta (A : QuaternionGroup 2 → ZMod 2) :
    mkQ (A (.a 0)) (A (.a 1)) (A (.a 2)) (A (.a 3))
        (A (.xa 0)) (A (.xa 1)) (A (.xa 2)) (A (.xa 3)) = A := by
  funext g
  rcases g with i | i <;> (fin_cases i <;> simp [mkQ] <;> rfl)

/-- Every coefficient vector is realised by an element of `A`. -/
theorem exists_of_coeff (F : QuaternionGroup 2 → ZMod 2) :
    ∃ x : A, ∀ g, x.coeff g = F g := by
  refine ⟨∑ u, F u • (MonoidAlgebra.single u 1 : A), fun g => ?_⟩
  simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply, Finset.sum_ite_eq']

end R_25.Aux

end DartLean
