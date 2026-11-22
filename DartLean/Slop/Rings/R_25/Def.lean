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

The proof below is completely elementary and avoids the usual induction on `|G|`.  Write
`z := a 2` for the central involution of `Q₈` and `τ := 1 + z ∈ F₂[Q₈]`.  Then `τ` is central and
`τ² = 0`.  Since `Q₈/⟨z⟩` is abelian, `gh` and `hg` differ by a factor of `z` for all `g h : Q₈`,
so `xy + yx ∈ τ · F₂[Q₈]` for all `x y`; and since `g² ∈ {1, z}` for every `g : Q₈`, an induction
over `F₂[Q₈]` gives `x² = ε(x) • 1 + τ · w` for some `w`.  Hence `ε x = 0` implies
`x⁴ = (τw)² = τ²w² = 0`, i.e. the augmentation ideal is nil, and everything else follows. -/

namespace R_25.Aux

open MonoidAlgebra

/-- The central involution of `Q₈`. -/
def z : QuaternionGroup 2 := QuaternionGroup.a 2

lemma z_mul_comm : ∀ g : QuaternionGroup 2, z * g = g * z := by decide

lemma z_mul_z : z * z = 1 := by decide

lemma mul_self_cases : ∀ g : QuaternionGroup 2, g * g = 1 ∨ g * g = z := by decide

lemma mul_comm_cases : ∀ g h : QuaternionGroup 2, h * g = g * h ∨ h * g = g * h * z := by decide

/-- Notation for the group algebra underlying `R_25`. -/
abbrev A : Type := MonoidAlgebra (ZMod 2) (QuaternionGroup 2)

lemma add_self (x : A) : x + x = 0 := by
  have h : ((2 : ℕ) : ZMod 2) • x = (2 : ℕ) • x := Nat.cast_smul_eq_nsmul _ _ _
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul, two_nsmul] at h
  exact h.symm

/-- The central square-zero element `1 + z` of `F₂[Q₈]`. -/
noncomputable def τ : A := 1 + single z 1

lemma τ_commute (x : A) : Commute τ x :=
  (Commute.one_left x).add_left
    (single_commute (fun m' => z_mul_comm m') (fun _ => Commute.all _ _) x)

lemma τ_mul_τ : τ * τ = 0 := by
  have hs : (single z 1 : A) * single z 1 = 1 := by
    rw [single_mul_single, z_mul_z, mul_one]; rfl
  have : τ * τ = (1 + single z 1) + (1 + single z (1 : ZMod 2)) := by
    simp only [τ, add_mul, mul_add, one_mul, mul_one, hs]
    abel
  rw [this, add_self]

/-- `divτ w` says that `w` is a multiple of `τ`. -/
def divτ (w : A) : Prop := ∃ v, w = τ * v

lemma divτ_zero : divτ 0 := ⟨0, (mul_zero _).symm⟩

lemma divτ_add {w₁ w₂ : A} (h₁ : divτ w₁) (h₂ : divτ w₂) : divτ (w₁ + w₂) := by
  obtain ⟨v₁, rfl⟩ := h₁
  obtain ⟨v₂, rfl⟩ := h₂
  exact ⟨v₁ + v₂, (mul_add ..).symm⟩

lemma divτ_smul (r : ZMod 2) {w : A} (h : divτ w) : divτ (r • w) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨r • v, (mul_smul_comm ..).symm⟩

private lemma divτ_of_mul_add_mul (m : QuaternionGroup 2) (y : A) :
    divτ (of (ZMod 2) (QuaternionGroup 2) m * y + y * of (ZMod 2) (QuaternionGroup 2) m) := by
  induction y using MonoidAlgebra.induction_on with
  | of n =>
      simp only [of_apply, single_mul_single, mul_one]
      rcases mul_comm_cases m n with h | h
      · rw [h, add_self]; exact divτ_zero
      · refine ⟨single (m * n) 1, ?_⟩
        rw [h, (τ_commute _).eq, τ, mul_add, mul_one, single_mul_single, mul_one]
  | add y₁ y₂ h₁ h₂ =>
      have e : of (ZMod 2) (QuaternionGroup 2) m * (y₁ + y₂) +
          (y₁ + y₂) * of (ZMod 2) (QuaternionGroup 2) m =
          (of (ZMod 2) (QuaternionGroup 2) m * y₁ + y₁ * of (ZMod 2) (QuaternionGroup 2) m) +
          (of (ZMod 2) (QuaternionGroup 2) m * y₂ + y₂ *
            of (ZMod 2) (QuaternionGroup 2) m) := by
        noncomm_ring
      rw [e]; exact divτ_add h₁ h₂
  | smul r y h =>
      have e : of (ZMod 2) (QuaternionGroup 2) m * (r • y) +
          (r • y) * of (ZMod 2) (QuaternionGroup 2) m =
          r • (of (ZMod 2) (QuaternionGroup 2) m * y +
            y * of (ZMod 2) (QuaternionGroup 2) m) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_add]
      rw [e]; exact divτ_smul r h

/-- `Q₈` is abelian modulo its centre, so `xy + yx` is always a multiple of `τ = 1 + z`. -/
lemma divτ_mul_add_mul (x y : A) : divτ (x * y + y * x) := by
  induction x using MonoidAlgebra.induction_on with
  | of m => exact divτ_of_mul_add_mul m y
  | add x₁ x₂ h₁ h₂ =>
      have e : (x₁ + x₂) * y + y * (x₁ + x₂) = (x₁ * y + y * x₁) + (x₂ * y + y * x₂) := by
        noncomm_ring
      rw [e]; exact divτ_add h₁ h₂
  | smul r x h =>
      have e : (r • x) * y + y * (r • x) = r • (x * y + y * x) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_add]
      rw [e]; exact divτ_smul r h

/-- The augmentation map `ε : F₂[Q₈] → F₂`. -/
noncomputable def aug : A →ₐ[ZMod 2] ZMod 2 :=
  MonoidAlgebra.lift (ZMod 2) (ZMod 2) (QuaternionGroup 2) 1

lemma aug_apply (x : A) : aug x = x.coeff.sum fun _ c => c := by
  simp [aug, MonoidAlgebra.lift_apply']

@[simp] lemma aug_single (m : QuaternionGroup 2) (c : ZMod 2) :
    aug (single m c : A) = c := by simp [aug]

lemma sq_mul_self : ∀ r : ZMod 2, r * r = r := by decide

/-- Modulo `τ · F₂[Q₈]`, squaring is the augmentation: this is the Frobenius on the commutative
quotient `F₂[Q₈/⟨z⟩] = F₂[C₂ × C₂]`, whose group has exponent `2`. -/
lemma sq_eq (x : A) : ∃ w, x * x = aug x • (1 : A) + τ * w := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
      rcases mul_self_cases m with h | h
      · refine ⟨0, ?_⟩
        rw [of_apply, single_mul_single, mul_one, h, aug_single, mul_zero, add_zero, one_smul]
        rfl
      · refine ⟨1, ?_⟩
        rw [of_apply, single_mul_single, mul_one, h, aug_single, mul_one, one_smul, τ, ← add_assoc,
          add_self, zero_add]
  | add x y hx hy =>
      obtain ⟨w₁, h₁⟩ := hx
      obtain ⟨w₂, h₂⟩ := hy
      obtain ⟨w₃, h₃⟩ := divτ_mul_add_mul x y
      refine ⟨w₁ + w₂ + w₃, ?_⟩
      have e : (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by noncomm_ring
      rw [e, h₁, h₂, h₃, map_add, add_smul, mul_add, mul_add]
      abel
  | smul r x hx =>
      obtain ⟨w, h⟩ := hx
      refine ⟨r • w, ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq_mul_self, h, map_smul, smul_add, smul_smul,
        mul_smul_comm, smul_eq_mul]

lemma pow_four_eq_zero {x : A} (h : aug x = 0) : x ^ 4 = 0 := by
  obtain ⟨w, hw⟩ := sq_eq x
  rw [h, zero_smul, zero_add] at hw
  have h4 : x ^ 4 = (x * x) * (x * x) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
  have hcomm : (τ * w) * (τ * w) = (τ * τ) * (w * w) := by
    calc (τ * w) * (τ * w) = τ * ((w * τ) * w) := by simp only [mul_assoc]
      _ = τ * ((τ * w) * w) := by rw [(τ_commute w).eq]
      _ = (τ * τ) * (w * w) := by simp only [mul_assoc]
  rw [h4, hw, hcomm, τ_mul_τ, zero_mul]

lemma isNilpotent_iff_aug (x : A) : IsNilpotent x ↔ aug x = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨4, pow_four_eq_zero h⟩⟩
  have hp : aug x ^ n = 0 := by rw [← map_pow, hn, map_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp at hp
  · exact (pow_eq_zero_iff hn'.ne').mp hp

lemma isUnit_iff_aug (x : A) : IsUnit x ↔ aug x ≠ 0 := by
  constructor
  · intro hx h0
    have : IsUnit (aug x) := hx.map aug
    rw [h0] at this
    exact not_isUnit_zero this
  · intro h
    have h1 : aug (x + 1) = 0 := by
      have : aug x = 1 := by
        revert h; generalize aug x = r; revert r; decide
      rw [map_add, map_one, this]
      decide
    have hnil : IsNilpotent (x + 1) := (isNilpotent_iff_aug _).2 h1
    have : (1 : A) + (x + 1) = x := by rw [← add_assoc, add_comm (1 : A) x, add_assoc, add_self,
      add_zero]
    exact this ▸ hnil.isUnit_one_add

instance instIsLocalRing : IsLocalRing A where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    have h : aug a + aug b = 1 := by rw [← map_add, hab, map_one]
    rw [isUnit_iff_aug, isUnit_iff_aug]
    revert h; generalize aug a = r; generalize aug b = s; revert r s; decide

/-- The augmentation ideal of `F₂[Q₈]`. -/
noncomputable def augIdeal : Ideal A := RingHom.ker (aug : A →+* ZMod 2)

lemma mem_augIdeal {x : A} : x ∈ augIdeal ↔ aug x = 0 := RingHom.mem_ker

lemma augIdeal_isMaximal : augIdeal.IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun h => ?_, fun J hJ => ?_⟩
  · have h1 : (1 : A) ∈ augIdeal := h ▸ Submodule.mem_top
    rw [mem_augIdeal, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨x, hxJ, hxK⟩ := IsConcreteLE.exists_of_lt hJ
    exact Ideal.eq_top_of_isUnit_mem J hxJ ((isUnit_iff_aug x).2 fun h => hxK (mem_augIdeal.2 h))

/-- Every maximal ideal of `F₂[Q₈]` is the augmentation ideal. -/
lemma eq_augIdeal_of_isMaximal (J : Ideal A) (hJ : J.IsMaximal) : J = augIdeal := by
  have hJle : J ≤ augIdeal := fun y hy => by
    rw [mem_augIdeal]
    by_contra h
    exact hJ.out.1 (Ideal.eq_top_of_isUnit_mem J hy ((isUnit_iff_aug y).2 h))
  rcases hJle.lt_or_eq with h | h
  · exact absurd (hJ.out.2 augIdeal h) augIdeal_isMaximal.out.1
  · exact h

lemma jacobson_eq_augIdeal : Ring.jacobson A = augIdeal := by
  have := augIdeal_isMaximal
  refine le_antisymm (Ring.jacobson_le_of_isMaximal augIdeal) ?_
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact le_sInf fun J hJ => (eq_augIdeal_of_isMaximal J hJ).ge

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
