module

public import DartLean.Slop.RingTheorems.T_254
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

/-! # Semiprime left Noetherian rings with finite right uniform dimension are right Ore

The semiprime half of the `PIRPrimaryOre` result (left PIR ∧ finite right uniform dimension ⟹
right Ore), and the input "`R ⧸ P(R)` is right Ore" of its non-semiprime half.

* `not_strictAnti_of_isClosedSubmodule`: finite uniform dimension ⟹ **DCC on closed submodules**
  (the descending companion of `not_strictMono_of_isClosedSubmodule`).  From `A (n+1) < A n` and
  closedness of `A (n+1)` pick a nonzero `Cₙ ≤ A n` with `Cₙ ⊓ A (n+1) = 0`; by induction
  `(C₀ ⊔ ⋯ ⊔ Cₙ₋₁) ⊓ A n = 0`, so the `Cₙ` are independent.
* `wellFoundedGT_rightAnnihilator`: a left nonsingular ring of finite left uniform dimension has
  **ACC on right annihilators**.  Left annihilators are closed (`isClosedSubmodule_leftAnnihilator`),
  so they satisfy DCC, and `X ↦ l(X)` reverses inclusion between right annihilators faithfully
  (`r(l(r(X))) = r(X)`).
* `P_94_right_of_semiprime`: a **semiprime left Noetherian ring with finite right uniform
  dimension is right Ore**.  Semiprime + left Noetherian gives left nonsingular (Mewborn–Winton)
  and finite left uniform dimension, hence ACC on right annihilators; with finite right uniform
  dimension that is right Goldie, and Goldie's theorem (`T_254` at `Rᵐᵒᵖ`) gives right Ore.
-/

namespace DartLean.PIRFudOre

universe u

section Closed

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Finite uniform dimension ⟹ DCC on closed submodules.**  There is no strictly decreasing
`ℕ`-chain of closed submodules in a module of finite uniform dimension. -/
theorem not_strictAnti_of_isClosedSubmodule (hdim : HasFiniteUniformDimension R M)
    {A : ℕ → Submodule R M} (hclosed : ∀ n, IsClosedSubmodule (A n)) (hA : StrictAnti A) :
    False := by
  classical
  choose C hCle hC0 hCdisj using fun n =>
    (hclosed (n + 1)).exists_disjoint_of_lt (hA (Nat.lt_succ_self n))
  have key : ∀ n, Disjoint ((Finset.range n).sup C) (A n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, Submodule.disjoint_def]
      intro y hy hyA
      obtain ⟨c, hc, s, hs, rfl⟩ := Submodule.mem_sup.mp hy
      have hsA : s ∈ A n := by
        have hsub : s = (c + s) - c := by abel
        rw [hsub]
        exact sub_mem (hA.antitone (Nat.le_succ n) hyA) (hCle n hc)
      have hs0 : s = 0 := Submodule.disjoint_def.mp ih s hs hsA
      subst hs0
      rw [add_zero] at hyA ⊢
      exact Submodule.disjoint_def.mp (hCdisj n) c hyA hc
  exact hdim ⟨C, hC0, iSupIndep_nat_of_disjoint_sup_range C fun n =>
    ((key n).mono_right (hCle n)).symm⟩

end Closed

section Ann

variable {R : Type u} [Ring R]

/-- **ACC on right annihilators** for a left nonsingular ring of finite left uniform dimension,
stated as ACC on the left annihilators of `Rᵐᵒᵖ`. -/
theorem wellFoundedGT_rightAnnihilator (hdim : HasFiniteUniformDimension R R)
    (hns : IsLeftNonsingular R) :
    WellFoundedGT {I : Ideal Rᵐᵒᵖ // ∃ X : Set Rᵐᵒᵖ, I = leftAnnihilator X} := by
  refine wellFoundedGT_of_forall_not_strictMono fun f hf => ?_
  let A : ℕ → Ideal R := fun n =>
    leftAnnihilator (MulOpposite.unop '' ((f n : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ))
  have hback : ∀ n (y : Rᵐᵒᵖ), y ∈ (f n : Ideal Rᵐᵒᵖ) ↔ ∀ a ∈ A n, a * y.unop = 0 := by
    intro n y
    refine ⟨fun hy a ha => ha _ ⟨y, hy, rfl⟩, fun h => ?_⟩
    obtain ⟨X, hX⟩ := (f n).property
    rw [hX, mem_leftAnnihilator]
    intro x hx
    have hxA : x.unop ∈ A n := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hX, SetLike.mem_coe, mem_leftAnnihilator] at hz
      have := congrArg MulOpposite.unop (hz x hx)
      simpa using this
    have := h _ hxA
    apply MulOpposite.unop_injective
    simpa using this
  refine not_strictAnti_of_isClosedSubmodule hdim (A := A)
    (fun n => isClosedSubmodule_leftAnnihilator hns _) fun a b hab => ?_
  have hle : A b ≤ A a := leftAnnihilator_antitone (Set.image_mono (hf hab).le)
  refine lt_of_le_of_ne hle fun heq => (hf hab).ne ?_
  apply Subtype.ext
  ext y
  rw [hback a y, hback b y, heq]

/-- **A semiprime left Noetherian ring with finite right uniform dimension is right Ore.** -/
theorem P_94_right_of_semiprime [IsNoetherianRing R] (hsemi : P_11 R) (h85 : P_85.right R) :
    P_94.right R := by
  have hwf : WellFoundedGT (Submodule R R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  have hns : IsLeftNonsingular R := Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance
  have hacc := wellFoundedGT_rightAnnihilator (hasFiniteUniformDimension_of_wellFoundedGT hwf) hns
  exact (RingProperty.right_iff_left_op R).mpr
    (T_254 (R := Rᵐᵒᵖ) ⟨⟨h85, hacc⟩, (P_11.symmetric_iff R).mp hsemi⟩)

end Ann

end DartLean.PIRFudOre
