module

public import DartLean.Slop.RingTheorems.T_100136
public import DartLean.Slop.Injectivity.SimpleInjective

@[expose] public section

/-! # Nonsingular simple-injective rings with essential socle are semiprime

Multiplication by a nonzero member of a simple left ideal gives an isomorphism from a
left ideal disjoint from its annihilator. Simple-injectivity extends the inverse, so the
simple ideal has a nonzero idempotent. Essentiality of the socle then gives semiprimeness
and transfers the essential socle to the opposite side.

The idempotent argument is the left-handed version of the mininjectivity argument in
Nicholson and Yousif, *Mininjective rings*, Lemma 5.1.
No published source for the full implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

private theorem exists_idempotent_of_simple_left_ideal
    (hns : P_73.left R) (hsi : P_107.left R) (L : Ideal R) (hL : IsSimpleModule R L) :
    ∃ e ∈ L, IsIdempotentElem e ∧ e ≠ 0 := by
  have := hL
  obtain ⟨x, hx, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (isSimpleModule_iff_isAtom.mp hL).1
  have hn : ¬ IsEssential (leftAnnihilator ({x} : Set R)) := fun h => hx0 (hns x h)
  unfold IsEssential at hn
  push Not at hn
  obtain ⟨K, hK, hdis⟩ := hn
  let F : K →ₗ[R] L := ((LinearMap.mulRight R x).comp K.subtype).codRestrict L
    fun y => L.mul_mem_left y hx
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro y hy
    have hz : (y : R) * x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    have hmem : (y : R) ∈ leftAnnihilator {x} ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hz, y.property⟩
    rw [hdis, Submodule.mem_bot] at hmem
    simpa only [Submodule.mem_bot] using (Subtype.ext hmem : y = 0)
  have hF0 : F ≠ 0 := by
    obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    intro h
    apply hk0
    have he : (⟨k, hk⟩ : K) = 0 := hF (by simp [h])
    exact congrArg Subtype.val he
  let E : K ≃ₗ[R] L := LinearEquiv.ofBijective F ⟨hF, LinearMap.surjective_of_ne_zero hF0⟩
  let inv : L →ₗ[R] R := K.subtype.comp E.symm.toLinearMap
  obtain ⟨y, hy⟩ := (extends_iff_eq_mulRight inv).mp (extends_of_isSimpleModule hsi hL inv)
  have hxy : x * y * x = x := by
    rw [← hy x hx]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)
  refine ⟨y * x, L.mul_mem_left _ hx, ?_, ?_⟩
  · change y * x * (y * x) = y * x
    rw [mul_assoc, ← mul_assoc x, hxy]
  · intro h
    rw [mul_assoc, h, mul_zero] at hxy
    exact hx0 hxy.symm

private theorem semiprime_of_nonsingular_simpleInjective_essentialSocle
    (hns : P_73.left R) (hsi : P_107.left R) (hess : P_101.left R) : P_11 R := by
  intro x hx
  by_contra hx0
  let I : Ideal R := Ring.socle R ⊓ Ideal.span {x}
  have hI : I ≠ ⊥ := hess _ (by simpa using hx0)
  have : IsSemisimpleModule R I :=
    IsSemisimpleModule.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  obtain h | ⟨L, hLI, hL⟩ := IsSemisimpleModule.eq_bot_or_exists_simple_le I
  · exact hI h
  obtain ⟨e, heL, he, he0⟩ := exists_idempotent_of_simple_left_ideal hns hsi L hL
  obtain ⟨a, hae⟩ := Ideal.mem_span_singleton'.mp (hLI heL).2
  apply he0
  calc e = (a * x) * (a * x) := by rw [hae, he.eq]
    _ = a * (x * a * x) := by noncomm_ring
    _ = 0 := by rw [hx a, mul_zero]

@[dart_ring_theorem]
theorem T_101755 : P_73.left R ∧ P_107.left R ∧ P_101.left R → P_11 R ∧ P_101.right R := by
  rintro ⟨hns, hsi, hess⟩
  have hsp := semiprime_of_nonsingular_simpleInjective_essentialSocle hns hsi hess
  exact ⟨hsp, T_100136Aux.P_101_right_of_P_101_left hsp hess⟩

/-- The right-handed form. -/
theorem T_101755_mirror :
    P_73.right R ∧ P_107.right R ∧ P_101.right R → P_11 R ∧ P_101.left R := by
  intro h
  obtain ⟨hsp, hess⟩ := T_101755 (R := Rᵐᵒᵖ) h
  exact ⟨(P_11.symmetric_iff R).mpr hsp, (P_101.left_iff_right_op R).mpr hess⟩

end DartLean
