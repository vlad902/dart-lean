module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingTheorems.T_201

@[expose] public section

namespace DartLean

/-! # Opposite-side duality and FI-injectivity imply the Ikeda–Nakayama condition

FI-injectivity extends the cyclic-image map `ta + i ↦ tz` when `z`
annihilates the preimage of `I` under right multiplication by `a`. In
particular, that preimage inherits zero right annihilator from `I`. This
shows that left ideals with zero right annihilator are closed under
intersection. Opposite-side duality then recovers the sum of two right
annihilators from its left annihilator.

The preimage identity is the ring case of Sumioka–Tokashiki, *On simple-injective
modules*, Lemmas 1–2. No published source for the rule is known. -/

variable {R : Type*} [Ring R]

private theorem exists_mul_of_colon (hfi : P_108.left R) (I : Ideal R) (a z : R)
    (hz : ∀ t : R, t * a ∈ I → t * z = 0) :
    ∃ c : R, (∀ i ∈ I, i * c = 0) ∧ a * c = z := by
  let π := LinearMap.mulRight R a ∘ₗ LinearMap.fst R R I +
    I.subtype ∘ₗ LinearMap.snd R R I
  let ψ := LinearMap.mulRight R z ∘ₗ LinearMap.fst R R I
  have hπ (t : R × I) : π t = t.1 * a + t.2 := rfl
  have hψ (t : R × I) : ψ t = t.1 * z := rfl
  have hker : LinearMap.ker π ≤ LinearMap.ker ψ := by
    intro t ht
    rw [LinearMap.mem_ker, hπ] at ht
    rw [LinearMap.mem_ker, hψ]
    exact hz _ (eq_neg_of_add_eq_zero_left ht ▸ I.neg_mem t.2.property)
  let f : LinearMap.range π →ₗ[R] R :=
    (LinearMap.ker π).liftQ ψ hker ∘ₗ π.quotKerEquivRange.symm.toLinearMap
  have hf (t : R × I) : f ⟨π t, LinearMap.mem_range_self π t⟩ = ψ t := by
    simp [f]
  have hrange : LinearMap.range f = Ideal.span {z} := by
    rw [← range_mulRight z]
    ext x
    constructor
    · rintro ⟨⟨_, ⟨t, rfl⟩⟩, rfl⟩
      exact ⟨t.1, hf t |>.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨π (t, 0), LinearMap.mem_range_self π (t, 0)⟩, hf (t, 0)⟩
  obtain ⟨g, hg⟩ := hfi _ f (hrange ▸ (Submodule.fg_span_singleton z))
  have hgc (t : R × I) : π t * g 1 = t.1 * z := by
    have := (hg _ (LinearMap.mem_range_self π t)).trans (hf t)
    rw [eq_mulRight_one g, LinearMap.mulRight_apply] at this
    exact this.trans (hψ t)
  exact ⟨g 1, fun i hi => by simpa [hπ] using hgc (0, ⟨i, hi⟩),
    by simpa [hπ] using hgc (1, 0)⟩

private theorem eq_zero_of_annihilates_inf (hfi : P_108.left R) (I J : Ideal R)
    (hI : ∀ z : R, (∀ t ∈ I, t * z = 0) → z = 0)
    (hJ : ∀ z : R, (∀ t ∈ J, t * z = 0) → z = 0)
    (z : R) (hz : ∀ t ∈ I ⊓ J, t * z = 0) : z = 0 := by
  apply hI
  intro t ht
  obtain ⟨c, hc, htc⟩ := exists_mul_of_colon hfi J t (t * z) (fun s hs => by
    rw [← mul_assoc]
    exact hz _ ⟨I.mul_mem_left _ ht, hs⟩)
  rw [← htc, hJ c hc, mul_zero]

private theorem isIN_of_fiInjective_of_rightDual (hfi : P_108.left R) (hdual : P_91.right R) :
    P_106.left R := by
  intro B C a
  refine ⟨fun ha => ?_, ?_⟩
  · have hm : a ∈ rightAnnihilator (B : Set R) ⊔ rightAnnihilator (C : Set R) := by
      apply (T_201.rl_eq hdual _ _).mp
      intro y hy
      let F := LinearMap.mulRight R y
      let I := Submodule.comap F B
      let J := Submodule.comap F C
      have hI : ∀ z : R, (∀ t ∈ I, t * z = 0) → z = 0 := by
        intro z hz
        obtain ⟨c, hc, rfl⟩ := exists_mul_of_colon hfi B y z hz
        exact hy c (Submodule.mem_sup_left (show c ∈ rightAnnihilator (B : Set R) from hc))
      have hJ : ∀ z : R, (∀ t ∈ J, t * z = 0) → z = 0 := by
        intro z hz
        obtain ⟨c, hc, rfl⟩ := exists_mul_of_colon hfi C y z hz
        exact hy c (Submodule.mem_sup_right (show c ∈ rightAnnihilator (C : Set R) from hc))
      exact eq_zero_of_annihilates_inf hfi I J hI hJ (y * a)
        (fun t ht => by rw [← mul_assoc]; exact ha _ ht)
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hm
    exact ⟨b, c, hb, hc, hbc.symm⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

/-- Left dual and right FI-injective rings are right Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_101684 : P_91.left R ∧ P_108.right R → P_106.right R :=
  fun ⟨hd, hf⟩ => isIN_of_fiInjective_of_rightDual hf (RingProperty.right_op_of_left R hd)

theorem T_101684_mirror : P_91.right R ∧ P_108.left R → P_106.left R :=
  fun ⟨hd, hf⟩ => isIN_of_fiInjective_of_rightDual hf hd

end DartLean
