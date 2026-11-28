module

public import DartLean.Slop.FPF.FPFSimpleTop
public import DartLean.Slop.FPF.FPFSemiregularBiregular

/-! # A relative trace obstruction over a regular Jacobson top

An essential, avoiding lift image with local fixers forces a nonzero radical ideal whose
nonzero elements all have non-finitely-generated reduced left annihilators.
-/

@[expose] public section

namespace DartLean.FPFRelativeCoherentDefect

open MulOpposite

universe u

variable {R : Type u} [Ring R]

local notation "B" => R ⧸ Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

/-- The largest two-sided ideal contained in a right ideal. -/
def rightCore (S : Ideal Rᵐᵒᵖ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ d : R, op (d * x) ∈ S}
    (fun d => by simp)
    (fun hx hy d => by simpa [mul_add] using S.add_mem (hx d) (hy d))
    (fun hx d => by simpa [mul_neg] using S.neg_mem (hx d))
    (fun {x y} hy d => by simpa [mul_assoc] using hy (d * x))
    (fun {x y} hx d => by
      rw [← mul_assoc, op_mul]
      exact S.mul_mem_left _ (hx d))

@[simp]
theorem mem_rightCore {S : Ideal Rᵐᵒᵖ} {x : R} :
    x ∈ rightCore S ↔ ∀ d : R, op (d * x) ∈ S := by simp [rightCore]

/-- If the reduction of the left annihilator of a right ideal kills some nonzero left ideal
of the Jacobson top, right FPF gives a nonzero element in its two-sided core. -/
theorem exists_ne_zero_mem_rightCore (hfpf : P_79.right R) (S : Ideal Rᵐᵒᵖ)
    (I : Ideal B) {w : B} (hwI : w ∈ I) (hw : w ≠ 0)
    (hann : ∀ a : R, (∀ s : R, op s ∈ S → a * s = 0) → ∀ z ∈ I, π a * z = 0) :
    ∃ x ∈ rightCore S, x ≠ 0 := by
  by_contra hcore
  have hfaith : FaithfulSMul Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ S) := ⟨fun {a b} hab => by
    have hx : a.unop - b.unop ∈ rightCore S := mem_rightCore.mpr fun d => by
      have h := hab (Submodule.Quotient.mk (op d))
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
      rw [mul_sub, op_sub, op_mul, op_mul]
      exact h
    apply unop_injective
    apply sub_eq_zero.mp
    by_contra hz
    exact hcore ⟨_, hx, hz⟩⟩
  obtain ⟨n, f, hf⟩ := hfpf (Rᵐᵒᵖ ⧸ S) inferInstance hfaith
  let χ : Rᵐᵒᵖ →+ B :=
    { toFun := fun a => π a.unop * w
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul] }
  have hdual (g : (Rᵐᵒᵖ ⧸ S) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (m : Rᵐᵒᵖ ⧸ S) : χ (g m) = 0 := by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective S m
    let a := (g (Submodule.Quotient.mk 1)).unop
    have ha (s : R) (hs : op s ∈ S) : a * s = 0 := by
      simpa [a] using congrArg unop (quotient_dual_one_ann S g hs)
    rw [quotient_dual_apply]
    change π (a * d.unop) * w = 0
    rw [map_mul, mul_assoc]
    exact hann a ha _ (I.mul_mem_left _ hwI)
  obtain ⟨v, hv⟩ := hf 1
  have hv0 : χ (f v) = 0 := by
    rw [← Finset.univ_sum_single v, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simpa using hdual (f ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ : Fin n => Rᵐᵒᵖ ⧸ S) i) (v i)
  rw [hv] at hv0
  exact hw (by simpa [χ] using hv0)

/-- Essentiality of the image inside the ideal ensures the required annihilation. -/
theorem mul_eq_zero_of_essential_image (hreg : IsVonNeumannRegular B)
    (S : Ideal Rᵐᵒᵖ) (I : TwoSidedIdeal B)
    (hess : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∃ s : R, op s ∈ S ∧ π s = v * b ∧ v * b ≠ 0)
    (a : R) (ha : ∀ s : R, op s ∈ S → a * s = 0) (z : B) (hz : z ∈ I) : π a * z = 0 := by
  by_contra haz
  obtain ⟨b, hb⟩ := hreg (π a * z)
  let v := z * b * (π a * z)
  have hvI : v ∈ I := I.mul_mem_right _ _ (I.mul_mem_right _ _ hz)
  have hav : π a * v = π a * z := by
    rw [show π a * v = π a * z * b * (π a * z) by dsimp [v]; noncomm_ring, ← hb]
  have hv0 : v ≠ 0 := fun h => haz (by rw [← hav, h, mul_zero])
  obtain ⟨d, s, hs, hsπ, hvd⟩ := hess v hvI hv0
  have has : π a * π s = 0 := by rw [← map_mul, ha s hs, map_zero]
  have hvfix : z * b * (π a * v) = v := by rw [hav]
  apply hvd
  calc
    v * d = z * b * (π a * (v * d)) := by rw [← mul_assoc (π a), ← mul_assoc, hvfix]
    _ = 0 := by rw [← hsπ, has, mul_zero]

/-- Each nonzero core element individually has a non-finitely-generated reduced
left annihilator. -/
theorem not_fg_reduced_annihilator_of_mem_core (hreg : IsVonNeumannRegular B)
    (S : Ideal Rᵐᵒᵖ) (I : TwoSidedIdeal B)
    (hsub : ∀ s : R, op s ∈ S → π s ∈ I)
    (hfix : ∀ y : R, op y ∈ S → ∃ F : R, op F ∈ S ∧ F * y = y)
    (havoid : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∀ s : R, op s ∈ S → π s ≠ b * v)
    {x : R} (hx : x ∈ rightCore S) (hx0 : x ≠ 0) :
    ¬ (Ideal.map π (LinearMap.ker (LinearMap.mulRight R x))).FG := by
  let K : Ideal R := LinearMap.ker (LinearMap.mulRight R x)
  have hmemK (a : R) : a ∈ K ↔ a * x = 0 := by simp [K]
  intro hfg
  obtain ⟨p, hp, hKp⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (K.map π) hfg
  have hleft (v : B) (hvI : v ∈ I) (hv : v ≠ 0) :
      ∃ b : B, b * v ≠ 0 ∧ b * v ∈ K.map π := by
    obtain ⟨b, hb⟩ := havoid v hvI hv
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (b * v)
    obtain ⟨F, hFS, hFx⟩ := hfix (t * x) (mem_rightCore.mp hx t)
    refine ⟨(1 - π F) * b, ?_, ?_⟩
    · rw [mul_assoc, sub_mul, one_mul]
      intro hz
      apply hb (F * t) ?_ (by rw [map_mul, ht]; exact (sub_eq_zero.mp hz).symm)
      rw [op_mul]
      exact S.mul_mem_left _ hFS
    · rw [mul_assoc, ← ht, ← map_one π, ← map_sub, ← map_mul]
      exact Ideal.mem_map_of_mem π ((hmemK _).mpr (by
        rw [mul_assoc, sub_mul, one_mul, hFx, sub_self]))
  have hspan (v : B) (hv : v ∈ I) : v ∈ K.map π := by
    have hz : v * (1 - p) = 0 := by
      by_contra hz
      obtain ⟨b, hb0, hbK⟩ := hleft (v * (1 - p)) (I.mul_mem_right _ _ hv) hz
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hKp ▸ hbK)
      apply hb0
      calc
        _ = (b * (v * (1 - p))) * (1 - p) := by
          rw [mul_assoc b, mul_assoc v, hp.one_sub.eq]
        _ = 0 := by rw [← hd, mul_assoc, mul_sub, mul_one, hp.eq, sub_self, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    exact hKp.symm ▸ Ideal.mem_span_singleton'.mpr ⟨v, hz.symm⟩
  obtain ⟨F, hFS, hFx⟩ := hfix x (by simpa using mem_rightCore.mp hx 1)
  obtain ⟨a, haK, haπ⟩ :=
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp (hspan _ (hsub F hFS))
  have hJ : F - a ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, haπ, sub_self]
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson hJ
  have hz : (↑u : R) * x = 0 := by
    rw [hu, sub_mul, sub_mul, one_mul, hFx, (hmemK _).mp haK, sub_zero, sub_self]
  exact hx0 ((Units.mul_right_eq_zero u).mp hz)

/-- The annihilator condition suffices for a nonzero radical core whose nonzero elements
have non-finitely-generated reduced left annihilators. -/
theorem exists_bad_radical_ideal_of_annihilator (hreg : IsVonNeumannRegular B) (hfpf : P_79.right R)
    (S : Ideal Rᵐᵒᵖ) (I : TwoSidedIdeal B) (hne : ∃ w ∈ I, w ≠ 0)
    (hsub : ∀ s : R, op s ∈ S → π s ∈ I)
    (hann : ∀ a : R, (∀ s : R, op s ∈ S → a * s = 0) → ∀ z ∈ I, π a * z = 0)
    (hfix : ∀ y : R, op y ∈ S → ∃ F : R, op F ∈ S ∧ F * y = y)
    (havoid : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∀ s : R, op s ∈ S → π s ≠ b * v) :
    ∃ K : TwoSidedIdeal R, (∃ x ∈ K, x ≠ 0) ∧ (∀ x ∈ K, x ∈ Ring.jacobson R) ∧
      ∀ x ∈ K, x ≠ 0 → ¬ (Ideal.map π (LinearMap.ker (LinearMap.mulRight R x))).FG := by
  obtain ⟨w, hwI, hw⟩ := hne
  refine ⟨rightCore S, exists_ne_zero_mem_rightCore hfpf S I.asIdeal hwI hw hann, ?_, ?_⟩
  · intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    by_contra hz
    have hxI : π x ∈ I := hsub x (by simpa using mem_rightCore.mp hx 1)
    obtain ⟨b, hb⟩ := havoid (π x) hxI hz
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective b
    exact hb (d * x) (mem_rightCore.mp hx d) (by rw [map_mul, hd])
  · exact fun x hx hx0 => not_fg_reduced_annihilator_of_mem_core hreg S I hsub hfix havoid hx hx0

/-- An essential, avoiding image with local fixers forces a nonzero radical ideal
whose nonzero elements have non-finitely-generated reduced left annihilators. -/
theorem exists_bad_radical_ideal (hreg : IsVonNeumannRegular B) (hfpf : P_79.right R)
    (S : Ideal Rᵐᵒᵖ) (I : TwoSidedIdeal B) (hne : ∃ w ∈ I, w ≠ 0)
    (hsub : ∀ s : R, op s ∈ S → π s ∈ I)
    (hess : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∃ s : R, op s ∈ S ∧ π s = v * b ∧ v * b ≠ 0)
    (hfix : ∀ y : R, op y ∈ S → ∃ F : R, op F ∈ S ∧ F * y = y)
    (havoid : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∀ s : R, op s ∈ S → π s ≠ b * v) :
    ∃ K : TwoSidedIdeal R, (∃ x ∈ K, x ≠ 0) ∧ (∀ x ∈ K, x ∈ Ring.jacobson R) ∧
      ∀ x ∈ K, x ≠ 0 → ¬ (Ideal.map π (LinearMap.ker (LinearMap.mulRight R x))).FG :=
  exists_bad_radical_ideal_of_annihilator hreg hfpf S I hne hsub
    (mul_eq_zero_of_essential_image hreg S I hess) hfix havoid

/-- It suffices that each nonzero radical ideal contain one nonzero element with
finitely generated reduced left annihilator. -/
theorem false_of_good_radical_ideals (hreg : IsVonNeumannRegular B) (hfpf : P_79.right R)
    (hgood : ∀ K : TwoSidedIdeal R, (∃ x ∈ K, x ≠ 0) → (∀ x ∈ K, x ∈ Ring.jacobson R) →
      ∃ x ∈ K, x ≠ 0 ∧ (Ideal.map π (LinearMap.ker (LinearMap.mulRight R x))).FG)
    (S : Ideal Rᵐᵒᵖ) (I : TwoSidedIdeal B) (hne : ∃ w ∈ I, w ≠ 0)
    (hsub : ∀ s : R, op s ∈ S → π s ∈ I)
    (hess : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∃ s : R, op s ∈ S ∧ π s = v * b ∧ v * b ≠ 0)
    (hfix : ∀ y : R, op y ∈ S → ∃ F : R, op F ∈ S ∧ F * y = y)
    (havoid : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∀ s : R, op s ∈ S → π s ≠ b * v) : False := by
  obtain ⟨K, K0, hKJ, hbad⟩ := exists_bad_radical_ideal hreg hfpf S I hne hsub hess hfix havoid
  obtain ⟨x, hxK, hx0, hxfg⟩ := hgood K K0 hKJ
  exact hbad x hxK hx0 hxfg

/-- Left coherence provides the reduced annihilator condition on every nonzero radical ideal. -/
theorem false_of_coherent (hreg : IsVonNeumannRegular B) (hfpf : P_79.right R)
    (hcoh : P_87.left R) (S : Ideal Rᵐᵒᵖ) (I : TwoSidedIdeal B) (hne : ∃ w ∈ I, w ≠ 0)
    (hsub : ∀ s : R, op s ∈ S → π s ∈ I)
    (hess : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∃ s : R, op s ∈ S ∧ π s = v * b ∧ v * b ≠ 0)
    (hfix : ∀ y : R, op y ∈ S → ∃ F : R, op F ∈ S ∧ F * y = y)
    (havoid : ∀ v ∈ I, v ≠ 0 → ∃ b : B, ∀ s : R, op s ∈ S → π s ≠ b * v) : False :=
  false_of_good_radical_ideals hreg hfpf
    (fun _ ⟨x, hx, hx0⟩ _ => ⟨x, hx, hx0, Ideal.FG.map (FPFSimpleTop.fg_ker_mulRight_of_P_87 hcoh x) π⟩)
    S I hne hsub hess hfix havoid

end DartLean.FPFRelativeCoherentDefect
