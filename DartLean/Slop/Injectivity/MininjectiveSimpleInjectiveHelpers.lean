module

public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Products.PiSocle

@[expose] public section

universe u

namespace DartLean

/-! # Mininjective rings: factors of products, and dual rings

Two elementary facts about left mininjective rings.

* `MinInjSIHelpers.P_179_left_of_pi` — left mininjectivity passes to a factor of an arbitrary
  product (the factor `B i` sits inside `∏ B j` as the atom-preserving ideal `singleI i`; compare
  `MP_100001_P_179` for two factors and `MP_6_P_179` for the converse direction).
* `MinInjSIHelpers.P_107_left_of_P_91_left_of_P_179_left` — a left mininjective ring in which every
  left ideal is a left annihilator of its right annihilator (DART's `P_91`, read on the left) is
  left simple-injective.  If `f : I → R` has simple image, `K = ker f` is a left annihilator, so
  `t ∈ I ∖ K` admits `y ∈ r(K)` with `t y ≠ 0`; then `R t y` is a minimal left ideal with
  `l(t y) ⊆ l(f t)`, left mininjectivity gives `f t = t y d`, and `f = (· y d)` on `I = K + R t`.
-/

namespace MinInjSIHelpers

open PiSocle

section Pi

variable {ι : Type u} {B : ι → Type u} [∀ i, Ring (B i)]

/-- **Left mininjectivity passes to a factor of a product.** -/
theorem P_179_left_of_pi (h : P_179.left (∀ j, B j)) (i : ι) : P_179.left (B i) := by
  classical
  intro T hT f
  let K' : Ideal (∀ j, B j) := singleI i T
  let f' : K' →ₗ[∀ j, B j] ∀ j, B j :=
    { toFun := fun x => Pi.single i (f ⟨x.val i, x.property.1⟩)
      map_add' := fun x y => by
        rw [← Pi.single_add]
        congr 1
        rw [← map_add]
        rfl
      map_smul' := fun r x => by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.single_eq_same, RingHom.id_apply, smul_eq_mul, Pi.mul_apply]
          rw [← smul_eq_mul, ← map_smul]
          rfl
        · simp [Pi.single_eq_of_ne hj] }
  obtain ⟨g, hg⟩ := h K' (isAtom_singleI hT) f'
  refine ⟨LinearMap.mulRight (B i) (g 1 i), fun x hx => ?_⟩
  have hmem : (Pi.single i x : ∀ j, B j) ∈ K' := by
    refine ⟨by simpa using hx, fun j hj => by simp [Pi.single_eq_of_ne hj]⟩
  have := congrFun (hg _ hmem) i
  have h1 : g (Pi.single i x) = (Pi.single i x) * g 1 := by
    have := congrArg (fun m : (∀ j, B j) →ₗ[∀ j, B j] ∀ j, B j => m (Pi.single i x))
      (eq_mulRight_one g)
    simpa using this
  rw [h1] at this
  simp only [f', LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, Pi.mul_apply] at this
  simpa using this

end Pi

section Dual

variable {R : Type u} [Ring R]

/-- A left mininjective ring in which every left ideal is a left annihilator
(`P_91.left`) is left simple-injective. -/
theorem P_107_left_of_P_91_left (h91 : P_91.left R) (hmi : P_179.left R) : P_107.left R := by
  rw [P_107_left_iff]
  intro I f hs
  have hsat : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hs
  -- the kernel as an ideal of `R`
  let B : Ideal R := Submodule.map I.subtype (LinearMap.ker f)
  have hB : ∀ x : R, x ∈ B ↔ ∃ hx : x ∈ I, f ⟨x, hx⟩ = 0 := by
    intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, by simpa using hz⟩
    · rintro ⟨hx, h0⟩
      exact ⟨⟨x, hx⟩, by simpa using h0, rfl⟩
  by_cases hf : ∀ z : I, f z = 0
  · exact ⟨0, fun x hx => by simp [hf ⟨x, hx⟩]⟩
  push Not at hf
  obtain ⟨t, ht⟩ := hf
  -- key: images of nonzero elements generate
  have key : ∀ u : I, f u ≠ 0 → ∀ x : I, ∃ r : R, f x = r * f u ∧ (x : R) - r * u ∈ B := by
    intro u hu x
    have hle : Ideal.span {f u} ≤ LinearMap.range f :=
      (Ideal.span_singleton_le_iff_mem _).2 ⟨u, rfl⟩
    have heq : Ideal.span {f u} = LinearMap.range f :=
      (hsat.le_iff.1 hle).resolve_left fun h0 => hu (Ideal.span_singleton_eq_bot.1 h0)
    have hx : f x ∈ Ideal.span {f u} := heq ▸ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hx
    refine ⟨r, hr.symm, (hB _).2 ⟨I.sub_mem x.property (I.mul_mem_left r u.property), ?_⟩⟩
    have : (⟨(x : R) - r * u, I.sub_mem x.property (I.mul_mem_left r u.property)⟩ : I) = x - r • u := rfl
    rw [this, map_sub, map_smul, smul_eq_mul, hr, sub_self]
  have htB : (t : R) ∉ B := fun hm => by
    obtain ⟨hx, h0⟩ := (hB _).1 hm
    exact ht h0
  have h91' := h91 B
  have : (t : R) ∉ {x : R | ∀ y : R, (∀ b ∈ B, b * y = 0) → x * y = 0} := by
    rw [h91']; exact htB
  simp only [Set.mem_ofPred_eq, not_forall] at this
  obtain ⟨y, hyB, hty⟩ := this
  have hty : (t : R) * y ≠ 0 := hty
  -- `R (t y)` is a minimal left ideal
  have hatom : IsAtom (Ideal.span ({(t : R) * y} : Set R)) := by
    refine ⟨fun h0 => hty (Ideal.span_singleton_eq_bot.1 h0), fun J hJ => ?_⟩
    by_contra hJ0
    obtain ⟨z, hzJ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hJ.le hzJ)
    have hrt : r * (t : R) ∈ I := I.mul_mem_left r t.property
    have hfu : f ⟨r * t, hrt⟩ ≠ 0 := fun h0 =>
      hz0 (by rw [← hr, ← mul_assoc]; exact hyB _ ((hB _).2 ⟨hrt, h0⟩))
    obtain ⟨s, -, hsB⟩ := key ⟨r * t, hrt⟩ hfu t
    have h1 : ((t : R) - s * (r * t)) * y = 0 := hyB _ hsB
    have h2 : (t : R) * y = s * z := by
      rw [← hr]
      have : (t : R) * y - s * (r * ((t : R) * y)) = 0 := by rw [← h1]; simp only [sub_mul, mul_assoc]
      exact sub_eq_zero.1 this
    exact hJ.not_ge ((Ideal.span_singleton_le_iff_mem _).2 (h2 ▸ J.mul_mem_left s hzJ))
  -- `l(t y) ⊆ l(f t)`
  have hann : ∀ x : R, x * ((t : R) * y) = 0 → x * f t = 0 := by
    intro x hx
    have hxt : x * (t : R) ∈ I := I.mul_mem_left x t.property
    by_contra hne
    have hfu : f ⟨x * t, hxt⟩ ≠ 0 := by
      intro h0
      apply hne
      have : f ⟨x * t, hxt⟩ = x * f t := by
        exact map_smul f x t
      rw [← this, h0]
    obtain ⟨s, -, hsB⟩ := key ⟨x * t, hxt⟩ hfu t
    have h1 : ((t : R) - s * (x * t)) * y = 0 := hyB _ hsB
    apply hty
    have : (t : R) * y = s * (x * (t * y)) := by
      have : (t : R) * y - s * (x * ((t : R) * y)) = 0 := by rw [← h1]; simp only [sub_mul, mul_assoc]
      exact sub_eq_zero.1 this
    exact this.trans (by rw [hx]; simp)
  obtain ⟨d, hd⟩ := P_179_left_iff_elementwise.1 hmi _ hatom (f t) hann
  refine ⟨y * d, fun x hx => ?_⟩
  obtain ⟨r, hr, hrB⟩ := key t ht ⟨x, hx⟩
  have h1 : ((x : R) - r * t) * y = 0 := hyB _ hrB
  have h2 : (x : R) * y = r * (t * y) := by
    have : (x : R) * y - r * ((t : R) * y) = 0 := by rw [← h1]; simp only [sub_mul, mul_assoc]
    exact sub_eq_zero.1 this
  rw [hr, hd]
  calc r * ((t : R) * y * d) = (r * ((t : R) * y)) * d := by simp only [mul_assoc]
    _ = (x * y) * d := by rw [h2]
    _ = x * (y * d) := by rw [mul_assoc]

end Dual

end MinInjSIHelpers

end DartLean
