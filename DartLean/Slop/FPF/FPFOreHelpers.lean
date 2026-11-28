module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

universe u

namespace DartLean

/-! # Left FPF rings of finite left uniform dimension: the right Ore condition

Left-handed engine of T_100738.

* `FPFOre.exists_mul_eq_mul` — **Faticoni 1988, Cor. 3.3(c), mirrored**: over a left FPF ring of
  finite left uniform dimension, the elements `s` with zero *left* annihilator satisfy the right
  Ore condition with denominators of the same kind: for every `r` there are `a, b` with
  `r a = s b` and `l(a) = 0`.  Proof: by Baer's criterion pick `q ∈ E = E(_R R)` with `s q = r`
  (extend `x s ↦ x r` from the left ideal `R s`).  The f.g. module `M = R + R q ⊆ E` contains `R`
  essentially, so by **Faticoni's Theorem 2.6** (`FPFDeltaStar.faticoni`) there is an embedding
  `θ : M ↪ R`; put `a = θ(1)`, `b = θ(q)`.  Then `r a = θ(r) = θ(s q) = s b`, and `x a = θ(x) = 0`
  forces `x = 0`.  (T. G. Faticoni, *Localization in finite dimensional FPF rings*, Pacific J.
  Math. 134 (1988) 79–99; there the proof goes through the semiperfect ring `End(E)`.)
* `FPFOre.mul_eq_zero_of_acc` — with the ACC on right annihilators (`P_89.right`), every element
  with zero left annihilator also has zero right annihilator: if `s y = 0`, take `N` with
  `r(sᴺ) = r(sᴺ⁺¹)` and write `y a = sᴺ b` (Ore, `l(a) = 0`); then `sᴺ⁺¹ b = s y a = 0`, so
  `y a = sᴺ b = 0` and `y = 0`.  (The mirror of Faticoni's "a left Ore set of right regular
  elements in a ring with the acc on left annihilators is a set of regular elements", proof of
  Cor. 4.7.)
* **`FPFOre.P_94_right_of_P_79_left`** — left FPF ∧ finite left uniform dimension ∧ ACC on right
  annihilators ⟹ right Ore (`P_94.right`).
-/

namespace FPFOre

open MulOpposite

variable {R : Type u} [Ring R]

/-- Over a left FPF ring of finite left uniform dimension, elements with zero left annihilator
satisfy the right Ore condition, with a denominator that again has zero left annihilator. -/
theorem exists_mul_eq_mul (h79 : P_79.{u}.left R) (h85 : P_85.left R) (r s : R)
    (hs : ∀ x : R, x * s = 0 → x = 0) :
    ∃ a b : R, (∀ x : R, x * a = 0 → x = 0) ∧ r * a = s * b := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have hι := hhull.injective_map
  have hι1 : ∀ x : R, x • ι 1 = ι x := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  -- `q ∈ E` with `s q = ι r`: extend `x s ↦ ι (x r)` from the left ideal `R s`.
  have hinj : Function.Injective (LinearMap.mulRight R s) := fun x y hxy => by
    rw [← sub_eq_zero]
    exact hs _ (by simpa [sub_mul, sub_eq_zero] using hxy)
  set e := LinearEquiv.ofInjective (LinearMap.mulRight R s) hinj
  obtain ⟨h, hh⟩ := hhull.injective_module.out (LinearMap.range (LinearMap.mulRight R s)).subtype
    Subtype.val_injective (ι ∘ₗ LinearMap.mulRight R r ∘ₗ (e.symm : _ →ₗ[R] R))
  set q := h 1
  have hes : e 1 = ⟨s, 1, by simp⟩ := Subtype.ext (by simp [e])
  have hsq : s • q = ι r := by
    have h1 := hh ⟨s, 1, by simp⟩
    rw [Submodule.subtype_apply] at h1
    rw [← map_smul, smul_eq_mul, mul_one, h1, ← hes]
    simp
  -- `M = ι R + R q` and the embedding `θ : M ↪ R` (Faticoni 2.6)
  set M : Submodule R E := LinearMap.range ι ⊔ Submodule.span R {q}
  have hιM : ∀ x : R, ι x ∈ M := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hqM : q ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)
  have : Module.Finite R M := by
    refine Module.Finite.iff_fg.mpr ?_
    refine Submodule.FG.sup ?_ (Submodule.fg_span_singleton q)
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := R)).map ι
  let j : R →ₗ[R] M := LinearMap.codRestrict M ι hιM
  have hj : Function.Injective j := fun x y hxy => hι (congrArg Subtype.val hxy)
  have hjess : IsEssential (LinearMap.range j) := by
    have hin : IsEssentialIn (LinearMap.range ι) M := by
      have := (isEssentialIn_top_iff.mpr hhull.essential_range).inf_of_le (le_top : M ≤ ⊤)
      rwa [inf_eq_right.mpr (le_sup_left : LinearMap.range ι ≤ M)] at this
    have hc := hin.isEssential_comap_subtype
    convert hc using 1
    ext ⟨m, hm⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  obtain ⟨θ, hθ⟩ := FPFDeltaStar.faticoni h79 h85 hj hjess
  refine ⟨θ (j 1), θ ⟨q, hqM⟩, ?_, ?_⟩
  · intro x hx
    apply hj
    apply hθ
    rw [map_zero]
    have hjx : j x = x • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hjx, map_smul, smul_eq_mul, hx, map_zero]
  · have hjr : j r = s • (⟨q, hqM⟩ : M) := Subtype.ext (by simp [j, hsq])
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, hjr, map_smul, smul_eq_mul]

/-- Products of elements with zero left annihilator have zero left annihilator. -/
theorem leftReg_pow {s : R} (hs : ∀ x : R, x * s = 0 → x = 0) :
    ∀ n : ℕ, ∀ x : R, x * s ^ n = 0 → x = 0
  | 0, x, hx => by simpa using hx
  | n + 1, x, hx => leftReg_pow hs n x (hs _ (by rw [mul_assoc, ← pow_succ]; exact hx))

/-- With the ACC on right annihilators (`P_89.right`), an element with zero left annihilator also
has zero right annihilator, as soon as the right Ore condition of `exists_mul_eq_mul` holds. -/
theorem mul_eq_zero_of_acc (h89 : P_89.right R)
    (hore : ∀ r s : R, (∀ x : R, x * s = 0 → x = 0) →
      ∃ a b : R, (∀ x : R, x * a = 0 → x = 0) ∧ r * a = s * b)
    {s : R} (hs : ∀ x : R, x * s = 0 → x = 0) {y : R} (hy : s * y = 0) : y = 0 := by
  -- the chain of right annihilators `r(sⁿ)`, as left annihilators in `Rᵐᵒᵖ`
  let f : ℕ → Set Rᵐᵒᵖ := fun n => {a | ∀ x ∈ ({op (s ^ n)} : Set Rᵐᵒᵖ), a * x = 0}
  have hf : ∀ n (a : Rᵐᵒᵖ), a ∈ f n ↔ s ^ n * a.unop = 0 := by
    intro n a
    simp only [f, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h; simpa using congrArg unop h
    · intro h; apply unop_injective; simpa using h
  obtain ⟨N, hN⟩ := h89 f (fun n => ⟨_, rfl⟩) (fun n a ha => by
    rw [hf] at ha ⊢
    rw [pow_succ', mul_assoc, ha, mul_zero])
  obtain ⟨a, b, ha, hab⟩ := hore y (s ^ N) (leftReg_pow hs N)
  have hb : s ^ (N + 1) * b = 0 := by
    rw [pow_succ', mul_assoc, ← hab, ← mul_assoc, hy, zero_mul]
  have hb' : s ^ N * b = 0 := by
    have := hN ((hf (N + 1) (op b)).mpr hb)
    exact (hf N (op b)).mp this
  exact ha y (by rw [hab, hb'])

/-- The one-sided Ore condition is the right Ore condition when elements with zero left
annihilator are regular. -/
theorem P_94_right_of_regular (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (hreg : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R) :
    P_94.right R := by
  have hore0 := exists_mul_eq_mul h79 h85
  have hore : ∀ (r s : R), s ∈ nonZeroDivisors R →
      ∃ a ∈ nonZeroDivisors R, ∃ b, r * a = s * b := by
    intro r s hs
    obtain ⟨a, b, ha, hab⟩ := hore0 r s (fun x hx => (mem_nonZeroDivisors_iff.mp hs).2 x hx)
    exact ⟨a, hreg a ha,
      b, hab⟩
  have hop : ∀ {x : Rᵐᵒᵖ}, x ∈ nonZeroDivisors Rᵐᵒᵖ ↔ x.unop ∈ nonZeroDivisors R := by
    intro x
    simp only [mem_nonZeroDivisors_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => op_injective (h2 (op y) (unop_injective (by simpa using hy))),
        fun y hy => op_injective (h1 (op y) (unop_injective (by simpa using hy)))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun y hy => unop_injective (h2 y.unop (op_injective (by simpa using hy))),
        fun y hy => unop_injective (h1 y.unop (op_injective (by simpa using hy)))⟩
  choose a ha b hab using hore
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : Rᵐᵒᵖ) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ op (b r.unop s.val.unop (hop.mp s.property))
    oreDenom := fun r s ↦ ⟨op (a r.unop s.val.unop (hop.mp s.property)),
      hop.mpr (ha r.unop s.val.unop (hop.mp s.property))⟩
    ore_eq := fun r s ↦ by
      apply unop_injective
      simp only [unop_mul, unop_op]
      exact hab r.unop s.val.unop (hop.mp s.property) }⟩

/-- **Left-handed core of T_100738**: a left FPF ring of finite left uniform dimension with the ACC
on right annihilators is right Ore. -/
theorem P_94_right_of_P_79_left (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : P_94.right R :=
  P_94_right_of_regular h79 h85 fun _ ha =>
    mem_nonZeroDivisors_iff.mpr ⟨fun _ => mul_eq_zero_of_acc h89 (exists_mul_eq_mul h79 h85) ha, ha⟩

end FPFOre

end DartLean
