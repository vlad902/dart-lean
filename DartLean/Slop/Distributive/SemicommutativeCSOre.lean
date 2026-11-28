module

public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.RingTheorems.T_100908
public import DartLean.RingProperties.P_32.Def
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Ore multipliers in semicommutative distributive extending rings

The four annihilator supports of an exact pair partition the ring into pieces where one
of the candidates \(e,c,e+c\) is regular.
-/

namespace DartLean.SemicommutativeCSOre

open MulOpposite

variable {R : Type*} [Ring R]

private theorem center_comm (f : Subring.center R) (x : R) :
    (f : R) * x = x * f :=
  ((Subring.mem_center_iff.mp f.property) x).symm

/-- An essential central summand extension of a right ideal. -/
structure Hull (I : Ideal Rᵐᵒᵖ) where
  support : Subring.center R
  idem : IsIdempotentElem support
  fixes : ∀ x ∈ I, (support : R) * x.unop = x.unop
  meets : ∀ z : R, (support : R) * z = z → z ≠ 0 → ∃ t : R, op (z * t) ∈ I ∧ z * t ≠ 0

private theorem exists_hull (hd : P_104.right R) (hcs : P_110.right R) (I : Ideal Rᵐᵒᵖ) :
    Nonempty (Hull I) := by
  obtain ⟨f, hf, hfix, hmeet⟩ := T_100901.exists_idempotent_of_P_110_right hcs I
  have hf' : IsIdempotentElem (op f) := by
    change op (f * f) = op f
    rw [hf.eq]
  have hcentral : f ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro x
    have h := DistributiveHelpers.idem_comm (R := Rᵐᵒᵖ) hd hf' (op x)
    simpa only [unop_mul, unop_op] using congrArg unop h
  exact ⟨⟨⟨f, hcentral⟩, Subtype.ext hf.eq, hfix, hmeet⟩⟩

private theorem Hull.mul_eq_zero {I J : Ideal Rᵐᵒᵖ} (f : Hull I) (g : Hull J)
    (h : ∀ z ∈ I, z ∈ J → z = 0) : f.support * g.support = 0 := by
  apply Subtype.ext
  change (f.support : R) * (g.support : R) = 0
  let z := (f.support : R) * (g.support : R)
  change z = 0
  by_contra hz
  have hf : (f.support : R) * z = z := by
    rw [← mul_assoc]
    exact congrArg (fun t : R => t * (g.support : R)) (congrArg Subtype.val f.idem.eq)
  have hg : (g.support : R) * z = z := by
    rw [center_comm g.support z]
    change (f.support : R) * (g.support : R) * (g.support : R) = z
    rw [mul_assoc, show (g.support : R) * (g.support : R) = g.support from
      congrArg Subtype.val g.idem.eq]
  obtain ⟨t, ht, ht0⟩ := f.meets z hf hz
  obtain ⟨u, hu, hu0⟩ := g.meets (z * t) (by rw [← mul_assoc, hg]) ht0
  have hI : op (z * t * u) ∈ I := by
    rw [op_mul]
    exact I.mul_mem_left (op u) ht
  exact hu0 (by simpa only [unop_op, unop_zero] using congrArg unop (h _ hI hu))

private theorem Hull.component_eq_zero {I : Ideal Rᵐᵒᵖ} (f : Hull I) (h : Subring.center R)
    (hh : h * f.support = 0) {x : R} (hx : op ((h : R) * x) ∈ I) : (h : R) * x = 0 := by
  have he : (f.support : R) * (h : R) = 0 := by
    rw [center_comm f.support]
    exact congrArg Subtype.val hh
  have hfix : (f.support : R) * ((h : R) * x) = (h : R) * x :=
    f.fixes _ hx
  rw [← mul_assoc, he, zero_mul] at hfix
  exact hfix.symm

/-- The left annihilator of an element, viewed as a right ideal when insertion holds. -/
def leftKernel (a : R) (hclosed : ∀ x t : R, x * a = 0 → x * t * a = 0) :
    Ideal Rᵐᵒᵖ where
  carrier := {x | x.unop * a = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x.unop + y.unop) * a = 0
    rw [add_mul, hx, hy, zero_add]
  smul_mem' c x hx := by
    change (x.unop * c.unop) * a = 0
    exact hclosed _ _ hx

@[simp] private theorem op_mem_leftKernel {a x : R}
    {hclosed : ∀ y t : R, y * a = 0 → y * t * a = 0} :
    op x ∈ leftKernel a hclosed ↔ x * a = 0 := Iff.rfl

@[simp] private theorem op_mem_rightKernel {a x : R} :
    op x ∈ leftAnnihilator {op a} ↔ a * x = 0 := by
  rw [mem_leftAnnihilator_singleton]
  exact ⟨fun h => by simpa using congrArg unop h, fun h => by simpa using congrArg op h⟩

private theorem mul_idem {C : Type*} [CommRing C] {a b : C}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) : IsIdempotentElem (a * b) := by
  change (a * b) * (a * b) = a * b
  rw [mul_mul_mul_comm, ha.eq, hb.eq]

private def Hull.sup {I J : Ideal Rᵐᵒᵖ} (f : Hull I) (g : Hull J) : Hull (I ⊔ J) := by
  let h := 1 - (1 - f.support) * (1 - g.support)
  have h_idem : IsIdempotentElem h := (mul_idem f.idem.one_sub g.idem.one_sub).one_sub
  have hf : h * f.support = f.support := by
    dsimp [h]
    linear_combination (1 - g.support) * f.idem.eq
  have hg : h * g.support = g.support := by
    dsimp [h]
    linear_combination (1 - f.support) * g.idem.eq
  refine ⟨h, h_idem, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    change (h : R) * (y.unop + z.unop) = y.unop + z.unop
    rw [mul_add, ← f.fixes _ hy, ← g.fixes _ hz]
    simp only [← mul_assoc, ← Subring.coe_mul, hf, hg]
  · intro x hx hx0
    by_cases hf0 : (f.support : R) * x = 0
    · have hxg : (g.support : R) * x = x := by
        have hh : (h : R) = (f.support : R) + g.support - (g.support : R) * f.support := by
          change (↑h : R) = ↑(f.support + g.support - g.support * f.support)
          congr 1
          dsimp [h]
          ring
        rw [hh, sub_mul, add_mul, mul_assoc, hf0, mul_zero, zero_add, sub_zero] at hx
        exact hx
      obtain ⟨t, ht, ht0⟩ := g.meets x hxg hx0
      exact ⟨t, (show J ≤ I ⊔ J from le_sup_right) ht, ht0⟩
    · obtain ⟨t, ht, ht0⟩ := f.meets ((f.support : R) * x) (by
        rw [← mul_assoc, ← Subring.coe_mul, f.idem.eq]) hf0
      refine ⟨(f.support : R) * t, (show I ≤ I ⊔ J from le_sup_left) ?_, ?_⟩
      · rwa [← mul_assoc, ← center_comm f.support x]
      · rwa [← mul_assoc, ← center_comm f.support x]

private theorem finite_span_hull
    (hp : ∀ z : R, Nonempty (Hull (TwoSidedIdeal.span ({z} : Set R)).asIdealOpposite))
    (s : Finset R) : Nonempty (Hull (TwoSidedIdeal.span (s : Set R)).asIdealOpposite) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : TwoSidedIdeal.span (↑(∅ : Finset R) : Set R) = ⊥ := by
      exact le_antisymm (TwoSidedIdeal.span_le.mpr (by simp)) bot_le
    rw [hempty]
    refine ⟨⟨0, by simp [IsIdempotentElem], ?_, ?_⟩⟩
    · intro x hx
      have hx0 := TwoSidedIdeal.mem_asIdealOpposite.mp hx
      have : x.unop = 0 := by simpa using hx0
      simp [this]
    · intro x hx hx0
      exact (hx0 (by simpa using hx.symm)).elim
  | @insert z s _ ih =>
    have hinsert : TwoSidedIdeal.span (↑(insert z s) : Set R) =
        TwoSidedIdeal.span ({z} : Set R) ⊔ TwoSidedIdeal.span (s : Set R) := by
      apply le_antisymm
      · apply TwoSidedIdeal.span_le.mpr
        intro x hx
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        exact hx.elim (fun h => TwoSidedIdeal.mem_sup_left
          (TwoSidedIdeal.subset_span (Set.mem_singleton_iff.mpr h)))
          (fun h => TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span h))
      · apply sup_le
        · apply TwoSidedIdeal.span_mono
          simp
        · apply TwoSidedIdeal.span_mono
          simp only [Finset.coe_insert]
          exact Set.subset_insert _ _
    rw [hinsert]
    have hsup (I J : TwoSidedIdeal R) :
        (I ⊔ J).asIdealOpposite = I.asIdealOpposite ⊔ J.asIdealOpposite := by
      ext x
      rw [TwoSidedIdeal.mem_asIdealOpposite, TwoSidedIdeal.mem_sup, Submodule.mem_sup]
      constructor
      · rintro ⟨y, hy, z, hz, h⟩
        exact ⟨op y, TwoSidedIdeal.mem_asIdealOpposite.mpr hy,
          op z, TwoSidedIdeal.mem_asIdealOpposite.mpr hz,
          by simpa only [op_add, op_unop] using congrArg op h⟩
      · rintro ⟨y, hy, z, hz, h⟩
        exact ⟨y.unop, TwoSidedIdeal.mem_asIdealOpposite.mp hy,
          z.unop, TwoSidedIdeal.mem_asIdealOpposite.mp hz,
          by simpa only [unop_add] using congrArg unop h⟩
    rw [hsup]
    obtain ⟨f⟩ := hp z
    obtain ⟨g⟩ := ih
    exact ⟨f.sup g⟩

private structure Partition {C : Type*} [CommRing C] (r₁ l₁ r₂ l₂ : C) where
  first : C
  second : C
  third : C
  total : first + second + third = 1
  idem₁ : IsIdempotentElem first
  idem₂ : IsIdempotentElem second
  idem₃ : IsIdempotentElem third
  orth₁₂ : first * second = 0
  orth₁₃ : first * third = 0
  orth₂₃ : second * third = 0
  right₁ : first * r₁ = 0
  left₁ : first * l₁ = 0
  right₂ : second * r₂ = 0
  left₂ : second * l₂ = 0
  cross : third = r₁ * l₂ + l₁ * r₂

private theorem exists_partition {C : Type*} [CommRing C] (r₁ l₁ r₂ l₂ : C)
    (hr₁ : IsIdempotentElem r₁) (hl₁ : IsIdempotentElem l₁)
    (hr₂ : IsIdempotentElem r₂) (hl₂ : IsIdempotentElem l₂)
    (hr₁₂ : r₁ * r₂ = 0) (hl₁₂ : l₁ * l₂ = 0) :
    Nonempty (Partition r₁ l₁ r₂ l₂) := by
  let b₁ := 1 - (1 - r₁) * (1 - l₁)
  let b₂ := 1 - (1 - r₂) * (1 - l₂)
  have hb₁ : IsIdempotentElem b₁ := (mul_idem hr₁.one_sub hl₁.one_sub).one_sub
  have hb₂ : IsIdempotentElem b₂ := (mul_idem hr₂.one_sub hl₂.one_sub).one_sub
  have horth₁ : (1 - b₁) * b₁ = 0 := by rw [sub_mul, one_mul, hb₁.eq, sub_self]
  have horth₂ : (1 - b₂) * b₂ = 0 := by rw [sub_mul, one_mul, hb₂.eq, sub_self]
  have hcross : b₁ * b₂ = r₁ * l₂ + l₁ * r₂ := by
    dsimp [b₁, b₂]
    linear_combination (1 - l₁ - l₂) * hr₁₂ + (1 - r₁) * (1 - r₂) * hl₁₂
  refine ⟨⟨1 - b₁, b₁ * (1 - b₂), b₁ * b₂, by ring,
    hb₁.one_sub, mul_idem hb₁ hb₂.one_sub, mul_idem hb₁ hb₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcross⟩⟩
  · rw [← mul_assoc, horth₁, zero_mul]
  · rw [← mul_assoc, horth₁, zero_mul]
  · calc
      b₁ * (1 - b₂) * (b₁ * b₂) = (b₁ * b₁) * ((1 - b₂) * b₂) := by ring
      _ = 0 := by rw [horth₂, mul_zero]
  · dsimp [b₁]
    linear_combination -(1 - l₁) * hr₁.eq
  · dsimp [b₁]
    linear_combination -(1 - r₁) * hl₁.eq
  · rw [mul_assoc]
    suffices (1 - b₂) * r₂ = 0 by rw [this, mul_zero]
    dsimp [b₂]
    linear_combination -(1 - l₂) * hr₂.eq
  · rw [mul_assoc]
    suffices (1 - b₂) * l₂ = 0 by rw [this, mul_zero]
    dsimp [b₂]
    linear_combination -(1 - r₂) * hl₂.eq

private theorem mul_piece (h k : Subring.center R) (x : R) :
    (h : R) * (x * k) = x * ((h * k : Subring.center R) : R) := by
  rw [← mul_assoc, center_comm h x, mul_assoc]
  rfl

private theorem Hull.eq_zero_of_mul {I : Ideal Rᵐᵒᵖ} (hull : Hull I) {z : R}
    (hfix : (hull.support : R) * z = z) (hkill : ∀ t : R, op (z * t) ∈ I → z * t = 0) :
    z = 0 := by
  by_contra hz
  obtain ⟨t, ht, ht0⟩ := hull.meets z hfix hz
  exact ht0 (hkill t ht)

/-- Four central summand extensions suffice to find a regular right combination. -/
theorem regular_combination_of_hulls (hsc : P_32 R) (e c : R)
    (r₁ : Hull (leftAnnihilator {op e})) (r₂ : Hull (leftAnnihilator {op c}))
    (l₁ : Hull (leftKernel e (fun x t hx => hsc x e hx t)))
    (l₂ : Hull (leftKernel c (fun x t hx => hsc x c hx t)))
    (hr : ∀ x : R, e * x = 0 → c * x = 0 → x = 0)
    (hl : ∀ x : R, x * e = 0 → x * c = 0 → x = 0) :
    ∃ u v : R, e * u + c * v ∈ nonZeroDivisors R := by
  have hr₁₂ := r₁.mul_eq_zero r₂ (by
    intro z h₁ h₂
    apply unop_injective
    exact hr z.unop (op_mem_rightKernel.mp h₁) (op_mem_rightKernel.mp h₂))
  have hl₁₂ := l₁.mul_eq_zero l₂ (by
    intro z h₁ h₂
    apply unop_injective
    exact hl z.unop h₁ h₂)
  obtain ⟨p⟩ := exists_partition r₁.support l₁.support r₂.support l₂.support
    r₁.idem l₁.idem r₂.idem l₂.idem hr₁₂ hl₁₂
  have fix_left (f g : Subring.center R) (hf : IsIdempotentElem f) (x : R) :
      (f : R) * (((f * g : Subring.center R) : R) * x) = ((f * g : Subring.center R) : R) * x := by
    simp only [Subring.coe_mul, ← mul_assoc, show (f : R) * (f : R) = f from
      congrArg Subtype.val hf.eq]
  have fix_right (f g : Subring.center R) (hg : IsIdempotentElem g) (x : R) :
      (g : R) * (((f * g : Subring.center R) : R) * x) = ((f * g : Subring.center R) : R) * x := by
    rw [mul_comm f g]
    exact fix_left g f hg x
  have cross_regular (a b : R) (ra : Hull (leftAnnihilator {op a}))
      (lb : Hull (leftKernel b (fun x t hx => hsc x b hx t)))
      (hrr : ∀ x : R, a * x = 0 → b * x = 0 → x = 0)
      (hll : ∀ x : R, x * a = 0 → x * b = 0 → x = 0) (x : R) :
      let z := ((ra.support * lb.support : Subring.center R) : R) * x
      ((a + b) * z = 0 → z = 0) ∧ (z * (a + b) = 0 → z = 0) := by
    dsimp only
    let z := ((ra.support * lb.support : Subring.center R) : R) * x
    refine ⟨fun hz => ra.eq_zero_of_mul (fix_left _ _ ra.idem x) ?_,
      fun hz => lb.eq_zero_of_mul (fix_right _ _ lb.idem x) ?_⟩
    · intro t ht
      have ha := op_mem_rightKernel.mp ht
      have hb : (a + b) * (z * t) = 0 := by rw [← mul_assoc, hz, zero_mul]
      rw [add_mul, ha, zero_add] at hb
      exact hrr _ ha hb
    · intro t ht
      have hb := op_mem_leftKernel.mp ht
      have ha := hsc z (a + b) hz t
      rw [mul_add, hb, add_zero] at ha
      exact hll _ ha hb
  let f := r₁.support * l₂.support
  let g := l₁.support * r₂.support
  have hf : f * p.third = f := by
    rw [p.cross, mul_add, (mul_idem r₁.idem l₂.idem).eq]
    have hfg : f * g = 0 := by
      dsimp [f, g]
      linear_combination (l₂.support * l₁.support) * hr₁₂
    rw [hfg, add_zero]
  have hg : g * p.third = g := by
    rw [p.cross, mul_add, (mul_idem l₁.idem r₂.idem).eq]
    have hgf : g * f = 0 := by
      dsimp [g, f]
      linear_combination (l₁.support * l₂.support) * hr₁₂
    rw [hgf, zero_add]
  have restrict (k : Subring.center R) (hk : k * p.third = k) (x : R) :
      (k : R) * ((p.third : R) * x) = (k : R) * x := by
    rw [← mul_assoc, ← Subring.coe_mul, hk]
  have right_cross (x : R) (hx : (e + c) * ((p.third : R) * x) = 0) :
      (p.third : R) * x = 0 := by
    have project (k : Subring.center R) (hk : k * p.third = k) :
        (e + c) * ((k : R) * x) = 0 := by
      have h := congrArg (fun z : R => (k : R) * z) hx
      rwa [← mul_assoc, center_comm k (e + c), mul_assoc, restrict k hk, mul_zero] at h
    have h₁ := (cross_regular e c r₁ l₂ hr hl x).1 (project f hf)
    have h₂ := (cross_regular c e r₂ l₁ (fun x hc he => hr x he hc)
      (fun x hc he => hl x he hc) x).1
      (by simpa only [add_comm c e, mul_comm r₂.support l₁.support] using project g hg)
    rw [p.cross, Subring.coe_add, add_mul, h₁,
      show ((l₁.support * r₂.support : Subring.center R) : R) * x = 0 from
        by simpa only [mul_comm l₁.support r₂.support] using h₂, zero_add]
  have left_cross (x : R) (hx : ((p.third : R) * x) * (e + c) = 0) :
      (p.third : R) * x = 0 := by
    have project (k : Subring.center R) (hk : k * p.third = k) :
        ((k : R) * x) * (e + c) = 0 := by
      have h := congrArg (fun z : R => (k : R) * z) hx
      rwa [← mul_assoc, restrict k hk, mul_zero] at h
    have h₁ := (cross_regular e c r₁ l₂ hr hl x).2 (project f hf)
    have h₂ := (cross_regular c e r₂ l₁ (fun x hc he => hr x he hc)
      (fun x hc he => hl x he hc) x).2
      (by simpa only [add_comm c e, mul_comm r₂.support l₁.support] using project g hg)
    rw [p.cross, Subring.coe_add, add_mul, h₁,
      show ((l₁.support * r₂.support : Subring.center R) : R) * x = 0 from
        by simpa only [mul_comm l₁.support r₂.support] using h₂, zero_add]
  let d := e * (p.first : R) + c * (p.second : R) + (e + c) * (p.third : R)
  have h₁ : (p.first : R) * d = e * (p.first : R) := by
    simp only [d, mul_add, mul_piece, p.idem₁.eq, p.orth₁₂, p.orth₁₃, Subring.coe_zero,
      mul_zero, add_zero]
  have h₂ : (p.second : R) * d = c * (p.second : R) := by
    have h₂₁ : p.second * p.first = 0 := by rw [mul_comm, p.orth₁₂]
    simp only [d, mul_add, mul_piece, h₂₁, p.idem₂.eq, p.orth₂₃, Subring.coe_zero,
      mul_zero, zero_add, add_zero]
  have h₃ : (p.third : R) * d = (e + c) * (p.third : R) := by
    have h₃₁ : p.third * p.first = 0 := by rw [mul_comm, p.orth₁₃]
    have h₃₂ : p.third * p.second = 0 := by rw [mul_comm, p.orth₂₃]
    simp only [d, mul_add, mul_piece, h₃₁, h₃₂, p.idem₃.eq, Subring.coe_zero, mul_zero, zero_add]
  have hzero (x : R) (hx₁ : (p.first : R) * x = 0) (hx₂ : (p.second : R) * x = 0)
      (hx₃ : (p.third : R) * x = 0) : x = 0 := by
    have ht : (p.first : R) + (p.second : R) + (p.third : R) = 1 :=
      congrArg Subtype.val p.total
    rw [← one_mul x, ← ht, add_mul, add_mul, hx₁, hx₂, hx₃, add_zero, add_zero]
  have hdreg : d ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro x hx
      have project (f : Subring.center R) (a : R) (h : (f : R) * d = a * f) :
          a * ((f : R) * x) = 0 := by
        rw [← mul_assoc, ← h, mul_assoc, hx, mul_zero]
      exact hzero x
        (r₁.component_eq_zero p.first p.right₁ (op_mem_rightKernel.mpr (project p.first e h₁)))
        (r₂.component_eq_zero p.second p.right₂ (op_mem_rightKernel.mpr (project p.second c h₂)))
        (right_cross x (project p.third (e + c) h₃))
    · intro x hx
      have project (f : Subring.center R) (a : R) (h : (f : R) * d = a * f) :
          ((f : R) * x) * a = 0 := by
        have h' : d * (f : R) = (f : R) * a := by
          rw [← center_comm f d, h, center_comm f a]
        rw [center_comm f x, mul_assoc, ← h', ← mul_assoc, hx, zero_mul]
      exact hzero x
        (l₁.component_eq_zero p.first p.left₁ (op_mem_leftKernel.mpr (project p.first e h₁)))
        (l₂.component_eq_zero p.second p.left₂ (op_mem_leftKernel.mpr (project p.second c h₂)))
        (left_cross x (project p.third (e + c) h₃))
  exact ⟨(p.first : R) + p.third, (p.second : R) + p.third, by
    convert hdreg using 1
    dsimp [d]
    noncomm_ring⟩

/-- An exact right Stephenson split with the four supported annihilators of its two candidates. -/
structure SupportedSplit (hsc : P_32 R) (a s : R) where
  e : R
  b : R
  c : R
  mul_eq : a * e = s * b
  complement_eq : s * (1 - e) = a * c
  rightE : Hull (leftAnnihilator {op e})
  rightC : Hull (leftAnnihilator {op c})
  leftE : Hull (leftKernel e (fun x t hx => hsc x e hx t))
  leftC : Hull (leftKernel c (fun x t hx => hsc x c hx t))

/-- It suffices to have one four-supported split for each right Ore equation. -/
theorem right_of_supported_splits (hsc : P_32 R)
    (hsplits : ∀ a s : R, s ∈ nonZeroDivisors R → Nonempty (SupportedSplit hsc a s)) :
    P_94.right R := by
  refine SerialOre.P_94_left_of_forall_exists (R := Rᵐᵒᵖ) fun a' s' hs' => ?_
  let a := a'.unop
  let s := s'.unop
  have hs : s ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff] at hs' ⊢
    exact ⟨fun x hx => op_injective (hs'.2 (op x) (by simpa [s] using congrArg op hx)),
      fun x hx => op_injective (hs'.1 (op x) (by simpa [s] using congrArg op hx))⟩
  obtain ⟨pair⟩ := hsplits a s hs
  let e := pair.e
  let c := pair.c
  have he : a * e = s * pair.b := pair.mul_eq
  have hc : s * (1 - e) = a * c := pair.complement_eq
  have hsplit : s = s * e + a * c := by rw [← hc, mul_sub, mul_one]; abel
  obtain ⟨u, v, hreg⟩ := regular_combination_of_hulls hsc e c pair.rightE pair.rightC pair.leftE pair.leftC
    (fun x he0 hc0 => (mem_nonZeroDivisors_iff.mp hs).1 x (by
      rw [hsplit, add_mul, mul_assoc, mul_assoc, he0, hc0, mul_zero, mul_zero, add_zero]))
    (fun x he0 hc0 => (mem_nonZeroDivisors_iff.mp hs).2 x (by
      rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc, hsc _ _ he0, hsc _ _ hc0, add_zero]))
  have hEq : a * (e * u + c * v) = s * (pair.b * u + (1 - e) * v) := by
    simp only [mul_add, ← mul_assoc, he, ← hc]
  rw [mem_nonZeroDivisors_iff] at hreg
  refine ⟨op (e * u + c * v), mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩,
    op (pair.b * u + (1 - e) * v), ?_⟩
  · intro x hx
    exact unop_injective (hreg.2 x.unop (by simpa using congrArg unop hx))
  · intro x hx
    exact unop_injective (hreg.1 x.unop (by simpa using congrArg unop hx))
  · exact unop_injective (by simpa [a, s] using hEq)

/-- Right distributivity produces the exact split, so it suffices to support the two
annihilator orientations of each element. -/
theorem right_of_annihilator_hulls (hd : P_104.right R) (hsc : P_32 R)
    (hr : ∀ e : R, Nonempty (Hull (leftAnnihilator {op e})))
    (hl : ∀ e : R, Nonempty (Hull (leftKernel e (fun x t hx => hsc x e hx t)))) :
    P_94.right R := by
  refine right_of_supported_splits hsc fun a s _ => ?_
  obtain ⟨e', b', c', he', hc'⟩ := DistributiveHelpers.exists_stephenson hd (op a) (op s)
  obtain ⟨re⟩ := hr e'.unop
  obtain ⟨rc⟩ := hr c'.unop
  obtain ⟨le⟩ := hl e'.unop
  obtain ⟨lc⟩ := hl c'.unop
  exact ⟨⟨e'.unop, b'.unop, c'.unop,
    by simpa only [unop_op, unop_mul] using congrArg unop he',
    by simpa only [unop_op, unop_mul, unop_sub, unop_one] using congrArg unop hc',
    re, rc, le, lc⟩⟩

/-- Principal two-sided ideals with essential central extensions suffice when both
annihilator orientations are finitely generated as two-sided ideals. -/
theorem right_of_principal_two_sided_hulls (hd : P_104.right R) (hsc : P_32 R)
    (hp : ∀ z : R, Nonempty (Hull (TwoSidedIdeal.span ({z} : Set R)).asIdealOpposite))
    (hr : ∀ e : R, ∃ s : Finset R,
      leftAnnihilator {op e} = (TwoSidedIdeal.span (s : Set R)).asIdealOpposite)
    (hl : ∀ e : R, ∃ s : Finset R,
      leftKernel e (fun x t hx => hsc x e hx t) = (TwoSidedIdeal.span (s : Set R)).asIdealOpposite) :
    P_94.right R := by
  refine right_of_annihilator_hulls hd hsc ?_ ?_
  · intro e
    obtain ⟨s, hs⟩ := hr e
    rw [hs]
    exact finite_span_hull hp s
  · intro e
    obtain ⟨s, hs⟩ := hl e
    rw [hs]
    exact finite_span_hull hp s

private theorem right_of_right_cs (hd : P_104.right R) (hsc : P_32 R) (hcs : P_110.right R) :
    P_94.right R :=
  right_of_annihilator_hulls hd hsc
    (fun e => exists_hull hd hcs (leftAnnihilator {op e}))
    (fun e => exists_hull hd hcs (leftKernel e (fun x t hx => hsc x e hx t)))

/-- A right distributive semicommutative ring that is CS on either side is right Ore. -/
theorem right_of_cs (hd : P_104.right R) (hsc : P_32 R)
    (hcs : P_110.left R ∨ P_110.right R) : P_94.right R :=
  right_of_right_cs hd hsc (hcs.elim (fun h => T_100908_mirror ⟨hd, h⟩) id)

end DartLean.SemicommutativeCSOre
