module

public import DartLean.Slop.Injectivity.ChattersKhuri
public import DartLean.Slop.PI.PIRowenCenter

@[expose] public section

/-! # A semiprime PI ring is left cononsingular

**Theorem** (`PIRowen.isLeftCononsingular`; W. S. Martindale III, *On semiprime P.I. rings*,
Proc. Amer. Math. Soc. **40** (1973) 365–369, Theorem 3). Let `R` be a semiprime PI ring and `L`
a left ideal with zero right annihilator. Then `L` contains an ideal `U` with `r(U) = 0`, so `L`
is essential.

Martindale applies Rowen's theorem (every nonzero ideal of a semiprime PI ring meets the centre,
`PIRowen.exists_mem_center`) to the ring `L`, which has no unit. Here it is applied to the
idealizer `B = {b | L b ⊆ L}` instead. `B` is a unital subring of `R`, it contains `L` as a
two-sided ideal, and it is semiprime when `r(L) = 0` (`P_11_idealizer`).

Main declarations:
* `PIRowen.idealizer` — the idealizer of a left ideal, as a `Subring`;
* `PIRowen.P_11_idealizer` — it is semiprime when `r(L) = 0`;
* `PIRowen.mem_center_of_commute` — Martindale's Lemma 1: an element of `L` commuting with all of
  `L` is central in `R` (`R` semiprime);
* `PIRowen.exists_mem_center_inf` — a nonzero ideal `V` of `R` meets `L ∩ Z(R)` nontrivially;
* `PIRowen.isLeftCononsingular`.
-/

universe u

namespace DartLean

namespace PIRowen

variable {R : Type u} [Ring R]

/-- The **idealizer** `{b | L b ⊆ L}` of a left ideal `L`: the largest subring of `R` in which `L`
is a two-sided ideal. -/
def idealizer (L : Ideal R) : Subring R where
  carrier := {b | ∀ x ∈ L, x * b ∈ L}
  one_mem' x hx := by rwa [mul_one]
  mul_mem' {a b} ha hb x hx := by rw [← mul_assoc]; exact hb _ (ha x hx)
  zero_mem' x _ := by rw [mul_zero]; exact L.zero_mem
  add_mem' {a b} ha hb x hx := by rw [mul_add]; exact L.add_mem (ha x hx) (hb x hx)
  neg_mem' {a} ha x hx := by rw [mul_neg]; exact L.neg_mem (ha x hx)

theorem mem_idealizer {L : Ideal R} {b : R} : b ∈ idealizer L ↔ ∀ x ∈ L, x * b ∈ L := Iff.rfl

theorem le_idealizer {L : Ideal R} {x : R} (hx : x ∈ L) : x ∈ idealizer L :=
  fun y _ => L.mul_mem_left y hx

/-- The idealizer of a left ideal with zero right annihilator in a semiprime ring is semiprime. -/
theorem P_11_idealizer (h11 : P_11 R) {L : Ideal R} (hL : ∀ a : R, (∀ x ∈ L, x * a = 0) → a = 0) :
    P_11 (idealizer L) := by
  rintro ⟨a, ha⟩ h
  refine Subtype.ext (hL a fun x hx => h11 _ fun r => ?_)
  have := congrArg Subtype.val (h ⟨r * x, le_idealizer (L.mul_mem_left r hx)⟩)
  simp only [Subring.coe_mul, Subring.coe_zero] at this
  calc x * a * r * (x * a) = x * (a * (r * x) * a) := by noncomm_ring
    _ = 0 := by rw [this, mul_zero]

/-- **Martindale's Lemma 1** (left-handed): in a semiprime ring, an element of a left ideal `L`
commuting with every element of `L` is central. -/
theorem mem_center_of_commute (h11 : P_11 R) {L : Ideal R} {c : R} (hc : c ∈ L)
    (hcomm : ∀ x ∈ L, c * x = x * c) : c ∈ Subring.center R := by
  refine Subring.mem_center_iff.mpr fun x => ?_
  rw [← sub_eq_zero]
  refine h11 _ fun r => ?_
  have h1 := hcomm _ (L.mul_mem_left (r * x) hc)
  have h2 := hcomm _ (L.mul_mem_left r hc)
  have h3 := hcomm _ (L.mul_mem_left (x * r * x) hc)
  have h4 := hcomm _ (L.mul_mem_left (x * r) hc)
  calc (x * c - c * x) * r * (x * c - c * x)
      = x * (c * (r * x * c)) - x * (c * (r * c)) * x - c * (x * r * x * c)
        + c * (x * r * c) * x := by noncomm_ring
    _ = 0 := by rw [h1, h2, h3, h4]; noncomm_ring

/-- **Martindale's key step** (proof of Theorem 3): in a semiprime PI ring, a nonzero ideal `V`
meets `L ∩ Z(R)` nontrivially when the left ideal `L` has zero right annihilator. Rowen's theorem
is applied to the idealizer of `L`. -/
theorem exists_mem_center_inf (h11 : P_11 R) (h51 : P_51 R) {L : Ideal R}
    (hL : ∀ a : R, (∀ x ∈ L, x * a = 0) → a = 0) {V : TwoSidedIdeal R} (hV : V ≠ ⊥) :
    ∃ c ∈ V, c ∈ L ∧ c ≠ 0 ∧ c ∈ Subring.center R := by
  -- `V ∩ L ≠ 0`
  obtain ⟨y, hyV, hyL, hy0⟩ : ∃ y ∈ V, y ∈ L ∧ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hvV, hv0⟩ : ∃ v ∈ V, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hV (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot R).mpr (h x hx))
    refine hv0 (hL v fun x hx => h11 _ fun r => ?_)
    have : v * r * x = 0 :=
      hcon _ (V.mul_mem_right _ _ (V.mul_mem_right _ _ hvV)) (L.mul_mem_left _ hx)
    calc x * v * r * (x * v) = x * (v * r * x) * v := by noncomm_ring
      _ = 0 := by rw [this, mul_zero, zero_mul]
  -- the ideal `V ∩ L` of the idealizer
  set B := idealizer L
  let A : TwoSidedIdeal B := TwoSidedIdeal.mk' {b : B | (b : R) ∈ V ∧ (b : R) ∈ L}
    ⟨V.zero_mem, L.zero_mem⟩
    (fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, L.add_mem ha.2 hb.2⟩)
    (fun {a} ha => ⟨V.neg_mem ha.1, L.neg_mem ha.2⟩)
    (fun {a b} hb => ⟨V.mul_mem_left _ _ hb.1, L.mul_mem_left _ hb.2⟩)
    (fun {a b} ha => ⟨V.mul_mem_right _ _ ha.1, b.property _ ha.2⟩)
  have hA : A ≠ ⊥ := by
    intro h
    have : (⟨y, le_idealizer hyL⟩ : B) ∈ A := by
      simp only [A, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      exact ⟨hyV, hyL⟩
    rw [h, TwoSidedIdeal.mem_bot] at this
    exact hy0 (congrArg Subtype.val this)
  obtain ⟨⟨c, hcB⟩, hcA, hc0, hcZ⟩ := exists_mem_center (P_11_idealizer h11 hL)
    (DartLean.PICentralSimple.P_51_of_injective B.subtype Subtype.val_injective h51) hA
  simp only [A, TwoSidedIdeal.mem_mk'] at hcA
  refine ⟨c, hcA.1, hcA.2, fun h => hc0 (Subtype.ext h), ?_⟩
  refine mem_center_of_commute h11 hcA.2 fun x hx => ?_
  have := congrArg Subtype.val
    ((Subring.mem_center_iff.mp hcZ) (⟨x, le_idealizer hx⟩ : B))
  exact this.symm

/-- **A semiprime PI ring is left cononsingular** (W. S. Martindale III, *On semiprime P.I.
rings*, Proc. Amer. Math. Soc. **40** (1973) 365–369, Theorem 3): a left ideal `L` with zero right
annihilator is essential. The ideal `U = {u | u R ⊆ L} ⊆ L` has `r(U) = 0`: otherwise
`exists_mem_center_inf` gives a central `c ≠ 0` in `r(U) ∩ L`, so `c ∈ U` and `c² = 0`. Then
`U K ⊆ L ∩ K` for every left ideal `K`. -/
theorem isLeftCononsingular (h11 : P_11 R) (h51 : P_51 R) :
    ChattersKhuri.IsLeftCononsingular R := by
  intro L hL
  -- the right annihilator of `U = {u | u R ⊆ L}` is zero
  have hU : ∀ v : R, (∀ u : R, (∀ r, u * r ∈ L) → u * v = 0) → v = 0 := by
    intro v hv
    let V : TwoSidedIdeal R := TwoSidedIdeal.mk' {y | ∀ u : R, (∀ r, u * r ∈ L) → u * y = 0}
      (fun u _ => mul_zero u)
      (fun {a b} ha hb u hu => by rw [mul_add, ha u hu, hb u hu, add_zero])
      (fun {a} ha u hu => by rw [mul_neg, ha u hu, neg_zero])
      (fun {a b} hb u hu => by
        rw [← mul_assoc]
        exact hb _ fun r => by rw [mul_assoc]; exact hu _)
      (fun {a b} ha u hu => by rw [← mul_assoc, ha u hu, zero_mul])
    by_contra hv0
    have hV : V ≠ ⊥ := by
      intro h
      have : v ∈ V := by
        simp only [V, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
        exact hv
      rw [h, TwoSidedIdeal.mem_bot] at this
      exact hv0 this
    obtain ⟨c, hcV, hcL, hc0, hcZ⟩ := exists_mem_center_inf h11 h51 hL hV
    simp only [V, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hcV
    have hcU : ∀ r, c * r ∈ L := fun r => by
      rw [← (Subring.mem_center_iff.mp hcZ) r]; exact L.mul_mem_left r hcL
    have hcc : c * c = 0 := hcV c hcU
    refine hc0 (h11 c fun r => ?_)
    rw [← (Subring.mem_center_iff.mp hcZ) r, mul_assoc, hcc, mul_zero]
  intro K hK hLK
  refine hK (eq_bot_iff.mpr fun k hk => (Submodule.mem_bot R).mpr (hU k fun u hu => ?_))
  have : u * k ∈ L ⊓ K := ⟨hu k, K.smul_mem u hk⟩
  rw [hLK] at this
  exact (Submodule.mem_bot R).mp this

end PIRowen

end DartLean
