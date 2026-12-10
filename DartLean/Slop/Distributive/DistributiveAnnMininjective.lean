module

public import DartLean.Slop.RingTheorems.T_101891
public import DartLean.Slop.RingTheorems.T_101011
public import DartLean.Slop.RingTheorems.T_178
public import DartLean.Slop.Injectivity.RightMininjectiveHelpers
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.Distributive.DistributiveCorner
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

universe u

namespace DartLean

/-! # Helpers for `T_101912`: left distributive with ACC on left annihilators ⟹ right mininjective

Proof outline (the distributive-module tools are Stephenson's
criterion, Tuganbaev, *Distributive Modules and Related Topics* (1999), 2.4, and its consequence
2.6: disjoint submodules of a distributive module admit no nonzero maps between them).

Let `R` be left distributive with ACC on left annihilators, `kR` a minimal right ideal and
`y` with `r(k) ⊆ r(y)`, `y ∉ Rk`.  Let `G = {g | k g = 0, l(g²) ⊆ l(g)}`.  For `g ∈ G`,
`K = l(g)` satisfies `K ∩ Rg = 0` and `K R g = 0` (by the Hom lemma `hom_zero`), and every
`z ∈ K` has `β ∈ K` with `β z = z`.  Hence in the two-sided ideal `I = ⟨G⟩` every element `i`
admits, for `z ∈ l(G)`, a `β` with `β z = z`, `β i = 0`.  So `k ∉ I`, `y ∉ Rk + I`, and
`kR ∩ I = 0`.  By ACC every `t ∈ r(k)` has a power in `G`, so in `R/I` the ring is
π-regular (every element is a unit-ish or nilpotent), left distributive, thus symmetric
(`T_101011`), reversible, and right mininjective (`T_101891`); this contradicts
`ȳ ∉ R̄ k̄`. -/

namespace DistribAnn

variable {R : Type u} [Ring R]

/-- Stephenson-based Hom lemma: for left-ideal-like sets `A`, `B` (closed under left
multiplication) with `A ∩ B = 0`, `a ∈ A` and `a w ∈ B` give `a w = 0`. -/
theorem hom_zero (hd : P_104.left R) {A B : Set R} (hA : ∀ r x, x ∈ A → r * x ∈ A)
    (hB : ∀ r x, x ∈ B → r * x ∈ B) (hAB : ∀ x, x ∈ A → x ∈ B → x = 0) {a w : R}
    (ha : a ∈ A) (haw : a * w ∈ B) : a * w = 0 := by
  obtain ⟨c, h1, h2⟩ := exists_mul_mem_span_of_distrib hd (a * w) a
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h2
  have e1 : c * a = 0 := by
    apply hAB _ (hA _ _ ha)
    rw [← hs]; exact hB _ _ haw
  have e2 : (1 - c) * (a * w) = 0 := by
    apply hAB _ _ (hB _ _ haw)
    rw [← ht]; exact hA _ _ ha
  have : a * w = c * a * w + (1 - c) * (a * w) := by noncomm_ring
  rw [this, e1, e2]; simp

/-- The set `G`. -/
def Gset (k : R) : Set R := {g | k * g = 0 ∧ ∀ a, a * g * g = 0 → a * g = 0}

variable {k : R}

theorem mul_mul_eq_zero (hd : P_104.left R) {g : R} (hg : ∀ a, a * g * g = 0 → a * g = 0)
    {x : R} (hx : x * g = 0) (r : R) : x * r * g = 0 := by
  have := hom_zero hd (A := {x | x * g = 0}) (B := {x | ∃ c, x = c * g}) (a := x) (w := r * g)
    (fun r x hx => by simp [mul_assoc, show x * g = 0 from hx])
    (fun r x ⟨c, hc⟩ => ⟨r * c, by rw [hc, mul_assoc]⟩)
    (fun x hx ⟨c, hc⟩ => by
      have h1 : c * g * g = 0 := by rw [← hc]; exact hx
      rw [hc, hg c h1])
    hx ⟨x * r, by rw [mul_assoc]⟩
  rw [← mul_assoc] at this
  exact this

theorem exists_unit (hd : P_104.left R) {g : R} (hg : ∀ a, a * g * g = 0 → a * g = 0) {z : R}
    (hz : z * g = 0) : ∃ β, β * g = 0 ∧ β * z = z := by
  obtain ⟨c, h1, h2⟩ := exists_mul_mem_span_of_distrib hd z g
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h2
  have e1 : c * g = 0 := by
    apply hg
    rw [← hs, mul_assoc, hz, mul_zero]
  have e2 : (1 - c) * z = 0 := by
    have : t * g * g = 0 := by rw [ht, mul_assoc, hz, mul_zero]
    rw [← ht]; exact hg t this
  refine ⟨c, e1, ?_⟩
  have : z = c * z + (1 - c) * z := by noncomm_ring
  rw [e2, add_zero] at this
  exact this.symm

theorem exists_beta (hd : P_104.left R) {z : R} (hz : ∀ g ∈ Gset k, z * g = 0) {x : R}
    (hx : x ∈ TwoSidedIdeal.span (Gset k)) : ∃ β, β * z = z ∧ ∀ r, β * r * x = 0 := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, hβz⟩ := exists_unit hd hg.2 (hz g hg)
    exact ⟨β, hβz, fun r => mul_mul_eq_zero hd hg.2 hβ r⟩
  | zero => exact ⟨1, one_mul _, fun r => by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨β₁, h₁, h₁'⟩ := ihx
    obtain ⟨β₂, h₂, h₂'⟩ := ihy
    refine ⟨β₁ * β₂, by rw [mul_assoc, h₂, h₁], fun r => ?_⟩
    have e1 : β₁ * β₂ * r * x = β₁ * (β₂ * r) * x := by simp only [mul_assoc]
    have e2 : β₁ * β₂ * r * y = 0 := by rw [mul_assoc β₁ β₂ r, mul_assoc, h₂' r, mul_zero]
    rw [mul_add, e1, h₁', e2, add_zero]
  | neg x hx ih =>
    obtain ⟨β, h, h'⟩ := ih
    exact ⟨β, h, fun r => by rw [mul_neg, h', neg_zero]⟩
  | left_absorb a x hx ih =>
    obtain ⟨β, h, h'⟩ := ih
    exact ⟨β, h, fun r => by rw [← mul_assoc, mul_assoc β r a, h' (r * a)]⟩
  | right_absorb b x hx ih =>
    obtain ⟨β, h, h'⟩ := ih
    exact ⟨β, h, fun r => by rw [← mul_assoc, h' r, zero_mul]⟩



/-- A minimal right ideal `kR` (elementwise) is an atom of the left ideals of `Rᵐᵒᵖ`. -/
theorem isAtom_op_span {k : R} (hk0 : k ≠ 0)
    (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k) :
    IsAtom (Ideal.span ({MulOpposite.op k} : Set Rᵐᵒᵖ)) := by
  refine ⟨fun h => hk0 (MulOpposite.op_injective
    ((Ideal.span_singleton_eq_bot.mp h).trans MulOpposite.op_zero.symm)), fun b hb => ?_⟩
  by_contra hne
  obtain ⟨x, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hb.le hxb)
  obtain ⟨d, rfl⟩ : ∃ d, a = MulOpposite.op d := ⟨a.unop, rfl⟩
  have hkd : k * d ≠ 0 := by
    intro h0
    apply hx0
    rw [← MulOpposite.op_mul, h0, MulOpposite.op_zero]
  obtain ⟨z, hz⟩ := hmin d hkd
  have hk : MulOpposite.op k ∈ b := by
    have := b.mul_mem_left (MulOpposite.op z) hxb
    rwa [← MulOpposite.op_mul, ← MulOpposite.op_mul, hz] at this
  exact hb.not_ge ((Ideal.span_singleton_le_iff_mem b).2 hk)

/-- Right mininjectivity, elementwise: `kR` minimal and `r(k) ⊆ r(y)` give `y ∈ Rk`. -/
theorem exists_eq_mul_of_right (hmi : P_179.right R) {k y : R} (hk0 : k ≠ 0)
    (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k) (hy : ∀ m : R, k * m = 0 → y * m = 0) :
    ∃ c : R, y = c * k := by
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 (R := Rᵐᵒᵖ) hmi (MulOpposite.op k)
    (MulOpposite.op y) (isAtom_op_span hk0 hmin) fun x hx => by
    have : k * x.unop = 0 := by simpa using congrArg MulOpposite.unop hx
    simpa using congrArg MulOpposite.op (hy _ this)
  exact ⟨c.unop, by simpa using congrArg MulOpposite.unop hc⟩

/-- Every `t` with `k t = 0` has a positive power in `G` (ACC on left annihilators). -/
theorem exists_pow_mem_Gset (h89 : P_89.left R) {k t : R} (ht : k * t = 0) :
    ∃ n : ℕ, 0 < n ∧ t ^ n ∈ Gset k := by
  have h89' : ∀ f : ℕ → Set R, (∀ n, ∃ X : Set R, f n = {a : R | ∀ x ∈ X, a * x = 0}) →
      (∀ n, f n ⊆ f (n + 1)) → ∃ n, f (n + 1) ⊆ f n := h89
  obtain ⟨n, hn⟩ := h89' (fun n => {a : R | a * t ^ (n + 1) = 0})
    (fun n => ⟨{t ^ (n + 1)}, by ext a; simp⟩)
    (fun n a (h : a * t ^ (n + 1) = 0) => by
      change a * t ^ (n + 1 + 1) = 0
      rw [pow_succ _ (n + 1), ← mul_assoc, h, zero_mul])
  have hn' : ∀ a : R, a * t ^ (n + 1 + 1) = 0 → a * t ^ (n + 1) = 0 := fun a h => hn h
  have step : ∀ j (a : R), a * t ^ (n + 1 + j + 1) = 0 → a * t ^ (n + 1 + j) = 0 := by
    intro j
    induction j with
    | zero => exact hn'
    | succ j ih =>
      intro a h
      have h1 : (a * t) * t ^ (n + 1 + j + 1) = 0 := by
        rw [mul_assoc, ← pow_succ' t (n + 1 + j + 1)]; exact h
      have := ih (a * t) h1
      rw [mul_assoc, ← pow_succ' t (n + 1 + j)] at this
      exact this
  have all : ∀ j (a : R), a * t ^ (n + 1 + j) = 0 → a * t ^ (n + 1) = 0 := by
    intro j
    induction j with
    | zero => exact fun a h => h
    | succ j ih => exact fun a h => ih a (step j a h)
  refine ⟨n + 1, Nat.succ_pos _, ?_, fun a h => all (n + 1) a ?_⟩
  · rw [pow_succ' t n, ← mul_assoc, ht, zero_mul]
  · rw [pow_add, ← mul_assoc]; exact h

/-- The main argument: in a left distributive ring with ACC on left annihilators, a minimal
right ideal `kR` and `y` with `r(k) ⊆ r(y)` give `y ∈ Rk`. -/
theorem exists_eq_mul (hd : P_104.left R) (h89 : P_89.left R) {k y : R} (hk0 : k ≠ 0)
    (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k) (hy : ∀ m : R, k * m = 0 → y * m = 0) :
    ∃ c : R, y = c * k := by
  by_contra hyk
  set I : TwoSidedIdeal R := TwoSidedIdeal.span (Gset k) with hI
  have hG : ∀ g ∈ Gset k, k * g = 0 := fun g hg => hg.1
  have hGy : ∀ g ∈ Gset k, y * g = 0 := fun g hg => hy g hg.1
  have F2 : k ∉ I := fun hk => by
    obtain ⟨β, h1, h2⟩ := exists_beta hd hG hk
    have := h2 1
    rw [mul_one, h1] at this
    exact hk0 this
  have F3 : ∀ c : R, y - c * k ∉ I := fun c hc => by
    obtain ⟨β, h1, h2⟩ := exists_beta hd hGy hc
    have := h2 1
    rw [mul_one, mul_sub, h1, sub_eq_zero, ← mul_assoc] at this
    exact hyk ⟨_, this⟩
  have F4 : ∀ m : R, k * m ∈ I → k * m = 0 := fun m hm => by
    by_contra hne
    obtain ⟨z, hz⟩ := hmin m hne
    exact F2 (hz ▸ I.mul_mem_right _ _ hm)
  have hπ0 : ∀ x : R, Ideal.Quotient.mk I.asIdeal x = 0 ↔ x ∈ I := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  set π := Ideal.Quotient.mk I.asIdeal with hπ
  have hdQ : P_104.left (R ⧸ I.asIdeal) := DistributiveNoetherianDuo.distrib_quot hd I.asIdeal
  have h46 : P_46 (R ⧸ I.asIdeal) := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_cases hka : k * a = 0
    · obtain ⟨n, hn, hgn⟩ := exists_pow_mem_Gset h89 hka
      refine ⟨0, n, hn, ?_⟩
      have : π (a ^ n) = 0 := (hπ0 _).2 (TwoSidedIdeal.subset_span hgn)
      rw [← map_pow, this]; simp
    · obtain ⟨z, hz⟩ := hmin a hka
      have hkt : k * (1 - a * z) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hz, sub_self]
      obtain ⟨n, hn, hgn⟩ := exists_pow_mem_Gset h89 hkt
      have hu : (1 - π a * π z) ^ n = 0 := by
        rw [← map_mul, ← map_one π, ← map_sub, ← map_pow]
        exact (hπ0 _).2 (TwoSidedIdeal.subset_span hgn)
      have hw := mul_neg_geom_sum (1 - π a * π z) n
      rw [hu, sub_zero, sub_sub_cancel] at hw
      refine ⟨π z * ∑ i ∈ Finset.range n, (1 - π a * π z) ^ i, 1, Nat.one_pos, ?_⟩
      rw [pow_one, ← mul_assoc, hw, one_mul]
  have h179 : P_179.right (R ⧸ I.asIdeal) := T_101891 ⟨T_178 (T_101011 ⟨h46, hdQ⟩), hdQ⟩
  obtain ⟨c, hc⟩ := exists_eq_mul_of_right h179 (k := π k) (y := π y)
    (fun h => F2 ((hπ0 k).1 h))
    (by
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hkx : k * x ≠ 0 := fun h => by rw [← map_mul, h, map_zero] at hx; exact hx rfl
      obtain ⟨z, hz⟩ := hmin x hkx
      exact ⟨π z, by rw [← map_mul, ← map_mul, hz]⟩)
    (by
      intro m hm
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [← map_mul, hπ0] at hm
      rw [← map_mul, F4 m hm |> hy m, map_zero])
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  apply F3 c
  rw [← hπ0, map_sub, map_mul, hc, sub_self]

end DistribAnn

end DartLean
