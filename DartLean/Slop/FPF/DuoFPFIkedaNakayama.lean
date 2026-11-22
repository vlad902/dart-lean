module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! # One-sided duo FPF rings are Ikeda–Nakayama

Left-handed throughout: left FPF (`P_79.left`), left IN (`P_106.left`: `r(B ∩ C) = r(B) + r(C)` for
left ideals `B`, `C`).

* `P_106_left_of_P_79_left` — Let `R` be left FPF, and suppose every predicate `P` on
  `R` closed under left and right multiplication satisfies `P (x y) → P (x r y)` (semicommutative
  modulo every two-sided ideal). Then `R` is left IN.  For `a ∈ r(B ∩ C)` the pushout
  `W = (R × R) ⧸ {(b + c, -b a)}` of `B + C → R, b + c ↦ b a` is faithful (it contains `R`), so the
  FPF test gives `1 = ∑ (rᵢ uᵢ + sᵢ vᵢ)` with `uᵢ ∈ r(C)` and `uᵢ - a vᵢ ∈ r(B)`; hence
  `a uᵢ, a vᵢ ∈ T = r(B) + r(C)`, and `{y | a y ∈ T}` is a two-sided ideal containing `1`.
* `semicomm_of_P_84_left`, `semicomm_of_P_84_right` — either one-sided duo condition gives that
  hypothesis (`x r = s x`, resp. `r y = y s`).
-/

universe u

namespace DartLean.DuoFPFIN

variable {R : Type u} [Ring R]

/-- Semicommutativity modulo every multiplicatively closed (on both sides) predicate. -/
def Semicomm (R : Type u) [Ring R] : Prop :=
  ∀ P : R → Prop, (∀ w s, P w → P (w * s)) → (∀ w s, P w → P (s * w)) →
    ∀ x y r, P (x * y) → P (x * r * y)

/-- Left-handed: a left FPF semicommutative ring is left IN. -/
theorem P_106_left_of_P_79_left (hfpf : P_79.left R) (hsc : Semicomm R) : P_106.left R := by
  classical
  intro B C a
  refine ⟨fun ha => ?_, ?_⟩
  swap
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]
  -- `T = r(B) + r(C)`
  let T : R → Prop := fun w =>
    ∃ b c : R, (∀ x ∈ B, x * b = 0) ∧ (∀ x ∈ C, x * c = 0) ∧ w = b + c
  have hT0 : T 0 := ⟨0, 0, by simp, by simp, by simp⟩
  have hTadd : ∀ w w', T w → T w' → T (w + w') := by
    rintro _ _ ⟨b, c, hb, hc, rfl⟩ ⟨b', c', hb', hc', rfl⟩
    exact ⟨b + b', c + c', fun x hx => by rw [mul_add, hb x hx, hb' x hx, add_zero],
      fun x hx => by rw [mul_add, hc x hx, hc' x hx, add_zero], by abel⟩
  have hTr : ∀ w s, T w → T (w * s) := by
    rintro _ s ⟨b, c, hb, hc, rfl⟩
    exact ⟨b * s, c * s, fun x hx => by rw [← mul_assoc, hb x hx, zero_mul],
      fun x hx => by rw [← mul_assoc, hc x hx, zero_mul], add_mul _ _ _⟩
  -- semicommutativity of `R` itself
  have hsc0 : ∀ x y r : R, x * y = 0 → x * r * y = 0 :=
    hsc (· = 0) (fun w s h => by rw [h, zero_mul]) (fun w s h => by rw [h, mul_zero])
  have hTl : ∀ w s, T w → T (s * w) := by
    rintro _ s ⟨b, c, hb, hc, rfl⟩
    exact ⟨s * b, s * c, fun x hx => by rw [← mul_assoc]; exact hsc0 x b s (hb x hx),
      fun x hx => by rw [← mul_assoc]; exact hsc0 x c s (hc x hx), mul_add _ _ _⟩
  -- the pushout module
  let U : Submodule R (R × R) :=
    { carrier := {p | ∃ b ∈ B, ∃ c ∈ C, p = (b + c, -(b * a))}
      add_mem' := by
        rintro _ _ ⟨b, hb, c, hc, rfl⟩ ⟨b', hb', c', hc', rfl⟩
        exact ⟨b + b', add_mem hb hb', c + c', add_mem hc hc', by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, add_mul, neg_add]; abel⟩
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp [Prod.ext_iff]⟩
      smul_mem' := by
        rintro r _ ⟨b, hb, c, hc, rfl⟩
        exact ⟨r * b, B.mul_mem_left r hb, r * c, C.mul_mem_left r hc, by
          ext <;> simp [mul_add, mul_assoc]⟩ }
  have hmemU : ∀ b ∈ B, ∀ c ∈ C, ((b + c, -(b * a)) : R × R) ∈ U :=
    fun b hb c hc => ⟨b, hb, c, hc, rfl⟩
  let W := (R × R) ⧸ U
  have hfa : FaithfulSMul R W := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have h1 := h (Submodule.Quotient.mk (0, 1))
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨b, hb, c, hc, hbc⟩ := h1
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_zero,
      Prod.mk.injEq] at hbc
    have hbC : b ∈ C := by
      have : b = -c := eq_neg_of_add_eq_zero_left hbc.1.symm
      rw [this]; exact neg_mem hc
    rw [← sub_eq_zero, hbc.2, ha b ⟨hb, hbC⟩, neg_zero]
  have : Module.Finite R W := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  obtain ⟨n, F, hF⟩ := hfpf W inferInstance hfa
  obtain ⟨v, hv⟩ := hF 1
  let h : Fin n → (R × R) →ₗ[R] R := fun i => F ∘ₗ LinearMap.single R (fun _ => W) i ∘ₗ U.mkQ
  have hU : ∀ i, ∀ p ∈ U, h i p = 0 := fun i p hp => by
    change F (Pi.single i (Submodule.Quotient.mk p)) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hp, Pi.single_zero, map_zero]
  have hval : ∀ i (p : R × R), h i p = p.1 * h i (1, 0) + p.2 * h i (0, 1) := by
    intro i p
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  have hcu : ∀ i, ∀ x ∈ C, x * h i (1, 0) = 0 := fun i x hx => by
    have := hU i _ (hmemU 0 (zero_mem _) x hx)
    rwa [hval, zero_add, zero_mul, neg_zero, zero_mul, add_zero] at this
  have hbu : ∀ i, ∀ x ∈ B, x * (h i (1, 0) - a * h i (0, 1)) = 0 := fun i x hx => by
    have := hU i _ (hmemU x hx 0 (zero_mem _))
    rw [hval, add_zero] at this
    rw [mul_sub, ← mul_assoc, sub_eq_add_neg, ← neg_mul]
    exact this
  have hTu : ∀ i, T (a * h i (1, 0)) := fun i =>
    ⟨0, a * h i (1, 0), by simp, fun x hx => by rw [← mul_assoc]; exact hsc0 _ _ _ (hcu i x hx),
      by rw [zero_add]⟩
  have hTv : ∀ i, T (a * h i (0, 1)) := fun i =>
    ⟨-(h i (1, 0) - a * h i (0, 1)), h i (1, 0),
      fun x hx => by rw [mul_neg, hbu i x hx, neg_zero], hcu i, by abel⟩
  -- `{y | T (a * y)}` is closed under left multiplication
  have hΛ : ∀ y s, T (a * y) → T (a * (s * y)) := fun y s hy => by
    rw [← mul_assoc]; exact hsc T hTr hTl a y s hy
  choose p hp using fun i => Submodule.Quotient.mk_surjective U (v i)
  have hFv : F v = ∑ i, h i (p i) := by
    rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = F (Pi.single i (Submodule.Quotient.mk (p i)))
    rw [hp]
  have h1 : (1 : R) = ∑ i, ((p i).1 * h i (1, 0) + (p i).2 * h i (0, 1)) :=
    hv.symm.trans (hFv.trans (Finset.sum_congr rfl fun i _ => hval i (p i)))
  have hsum : ∀ s : Finset (Fin n), T (a * ∑ i ∈ s, ((p i).1 * h i (1, 0) + (p i).2 * h i (0, 1))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hT0
    | insert i s _ ih =>
      rw [Finset.sum_insert ‹_›, mul_add, mul_add]
      exact hTadd _ _ (hTadd _ _ (hΛ _ _ (hTu i)) (hΛ _ _ (hTv i))) ih
  have := hsum Finset.univ
  rwa [← h1, mul_one] at this

/-- A left duo ring is `Semicomm`: `x r = s x`. -/
theorem semicomm_of_P_84_left (h : P_84.left R) : Semicomm R := by
  intro P _ hl x y r hxy
  have := h (Ideal.span {x})
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
    ((Ideal.span {x}).mul_mem_right r (Ideal.mem_span_singleton_self x))
  rw [← hs, mul_assoc]
  exact hl _ _ hxy

/-- A right duo ring is `Semicomm`: `r y = y s`. -/
theorem semicomm_of_P_84_right (h : P_84.right R) : Semicomm R := by
  intro P hr _ x y r hxy
  have := h (Ideal.span {MulOpposite.op y})
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
    ((Ideal.span {MulOpposite.op y}).mul_mem_right (MulOpposite.op r)
      (Ideal.mem_span_singleton_self _))
  have hry : r * y = y * s.unop := by
    have := congrArg MulOpposite.unop hs
    simpa using this.symm
  rw [mul_assoc, hry, ← mul_assoc]
  exact hr _ _ hxy

end DartLean.DuoFPFIN
