module

public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.Injectivity.PInjective
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_101350` — continuous (R) ∧ uniserial (L) ⟹ principally injective (R)

Puninski–Wisbauer–Yousif, *On p-injective rings*, Glasgow Math. J. 37 (1995) 373–378,
Lemma 1.1(3): a left uniserial ring is right p-injective iff `J(R) = Z(R_R)`. The step from right
continuity is elementary; the whole argument is formalized here directly (without going through
`J` or `Z`), in the mirrored left-handed form for a ring `S` (later `S := Rᵐᵒᵖ`):

*`S` left continuous and right chain (`aS`, `bS` comparable) ⟹ `S` left P-injective*, i.e.
`l(a) ⊆ l(b) ⟹ b ∈ aS` (`P_95_iff`).

1. Idempotents of `S` are `0`, `1` (`eS`, `(1-e)S` comparable), so left summands of `S` are `⊥`, `⊤`;
   by left CS every nonzero left ideal is essential.
2. If `l(c) = 0` then `Sc ≅ S`, so by C2 `Sc` is a summand, `Sc = S`, `dc = 1`; `cd` is idempotent and
   nonzero, so `cd = 1`.
3. Given `l(a) ⊆ l(b)`, either `b ∈ aS`, or `a = bc`. If `l(c) = 0`, `c` is a unit and `b = a c⁻¹`.
   Otherwise `l(c)` is essential, but `Sb ∩ l(c) = 0` (`xbc = 0 ⟹ xa = 0 ⟹ xb = 0`), so `b = 0`. -/

namespace ContUniserialPInj

variable {S : Type u} [Ring S]

theorem idem_trivial (hch : ∀ a b : S, (∃ c, a = b * c) ∨ (∃ c, b = a * c))
    {e : S} (he : e * e = e) : e = 0 ∨ e = 1 := by
  rcases hch e (1 - e) with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    calc e = e * e := he.symm
      _ = e * ((1 - e) * c) := by rw [← hc]
      _ = (e - e * e) * c := by noncomm_ring
      _ = 0 := by rw [he, sub_self, zero_mul]
  · right
    have : (1 - e) = 0 := by
      calc (1 - e) = (1 - e) * (1 - e) := by
            rw [sub_mul, one_mul, mul_sub, mul_one, he, sub_self, sub_zero]
        _ = (1 - e) * (e * c) := by rw [← hc]
        _ = (e - e * e) * c := by noncomm_ring
        _ = 0 := by rw [he, sub_self, zero_mul]
    exact (sub_eq_zero.mp this).symm

theorem summand_trivial (hch : ∀ a b : S, (∃ c, a = b * c) ∨ (∃ c, b = a * c))
    {D D' : Ideal S} (h : IsCompl D D') : D = ⊥ ∨ D = ⊤ := by
  have h1 : (1 : S) ∈ D ⊔ D' := h.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨d, hd, d', hd', hdd⟩ := Submodule.mem_sup.mp h1
  have hdis := h.inf_eq_bot
  have hidem : d * d = d := by
    have hm : d - d * d ∈ D ⊓ D' := by
      refine ⟨D.sub_mem hd (D.mul_mem_left d hd), ?_⟩
      have hd'eq : d' = 1 - d := by rw [← hdd]; abel
      have : d - d * d = d * d' := by rw [hd'eq]; noncomm_ring
      rw [this]; exact D'.mul_mem_left d hd'
    rw [hdis] at hm
    exact (sub_eq_zero.mp ((Submodule.mem_bot S).mp hm)).symm
  rcases idem_trivial hch hidem with rfl | rfl
  · left
    rw [zero_add] at hdd
    subst hdd
    have : D' = ⊤ := (Ideal.eq_top_iff_one _).mpr hd'
    rw [this] at hdis
    simpa using hdis
  · right
    exact (Ideal.eq_top_iff_one _).mpr hd

end ContUniserialPInj

open ContUniserialPInj in
/-- Mirrored core: a left continuous ring whose principal right ideals form a chain is left
P-injective. -/
theorem P_95_left_of_P_92_of_rightChain {S : Type u} [Ring S] (h92 : P_92.left S)
    (hch : ∀ a b : S, (∃ c, a = b * c) ∨ (∃ c, b = a * c)) : P_95.left S := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact (P_95_iff S).mpr fun a b _ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨hcs, hC2⟩ := h92
  -- nonzero left ideals are essential
  have hess : ∀ N : Ideal S, N ≠ ⊥ → IsEssential N := by
    intro N hN
    obtain ⟨D, ⟨D', hD⟩, hND⟩ := hcs N
    rcases summand_trivial hch hD with rfl | rfl
    · exact absurd (le_bot_iff.mp hND.le) hN
    · exact isEssentialIn_top_iff.mp hND
  -- an element with zero left annihilator is a unit
  have hunit : ∀ c : S, (∀ x : S, x * c = 0 → x = 0) → ∃ d : S, d * c = 1 ∧ c * d = 1 := by
    intro c hc
    have hinj : Function.Injective (LinearMap.mulRight S c) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun x hx => hc x hx
    let e : (Ideal.span {c} : Ideal S) ≃ₗ[S] (⊤ : Ideal S) :=
      ((LinearEquiv.ofEq _ _ (range_mulRight c).symm).trans
        (LinearEquiv.ofInjective _ hinj).symm).trans (Submodule.topEquiv.symm)
    obtain ⟨I', hI'⟩ := hC2 (Ideal.span {c}) ⊤ ⟨⊥, isCompl_top_bot⟩ ⟨e⟩
    rcases summand_trivial hch hI' with h0 | h1
    · exfalso
      have : c = 0 := by
        have : c ∈ Ideal.span {c} := Ideal.subset_span rfl
        rw [h0] at this; exact (Submodule.mem_bot S).mp this
      exact one_ne_zero (hc 1 (by rw [this, mul_zero]))
    · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
        ((Ideal.eq_top_iff_one _).mp h1)
      rw [smul_eq_mul] at hd
      refine ⟨d, hd, ?_⟩
      have hid : (c * d) * (c * d) = c * d := by
        rw [mul_assoc, ← mul_assoc d, hd, one_mul]
      rcases idem_trivial hch hid with h0 | h1
      · exfalso
        have : c = 0 := by
          calc c = c * (d * c) := by rw [hd, mul_one]
            _ = 0 := by rw [← mul_assoc, h0, zero_mul]
        exact one_ne_zero (hc 1 (by rw [this, mul_zero]))
      · exact h1
  refine (P_95_iff S).mpr fun a b hab => ?_
  rcases hch b a with hba | ⟨c, hc⟩
  · exact hba
  by_cases hlc : ∀ x : S, x * c = 0 → x = 0
  · obtain ⟨d, -, hcd⟩ := hunit c hlc
    exact ⟨d, by rw [hc, mul_assoc, hcd, mul_one]⟩
  · by_cases hb : b = 0
    · exact ⟨0, by rw [hb, mul_zero]⟩
    exfalso
    push Not at hlc
    obtain ⟨x₀, hx₀c, hx₀⟩ := hlc
    have hker : LinearMap.ker (LinearMap.mulRight S c) ≠ ⊥ := by
      intro h
      exact hx₀ (by
        have : x₀ ∈ LinearMap.ker (LinearMap.mulRight S c) := hx₀c
        rw [h] at this; exact (Submodule.mem_bot S).mp this)
    have hspan : (Ideal.span {b} : Ideal S) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    apply hess _ hker _ hspan
    rw [eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hy2
    rw [smul_eq_mul] at hy1 ⊢
    have h1 : x * b * c = 0 := hy1
    rw [Submodule.mem_bot]
    exact hab x (by rw [hc, ← mul_assoc]; exact h1)

/-- **T_101350**: continuous (R) ∧ uniserial (L) ⟹ principally injective (R) (side codes
`3 ∧ 2 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T_101350 (R : Type u) [Ring R] : P_92.right R ∧ P_76.left R → P_95.right R := by
  rintro ⟨h92, h76⟩
  refine P_95_left_of_P_92_of_rightChain (S := Rᵐᵒᵖ) h92 fun a b => ?_
  rcases h76 (Ideal.span {a.unop}) (Ideal.span {b.unop}) with h | h
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h (Ideal.subset_span rfl))
    left
    exact ⟨MulOpposite.op r, MulOpposite.unop_injective (by simpa [smul_eq_mul] using hr.symm)⟩
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h (Ideal.subset_span rfl))
    right
    exact ⟨MulOpposite.op r, MulOpposite.unop_injective (by simpa [smul_eq_mul] using hr.symm)⟩

end DartLean
