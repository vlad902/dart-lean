module

public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.RingTheorems.T_100118

@[expose] public section

universe u

namespace DartLean

/-! # `T_100612` — a continuous almost maximal ring is a maximal ring

Commutativity (`0:1`) is listed because `P_174`/`P_171` are `commutative_only`; it is already
implied by `P_174`.

**Proof.**
* *`R` not a domain*: `R` is maximal by `T_100118_gen` (T_100118).
* *`R` a domain*: for `a ≠ 0`, `aR ≅ R` (multiplication by the regular element `a`), and `R` is a
  summand of itself, so by condition C2 of continuity `aR` is a direct summand, `aR ⊕ I' = R`.  A
  nonzero `b ∈ I'` would give `0 ≠ ab ∈ aR ∩ I'`; so `I' = 0`, `aR = R`, and `a` is a unit.  `R`
  is a field, hence maximal.

Only the C2 half of continuity is used (the CS half is not), and only in the domain case.

**Citation.**  None as stated (cf. Brandal LNM 723, Gill 1971, Vámos 1975, Faith *Rings and
Things*); this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100612** (`0:1 ∧ 2:92 ∧ 0:174 ⟹ 0:171`): *a continuous almost maximal ring is a maximal
ring.* -/
@[dart_ring_theorem]
theorem T_100612 : P_1 R ∧ P_92.left R ∧ P_174 R → P_171 R := by
  rintro ⟨-, ⟨-, hC2⟩, h174⟩
  have hcomm : IsMulCommutative R := h174.fst
  by_cases hdom : P_8 R
  · let : CommRing R := IsMulCommutative.instCommRing
    have : IsDomain R := hdom
    refine P_171_of_isField ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
    have hiso : Nonempty ((R ∙ a) ≃ₗ[R] (⊤ : Submodule R R)) :=
      ⟨(LinearEquiv.toSpanNonzeroSingleton R R a ha).symm.trans (LinearEquiv.ofTop ⊤ rfl).symm⟩
    obtain ⟨I', hI'⟩ := hC2 (R ∙ a) ⊤ ⟨⊥, isCompl_top_bot⟩ hiso
    have hbot : I' = ⊥ := by
      by_contra hne
      obtain ⟨b, hbI, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hab : a * b ∈ (R ∙ a) ⊓ I' :=
        ⟨Submodule.mem_span_singleton.2 ⟨b, by simp [mul_comm]⟩, I'.smul_mem a hbI⟩
      rw [hI'.inf_eq_bot, Submodule.mem_bot] at hab
      exact mul_ne_zero ha hb hab
    have htop : (R ∙ a) = ⊤ := by
      have := hI'.sup_eq_top
      rwa [hbot, sup_bot_eq] at this
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ R ∙ a)
    exact ⟨r, by rw [mul_comm]; exact hr⟩
  · exact T_100118 ⟨h174, hdom⟩

/-- **T_100612, mirror** (`0:1 ∧ 3:92 ∧ 0:174 ⟹ 0:171`). -/
theorem T_100612_right : P_1 R ∧ P_92.right R ∧ P_174 R → P_171 R := by
  rintro ⟨h1, h92, h174⟩
  exact T_100612 ⟨h1, (RingProperty.left_iff_right_of_isMulCommutative h174.fst).mpr h92, h174⟩

end DartLean
