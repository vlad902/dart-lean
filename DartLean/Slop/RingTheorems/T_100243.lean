module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.RingTheorems.T_460
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100243` — a countable Baer ring is orthogonally finite

**Citation** (`T_100243/CITE.yaml`): G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions
of Rings and Modules*, Birkhäuser (2013), Theorem 3.1.11: a Baer ring with only countably many
idempotents is orthogonally finite (we use the DaRT-expressible special case "countable").

**Statement vs. entry.**  `T_100243` is exactly the entry.  The companion `T_100243_2` (row
`LOG_2.yaml`) replaces *Baer* by *left CS* (and `T_100243_2_mirror` by *right CS*); this goes
beyond the source, which states the Baer case only, so `T_100243/CITE.yaml` is cited by
`LOG.yaml` only; `LOG_2.yaml` adapts the counting argument of Theorem 3.1.11.  Neither
of Baer, CS implies the other.

Proof: for orthogonal nonzero idempotents `eₙ` and `S ⊆ ℕ` the hypothesis yields an idempotent
`f_S` with `eⱼ f_S = eⱼ ↔ j ∈ S` (Baer: `l({eᵢ}_{i ∉ S}) = R f_S`; CS: `⊕_{i ∈ S} R eᵢ` is
essential in `R f_S`, and `R eⱼ` misses `⊕_{i ∈ S} R eᵢ` for `j ∉ S`).  So `S ↦ f_S` injects
`Set ℕ` into `R`, impossible for countable `R` by Cantor. -/

variable {R : Type u} [Ring R]

namespace OrthCount

/-- Counting core: if every `S ⊆ ℕ` is cut out as `{j | e j * F S = e j}`, then `R` is
uncountable. -/
theorem not_countable_of_family (e : ℕ → R) (F : Set ℕ → R)
    (hF : ∀ S j, e j * F S = e j ↔ j ∈ S) : ¬ Countable R := by
  intro hc
  have hinj : Function.Injective F := fun S T h =>
    Set.ext fun j => by rw [← hF S j, ← hF T j, h]
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat R
  exact Function.cantor_injective (g ∘ F) (hg.comp hinj)

end OrthCount

open OrthCount

/-- **T_100243** (Birkenmeier–Park–Rizvi, Thm 3.1.11): a countable Baer ring is orthogonally
finite. -/
@[dart_ring_theorem]
theorem T_100243 :
    P_7 R ∧ P_149 R → P_39 R :=
  fun ⟨h7, h149⟩ => by
  rintro ⟨e, he, hne⟩
  refine not_countable_of_family e (fun S => Classical.choose
    ((P7.isCompl_iff_eq_span _).mp (h7 (e '' Sᶜ)))) (fun S j => ?_) h149
  obtain ⟨hf, hL⟩ := Classical.choose_spec ((P7.isCompl_iff_eq_span _).mp (h7 (e '' Sᶜ)))
  rw [← TauCeti.mem_span_singleton_iff_mul_eq_self hf, ← hL, mem_leftAnnihilator]
  constructor
  · intro h
    by_contra hj
    exact hne j (by simpa [(he.idem j).eq] using h (e j) ⟨j, hj, rfl⟩)
  · rintro hj _ ⟨i, hi, rfl⟩
    exact he.ortho (fun hij => hi (hij ▸ hj))

/-- Companion of **T_100243** (row `LOG_2.yaml`): a countable left CS ring is orthogonally finite. -/
@[dart_ring_theorem]
theorem T_100243_2 : P_149 R ∧ P_110.left R → P_39 R := by
  rintro ⟨h149, h110⟩ ⟨e, he, hne⟩
  have hcs := isCSRing_of_P_110 h110
  -- for `j ∉ S`, `⊕_{i ∈ S} R eᵢ` is killed by `eⱼ` on the right
  have hkill : ∀ (S : Set ℕ) j, j ∉ S → ∀ y ∈ Ideal.span (e '' S), y * e j = 0 := by
    intro S j hj y hy
    have hle : Ideal.span (e '' S) ≤ leftAnnihilator {e j} := by
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact (mem_leftAnnihilator_singleton).2 (he.ortho fun hij => hj (hij ▸ hi))
    exact (mem_leftAnnihilator_singleton).1 (hle hy)
  have key : ∀ S : Set ℕ, ∃ f : R, ∀ j, e j * f = e j ↔ j ∈ S := by
    intro S
    obtain ⟨D, ⟨D', hcompl⟩, hle, hess⟩ := hcs (Ideal.span (e '' S))
    obtain ⟨f, -, hmem⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hcompl
    refine ⟨f, fun j => ?_⟩
    rw [← hmem]
    constructor
    · intro hjD
      by_contra hj
      refine hess (Ideal.span {e j}) ((Ideal.span_singleton_le_iff_mem _).2 hjD)
        (by simpa using hne j) (eq_bot_iff.2 fun y hy => ?_)
      obtain ⟨hyI, hyK⟩ := Submodule.mem_inf.1 hy
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem j)] at hyK
      rw [Submodule.mem_bot, ← hyK]
      exact hkill S j hj y hyI
    · intro hj
      exact hle (Ideal.subset_span ⟨j, hj, rfl⟩)
  exact not_countable_of_family e (fun S => Classical.choose (key S))
    (fun S => Classical.choose_spec (key S)) h149

/-- Mirror of `T_100243_2`: a countable right CS ring is orthogonally finite. -/
theorem T_100243_2_mirror (h149 : P_149 R) (h110 : P_110.right R) : P_39 R :=
  (SymmetricRingProperty.symmetric_iff' R P_39).2 (T_100243_2 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff' R P_149).1 h149, h110⟩)

end DartLean
