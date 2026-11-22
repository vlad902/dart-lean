module

public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_100243 -- shake: keep

@[expose] public section

universe u

namespace DartLean

/-! # `T_100217` — a right quasi-continuous, right nonsingular ring is semiprime

**Citation** (`T_100217/CITE.yaml`): G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions
of Rings and Modules*, Birkhäuser (2013), Exercise 2.1.37.10 (Birkenmeier–Müller–Rizvi): a right
quasi-continuous ring with `Z(R_R) = 0` is semiprime.

**Statement vs. entry.**  `T_100217` is exactly the entry.  The proof shows more: only the
*Rickart* property (every `l(a)` is a summand — which right CS + right nonsingular gives) and the
(C3)-type clause of quasi-continuity are used, never the CS clause itself
(`P_11_of_rickart_of_C3`).  So `T_100217_rickart` (right quasi-continuous ∧ right Rickart ⟹
semiprime) also holds; as a DaRT row it is not new (right Rickart ⟹ right nonsingular is
DaRT's `LOG_000061`).  No central-closure / maximal-quotient-ring argument is needed.

Proof (left-handed): let `a R a = 0` and `l(a) = R g`, `h = 1 - g`.  Then `h a = a`, `a h = 0`,
`a² = 0`, so `f = h + a` is idempotent and `R h ∩ R f = 0` (an element `s f` of `R h` equals
`s f h = s h`, so `s a = 0`, so `s h = 0`).  (C3) makes `R h + R f = R h ⊕ R a` a summand, hence
`R a` is a summand `R m`, `m = c a` idempotent; but `m = m² = c (a c a) = 0`, so `a = 0`. -/

variable {R : Type u} [Ring R]

open OrthCount

/-- **Core of `T_100217`**: if every left annihilator `l(a)` is `{r | r g = r}` for an idempotent
`g` (left Rickart), and the (C3) clause of left quasi-continuity holds, then `R` is semiprime. -/
theorem P_11_of_rickart_of_C3
    (hl : ∀ a : R, ∃ g : R, IsIdempotentElem g ∧ ∀ r : R, r * a = 0 ↔ r * g = r)
    (hC3 : ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f →
      Ideal.span {e} ⊓ Ideal.span {f} = (⊥ : Ideal R) →
      ∃ p : Submodule R R, IsCompl (Ideal.span {e} ⊔ Ideal.span {f}) p) :
    P_11 R := by
  intro a ha
  obtain ⟨g, hg, hl⟩ := hl a
  set h := 1 - g with hh_def
  have hhi : IsIdempotentElem h := hg.one_sub
  have hs : ∀ s : R, s * a = 0 ↔ s * h = 0 := fun s => by
    rw [hl, hh_def, mul_sub, mul_one, sub_eq_zero, eq_comm]
  have ha2 : a * a = 0 := by simpa using ha 1
  have hha : h * a = a := by
    have : g * a = 0 := (hl g).2 hg.eq
    rw [hh_def, sub_mul, one_mul, this, sub_zero]
  have hah : a * h = 0 := (hs a).1 ha2
  have hfi : IsIdempotentElem (h + a) := by
    change (h + a) * (h + a) = h + a
    rw [add_mul, mul_add, mul_add, hhi.eq, hha, hah, ha2, add_zero, add_zero]
  -- `R h ∩ R (h + a) = 0`
  have hdisj : Ideal.span {h} ⊓ Ideal.span {h + a} = (⊥ : Ideal R) := by
    refine eq_bot_iff.2 fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hhi] at hy1
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hy2
    have h1 : s * (h + a) = s * h :=
      calc s * (h + a) = s * (h + a) * h := hy1.symm
        _ = s * h := by rw [mul_assoc, add_mul, hhi.eq, hah, add_zero]
    have hsa : s * a = 0 := by
      have := h1
      rwa [mul_add, add_eq_left] at this
    rw [Submodule.mem_bot, h1, (hs s).1 hsa]
  obtain ⟨p, hp⟩ := hC3 h (h + a) hhi hfi hdisj
  have hsup : Ideal.span {h} ⊔ Ideal.span {h + a} = Ideal.span {a} ⊔ Ideal.span {h} := by
    rw [sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact add_mem (Submodule.mem_sup_right (Ideal.mem_span_singleton_self h))
        (Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : (h + a) - h ∈ Ideal.span {h + a} ⊔ Ideal.span {h} :=
        sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton_self h))
      rwa [add_sub_cancel_left] at hmem
  -- `R a ∩ R h = 0`
  have hdisj2 : Disjoint (Ideal.span {a}) (Ideal.span {h}) := by
    rw [disjoint_iff]
    refine eq_bot_iff.2 fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hhi] at hy2
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hy1
    rw [Submodule.mem_bot, ← hy2, mul_assoc, hah, mul_zero]
  rw [hsup] at hp
  obtain ⟨m, hm, hmspan⟩ :=
    (P7.isCompl_iff_eq_span _).1 ⟨_, hdisj2.isCompl_sup_right_of_isCompl_sup_left hp⟩
  have hmA : m ∈ Ideal.span {a} := by
    rw [hmspan]; exact Ideal.mem_span_singleton_self m
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmA
  have hm0 : m = 0 := by
    rw [← hm.eq, ← hc, mul_assoc, ← mul_assoc a c a, ha c, mul_zero]
  have : a ∈ Ideal.span {m} := by
    rw [← hmspan]; exact Ideal.mem_span_singleton_self a
  rw [hm0, Ideal.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
  exact this

/-- Left-handed form: left quasi-continuous ∧ left Rickart ⟹ semiprime. -/
theorem P_11_of_P_109_left_of_P_72_left (h109 : P_109.left R) (h72 : P_72.left R) : P_11 R :=
  P_11_of_rickart_of_C3 (fun a => by
    obtain ⟨p, hp⟩ := h72 a
    obtain ⟨g, hg, hmem⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hp
    exact ⟨g, hg, fun r => by rw [← hmem]; simp⟩) h109.2

/-- Left-handed form: left quasi-continuous ∧ left nonsingular ⟹ semiprime. -/
theorem P_11_of_P_109_left_of_P_73_left (h109 : P_109.left R) (h73 : P_73.left R) : P_11 R :=
  P_11_of_rickart_of_C3 (fun a => by
    obtain ⟨g, hg, hmem⟩ := exists_isIdempotentElem_leftAnnihilator h73 h109.1 {a}
    exact ⟨g, hg, fun r => by rw [← hmem]; simp⟩) h109.2

/-- **T_100217** (BPR Exercise 2.1.37.10): a right quasi-continuous, right nonsingular ring is
semiprime. -/
@[dart_ring_theorem]
theorem T_100217 :
    P_109.right R ∧ P_73.right R → P_11 R :=
  fun ⟨h109, h73⟩ => (SymmetricRingProperty.symmetric_iff' R P_11).2
    (P_11_of_P_109_left_of_P_73_left (R := Rᵐᵒᵖ) h109 h73)

/-- Right quasi-continuous ∧ right Rickart ⟹ semiprime (not a new DaRT row: right Rickart ⟹
right nonsingular is `LOG_000061`). -/
theorem T_100217_rickart (h109 : P_109.right R) (h72 : P_72.right R) : P_11 R :=
  (SymmetricRingProperty.symmetric_iff' R P_11).2
    (P_11_of_P_109_left_of_P_72_left (R := Rᵐᵒᵖ) h109 h72)

end DartLean
