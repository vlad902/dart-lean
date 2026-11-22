module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Finiteness.Attr

@[expose] public section

/-! # Separativity in refinement monoids

Monoid-level part of the extension theorem for separativity of
P. Ara, K. R. Goodearl, K. C. O'Meara, E. Pardo, *Separative cancellation for projective modules
over exchange rings*, Israel J. Math. **105** (1998) 105–137 (Lemma 2.7, Lemma 4.4 and
Brookfield's proof of Theorem 4.5).

The hypothesis on the quotient `S' / S` is used in the stronger *cancellative* form
`a + c = b + c ⟹ a ≈ b` (mod `S`), which is all that is needed when the layers are semisimple.
-/

namespace DartLean

namespace SepMonoid

variable {M : Type*} [AddCommMonoid M]

/-- The algebraic preorder: `a ≼ b` iff `b = a + c` for some `c`. -/
def Le (a b : M) : Prop := ∃ c, b = a + c

/-- Refinement monoid. -/
def IsRefinement (M : Type*) [AddCommMonoid M] : Prop :=
  ∀ a b c d : M, a + b = c + d →
    ∃ x y z t : M, a = x + y ∧ b = z + t ∧ c = x + z ∧ d = y + t

/-- An o-ideal: a hereditary submonoid. -/
structure IsOIdeal (S : Set M) : Prop where
  zero_mem : (0 : M) ∈ S
  add_mem : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S
  le_mem : ∀ {a b}, Le a b → b ∈ S → a ∈ S

/-- Separativity on `S`, in the form "cancel a `c` dominated by both sides". -/
def SepOn (S : Set M) : Prop :=
  ∀ a b c : M, a ∈ S → b ∈ S → c ∈ S → a + c = b + c → Le c a → Le c b → a = b

theorem le_refl' (a : M) : Le a a := ⟨0, (add_zero a).symm⟩

theorem le_add_right' (a b : M) : Le a (a + b) := ⟨b, rfl⟩

theorem le_add_left' (a b : M) : Le a (b + a) := ⟨b, add_comm b a⟩

theorem Le.trans {a b c : M} (h₁ : Le a b) (h₂ : Le b c) : Le a c := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  exact ⟨x + y, by rw [add_assoc]⟩

theorem Le.add_right {a b : M} (h : Le a b) (c : M) : Le a (b + c) :=
  h.trans (le_add_right' b c)

variable (hR : IsRefinement M)
include hR

/-- Riesz decomposition. -/
theorem riesz {x y z : M} (h : Le x (y + z)) : ∃ x₁ x₂, x = x₁ + x₂ ∧ Le x₁ y ∧ Le x₂ z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨p, q, r, s, hy, hz, hx, -⟩ := hR y z x w hw
  exact ⟨p, r, hx, ⟨q, hy⟩, ⟨s, hz⟩⟩

/-- One modification round of AGOP Lemma 2.7(ii). -/
theorem round {a b c d a₂ b₂ c₁ c₂ : M}
    (ha : a = d + a₂) (hb : b = d + b₂) (hc : c = c₁ + c₂)
    (ha₂ : a₂ + c₂ = c) (hb₂ : b₂ + c₂ = c) (hca : Le c a) :
    ∃ d' a₂' b₂' c₁' c₂', a = d' + a₂' ∧ b = d' + b₂' ∧ c = c₁' + c₂' ∧
      a₂' + c₂' = c ∧ b₂' + c₂' = c ∧ Le c₂' a₂' ∧ Le c₂' c₂ ∧ Le a₂ a₂' ∧ Le b₂ b₂' := by
  have hc₂a : Le c₂ (d + a₂) := by
    rw [← ha]; exact (le_add_left' c₂ c₁).trans (hc ▸ hca)
  obtain ⟨c', c'', hc₂, hc'd, hc''a₂⟩ := riesz hR hc₂a
  obtain ⟨e, rfl⟩ := hc'd
  refine ⟨e, a₂ + c', b₂ + c', c₁ + c', c'', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; abel
  · rw [hb]; abel
  · rw [hc, hc₂]; abel
  · rw [← ha₂, hc₂]; abel
  · rw [← hb₂, hc₂]; abel
  · exact hc''a₂.add_right c'
  · exact ⟨c', by rw [hc₂, add_comm]⟩
  · exact le_add_right' a₂ c'
  · exact le_add_right' b₂ c'

/-- **AGOP Lemma 2.7(ii).** -/
theorem lemma27 {a b c : M} (h : a + c = b + c) (hca : Le c a) (hcb : Le c b) :
    ∃ d a₂ b₂ c₁ c₂, a = d + a₂ ∧ b = d + b₂ ∧ c = c₁ + c₂ ∧
      a₂ + c₂ = c ∧ b₂ + c₂ = c ∧ Le c₂ a₂ ∧ Le c₂ b₂ := by
  -- Lemma 2.7(i)
  obtain ⟨x, y, z, t, hx, hy, hz, ht⟩ := hR a c b c h
  -- round 1 (with respect to `a`)
  obtain ⟨d, a₂, b₂, c₁, c₂, ha, hb, hc, ha₂, hb₂, hc₂a, -, -, -⟩ :=
    round hR (a := a) (b := b) (c := c) (d := x) (a₂ := y) (b₂ := z) (c₁ := y) (c₂ := t)
      hx hz ht ht.symm hy.symm hca
  -- round 2 (with respect to `b`)
  obtain ⟨d', b₂', a₂', c₁', c₂', hb', ha', hc', hb₂', ha₂', hc₂b, hc₂c₂, -, ha₂le⟩ :=
    round hR hb ha hc hb₂ ha₂ hcb
  exact ⟨d', a₂', b₂', c₁', c₂', ha', hb', hc', ha₂', hb₂',
    hc₂c₂.trans (hc₂a.trans ha₂le), hc₂b⟩

/-- **AGOP Lemma 4.4.** -/
theorem lemma44 {S : Set M} (hS : IsOIdeal S) (hsep : SepOn S) {a b e : M}
    (h : a + e = b + e) (he : e ∈ S) (hea : Le e a) (heb : Le e b) : a = b := by
  obtain ⟨d, a₂, b₂, e₁, e₂, ha, hb, -, ha₂, hb₂, he₂a, he₂b⟩ := lemma27 hR h hea heb
  have ha₂S : a₂ ∈ S := hS.le_mem ⟨e₂, ha₂.symm⟩ he
  have hb₂S : b₂ ∈ S := hS.le_mem ⟨e₂, hb₂.symm⟩ he
  have he₂S : e₂ ∈ S := hS.le_mem ⟨a₂, by rw [← ha₂, add_comm]⟩ he
  have := hsep a₂ b₂ e₂ ha₂S hb₂S he₂S (by rw [ha₂, hb₂]) he₂a he₂b
  rw [ha, hb, this]

/-- **Extension step** (Brookfield's proof of AGOP Theorem 4.5), with a cancellative quotient. -/
theorem sepOn_of_cancel {S S' : Set M} (hS : IsOIdeal S) (hS' : IsOIdeal S')
    (hsep : SepOn S)
    (hcancel : ∀ a b c : M, a ∈ S' → b ∈ S' → c ∈ S' → a + c = b + c →
      ∃ u v, u ∈ S ∧ v ∈ S ∧ a + u = b + v) :
    SepOn S' := by
  intro a b c _ _ hcS h hca hcb
  obtain ⟨d, a₁, b₁, c', c₁, ha, hb, -, ha₁, hb₁, -, -⟩ := lemma27 hR h hca hcb
  have ha₁le : Le a₁ c := ⟨c₁, ha₁.symm⟩
  have hb₁le : Le b₁ c := ⟨c₁, hb₁.symm⟩
  have hc₁le : Le c₁ c := ⟨a₁, by rw [← ha₁, add_comm]⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, huv⟩ := hcancel a₁ b₁ c₁ (hS'.le_mem ha₁le hcS)
    (hS'.le_mem hb₁le hcS) (hS'.le_mem hc₁le hcS) (by rw [ha₁, hb₁])
  obtain ⟨x, y, z, t, hx, -, hz, hy⟩ := hR a₁ u₁ b₁ v₁ huv
  -- `a₁ = x + y`, `b₁ = x + z`, `v₁ = y + t`; put `u₂ = z`, `v₂ = y`.
  have key1 : a₁ + z = b₁ + y := by rw [hx, hz]; abel
  obtain ⟨w, rfl⟩ := hca
  have key2 : c + z = c + y := by
    calc c + z = a₁ + c₁ + z := by rw [ha₁]
      _ = (a₁ + z) + c₁ := by abel
      _ = (b₁ + y) + c₁ := by rw [key1]
      _ = b₁ + c₁ + y := by abel
      _ = c + y := by rw [hb₁]
  have hfin : (c + w) + y = b + y := by
    calc c + w + y = (c + y) + w := by abel
      _ = (c + z) + w := by rw [key2]
      _ = (c + w) + z := by abel
      _ = d + (a₁ + z) := by rw [ha]; abel
      _ = d + (b₁ + y) := by rw [key1]
      _ = b + y := by rw [hb]; abel
  have hyS : y ∈ S := hS.le_mem ⟨t, hy⟩ hv₁
  have hyc : Le y c := Le.trans (⟨x, by rw [hx, add_comm]⟩ : Le y a₁) ha₁le
  exact lemma44 hR hS hsep hfin hyS (hyc.add_right w) (hyc.trans hcb)

end SepMonoid

end DartLean
