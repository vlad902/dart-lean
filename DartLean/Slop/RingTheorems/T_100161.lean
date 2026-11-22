module

public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100161` — an Abelian exchange ring is quasi-duo

**Citation** (`T_100161/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Lemma 29.3(2), p. 244: a normal (all idempotents central) exchange ring is right quasi-invariant
(every maximal right ideal is two-sided).

**Statement vs. entry.**  The entry is the right-handed row (side `0 ∧ 0 ⟹ 3`, mirror holds); the
theorem proves both sides at once, i.e. the row together with its mirror.  No strengthening.

Proof (left-handed, Tuganbaev's argument): suppose `M` is a maximal left ideal, `x ∈ M` and
`x * a ∉ M`.  Then `m₁ + m₂ * a = 1` with `m₁, m₂ ∈ M`.  The left exchange property gives
idempotents `e = r * m₁ ∈ M` and `1 - e = s * m₂ * a`, central by the Abelian hypothesis.  With
`p = s * m₂ ∈ M` and `q = (1 - e) * a`, `p * q = 1 - e` and `q * p` is an idempotent (hence
central) in `M`, so `1 - e = (q * p) * (1 - e) = (1 - e) * (q * p) ∈ M`, and `1 = e + (1 - e) ∈ M`. -/

variable {R : Type u} [Ring R]

/-- Left-handed core of `T_100161`: an Abelian exchange ring is left quasi-duo. -/
theorem P_96_left_of_exchange_of_abelian (hex : P_47 R) (hab : P_40 R) : P_96.left R := by
  intro M hM x hx a
  by_contra hxa
  -- `M + R(x a) = R`
  have htop : M ⊔ Ideal.span {x * a} = ⊤ :=
    hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hxa (h ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
  obtain ⟨m₁, hm₁, y, hy, hsum⟩ :=
    Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  set m₂ := t * x with hm₂def
  have hm₂ : m₂ ∈ M := M.mul_mem_left t hx
  have hsum' : m₁ + m₂ * a = 1 := by rw [hm₂def, mul_assoc]; exact hsum
  obtain ⟨r, s, he, hf, hrs⟩ := P47.left_exchange_of_right hsum' (hex _ _ hsum')
  set e := r * m₁ with hedef
  have heM : e ∈ M := M.mul_mem_left r hm₁
  have h1e : 1 - e = s * (m₂ * a) := by rw [← hrs]; abel
  have hcen : IsIdempotentElem (1 - e) := he.one_sub
  have hc : ∀ y, (1 - e) * y = y * (1 - e) := hab _ hcen
  set p := s * m₂ with hpdef
  have hpM : p ∈ M := M.mul_mem_left s hm₂
  have hpa : p * a = 1 - e := by rw [hpdef, mul_assoc, ← h1e]
  set q := (1 - e) * a with hqdef
  have hpq : p * q = 1 - e := by
    calc p * q = (p * (1 - e)) * a := (mul_assoc _ _ _).symm
      _ = (1 - e) * (p * a) := by rw [← hc p, mul_assoc]
      _ = 1 - e := by rw [hpa, hcen.eq]
  have hq1 : q * (1 - e) = q := by
    rw [← hc q, hqdef, ← mul_assoc, hcen.eq]
  have hqp : IsIdempotentElem (q * p) := by
    change q * p * (q * p) = q * p
    calc q * p * (q * p) = q * (p * q) * p := by simp only [mul_assoc]
      _ = q * p := by rw [hpq, hq1]
  have hqpM : q * p ∈ M := M.mul_mem_left q hpM
  have h1eM : 1 - e ∈ M := by
    have : 1 - e = (1 - e) * (q * p) := by
      calc 1 - e = (1 - e) * (1 - e) := hcen.eq.symm
        _ = p * q * (p * q) := by rw [hpq]
        _ = p * (q * p) * q := by simp only [mul_assoc]
        _ = q * p * (p * q) := by rw [← hab _ hqp p]; simp only [mul_assoc]
        _ = (1 - e) * (q * p) := by rw [hpq, hc]
    rw [this]
    exact M.mul_mem_left _ hqpM
  have h1 := M.add_mem heM h1eM
  rw [add_sub_cancel] at h1
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)

/-- **T_100161** (DaRT side codes `0 ∧ 0 ⟹ 3`, with its mirror): *exchange ∧ Abelian ⟹ quasi-duo on
both sides*. -/
@[dart_ring_theorem]
theorem T_100161 : P_47 R ∧ P_40 R → P_96.left R ∧ P_96.right R := by
  rintro ⟨hex, hab⟩
  exact ⟨P_96_left_of_exchange_of_abelian hex hab,
    P_96_left_of_exchange_of_abelian (P_47.symmetric hex) (P_40.symmetric hab)⟩

end DartLean
