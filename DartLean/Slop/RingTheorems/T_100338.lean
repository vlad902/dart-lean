module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_112
public import DartLean.Slop.RingTheorems.T_180

@[expose] public section

universe u

namespace DartLean

/-! # `T_100338` — a duo Baer ring is CS

**Citation** (`T_100338/CITE.yaml`): G. F. Birkenmeier, J. Y. Kim and J. K. Park, *Quasi-Baer
ring extensions and biregular rings*, Bull. Austral. Math. Soc. 61 (2000), 39–52, remark after
Corollary 1.3: a right duo quasi-Baer ring is right CS.

**Strength relative to the entry.**  The entry is stated with Baer (`PROP_000007`); the proof
only uses that left annihilators of *right annihilators of left ideals* are summands, which is
(the left mirror of) the source's quasi-Baer hypothesis.  No generalization is stated here, since
DaRT has no quasi-Baer property.

Proof (left mirror): left duo makes every left ideal two-sided and every idempotent central
(`T_112_of_left`, `T_180`).  For a left ideal `I` put `X = r(I)` and `D = l(X)`; Baer gives
`D = R e` with a complement.  `I ≤ D` trivially.  If `0 ≠ x ∈ K ≤ D` with `K ⊓ I = 0`, then
`I x ⊆ I ∩ K = 0`, so `x ∈ X`, hence `e x = 0`; but `x ∈ R e` gives `x = x e = e x = 0`. -/

variable {R : Type u} [Ring R]

/-- Left mirror of **T_100338**: *left duo ∧ Baer ⟹ left CS*. -/
theorem T_100338_left : P_84.left R ∧ P_7 R → P_110.left R := by
  rintro ⟨hduo, hbaer⟩ I _
  have hab : P_40 R := T_180 (T_112_of_left hduo)
  have htwo : ∀ J : Ideal R, J.IsTwoSided := hduo
  set X : Set R := {x | ∀ i ∈ I, i * x = 0} with hX
  obtain ⟨N, hN⟩ := hbaer X
  obtain ⟨e, he, hD⟩ := (P7.isCompl_iff_eq_span _).mp ⟨N, hN⟩
  refine ⟨leftAnnihilator X, ⟨N, hN⟩, fun i hi x hx => hx i hi, ?_⟩
  intro K hKD hK hcon
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  apply hx0
  have hxX : x ∈ X := by
    intro i hi
    have h1 : i * x ∈ I := by have := htwo I; exact I.mul_mem_right x hi
    have h2 : i * x ∈ K := K.smul_mem i hxK
    have : i * x ∈ I ⊓ K := ⟨h1, h2⟩
    rw [hcon] at this
    exact (Submodule.mem_bot R).mp this
  have hex : e * x = 0 := by
    have : e ∈ leftAnnihilator X := by rw [hD]; exact Ideal.mem_span_singleton_self e
    exact this x hxX
  have hxe : x * e = x := by
    have hxD : x ∈ Ideal.span {e} := hD ▸ hKD hxK
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxD
    rw [smul_eq_mul, mul_assoc, he.eq]
  rw [← hxe, ← hab e he x, hex]

/-- **T_100338** (DaRT side codes `3 ∧ 0 ⟹ 3`): *right duo ∧ Baer ⟹ right CS*. -/
@[dart_ring_theorem]
theorem T_100338 : P_84.right R ∧ P_7 R → P_110.right R := fun ⟨hd, hb⟩ =>
  T_100338_left (R := Rᵐᵒᵖ) ⟨hd, (P_7.symmetric_iff R).mp hb⟩

end DartLean
