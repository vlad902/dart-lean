module

public import DartLean.Slop.BaerCleanHelpers

@[expose] public section

namespace DartLean

/-! # `T_101866` — Baer ∧ π-regular ∧ top regular ⟹ clean

**Statement.** *"ring is Baer AND ring is π-regular AND ring is top regular ===> ring is clean"*
(`T_101866/LOG.yaml`). In particular every von Neumann regular Baer ring is clean.

**Proof.** This project's own; no published source is known. (Cf. Cui–Huang–Wu, *On cleanness of
von Neumann algebras* (2022), Question 1.1, which asks which von Neumann algebras — Baer exchange
rings — are clean; the C*-algebraic answer of Cui–Ma–Yuan, arXiv:2611.15407 (2026), is
analytic and does not cover abstract Baer rings.) Full details are in
`DartLean/Slop/BaerCleanHelpers.lean` (`BaerClean.isClean_of_baer_piRegular`).

1. *Saturation.* For `a ∈ R`, let `kR` be the least summand `eR` with `a x ∈ eR → x ∈ eR`
   (Baer: an intersection of summands is a right annihilator, hence a summand). Then
   `(1-k) a k = 0`; the corner `k - kak` of `1 - a` has zero left annihilator in `kRk` and
   `(1-k)a(1-k)` has zero right annihilator in `(1-k)R(1-k)`. Corners of π-regular rings are
   π-regular, so cancelling in `uⁿ y uⁿ = uⁿ` makes these one-sided invertible.
2. *Parity.* If `l v = 1` in a Baer ring `T` with `T/J` regular, put `d = 1 - vl`; the right
   annihilators `E = r{d l^(2i+1)}`, `O = r{d l^(2i)}` are swapped by `v` and `l`, `d ∈ E`,
   `dO = 0`. Modulo `J`, regularity splits `S = I ⊕ X ⊕ Y ⊕ W` with `Ē = I ⊕ X`, `Ō = I ⊕ Y`,
   and `v̄ - (c₂ + c₂(v̄ - l̄)c₃)` is block triangular with invertible diagonal blocks.
   π-regularity makes `J` nil, so the idempotent lifts and the unit lifts: `v` is clean in `T`.
   Applied in `kRk` (via `Tᵐᵒᵖ`) and in `(1-k)R(1-k)` (Baer, π-regular and top regular pass to
   corners: `MP_7`).
3. A block-triangular element whose diagonal corners are clean is clean. ∎
-/

/-- **`T_101866`**: a Baer, π-regular ring with von Neumann regular top is clean. -/
@[dart_ring_theorem]
theorem T_101866 {R : Type*} [Ring R] : P_7 R ∧ P_46 R ∧ P_31 R → P_52 R := by
  rintro ⟨h7, h46, h31⟩ a
  exact BaerClean.isClean_of_baer_piRegular h7 h46 h31 a

end DartLean
