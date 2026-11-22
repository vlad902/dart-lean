module

public import DartLean.Slop.FPF.FPFSemiArtinianHelpers
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100988` — FPF (L) ∧ semi-Artinian (R) ∧ nonsingular (R) ⟹ semisimple

**Proof** (this project's own; no literature source found: the closest result, Page's
Proposition 3.39 in Faith–Page, *FPF Ring Theory* (1984), gives only a subdirect product of
semisimple rings for right FPF nonsingular rings with essential right socle).
Let `R` be left FPF, right semi-Artinian and right nonsingular.

1. *Projective minimal right ideals detect every `y ≠ 0`.* `r(y)` is not essential (right
   nonsingular), so a right ideal `K ≠ 0` has `K ∩ r(y) = 0`; it contains a minimal right ideal
   `zR` (right semi-Artinian), and `y z ≠ 0`. Again `r(z)` is not essential: a complement `K₂`
   has `z K₂ = z R`, so `z = z k` with `k ∈ K₂`; then `k² - k ∈ K₂ ∩ r(z) = 0`, and
   `kR ≅ zR` (`x ↦ z x`) is minimal. Finally `y z k = y z ≠ 0`.
2. *Finitely many ideals `R e R`* (as in `T_100985`: independence of the distinct `ReR`, the
   faithful generators `R ⧸ H_E ⊕ R ⧸ H_{Eᶜ}`, and no copy of `P(ι)` in a semi-Artinian ring).
3. For representatives `e₁, …, eₙ`, `⊕ R eᵢ` is f.g. and faithful (by 1), hence a generator with
   trace in `Σ R eᵢ R ⊆ soc(R_R)`; so `R_R` is semisimple.

This also gives `FPF (L) ∧ semiprime ∧ semi-Artinian (R) ⟹ semisimple` (semiprime with essential
right socle is right nonsingular). Engine:
`FPFSemiArtinian.isSemisimpleRing_of_P_79` (`DartLean/Slop/FPF/FPFSemiArtinianHelpers.lean`).
-/

/-- **FPF (L) ∧ semi-Artinian (R) ∧ nonsingular (R) ⟹ semisimple.** -/
@[dart_ring_theorem]
theorem T_100988 {R : Type u} [Ring R] :
    P_79.left R ∧ P_177.right R ∧ P_73.right R → P_5 R := by
  rintro ⟨hfpf, hsA, hns⟩
  exact FPFSemiArtinian.isSemisimpleRing_of_P_79 hfpf (Or.inr hsA) fun y hy =>
    FPFSemiArtinian.exists_of_nonsingular_op hns hsA hy

/-- The mirror: **FPF (R) ∧ semi-Artinian (L) ∧ nonsingular (L) ⟹ semisimple.** -/
theorem T_100988_mirror {R : Type u} [Ring R] :
    P_79.right R ∧ P_177.left R ∧ P_73.left R → P_5 R := by
  rintro ⟨hfpf, hsA, hns⟩
  have : IsSemisimpleRing Rᵐᵒᵖ := T_100988 (R := Rᵐᵒᵖ)
    ⟨hfpf, (RingProperty.left_iff_right_op R).mp hsA, (RingProperty.left_iff_right_op R).mp hns⟩
  exact isSemisimpleRing_mulOpposite_iff.mp this

end DartLean
