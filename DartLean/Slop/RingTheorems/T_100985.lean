module

public import DartLean.Slop.FPF.FPFSemiArtinianHelpers
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100985` — FPF (L) ∧ semiprime ∧ semi-Artinian (L) ⟹ semisimple

**Proof** (this project's own; no literature source found: the closest result, Page's
Proposition 3.39 in Faith–Page, *FPF Ring Theory* (1984), gives only a subdirect product of
semisimple rings for right FPF nonsingular rings with essential right socle).
Let `R` be left FPF, semiprime and left semi-Artinian, and `S = soc(R_R)`.

1. *`l(S) = 0`, witnessed by minimal right ideals `fR`.* For `y ≠ 0`, `R y ≅ R ⧸ l(y)` contains a
   minimal left ideal `V` (semi-Artinian). By Brauer's lemma `V = R f`, `f² = f`, and since `R` is
   semiprime `f R` is a minimal right ideal (`f R f` is a division ring). As `f ∈ R y`,
   `f = f² ∈ R y f`, so `y f ≠ 0`.
2. *Finitely many ideals `R e R`.* For idempotents `e` with `eR` minimal the distinct ideals
   `ReR` are independent (a common simple right submodule would give `eR ≅ fR`, hence
   `ReR = RfR`). For each `E` the faithful f.g. module `R ⧸ H_E ⊕ R ⧸ H_{Eᶜ}` is a generator,
   giving `c_E` acting as `1` on `H_E` and `0` on `H_{Eᶜ}`: a copy of `P(ι)` in
   `R ⧸ r(S)`, which a semi-Artinian ring cannot contain for infinite `ι` (a cyclic semisimple
   `R c̄_E` would have an infinite strictly ascending chain).
3. *Conclusion.* For representatives `e₁, …, eₙ`, `⊕ R eᵢ` is f.g. and faithful (by 1), hence a
   generator, and its trace lies in `Σ R eᵢ R ⊆ S`. So `1 ∈ S` and `R_R` is semisimple.

The engine is
`FPFSemiArtinian.isSemisimpleRing_of_P_79` (`DartLean/Slop/FPF/FPFSemiArtinianHelpers.lean`), which
also yields `T_100988`.
-/

/-- **FPF (L) ∧ semiprime ∧ semi-Artinian (L) ⟹ semisimple.** -/
@[dart_ring_theorem]
theorem T_100985 {R : Type u} [Ring R] :
    P_79.left R ∧ P_11 R ∧ P_177.left R → P_5 R := by
  rintro ⟨hfpf, h11, hsA⟩
  exact FPFSemiArtinian.isSemisimpleRing_of_P_79 hfpf (Or.inl hsA) fun y hy =>
    FPFSemiArtinian.exists_of_semiprime h11 hsA hy

/-- The mirror: **FPF (R) ∧ semiprime ∧ semi-Artinian (R) ⟹ semisimple.** -/
theorem T_100985_right {R : Type u} [Ring R] :
    P_79.right R ∧ P_11 R ∧ P_177.right R → P_5 R := by
  rintro ⟨hfpf, h11, hsA⟩
  have : IsSemisimpleRing Rᵐᵒᵖ := T_100985 (R := Rᵐᵒᵖ) ⟨hfpf, P_11.symmetric h11, hsA⟩
  exact isSemisimpleRing_mulOpposite_iff.mp this

end DartLean
