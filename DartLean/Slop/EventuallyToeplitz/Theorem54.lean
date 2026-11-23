module

public import DartLean.Slop.EventuallyToeplitz.ToeplitzCorner

@[expose] public section

namespace DartLean

namespace Ster2014

universe u v

/-! # Stage 5: Šter's Theorem 5.4 over a clean base ring

Stage **S5**.  J. Šter, *The clean property is not a Morita invariant*, J. Algebra
**420** (2014) 15–38, **Theorem 5.4** (p. 29): *if `R` is clean and separative, every
`A ∈ M_k(S(R, F))` with non-scalar symbol is clean.*

The other files in this folder prove this for `R = F`, but only two declarations there are
field-specific:
`SterT54.cut_clean` (it uses `IsClean.matrix isClean_of_isLocalRing` for `M_k(M_h(F))`) and
`SterT54.isCleanElem_of_not_scalar` (it calls `cut_clean`).  Everything else it uses —
`exists_isHessNormal_det_eq_one` (over `F((X))`), **`exists_isUnit_map_eq_of_det_eq_one`
(`LiftSL`, already for an arbitrary ring surjecting onto a field)**, `isCleanElem_of_schur`,
`isCleanElem_of_corner`, `cornerClean_of_hom`, `blockHom`/`cornerToep` and
`isCleanElem_cornerToep_of_isHessNormal` — is already stated for a general `F`-algebra `A`.

Hence **separativity is not needed**: Šter uses it only through Prop. 4.4 (Perera), and only for
matrices of determinant `1`, which lift along any surjection by transvections.

The files in this folder have therefore been generalised in place: `SterT54.cut_clean_of_isClean`
(`ToeplitzCorner.lean`) and `SterT54.isCleanElem_of_not_scalar_of_isClean` (`Main.lean`) are the
proofs over any clean `A` (with `IsClean.matrix hA` in place of `isClean_of_isLocalRing`), and the
old field statements `cut_clean`, `isCleanElem_of_not_scalar` are now one-line corollaries.
-/

open SterS SterT54 P53

variable {A : Type u} [Ring A] [Nontrivial A] {F : Type v} [Field F] [Algebra F A]

/-- **The cut** (Šter pp. 30, 34, via Lemma 2.1), over a clean base `A`: `B ∈ M_k(S(A, F))` is
clean as soon as its Toeplitz corners `(f T(ψ bᵢⱼ) f)` are clean in `M_k(fSf)` for every `h`. -/
theorem cut_clean' (hA : IsClean A) {k : ℕ} (hk : 0 < k) (B : Matrix (Fin k) (Fin k) ↥(sub A F))
    (hB : ∀ h : ℕ,
      IsCleanElem (Matrix.of fun i j => cornerToep (A := A) h (symbol A F (B i j)))) :
    IsCleanElem B :=
  cut_clean_of_isClean hA hk B hB

end Ster2014

end DartLean
