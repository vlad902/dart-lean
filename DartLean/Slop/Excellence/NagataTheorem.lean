module

public import DartLean.Slop.Excellence.NagataMonogenic

@[expose] public section

/-! # Nagata's theorem: a Nagata ring is universally Japanese

**Stacks [0334](https://stacks.math.columbia.edu/tag/0334)** (Algebra, Proposition 10.162.15,
(1) ⟹ (3)); M. Nagata, *Local Rings* (1962), (36.5); Matsumura, *Commutative Algebra* (1980),
(31.H) Theorem 72: *if `R` is Noetherian and `R ⧸ p` is N-2 for every prime `p`, then every
finite-type `R`-algebra which is a domain is N-2*, i.e. `R` is universally Japanese (`P_139`).

The proof follows Stacks.  Step 1 (`IsNagata.mvPolynomial`) inducts on the number of variables
via `MvPolynomial.finSuccEquiv`.  Step 2 (`IsNagata.polynomial`) and Steps 3–4
(`isN2_of_adjoin_eq_top`) are in `DartLean/Slop/Excellence/NagataMonogenic.lean`.  Step 5 is in
`DartLean/Slop/Excellence/NagataStep5.lean` (the local core, via Stacks 0330 and 0331) and
`DartLean/Slop/Excellence/NagataStep5Global.lean` (via Stacks 0333).  The statement is exactly the one consumed by
`DartLean/Slop/Completion/MarotLifting.lean`.
-/

namespace DartLean

universe u

/-- **Stacks 0334, Step 1.**  A polynomial ring in finitely many variables over a Nagata ring is
Nagata. -/
theorem IsNagata.mvPolynomial {R : Type u} [CommRing R] (hR : IsNagata R) :
    ∀ n : ℕ, IsNagata (MvPolynomial (Fin n) R)
  | 0 => hR.of_ringEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | n + 1 => (IsNagata.polynomial (IsNagata.mvPolynomial hR n)).of_ringEquiv
      (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

/-- **Nagata's theorem** (Stacks [0334](https://stacks.math.columbia.edu/tag/0334)): a Noetherian
ring all of whose quotients by primes are N-2 is universally Japanese. -/
@[stacks 0334]
theorem P_139_of_isN2_quotient (R : Type u) [CommRing R] [IsNoetherianRing R]
    (h : ∀ p : Ideal R, p.IsPrime → IsN2 (R ⧸ p)) : P_139 R := by
  have hR : IsNagata R := ⟨inferInstance, h⟩
  dsimp [P_139]
  refine ⟨⟨⟨mul_comm⟩⟩, fun A _ _ hft _ => ?_⟩
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  exact (isN2_of_surjective_of_isNagata (hR.mvPolynomial n) f.toRingHom hf).isJapanese

end DartLean
