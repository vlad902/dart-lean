module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

universe u

namespace DartLean

/-! # `T_100396` — a finite-dimensional J-2 Prüfer domain is Dedekind

**Citation.** No published source identified; the argument is this project's own.

**Proof.**  Each `V = R_𝔪` is a valuation domain (`valuationRing_localization_atPrime`, Prüfer)
of dimension `≤ k`, hence with finitely many primes, and J-2.  Then `V` is a field or a DVR
(`NotJ2.isPrincipalIdealRing_of_isJ2`):
* if `𝔪_V` is not principal, `𝔪_V` is a nonzero idempotent ideal; an element `a` avoiding the
  finitely many smaller primes has `√(aV) = 𝔪_V`, the iterated square roots `bₙ` of `a` give a
  chain `bₙV` exhausting `𝔪_V`, and NN refutes J-2;
* if `𝔪_V = (π)` and `q = ⋂ πⁿV ≠ 0`, then `V ⧸ q` is a DVR, and either `V_q` has non-principal
  maximal ideal (previous case for `V_q`) or `qV_q = (a)` and the chain `a/πⁿ` exhausting `q`
  makes NN at `p = q` refute J-2 (this replaces the rank-2 TE construction of the entry; no
  value-group computation is needed).
So `R` has dimension `≤ 1`; for `a ≠ 0`, `R ⧸ (a)` is a zero-dimensional J-2 ring, hence has
finitely many primes (BOOL); with Noetherian localizations this makes `R` Noetherian, and `R` is
Dedekind (`NotJ2.isDedekindDomain_of_prufer_of_isJ2`).

**Generalization.** `T_100396_of_le`: the hypothesis `dim R = k` is weakened to `dim R ≤ k`, for
every `k : ℕ` (the entry's rows are `k = 1, 2`). -/

variable {R : Type u} [Ring R]

/-- **T_100396, uniform form**: Prüfer domain ∧ `dim R ≤ k` ∧ J-2 ⟹ Dedekind domain, for every `k`. -/
theorem T_100396_of_le (k : ℕ) (h : P_112 R ∧ ringClassicalKrullDim R ≤ k ∧ P_134 R) :
    P_111 R := by
  obtain ⟨⟨hc, hdom, hpruf⟩, hdim, ⟨_, hJ⟩⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, NotJ2.isDedekindDomain_of_prufer_of_isJ2 hpruf hJ (Or.inr ⟨k, ?_⟩)⟩
  rwa [← ringClassicalKrullDim_eq_ringKrullDim]

/-- **`T_100396`** (T_100396, row 1, `T_100396/LOG.yaml`): Prüfer domain ∧ classical Krull
dimension `1` ∧ J-2 ⟹ Dedekind domain. -/
@[dart_ring_theorem]
theorem T_100396 (h : P_112 R ∧ ringClassicalKrullDim R = 1 ∧ P_134 R) : P_111 R :=
  T_100396_of_le 1 ⟨h.1, by rw [h.2.1]; exact_mod_cast le_rfl, h.2.2⟩

/-- **`T_100396_2`** (T_100396, row 2, `T_100396/LOG_2.yaml`): Prüfer domain ∧ classical Krull
dimension `2` ∧ J-2 ⟹ Dedekind domain. -/
@[dart_ring_theorem]
theorem T_100396_2 (h : P_112 R ∧ ringClassicalKrullDim R = 2 ∧ P_134 R) : P_111 R :=
  T_100396_of_le 2 ⟨h.1, by rw [h.2.1]; exact_mod_cast le_rfl, h.2.2⟩

end DartLean
