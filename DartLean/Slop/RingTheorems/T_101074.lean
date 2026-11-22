module

public import DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_101074` — Goldman domain ∧ Mori domain ⟹ h-local domain

**Citation.**  None (`citation: []`).  A search of the held Mori-domain literature (Barucci,
*Mori domains*, 2000; Barucci–Houston, *On the prime spectrum of a Mori domain*, Comm. Algebra 24
(1996) 3599–3622; Benhissi, *Chain conditions in commutative rings*, 2022, Ch. 11 on Goldman rings)
and a short web search found no statement.  Barucci–Houston prove the dimension bound only under
the extra hypotheses "`(A : A*) ≠ 0`" or "seminormal" (their Thms 2.4, 2.6, Prop. 2.7).

**Proof.**  Let `u ≠ 0` lie in every nonzero prime (Goldman).
1. Finitely many maximal ideals: `T_101045` (Barucci 2000, Thms 3.3 (b), 4.2).
2. Every nonzero prime is maximal (`GoldmanMori.eq_of_le_of_isMaximal`): for a
   nonzero prime `Q ⊊ M` maximal, pick `y ∈ M ∖ Q`; the divisorial chain `(uR : yⁿ)` stabilises
   at `N`, and the least `k` with `y^(N+1) - u ∣ yᵏ` (it exists, since no prime avoiding `y`
   contains `y^(N+1) - u`) leads to a contradiction in both cases `k > N` and `k ≤ N`.  See the
   module docstring of `DartLean.Slop.CommutativeAlgebra.GoldmanMoriDimension`.
3. So every nontrivial ideal lies in finitely many maximal ideals, and a nonzero prime, being
   maximal, lies in exactly one.  No localisation and no `Nontrivial` hypothesis is needed (a
   field is h-local vacuously).
-/

variable {R : Type u} [Ring R]

/-- **T_101074** (matching `T_101074/LOG.yaml`, `0:145 ∧ 0:122 ⟹ 0:166`): *a Goldman domain that is
a Mori domain is h-local.* -/
@[dart_ring_theorem]
theorem T_101074 : P_145 R ∧ P_122 R → P_166 R := by
  rintro ⟨h145, ⟨hc, hd, hwf⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h145
  exact ⟨hc, hd, GoldmanMori.isHLocal hu
    (fun P hP hP0 => mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0) hwf⟩

end DartLean
