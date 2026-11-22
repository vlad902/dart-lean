module

public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

/-! # The NN obstruction without non-reducedness witnesses

`NotJ2.not_isJ2_of_chain` refutes J-2 for a local ring `R` with a prime `p`, `R ⧸ p` regular, and
an increasing chain `J 0 ⊆ J 1 ⊆ ⋯` of ideals exhausting `p`, provided every `R ⧸ J n` has a
nonzero nilpotent (`x ∉ J n`, `x² ∈ J n`).  The witnesses are not needed: it suffices that no
`J n` equals `p`.

* `NotJ2.not_isJ2_of_chain_ne`: same NN algebra `B = R[y] ⧸ (J_n Q_0 ⋯ Q_n)`, which is regular at
  `𝔪B`.  At the closed point `M` over `(𝔪, Q_{m+1})` pick `x ∈ p ∖ J m`, say `x ∈ J m'`; then
  `x · Q_{m+1}` is killed by `∏_{j ≤ m', j ≠ m+1} Q_j ∉ M`, while `x` and `Q_{m+1}` are nonzero in
  `B_M`.  So `B_M` is not a domain, hence not regular.
-/

universe u

namespace DartLean

namespace NotJ2

open Polynomial IsLocalRing

variable {R : Type u} [CommRing R]

/-- A regular local ring is a domain: two nonzero elements with product zero obstruct
regularity. -/
theorem not_isRegularLocalRing_of_mul_eq_zero {B : Type*} [CommRing B] (P : Ideal B) [P.IsPrime]
    (x y : B) (hx0 : algebraMap B (Localization.AtPrime P) x ≠ 0)
    (hy0 : algebraMap B (Localization.AtPrime P) y ≠ 0)
    (hxy : algebraMap B (Localization.AtPrime P) x * algebraMap B (Localization.AtPrime P) y = 0) :
    ¬ IsRegularLocalRing (Localization.AtPrime P) := by
  intro h
  have : IsDomain (Localization.AtPrime P) := inferInstance
  exact (mul_eq_zero.mp hxy).elim hx0 hy0

theorem euclidProd_eq_mul_erase {m n : ℕ} (h : m < n) :
    euclidProd R n = (∏ j ∈ (Finset.range n).erase m, euclidPoly R j) * euclidPoly R m := by
  rw [euclidProd_eq_prod, mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_range.mpr h)]

theorem isCoprime_prod_erase (m n : ℕ) :
    IsCoprime (∏ j ∈ (Finset.range n).erase m, euclidPoly R j) (euclidPoly R m) :=
  IsCoprime.prod_left fun _ hj => isCoprime_euclidPoly (Finset.ne_of_mem_erase hj)

/-- **NN without witnesses.**  Let `(R, 𝔪)` be local, `p` a prime with `R ⧸ p` regular, and
`J 0 ⊆ J 1 ⊆ ⋯ ⊆ p` ideals exhausting `p`, none equal to `p`.  Then `R` is not J-2. -/
theorem not_isJ2_of_chain_ne [IsLocalRing R] (p : Ideal R) [p.IsPrime] [IsRegularRing (R ⧸ p)]
    (J : ℕ → Ideal R) (hmono : Monotone J) (hJp : ∀ n, J n ≤ p) (hcov : ∀ t ∈ p, ∃ n, t ∈ J n)
    (hne : ∀ n, J n ≠ p) : ¬ IsJ2 R := by
  refine not_isJ2_of_not_isOpen (NNAlg J) inferInstance ?_
  set 𝔪 := maximalIdeal R
  have hp𝔪 : p ≤ 𝔪 := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  have hsat : ∀ n a y, a ∉ 𝔪 → a * y ∈ J n → y ∈ J n := fun n a y ha hay => by
    obtain ⟨u, rfl⟩ := (IsLocalRing.notMem_maximalIdeal.mp ha)
    simpa using (J n).mul_mem_left (↑u⁻¹ : R) hay
  have hJ𝔪 : ∀ n, J n ≤ 𝔪 := fun n => (hJp n).trans hp𝔪
  refine not_isOpen_regularLocus_nnAlg_of p 𝔪 hp𝔪 J hJp hcov fun m M hM hQM hIM => ?_
  -- a witness `x ∈ p ∖ J m`, lying in `J m'`
  obtain ⟨x, hxp, hxJ⟩ : ∃ x ∈ p, x ∉ J m := by
    by_contra! h
    exact hne m (le_antisymm (hJp m) h)
  obtain ⟨m', hm'⟩ := hcov x hxp
  have hmm' : m < m' := by
    by_contra! h
    exact hxJ (hmono h hm')
  set L := algebraMap (NNAlg J) (Localization.AtPrime M)
  -- `x ≠ 0` in `B_M`
  have hx0 : L (Ideal.Quotient.mk _ (C x)) ≠ 0 :=
    algebraMap_mk_C_ne_zero 𝔪 J hmono hJ𝔪 hsat M hIM hxJ
  -- `Q_{m+1} ≠ 0` in `B_M`
  have hq0 : L (Ideal.Quotient.mk _ (euclidPoly R (m + 1))) ≠ 0 := by
    intro h0
    rw [IsLocalization.map_eq_zero_iff M.primeCompl] at h0
    obtain ⟨⟨s, hs⟩, hsq⟩ := h0
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hsq
    have h1 : (g * euclidPoly R (m + 1)).map (Ideal.Quotient.mk 𝔪) = 0 :=
      nnIdeal_le_ker_map J _ (fun n t ht => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ𝔪 n ht)) hsq
    rw [Polynomial.map_mul, map_euclidPoly] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right (monic_euclidPoly _).ne_zero
    exact hs (hIM g (by rw [h2]; exact Submodule.zero_mem _))
  -- their product is zero in `B_M`
  have hprod : L (Ideal.Quotient.mk _ (C x)) * L (Ideal.Quotient.mk _ (euclidPoly R (m + 1)))
      = 0 := by
    rw [← map_mul, ← map_mul]
    set s := ∏ j ∈ (Finset.range (m' + 1)).erase (m + 1), euclidPoly R j
    have hsM : Ideal.Quotient.mk (nnIdeal J) s ∉ M := by
      intro hs
      obtain ⟨u, v, huv⟩ := isCoprime_prod_erase (R := R) (m + 1) (m' + 1)
      have h1 := M.add_mem (M.mul_mem_left (Ideal.Quotient.mk _ u) hs)
        (M.mul_mem_left (Ideal.Quotient.mk _ v) hQM)
      rw [← map_mul, ← map_mul, ← map_add, huv, map_one] at h1
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)
    apply algebraMap_eq_zero_of_mul M hsM
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have := mem_nnIdeal J hm'
    rw [euclidProd_eq_mul_erase (show m + 1 < m' + 1 by omega)] at this
    convert this using 1
    ring
  exact not_isRegularLocalRing_of_mul_eq_zero M _ _ hx0 hq0 hprod

end NotJ2

end DartLean
