module

public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Distributive.QRingRefutations
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100500` — an almost maximal ring is not a ?-ring

**Citation:** D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. 75 (1953) 79–90,
Props. 11, 13, 14 (a commutative linearly compact ring is a finite product of local rings); here
only the domain case is needed (`isLocalRing_of_isLinearlyCompact`).

Proof: `P ≠ 0`, so `R ⧸ P` is a linearly compact domain, hence local.  Every maximal ideal `M` of
`R` contains `P`, and the image of `M` consists of non-units of `R ⧸ P` (`P ⊆ M`), so
`M` is the preimage of the maximal ideal of `R ⧸ P`.  Hence `R` is local, contradicting the
definition of a ?-ring.

**What the proof uses** (not DaRT-expressible): only that `R ⧸ P` is linearly compact for the
least prime `P`; arithmeticity, uniseriality and the h-local clause are not used. -/

variable {R : Type u} [Ring R]

/-- **T_100500** (DaRT side codes `0 ⟹ ¬0`): an almost maximal ring is not a ?-ring. -/
@[dart_ring_theorem]
theorem T_100500 : P_174 R → ¬ P_175 R := by
  rintro ⟨hc174, h174⟩ ⟨hcomm, -, ⟨P, hP0, hP, hmin, -, hdom, -⟩, hnl⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, hlc⟩ := h174 P hP0
  have : IsLocalRing (R ⧸ P) := isLocalRing_of_isLinearlyCompact hlc
  have key : ∀ M : Ideal R, M.IsMaximal →
      M = (IsLocalRing.maximalIdeal (R ⧸ P)).comap (Ideal.Quotient.mk P) := by
    intro M hM
    refine hM.eq_of_le (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top) ?_
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ P)
    have h1 : x * y - 1 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy, ← hu, u.mul_inv,
        sub_self]
    have : (1 : R) ∈ M := by
      have := M.sub_mem (M.mul_mem_right y hx) (hmin M hM.isPrime h1)
      simpa using this
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨N, hN, hNM⟩ := QRing.exists_maximal_ne hnl hM
  exact hNM ((key N hN).trans (key M hM).symm)

end DartLean
