module

public import DartLean.Slop.RingTheorems.T_100332
public import DartLean.Slop.RingTheorems.T_100657

@[expose] public section

universe u

namespace DartLean

/-! # `T_100840` — Nagata ∧ left FPF ⟹ excellent

**Citations.** `T_100840/CITE.yaml`: Endo's theorem (S. Endo, *Completely faithful modules and
quasi-Frobenius algebras*, J. Math. Soc. Japan 19 (1967) 437–456), as stated in T. G. Faticoni,
*FPF rings I: the Noetherian case*, Comm. Algebra 13 (1985) 2119–2136: a commutative Noetherian
FPF ring is a finite product of Dedekind domains and a QF ring, so it has Krull dimension `≤ 1`.
`T_100840/CITE_2.yaml`: R. C. Heitmann, *A locally Nagata PID that is not Nagata*, J. Pure Appl.
Algebra 226 (2022) 106985, Proposition 1.1: a one-dimensional Nagata ring is excellent.

**Proof here.**  Nagata includes commutative and Noetherian.
1. *Krull dimension `≤ 1`* (`NoetherianFPF.krullDimLE_one`), from the steps of `T_100657` rather
   than the structure theorem: let `p` be a prime that is neither minimal nor maximal, and
   `p ⊊ 𝔪` maximal.  `𝔪` is not minimal, so by `T_100657`'s steps 1–3 every `x ∈ p` has `s x = 0`
   for some `s ∉ 𝔪`.  For a minimal prime `q ⊆ p` this puts `x ∈ q`, so `p = q` is minimal.
2. A Nagata ring of dimension `≤ 1` is excellent (`T_100332_le_one`, Heitmann Prop. 1.1).

The FPF side is immaterial (the ring is commutative), whence the mirror.
-/

namespace NoetherianFPF

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A commutative Noetherian (left) FPF ring has Krull dimension `≤ 1`. -/
theorem krullDimLE_one (hfpf : P_79.left R) : Ring.KrullDimLE 1 R := by
  refine Ring.KrullDimLE.mk₁ fun p hp => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hpmin, hpmax⟩ := hcon
  obtain ⟨m', hm', hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hlt : p < m' := lt_of_le_of_ne hpm fun h => hpmax (h ▸ hm')
  obtain ⟨q, hqmin, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  have hmin : m' ∉ minimalPrimes R := by
    intro hmin'
    exact (lt_of_le_of_lt hqp hlt).not_ge (hmin'.2 hqmin.1 (hqp.trans hpm))
  obtain ⟨φ, x₀, hu⟩ := exists_linearMap hfpf hm' fun y hy => ann_eq_zero hfpf hm' hmin hy
  have hpq : p ≤ q := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := exists_smul_eq_zero (m := m') hu hp hlt hx
    have : s * x ∈ q := hsx ▸ q.zero_mem
    exact (hqmin.1.1.mem_or_mem this).resolve_left fun h => hs (hqp.trans hpm h)
  exact hpmin (le_antisymm hpq hqp ▸ hqmin)

end NoetherianFPF

variable {R : Type u} [Ring R]

/-- **T_100840** (`T_100840/LOG.yaml`, side codes `0:140 ∧ 2:79 ⟹ 0:136`): *Nagata ∧ left FPF ⟹
excellent.* -/
@[dart_ring_theorem]
theorem T_100840 : P_140 R ∧ P_79.left R → P_136 R := by
  rintro ⟨h140, h79⟩
  obtain ⟨hcomm, -, hN⟩ := id h140
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hN
  have := NoetherianFPF.krullDimLE_one h79
  refine T_100332_le_one ⟨h140, ?_⟩
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact_mod_cast Ring.krullDimLE_iff.mp this

/-- **T_100840, mirror** (side codes `0:140 ∧ 3:79 ⟹ 0:136`). -/
theorem T_100840_right : P_140 R ∧ P_79.right R → P_136 R := by
  rintro ⟨h140, h79⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_136).mpr
    (T_100840 (R := Rᵐᵒᵖ) ⟨P_140.symmetric h140, h79⟩)

end DartLean
