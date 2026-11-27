module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.FPF.CommFPFHensel
public import DartLean.Slop.FPF.QRingFPFHensel
public import DartLean.Slop.RingTheorems.T_101349.HLocalPruferStableRange

@[expose] public section

universe u

namespace DartLean

/-! # `T_101349` — a ?-ring that is FPF has stable range 1

Generalizes `T_100533` (torch rings).  Its inputs are
C. Faith and D. V. Pillay, *Classification of Commutative FPF Rings*, Notas de Matemática 4,
Universidad de Murcia (1990), Theorem 2.21 (`Q_cl` of a commutative FPF ring is self-injective,
here `CommFPFHensel.injective_fractionRing`) and 2.14 (elements of `Q_cl` integral over `R` lie in
`R`, here `CommFPFHensel.mem_range_of_isIntegral`).  No published source for the rule itself
is known.

**Proof.**  `R` is arithmetical with unique minimal prime `P ≠ 0`, `P` uniserial, `D = R ⧸ P`
an `h`-local domain, `R` not local.  `R` is commutative, so FPF has no side.
1. *`Z = ⋃_{0 ≠ p ∈ P} ann p` is a prime ideal containing `P`, and its complement consists of
   non-zero-divisors.*  (`P` uniserial makes the `ann p` a chain; `P` is nil.)
2. *`Z ⊋ P`*: otherwise for `0 ≠ p ∈ P`, comparing `ap` and `bp` in the chain `P` shows the
   principal ideals of `D` form a chain, so `R` would be local.
3. *Hensel at the prime `Q = Z ⧸ P` of `D`.*  `Q_cl(R) = R[(R ∖ Z)⁻¹]` is self-injective; for
   `z ∈ Z` the annihilator of `z` in `Q_cl` is essential (arithmetical comparability at `Z`).
   `CommFPFHensel.exists_root` (Hensel along singular elements of a self-injective ring) plus
   integrality give both `HLocalSR.HenselCubic Q` and `HLocalSR.HenselQuad Q`.  (For Newton's
   form the lift error lies in `P`; comparing it with `d²z₀`, `z₀ ∈ Z ∖ P`, absorbs it.)
   Steps 1–3 are `QRingFPFHensel.exists_hensel`.
4. *`D` has stable range 1* by `HLocalPSR.stableRangeOne` (`h`-local arithmetical
   domain, Hensel at a nonzero prime), and stable range 1 lifts along `R → D` as `P ⊆ J(R)`.
-/

namespace T101349

open Polynomial CommFPFHensel CommFPFQuotientInjective HLocalSR

variable {R : Type u} [CommRing R]

/-- **A FPF ?-ring has stable range 1.** -/
theorem stableRangeOne (harith : ArithCriterion R) (P : Ideal R) [hPp : P.IsPrime]
    (hP0 : P ≠ ⊥) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hhl : IsHLocal (R ⧸ P))
    (hnl : ¬ IsLocalRing R) (h79 : P_79.left R) (a b x : R) (hx : x * a + b = 1) :
    ∃ y : R, IsUnit (a + y * b) := by
  obtain ⟨Qd, 𝔫₀, hQp, hQ0, h𝔫₀, hQ𝔫, H₁, H₂⟩ :=
    QRingFPFHensel.exists_hensel harith P hP0 hPmin hPuni hnl h79
  have : Qd.IsPrime := hQp
  have : Nontrivial R := ⟨⟨0, 1, fun h => hPp.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ P.zero_mem))⟩⟩
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let mk := Ideal.Quotient.mk P
  -- conclude
  have harithD : ArithCriterion (R ⧸ P) := QRingFPFHensel.arithCriterion_quotient harith P
  obtain ⟨y, hy⟩ := HLocalPSR.stableRangeOne harithD hhl h𝔫₀ hQ𝔫 hQ0 H₁ H₂ (mk a) (mk b) (mk x)
    (by rw [← map_mul, ← map_add, hx, map_one])
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, ?_⟩
  obtain ⟨w, hw⟩ := hy.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hmem : 1 - (a + y * b) * w ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, map_add, map_mul]
    change 1 - (mk a + mk y * mk b) * mk w = 0
    rw [hw, sub_self]
  have := Torch.isUnit_one_sub hPmin hmem
  rw [sub_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end T101349

variable {R : Type u} [Ring R]

/-- **T_101349**: *?-ring ∧ FPF ⟹ stable range 1* (side codes `0 ∧ 2 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_101349 : P_175 R ∧ P_79.{u}.left R → P_27 R := by
  rintro ⟨⟨hc, h159, ⟨P, hP0, hPp, hPmin, hPuni, -, hPhl⟩, hnl⟩, h79⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  obtain ⟨_, harith⟩ := h159
  intro a b x hx
  exact T101349.stableRangeOne (arithCriterion_of_distrib harith) P hP0 hPmin hPuni hPhl hnl
    h79 a b x hx

end DartLean
