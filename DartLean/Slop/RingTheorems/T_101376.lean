module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.FPF.QRingFPFHensel
public import DartLean.Slop.RingTheorems.T_101376.HLocalPruferBezout

@[expose] public section

universe u

namespace DartLean

/-! # `T_101376` — a ?-ring that is FPF is Bézout

Let `R` be a ?-ring: arithmetical, with a nonzero uniserial prime `P` contained in every prime,
`D = R ⧸ P` an `h`-local domain, `R` not local.  `R` is commutative, so FPF and Bézout have no
side.

**Proof.**
1. *Hensel at a nonzero prime of `D`* (`QRingFPFHensel.exists_hensel`, shared with `T_101349`):
   `Z = ⋃_{0 ≠ p ∈ P} ann p` is a prime ideal with `Z ⊋ P` whose complement consists of
   non-zero-divisors, `Q_cl(R) = R[(R ∖ Z)⁻¹]` is self-injective (C. Faith and D. V. Pillay,
   *Classification of Commutative FPF Rings*, Notas de Matemática 4, Universidad de Murcia
   (1990), Theorem 2.21, here `CommFPFHensel.injective_fractionRing`), elements of `Q_cl`
   integral over `R` lie in `R` (ibid. 2.14, `CommFPFHensel.mem_range_of_isIntegral`), and
   Hensel along singular elements of the self-injective `Q_cl` gives `HLocalSR.HenselCubic` at
   `Q = Z ⧸ P ≠ 0`.
2. *`D` is Bézout* (`HLocalPBez.isBezout`): an `h`-local Prüfer domain henselian at a nonzero
   prime is Bézout.  Local generators with prescribed value at one maximal ideal and value `0`
   elsewhere are ratios of the two roots of a monic quadratic built by CRT and lifted by
   Hensel at `Q`.
3. *`R` is Bézout* (`T101376.isBezout_of_quotient`).  For `d ∉ P` and `p ∈ P`, `d ∣ p`: at every
   maximal `N`, `R_N` is a chain ring, and `p ∣_N d` would put `d` in `P`.  Given `a, b`, lift a
   generator `d = x a + y b` of the image of `(a, b)` in `D`; if `d ∉ P` then `a - u d, b - v d ∈ P`
   are divisible by `d`, so `(a, b) = (d)`; if `d ∈ P` then `a, b ∈ P` and `(a, b)` is principal
   because `P` is uniserial.

FPF cannot be dropped: `ℤ[√−5] ⋉ ℚ(√−5)/ℤ[√−5]_𝔭` (`𝔭` maximal) is a ?-ring that is not Bézout.
No published source for the rule is known; the only literature inputs are Faith–Pillay 2.14 and 2.21.
-/

namespace T101376

open Polynomial CommFPFHensel CommFPFQuotientInjective HLocalSR

variable {R : Type u} [CommRing R]

/-- In a ring with a prime `P` whose ideals below `P` form a chain and which is locally a chain
ring, every `d ∉ P` divides every `p ∈ P`. -/
theorem dvd_of_mem (harith : ArithCriterion R) {P : Ideal R} [hPp : P.IsPrime]
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q) {d p : R} (hd : d ∉ P) (hp : p ∈ P) : d ∣ p := by
  refine dvd_of_forall_LD fun N hN _ => ?_
  have : N.IsPrime := hN.isPrime
  rcases HLocalPSR.LD_total harith N d p with h | ⟨s, hs, k, hk⟩
  · exact h
  · exfalso
    have hsP : s ∉ P := fun h => hs (hPmin N this h)
    exact (hPp.mem_or_mem (hk ▸ P.mul_mem_right k hp)).elim hsP hd

/-- **Lemma.** For a ?-ring `R` with nonzero minimal prime `P`, if `R ⧸ P` is Bézout then so is
`R`. -/
theorem isBezout_of_quotient (harith : ArithCriterion R) {P : Ideal R} [hPp : P.IsPrime]
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hD : IsBezout (R ⧸ P)) :
    IsBezout R := by
  refine IsBezout.iff_span_pair_isPrincipal.2 fun a b => ?_
  let mk := Ideal.Quotient.mk P
  obtain ⟨g, hg⟩ := (IsBezout.iff_span_pair_isPrincipal.1 hD (mk a) (mk b)).principal
  have hgmem : g ∈ Ideal.span {mk a, mk b} := hg ▸ Ideal.mem_span_singleton_self g
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hgmem
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  set d := x * a + y * b with hd
  have hdg : mk d = g := by rw [← hxy, hd, map_add, map_mul, map_mul]
  have hcof : ∀ z, mk z ∈ Ideal.span {g} → ∃ u : R, z - u * d ∈ P := by
    intro z hz
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hz
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨u, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    rw [map_sub, map_mul, hdg, hu, sub_self]
  have hsub : ∀ z ∈ ({mk a, mk b} : Set (R ⧸ P)), z ∈ Ideal.span {g} := fun z hz => by
    rw [← (show Ideal.span {mk a, mk b} = Ideal.span {g} from hg)]
    exact Ideal.subset_span hz
  obtain ⟨u, hu⟩ := hcof a (hsub _ (Set.mem_insert _ _))
  obtain ⟨v, hv⟩ := hcof b (hsub _ (Set.mem_insert_of_mem _ rfl))
  by_cases hdP : d ∈ P
  · have haP : a ∈ P := by simpa using P.add_mem hu (P.mul_mem_left u hdP)
    have hbP : b ∈ P := by simpa using P.add_mem hv (P.mul_mem_left v hdP)
    rw [Ideal.span_insert]
    rcases hPuni (Ideal.span {a}) (Ideal.span {b}) ((Ideal.span_singleton_le_iff_mem _).2 haP)
      ((Ideal.span_singleton_le_iff_mem _).2 hbP) with h | h
    · exact ⟨b, sup_eq_right.2 h⟩
    · exact ⟨a, sup_eq_left.2 h⟩
  · refine ⟨d, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      have hdvd : ∀ z w, z - w * d ∈ P → z ∈ (Ideal.span {d} : Set R) := by
        intro z w hz
        obtain ⟨k, hk⟩ := dvd_of_mem harith hPmin hdP hz
        exact Ideal.mem_span_singleton.2 ⟨w + k, by linear_combination hk⟩
      rintro z (rfl | hz)
      · exact hdvd _ _ hu
      · rw [Set.mem_singleton_iff.1 hz]; exact hdvd _ _ hv
    · rw [Ideal.span_singleton_le_iff_mem, hd]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- **A FPF ?-ring is Bézout.** -/
theorem isBezout (harith : ArithCriterion R) (P : Ideal R) [hPp : P.IsPrime]
    (hP0 : P ≠ ⊥) (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) (hhl : IsHLocal (R ⧸ P))
    (hnl : ¬ IsLocalRing R) (h79 : P_79.left R) : IsBezout R := by
  obtain ⟨Qd, 𝔫₀, hQp, hQ0, h𝔫₀, hQ𝔫, H, -⟩ :=
    QRingFPFHensel.exists_hensel harith P hP0 hPmin hPuni hnl h79
  have : Qd.IsPrime := hQp
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  exact isBezout_of_quotient harith hPmin hPuni
    (HLocalPBez.isBezout (QRingFPFHensel.arithCriterion_quotient harith P) hhl h𝔫₀ hQ𝔫 hQ0 H)

end T101376

variable {R : Type u} [Ring R]

/-- **T_101376**: *?-ring ∧ FPF ⟹ Bézout* (side codes `0 ∧ 2 ⟹ 2`). -/
@[dart_ring_theorem]
theorem T_101376 : P_175 R ∧ P_79.{u}.left R → P_67.left R := by
  rintro ⟨⟨hc, h159, ⟨P, hP0, hPp, hPmin, hPuni, -, hPhl⟩, hnl⟩, h79⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hc
  obtain ⟨_, harith⟩ := h159
  exact T101376.isBezout (arithCriterion_of_distrib harith) P hP0 hPmin hPuni hPhl hnl h79

end DartLean
