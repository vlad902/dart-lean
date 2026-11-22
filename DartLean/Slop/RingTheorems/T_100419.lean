module

public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.RingProperties.P_106.Meta
public import DartLean.Slop.Valuation.FGCWaist

@[expose] public section

universe u

namespace DartLean

/-! # `T_100419` — an FGC ring is Ikeda–Nakayama

**Citation** (`T_100419/CITE.yaml`): P. Vámos, *The decomposition of finitely generated modules
and fractionally self-injective rings*, J. London Math. Soc. (2) 16 (1977) 209–220.  The entry
uses Vámos's classification (maximal valuation rings, almost maximal h-local Bézout domains,
torch rings).  The statement is exactly the entry's.

The proof needs less than the classification.  An FGC ring is a finite product of FGC rings with
a least prime (`IsFGCRing.exists_idempotent_decomposition`, from Brandal–Wiegand's finiteness of
minimal primes).  Each factor is arithmetical (its localizations at maximal ideals are almost
maximal valuation rings, Gill) and the ideals below its least prime form a chain (Vámos, Lemma 9,
`IsFGCRing.le_total_of_le_minimalPrime`).  Such a ring is IN
(`InjectivityRules.P_106_left_of_least_prime`, the T_100415 engine), and IN passes to finite products
(`MP_5_P_106`). -/

variable {R : Type u} [Ring R]

/-- An FGC ring with a least prime is IN. -/
theorem isFGCRing_P_106_of_least {A : Type u} [CommRing A] (hA : IsFGCRing A) {P : Ideal A}
    (hP : P.IsPrime) (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) : P_106.left A := by
  have h159 : P_159 A := (P_159_iff_commRing A).mpr fun m _ =>
    (hA.isAlmostMaximalValuation_localization m).1
  exact InjectivityRules.P_106_left_of_least_prime ((P_159_iff_arithCriterion A).mp h159) hP hmin
    (hA.le_total_of_le_minimalPrime hP hmin)

/-- **FGC ⟹ IN** for a commutative ring. -/
theorem isFGCRing_P_106 {A : Type u} [CommRing A] (hA : IsFGCRing A) : P_106.left A := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · intro B C a
    constructor
    · intro _
      exact ⟨0, 0, fun _ _ => mul_zero _, fun _ _ => mul_zero _, Subsingleton.elim _ _⟩
    · rintro ⟨b, c, hb, hc, rfl⟩ y hy
      rw [Submodule.mem_inf] at hy
      rw [mul_add, hb y hy.1, hc y hy.2, add_zero]
  obtain ⟨ι, hι, e, hbij, hleast⟩ := hA.exists_idempotent_decomposition
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one (hbij.1 (Subsingleton.elim (_ : ∀ i, A ⧸ Ideal.span {1 - e i}) _))
  have hfac : ∀ i, P_106.left (A ⧸ Ideal.span {1 - e i}) := fun i => by
    obtain ⟨P, hP, hmin⟩ := hleast i
    exact isFGCRing_P_106_of_least (hA.quotient _) hP hmin
  exact P_106.well_defined (RingEquiv.ofBijective _ hbij).symm
    (MP_5_P_106 (ι := ι) (fun i => A ⧸ Ideal.span {1 - e i}) hfac)

/-- **T_100419**: an FGC ring is Ikeda–Nakayama on both sides. -/
@[dart_ring_theorem]
theorem T_100419 : P_168 R → P_106.left R ∧ P_106.right R := by
  rintro ⟨hcomm, hfgc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have h := isFGCRing_P_106 hfgc
  exact ⟨h, P_106.well_defined (RingEquiv.toOpposite R) h⟩

end DartLean
