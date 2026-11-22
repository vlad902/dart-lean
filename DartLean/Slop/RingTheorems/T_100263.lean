module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingTheorems.T_326

@[expose] public section

universe u

namespace DartLean

/-! # `T_100263` — a local normal ring is a normal domain

**Citation** (`T_100263/CITE.yaml`): The Stacks Project, More on Algebra, Lemma 15.46.6
([06DI](https://stacks.math.columbia.edu/tag/06DI)), preliminary remark of the proof: a normal
ring is one all of whose localizations at primes are normal domains, and a local ring `R` is its
own localization `R_𝔪`.

**Statement vs entry:** generalized.  The entry is *local ∧ commutative: normal ⟺ normal domain*.
The new content is the one-way row *local ∧ normal ⟹ domain* (`T_100263_isDomain`, the LOG row);
with DaRT's `LOG_000326` (normal domain ⟺ domain ∧ normal) it gives the entry's iff, which is
`T_100263`.  Commutativity is not needed as a given (both `P_118` and `P_127` contain it).

**Proof.** `R → R_𝔪` is injective since every `s ∉ 𝔪` is a unit, and `R_𝔪` is a domain. -/

variable {R : Type u} [Ring R]

/-- **T_100263, generalized row**: a local normal ring is a domain. -/
@[dart_ring_theorem]
theorem T_100263 : P_23 R ∧ P_118 R → P_8 R := by
  rintro ⟨hloc, hcomm, hnorm⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsLocalRing R := hloc
  have hm := hnorm (IsLocalRing.maximalIdeal R)
  have := hm.1
  have hinj :
      Function.Injective (algebraMap R (Localization.AtPrime (IsLocalRing.maximalIdeal R))) :=
    IsLocalization.injective (M := (IsLocalRing.maximalIdeal R).primeCompl) _ fun s hs ↦
      (IsLocalRing.notMem_maximalIdeal.mp hs).mem_nonZeroDivisors
  exact hinj.isDomain _

/-- **T_100263**: for a local ring, normal ⟺ normal domain. -/
theorem T_100263_iff :
    P_23 R ∧ P_118 R ↔ P_23 R ∧ P_127 R :=
  and_congr_right_iff.mpr fun hloc => ⟨fun h ↦ T_326.mpr ⟨T_100263 ⟨hloc, h⟩, h⟩, fun h ↦ (T_326.mp h).2⟩

end DartLean
