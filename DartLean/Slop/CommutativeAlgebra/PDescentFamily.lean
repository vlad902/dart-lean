module

public import DartLean.Slop.CommutativeAlgebra.DerivationExistenceGeneral

@[expose] public section

universe u v w

namespace DartLean

open MvPowerSeries MvPowerSeriesSub SubfieldFamily

/-! # `p`-descent families and Stacks 07PH for a general base

Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) is proved in
`DartLean/Slop/CommutativeAlgebra/DerivationExistenceGeneral.lean` for `B` module-finite over
`A = k⟦x₁, …, x_n⟧`.  Stacks' own proof, however, works verbatim for
`A = k⟦x₁, …, x_n⟧[y₁, …, y_m]`, and Stacks
[07PR](https://stacks.math.columbia.edu/tag/07PR) is stated for exactly that ring.

The only thing the proof uses about `A` is the family of subrings
`A_J = k_J⟦x₁ ^ p, …, x_n ^ p⟧` produced by Stacks
[07P5](https://stacks.math.columbia.edu/tag/07P5) (Stacks' Lemma
`more-algebra-lemma-power-series-ring-subfields`).  This file isolates the properties of that
family into a structure `PDescentFamily`, re-proves 07PH from it verbatim, and records that
`k⟦x₁, …, x_n⟧` carries such a family.  The companion file
`DartLean/Slop/CommutativeAlgebra/PDescentPolynomial.lean` transports a family from `A` to `A[X]`, which is the
missing polynomial-variable half of 07PR.
-/

/-- **The data of Stacks [07P5](https://stacks.math.columbia.edu/tag/07P5) for a base ring.**
A `p`-descent family for a domain `A` of characteristic `p` is a downward-directed family of
subrings `sub J ⊆ A`, over each of which `A` is module-finite, with a smallest member `zero`
which is exactly the set of `p`-th powers of `A`, whose intersection is `zero`, and each of whose
members is *divisor-closed* in `A` (`div`).

For `A = k⟦x₁, …, x_n⟧` this is `sub J = k_J⟦x^p⟧` for a `p`-basis-indexed family of subfields
`k_J ⊆ k`, and `zero = k^p⟦x^p⟧`. -/
structure PDescentFamily (A : Type u) [CommRing A] (p : ℕ) (ι : Type v) where
  /-- The members of the family. -/
  sub : ι → Subring A
  /-- The smallest member; morally `A ^ p`. -/
  zero : Subring A
  /-- The index type is nonempty. -/
  nonempty : Nonempty ι
  /-- Every member contains `zero`. -/
  zero_le : ∀ J, zero ≤ sub J
  /-- The family is downward directed. -/
  directed : ∀ J J', ∃ J'', sub J'' ≤ sub J ∧ sub J'' ≤ sub J'
  /-- `zero` contains every `p`-th power. -/
  pow_mem : ∀ a : A, a ^ p ∈ zero
  /-- Every element of `zero` is a `p`-th power. -/
  exists_pow : ∀ a ∈ zero, ∃ b : A, b ^ p = a
  /-- `A` is module-finite over each member. -/
  finite : ∀ J, Module.Finite (↥(sub J)) A
  /-- Each member is divisor-closed: `Frac (sub J) ∩ A = sub J`. -/
  div : ∀ (J) (f v u : A), v ∈ sub J → u ∈ sub J → v ≠ 0 → f * v = u → f ∈ sub J
  /-- The intersection of the family is `zero`. -/
  inter : ∀ f : A, (∀ J, f ∈ sub J) → f ∈ zero

/-- **The conclusion of Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) as a predicate on
the base ring.**  `A` *detects non-`p`-th-powers* if for every domain `B` module-finite over `A`
via an injective structure map, every element of `B` which is not a `p`-th power in `Frac B` is
detected by a derivation of `B`. -/
def HasDerivationDetectingNonPow (A : Type u) [CommRing A] (p : ℕ) : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B],
    Function.Injective (algebraMap A B) →
    ∀ (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [CharP L p]
      (f : B), (∀ u : L, u ^ p ≠ algebraMap B L f) → ∃ D : Derivation ℤ B B, D f ≠ 0

namespace PDescentFamily

variable {A : Type u} [CommRing A] {p : ℕ} {ι : Type v}

/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) from a `p`-descent family.**
This is the proof of `exists_derivation_ne_zero_of_notMem_pow_mvPowerSeries_of_injective` with the
concrete family `k_J⟦x^p⟧` replaced by an abstract `PDescentFamily`. -/
theorem exists_derivation_ne_zero [hp : Fact p.Prime] (F : PDescentFamily A p ι)
    {B : Type w} [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B))
    {L : Type w} [Field L] [Algebra B L] [IsFractionRing B L] [CharP L p]
    {f : B} (hf : ∀ u : L, u ^ p ≠ algebraMap B L f) :
    ∃ D : Derivation ℤ B B, D f ≠ 0 := by
  classical
  have : ExpChar L p := ExpChar.prime hp.out
  have hne : Nonempty ι := F.nonempty
  set φ : A →+* L := (algebraMap B L).comp (algebraMap A B) with hφ
  have hφinj : Function.Injective φ := (IsFractionRing.injective B L).comp hinj
  set K0 : Subfield L := fracImage φ F.zero with hK0
  set KJ : ι → Subfield L := fun J => fracImage φ (F.sub J) with hKJ
  -- `K0` consists of `p`-th powers
  have hK0pow : K0 ≤ (frobenius L p).fieldRange := by
    rintro z ⟨u, hu, v, hv, hv0, hz⟩
    obtain ⟨a, ha⟩ := F.exists_pow u hu
    obtain ⟨b, hb⟩ := F.exists_pow v hv
    have hb0 : φ b ≠ 0 := by
      intro hcon
      exact hv0 (by rw [← hb, map_pow, hcon, zero_pow hp.out.ne_zero])
    refine ⟨φ a / φ b, ?_⟩
    change (φ a / φ b) ^ p = z
    rw [div_pow, ← map_pow, ← map_pow, ha, hb, eq_comm, eq_div_iff hv0]
    exact hz
  -- the family `KJ` is directed with intersection `K0`
  have hdirected : IsDirectedInter KJ K0 := by
    refine ⟨hne, ?_, fun J => fracImage_mono φ (F.zero_le J), ?_⟩
    · intro a b
      obtain ⟨c, hca, hcb⟩ := F.directed a b
      exact ⟨c, fracImage_mono φ hca, fracImage_mono φ hcb⟩
    · intro z hz
      obtain ⟨a, -, b, -, hb0, hzb⟩ := hz (Classical.arbitrary ι)
      obtain ⟨g', f', hg'A0, hg'0, hzg'⟩ :
          ∃ g' f' : A, g' ∈ F.zero ∧ φ g' ≠ 0 ∧ z * φ g' = φ f' := by
        have hps : b ^ p = b * b ^ (p - 1) := by
          rw [← pow_succ']
          congr 1
          have := hp.out.pos
          omega
        refine ⟨b ^ p, a * b ^ (p - 1), F.pow_mem b, ?_, ?_⟩
        · rw [map_pow]; exact pow_ne_zero _ hb0
        · rw [hps]
          simp only [map_mul]
          rw [← hzb]
          ring
      have hf'J : ∀ J, f' ∈ F.sub J := by
        intro J
        obtain ⟨u, hu, v, hv, hv0, hzv⟩ := hz J
        have hv0' : v ≠ 0 := by
          intro hcon
          exact hv0 (by rw [hcon, map_zero])
        refine F.div J f' v (g' * u) hv
          (Subring.mul_mem _ (F.zero_le J hg'A0) hu) hv0' ?_
        apply hφinj
        rw [map_mul, map_mul, ← hzg', ← hzv]
        ring
      exact ⟨f', F.inter f' hf'J, g', hg'A0, hg'0, hzg'⟩
  -- a finite family spanning `L ^ p` over `K0`
  obtain ⟨r, bgen, hbgen, hbB⟩ := exists_spanCoeff_fractionRing (A := A) (B := B) (L := L)
  set c : Fin r → L := fun i => bgen i ^ p with hc
  have hcpow : ∀ i, c i ∈ (frobenius L p).fieldRange := fun i => ⟨bgen i, rfl⟩
  have htoppow : ∀ z : L, z ∈ fracImage φ (⊤ : Subring A) → z ^ p ∈ K0 := by
    rintro z ⟨u, -, v, -, hv0, hz⟩
    refine ⟨u ^ p, F.pow_mem u, v ^ p, F.pow_mem v, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ hv0
    · rw [map_pow, map_pow, ← mul_pow, hz]
  have hLpspan : ∀ z : L, z ∈ (frobenius L p).fieldRange → z ∈ spanCoeff K0 c := by
    rintro z ⟨y, rfl⟩
    obtain ⟨g, hg, hgsum⟩ := hbgen y
    refine ⟨fun i => g i ^ p, fun i => htoppow _ (hg i), ?_⟩
    change ∑ i, g i ^ p * bgen i ^ p = y ^ p
    rw [← hgsum]
    have : (∑ i, g i * bgen i) ^ p = ∑ i, (g i * bgen i) ^ p := by
      change frobenius L p (∑ i, g i * bgen i) = _
      rw [map_sum]
      rfl
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (mul_pow _ _ _).symm
  -- find a member of the family that `f` avoids
  have hex : ∃ J : ι, algebraMap B L f ∉ spanCoeff (KJ J) c := by
    by_contra hall
    push Not at hall
    have hmem := mem_spanCoeff_of_forall hdirected c hall
    have hsub : spanCoeff K0 c ⊆ (((frobenius L p).fieldRange : Subfield L) : Set L) :=
      spanCoeff_le hK0pow hcpow
    obtain ⟨y, hy⟩ := hsub hmem
    exact hf y hy
  obtain ⟨J, hJ⟩ := hex
  -- the span is a subfield, containing `L ^ p` and the image of `sub J`
  have hLpJ : ∀ z : L, z ∈ (frobenius L p).fieldRange → z ∈ spanCoeff (KJ J) c := fun z hz =>
    spanCoeff_mono (hdirected.le J) (hLpspan z hz)
  have honec : (1 : L) ∈ spanCoeff (KJ J) c := hLpJ 1 ⟨1, one_pow p⟩
  have hmulc : ∀ i j, c i * c j ∈ spanCoeff (KJ J) c := by
    intro i j
    exact hLpJ _ ⟨bgen i * bgen j, by rw [hc]; change (bgen i * bgen j) ^ p = _; rw [mul_pow]⟩
  obtain ⟨G, hG⟩ := exists_subfield_spanCoeff c hmulc honec
  -- apply the relative form of 07PH with base ring `sub J`
  let : Algebra ↥(F.sub J) B := ((algebraMap A B).comp (F.sub J).subtype).toAlgebra
  have : IsScalarTower ↥(F.sub J) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite ↥(F.sub J) A := F.finite J
  have : Module.Finite ↥(F.sub J) B := Module.Finite.trans A B
  refine exists_derivation_ne_zero_of_notMem_subfield (A := ↥(F.sub J)) (p := p) G
    (fun x => ?_) (fun a => ?_) ?_
  · rw [← SetLike.mem_coe, hG]
    exact hLpJ _ ⟨x, rfl⟩
  · rw [← SetLike.mem_coe, hG]
    have hmem : φ (a : A) ∈ KJ J := mem_fracImage_of_mem φ (F.sub J) a.property
    have := smul_mem_spanCoeff (F := KJ J) (u := c) hmem honec
    rwa [mul_one] at this
  · rw [← SetLike.mem_coe, hG]
    exact hJ

/-- A `p`-descent family for `A` gives `HasDerivationDetectingNonPow A p`. -/
theorem hasDerivationDetectingNonPow [Fact p.Prime] (F : PDescentFamily A p ι) :
    HasDerivationDetectingNonPow A p := by
  intro B _ _ _ _ hinj L _ _ _ _ f hf
  exact F.exists_derivation_ne_zero hinj hf

end PDescentFamily

/-! ## The power series family -/

/-- **Stacks [07P5](https://stacks.math.columbia.edu/tag/07P5) as a `PDescentFamily`.**
`A = k⟦x₁, …, x_n⟧` carries a `p`-descent family, namely `A_J = k_J⟦x^p⟧` for the `p`-basis family
of subfields `k_J ⊆ k`. -/
theorem exists_pDescentFamily_mvPowerSeries (n : ℕ) (k : Type u) [Field k] (p : ℕ)
    [hp : Fact p.Prime] [CharP k p] :
    Nonempty (PDescentFamily (MvPowerSeries (Fin n) k) p (Finset k)) := by
  classical
  obtain ⟨κ, hIDI, hfin⟩ := PBasis.exists_isDirectedInter k p
  have hmono : ∀ {F G : Subfield k}, F ≤ G →
      coeffSubring (σ := Fin n) F p ≤ coeffSubring (σ := Fin n) G p := by
    intro F G h g hg
    exact ⟨fun d => h (hg.1 d), hg.2⟩
  refine ⟨{
    sub := fun J => coeffSubring (κ J) p
    zero := coeffSubring (frobenius k p).fieldRange p
    nonempty := ⟨∅⟩
    zero_le := fun J => hmono (hIDI.le J)
    directed := fun J J' => by
      obtain ⟨c, hca, hcb⟩ := hIDI.directed J J'
      exact ⟨c, hmono hca, hmono hcb⟩
    pow_mem := fun a => pow_mem_coeffSubring a
    exists_pow := fun a ha => exists_pow_of_mem_coeffSubring ha
    finite := fun J => by
      have : FiniteDimensional ↥(κ J) k := hfin J
      exact finite_coeffSubring hp.out.pos
    div := fun J f v u hv hu hv0 heq => mem_coeffSubring_of_mul_mem hv hu hv0 heq
    inter := fun f hf => mem_coeffSubring_of_forall hIDI.inter_le hf }⟩

/-- `k⟦x₁, …, x_n⟧` detects non-`p`-th-powers, i.e. Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH) holds over it. -/
@[stacks 07PH]
theorem hasDerivationDetectingNonPow_mvPowerSeries (n : ℕ) (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    HasDerivationDetectingNonPow (MvPowerSeries (Fin n) k) p :=
  (exists_pDescentFamily_mvPowerSeries n k p).elim
    fun F => F.hasDerivationDetectingNonPow

end DartLean
