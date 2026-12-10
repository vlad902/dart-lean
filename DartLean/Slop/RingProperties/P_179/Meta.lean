module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.RingProperties.P_107.Meta
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Triangular.TriangularSocle
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_179` (mininjective)

DART's `PROP_000179/metaproperties.yaml` records `METAPROP_000001`, `000002`, `000005`,
`000006`, `000008` and `000012` true (all proved here) and `METAPROP_000003` false (W. K. Nicholson and
M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Math. **158** (2003), Chapter 2).

The proofs here run the `P_107` (simple-injective) arguments with the minimal ideal as the
*domain* of the homomorphism instead of its range. -/

/-- **`MP_8` for `P_179`**: a full-idempotent corner `eRe` of a left mininjective ring `R` is left
mininjective. A minimal left ideal `K` of `eRe` spans a minimal left ideal `R·K` of `R`
(`Corner.isAtom_spanIdeal`), a map `K → eRe` lifts to `R·K → R`
(`Corner.exists_spanIdealLift`), and the resulting extension truncates back to `eRe`. -/
@[dart_metaproperty]
theorem MP_8_P_179 : MP_8 P_179 := by
  dsimp [MP_8, P_179, RingProperty.left]
  intro R _ e he hfull hR K hK φ
  obtain ⟨ψ, hψ, -⟩ := Corner.exists_spanIdealLift he hfull K φ
  obtain ⟨g, hg⟩ := hR _ (Corner.isAtom_spanIdeal he hfull hK) ψ
  refine IdealHomExtension.extends_corner_of_mul he (g 1) fun p hp => ?_
  rw [← hψ p hp, ← hg p.val (Corner.val_mem_spanIdeal he K hp),
    IdealHomExtension.apply_eq_mul g p.val]

/-- **`MP_6` for `P_179`** (Nicholson–Yousif, Example 2.2): an arbitrary product of left
mininjective rings is left mininjective. A minimal left ideal of `∏ⱼRⱼ` is concentrated at one
coordinate `i₀` (`PiSocle.exists_eq_singleI_of_isAtom`), where it is a minimal left ideal of
`R i₀`; every other coordinate of the domain is `0`. -/
@[dart_metaproperty]
theorem MP_6_P_179 : MP_6.{u} P_179 := by
  dsimp [MP_6, P_179, RingProperty.left]
  intro ι _ R _ hR T hT f
  obtain ⟨i₀, a, ha, heq⟩ := PiSocle.exists_eq_singleI_of_isAtom hT
  refine PiExt.extends_of_descend R f fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    refine hR i _ ?_ _
    rw [heq, PiSocle.proj_singleI]
    exact ha
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      have hx' := hx
      rw [heq, PiExt.proj_singleI_of_ne R hi a] at hx'
      exact (Submodule.mem_bot _).mp hx'
    subst hx0
    change (0 : R i) = PiExt.descend R f i 0
    exact (map_zero _).symm

/-- **`MP_5` for `P_179`**, a specialization of `MP_6_P_179`. -/
@[dart_metaproperty]
theorem MP_5_P_179 : MP_5.{u} P_179 := MP_5_of_MP_6 MP_6_P_179

/-- **`MP_12` for `P_179`** (Nicholson–Yousif, Example 2.3): every polynomial ring is left
mininjective, vacuously, since `R[X]` has no minimal left ideal
(`not_isSimpleModule_ideal_polynomial`). -/
@[dart_metaproperty]
theorem MP_12_P_179 : MP_12 P_179 := by
  dsimp [MP_12, P_179, RingProperty.left]
  intro R _ _ T hT f
  exact absurd (isSimpleModule_iff_isAtom.mpr hT) (not_isSimpleModule_ideal_polynomial T)

/-! ## Matrix rings and Morita invariance (`MP_2` / `MP_1`)

Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), **Theorem 2.15**: mininjectivity is a Morita
invariant. Since `MP_8_P_179` (full corners) is already proved, it suffices to show that matrix
rings over a left mininjective ring are left mininjective (`MP_2_P_179`), and then
`MP_1_of_MP_2_and_MP_8` gives `MP_1_P_179`.

Instead of the book's route through relative mininjectivity (Proposition 2.11, 2.13 and
Lemma 2.16), we use the elementwise form (`P_179_left_iff_elementwise`, the mirror of
Nicholson–Yousif Lemma 2.1): `R` is left mininjective iff `r(l(a)) = aR` for every `a` with `Ra`
a minimal left ideal. For `K ∈ Mₙ(R)` with `Mₙ(R)·K` minimal, we move to a nonzero multiple
`K' = E_{ii}K` supported on a single row `i`, with a nonzero entry `x₀ = K i k`. Minimality forces
every element of `Mₙ(R)·K` whose `k`-th column vanishes to be zero; from this `R·x₀` is a minimal
left ideal of `R` and `l(x₀) ⊆ l(B i j)` for every `j`, so mininjectivity of `R` produces the
`k`-th row of a matrix `C` with `B = K·C`. -/

namespace MatrixMinInj

universe u

open Matrix

variable {R : Type u} [Ring R] {n : ℕ}

theorem single_mul_apply_self (i : Fin n) (r : R) (K : Matrix (Fin n) (Fin n) R) (m l : Fin n) :
    (single i i r * K) m l = if m = i then r * K i l else 0 := by
  split_ifs with h
  · subst h; exact single_mul_apply_same _ _ _ _ _
  · exact single_mul_apply_of_ne _ _ _ _ _ h _

/-- The single-row case of `MP_2_P_179`: `K` is supported on row `i₀` with `K i₀ k ≠ 0`. -/
theorem exists_eq_mul_of_row
    (hR : ∀ a : R, IsAtom (Ideal.span ({a} : Set R)) →
      ∀ b : R, (∀ x : R, x * a = 0 → x * b = 0) → ∃ c : R, b = a * c)
    {i₀ k : Fin n} {K B : Matrix (Fin n) (Fin n) R} (hrow : ∀ i, i ≠ i₀ → ∀ j, K i j = 0)
    (hk : K i₀ k ≠ 0) (hK : IsAtom (Ideal.span ({K} : Set (Matrix (Fin n) (Fin n) R))))
    (hB : ∀ X, X * K = 0 → X * B = 0) : ∃ C, B = K * C := by
  -- an element of `A·K` whose `k`-th column vanishes is zero
  have hcol : ∀ M ∈ Ideal.span ({K} : Set (Matrix (Fin n) (Fin n) R)),
      (∀ m, M m k = 0) → M = 0 := by
    intro M hM hMk
    by_contra hM0
    have hle : Ideal.span ({M} : Set (Matrix (Fin n) (Fin n) R)) ≤ Ideal.span {K} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hM)
    rcases hK.le_iff.mp hle with h | h
    · exact hM0 (Ideal.span_singleton_eq_bot.mp h)
    · have hKM : K ∈ Ideal.span ({M} : Set (Matrix (Fin n) (Fin n) R)) :=
        h ▸ Ideal.subset_span rfl
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hKM
      apply hk
      rw [← ha, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ => by rw [hMk m, mul_zero]
  have hSK : ∀ r : R, single i₀ i₀ r * K ∈ Ideal.span ({K} : Set (Matrix (Fin n) (Fin n) R)) :=
    fun r => Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hSKk : ∀ (r : R) (m : Fin n), (single i₀ i₀ r * K) m k = if m = i₀ then r * K i₀ k else 0 :=
    fun r m => single_mul_apply_self i₀ r K m k
  -- `R·(K i₀ k)` is a minimal left ideal of `R`
  have hatom : IsAtom (Ideal.span ({K i₀ k} : Set R)) := by
    refine isAtom_span_singleton hk fun y hy hy0 => ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hM0 : single i₀ i₀ r * K ≠ 0 := fun h0 => hy0 (by
      have := congrFun (congrFun h0 i₀) k
      rwa [hSKk, ite_eq_left rfl] at this)
    have hle : Ideal.span ({single i₀ i₀ r * K} : Set (Matrix (Fin n) (Fin n) R)) ≤
        Ideal.span {K} := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hSK r))
    rcases hK.le_iff.mp hle with h | h
    · exact absurd (Ideal.span_singleton_eq_bot.mp h) hM0
    · have hKM : K ∈ Ideal.span ({single i₀ i₀ r * K} : Set (Matrix (Fin n) (Fin n) R)) :=
        h ▸ Ideal.subset_span rfl
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hKM
      refine Ideal.mem_span_singleton'.mpr ⟨a i₀ i₀, ?_⟩
      conv_rhs => rw [← ha]
      rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun m _ hm => by rw [hSKk, ite_eq_right hm,
        mul_zero]) (fun h => absurd (Finset.mem_univ _) h), hSKk, ite_eq_left rfl]
  -- `l(K i₀ k) ⊆ l(B i₀ j)`
  have hc : ∀ j, ∃ c : R, B i₀ j = K i₀ k * c := by
    intro j
    refine hR _ hatom _ fun x hx => ?_
    have hM : single i₀ i₀ x * K = 0 := hcol _ (hSK x) fun m => by
      rw [hSKk]; split_ifs <;> simp [hx]
    have := congrFun (congrFun (hB _ hM) i₀) j
    rwa [single_mul_apply_same] at this
  choose c hc using hc
  -- the rows of `B` off `i₀` vanish
  have hBrow : ∀ i, i ≠ i₀ → ∀ j, B i j = 0 := by
    intro i hi j
    have hX : single i i (1 : R) * K = 0 := by
      ext m l
      rw [single_mul_apply_self]
      split_ifs with hm
      · rw [hrow i hi l, mul_zero, Matrix.zero_apply]
      · rw [Matrix.zero_apply]
    have := congrFun (congrFun (hB _ hX) i) j
    rwa [single_mul_apply_same, one_mul] at this
  refine ⟨Matrix.of fun m j => if m = k then c j else 0, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hm => by simp [hm])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.of_apply, ite_true]
  by_cases hi : i = i₀
  · subst hi; exact hc j
  · rw [hBrow i hi, hrow i hi, zero_mul]

/-- **Matrix rings over a left mininjective ring are left mininjective**, elementwise. -/
theorem matrix
    (hR : ∀ a : R, IsAtom (Ideal.span ({a} : Set R)) →
      ∀ b : R, (∀ x : R, x * a = 0 → x * b = 0) → ∃ c : R, b = a * c)
    (K : Matrix (Fin n) (Fin n) R)
    (hK : IsAtom (Ideal.span ({K} : Set (Matrix (Fin n) (Fin n) R))))
    (B : Matrix (Fin n) (Fin n) R) (hB : ∀ X, X * K = 0 → X * B = 0) : ∃ C, B = K * C := by
  have hK0 : K ≠ 0 := fun h => hK.1 (by rw [h, Ideal.span_singleton_eq_bot])
  obtain ⟨i, k, hik⟩ : ∃ i k, K i k ≠ 0 := by
    by_contra h
    push Not at h
    exact hK0 (Matrix.ext h)
  set E : Matrix (Fin n) (Fin n) R := single i i 1 with hE
  have hK'row : ∀ m, m ≠ i → ∀ j, (E * K) m j = 0 := fun m hm j => by
    rw [hE, single_mul_apply_self, ite_eq_right hm]
  have hK'k : (E * K) i k ≠ 0 := by rwa [hE, single_mul_apply_same, one_mul]
  have hK'mem : E * K ∈ Ideal.span ({K} : Set (Matrix (Fin n) (Fin n) R)) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hK'0 : E * K ≠ 0 := fun h => hK'k (by rw [h]; rfl)
  have hspan := eq_span_of_isAtom hK hK'mem hK'0
  obtain ⟨C, hC⟩ := exists_eq_mul_of_row hR hK'row hK'k (hspan ▸ hK)
    (B := E * B) fun X hX => by rw [← mul_assoc]; exact hB _ (by rw [mul_assoc]; exact hX)
  have hKmem : K ∈ Ideal.span ({E * K} : Set (Matrix (Fin n) (Fin n) R)) :=
    hspan ▸ Ideal.subset_span rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hKmem
  have h1 : (1 - a * E) * B = 0 := hB _ (by rw [sub_mul, one_mul, mul_assoc, ha, sub_self])
  refine ⟨C, ?_⟩
  rw [sub_mul, one_mul, sub_eq_zero] at h1
  rw [h1, mul_assoc, hC, ← mul_assoc, ha]

end MatrixMinInj

/-- **`MP_2` for `P_179`** (Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 2.15): a matrix
ring `Mₙ(R)` over a left mininjective ring is left mininjective. Proved elementwise
(`MatrixMinInj.matrix`) through the annihilator form `P_179_left_iff_elementwise`. -/
@[dart_metaproperty]
theorem MP_2_P_179 : MP_2 P_179 := by
  dsimp only [MP_2]
  intro R _ n _ hR
  rw [P_179_left_iff_elementwise] at hR ⊢
  intro K hK B hB
  exact MatrixMinInj.matrix hR K hK B hB

/-- **`MP_1` for `P_179`** (Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 2.15):
mininjectivity is a Morita invariant. Immediate from `MP_2_P_179` and `MP_8_P_179` via
`MP_1_of_MP_2_and_MP_8`. -/
@[dart_metaproperty]
theorem MP_1_P_179 : MP_1 P_179 := MP_1_of_MP_2_and_MP_8 MP_2_P_179 MP_8_P_179

end DartLean
