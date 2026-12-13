module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # Scalar index bounds for subquotient filtrations

The scalar index of an interval of submodules and its refinement inequality,
the resulting upper and lower bounds on weighted scalar indices, and their
transfer to subquotients, finite filtrations and finitely generated modules.
The mixed-monomial growth test turns a relation-free layer into a quadratic
lower bound, contradicting the linear bound along powers of a principal ideal.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102109/ScalarIndex.lean)

section

/-! # Scalar indices of subquotients

The scalar index of an interval of submodules is the first power of a scalar
that maps the numerator into the denominator. Splitting an interval along a
fixed submodule bounds its index by the sum of the two induced interval
indices. This gives the refinement inequality needed for real valuation
packing without identifying entire refined filtrations.
-/

namespace DartLean.CompactCatenary.ValuationCuts

universe u v w

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The first scalar power that kills the subquotient `U/L`. -/
noncomputable def scalarIndex (t : R) (L U : Submodule R M) : ℕ :=
  sInf {n : ℕ | ∀ x ∈ U, (t ^ n) • x ∈ L}

theorem scalarIndex_le {t : R} {L U : Submodule R M} {n : ℕ}
    (h : ∀ x ∈ U, (t ^ n) • x ∈ L) :
    scalarIndex t L U ≤ n :=
  Nat.sInf_le h

theorem scalarIndex_kills {t : R} {L U : Submodule R M}
    (h : ∃ n : ℕ, ∀ x ∈ U, (t ^ n) • x ∈ L) :
    ∀ x ∈ U, (t ^ scalarIndex t L U) • x ∈ L := by
  have hs : {n : ℕ | ∀ x ∈ U, (t ^ n) • x ∈ L}.Nonempty := h
  exact Nat.sInf_mem hs

theorem exists_not_mem_of_scalarIndex_pred {t : R} {L U : Submodule R M}
    (hp : 0 < scalarIndex t L U) :
    ∃ x ∈ U, (t ^ (scalarIndex t L U - 1)) • x ∉ L := by
  by_contra! h
  exact (Nat.not_le_of_lt (Nat.sub_lt hp Nat.one_pos)) (scalarIndex_le h)

theorem scalarIndex_mono {t : R} {L L' U U' : Submodule R M}
    (hL : L' ≤ L) (hU : U ≤ U')
    (h : ∃ n : ℕ, ∀ x ∈ U', (t ^ n) • x ∈ L') :
    scalarIndex t L U ≤ scalarIndex t L' U' :=
  scalarIndex_le fun x hx => hL (scalarIndex_kills h x (hU hx))

private theorem scalarIndex_kill_set_eq {t : R} {L U : Submodule R M}
    {N : Type w} [AddCommGroup N] [Module R N] {P Q : Submodule R N}
    (h : ∀ n : ℕ, (∀ x ∈ U, (t ^ n) • x ∈ L) ↔ ∀ y ∈ Q, (t ^ n) • y ∈ P) :
    scalarIndex t L U = scalarIndex t P Q := by
  unfold scalarIndex
  congr 1
  ext n
  exact h n

/-- Linear equivalence preserves the index of the whole module. -/
theorem scalarIndex_top_eq_of_equiv (t : R) {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    scalarIndex t (⊥ : Submodule R M) ⊤ = scalarIndex t (⊥ : Submodule R N) ⊤ := by
  apply scalarIndex_kill_set_eq
  intro n
  simp only [Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_smul, h, map_zero]
  · intro h x
    apply e.injective
    rw [map_smul, h, map_zero]

/-- The interval index equals the index on its quotient module. -/
theorem scalarIndex_eq_top_quotient (t : R) (L U : Submodule R M) :
    scalarIndex t L U =
      scalarIndex t
        (⊥ : Submodule R (U ⧸ L.comap U.subtype)) ⊤ := by
  apply scalarIndex_kill_set_eq
  intro n
  simp only [Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := (L.comap U.subtype).mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h x x.property
  · intro h x hx
    have hh := h ((L.comap U.subtype).mkQ ⟨x, hx⟩)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
    exact hh

/-- Restricting along the subtype map computes the same interval on a submodule. -/
theorem scalarIndex_comap_subtype (t : R) (L U K : Submodule R M) (hU : U ≤ K) :
    scalarIndex t (L.comap K.subtype) (U.comap K.subtype) = scalarIndex t L U := by
  apply scalarIndex_kill_set_eq
  intro n
  refine ⟨fun h x hx => h ⟨x, hU hx⟩ hx, fun h x hx => h x hx⟩

/-- An injective linear map identifies the indices on the image interval. -/
theorem scalarIndex_map_of_injective (t : R) (L U : Submodule R M)
    {N : Type w} [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) :
    scalarIndex t (L.map g) (U.map g) = scalarIndex t L U := by
  apply scalarIndex_kill_set_eq
  intro n
  constructor
  · intro h x hx
    have hm := h _ (Submodule.mem_map_of_mem hx)
    rw [← map_smul] at hm
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hm
    rwa [hg he] at hy
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [← map_smul]
    exact Submodule.mem_map_of_mem (h _ hy)

/-- A surjective linear map preserves the index of the preimage interval. -/
theorem scalarIndex_comap_of_surjective (t : R)
    {N : Type w} [AddCommGroup N] [Module R N] (L U : Submodule R N)
    (g : M →ₗ[R] N) (hg : Function.Surjective g) :
    scalarIndex t (L.comap g) (U.comap g) = scalarIndex t L U := by
  apply scalarIndex_kill_set_eq
  intro n
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hg x
    have hh := h y hx
    change g ((t ^ n) • y) ∈ L at hh
    rwa [map_smul] at hh
  · intro h x hx
    change g ((t ^ n) • x) ∈ L
    rw [map_smul]
    exact h _ hx

/-- Submodules corresponding by a surjective change of scalar ring have
the same index for a scalar and its image. -/
theorem scalarIndex_restrictScalars (t : R)
    {B : Type w} [CommRing B] [Algebra R B] [Module B M] [IsScalarTower R B M]
    (L U : Submodule B M) :
    scalarIndex t (L.restrictScalars R) (U.restrictScalars R) =
      scalarIndex (algebraMap R B t) L U := by
  unfold scalarIndex
  congr 1
  ext n
  change (∀ x ∈ U, (t ^ n) • x ∈ L) ↔
    (∀ x ∈ U, ((algebraMap R B t) ^ n) • x ∈ L)
  simp only [← map_pow, algebraMap_smul]

/-- Passing to the quotient identifies indices of intervals whose endpoints
contain the quotient kernel. -/
theorem scalarIndex_map_mkQ (t : R) (L U K : Submodule R M) (hKL : K ≤ L) :
    scalarIndex t (L.map K.mkQ) (U.map K.mkQ) = scalarIndex t L U := by
  apply scalarIndex_kill_set_eq
  intro n
  constructor
  · intro h x hx
    have hm := h _ (Submodule.mem_map_of_mem hx)
    rw [← map_smul] at hm
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hm
    have hh : (t ^ n) • x - y ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, he, sub_self]
    have hh' : (t ^ n) • x - y + y ∈ L := L.add_mem (hKL hh) hy
    rwa [sub_add_cancel] at hh'
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [← map_smul]
    exact Submodule.mem_map_of_mem (h _ hy)

/-- If two successive powers map into consecutive submodules, their product
maps into the smallest submodule. -/
theorem scalarIndex_le_add {t : R} {L K U : Submodule R M}
    (hLK : ∃ n : ℕ, ∀ x ∈ K, (t ^ n) • x ∈ L)
    (hKU : ∃ n : ℕ, ∀ x ∈ U, (t ^ n) • x ∈ K) :
    scalarIndex t L U ≤ scalarIndex t L K + scalarIndex t K U := by
  apply scalarIndex_le
  intro x hx
  rw [pow_add, mul_smul]
  exact scalarIndex_kills hLK _ (scalarIndex_kills hKU _ hx)

/-- The interval refinement inequality for a fixed submodule `K`. -/
theorem scalarIndex_le_add_inf_sup {t : R} {L U K : Submodule R M} (hLU : L ≤ U)
    (hI : ∃ n : ℕ, ∀ x ∈ U ⊓ K, (t ^ n) • x ∈ L ⊓ K)
    (hS : ∃ n : ℕ, ∀ x ∈ U ⊔ K, (t ^ n) • x ∈ L ⊔ K) :
    scalarIndex t L U ≤ scalarIndex t (L ⊓ K) (U ⊓ K) + scalarIndex t (L ⊔ K) (U ⊔ K) := by
  apply scalarIndex_le
  intro x hx
  rw [pow_add, mul_smul]
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp
    (scalarIndex_kills hS x (Submodule.mem_sup_left hx))
  rw [← he, smul_add]
  refine add_mem (L.smul_mem _ hy) (scalarIndex_kills hI z ⟨?_, hz⟩).1
  have hh : z = (t ^ scalarIndex t (L ⊔ K) (U ⊔ K)) • x - y := by
    rw [← he, add_comm y z, add_sub_cancel_right]
  rw [hh]
  exact U.sub_mem (U.smul_mem _ hx) (hLU hy)

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/ScalarLengthBound.lean)

section

/-! # Upper bounds on weighted scalar indices

An eventual bound holds for every fixed finite chain of submodules as the
scalar weight tends to zero. Subquotients inherit the bound. Applying the
interval refinement inequality at every step shows that bounds add under
extension, even when the small-weight threshold depends on the chain.
-/

namespace DartLean.CompactCatenary.ValuationCuts

universe u v w

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Every fixed finite filtration satisfies the given eventual upper bound. -/
def HasScalarIndexBound (weight : R → ℝ) (M : Type v) [AddCommGroup M] [Module R M]
    (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : ℕ →o Submodule R M) ε, 0 < ε →
    ∃ d > 0, ∀ t : R, 0 < weight t → weight t < d →
      weight t * (↑(∑ i ∈ Finset.range n, scalarIndex t (A i) (A (i+1))) : ℝ) ≤ C + ε

variable {weight : R → ℝ} {C D : ℝ}

theorem HasScalarIndexBound.of_injective {N : Type w} [AddCommGroup N] [Module R N]
    (h : HasScalarIndexBound weight M C) (g : N →ₗ[R] M) (hg : Function.Injective g) :
    HasScalarIndexBound weight N C := by
  intro n A ε hε
  let B : ℕ →o Submodule R M := ⟨fun i => (A i).map g, fun _ _ hle => Submodule.map_mono (A.monotone hle)⟩
  obtain ⟨d, hd, hb⟩ := h n B ε hε
  refine ⟨d, hd, fun t ht htd => ?_⟩
  have he (i : ℕ) : scalarIndex t (B i) (B (i+1)) = scalarIndex t (A i) (A (i+1)) :=
    scalarIndex_map_of_injective t _ _ g hg
  simpa only [he] using hb t ht htd

theorem HasScalarIndexBound.submodule (h : HasScalarIndexBound weight M C) (K : Submodule R M) :
    HasScalarIndexBound weight K C :=
  h.of_injective K.subtype K.subtype_injective

theorem HasScalarIndexBound.quotient (h : HasScalarIndexBound weight M C) (K : Submodule R M) :
    HasScalarIndexBound weight (M ⧸ K) C := by
  intro n A ε hε
  let B : ℕ →o Submodule R M := ⟨fun i => (A i).comap K.mkQ, fun _ _ hle =>
    Submodule.comap_mono (A.monotone hle)⟩
  obtain ⟨d, hd, hb⟩ := h n B ε hε
  refine ⟨d, hd, fun t ht htd => ?_⟩
  have he (i : ℕ) : scalarIndex t (A i) (A (i+1)) = scalarIndex t (B i) (B (i+1)) := by
    have hk : K ≤ B i := by
      intro x hx
      change K.mkQ x ∈ A i
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
      exact zero_mem _
    have := scalarIndex_map_mkQ t (B i) (B (i+1)) K hk
    change scalarIndex t (((A i).comap K.mkQ).map K.mkQ)
      (((A (i+1)).comap K.mkQ).map K.mkQ) = scalarIndex t (B i) (B (i+1)) at this
    simpa only [Submodule.map_comap_eq_of_surjective K.mkQ_surjective] using this
  simpa only [he] using hb t ht htd

theorem HasScalarIndexBound.of_surjective {N : Type w} [AddCommGroup N] [Module R N]
    (h : HasScalarIndexBound weight M C) (g : M →ₗ[R] N) (hg : Function.Surjective g) :
    HasScalarIndexBound weight N C :=
  (h.quotient g.ker).of_injective (g.quotKerEquivOfSurjective hg).symm.toLinearMap
    (g.quotKerEquivOfSurjective hg).symm.injective

/-- Along a surjective change of scalar ring, a bound transfers whenever small
positive weights agree with those of the images. -/
theorem HasScalarIndexBound.of_restrictScalars {B : Type w} [CommRing B] [Algebra R B]
    [Module B M] [IsScalarTower R B M] {weightB : B → ℝ}
    (h : HasScalarIndexBound weightB M C) (hg : Function.Surjective (algebraMap R B))
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hw : ∀ t, 0 < weight t → weight t < d₀ → weightB (algebraMap R B t) = weight t) :
    HasScalarIndexBound weight M C := by
  intro n A ε hε
  let F (K : Submodule R M) : Submodule B M := {
    carrier := K
    zero_mem' := K.zero_mem
    add_mem' := K.add_mem
    smul_mem' := fun r x hx => by
      obtain ⟨t, rfl⟩ := hg r
      rw [algebraMap_smul]
      exact K.smul_mem t hx }
  let A' : ℕ →o Submodule B M := ⟨fun i => F (A i), fun _ _ hle => A.monotone hle⟩
  obtain ⟨d, hd, hA⟩ := h n A' ε hε
  refine ⟨min d d₀, lt_min hd hd₀, fun t ht htd => ?_⟩
  have he := hw t ht (htd.trans_le (min_le_right _ _))
  have hs : ∀ i, scalarIndex (algebraMap R B t) (A' i) (A' (i+1)) =
      scalarIndex t (A i) (A (i+1)) := fun i =>
    (scalarIndex_restrictScalars t (A' i) (A' (i+1))).symm
  have htB : 0 < weightB (algebraMap R B t) := he.symm ▸ ht
  have htdB : weightB (algebraMap R B t) < d := he.symm ▸ htd.trans_le (min_le_left _ _)
  simpa only [he, hs] using hA (algebraMap R B t) htB htdB

/-- An eventual weighted chain bound adds under extension. Small positive
scalars must act nilpotently on the full module. -/
theorem HasScalarIndexBound.extension {K : Submodule R M}
    (hK : HasScalarIndexBound weight K C) (hQ : HasScalarIndexBound weight (M ⧸ K) D)
    (hkill : ∀ t : R, 0 < weight t → ∃ n : ℕ, ∀ x : M, (t ^ n) • x = 0) :
    HasScalarIndexBound weight M (C + D) := by
  intro n A ε hε
  let B : ℕ →o Submodule R K := ⟨fun i => (A i).comap K.subtype, fun _ _ hle =>
    Submodule.comap_mono (A.monotone hle)⟩
  let E : ℕ →o Submodule R (M ⧸ K) := ⟨fun i => (A i).map K.mkQ, fun _ _ hle =>
    Submodule.map_mono (A.monotone hle)⟩
  obtain ⟨d₁, hd₁, hb₁⟩ := hK n B (ε / 2) (by linarith)
  obtain ⟨d₂, hd₂, hb₂⟩ := hQ n E (ε / 2) (by linarith)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun t ht htd => ?_⟩
  obtain ⟨k, hk⟩ := hkill t ht
  have he (i : ℕ) :
      scalarIndex t (A i) (A (i+1)) ≤ scalarIndex t (B i) (B (i+1)) +
        scalarIndex t (E i) (E (i+1)) := by
    have hi := scalarIndex_le_add_inf_sup (t := t) (K := K) (A.monotone (Nat.le_succ i))
      ⟨k, fun x _ => hk x ▸ zero_mem _⟩ ⟨k, fun x _ => hk x ▸ zero_mem _⟩
    have hb (j : ℕ) : B j = (A j ⊓ K).comap K.subtype := by
      ext x
      exact ⟨fun h => ⟨h, x.property⟩, fun h => h.1⟩
    have hb' : scalarIndex t (B i) (B (i+1)) =
        scalarIndex t (A i ⊓ K) (A (i+1) ⊓ K) := by
      rw [hb i, hb (i+1)]
      exact scalarIndex_comap_subtype t _ _ _ inf_le_right
    have hmap (L : Submodule R M) : (L ⊔ K).map K.mkQ = L.map K.mkQ := by simp
    have he' : scalarIndex t (E i) (E (i+1)) =
        scalarIndex t (A i ⊔ K) (A (i+1) ⊔ K) := by
      change scalarIndex t ((A i).map K.mkQ) ((A (i+1)).map K.mkQ) = _
      simpa only [hmap] using
        scalarIndex_map_mkQ t (A i ⊔ K) (A (i+1) ⊔ K) K le_sup_right
    rwa [hb', he']
  have hs : (∑ i ∈ Finset.range n, scalarIndex t (A i) (A (i+1))) ≤
      (∑ i ∈ Finset.range n, scalarIndex t (B i) (B (i+1))) +
      (∑ i ∈ Finset.range n, scalarIndex t (E i) (E (i+1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => he i
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs : (_ : ℝ) ≤ _) ht.le
  simp only [Nat.cast_add] at hm
  rw [mul_add] at hm
  have hb₁' := hb₁ t ht (htd.trans_le (min_le_left _ _))
  have hb₂' := hb₂ t ht (htd.trans_le (min_le_right _ _))
  linarith

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/ScalarLowerBound.lean)

section

/-! # Lower bounds from fixed scalar-index filtrations

A fixed filtration supplies a lower bound if the weighted index sum exceeds
the bound for every small positive weight. Such filtrations lift across
surjections and can be concatenated across extensions.
-/

namespace DartLean.CompactCatenary.ValuationCuts

universe u v w

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- A fixed filtration with the stated eventual lower bound. -/
def HasScalarIndexLowerBound (weight : R → ℝ) (M : Type v) [AddCommGroup M] [Module R M]
    (C : ℝ) : Prop :=
  ∃ (n : ℕ) (A : ℕ →o Submodule R M), A 0 = ⊥ ∧ A n = ⊤ ∧
    ∃ d > 0, ∀ t : R, 0 < weight t → weight t < d →
      C ≤ weight t * (↑(∑ i ∈ Finset.range n, scalarIndex t (A i) (A (i+1))) : ℝ)

variable {weight : R → ℝ} {C D : ℝ}

/-- A lower certificate on a quotient lifts to its source. -/
theorem HasScalarIndexLowerBound.of_surjective {N : Type w} [AddCommGroup N] [Module R N]
    (h : HasScalarIndexLowerBound weight N C) (g : M →ₗ[R] N) (hg : Function.Surjective g) :
    HasScalarIndexLowerBound weight M C := by
  obtain ⟨n, A, -, hn, d, hd, hA⟩ := h
  let B₀ : ℕ → Submodule R M := fun
    | 0 => ⊥
    | (i+1) => (A i).comap g
  let B : ℕ →o Submodule R M := ⟨B₀, by
    intro i j hij
    rcases i with _ | i
    · exact bot_le
    · cases j with
      | zero => omega
      | succ j => exact Submodule.comap_mono (A.monotone (Nat.le_of_succ_le_succ hij))⟩
  have he (t : R) (i : ℕ) : scalarIndex t (B (i+1)) (B (i+1+1)) =
      scalarIndex t (A i) (A (i+1)) :=
    scalarIndex_comap_of_surjective t _ _ g hg
  refine ⟨1+n, B, rfl, ?_, d, hd, fun t ht htd => ?_⟩
  · rw [add_comm]
    change (A n).comap g = ⊤
    rw [hn, Submodule.comap_top]
  · have hb := hA t ht htd
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm 1 _, he, Nat.cast_add]
    exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) ht.le)

/-- The submodule filtration followed by the lifted quotient filtration gives
a lower bound on the middle module. -/
theorem HasScalarIndexLowerBound.extension {K : Submodule R M}
    (hK : HasScalarIndexLowerBound weight K C) (hQ : HasScalarIndexLowerBound weight (M ⧸ K) D) :
    HasScalarIndexLowerBound weight M (C + D) := by
  obtain ⟨n, A, hA₀, hAn, d₁, hd₁, hA⟩ := hK
  obtain ⟨m, B, hB₀, hBm, d₂, hd₂, hB⟩ := hQ
  let E₀ (i : ℕ) : Submodule R M :=
    if i < n then (A i).map K.subtype else (B (i-n)).comap K.mkQ
  have hmap (L : Submodule R K) : L.map K.subtype ≤ K := by
    rw [Submodule.map_le_iff_le_comap]
    exact fun x _ => x.property
  have hcomap (L : Submodule R (M ⧸ K)) : K ≤ L.comap K.mkQ := by
    intro x hx
    change K.mkQ x ∈ L
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
    exact zero_mem _
  let E : ℕ →o Submodule R M := ⟨E₀, by
    intro i j hij
    dsimp [E₀]
    split_ifs with hi hj hj
    · exact Submodule.map_mono (A.monotone hij)
    · exact (hmap _).trans (hcomap _)
    · omega
    · exact Submodule.comap_mono (B.monotone (Nat.sub_le_sub_right hij _))⟩
  have hleft {i : ℕ} (hi : i ≤ n) : E i = (A i).map K.subtype := by
    rcases eq_or_lt_of_le hi with h | hi
    · subst i
      change (if n < n then (A n).map K.subtype else (B (n-n)).comap K.mkQ) = _
      simp [hB₀, hAn]
    · exact ite_eq_left hi
  have hright (j : ℕ) : E (n+j) = (B j).comap K.mkQ := by
    change (if n+j < n then (A (n+j)).map K.subtype else (B (n+j-n)).comap K.mkQ) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨n+m, E, ?_, ?_, min d₁ d₂, lt_min hd₁ hd₂, fun t ht htd => ?_⟩
  · rw [hleft (Nat.zero_le n), hA₀, Submodule.map_bot]
  · rw [hright m, hBm, Submodule.comap_top]
  have h1 (i) (hi : i ∈ Finset.range n) : scalarIndex t (E i) (E (i+1)) =
      scalarIndex t (A i) (A (i+1)) := by
    have hi' := Finset.mem_range.mp hi
    rw [hleft hi'.le, hleft (Nat.succ_le_of_lt hi')]
    exact scalarIndex_map_of_injective t _ _ K.subtype K.subtype_injective
  have h2 (i : ℕ) : scalarIndex t (E (n+i)) (E ((n+i)+1)) =
      scalarIndex t (B i) (B (i+1)) := by
    rw [hright i, add_assoc, hright (i+1)]
    exact scalarIndex_comap_of_surjective t _ _ K.mkQ K.mkQ_surjective
  rw [Finset.sum_range_add,
    Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun i _ => h2 i), Nat.cast_add, mul_add]
  exact add_le_add (hA t ht (htd.trans_le (min_le_left _ _)))
    (hB t ht (htd.trans_le (min_le_right _ _)))

/-- A fixed lower certificate cannot exceed an eventual upper bound when
strictly positive weights occur arbitrarily close to zero. -/
theorem HasScalarIndexLowerBound.le_upper
    (hl : HasScalarIndexLowerBound weight M C) (hu : HasScalarIndexBound weight M D)
    (hd : ∀ d : ℝ, 0 < d → ∃ t : R, 0 < weight t ∧ weight t < d) :
    C ≤ D := by
  by_contra! h
  obtain ⟨n, A, -, -, d₁, hd₁, hl⟩ := hl
  obtain ⟨d₂, hd₂, hu⟩ := hu n A ((C-D)/2) (by linarith)
  obtain ⟨t, ht, htd⟩ := hd _ (lt_min hd₁ hd₂)
  have hlo := hl t ht (htd.trans_le (min_le_left _ _))
  have hhi := hu t ht (htd.trans_le (min_le_right _ _))
  linarith

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseModuleFiltration.lean)

section

/-! # Finite filtrations by subquotients of a regular module

A scalar-index bound that holds for the regular module and survives linear
equivalences, subquotients and extensions also holds for every module with
such a filtration. In particular it holds for every finitely generated
module and its subquotients.
-/

namespace DartLean.DenseCutAlgebra

universe u

/-- Modules obtained from the regular module by finitely many subquotients and
extensions. Presenting the closure by constructors gives an induction principle
for transferring a bound from the regular module to a finite filtration. -/
inductive FiniteCyclicLayers (B : Type u) [Ring B] :
    (M : Type u) → [AddCommGroup M] → [Module B M] → Prop where
  | regular : FiniteCyclicLayers B B
  | equiv {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
      (h : FiniteCyclicLayers B M) (e : M ≃ₗ[B] N) : FiniteCyclicLayers B N
  | submodule {M : Type u} [AddCommGroup M] [Module B M] (h : FiniteCyclicLayers B M)
      (K : Submodule B M) : FiniteCyclicLayers B (K : Type u)
  | quotient {M : Type u} [AddCommGroup M] [Module B M] (h : FiniteCyclicLayers B M)
      (K : Submodule B M) : FiniteCyclicLayers B (M ⧸ K)
  | extension {M : Type u} [AddCommGroup M] [Module B M] (K : Submodule B M)
      (hK : FiniteCyclicLayers B (K : Type u)) (hQ : FiniteCyclicLayers B (M ⧸ K)) :
      FiniteCyclicLayers B M

namespace FiniteCyclicLayers

variable {B M N : Type u} [Ring B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

/-- A surjective image has a finite filtration when its source does. -/
theorem of_surjective (h : FiniteCyclicLayers B M) (f : M →ₗ[B] N) (hf : Function.Surjective f) :
    FiniteCyclicLayers B N :=
  (h.quotient f.ker).equiv (f.quotKerEquivOfSurjective hf)

/-- A submodule embedded in a module with such a filtration has one as well. -/
theorem of_injective (h : FiniteCyclicLayers B N) (f : M →ₗ[B] N) (hf : Function.Injective f) :
    FiniteCyclicLayers B M :=
  (h.submodule f.range).equiv (LinearEquiv.ofInjective f hf).symm

/-- A module generated by a single element is a quotient of the regular module. -/
theorem of_cyclic (m : M) (hm : Submodule.span B {m} = ⊤) : FiniteCyclicLayers B M :=
  regular.of_surjective (LinearMap.toSpanSingleton B M m)
    (LinearMap.range_eq_top.mp (by rwa [LinearMap.range_toSpanSingleton]))

/-- Finite filtrations of two submodules give such a filtration of their sum. -/
theorem sup {J K : Submodule B M} (hJ : FiniteCyclicLayers B (J : Type u))
    (hK : FiniteCyclicLayers B (K : Type u)) : FiniteCyclicLayers B (↑(J ⊔ K)) := by
  let L := J.comap (J ⊔ K).subtype
  let f := L.mkQ.comp (Submodule.inclusion (show K ≤ J ⊔ K from le_sup_right))
  refine extension L (hJ.equiv (Submodule.comapSubtypeEquivOfLe le_sup_left).symm)
    (hK.of_surjective f ?_)
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L x
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp y.property
  refine ⟨⟨b, hb⟩, ?_⟩
  apply (Submodule.Quotient.eq L).mpr
  change b - y.val ∈ J
  rw [← hab, show b - (a + b) = -a by abel]
  exact J.neg_mem ha

/-- A finitely generated submodule has a finite filtration by cyclic subquotients. -/
theorem of_fg {K : Submodule B M} (hK : K.FG) : FiniteCyclicLayers B (K : Type u) := by
  refine Submodule.fg_induction (motive := fun L _ => FiniteCyclicLayers B (L : Type u))
    (fun x => ?_) (fun _ _ _ _ h₁ h₂ => h₁.sup h₂) K hK
  let f := LinearMap.toSpanSingleton B M x
  have h := regular.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  exact h.equiv (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton x))

/-- A finitely generated module has a finite filtration by cyclic subquotients. -/
theorem of_finite [Module.Finite B M] : FiniteCyclicLayers B M :=
  (of_fg (M := M) Module.Finite.fg_top).equiv Submodule.topEquiv

end FiniteCyclicLayers

end DartLean.DenseCutAlgebra

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/ScalarFiltration.lean)

section

/-! # Scalar bounds from finite filtrations -/

namespace DartLean.CompactCatenary.ValuationCuts

open DenseCutAlgebra

universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {weight : R → ℝ} {C : ℝ}

/-- The regular module's bound extends to all finite cyclic filtrations
when positive-weight scalars are nilpotent. -/
theorem exists_scalarIndexBound_of_finiteCyclicLayers {M : Type u} [AddCommGroup M] [Module R M]
    (hM : FiniteCyclicLayers R M) (hR : HasScalarIndexBound weight R C)
    (hkill : ∀ t : R, 0 < weight t → IsNilpotent t) :
    ∃ c, HasScalarIndexBound weight M c := by
  induction hM with
  | regular => exact ⟨C, hR⟩
  | equiv _ e ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, hc.of_injective e.symm.toLinearMap e.symm.injective⟩
  | submodule _ K ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, hc.submodule K⟩
  | quotient _ K ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, hc.quotient K⟩
  | extension K _ _ ihK ihQ =>
    obtain ⟨c, hc⟩ := ihK
    obtain ⟨d, hd⟩ := ihQ
    refine ⟨c+d, hc.extension hd fun t ht => ?_⟩
    obtain ⟨n, hn⟩ := hkill t ht
    exact ⟨n, fun x => by rw [hn, zero_smul]⟩

/-- A direct power adds the lower bound once for each coordinate. -/
theorem HasScalarIndexLowerBound.finPower (h : HasScalarIndexLowerBound weight M C) (n : ℕ) :
    HasScalarIndexLowerBound weight (Fin n → M) ((n : ℝ) * C) := by
  classical
  induction n with
  | zero =>
    exact ⟨0, ⟨fun _ => ⊥, monotone_const⟩, rfl, Subsingleton.elim _ _, 1, zero_lt_one,
      fun _ _ _ => by simp⟩
  | succ n ih =>
    let f := LinearMap.snd R M (Fin n → M)
    let e : (Fin (n+1) → M) ≃ₗ[R] (M × (Fin n → M)) :=
      (LinearEquiv.piCongrLeft R (fun _ : Option (Fin n) => M) (finSuccEquiv n)).trans
        (LinearEquiv.piOptionEquivProd R)
    have hK : HasScalarIndexLowerBound weight f.ker C := by
      let g : f.ker →ₗ[R] M := (LinearMap.fst R M (Fin n → M)).comp f.ker.subtype
      exact h.of_surjective g fun x => ⟨⟨(x, 0), rfl⟩, rfl⟩
    have hf : Function.Surjective f := fun y => ⟨(0, y), rfl⟩
    have hQ := ih.of_surjective (f.quotKerEquivOfSurjective hf).toLinearMap
      (f.quotKerEquivOfSurjective hf).surjective
    have he := (hK.extension hQ).of_surjective e.toLinearMap e.surjective
    simpa only [Nat.cast_succ, add_mul, one_mul, add_comm C] using he

/-- The submodule image in the quotient by a smaller submodule is the
corresponding interval quotient. -/
noncomputable def intervalQuotientEquivImage (L K : Submodule R M) :
    (K ⧸ L.comap K.subtype) ≃ₗ[R] K.map L.mkQ := by
  let f : K →ₗ[R] K.map L.mkQ := (L.mkQ.comp K.subtype).codRestrict _ (fun x =>
    Submodule.mem_map_of_mem x.property)
  have hker : f.ker = L.comap K.subtype := by
    ext x
    change f x = 0 ↔ (x : M) ∈ L
    rw [← Subtype.coe_inj]
    exact Submodule.Quotient.mk_eq_zero L
  have hf : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)

theorem HasScalarIndexBound.step {L K : Submodule R M} (hLK : L ≤ K)
    {D : ℝ} (hL : HasScalarIndexBound weight (K ⧸ L.comap K.subtype) C)
    (hQ : HasScalarIndexBound weight (M ⧸ K) D)
    (hkill : ∀ t, 0 < weight t → ∃ n : ℕ, ∀ x : M ⧸ L, (t ^ n) • x = 0) :
    HasScalarIndexBound weight (M ⧸ L) (C + D) := by
  let e := intervalQuotientEquivImage L K
  let g := Submodule.quotientQuotientEquivQuotient L K hLK
  exact (hL.of_injective e.symm.toLinearMap e.symm.injective).extension
    (hQ.of_injective g.toLinearMap g.injective) hkill

theorem HasScalarIndexLowerBound.step {L K : Submodule R M} (hLK : L ≤ K)
    {D : ℝ} (hL : HasScalarIndexLowerBound weight (K ⧸ L.comap K.subtype) C)
    (hQ : HasScalarIndexLowerBound weight (M ⧸ K) D) :
    HasScalarIndexLowerBound weight (M ⧸ L) (C + D) := by
  let e := intervalQuotientEquivImage L K
  let g := Submodule.quotientQuotientEquivQuotient L K hLK
  exact (hL.of_surjective e.symm.toLinearMap e.symm.surjective).extension
    (hQ.of_surjective g.toLinearMap g.surjective)

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/Growth.lean)

section

/-! # The polynomial relation test for valuation-driven Hilbert growth

If every polynomial relation on a fraction has coefficients in an ideal, the
mixed monomials in its numerator and denominator have no relations with
coefficients outside that ideal. This is the lower-bound step in the Hilbert
filtration comparison for one-dimensional almost maximal domains.
-/

namespace DartLean.CompactCatenary.ValuationCuts

open Polynomial

universe u

variable {R : Type u} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- Every mixed monomial of total degree `n` lies in the `n`th power of the
two-generated ideal. -/
theorem mixedMonomial_mem_pow (b c : R) (n i : ℕ) (hi : i ≤ n) :
    b ^ i * c ^ (n - i) ∈ (Ideal.span {b, c} : Ideal R) ^ n := by
  let I : Ideal R := Ideal.span {b, c}
  have hb : b ∈ I := Ideal.subset_span (by simp)
  have hc : c ∈ I := Ideal.subset_span (by simp)
  rw [← Nat.add_sub_of_le hi, pow_add]
  simpa only [Nat.add_sub_cancel_left] using
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow hb i) (Ideal.pow_mem_pow hc (n - i)))

/-- Clearing a fixed denominator takes a relation among the mixed monomials to
a polynomial relation on the fraction. -/
theorem coeff_mem_of_mixed_relation (b c : R) (hc : c ≠ 0) (J : Ideal R)
    (hcoeff : ∀ P : R[X],
      P.aeval ((algebraMap R (FractionRing R) b) / algebraMap R (FractionRing R) c) = 0 →
      ∀ k, P.coeff k ∈ J)
    {n : ℕ} (a : Fin (n + 1) → R)
    (hrel : ∑ i, a i * (b ^ (i : ℕ) * c ^ (n - (i : ℕ))) = 0) :
    ∀ i, a i ∈ J := by
  classical
  let K := FractionRing R
  let B : K := algebraMap R K b
  let C₀ : K := algebraMap R K c
  have hc₀ : C₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc
  let P : R[X] := ∑ i, C (a i) * X ^ (i : ℕ)
  have hP : P.aeval (B / C₀) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero n hc₀)
    rw [zero_mul]
    have hmap := congrArg (algebraMap R K) hrel
    have hh : ∑ i : Fin (n + 1), algebraMap R K (a i) * (B ^ (i : ℕ) * C₀ ^ (n - (i : ℕ))) = 0 := by
      simpa only [map_sum, map_mul, map_pow, map_zero, B, C₀] using hmap
    change P.aeval (B / C₀) * C₀ ^ n = 0
    rw [← hh]
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : C₀ ^ n = C₀ ^ (i : ℕ) * C₀ ^ (n - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    rw [div_pow, he, mul_assoc (algebraMap R K (a i)),
      ← mul_assoc (B ^ (i : ℕ) / C₀ ^ (i : ℕ)), div_mul_cancel₀ _ (pow_ne_zero _ hc₀)]
  intro i
  have hmem := hcoeff P hP (i : ℕ)
  have heq : P.coeff (i : ℕ) = a i := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp
    · have hn : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hn]
  rwa [heq] at hmem

omit [IsDomain R] in
/-- The mixed monomials of degree `n` span the corresponding ideal power. -/
theorem span_mixed_eq_pow (b c : R) (n : ℕ) :
    Ideal.span (Set.range fun i : Fin (n + 1) => b ^ (i : ℕ) * c ^ (n - (i : ℕ))) =
      (Ideal.span {b, c} : Ideal R) ^ n := by
  induction n with
  | zero =>
    simp [Set.range_const, Ideal.span_singleton_one]
  | succ n ih =>
    rw [pow_succ, ← ih, Ideal.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rcases lt_or_ge j (n + 1) with h | h
      · refine ⟨_, ⟨⟨j, h⟩, rfl⟩, c, by simp, ?_⟩
        have hsub : n + 1 - j = n - j + 1 := by omega
        change b ^ j * c ^ (n - j) * c = b ^ j * c ^ (n + 1 - j)
        rw [mul_assoc, ← pow_succ, hsub]
      · have he : j = n + 1 := by omega
        subst j
        refine ⟨_, ⟨⟨n, by omega⟩, rfl⟩, b, by simp, ?_⟩
        simp [pow_succ]
    · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, y, hy, rfl⟩
      rcases Set.mem_insert_iff.mp hy with hy | hy
      · subst y
        refine ⟨⟨j + 1, by omega⟩, ?_⟩
        change b ^ (j + 1) * c ^ (n + 1 - (j + 1)) = b ^ j * c ^ (n - j) * b
        rw [Nat.add_sub_add_right, pow_succ, mul_assoc, mul_comm b, ← mul_assoc]
      · have hyc : y = c := Set.mem_singleton_iff.mp hy
        subst y
        refine ⟨⟨j, by omega⟩, ?_⟩
        change b ^ j * c ^ (n + 1 - j) = b ^ j * c ^ (n - j) * c
        have hsub : n + 1 - j = n - j + 1 := by omega
        rw [hsub, pow_succ, mul_assoc]

/-- A relation on mixed monomials modulo the ideal times their span has every
coefficient in that ideal. -/
theorem coeff_mem_of_mixed_relation_mod (b c : R) (hc : c ≠ 0) (J : Ideal R)
    (hcoeff : ∀ P : R[X],
      P.aeval ((algebraMap R (FractionRing R) b) / algebraMap R (FractionRing R) c) = 0 →
      ∀ k, P.coeff k ∈ J)
    {n : ℕ} (a : Fin (n + 1) → R)
    (hrel : ∑ i, a i * (b ^ (i : ℕ) * c ^ (n - (i : ℕ))) ∈
      J * (Ideal.span {b, c} : Ideal R) ^ n) :
    ∀ i, a i ∈ J := by
  let f : Fin (n + 1) → R := fun i => b ^ (i : ℕ) * c ^ (n - (i : ℕ))
  rw [← span_mixed_eq_pow] at hrel
  change (∑ i, a i • f i) ∈ J • Submodule.span R (Set.range f) at hrel
  obtain ⟨r, hr, hsum⟩ :=
    (Submodule.mem_ideal_smul_span_iff_exists_sum J f _).mp hrel
  have hd : ∑ i, (a i - r i) * (b ^ (i : ℕ) * c ^ (n - (i : ℕ))) = 0 := by
    change ∑ i, (a i - r i) • f i = 0
    rw [Finsupp.sum_fintype _ _ (by simp)] at hsum
    simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
  intro i
  have := coeff_mem_of_mixed_relation b c hc J hcoeff _ hd i
  simpa only [sub_add_cancel] using J.add_mem this (hr i)

/-- The layer of the ideal power modulo its product with the coefficient ideal
is free on the mixed monomials over the coefficient quotient. -/
noncomputable def mixedLayerEquiv (b c : R) (hc : c ≠ 0) (J : Ideal R)
    (hcoeff : ∀ P : R[X],
      P.aeval ((algebraMap R (FractionRing R) b) / algebraMap R (FractionRing R) c) = 0 →
      ∀ k, P.coeff k ∈ J) (n : ℕ) :
    let I : Ideal R := (Ideal.span {b, c}) ^ n
    let L : Submodule R I := Submodule.comap ((I : Submodule R R).subtype) (J * I : Ideal R)
    (Fin (n + 1) → R ⧸ J) ≃ₗ[R] (I ⧸ L) := by
  classical
  let I : Ideal R := (Ideal.span {b, c}) ^ n
  let L : Submodule R I := Submodule.comap ((I : Submodule R R).subtype) (J * I : Ideal R)
  change (Fin (n + 1) → R ⧸ J) ≃ₗ[R] (I ⧸ L)
  let m (i : Fin (n + 1)) : I :=
    ⟨b ^ (i : ℕ) * c ^ (n - (i : ℕ)), mixedMonomial_mem_pow b c n i (Nat.le_of_lt_succ i.isLt)⟩
  let φ : (Fin (n + 1) → R) →ₗ[R] I :=
    { toFun := fun a => ∑ i, a i • m i
      map_add' := fun a d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have hφ (a : Fin (n + 1) → R) :
      (φ a : R) = ∑ i, a i * (b ^ (i : ℕ) * c ^ (n - (i : ℕ))) := by
    change ((∑ i, a i • m i : I) : R) = _
    simp [m, smul_eq_mul]
  have hφsurj : Function.Surjective φ := by
    intro x
    have hx : (x : R) ∈ Submodule.span R
        (Set.range fun i : Fin (n + 1) => b ^ (i : ℕ) * c ^ (n - (i : ℕ))) := by
      change (x : R) ∈ Ideal.span _
      rw [span_mixed_eq_pow]
      exact x.property
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    refine ⟨a, Subtype.ext ?_⟩
    rw [hφ]
    exact ha
  let q : (Fin (n + 1) → R) →ₗ[R] (Fin (n + 1) → R ⧸ J) :=
    LinearMap.pi fun i => J.mkQ.comp (LinearMap.proj i)
  have hqsurj : Function.Surjective q := by
    intro x
    choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨a, funext ha⟩
  let ψ := L.mkQ.comp φ
  have hψsurj : Function.Surjective ψ := L.mkQ_surjective.comp hφsurj
  have hker : LinearMap.ker q = LinearMap.ker ψ := by
    ext a
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, ψ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, L, Submodule.mem_comap]
    have hq0 : q a = 0 ↔ ∀ i, a i ∈ J := by
      change ((fun i => Ideal.Quotient.mk J (a i)) = 0) ↔ _
      rw [funext_iff]
      exact forall_congr' fun i => Ideal.Quotient.eq_zero_iff_mem
    rw [hq0]
    change (∀ i, a i ∈ J) ↔ (φ a : R) ∈ J * I
    rw [hφ]
    refine ⟨fun h => Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul (h i) (m i).property, ?_⟩
    exact coeff_mem_of_mixed_relation_mod b c hc J hcoeff a
  exact ((q.quotKerEquivOfSurjective hqsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans (ψ.quotKerEquivOfSurjective hψsurj)

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/ScalarHilbertGrowth.lean)

section

/-! # The mixed-monomial growth contradiction

The filtration by powers of a principal ideal gives linear upper growth.
For a two-generated ideal with all relations supported in a coefficient ideal,
the mixed-monomial layers give quadratic lower growth. The principal filtration
projects to the two-generated quotient, contradicting the two bounds.
-/

namespace DartLean.CompactCatenary.ValuationCuts

open Polynomial

universe u v

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable {weight : R → ℝ} {a b : S} {C δ : ℝ}

private theorem upper_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M] :
    HasScalarIndexBound weight M 0 := by
  intro n A ε hε
  refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
  have he (i : ℕ) : scalarIndex t (A i) (A (i + 1)) = 0 := by
    rw [scalarIndex]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by
      intro x _
      rw [Subsingleton.elim x (0 : M), smul_zero]
      exact zero_mem _))
  simp [he, hε.le]

private theorem lower_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M] :
    HasScalarIndexLowerBound weight M 0 :=
  ⟨0, ⟨fun _ => ⊥, monotone_const⟩, rfl, Subsingleton.elim _ _, 1, zero_lt_one,
    fun _ _ _ => by simp⟩

private noncomputable def idealQuotMap {L K : Ideal S} (h : L ≤ K) :
    (S ⧸ L) →ₗ[R] (S ⧸ K) :=
  (Submodule.factor (show (L : Submodule S S) ≤ K from h)).restrictScalars R

private theorem idealQuotMap_surjective {L K : Ideal S} (h : L ≤ K) :
    Function.Surjective (idealQuotMap (R := R) h) :=
  Submodule.factor_surjective h

private theorem upper_principal_pow [IsDomain S] (ha : a ≠ 0)
    (hu : HasScalarIndexBound weight (S ⧸ (Ideal.span {a} : Ideal S)) C)
    (hkill : ∀ (n : ℕ) (t : R), 0 < weight t →
      ∃ k, (algebraMap R S t) ^ k ∈ (Ideal.span {a} : Ideal S) ^ n) (n : ℕ) :
    HasScalarIndexBound weight (S ⧸ (Ideal.span {a} : Ideal S) ^ n) ((n : ℝ) * C) := by
  let J : Ideal S := Ideal.span {a}
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    let : Subsingleton (S ⧸ (Ideal.span {a} : Ideal S)^0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact upper_subsingleton
  | succ n ih =>
    let N : Submodule S (J ^ n : Ideal S) :=
      Submodule.comap (J ^ n : Ideal S).subtype (J ^ (n + 1) : Ideal S)
    have he : N = (J • ⊤ : Submodule S (J ^ n : Ideal S)) := by
      ext x
      simp only [N, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_smul_top_iff,
        pow_succ', Ideal.smul_eq_mul]
    have hJ0 : J ≠ ⊥ := by simpa [J, Ideal.span_singleton_eq_bot] using ha
    let hJ : J.IsPrincipal := ⟨⟨a, rfl⟩⟩
    let e := (Ideal.quotEquivPowQuotPowSucc hJ hJ0 n).trans
      (Submodule.quotEquivOfEq _ _ he.symm)
    have hLayer : HasScalarIndexBound weight ((J ^ n : Ideal S) ⧸ N) C :=
      hu.of_injective (e.symm.restrictScalars R).toLinearMap e.symm.injective
    have hle : J ^ (n + 1) ≤ J ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    have hstep := hLayer.step (R := R)
      (show (J ^ (n + 1)).restrictScalars R ≤ (J ^ n).restrictScalars R from hle)
      ih (fun t ht => by
        obtain ⟨k, hk⟩ := hkill (n + 1) t ht
        refine ⟨k, ?_⟩
        intro x
        let g := Submodule.Quotient.restrictScalarsEquiv R (J ^ (n + 1) : Ideal S)
        apply g.injective
        rw [map_smul, map_zero]
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := J ^ (n + 1)) (g x)
        rw [← hy]
        let q := Ideal.Quotient.mkₐ R (J ^ (n + 1))
        change (t ^ k) • q y = 0
        rw [← map_smul, Algebra.smul_def, map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((J ^ (n + 1)).mul_mem_right y hk))
    let g := Submodule.Quotient.restrictScalarsEquiv R (J ^ (n + 1) : Ideal S)
    simpa [Nat.cast_succ, add_mul, add_comm C, J] using
      hstep.of_injective g.symm.toLinearMap g.symm.injective

private theorem lower_mixed_pow [IsDomain S] (ha : a ≠ 0) {J : Ideal S}
    (hIJ : Ideal.span {b, a} ≤ J)
    (hcoeff : ∀ P : S[X],
      P.aeval ((algebraMap S (FractionRing S) b) / algebraMap S (FractionRing S) a) = 0 →
      ∀ k, P.coeff k ∈ J)
    (hl : HasScalarIndexLowerBound weight (S ⧸ J) δ) (n : ℕ) :
    HasScalarIndexLowerBound weight (S ⧸ (Ideal.span {b, a} : Ideal S) ^ n)
      ((n : ℝ) * ((n : ℝ) + 1) * δ / 2) := by
  let I : Ideal S := Ideal.span {b, a}
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div]
    let : Subsingleton (S ⧸ (Ideal.span {b, a} : Ideal S)^0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact lower_subsingleton
  | succ n ih =>
    let L : Submodule S (I ^ n : Ideal S) := Submodule.comap (I ^ n : Ideal S).subtype (I ^ (n + 1) : Ideal S)
    let K : Submodule S (I ^ n : Ideal S) := Submodule.comap (I ^ n : Ideal S).subtype (J * I ^ n : Ideal S)
    have hLK : L ≤ K := by
      apply Submodule.comap_mono
      change I ^ (n + 1) ≤ J * I ^ n
      rw [pow_succ']
      exact Ideal.mul_mono_left hIJ
    let e := mixedLayerEquiv b a ha J hcoeff n
    let f := (Submodule.factor hLK).restrictScalars R
    have hLayer : HasScalarIndexLowerBound weight ((I ^ n : Ideal S) ⧸ L) (((n : ℝ) + 1) * δ) := by
      let e' : (Fin (n + 1) → S ⧸ J) ≃ₗ[R] ((I ^ n : Ideal S) ⧸ K) :=
        e.restrictScalars R
      have hK : HasScalarIndexLowerBound weight ((I ^ n : Ideal S) ⧸ K)
          (((n + 1 : ℕ) : ℝ) * δ) :=
        (hl.finPower (n + 1)).of_surjective e'.symm.toLinearMap e'.symm.surjective
      have hf : Function.Surjective f := Submodule.factor_surjective hLK
      simpa only [Nat.cast_succ] using hK.of_surjective f hf
    have hle : I ^ (n + 1) ≤ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    have hstep := hLayer.step (R := R)
      (show (I ^ (n + 1)).restrictScalars R ≤ (I ^ n).restrictScalars R from hle) ih
    let g := Submodule.Quotient.restrictScalarsEquiv R (I ^ (n + 1) : Ideal S)
    have hstep' := hstep.of_surjective g.symm.toLinearMap g.symm.surjective
    have heq : (((n : ℝ) + 1) * δ) + ((n : ℝ) * ((n : ℝ) + 1) * δ / 2) =
        ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * δ / 2 := by
      rw [Nat.cast_succ]
      ring
    rw [heq] at hstep'
    exact hstep'

/-- Linear upper growth for a principal ideal is incompatible with the
mixed-monomial lower growth of a two-generated ideal containing it. -/
theorem false_of_mixed_growth [IsDomain S] (ha : a ≠ 0) {J : Ideal S}
    (hIJ : Ideal.span {b, a} ≤ J)
    (hcoeff : ∀ P : S[X],
      P.aeval ((algebraMap S (FractionRing S) b) / algebraMap S (FractionRing S) a) = 0 →
      ∀ k, P.coeff k ∈ J)
    (hu : HasScalarIndexBound weight (S ⧸ (Ideal.span {a} : Ideal S)) C)
    (hl : HasScalarIndexLowerBound weight (S ⧸ J) δ) (hδ : 0 < δ)
    (hdense : ∀ d : ℝ, 0 < d → ∃ t : R, 0 < weight t ∧ weight t < d)
    (hkill : ∀ (n : ℕ) (t : R), 0 < weight t →
      ∃ k, (algebraMap R S t) ^ k ∈ (Ideal.span {a} : Ideal S) ^ n) : False := by
  let I : Ideal S := Ideal.span {b, a}
  let P : Ideal S := Ideal.span {a}
  have hPI : P ≤ I := Ideal.span_le.mpr (by
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.subset_span (by simp))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / δ)
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt : C < (((n + 1 : ℕ) : ℝ) + 1) * δ / 2 := by
    have hh := (div_lt_iff₀ hδ).mp hn
    simp only [Nat.cast_succ] at *
    nlinarith
  have hpow (m : ℕ) : P ^ m ≤ I ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hPI
  have hq := hpow (n + 1)
  have hlu := (lower_mixed_pow ha hIJ hcoeff hl (n + 1)).le_upper
    ((upper_principal_pow ha hu hkill (n + 1)).of_surjective (idealQuotMap hq)
      (idealQuotMap_surjective hq)) hdense
  have hbad := mul_lt_mul_of_pos_left hlt hn0
  nlinarith only [hlu, hbad]

end DartLean.CompactCatenary.ValuationCuts

end
