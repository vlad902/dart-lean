module

public import DartLean.Slop.Rings.R_222.Properties
public import DartLean.Slop.Rings.R_176.Subsets
public import DartLean.Slop.Rings.R_222.Entries

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222`: subsets

`R_222 = ℚ·1 + I ⊆ T_ω(ℚ)`, `I` the upper triangular matrices with finitely many nonzero rows.
Write `x = λ + A` (`λ ∈ ℚ`, `A ∈ I`); the diagonal `diagHom x` is then eventually equal to `λ`.

* **Jacobson radical = prime radical = nilpotents** = the elements with zero diagonal, i.e. the
  strictly upper triangular matrices with finitely many nonzero rows.  Each diagonal entry
  `χᵢ : R → ℚ` is a ring map onto a field, so `J ⊆ ⋂ ker χᵢ`; conversely a zero-diagonal element `x`
  has rows `≥ n` zero for some `n`, and the filtration "lowers the flag `V_{<m}` by `k`" shows that
  `x` is strongly nilpotent, so it lies in the prime radical (`⊆ J`).
* **Units**: the elements with every diagonal entry nonzero.  Such an `x` is a unit of `T_ω(ℚ)`,
  and its inverse is again scalar (`λ⁻¹`) on the rows where `x` is scalar.
* **Zero divisors**: the non-units, i.e. some diagonal entry vanishes (the annihilating matrix
  built for `T_ω(ℚ)` has finitely many nonzero rows, so lies in `R_222`).
* **Idempotents**: the elements acting on `ℚ^(ℕ)` as a projection along a complement.
* **Left socle**: the matrices supported on the first row (as for `T_ω(ℚ)`). -/

namespace R_222


/-- The `i`-th diagonal entry, as a ring homomorphism `R_222 → ℚ`. -/
noncomputable def diagChar (i : ℕ) : R_222 →+* ℚ :=
  (Pi.evalRingHom (fun _ : ℕ => ℚ) i).comp diagHom

theorem diagChar_apply (x : R_222) (i : ℕ) : diagChar i x = diagHom x i := rfl

theorem diagHom_algebraMap (q : ℚ) (i : ℕ) : diagHom (algebraMap ℚ R_222 q) i = q := by
  rw [diagHom_apply, toEnd_algebraMap, entry_def, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

theorem diagChar_surjective (i : ℕ) : Function.Surjective (diagChar i) := fun q =>
  ⟨algebraMap ℚ R_222 q, diagHom_algebraMap q i⟩

theorem diagHom_eq_e (x : R_222) (i : ℕ) : diagHom x i = e x i i := rfl

/-- **The Jacobson radical of `R_222` is the kernel of the diagonal.** -/
theorem jacobson_eq : Ring.jacobson R_222 = RingHom.ker diagHom := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [RingHom.mem_ker]
    funext i
    have : RingHomSurjective (diagChar i) := ⟨diagChar_surjective i⟩
    have h := Ring.le_comap_jacobson (diagChar i) hx
    rw [Ideal.mem_comap, IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at h
    exact h
  · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hyx : diagHom (y * x) = 0 := by rw [map_mul, RingHom.mem_ker.mp hx, mul_zero]
    exact ((isNilpotent_iff _).mpr hyx).isUnit_one_add

/-- An element of `R_222` all of whose diagonal entries are nonzero is a unit: it is a unit of
`T_ω(ℚ)`, and the inverse is scalar (`λ⁻¹`) on the rows where `x` is the scalar `λ`. -/
theorem isUnit_of_diagHom_ne_zero {x : R_222} (h : ∀ i, diagHom x i ≠ 0) : IsUnit x := by
  obtain ⟨u, hu⟩ := R_176.isUnit_of_diagHom_ne_zero (x := R_222.toR_176 x) h
  obtain ⟨-, c, n, hn⟩ := R_222.toEnd_mem x
  have hc : c ≠ 0 := by
    intro hc0
    have := hn n le_rfl (Finsupp.single n 1)
    rw [hc0, zero_mul, ← entry_def] at this
    exact h n this
  set y : Module.End ℚ (ℕ →₀ ℚ) := R_176.toEnd (u⁻¹ : R_176ˣ) with hy
  have hxy : R_222.toEnd x * y = 1 := by
    change R_176.toEnd (R_222.toR_176 x) * R_176.toEnd (u⁻¹ : R_176ˣ) = 1
    rw [← hu, ← map_mul, Units.mul_inv, map_one]
  have hyx : y * R_222.toEnd x = 1 := by
    change R_176.toEnd (u⁻¹ : R_176ˣ) * R_176.toEnd (R_222.toR_176 x) = 1
    rw [← hu, ← map_mul, Units.inv_mul, map_one]
  have hymem : y ∈ R_222Sub := by
    refine ⟨R_176.toEnd_mem _, c⁻¹, n, fun i hi v => ?_⟩
    have h1 := hn i hi (y v)
    rw [← mul_apply_eq_comp, hxy, one_apply_eq_self] at h1
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨⟨x, ⟨y, hymem⟩, R_222.toEnd_injective ?_, R_222.toEnd_injective ?_⟩, rfl⟩
  · rw [map_mul, map_one]; exact hxy
  · rw [map_mul, map_one]; exact hyx

theorem mem_units_iff (x : R_222) : x ∈ units R_222 ↔ ∀ i, diagHom x i ≠ 0 :=
  ⟨fun h i => (Pi.isUnit_iff.mp (h.map diagHom) i).ne_zero, isUnit_of_diagHom_ne_zero⟩

/-- **Zero divisors** of `R_222`: an element with a zero diagonal entry `xᵢᵢ` kills a nonzero
`v ∈ ⟨e₀, …, eᵢ⟩`, and the matrix sending `e_k ↦ v` (`k ≥ i`) has its rows `> i` zero. -/
theorem mem_zeroDivisors_iff (x : R_222) :
    x ∈ zeroDivisors R_222 ↔ ∃ i, diagHom x i = 0 := by
  classical
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact hx ((mem_units_iff x).mpr h).mem_nonZeroDivisors
  · rintro ⟨i, hi⟩ hreg
    obtain ⟨v, hv0, hfv, hvsupp⟩ :=
      R_176_exists_ker (R_222Sub_le_R_176Sub (R_222.toEnd_mem x)) hi
    let g : Module.End ℚ (ℕ →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun k => if i ≤ k then v else 0)
    have hg : ∀ k, g (Finsupp.single k 1) = if i ≤ k then v else 0 := fun k => by
      simp [g, Finsupp.linearCombination_single]
    have hgmem : g ∈ R_222Sub := by
      refine ⟨fun r k hkr => ?_, 0, i + 1, fun r hr w => ?_⟩
      · rw [entry_def, hg]
        split_ifs with hik
        · exact hvsupp r (by omega)
        · rfl
      · rw [zero_mul]
        refine apply_eq_zero_of_forall g w r fun k _ => ?_
        rw [entry_def, hg]
        split_ifs
        · exact hvsupp r (by omega)
        · rfl
    have hxg : x * ⟨g, hgmem⟩ = 0 := by
      apply R_222.toEnd_injective
      rw [map_mul, map_zero]
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      change R_222.toEnd x (g (Finsupp.single k 1)) = 0
      rw [hg]
      split_ifs
      · exact hfv
      · exact map_zero _
    have := (mem_nonZeroDivisors_iff.mp hreg).1 _ hxg
    apply hv0
    have h2 := congrArg (fun z : R_222 => R_222.toEnd z (Finsupp.single i 1)) this
    simp only [map_zero, LinearMap.zero_apply] at h2
    change g (Finsupp.single i 1) = 0 at h2
    rw [hg] at h2
    simpa using h2

/-! ### The prime radical -/

/-- A zero-diagonal element of `R_222` is strictly upper triangular with rows `≥ n` zero. -/
theorem strict_of_diag_zero {x : R_222} (hx : diagHom x = 0) :
    R_176.StrictUpper (R_222.toEnd x) ∧
      ∃ n, ∀ i, n ≤ i → ∀ j, entry (R_222.toEnd x) i j = 0 := by
  obtain ⟨-, c, n, hn⟩ := R_222.toEnd_mem x
  have hd : ∀ i, entry (R_222.toEnd x) i i = 0 := fun i => by
    rw [← diagHom_apply, hx]; rfl
  have hc : c = 0 := by
    have := hn n le_rfl (Finsupp.single n 1)
    rw [← entry_def, hd, Finsupp.single_eq_same, mul_one] at this
    exact this.symm
  refine ⟨fun i k hki => ?_, n, fun i hi j => ?_⟩
  · rcases lt_or_eq_of_le hki with hlt | rfl
    · exact (R_222Sub_le_R_176Sub (R_222.toEnd_mem x)) i k hlt
    · exact hd k
  · rw [entry_def, hn i hi, hc, zero_mul]

/-- A zero-diagonal element lies in the prime radical: the sets `A k` of elements lowering the
bound `min m (n+1)` of the flag `V_{<m}` by `k` form a multiplicative filtration with
`A (n+1) = 0`. -/
theorem mem_primeRadical_of_diag_zero {x : R_222} (hx : diagHom x = 0) :
    x ∈ primeRadical R_222 := by
  obtain ⟨hstrict, n, hn⟩ := strict_of_diag_zero hx
  let A : ℕ → Set R_222 := fun k => {z | ∀ (m : ℕ) (v : ℕ →₀ ℚ), R_176.SuppBelow v m →
    R_176.SuppBelow (R_222.toEnd z v) (min m (n + 1) - k)}
  refine mem_primeRadical_of_filtration (A := A) (M := n + 1) ?_ ?_ ?_
  · intro k l a ha r b hb m v hv
    have h1 := hb m v hv
    have h2 := R_176.suppBelow_of_mem_R_176Sub (R_222Sub_le_R_176Sub (R_222.toEnd_mem r)) h1
    have h3 := ha _ _ h2
    have he : min (min m (n + 1) - l) (n + 1) - k = min m (n + 1) - (k + l) := by omega
    rw [he] at h3
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    exact h3
  · intro m hm a ha
    refine R_222.toEnd_injective (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
    obtain ⟨N, hN⟩ := R_176.exists_mem_Vle v
    have hv : R_176.SuppBelow v (N + 1) := fun i hi =>
      R_176.apply_eq_zero_of_mem_Vle hN (by omega)
    have := ha (N + 1) v hv i (by omega)
    rw [map_zero, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact this
  · intro m v hv i hi
    refine apply_eq_zero_of_forall _ v i fun j hj => ?_
    by_cases hin : n ≤ i
    · exact hn i hin j
    · have hjm : j < m := by
        by_contra h
        exact Finsupp.mem_support_iff.mp hj (hv j (not_lt.mp h))
      exact hstrict i j (by omega)

theorem mem_primeRadical_iff (x : R_222) : x ∈ primeRadical R_222 ↔ diagHom x = 0 := by
  refine ⟨fun hx => funext fun i => ?_, mem_primeRadical_of_diag_zero⟩
  have := mem_primeRadical.mp hx _ (isPrimeIdeal_ker (diagChar i))
  rw [TwoSidedIdeal.mem_ker] at this
  exact this

/-! ### The left socle: the first row -/

/-- Left multiplication by `y` acts on a matrix supported on row `0` as the scalar `y₀₀`. -/
theorem toEnd_mul_of_row0 {x : R_222}
    (hx : ∀ i j : ℕ, 0 < i → entry (R_222.toEnd x) i j = 0) (y : R_222) :
    R_222.toEnd (y * x) = entry (R_222.toEnd y) 0 0 • R_222.toEnd x :=
  R_176.toEnd_mul_of_row0 (x := R_222.toR_176 x) hx (R_222.toR_176 y)

/-- **The left socle of `R_222` is the first row.**  A matrix supported on row `0` spans a
one-dimensional, hence minimal, left ideal; and the Jacobson radical (which contains every `E₀ᵢ`,
`i > 0`) kills the socle, so row `i` of a socle element is `0`. -/
theorem mem_socle_iff (x : R_222) :
    x ∈ Ring.socle R_222 ↔ ∀ i j : ℕ, 0 < i → entry (R_222.toEnd x) i j = 0 := by
  constructor
  · intro hx i j hi
    have hJ : E 0 i ∈ Ring.jacobson R_222 := by
      rw [jacobson_eq, RingHom.mem_ker]
      funext k
      rw [diagHom_eq_e, e_E (Nat.zero_le i)]
      simp only [Pi.zero_apply]
      split_ifs with h
      · omega
      · rfl
    have h0 := congrArg (fun z : R_222 => e z 0 j) (jacobson_mul_socle_eq_zero hJ hx)
    simp only [e_mul, e_E (Nat.zero_le i), e_zero] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa [e] using h0
    · intro k _ hk
      simp [hk]
    · intro hi'
      rw [Finset.mem_range, not_lt] at hi'
      rw [e_eq_zero_of_lt x (by omega : j < i), mul_zero]
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    refine le_socle_of_isAtom (isAtom_span_singleton hx0 fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self x)
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hd := toEnd_mul_of_row0 hx d
    have hd0 : entry (R_222.toEnd d) 0 0 ≠ 0 := fun h => hy0 (R_222.toEnd_injective (by
      rw [smul_eq_mul, hd, h, zero_smul, map_zero]))
    refine Submodule.mem_span_singleton.2 ⟨algebraMap ℚ R_222 (entry (R_222.toEnd d) 0 0)⁻¹,
      R_222.toEnd_injective ?_⟩
    rw [smul_eq_mul, smul_eq_mul, map_mul, hd, toEnd_algebraMap, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ hd0, one_smul]

end R_222

/-- **`SUBSET_000001`**: the Jacobson radical of `R_222` is the kernel of the diagonal (the
strictly upper triangular matrices with finitely many nonzero rows). -/
@[dart_ring_fact]
theorem R_222_jacobson_eq : Ring.jacobson R_222 = RingHom.ker R_222.diagHom := R_222.jacobson_eq

/-- **`SUBSET_000002`**: the units of `R_222` are the elements with every diagonal entry nonzero. -/
@[dart_ring_fact]
theorem R_222_units_eq :
    (units R_222 : Set R_222) = {x : R_222 | ∀ i, R_222.diagHom x i ≠ 0} :=
  Set.ext fun y => R_222.mem_units_iff y

/-- **`SUBSET_000003`**: the nilpotents of `R_222` are the elements with zero diagonal
(`R_222.isNilpotent_iff`). -/
@[dart_ring_fact]
theorem R_222_nilpotents_eq :
    (nilpotents R_222 : Set R_222) = {x : R_222 | R_222.diagHom x = 0} :=
  Set.ext fun y => R_222.isNilpotent_iff y

/-- **`SUBSET_000004`**: the idempotents of `R_222` are the elements acting on `ℚ^(ℕ)` as the
projection onto a subspace along a complement. -/
@[dart_ring_fact]
theorem R_222_idempotents_eq :
    (idempotents R_222 : Set R_222) =
      {x : R_222 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_222.toEnd x = p.projection q
        h} :=
  Set.ext fun y => isIdempotentElem_iff_exists_projection_of_injective R_222.toEnd_injective y

/-- **`SUBSET_000008`**: the left socle of `R_222` is the set of matrices supported on the first
row (`R_222.mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_222_socle_eq :
    (Ring.socle R_222 : Set R_222) =
      {x : R_222 | ∀ i j : ℕ, 0 < i → entry (R_222.toEnd x) i j = 0} :=
  Set.ext fun y => R_222.mem_socle_iff y

/-- **`SUBSET_000009`**: the zero divisors of `R_222` are the non-units, i.e. the elements with
some diagonal entry zero. -/
@[dart_ring_fact]
theorem R_222_zeroDivisors_eq :
    (zeroDivisors R_222 : Set R_222) = {x : R_222 | ∃ i, R_222.diagHom x i = 0} :=
  Set.ext fun y => R_222.mem_zeroDivisors_iff y

/-- **`SUBSET_000011`**: the prime radical of `R_222` equals its Jacobson radical, the elements
with zero diagonal. -/
@[dart_ring_fact]
theorem R_222_primeRadical_eq :
    (primeRadical R_222 : Set R_222) = {x : R_222 | R_222.diagHom x = 0} :=
  Set.ext fun y => R_222.mem_primeRadical_iff y

end DartLean
