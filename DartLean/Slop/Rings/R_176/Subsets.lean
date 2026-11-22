module

public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Rings.R_176.Properties
public import DartLean.Slop.Rings.R_176.Jacobson
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Rings.R_176.Flag

@[expose] public section

namespace DartLean

open EndFinsupp

/-- `SUBSET_000006`: the left singular ideal of `R_176` is `{0}`. -/
@[dart_ring_fact]
theorem R_176_singularIdeal_eq : singularIdeal R_176 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_176_isLeftNonsingular

/-- `SUBSET_000007`: the right socle of `R_176` is `{0}`. -/
@[dart_ring_fact]
theorem R_176_socle_op_eq : Ring.socle R_176ᵐᵒᵖ = ⊥ := by
  rw [Ring.socle_def]
  refine sSup_eq_bot.mpr fun p hp => ?_
  exact absurd (isSimpleModule_iff_isAtom.mp hp) (R_176_not_isAtom p)

/-- A matrix of `T_ω(ℚ)` is a unit iff all its diagonal entries are nonzero. -/
theorem R_176_mem_units_iff (x : R_176) : x ∈ units R_176 ↔ ∀ i, R_176.diagHom x i ≠ 0 := by
  refine ⟨fun h i => ?_, R_176.isUnit_of_diagHom_ne_zero⟩
  exact (Pi.isUnit_iff.mp (h.map R_176.diagHom) i).ne_zero

/-- `units R_176` as a set (`R_176_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_176_units_eq :
    (units R_176 : Set R_176) = {x : R_176 | ∀ i, R_176.diagHom x i ≠ 0} :=
  Set.ext fun y => R_176_mem_units_iff (x := y)

/-- **Idempotents**: the elements acting on `ℚ^(ℕ)` as the projection onto a subspace along a
complement. -/
theorem R_176_mem_idempotents_iff (x : R_176) :
    x ∈ idempotents R_176 ↔
      ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_176.toEnd x = p.projection q h :=
  isIdempotentElem_iff_exists_projection_of_injective R_176.toEnd_injective x

/-- `idempotents R_176` as a set (`R_176_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_176_idempotents_eq :
    (idempotents R_176 : Set R_176) =
      {x : R_176 | ∃ (p q : Submodule ℚ (ℕ →₀ ℚ)) (h : IsCompl p q), R_176.toEnd x = p.projection q
        h} :=
  Set.ext fun y => R_176_mem_idempotents_iff (x := y)

open EndFinsupp in
/-- An upper triangular column-finite operator with a zero diagonal entry at `i` kills a nonzero
vector supported on `{0, …, i}`: its `(i+1) × (i+1)` corner is upper triangular with zero
determinant. -/
theorem R_176_exists_ker {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_176Sub) {i : ℕ}
    (hi : entry f i i = 0) : ∃ v : ℕ →₀ ℚ, v ≠ 0 ∧ f v = 0 ∧ ∀ r, i < r → v r = 0 := by
  classical
  let A : Matrix (Fin (i + 1)) (Fin (i + 1)) ℚ := Matrix.of fun r c => entry f r c
  have hA : A.BlockTriangular id := fun r c hcr => hf r c hcr
  have hdet : A.det = 0 := by
    rw [Matrix.det_of_isUpperTriangular hA]
    exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last i)) (by simpa [A] using hi)
  obtain ⟨w, hw, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : ℕ →₀ ℚ := ∑ c : Fin (i + 1), w c • Finsupp.single (c : ℕ) 1
  have hv : ∀ r, v r = ∑ c : Fin (i + 1), if (c : ℕ) = r then w c else 0 := by
    intro r
    simp only [v, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hfv : ∀ r, f v r = ∑ c : Fin (i + 1), w c * entry f r c := by
    intro r
    simp only [v, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      entry_def]
  refine ⟨v, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp hw
    intro h0
    apply hc
    have := hv c
    rw [h0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_eq_single c] at this
    · simpa using this.symm
    · intro d _ hd
      exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h) hd
    · simp
  · refine Finsupp.ext fun r => ?_
    rw [hfv, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hr : r ≤ i
    · have := congrFun hAw ⟨r, Nat.lt_succ_of_le hr⟩
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [hf r c (by omega), mul_zero]
  · intro r hr
    rw [hv]
    refine Finset.sum_eq_zero fun c _ => ?_
    exact ite_eq_right_iff.mpr fun h => absurd h (by omega)

open EndFinsupp in
/-- **Zero divisors** of `T_ω(ℚ)`: exactly the non-units, i.e. the matrices with a zero diagonal
entry.  If the `i`-th diagonal entry vanishes, `x` kills a nonzero `v ∈ ⟨e₀, …, eᵢ⟩`, and so
`x · y = 0` for the upper triangular `y` sending `e_k ↦ v` (`k ≥ i`), `e_k ↦ 0` (`k < i`). -/
theorem R_176_mem_zeroDivisors_iff (x : R_176) :
    x ∈ zeroDivisors R_176 ↔ ∃ i, R_176.diagHom x i = 0 := by
  classical
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact hx ((R_176_mem_units_iff x).mpr h).mem_nonZeroDivisors
  · rintro ⟨i, hi⟩ hreg
    obtain ⟨v, hv0, hfv, hvsupp⟩ := R_176_exists_ker (R_176.toEnd_mem x) hi
    let g : Module.End ℚ (ℕ →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun k => if i ≤ k then v else 0)
    have hg : ∀ k, g (Finsupp.single k 1) = if i ≤ k then v else 0 := fun k => by
      simp [g, Finsupp.linearCombination_single]
    have hgmem : g ∈ R_176Sub := by
      intro r k hkr
      rw [entry_def, hg]
      split_ifs with hik
      · exact hvsupp r (by omega)
      · rfl
    have hxg : x * ⟨g, hgmem⟩ = 0 := by
      apply R_176.toEnd_injective
      rw [map_mul, map_zero]
      refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
      change R_176.toEnd x (g (Finsupp.single k 1)) = 0
      rw [hg]
      split_ifs
      · exact hfv
      · exact map_zero _
    have := (mem_nonZeroDivisors_iff.mp hreg).1 _ hxg
    apply hv0
    have h2 := congrArg (fun z : R_176 => R_176.toEnd z (Finsupp.single i 1)) this
    simp only [map_zero, LinearMap.zero_apply] at h2
    change g (Finsupp.single i 1) = 0 at h2
    rw [hg] at h2
    simpa using h2

open EndFinsupp in
/-- `zeroDivisors R_176` as a set (`R_176_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_176_zeroDivisors_eq :
    (zeroDivisors R_176 : Set R_176) = {x : R_176 | ∃ i, R_176.diagHom x i = 0} :=
  Set.ext fun y => R_176_mem_zeroDivisors_iff (x := y)

/-! ### The left socle: the first row -/

/-- Left multiplication by `y` acts on a matrix supported on row `0` as the scalar `y₀₀`. -/
theorem R_176.toEnd_mul_of_row0 {x : R_176}
    (hx : ∀ i j : ℕ, 0 < i → entry (R_176.toEnd x) i j = 0) (y : R_176) :
    R_176.toEnd (y * x) = entry (R_176.toEnd y) 0 0 • R_176.toEnd x := by
  refine LinearMap.ext fun v => ?_
  set c := R_176.toEnd x v 0 with hc
  have hxv : R_176.toEnd x v = Finsupp.single 0 c := by
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hc]
    · rw [Finsupp.single_eq_of_ne (by omega)]
      exact apply_eq_zero_of_forall _ v i fun j _ => hx i j hi
  have hy0 : R_176.toEnd y (Finsupp.single 0 1) =
      entry (R_176.toEnd y) 0 0 • Finsupp.single 0 1 := by
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [entry_def]
    · rw [show R_176.toEnd y (Finsupp.single 0 1) i = 0 from R_176Sub.column_apply_eq_zero y.property hi,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne (by omega), smul_zero]
  rw [map_mul, mul_apply_eq_comp, LinearMap.smul_apply, hxv,
    show Finsupp.single 0 c = c • Finsupp.single (0 : ℕ) (1 : ℚ) by simp, map_smul, hy0,
    smul_comm]

theorem R_176.toEnd_algebraMap (q : ℚ) :
    R_176.toEnd (algebraMap ℚ R_176 q) = algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q :=
  R_176Sub.val.commutes q

/-- **`SUB_8`**: the left socle of `T_ω(ℚ)` is the set of matrices supported on the first row.
Such a matrix spans a one-dimensional, hence minimal, left ideal (`R_176.toEnd_mul_of_row0`); and
the socle is killed by the Jacobson radical (the strictly upper triangular matrices), so
`E₀ᵢ · s = 0` for `i > 0`, i.e. row `i` of `s` vanishes. -/
theorem R_176_mem_socle_iff (x : R_176) :
    x ∈ Ring.socle R_176 ↔ ∀ i j : ℕ, 0 < i → entry (R_176.toEnd x) i j = 0 := by
  constructor
  · intro hx i j hi
    have hJ : R_176.matrixUnit 0 i ∈ Ring.jacobson R_176 := by
      rw [R_176.jacobson_eq, R_176.mem_ker_diagHom_iff]
      intro k
      rw [R_176.toEnd_matrixUnit (Nat.zero_le i), MatrixUnits.mu, entry_def, rankOne_apply]
      by_cases hk : k = i
      · subst hk
        simp only [Finsupp.single_eq_same, one_smul]
        exact Finsupp.single_eq_of_ne (by omega)
      · simp [Finsupp.single_eq_of_ne' hk]
    have h0 := congrArg (fun z : R_176 => R_176.toEnd z (Finsupp.single j 1) 0)
      (jacobson_mul_socle_eq_zero hJ hx)
    simp only [map_mul, mul_apply_eq_comp, R_176.toEnd_matrixUnit (Nat.zero_le i),
      MatrixUnits.mu, rankOne_apply, map_zero, LinearMap.zero_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0
    rw [entry_def]
    exact h0
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    refine le_socle_of_isAtom (isAtom_span_singleton hx0 fun y hy hy0 => ?_)
      (Ideal.mem_span_singleton_self x)
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hd := R_176.toEnd_mul_of_row0 hx d
    have hd0 : entry (R_176.toEnd d) 0 0 ≠ 0 := fun h => hy0 (R_176.toEnd_injective (by
      rw [smul_eq_mul, hd, h, zero_smul, map_zero]))
    refine Submodule.mem_span_singleton.2 ⟨algebraMap ℚ R_176 (entry (R_176.toEnd d) 0 0)⁻¹,
      R_176.toEnd_injective ?_⟩
    rw [smul_eq_mul, smul_eq_mul, map_mul, hd, R_176.toEnd_algebraMap, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ hd0, one_smul]

/-- `Ring.socle R_176` as a set (`R_176_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_176_socle_eq :
    (Ring.socle R_176 : Set R_176) =
      {x : R_176 | ∀ i j : ℕ, 0 < i → entry (R_176.toEnd x) i j = 0} :=
  Set.ext fun y => R_176_mem_socle_iff (x := y)

/-! ## The prime radical of `T_ω(ℚ)` (`SUBSET_000011`)

The prime radical is the ideal of strictly upper triangular matrices with only **finitely many
nonzero rows**.

* `⊇`: if rows `≥ n` vanish, `x` maps vectors supported below `m` to vectors supported below
  `min m (n+1) - 1`; the sets `A k` of matrices lowering this bound by `k` form a multiplicative
  filtration with `A (n+1) = 0`, so `x` is strongly nilpotent (`mem_primeRadical_of_filtration`).
* `⊆`: the diagonal entries vanish because each `x ↦ x_{ii}` is a ring map onto `ℚ`.  The strictly
  upper triangular matrices with infinitely many nonzero rows form an **m-system**: for `x, y` in it
  choose `b₀ = 0 ≤ i₀ < ρ₀ ≤ k₀ < σ₀ = b₁ ≤ i₁ < ⋯` with `x_{i_l ρ_l} ≠ 0`, `y_{k_l σ_l} ≠ 0`;
  the connector `r = Σ_l E_{ρ_l k_l}` is upper triangular and
  `(x r y)_{i_l σ_l} = x_{i_l ρ_l} y_{k_l σ_l} ≠ 0` (all other terms die by strict triangularity),
  so `x r y` again has infinitely many nonzero rows.  An m-system avoiding `0` misses some prime. -/

namespace R_176

/-- `f` has infinitely many nonzero rows. -/
def InfRows (f : Module.End ℚ (ℕ →₀ ℚ)) : Prop := ∀ n, ∃ i, n ≤ i ∧ ∃ j, entry f i j ≠ 0

theorem suppBelow_of_mem_R_176Sub {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ R_176Sub)
    {v : ℕ →₀ ℚ} {m : ℕ} (h : SuppBelow v m) : SuppBelow (f v) m := by
  intro i hi
  refine apply_eq_zero_of_forall f v i fun k hk => ?_
  have hkm : k < m := by
    by_contra hc
    exact Finsupp.mem_support_iff.mp hk (h k (not_lt.mp hc))
  exact hf i k (by omega)

/-- **The m-system step**: two strictly upper triangular matrices with infinitely many nonzero
rows admit an upper triangular connector `r` with `X r Y` again having infinitely many nonzero
rows. -/
theorem exists_connector {X Y : Module.End ℚ (ℕ →₀ ℚ)} (hX : StrictUpper X) (hY : StrictUpper Y)
    (hXi : InfRows X) (hYi : InfRows Y) : ∃ r ∈ R_176Sub, InfRows (X * r * Y) := by
  classical
  choose fi hfi fj hfj using hXi
  choose gi hgi gj hgj using hYi
  let b : ℕ → ℕ := fun l => Nat.rec 0 (fun _ c => gj (fj c)) l
  have hbs : ∀ l, b (l + 1) = gj (fj (b l)) := fun l => rfl
  have h1 : ∀ l, b l ≤ fi (b l) := fun l => hfi _
  have h2 : ∀ l, fi (b l) < fj (b l) := fun l => by
    by_contra h
    exact hfj (b l) (hX _ _ (not_lt.mp h))
  have h3 : ∀ l, fj (b l) ≤ gi (fj (b l)) := fun l => hgi _
  have h4 : ∀ l, gi (fj (b l)) < b (l + 1) := fun l => by
    rw [hbs]
    by_contra h
    exact hgj (fj (b l)) (hY _ _ (not_lt.mp h))
  have hbmono : StrictMono b := strictMono_nat_of_lt_succ fun l => by
    have := h1 l; have := h2 l; have := h3 l; have := h4 l; omega
  set k : ℕ → ℕ := fun l => gi (fj (b l)) with hk
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ fun l => by
    have := h4 l; have := h1 (l + 1); have := h2 (l + 1); have := h3 (l + 1)
    simp only [hk]; omega
  -- the connector
  let g : ℕ → (ℕ →₀ ℚ) := fun c =>
    if h : ∃ l, k l = c then Finsupp.single (fj (b (Classical.choose h))) 1 else 0
  have hg_k : ∀ l, g (k l) = Finsupp.single (fj (b l)) 1 := by
    intro l
    have h : ∃ l', k l' = k l := ⟨l, rfl⟩
    simp only [g, h, ↓reduceDIte]
    rw [hkmono.injective (Classical.choose_spec h)]
  have hg_other : ∀ c, (∀ l, k l ≠ c) → g c = 0 := by
    intro c hc
    simp only [g, not_exists.mpr hc, ↓reduceDIte]
  let r : Module.End ℚ (ℕ →₀ ℚ) := Finsupp.linearCombination ℚ g
  have hr_single : ∀ c, r (Finsupp.single c 1) = g c := fun c => by
    simp [r, Finsupp.linearCombination_single]
  have hr : r ∈ R_176Sub := by
    intro a c hca
    rw [entry_def, hr_single]
    by_cases h : ∃ l, k l = c
    · obtain ⟨l, rfl⟩ := h
      rw [hg_k, Finsupp.single_eq_of_ne']
      have := h3 l
      simp only [hk] at hca
      omega
    · rw [hg_other c (not_exists.mp h)]
      rfl
  refine ⟨r, hr, fun n => ⟨fi (b n), (hbmono.id_le n).trans (h1 n), b (n + 1), ?_⟩⟩
  rw [entry_def, mul_apply_eq_comp, mul_apply_eq_comp]
  set v := Y (Finsupp.single (b (n + 1)) 1) with hv
  have hvk : v (k n) ≠ 0 := by
    rw [hv, hbs]
    exact hgj _
  have hvsupp : ∀ c, v c ≠ 0 → c < b (n + 1) := fun c hc => by
    by_contra h
    exact hc (hY c (b (n + 1)) (not_lt.mp h))
  set w := v.erase (k n) with hw
  have hdec : v = Finsupp.single (k n) (v (k n)) + w := (Finsupp.single_add_erase _ _).symm
  have hrw : X (r w) (fi (b n)) = 0 := by
    refine apply_eq_zero_of_forall X (r w) _ fun c hc => ?_
    by_cases hcle : c ≤ fi (b n)
    · exact hX _ _ hcle
    exfalso
    refine Finsupp.mem_support_iff.mp hc (apply_eq_zero_of_forall r w c fun c' hc' => ?_)
    have hc'1 : c' ≠ k n := fun h => by
      rw [Finsupp.mem_support_iff, h, hw, Finsupp.erase_same] at hc'
      exact hc' rfl
    have hc'2 : v c' ≠ 0 := by
      rw [Finsupp.mem_support_iff, hw, Finsupp.erase_ne hc'1] at hc'
      exact hc'
    have hc'3 := hvsupp c' hc'2
    rw [entry_def, hr_single]
    by_cases h : ∃ l, k l = c'
    · obtain ⟨m, rfl⟩ := h
      have hmn : m < n := by
        rcases lt_trichotomy m n with h | h | h
        · exact h
        · exact absurd (congrArg k h) hc'1
        · exfalso
          have e1 : b (n + 1) ≤ b m := hbmono.monotone (Nat.succ_le_of_lt h)
          have := h1 m; have := h2 m; have := h3 m
          have e2 : gi (fj (b m)) < b (n + 1) := hc'3
          omega
      rw [hg_k, Finsupp.single_eq_of_ne']
      have e1 : b (m + 1) ≤ b n := hbmono.monotone (Nat.succ_le_of_lt hmn)
      have := h4 m; have := h3 m; have := h1 n
      omega
    · rw [hg_other c' (not_exists.mp h)]
      rfl
  rw [hdec, map_add, map_add, Finsupp.add_apply, hrw, add_zero,
    show Finsupp.single (k n) (v (k n)) = v (k n) • Finsupp.single (k n) (1 : ℚ) by
      rw [Finsupp.smul_single_one],
    map_smul, map_smul, Finsupp.smul_apply, hr_single, hg_k]
  exact smul_ne_zero hvk (hfj (b n))

end R_176

/-- **`SUBSET_000011` (prime radical) of `R_176 = T_ω(ℚ)`**: the strictly upper triangular
matrices with only finitely many nonzero rows. -/
theorem R_176_mem_primeRadical_iff (x : R_176) :
    x ∈ primeRadical R_176 ↔ R_176.StrictUpper (R_176.toEnd x) ∧
      ∃ n, ∀ i, n ≤ i → ∀ j, entry (R_176.toEnd x) i j = 0 := by
  constructor
  · intro hx
    have hdiag : x ∈ RingHom.ker R_176.diagHom := by
      refine R_176.mem_ker_diagHom_iff.mpr fun i => ?_
      have := mem_primeRadical.mp hx _ (isPrimeIdeal_ker ((Pi.evalRingHom (fun _ : ℕ => ℚ) i).comp
        R_176.diagHom))
      rw [TwoSidedIdeal.mem_ker] at this
      simpa using this
    refine ⟨R_176.strictUpper_of_mem_ker hdiag, ?_⟩
    by_contra hfin
    have hinf : R_176.InfRows (R_176.toEnd x) := by
      intro n
      by_contra h
      push Not at h
      exact hfin ⟨n, fun i hi j => h i hi j⟩
    set N : Set R_176 := {z | z ∈ RingHom.ker R_176.diagHom ∧ R_176.InfRows (R_176.toEnd z)}
    have hN : IsMSystem N := by
      rintro z ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩
      obtain ⟨r, hr, hri⟩ := R_176.exists_connector (R_176.strictUpper_of_mem_ker hz1)
        (R_176.strictUpper_of_mem_ker hw1) hz2 hw2
      refine ⟨⟨r, hr⟩, Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hz1), ?_⟩
      exact hri
    have h0 : (0 : R_176) ∉ N := fun ⟨_, h⟩ => by
      obtain ⟨i, -, j, hj⟩ := h 0
      exact hj (by rw [map_zero, entry_def, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply])
    obtain ⟨P, hP, hPN⟩ := exists_isPrimeIdeal_disjoint hN ⟨x, hdiag, hinf⟩ h0
    exact hPN x ⟨hdiag, hinf⟩ (mem_primeRadical.mp hx P hP)
  · rintro ⟨hstrict, n, hn⟩
    let A : ℕ → Set R_176 := fun k => {z | ∀ (m : ℕ) (v : ℕ →₀ ℚ), R_176.SuppBelow v m →
      R_176.SuppBelow (R_176.toEnd z v) (min m (n + 1) - k)}
    refine mem_primeRadical_of_filtration (A := A) (M := n + 1) ?_ ?_ ?_
    · intro k l a ha r b hb m v hv
      have h1 := hb m v hv
      have h2 := R_176.suppBelow_of_mem_R_176Sub (R_176.toEnd_mem r) h1
      have h3 := ha _ _ h2
      have he : min (min m (n + 1) - l) (n + 1) - k = min m (n + 1) - (k + l) := by omega
      rw [he] at h3
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      exact h3
    · intro m hm a ha
      refine R_176.toEnd_injective (LinearMap.ext fun v => Finsupp.ext fun i => ?_)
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

/-- `primeRadical R_176` as a set (`R_176_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_176_primeRadical_eq :
    (primeRadical R_176 : Set R_176) =
      {x : R_176 | R_176.StrictUpper (R_176.toEnd x) ∧ ∃ n, ∀ i, n ≤ i → ∀ j, entry (R_176.toEnd x)
        i j = 0} :=
  Set.ext fun y => R_176_mem_primeRadical_iff (x := y)

/-- The Jacobson radical of `R_176` (`R_176.jacobson_eq`). -/
@[dart_ring_fact]
theorem R_176_jacobson_eq : Ring.jacobson R_176 = RingHom.ker R_176.diagHom := R_176.jacobson_eq

end DartLean
