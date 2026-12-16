module

public import DartLean.Slop.Rings.R_223.Dimension
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Ring
public import DartLean.Slop.Rings.R_222.Subsets

@[expose] public section

/-! # `R_223 = R_222⟦X⟧`: subsets

Read `t ∈ R_223` as an upper triangular matrix over the domain `ℚ⟦X⟧` (`R_223.ent`): every
`X`-degree of `t` is `λ·1 + (finitely many nonzero rows)`, so a single row index bounds each
degree, but not `t` as a whole.

* **Jacobson radical** (`SUB_1`): `J(R⟦X⟧) = constantCoeff⁻¹ J(R)` for any ring
  (`mem_jacobson_powerSeries_iff`), and `J(R_222)` is the kernel of the diagonal, so `J(R_223)` is
  the set of `t` all of whose diagonal entries `tᵢᵢ ∈ ℚ⟦X⟧` have zero constant term.
* **Units** (`SUB_2`): `t` is a unit iff its constant coefficient is a unit of `R_222`
  (`PowerSeries.isUnit_iff_constantCoeff`, valid over any ring), iff every `tᵢᵢ` has nonzero
  constant term.
* **Nilpotents** (`SUB_3`): the diagonal vanishes, and there is a uniform length at which all
  weighted sums over strictly increasing chains vanish. The weight of a chain is the product
  of the entries along it.
* **Idempotents** (`SUB_4`): exactly the conjugates `u e u⁻¹` (`u ∈ R_223ˣ`) of the constant
  idempotents `e ∈ R_222` (described in `R_222_idempotents_eq`).  For an idempotent `f` with
  constant term `e`, `f - e ∈ J`, and `u = e f + (1 - e)(1 - f)` has constant term `1` (a unit)
  and satisfies `e u = e f = u f`.
* **Zero divisors** (`SUB_9`): `t` is a zero divisor iff some diagonal entry `tᵢᵢ` is `0`.  If
  `t_{mm} = 0` the upper-left `(m+1) × (m+1)` block of `t` is singular over `ℚ⟦X⟧` and `t` kills an
  element supported in column `m` (`P94.ent_diag_ne_zero`); if no diagonal entry vanishes, then
  `t y = 0` forces `y = 0` by back substitution up each column, and `y t = 0` by forward
  substitution along each row.
* **Prime radical** (`SUB_11`): the elements with zero diagonal and only finitely many nonzero
  rows.  Such an element `f` (rows `< n`) is strongly nilpotent: products `a r b` of elements
  supported on `{(i, j) : i + k ≤ min j n}` and `{(i, j) : i + l ≤ min j n}` are supported on
  `{i + k + l ≤ min j n}`, which is empty for `k + l > n`.  Conversely a nonzero diagonal entry
  `fₘₘ` survives in the completely prime ideal `{t : tₘₘ = 0}`, and the elements with infinitely
  many nonzero rows form an m-system (`x r y` again has infinitely many nonzero rows for a suitable
  `r = Σₖ X^{cₖ} E_{cₖ bₖ}` matching a nonzero entry `(aₖ, cₖ)` of `x` with a later nonzero entry
  `(bₖ, dₖ)` of `y`), so some prime avoids them all.  In particular the prime radical is strictly
  smaller than the (non-nil) ideal of zero-diagonal elements. -/

namespace DartLean

open PowerSeries R_223 R_222

namespace R_223.Sub

/-! ### Zero divisors -/

theorem eq_zero_of_mul_left {f y : R_223} (hf : ∀ i, ent f i i ≠ 0) (h : f * y = 0) : y = 0 := by
  refine ent_ext fun i j => ?_
  rw [ent_zero]
  suffices H : ∀ m i, j < i + m → ent y i j = 0 from H (j + 1) i (by omega)
  intro m
  induction m with
  | zero => intro i hi; exact ent_eq_zero_of_lt y (by omega)
  | succ m ih =>
    intro i hi
    by_cases him : j < i + m
    · exact ih i him
    have hij := congrArg (fun t => ent t i j) h
    simp only [ent_mul, ent_zero] at hij
    by_cases hle : i ≤ j
    · rw [Finset.sum_eq_single i (fun k _ hk => by
          rcases Nat.lt_or_gt_of_ne hk with hk | hk
          · rw [ent_eq_zero_of_lt f hk, zero_mul]
          · rw [ih k (by omega), mul_zero])
        (fun hi => absurd (Finset.mem_range.mpr (by omega)) hi)] at hij
      exact (mul_eq_zero.mp hij).resolve_left (hf i)
    · exact ent_eq_zero_of_lt y (by omega)

theorem eq_zero_of_mul_right {f y : R_223} (hf : ∀ i, ent f i i ≠ 0) (h : y * f = 0) :
    y = 0 := by
  refine ent_ext fun i j => ?_
  rw [ent_zero]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hij := congrArg (fun t => ent t i j) h
    simp only [ent_mul, ent_zero] at hij
    rw [Finset.sum_eq_single j (fun k hk hkj => by
        rw [ih k (by rw [Finset.mem_range] at hk; omega), zero_mul])
      (fun hj => absurd (Finset.self_mem_range_succ j) hj)] at hij
    exact (mul_eq_zero.mp hij).resolve_right (hf j)

/-! ### Prime radical -/

/-- The candidate prime radical: zero diagonal, finitely many nonzero rows. -/
def InL (f : R_223) : Prop := ∃ n, ∀ i j, ent f i j ≠ 0 → i < j ∧ i < n

/-- The filtration for strong nilpotence. -/
def A (n k : ℕ) : Set R_223 := {f | ∀ i j, ent f i j ≠ 0 → i + k ≤ j ∧ i + k ≤ n}

theorem exists_ne_zero_of_sum {s : Finset ℕ} {g : ℕ → ℚ⟦X⟧} (h : ∑ k ∈ s, g k ≠ 0) :
    ∃ k ∈ s, g k ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero h

theorem mul_mem_A {n k : ℕ} {a : R_223} (ha : a ∈ A n k) (r : R_223) : a * r ∈ A n k := by
  intro i q h
  rw [ent_mul] at h
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum h
  have h1 := ha i p (left_ne_zero_of_mul hp)
  have h2 : p ≤ q := by
    by_contra hlt
    exact (right_ne_zero_of_mul hp) (ent_eq_zero_of_lt r (by omega))
  omega

theorem mul_mem_A' {n k l : ℕ} {a b : R_223} (ha : a ∈ A n k) (hb : b ∈ A n l) :
    a * b ∈ A n (k + l) := by
  intro i j h
  rw [ent_mul] at h
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum h
  have h1 := ha i q (left_ne_zero_of_mul hq)
  have h2 := hb q j (right_ne_zero_of_mul hq)
  omega

theorem mem_primeRadical_of_InL {f : R_223} (hf : InL f) : f ∈ primeRadical R_223 := by
  obtain ⟨n, hn⟩ := hf
  refine mem_primeRadical_of_filtration (A := A n) (M := n + 1)
    (fun k l a ha r b hb => mul_mem_A' (mul_mem_A ha r) hb)
    (fun m hm a ha => ent_ext fun i j => ?_) (fun i j h => ?_)
  · by_contra h
    rw [ent_zero] at h
    have := ha i j h
    omega
  · have := hn i j h
    omega

/-- The diagonal entry `t ↦ tₘₘ`, a ring map to the domain `ℚ⟦X⟧`. -/
noncomputable def evalDiag (m : ℕ) : R_223 →+* ℚ⟦X⟧ := (Pi.evalRingHom _ m).comp Dim.diagHom

theorem evalDiag_apply (m : ℕ) (t : R_223) : evalDiag m t = ent t m m := rfl

/-- Sum of products of entries along strictly increasing chains of length `n` from `i` to `j`. -/
noncomputable def chainSum (f : R_223) : ℕ → ℕ → ℕ → ℚ⟦X⟧
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ k ∈ Finset.Ico i j, chainSum f n i k * ent f k j

/-- In the absence of diagonal entries, each entry of a power is the corresponding chain sum. -/
theorem ent_pow_eq_chainSum (f : R_223) (hdiag : ∀ i, ent f i i = 0) (n i j : ℕ) :
    ent (f ^ n) i j = chainSum f n i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero, ent_one, chainSum]
  | succ n ih =>
    rw [pow_succ, ent_mul, chainSum]
    simp_rw [← ih]
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hki
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico] at hki
      by_cases h : k < i
      · rw [ent_eq_zero_of_lt _ h, zero_mul]
      · have : k = j := by omega
        subst k
        rw [hdiag, mul_zero]

theorem isNilpotent_iff_chainSum (f : R_223) :
    IsNilpotent f ↔ (∀ i, ent f i i = 0) ∧ ∃ n > 0, ∀ i j, chainSum f n i j = 0 := by
  constructor
  · intro hf
    have hdiag : ∀ i, ent f i i = 0 := fun i =>
      isNilpotent_iff_eq_zero.mp (hf.map (evalDiag i))
    obtain ⟨n, hn⟩ := hf
    have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst n
      simp at hn
    exact ⟨hdiag, n, hnpos, fun i j => by
      rw [← ent_pow_eq_chainSum f hdiag, hn, ent_zero]⟩
  · rintro ⟨hdiag, n, _, hn⟩
    exact ⟨n, ent_ext fun i j => by rw [ent_pow_eq_chainSum f hdiag, hn, ent_zero]⟩

/-- Elements with infinitely many nonzero rows. -/
def InfRows (f : R_223) : Prop := ∀ n, ∃ i, n ≤ i ∧ ∃ j, ent f i j ≠ 0

open Classical in
/-- The connector `r` with entries `X^p` at the positions `(c k, b k)`. -/
noncomputable def conn (c b : ℕ → ℕ) (_hcb : ∀ k, c k ≤ b k) : R_223 :=
  P94.ofEnt (fun p q => if ∃ k, c k = p ∧ b k = q then X ^ p else 0) fun d =>
    ⟨d + 1, fun i j hi => by
      split_ifs
      · rw [coeff_X_pow, ite_eq_right (by omega)]
      · rw [map_zero]⟩

open Classical in
theorem ent_conn (c b : ℕ → ℕ) (hcb : ∀ k, c k ≤ b k) (p q : ℕ) :
    ent (conn c b hcb) p q = if ∃ k, c k = p ∧ b k = q then X ^ p else 0 := by
  rw [conn, P94.ent_ofEnt]
  split_ifs with h1 h2 h2 <;> try rfl
  obtain ⟨k, rfl, rfl⟩ := h2
  exact absurd (hcb k) h1

theorem isMSystem_infRows : IsMSystem {f : R_223 | InfRows f} := by
  intro x hx y hy
  choose ax hax cx hcx using hx
  choose ay hay cy hcy using hy
  -- one step from threshold `T`: row `a` of `x` with nonzero entry `(a, c)`, then row `b ≥ c` of
  -- `y` with nonzero entry `(b, d)`
  let a : ℕ → ℕ := fun T => ax T
  let c : ℕ → ℕ := fun T => cx T
  let b : ℕ → ℕ := fun T => ay (c T)
  let d : ℕ → ℕ := fun T => cy (c T)
  have hxac : ∀ T, ent x (a T) (c T) ≠ 0 := fun T => hcx T
  have hybd : ∀ T, ent y (b T) (d T) ≠ 0 := fun T => hcy (c T)
  have hTa : ∀ T, T ≤ a T := fun T => hax T
  have hac : ∀ T, a T ≤ c T := fun T => by
    by_contra h; exact hxac T (ent_eq_zero_of_lt x (by omega))
  have hcb : ∀ T, c T ≤ b T := fun T => hay (c T)
  have hbd : ∀ T, b T ≤ d T := fun T => by
    by_contra h; exact hybd T (ent_eq_zero_of_lt y (by omega))
  let thr : ℕ → ℕ := fun k => Nat.rec 0 (fun _ t => d t + 1) k
  have hthr : ∀ k, thr (k + 1) = d (thr k) + 1 := fun _ => rfl
  have hmono : ∀ k k', k < k' → d (thr k) < thr k' := by
    intro k k' hkk'
    induction k' with
    | zero => omega
    | succ k' ih =>
      rw [hthr]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkk' with h | h
      · have := ih h
        have := hTa (thr k')
        have := hac (thr k')
        have := hcb (thr k')
        have := hbd (thr k')
        omega
      · subst h; omega
  -- all four sequences along `thr`
  let A' : ℕ → ℕ := fun k => a (thr k)
  let C' : ℕ → ℕ := fun k => c (thr k)
  let B' : ℕ → ℕ := fun k => b (thr k)
  let D' : ℕ → ℕ := fun k => d (thr k)
  have hlt : ∀ k k', k < k' → D' k < A' k' := fun k k' h =>
    lt_of_lt_of_le (hmono k k' h) (hTa _)
  have hCB : ∀ k, C' k ≤ B' k := fun k => hcb _
  refine ⟨conn C' B' hCB, fun n => ⟨A' n, ?_, D' n, ?_⟩⟩
  · -- `A'` is strictly increasing
    have : ∀ k, k ≤ A' k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        have := hlt k (k + 1) (by omega)
        have := hac (thr k); have := hcb (thr k); have := hbd (thr k)
        simp only [A', C', B', D'] at *
        omega
    exact this n
  · -- the `(A' n, D' n)` entry of `x r y` is `x_{A' C'} X^{C'} y_{B' D'} ≠ 0`
    have key : ∀ k k', C' k' = C' k → k' = k := by
      intro k k' h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have := hlt k' k h'; have := hac (thr k); have := hcb (thr k'); have := hbd (thr k')
        simp only [A', C', B', D'] at *; omega
      · have := hlt k k' h'; have := hac (thr k'); have := hcb (thr k); have := hbd (thr k)
        simp only [A', C', B', D'] at *; omega
    have keyB : ∀ k k', B' k' = B' k → k' = k := by
      intro k k' h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have := hlt k' k h'; have := hac (thr k); have := hcb (thr k); have := hbd (thr k')
        simp only [A', C', B', D'] at *; omega
      · have := hlt k k' h'; have := hac (thr k'); have := hcb (thr k'); have := hbd (thr k)
        simp only [A', C', B', D'] at *; omega
    -- a term `x_{A' n, p} r_{p q} y_{q, D' n}` vanishes unless `(p, q) = (C' n, B' n)`
    have term : ∀ p q, ent x (A' n) p * ent (conn C' B' hCB) p q * ent y q (D' n) ≠ 0 →
        p = C' n ∧ q = B' n := by
      intro p q h
      have hx0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
      have hr0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
      have hy0 := right_ne_zero_of_mul h
      rw [ent_conn] at hr0
      split_ifs at hr0 with hk
      · obtain ⟨k, rfl, rfl⟩ := hk
        rcases lt_trichotomy k n with h' | rfl | h'
        · exfalso; apply hx0; apply ent_eq_zero_of_lt
          have := hlt k n h'; have := hcb (thr k); have := hbd (thr k)
          simp only [A', C', B', D'] at *; omega
        · exact ⟨rfl, rfl⟩
        · exfalso; apply hy0; apply ent_eq_zero_of_lt
          have := hlt n k h'; have := hac (thr k); have := hcb (thr k)
          simp only [A', C', B', D'] at *; omega
      · exact absurd rfl hr0
    have hsum : ent (x * conn C' B' hCB * y) (A' n) (D' n) =
        ent x (A' n) (C' n) * X ^ (C' n) * ent y (B' n) (D' n) := by
      simp only [ent_mul, Finset.sum_mul]
      rw [Finset.sum_eq_single (B' n)]
      · rw [Finset.sum_eq_single (C' n)]
        · rw [ent_conn, ite_eq_left ⟨n, rfl, rfl⟩]
        · intro p _ hp
          by_contra h0
          exact hp (term _ _ h0).1
        · intro hp
          exact absurd (Finset.mem_range.mpr (by
            have := hcb (thr n); simp only [C', B'] at *; omega)) hp
      · intro q _ hq
        refine Finset.sum_eq_zero fun p _ => ?_
        by_contra h0
        exact hq (term _ _ h0).2
      · intro hq
        exact absurd (Finset.mem_range.mpr (by have := hbd (thr n); simp only [B', D']; omega)) hq
    rw [hsum]
    exact mul_ne_zero (mul_ne_zero (hxac _) (pow_ne_zero _ X_ne_zero)) (hybd _)

theorem not_mem_primeRadical_of_not_InL {f : R_223} (hf : ¬ InL f) : f ∉ primeRadical R_223 := by
  intro hmem
  by_cases hd : ∃ m, ent f m m ≠ 0
  · obtain ⟨m, hm⟩ := hd
    have hP := isPrimeIdeal_ker (evalDiag m)
    have := mem_primeRadical.mp hmem _ hP
    rw [TwoSidedIdeal.mem_ker, evalDiag_apply] at this
    exact hm this
  · push Not at hd
    have hinf : InfRows f := by
      intro n
      by_contra h
      push Not at h
      refine hf ⟨n, fun i j hij => ⟨?_, ?_⟩⟩
      · rcases lt_trichotomy i j with h' | rfl | h'
        · exact h'
        · exact absurd (hd i) hij
        · exact absurd (ent_eq_zero_of_lt f h') hij
      · by_contra hi
        exact hij (h i (by omega) j)
    obtain ⟨P, hP, hN⟩ := exists_isPrimeIdeal_disjoint isMSystem_infRows ⟨f, hinf⟩
      (fun h0 => by
        obtain ⟨i, _, j, hj⟩ := h0 0
        exact hj (ent_zero i j))
    exact hN f hinf (mem_primeRadical.mp hmem P hP)

/-! ### Jacobson radical, units, idempotents -/

theorem constantCoeff_ent (f : R_223) (i j : ℕ) :
    constantCoeff (ent f i j) = e (constantCoeff (R := R_222) f) i j := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ent, coeff_zero_eq_constantCoeff_apply]

theorem mem_jacobson_iff (f : R_223) :
    f ∈ Ring.jacobson R_223 ↔ ∀ i, constantCoeff (ent f i i) = 0 := by
  change f ∈ Ring.jacobson R_222⟦X⟧ ↔ _
  rw [mem_jacobson_powerSeries_iff, DartLean.R_222_jacobson_eq, RingHom.mem_ker, funext_iff]
  simp only [constantCoeff_ent, R_222.diagHom_eq_e, Pi.zero_apply]

theorem isUnit_iff (f : R_223) : IsUnit f ↔ ∀ i, constantCoeff (ent f i i) ≠ 0 := by
  change IsUnit (show R_222⟦X⟧ from f) ↔ _
  rw [isUnit_iff_constantCoeff]
  simp only [constantCoeff_ent, ← R_222.diagHom_eq_e]
  exact R_222.mem_units_iff _

/-- In any power series ring an idempotent is conjugate to its constant term: with `E = C e`,
`e = f₀`, the element `w = E f + (1 - E)(1 - f)` has constant term `1` and `E w = w f`. -/
theorem exists_conj_of_idempotent {R : Type*} [Ring R] {f : R⟦X⟧} (hf : IsIdempotentElem f) :
    ∃ (u : R⟦X⟧ˣ) (e : R), IsIdempotentElem e ∧ f = u * PowerSeries.C e * ↑u⁻¹ := by
  set e : R := constantCoeff f with he
  have hee : IsIdempotentElem e := by
    rw [IsIdempotentElem, he, ← map_mul, hf.eq]
  set E : R⟦X⟧ := PowerSeries.C e with hE
  have hEE : E * E = E := by rw [hE, ← map_mul, hee.eq]
  have hE1 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hEE, sub_self]
  have hf1 : (1 - f) * f = 0 := by rw [sub_mul, one_mul, hf.eq, sub_self]
  set w : R⟦X⟧ := E * f + (1 - E) * (1 - f) with hw
  have hw1 : constantCoeff w = 1 := by
    rw [hw, map_add, map_mul, map_mul, map_sub, map_sub, map_one, hE, constantCoeff_C, ← he]
    have : e * e = e := hee.eq
    calc e * e + (1 - e) * (1 - e) = 1 + 2 * (e * e) - 2 * e := by noncomm_ring
      _ = 1 := by rw [this, add_sub_cancel_right]
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff.mpr (hw1 ▸ isUnit_one) : IsUnit w)
  have hEw : E * w = w * f := by
    calc E * w = E * E * f + E * (1 - E) * (1 - f) := by rw [hw]; noncomm_ring
      _ = E * f := by rw [hEE, hE1, zero_mul, add_zero]
      _ = E * (f * f) + (1 - E) * ((1 - f) * f) := by rw [hf.eq, hf1, mul_zero, add_zero]
      _ = w * f := by rw [hw]; noncomm_ring
  refine ⟨u⁻¹, e, hee, ?_⟩
  rw [inv_inv]
  calc f = ↑u⁻¹ * (↑u * f) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑u⁻¹ * (E * ↑u) := by rw [hu, hEw]
    _ = ↑u⁻¹ * E * ↑u := (mul_assoc _ _ _).symm

end R_223.Sub

open R_223.Sub

/-- `SUBSET_000001` for `RING_000223`: `J(R_222⟦X⟧) = constantCoeff⁻¹ J(R_222)`, i.e. the elements
whose diagonal entries (in `ℚ⟦X⟧`) all have zero constant term. -/
@[dart_ring_fact]
theorem R_223_jacobson_eq :
    (Ring.jacobson R_223 : Set R_223) = {f | ∀ i, constantCoeff (ent f i i) = 0} :=
  Set.ext fun f => mem_jacobson_iff f

/-- `SUBSET_000002` for `RING_000223`: the units are the elements whose diagonal entries all have
nonzero constant term. -/
@[dart_ring_fact]
theorem R_223_units_eq : units R_223 = {f | ∀ i, constantCoeff (ent f i i) ≠ 0} :=
  Set.ext fun f => isUnit_iff f

/-- The nilpotents are the zero-diagonal matrices whose chain sums vanish at a common length. -/
@[dart_ring_fact]
theorem R_223_nilpotents_eq :
    nilpotents R_223 =
      {f | (∀ i, ent f i i = 0) ∧ ∃ n > 0, ∀ i j, chainSum f n i j = 0} :=
  Set.ext isNilpotent_iff_chainSum

/-- `SUBSET_000004` for `RING_000223`: the idempotents are the conjugates (by units of `R_223`) of
the constant idempotents of `R_222`. -/
@[dart_ring_fact]
theorem R_223_idempotents_eq :
    idempotents R_223 =
      {f | ∃ (u : R_222⟦X⟧ˣ) (e : R_222), IsIdempotentElem e ∧ f = u * PowerSeries.C e * ↑u⁻¹} := by
  refine Set.ext fun f => ⟨exists_conj_of_idempotent (R := R_222), ?_⟩
  rintro ⟨u, e, he, rfl⟩
  have hC : (PowerSeries.C e : R_222⟦X⟧) * PowerSeries.C e = PowerSeries.C e := by
    rw [← map_mul, he.eq]
  change (_ : R_222⟦X⟧) * _ = _
  calc (u : R_222⟦X⟧) * PowerSeries.C e * ↑u⁻¹ * (↑u * PowerSeries.C e * ↑u⁻¹)
      = ↑u * (PowerSeries.C e * (↑u⁻¹ * ↑u) * PowerSeries.C e) * ↑u⁻¹ := by noncomm_ring
    _ = _ := by rw [Units.inv_mul, mul_one, hC]

/-- `SUBSET_000009` for `RING_000223`: the zero divisors are the elements with a vanishing
diagonal entry (as an upper triangular matrix over `ℚ⟦X⟧`). -/
@[dart_ring_fact]
theorem R_223_zeroDivisors_eq : zeroDivisors R_223 = {f | ∃ i, ent f i i = 0} := by
  refine Set.ext fun f => ⟨fun hf => ?_, fun ⟨i, hi⟩ hf => P94.ent_diag_ne_zero hf i hi⟩
  by_contra h
  have h' : ∀ i, ent f i i ≠ 0 := fun i hi => h ⟨i, hi⟩
  exact hf (mem_nonZeroDivisors_iff.mpr
    ⟨fun y hy => eq_zero_of_mul_left h' hy, fun y hy => eq_zero_of_mul_right h' hy⟩)

/-- `SUBSET_000011` for `RING_000223`: the prime radical consists of the elements with zero
diagonal and only finitely many nonzero rows. -/
@[dart_ring_fact]
theorem R_223_primeRadical_eq :
    (primeRadical R_223 : Set R_223) =
      {f | ∃ n, ∀ i j, ent f i j ≠ 0 → i < j ∧ i < n} := by
  ext f
  exact ⟨fun h => by_contra fun h' => not_mem_primeRadical_of_not_InL h' h,
    fun h => mem_primeRadical_of_InL h⟩

end DartLean
