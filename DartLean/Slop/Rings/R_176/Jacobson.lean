module

public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.Slop.Products.PiIdealLattice
public import DartLean.Slop.Rings.R_176.Diagonal
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `J(T_ω(ℚ))` is the ideal of strictly upper triangular matrices

DART's description of `RING_000176`'s radical.  Both inclusions are short once the diagonal ring
homomorphism `R_176.diagHom : T_ω(ℚ) ↠ ∏_ω ℚ` of `Diagonal.lean` is available:

* `J ⊆ ker diagHom`, because `diagHom` is surjective and `J(∏_ω ℚ) = 0` (a product of fields is
  semiprimitive — `PiIdeal.jacobson_pi`);
* `ker diagHom ⊆ J`, because a strictly upper triangular `u` is *locally nilpotent* — `uᵐ` kills
  every vector supported below `m` (`R_176.pow_apply_eq_zero`) — so the finite geometric series
  `∑_{n ≤ j} uⁿ e_j` assembles a genuine two-sided inverse of `1 - u`
  (`R_176.isUnit_one_sub_of_strictUpper`), and the Jacobson criterion
  `x ∈ J ↔ ∀ y, IsUnit (1 + y x)` applies.

This is what `P_22` (`J` is not nil: the superdiagonal is in `J` and is not nilpotent), `P_24`,
`P_26`, `P_29` and `P_31` all run on.
-/

namespace R_176

/-- `u` is **strictly** upper triangular: `u_{ik} = 0` for `k ≤ i`. -/
def StrictUpper (u : Module.End ℚ (ℕ →₀ ℚ)) : Prop := ∀ i k : ℕ, k ≤ i → entry u i k = 0

theorem StrictUpper.mem (hu : StrictUpper u) : u ∈ R_176Sub := fun i k hki => hu i k hki.le

/-- `v` is supported below `m`: `v i = 0` for `i ≥ m`. -/
def SuppBelow (v : ℕ →₀ ℚ) (m : ℕ) : Prop := ∀ i : ℕ, m ≤ i → v i = 0

theorem suppBelow_single (j : ℕ) (c : ℚ) : SuppBelow (Finsupp.single j c) (j + 1) := by
  intro i hi
  rw [Finsupp.single_apply, ite_eq_right]
  omega

theorem SuppBelow.apply {u : Module.End ℚ (ℕ →₀ ℚ)} (hu : StrictUpper u) {v : ℕ →₀ ℚ} {m : ℕ}
    (h : SuppBelow v m) : SuppBelow (u v) m := by
  intro i hi
  refine apply_eq_zero_of_forall u v i fun k hk => ?_
  have hkm : k < m := by
    by_contra hc
    exact Finsupp.mem_support_iff.mp hk (h k (not_lt.mp hc))
  exact hu i k (by omega)

theorem SuppBelow.apply_succ {u : Module.End ℚ (ℕ →₀ ℚ)} (hu : StrictUpper u) {v : ℕ →₀ ℚ}
    {m : ℕ} (h : SuppBelow v (m + 1)) : SuppBelow (u v) m := by
  intro i hi
  refine apply_eq_zero_of_forall u v i fun k hk => ?_
  have hkm : k < m + 1 := by
    by_contra hc
    exact Finsupp.mem_support_iff.mp hk (h k (not_lt.mp hc))
  exact hu i k (by omega)

theorem SuppBelow.pow {u : Module.End ℚ (ℕ →₀ ℚ)} (hu : StrictUpper u) {v : ℕ →₀ ℚ} {m : ℕ}
    (h : SuppBelow v m) : ∀ n : ℕ, SuppBelow ((u ^ n) v) m := by
  intro n
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]; exact h
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih.apply hu

/-- **A strictly upper triangular matrix is locally nilpotent**: `uᵐ` kills every vector supported
below `m`. -/
theorem pow_apply_eq_zero {u : Module.End ℚ (ℕ →₀ ℚ)} (hu : StrictUpper u) :
    ∀ (m : ℕ) (v : ℕ →₀ ℚ), SuppBelow v m → (u ^ m) v = 0 := by
  intro m
  induction m with
  | zero =>
    intro v hv
    rw [pow_zero, one_apply_eq_self]
    exact Finsupp.ext fun i => hv i (Nat.zero_le i)
  | succ m ih =>
    intro v hv
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (u v) (hv.apply_succ hu)

/-! ### The geometric series -/

variable (u : Module.End ℚ (ℕ →₀ ℚ))

/-- The truncated geometric series `∑_{n ≤ j} uⁿ e_j`, in column `j`. -/
noncomputable def geomCol (j : ℕ) : ℕ →₀ ℚ :=
  ∑ n ∈ Finset.range (j + 1), (u ^ n) (Finsupp.single j (1 : ℚ))

/-- `∑_{n ≤ j} uⁿ`, assembled column by column. -/
noncomputable def geom : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun j : ℕ => LinearMap.toSpanSingleton ℚ (ℕ →₀ ℚ) (geomCol u j)

theorem geom_single (j : ℕ) (c : ℚ) : geom u (Finsupp.single j c) = c • geomCol u j := by
  rw [geom, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

variable {u}

/-- The telescoping identity `(1 - u) ∑_{n ≤ j} uⁿ e_j = e_j`. -/
theorem one_sub_geomCol (hu : StrictUpper u) (j : ℕ) :
    (1 - u) (geomCol u j) = Finsupp.single j (1 : ℚ) := by
  have hzero : (u ^ (j + 1)) (Finsupp.single j (1 : ℚ)) = 0 :=
    pow_apply_eq_zero hu (j + 1) _ (suppBelow_single j 1)
  have hstep : u (geomCol u j) = ∑ n ∈ Finset.range (j + 1),
      (u ^ (n + 1)) (Finsupp.single j (1 : ℚ)) := by
    rw [geomCol, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_succ', mul_apply_eq_comp]
  have hsplit : ∑ n ∈ Finset.range (j + 2), (u ^ n) (Finsupp.single j (1 : ℚ))
      = (∑ n ∈ Finset.range (j + 1), (u ^ (n + 1)) (Finsupp.single j (1 : ℚ)))
        + Finsupp.single j (1 : ℚ) := by
    rw [Finset.sum_range_succ']
    simp
  have hsplit' : ∑ n ∈ Finset.range (j + 2), (u ^ n) (Finsupp.single j (1 : ℚ))
      = geomCol u j := by
    rw [show j + 2 = (j + 1) + 1 from rfl, Finset.sum_range_succ, hzero, add_zero, geomCol]
  rw [LinearMap.sub_apply, one_apply_eq_self, hstep, ← hsplit', hsplit]
  abel

/-- Every column of `geom u` beyond the diagonal `1` is supported strictly above the diagonal. -/
theorem geomCol_eq (_hu : StrictUpper u) (j : ℕ) :
    geomCol u j = Finsupp.single j (1 : ℚ)
      + ∑ n ∈ Finset.range j, (u ^ (n + 1)) (Finsupp.single j (1 : ℚ)) := by
  rw [geomCol, Finset.sum_range_succ']
  simp [add_comm]

theorem geomCol_apply_eq_zero (hu : StrictUpper u) {i j : ℕ} (hij : j ≤ i) (hne : i ≠ j) :
    geomCol u j i = 0 := by
  rw [geomCol_eq hu, add_apply, Finsupp.single_apply, ite_eq_right hne,
    zero_add, sum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h1 : SuppBelow (u (Finsupp.single j (1 : ℚ))) j :=
    SuppBelow.apply_succ hu (suppBelow_single j 1)
  have hpow : SuppBelow ((u ^ (n + 1)) (Finsupp.single j (1 : ℚ))) j := by
    rw [pow_succ, mul_apply_eq_comp]
    exact SuppBelow.pow hu h1 n
  exact hpow i hij

/-- The diagonal entry of the geometric series is `1`. -/
theorem geomCol_diag (hu : StrictUpper u) (j : ℕ) : geomCol u j j = 1 := by
  rw [geomCol_eq hu, add_apply, Finsupp.single_eq_same, sum_apply]
  have hz : ∀ n ∈ Finset.range j, (u ^ (n + 1)) (Finsupp.single j (1 : ℚ)) j = 0 := by
    intro n _
    have h1 : SuppBelow (u (Finsupp.single j (1 : ℚ))) j :=
      SuppBelow.apply_succ hu (suppBelow_single j 1)
    have hpow : SuppBelow ((u ^ (n + 1)) (Finsupp.single j (1 : ℚ))) j := by
      rw [pow_succ, mul_apply_eq_comp]
      exact SuppBelow.pow hu h1 n
    exact hpow j le_rfl
  rw [Finset.sum_eq_zero hz, add_zero]

theorem one_sub_mul_geom (hu : StrictUpper u) : (1 - u) * geom u = 1 := by
  refine Finsupp.lhom_ext fun j c => ?_
  rw [mul_apply_eq_comp, geom_single, map_smul, one_sub_geomCol hu, one_apply_eq_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem entry_geom (_hu : StrictUpper u) (i j : ℕ) : entry (geom u) i j = geomCol u j i := by
  rw [entry_def, geom_single, one_smul]

theorem strictUpper_one_sub_geom (hu : StrictUpper u) : StrictUpper (1 - geom u) := by
  intro i k hki
  have h1 : entry (1 - geom u : Module.End ℚ (ℕ →₀ ℚ)) i k
      = (if k = i then (1 : ℚ) else 0) - geomCol u k i := by
    rw [entry_def, LinearMap.sub_apply, sub_apply, one_apply_eq_self,
      Finsupp.single_apply, ← entry_geom hu, entry_def]
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := fun hc => h hc.symm
      simp [h, h']
  rw [h1]
  by_cases h : k = i
  · subst h
    rw [ite_eq_left rfl, geomCol_diag hu, sub_self]
  · rw [ite_eq_right h, geomCol_apply_eq_zero hu hki (fun hc => h hc.symm), sub_zero]

/-- **`1 - u` is a unit of `T_ω(ℚ)` for every strictly upper triangular `u`.**  The truncated
geometric series `geom u` is a right inverse; being itself of the form `1 - (strictly upper)`, it
has a right inverse of its own, and the two collapse to a genuine two-sided inverse. -/
theorem exists_inverse_one_sub (hu : StrictUpper u) :
    ∃ T : Module.End ℚ (ℕ →₀ ℚ), T ∈ R_176Sub ∧ (1 - u) * T = 1 ∧ T * (1 - u) = 1 := by
  refine ⟨geom u, ?_, one_sub_mul_geom hu, ?_⟩
  · have hmem : (1 : Module.End ℚ (ℕ →₀ ℚ)) - geom u ∈ R_176Sub :=
      StrictUpper.mem (strictUpper_one_sub_geom hu)
    have : geom u = 1 - ((1 : Module.End ℚ (ℕ →₀ ℚ)) - geom u) := by abel
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.one_mem _) hmem
  · set T := geom u with hT
    set S := geom (1 - T) with hS
    have h2 : T * S = 1 := by
      have := one_sub_mul_geom (strictUpper_one_sub_geom hu)
      rwa [sub_sub_cancel] at this
    have hSeq : S = 1 - u := by
      calc S = ((1 - u) * T) * S := by rw [one_sub_mul_geom hu, one_mul]
        _ = (1 - u) * (T * S) := by rw [mul_assoc]
        _ = 1 - u := by rw [h2, mul_one]
    rw [← hSeq]
    exact h2

end R_176

/-! ### The radical -/

namespace R_176

theorem strictUpper_of_mem_ker {x : R_176} (hx : x ∈ RingHom.ker diagHom) :
    StrictUpper (R_176.toEnd x) := by
  intro i k hki
  rcases lt_or_eq_of_le hki with h | h
  · exact R_176.toEnd_mem x i k h
  · subst h
    exact mem_ker_diagHom_iff.mp hx k

theorem entry_neg (f : Module.End ℚ (ℕ →₀ ℚ)) (i j : ℕ) : entry (-f) i j = -entry f i j := by
  rw [entry_def, entry_def, LinearMap.neg_apply, neg_apply]

theorem isUnit_one_add_mul_of_mem_ker {x : R_176} (hx : x ∈ RingHom.ker diagHom) (y : R_176) :
    IsUnit (1 + y * x) := by
  have hyx : y * x ∈ RingHom.ker diagHom := Ideal.mul_mem_left _ y hx
  have hu : StrictUpper (-(R_176.toEnd (y * x))) := by
    intro i k hki
    rw [entry_neg, strictUpper_of_mem_ker hyx i k hki, neg_zero]
  obtain ⟨T, hTmem, hT1, hT2⟩ := exists_inverse_one_sub hu
  have hEq : R_176.toEnd (1 + y * x) = 1 - -(R_176.toEnd (y * x)) := by
    rw [map_add, map_one, sub_neg_eq_add]
  refine ⟨⟨1 + y * x, ⟨T, hTmem⟩, ?_, ?_⟩, rfl⟩
  · refine R_176.toEnd_injective ?_
    rw [map_mul, map_one, hEq]
    exact hT1
  · refine R_176.toEnd_injective ?_
    rw [map_mul, map_one, hEq]
    exact hT2

theorem jacobson_pi_rat_eq_bot : Ring.jacobson (ℕ → ℚ) = ⊥ := by
  rw [PiIdeal.jacobson_pi]
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Ideal.mem_pi] at hx
  refine (Submodule.mem_bot _).mpr (funext fun i => ?_)
  have := hx i
  rw [jacobson_eq_bot_of_divisionRing ℚ, Ideal.mem_bot] at this
  exact this

/-- **DART's description of `J(RING_000176)`**: the strictly upper triangular matrices. -/
theorem jacobson_eq : Ring.jacobson R_176 = RingHom.ker diagHom := by
  have hsurj : RingHomSurjective diagHom := ⟨diagHom_surjective⟩
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have hmem : diagHom x ∈ Ideal.map diagHom (Ring.jacobson R_176) := Ideal.mem_map_of_mem _ hx
    have := JacobsonQuotient.map_jacobson_le diagHom hmem
    rw [jacobson_pi_rat_eq_bot, Ideal.mem_bot] at this
    exact this
  · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    exact fun y => isUnit_one_add_mul_of_mem_ker hx y

/-- **DART's "top" of `RING_000176`**: `T_ω(ℚ) ⧸ J ≅ ∏_ω ℚ`. -/
noncomputable def quotJacobsonEquiv : R_176 ⧸ Ring.jacobson R_176 ≃+* (ℕ → ℚ) :=
  (Ideal.quotEquivOfEq jacobson_eq).trans
    (RingHom.quotientKerEquivOfSurjective diagHom_surjective)

@[simp] theorem quotJacobsonEquiv_mk (x : R_176) :
    quotJacobsonEquiv (Ideal.Quotient.mk (Ring.jacobson R_176) x) = diagHom x := rfl

/-- The ideal of sequences supported in `[0, n)` — the strictly increasing chain that shows
`∏_ω ℚ` is not Noetherian. -/
def piRatIdeal (n : ℕ) : Ideal (ℕ → ℚ) where
  carrier := {f | ∀ i, n ≤ i → f i = 0}
  add_mem' hf hg i hi := by simp [hf i hi, hg i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hf i hi := by simp [hf i hi]

theorem not_isNoetherianRing_pi_rat : ¬ IsNoetherianRing (ℕ → ℚ) := by
  intro h
  have hmono : Monotone piRatIdeal := fun m n hmn f hf i hi => hf i (le_trans hmn hi)
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr h ⟨piRatIdeal, hmono⟩
  have heq : piRatIdeal N = piRatIdeal (N + 1) := hN (N + 1) (Nat.le_succ N)
  have h1 : (Pi.single N (1 : ℚ)) ∈ piRatIdeal (N + 1) := by
    intro i hi
    have hne : N ≠ i := by omega
    simp [hne]
  have h2 := (heq ▸ h1 : (Pi.single N (1 : ℚ)) ∈ piRatIdeal N) N le_rfl
  simp at h2

theorem not_isArtinianRing_pi_rat : ¬ IsArtinianRing (ℕ → ℚ) := by
  intro h
  exact not_isNoetherianRing_pi_rat inferInstance

/-! ### The shift: a non-nilpotent element of the radical -/

/-- The `j`-th column of the superdiagonal shift: `e_{j-1}` (and `0` in column `0`). -/
noncomputable def shiftCol : ℕ → (ℕ →₀ ℚ)
  | 0 => 0
  | j + 1 => Finsupp.single j (1 : ℚ)

/-- The matrix with `1`s on the superdiagonal, as an endomorphism of `ℕ →₀ ℚ`. -/
noncomputable def shiftEnd : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun j : ℕ => LinearMap.toSpanSingleton ℚ (ℕ →₀ ℚ) (shiftCol j)

theorem shiftEnd_single (j : ℕ) (c : ℚ) : shiftEnd (Finsupp.single j c) = c • shiftCol j := by
  rw [shiftEnd, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

theorem strictUpper_shiftEnd : StrictUpper shiftEnd := by
  intro i k hki
  rw [entry_def, shiftEnd_single, one_smul]
  cases k with
  | zero => rfl
  | succ k =>
    rw [shiftCol, Finsupp.single_apply, ite_eq_right]
    omega

theorem shiftEnd_mem : shiftEnd ∈ R_176Sub := StrictUpper.mem strictUpper_shiftEnd

/-- The superdiagonal shift, as an element of `T_ω(ℚ)`. -/
noncomputable def shift : R_176 := ⟨shiftEnd, shiftEnd_mem⟩

theorem toEnd_shift : R_176.toEnd shift = shiftEnd := rfl

theorem shift_mem_jacobson : shift ∈ Ring.jacobson R_176 := by
  rw [jacobson_eq]
  refine mem_ker_diagHom_iff.mpr fun i => ?_
  rw [toEnd_shift]
  exact strictUpper_shiftEnd i i le_rfl

theorem shiftEnd_pow_apply (n : ℕ) :
    (shiftEnd ^ n) (Finsupp.single n (1 : ℚ)) = Finsupp.single 0 (1 : ℚ) := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, shiftEnd_single, one_smul, shiftCol, ih]

/-- **The superdiagonal shift is not nilpotent** — `Sⁿ e_n = e_0 ≠ 0`. -/
theorem not_isNilpotent_shift : ¬ IsNilpotent shift := by
  rintro ⟨n, hn⟩
  have hz : (shiftEnd ^ n) = 0 := by
    have := congrArg R_176.toEnd hn
    rw [map_pow, toEnd_shift, map_zero] at this
    exact this
  have := shiftEnd_pow_apply n
  rw [hz, LinearMap.zero_apply] at this
  exact Finsupp.single_ne_zero.mpr one_ne_zero this.symm

end R_176

end DartLean
