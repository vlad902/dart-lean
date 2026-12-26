module

public import DartLean.Slop.Idealization.TrivSqZeroExtComm
public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Excellence.ArtinianNotJ0
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Slop.Framework.RingRelation

@[expose] public section

/-! # A J-0 ring whose power series ring has empty regular locus

`A := ℚ⟦t⟧`, `M := ⨁_{i ∈ ℕ} A ⧸ (tⁱ)` (a `t`-power-torsion module whose generators
`eᵢ = (0, …, 0, 1, 0, …)` have annihilator exactly `(tⁱ)`), and `R_100217 := A ⋉ M`.

* `R_100217` is **J-0** (`P_142_R_100217`): take `U = D((t, 0))`.  If `P` is a prime with
  `(t, 0) ∉ P` and `(a, m) ∈ P`, pick `N` with `t^N m = 0`; then `(t^N a, 0) ∈ P`,
  and writing `a = t^k u`
  (`u` a unit) forces `a = 0`.  So `P ⊆ 0 ⋉ M`, and each `(0, m) ∈ P` is killed by
  `(t^N, 0) ∉ P`; hence `P R_P = 0`, the stalk is a field, a regular local ring.  `U` is nonempty:
  it contains the prime `0 ⋉ M = ker (fst)`.
* `R_100217⟦X⟧` has **empty regular locus** (`regularLocus_RX_eq_empty`): `g := Σᵢ (0, eᵢ) Xⁱ` has
  `g² = 0`, and if `s g = 0` then comparing the `eₙ`-component of the `X^{j+n}`-coefficient
  gives `tⁿ ∣ fst (s_j)` for every `n`, so every `fst (s_j) = 0`, hence `s² = 0` and `s` lies in
  every prime.  So `g` survives in every stalk, which is therefore not a domain.

Hence `MP_14` (power series) fails for `P_142` (J-0).
-/

noncomputable section

namespace DartLean

namespace R_100217

open TrivSqZeroExt

/-- `A = ℚ⟦t⟧`. -/
abbrev A : Type := PowerSeries ℚ

/-- The uniformizer `t` of `A`. -/
abbrev t : A := PowerSeries.X

/-- `A ⧸ (tⁱ)`. -/
abbrev Q (i : ℕ) : Type := A ⧸ Ideal.span {t ^ i}

/-- `M = ⨁_{i ∈ ℕ} A ⧸ (tⁱ)`. -/
def M : Type := Π₀ i : ℕ, Q i

instance : AddCommGroup M := inferInstanceAs (AddCommGroup (Π₀ i : ℕ, Q i))
instance : Module A M := inferInstanceAs (Module A (Π₀ i : ℕ, Q i))
instance : Module Aᵐᵒᵖ M := oppositeModuleOfComm _ _
instance : IsCentralScalar A M := ⟨fun _ _ => rfl⟩

/-- The `n`-th component `M → A ⧸ (tⁿ)`. -/
def comp (n : ℕ) : M →+ Q n := DFinsupp.evalAddMonoidHom n

theorem comp_smul (n : ℕ) (a : A) (m : M) : comp n (a • m) = a • comp n m := rfl

theorem smul_Q_eq_zero {i : ℕ} {a : A} (ha : t ^ i ∣ a) (b : Q i) : a • b = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk _ (a * c) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left ha c

/-- `M` is `t`-power torsion. -/
theorem exists_pow_smul_eq_zero (m : M) : ∃ N : ℕ, t ^ N • m = 0 := by
  classical
  let m' : Π₀ i : ℕ, Q i := m
  refine ⟨m'.support.sup id, ?_⟩
  refine DFinsupp.ext fun i => ?_
  change t ^ m'.support.sup id • m' i = 0
  by_cases hi : i ∈ m'.support
  · exact smul_Q_eq_zero (pow_dvd_pow _ (Finset.le_sup (f := id) hi)) _
  · rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]

/-- The generator `eᵢ`. -/
def e (i : ℕ) : M := DFinsupp.single i (1 : Q i)

theorem comp_smul_e (n i : ℕ) (a : A) :
    comp n (a • e i) = if i = n then (Ideal.Quotient.mk _ a : Q n) else 0 := by
  rw [comp_smul]
  split_ifs with h
  · subst h
    change a • (DFinsupp.single i (1 : Q i) : Π₀ i : ℕ, Q i) i = _
    rw [DFinsupp.single_eq_same]
    change Ideal.Quotient.mk _ (a * 1) = _
    rw [mul_one]
  · change a • (DFinsupp.single i (1 : Q i) : Π₀ i : ℕ, Q i) n = 0
    rw [DFinsupp.single_eq_of_ne (Ne.symm h), smul_zero]

end R_100217

/-- **R_100217**: `ℚ⟦t⟧ ⋉ ⨁ᵢ ℚ⟦t⟧ ⧸ (tⁱ)`. -/
abbrev R_100217 : Type := TrivSqZeroExt R_100217.A R_100217.M

namespace R_100217

open TrivSqZeroExt

theorem mul_inr (z : R_100217) (m : M) : z * inr m = inr (z.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_inr, mul_zero, fst_inr]
  · rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, snd_inr]

theorem inl_mul (a : A) (z : R_100217) : inl a * z = inl (a * z.fst) + inr (a • z.snd) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · simp

/-! ### `R_100217` is J-0 -/

/-- Every element of a prime avoiding `(t, 0)` has zero first coordinate. -/
theorem fst_eq_zero_of_mem {P : Ideal R_100217} [hP : P.IsPrime] (ht : (inl t : R_100217) ∉ P)
    {x : R_100217} (hx : x ∈ P) : x.fst = 0 := by
  by_contra ha
  obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero x.snd
  have h1 : (inl (t ^ N * x.fst) : R_100217) ∈ P := by
    have := P.mul_mem_left (inl (t ^ N)) hx
    rwa [inl_mul, hN, inr_zero, add_zero] at this
  set k := x.fst.order.toNat
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_divided_by_X_pow_order ha
  have hx' : x.fst = t ^ k * u := by rw [hu, PowerSeries.X_pow_order_mul_divXPowOrder]
  have he : t ^ N * x.fst * ↑u⁻¹ = t ^ (N + k) := by
    rw [hx', pow_add, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have h2 : (inl (t ^ (N + k)) : R_100217) ∈ P := by
    have := P.mul_mem_right (inl (↑u⁻¹ : A)) h1
    rwa [inl_mul_inl, he] at this
  exact ht (hP.mem_of_pow_mem (N + k) (by rw [inl_pow]; exact h2))

end R_100217

open TrivSqZeroExt in
theorem P_142_R_100217 : P_142 R_100217 := by
  refine ⟨inferInstance, ?_⟩
  change ∃ U : Set (PrimeSpectrum R_100217), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R_100217
  let f : R_100217 →+* R_100217.A :=
    (TrivSqZeroExt.fstHom R_100217.A R_100217.A R_100217.M).toRingHom
  have ht0 : (R_100217.t : R_100217.A) ≠ 0 := PowerSeries.X_ne_zero
  refine ⟨PrimeSpectrum.basicOpen (inl R_100217.t : R_100217), PrimeSpectrum.isOpen_basicOpen,
    ⟨⟨RingHom.ker f, RingHom.ker_isPrime f⟩, fun h => ht0 ?_⟩, fun P hP => ?_⟩
  · exact (RingHom.mem_ker (f := f)).mp h
  have hP' : (inl R_100217.t : R_100217) ∉ P.asIdeal := hP
  change IsRegularLocalRing (Localization.AtPrime P.asIdeal)
  have hfield : IsField (Localization.AtPrime P.asIdeal) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,
      ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.asIdeal.primeCompl]
    obtain ⟨N, hN⟩ := R_100217.exists_pow_smul_eq_zero x.snd
    have hx0 : x.fst = 0 := R_100217.fst_eq_zero_of_mem hP' hx
    refine ⟨⟨inl (R_100217.t ^ N),
      fun h => hP' (P.isPrime.mem_of_pow_mem N (by rw [inl_pow]; exact h))⟩, ?_⟩
    change inl (R_100217.t ^ N) * x = 0
    rw [R_100217.inl_mul, hx0, mul_zero, inl_zero, zero_add, hN, inr_zero]
  let := hfield.toField
  infer_instance

namespace R_100217

open TrivSqZeroExt

/-! ### `R_100217⟦X⟧` has empty regular locus -/

open PowerSeries

/-- `g = Σᵢ (0, eᵢ) Xⁱ`. -/
def g : R_100217⟦X⟧ := PowerSeries.mk fun i => inr (e i)

theorem mul_eq_zero_of_fst {x y : R_100217} (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 :=
  TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

theorem g_mul_g : g * g = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul, map_zero]
  exact Finset.sum_eq_zero fun p _ => mul_eq_zero_of_fst (by simp [g]) (by simp [g])

theorem fst_coeff_eq_zero {s : R_100217⟦X⟧} (hs : s * g = 0) (j : ℕ) : (coeff j s).fst = 0 := by
  refine PowerSeries.ext fun m => ?_
  have key := congrArg (fun z : R_100217⟦X⟧ => comp (m + 1) (coeff (j + (m + 1)) z).snd) hs
  simp only [coeff_mul, map_zero, snd_zero, snd_sum, map_sum, g, coeff_mk, mul_inr, snd_inr,
    comp_smul_e] at key
  rw [Finset.sum_eq_single (j, m + 1)] at key
  · rw [ite_eq_left rfl, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff] at key
    rw [key m (Nat.lt_succ_self m), map_zero]
  · rintro ⟨a, b⟩ hab hne
    refine ite_eq_right_iff.mpr fun hb => ?_
    subst hb
    rw [Finset.mem_antidiagonal] at hab
    exact (hne (Prod.ext (by simp only; omega) rfl)).elim
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

theorem regularLocus_RX_eq_empty : regularLocus R_100217⟦X⟧ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p => ?_
  refine DualSeq.notMem_regularLocus_of_mul_self_eq_zero p g g_mul_g fun s hs hsg => hs ?_
  have hss : s * s = 0 := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mul, map_zero]
    exact Finset.sum_eq_zero fun q _ => mul_eq_zero_of_fst (fst_coeff_eq_zero hsg _)
      (fst_coeff_eq_zero hsg _)
  exact (p.isPrime.mem_or_mem (hss ▸ p.asIdeal.zero_mem)).elim id id

theorem not_P_142_RX : ¬ P_142.left R_100217⟦X⟧ :=
  not_P_142_of_regularLocus_eq_empty _ regularLocus_RX_eq_empty

theorem powerSeriesOf : PowerSeriesOf R_100217⟦X⟧ R_100217 := ⟨RingEquiv.refl _⟩

end R_100217

end DartLean
