module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_119.Subsets
public import DartLean.Slop.Rings.R_175.Dimension
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

/-! # `DIM_000001` for `RING_000119`: the Toeplitz–Jacobson algebra has classical Krull dimension `2`

`A = ℚ⟨x, y⟩/(xy - 1)`.  Its two-sided ideal lattice is classical (Jacobson; Lam, *A First Course
in Noncommutative Rings*, Ex. 1.18): `A` is a prime ring, the socle `K = FM_ω(ℚ)` (the span of the
matrix units `E i j = yⁱ(1 − yx)xʲ`, `Subsets.lean`) is the unique minimal nonzero two-sided ideal,
and `A ⧸ K ≅ ℚ[t, t⁻¹]`.  So the longest chain of prime two-sided ideals is `0 ⊊ K ⊊ M`.

The formalization never builds the quotient ring: everything is phrased through the surjection
`φ : A ↠ ℚ[t, t⁻¹]`, `x ↦ t`, `y ↦ t⁻¹`.

* `≥ 2` is the chain `⊥ < ker φ < ker (ev₁ ∘ φ)`, all three prime.
* `≤ 2` needs two facts: **every nonzero two-sided ideal contains `e = 1 − yx`** (hence contains
  the socle), and **`ker φ = FM`** — the latter by the telescoping identity
  `mon (i+1, j+1) − mon (i, j) = −E i j`, which lets every `z` be corrected modulo `FM` to the
  single monomial `σ (φ z)`.  Then the primes above `ker φ` push forward injectively into
  `Spec ℚ[t, t⁻¹]`, which has dimension `1` (`R_175_krullDim_eq`).
-/

namespace R_119Krull

open R_119.NF R_119 LaurentPolynomial

/-! ## The surjection onto the Laurent polynomials -/

/-- `ℚ⟨x, y⟩ → ℚ[t, t⁻¹]`, `x ↦ t`, `y ↦ t⁻¹`. -/
noncomputable def lfree : R_119Free →ₐ[ℚ] LaurentPolynomial ℚ :=
  FreeAlgebra.lift ℚ ![T 1, T (-1)]

@[simp] theorem lfree_X0 : lfree R_119.X0 = T 1 := by
  simp [lfree, R_119.X0, FreeAlgebra.lift_ι_apply]

@[simp] theorem lfree_Y0 : lfree R_119.Y0 = T (-1) := by
  simp [lfree, R_119.Y0, FreeAlgebra.lift_ι_apply]

/-- **`φ : R_119 ↠ ℚ[t, t⁻¹]`**, `x ↦ t`, `y ↦ t⁻¹`.  The relation `xy = 1` is satisfied because
`t · t⁻¹ = T 0 = 1`. -/
noncomputable def lhom : R_119 →ₐ[ℚ] LaurentPolynomial ℚ :=
  RingQuot.liftAlgHom ℚ ⟨lfree, by
    rintro _ _ ⟨⟩
    rw [map_mul, map_one, lfree_X0, lfree_Y0, ← T_add]
    simp⟩

@[simp] theorem lhom_mk (t : R_119Free) : lhom (R_119.mk t) = lfree t := by
  rw [lhom, R_119.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem lhom_x : lhom R_119.x = T 1 := by rw [R_119.x, lhom_mk, lfree_X0]

@[simp] theorem lhom_y : lhom R_119.y = T (-1) := by rw [R_119.y, lhom_mk, lfree_Y0]

/-- The monomial `t^d` pulled back to `R_119`: `xᵈ` for `d ≥ 0` and `y^(-d)` for `d < 0`. -/
noncomputable def monZ (d : ℤ) : R_119 :=
  if 0 ≤ d then R_119.x ^ d.toNat else R_119.y ^ (-d).toNat

@[simp] theorem lhom_monZ (d : ℤ) : lhom (monZ d) = T d := by
  rw [monZ]
  split_ifs with h
  · rw [map_pow, lhom_x, T_pow, mul_one]
    congr 1
    omega
  · rw [map_pow, lhom_y, T_pow]
    congr 1
    push_cast [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -d)]
    ring

theorem lhom_surjective : Function.Surjective lhom := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
  | C_mul_T n a =>
      refine ⟨algebraMap ℚ R_119 a * monZ n, ?_⟩
      rw [map_mul, lhom_monZ, AlgHom.commutes, ← C_eq_algebraMap]

/-! ## `⊥` and the kernels are prime two-sided ideals -/

theorem exists_ne_zero_rep_single {z : R_119} (hz : z ≠ 0) :
    ∃ (n : ℕ) (c : ℚ), R_119.rep z (Finsupp.single n c) ≠ 0 := by
  by_contra h
  push Not at h
  refine hz (rep_injective ?_)
  rw [map_zero]
  exact Finsupp.lhom_ext fun n c => by rw [h n c, LinearMap.zero_apply]

/-- **`R_119` is a prime ring**: the Toeplitz representation is faithful and transitive, so for
`a, b ≠ 0` some `a r b` is nonzero. -/
theorem isPrimeIdeal_bot : IsPrimeIdeal (⊥ : TwoSidedIdeal R_119) := by
  refine ⟨bot_ne_top, fun a b hab => ?_⟩
  rw [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  obtain ⟨n, c, hn⟩ := exists_ne_zero_rep_single hb
  obtain ⟨m, d, hm⟩ := exists_ne_zero_rep_single ha
  obtain ⟨r, hr⟩ := exists_rep_eq (R_119.rep b (Finsupp.single n c)) (Finsupp.single m d) hn
  have hz : a * r * b = 0 := by
    have h := hab r
    rwa [TwoSidedIdeal.mem_bot] at h
  refine hm ?_
  calc R_119.rep a (Finsupp.single m d)
      = R_119.rep a (R_119.rep r (R_119.rep b (Finsupp.single n c))) := by rw [hr]
    _ = R_119.rep (a * r * b) (Finsupp.single n c) := by
        rw [map_mul, map_mul]; rfl
    _ = 0 := by rw [hz, map_zero, LinearMap.zero_apply]

/-- The kernel of a ring hom into a commutative domain is a prime two-sided ideal. -/
theorem isPrimeIdeal_ker {R S : Type*} [Ring R] [CommRing S] [IsDomain S] (f : R →+* S) :
    IsPrimeIdeal (TwoSidedIdeal.ker f) := by
  refine ⟨fun htop => ?_, fun a b hab => ?_⟩
  · have h1 : (1 : R) ∈ TwoSidedIdeal.ker f := htop ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · have h := hab 1
    rw [TwoSidedIdeal.mem_ker, mul_one, map_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by rw [TwoSidedIdeal.mem_ker]; exact h)
    · exact Or.inr (by rw [TwoSidedIdeal.mem_ker]; exact h)

/-- Evaluation of a Laurent polynomial at `t = 1`. -/
noncomputable def ev1 : LaurentPolynomial ℚ →+* ℚ :=
  LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)

/-- `K = ker φ`, the socle. -/
noncomputable def Kid : TwoSidedIdeal R_119 := TwoSidedIdeal.ker (lhom : R_119 →+* LaurentPolynomial ℚ)

/-- `M = ker (ev₁ ∘ φ)`, a maximal ideal above `K`. -/
noncomputable def Mid : TwoSidedIdeal R_119 := TwoSidedIdeal.ker (ev1.comp (lhom : R_119 →+* LaurentPolynomial ℚ))

theorem mem_Kid {z : R_119} : z ∈ Kid ↔ lhom z = 0 := TwoSidedIdeal.mem_ker _

theorem mem_Mid {z : R_119} : z ∈ Mid ↔ ev1 (lhom z) = 0 := TwoSidedIdeal.mem_ker _

theorem isPrimeIdeal_Kid : IsPrimeIdeal Kid := isPrimeIdeal_ker _

theorem isPrimeIdeal_Mid : IsPrimeIdeal Mid := isPrimeIdeal_ker _

theorem lhom_e : lhom e = 0 := by
  rw [e, map_sub, map_one, map_mul, lhom_x, lhom_y, ← T_add]
  simp

theorem bot_lt_Kid : (⊥ : TwoSidedIdeal R_119) < Kid := by
  refine lt_of_le_of_ne bot_le fun h => ?_
  have hmem : e ∈ Kid := mem_Kid.mpr lhom_e
  rw [← h, TwoSidedIdeal.mem_bot] at hmem
  exact e_ne_zero hmem

theorem T_one_sub_one_ne_zero : (T 1 - 1 : LaurentPolynomial ℚ) ≠ 0 := by
  intro h
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 (2 : ℚ) (by norm_num))) h
  rw [map_sub, LaurentPolynomial.eval₂_T, map_zero] at this
  norm_num at this

theorem Kid_lt_Mid : Kid < Mid := by
  refine lt_of_le_of_ne (fun z hz => ?_) fun h => ?_
  · rw [mem_Mid, mem_Kid.mp hz, map_zero]
  · have hmem : R_119.x - 1 ∈ Mid := by
      rw [mem_Mid, map_sub, lhom_x, map_one, ev1, map_sub, LaurentPolynomial.eval₂_T, map_one]
      norm_num
    rw [← h, mem_Kid, map_sub, lhom_x, map_one] at hmem
    exact T_one_sub_one_ne_zero hmem

/-- **`2 ≤ ringClassicalKrullDim R_119`**, from the chain `⊥ < ker φ < ker (ev₁ ∘ φ)`. -/
theorem two_le_ringClassicalKrullDim : 2 ≤ ringClassicalKrullDim R_119 := by
  let s : LTSeries {P : TwoSidedIdeal R_119 // IsPrimeIdeal P} :=
    { length := 2
      toFun := ![⟨⊥, isPrimeIdeal_bot⟩, ⟨Kid, isPrimeIdeal_Kid⟩, ⟨Mid, isPrimeIdeal_Mid⟩]
      step := by
        intro i
        fin_cases i
        · exact bot_lt_Kid
        · exact Kid_lt_Mid }
  have := Order.LTSeries.length_le_krullDim s
  simpa [ringClassicalKrullDim, s] using this

/-! ## `ker φ` is the socle `FM`

The telescoping identity `E i j = mon (i, j) - mon (i+1, j+1)` says that moving a normal-form
monomial down its diagonal changes it only by an element of `FM`.  So every `z` is congruent
modulo `FM` to `σ (φ z)`, where `σ` is the `ℚ`-linear section `t^d ↦ x^d` / `y^{-d}`.  In
particular `φ z = 0` forces `z ∈ FM`. -/

theorem smul_mem_FM {u : R_119} (hu : u ∈ FM) (a : ℚ) : a • u ∈ FM := by
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ hu

theorem lhom_mon (p : ℕ × ℕ) : lhom (mon p) = T ((p.2 : ℤ) - (p.1 : ℤ)) := by
  rw [mon, map_mul, map_pow, map_pow, lhom_x, lhom_y, T_pow, T_pow, ← T_add]
  congr 1
  ring

theorem monZ_nonneg {d : ℤ} (h : 0 ≤ d) : monZ d = mon (0, d.toNat) := by
  rw [monZ, ite_eq_left h, mon]
  simp

theorem monZ_neg {d : ℤ} (h : ¬ 0 ≤ d) : monZ d = mon ((-d).toNat, 0) := by
  rw [monZ, ite_eq_right h, mon]
  simp

/-- The telescoping identity behind everything: `E i j = yⁱxʲ - yⁱ⁺¹xʲ⁺¹`. -/
theorem E_eq_mon_sub (i j : ℕ) : E i j = mon (i, j) - mon (i + 1, j + 1) := by
  rw [E, e, mul_sub, mul_one, sub_mul, mon, mon, pow_succ, pow_succ']
  simp only [mul_assoc]

/-- Sliding a monomial along its diagonal only changes it by an element of `FM`. -/
theorem mon_shift_sub_mem_FM (a b : ℕ) : ∀ k : ℕ, mon (a + k, b + k) - mon (a, b) ∈ FM := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : mon (a + (k + 1), b + (k + 1)) - mon (a + k, b + k) = -E (a + k) (b + k) := by
        rw [E_eq_mon_sub]
        have h1 : a + k + 1 = a + (k + 1) := by omega
        have h2 : b + k + 1 = b + (k + 1) := by omega
        rw [h1, h2]
        abel
      have : mon (a + (k + 1), b + (k + 1)) - mon (a, b)
          = (mon (a + (k + 1), b + (k + 1)) - mon (a + k, b + k)) + (mon (a + k, b + k) - mon (a, b)) := by
        abel
      rw [this, hstep]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (E_mem_FM _ _)) ih

/-- Every normal-form monomial agrees, modulo `FM`, with the canonical monomial on its
diagonal. -/
theorem mon_sub_monZ_mem_FM (p : ℕ × ℕ) : mon p - monZ ((p.2 : ℤ) - (p.1 : ℤ)) ∈ FM := by
  obtain ⟨i, j⟩ := p
  by_cases h : (i : ℤ) ≤ (j : ℤ)
  · rw [monZ_nonneg (by omega)]
    have hj : ((j : ℤ) - (i : ℤ)).toNat = j - i := by omega
    rw [hj]
    have : (i, j) = (0 + i, (j - i) + i) := by
      simp only [Prod.mk.injEq]
      omega
    rw [this]
    exact mon_shift_sub_mem_FM 0 (j - i) i
  · rw [monZ_neg (by omega)]
    have hi : (-((j : ℤ) - (i : ℤ))).toNat = i - j := by omega
    rw [hi]
    have : (i, j) = ((i - j) + j, 0 + j) := by
      simp only [Prod.mk.injEq]
      omega
    rw [this]
    exact mon_shift_sub_mem_FM (i - j) 0 j

/-- The coefficient map of a Laurent polynomial, as a `ℚ`-linear map. -/
def coeffLin : LaurentPolynomial ℚ →ₗ[ℚ] (ℤ →₀ ℚ) where
  toFun := AddMonoidAlgebra.coeff
  map_add' := AddMonoidAlgebra.coeff_add
  map_smul' := AddMonoidAlgebra.coeff_smul

/-- The `ℚ`-linear section `σ : ℚ[t, t⁻¹] → R_119` of `φ`, `t^d ↦ x^d` (`d ≥ 0`) or `y^{-d}`. -/
noncomputable def sig : LaurentPolynomial ℚ →ₗ[ℚ] R_119 :=
  (Finsupp.linearCombination ℚ monZ).comp coeffLin

@[simp] theorem sig_T (d : ℤ) : sig (T d) = monZ d := by
  rw [sig, LinearMap.comp_apply]
  change Finsupp.linearCombination ℚ monZ (AddMonoidAlgebra.coeff (T d)) = monZ d
  rw [show AddMonoidAlgebra.coeff (T d : LaurentPolynomial ℚ) = Finsupp.single d 1 from rfl,
    Finsupp.linearCombination_single, one_smul]

/-- **Every element of `R_119` is congruent, modulo the socle, to the canonical monomial of its
image in `ℚ[t, t⁻¹]`.** -/
theorem sub_sig_lhom_mem_FM (z : R_119) : z - sig (lhom z) ∈ FM := by
  obtain ⟨c, rfl⟩ : ∃ c : W, z = Phi c := ⟨ev z, (Phi_ev z).symm⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      have : Phi (u + v) - sig (lhom (Phi (u + v)))
          = (Phi u - sig (lhom (Phi u))) + (Phi v - sig (lhom (Phi v))) := by
        rw [map_add, map_add, map_add]
        abel
      rw [this]
      exact Submodule.add_mem _ hu hv
  | single p a =>
      rw [Phi_single, map_smul, map_smul, lhom_mon, sig_T, ← smul_sub]
      exact smul_mem_FM (mon_sub_monZ_mem_FM p) a

/-- **`ker φ ≤ FM`** — together with `FM_le_of_ne_bot` this says `ker φ` is the socle. -/
theorem mem_FM_of_lhom_eq_zero {z : R_119} (hz : lhom z = 0) : z ∈ FM := by
  have h := sub_sig_lhom_mem_FM z
  rwa [hz, map_zero, sub_zero] at h

/-! ## Every nonzero two-sided ideal contains the socle -/

/-- If `ρ z` fixes `e₀` then `e z e = e`. -/
theorem e_mul_mul_e (z : R_119)
    (h : R_119.rep z (Finsupp.single 0 (1 : ℚ)) = Finsupp.single 0 (1 : ℚ)) :
    e * z * e = e := by
  refine rep_injective (Finsupp.lhom_ext fun n c => ?_)
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, rep_e_single]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl]
    have hz : R_119.rep z (Finsupp.single (0 : ℕ) c) = Finsupp.single 0 c := by
      have hc : (Finsupp.single (0 : ℕ) c : ℕ →₀ ℚ) = c • Finsupp.single 0 (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hc, map_smul, h]
    rw [hz, rep_e_single, ite_eq_left rfl]
  · rw [ite_eq_right hn, map_zero, map_zero]

/-- **Every nonzero two-sided ideal of `R_119` contains `e = 1 - yx`** (Jacobson: the socle is the
unique minimal nonzero two-sided ideal). -/
theorem e_mem_of_ne_bot {I : TwoSidedIdeal R_119} (hI : I ≠ ⊥) : e ∈ I := by
  have hex : ∃ a ∈ I, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hI (eq_bot_iff.mpr fun x hx => ?_)
    rw [TwoSidedIdeal.mem_bot]
    exact hcon x hx
  obtain ⟨a, haI, ha0⟩ := hex
  obtain ⟨n, c, hn⟩ := exists_ne_zero_rep_single ha0
  obtain ⟨b, hb⟩ := exists_rep_eq (R_119.rep a (Finsupp.single n c)) (Finsupp.single 0 (1 : ℚ)) hn
  obtain ⟨d, hd⟩ := exists_rep_eq (Finsupp.single (0 : ℕ) (1 : ℚ)) (Finsupp.single n c)
    (Finsupp.single_ne_zero.mpr one_ne_zero)
  have hfix : R_119.rep (b * a * d) (Finsupp.single 0 (1 : ℚ)) = Finsupp.single 0 (1 : ℚ) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hd, hb]
  have hmem : b * a * d ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ haI)
  have := e_mul_mul_e (b * a * d) hfix
  rw [← this]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hmem)

/-- Hence every nonzero two-sided ideal contains the whole socle `FM`. -/
theorem FM_le_of_ne_bot {I : TwoSidedIdeal R_119} (hI : I ≠ ⊥) : FM ≤ I.asIdeal := by
  rw [FM, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_asIdeal]
  change R_119.y ^ p.1 * e * R_119.x ^ p.2 ∈ I
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (e_mem_of_ne_bot hI))

/-- **`ker φ` is contained in every nonzero two-sided ideal.** -/
theorem Kid_le_of_ne_bot {I : TwoSidedIdeal R_119} (hI : I ≠ ⊥) : Kid ≤ I := by
  intro z hz
  have := FM_le_of_ne_bot hI (mem_FM_of_lhom_eq_zero (mem_Kid.mp hz))
  rwa [TwoSidedIdeal.mem_asIdeal] at this

/-! ## Pushing primes forward to `ℚ[t, t⁻¹]` -/

/-- The image ideal in `ℚ[t, t⁻¹]` of a two-sided ideal of `R_119`. -/
noncomputable def push (P : TwoSidedIdeal R_119) : Ideal (LaurentPolynomial ℚ) :=
  Ideal.map (lhom : R_119 →+* LaurentPolynomial ℚ) P.asIdeal

theorem comap_push {P : TwoSidedIdeal R_119} (h : Kid ≤ P) :
    Ideal.comap (lhom : R_119 →+* LaurentPolynomial ℚ) (push P) = P.asIdeal := by
  rw [push, Ideal.comap_map_of_surjective (lhom : R_119 →+* LaurentPolynomial ℚ)
    lhom_surjective, sup_eq_left]
  intro z hz
  rw [TwoSidedIdeal.mem_asIdeal]
  refine h ?_
  rw [mem_Kid]
  simpa using hz

theorem isPrime_push {P : TwoSidedIdeal R_119} (hP : IsPrimeIdeal P) (h : Kid ≤ P) :
    (push P).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : LaurentPolynomial ℚ) ∈ push P := htop ▸ Submodule.mem_top
    have : (1 : R_119) ∈ P.asIdeal := by
      rw [← comap_push h, Ideal.mem_comap, map_one]
      exact h1
    rw [TwoSidedIdeal.mem_asIdeal] at this
    exact hP.1 (TwoSidedIdeal.eq_top _ this)
  · intro u v huv
    obtain ⟨α, rfl⟩ := lhom_surjective u
    obtain ⟨β, rfl⟩ := lhom_surjective v
    have hsplit : ∀ r : R_119, α * r * β ∈ P := by
      intro r
      have : lhom (α * r * β) ∈ push P := by
        rw [map_mul, map_mul]
        have : (lhom α * lhom r) * lhom β = lhom r * (lhom α * lhom β) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _ huv
      have hmem : α * r * β ∈ P.asIdeal := by
        rw [← comap_push h, Ideal.mem_comap]
        exact this
      rwa [TwoSidedIdeal.mem_asIdeal] at hmem
    rcases hP.2 α β hsplit with hα | hα
    · exact Or.inl (Ideal.mem_map_of_mem _ ((TwoSidedIdeal.mem_asIdeal).mpr hα))
    · exact Or.inr (Ideal.mem_map_of_mem _ ((TwoSidedIdeal.mem_asIdeal).mpr hα))

theorem push_lt_push {P Q : TwoSidedIdeal R_119} (hP : Kid ≤ P) (hlt : P < Q) :
    push P < push Q := by
  refine lt_of_le_of_ne (Ideal.map_mono (TwoSidedIdeal.asIdeal.monotone hlt.le)) fun heq => ?_
  have hQ : Kid ≤ Q := hP.trans hlt.le
  have h1 := comap_push hP
  rw [heq, comap_push hQ] at h1
  refine hlt.ne (SetLike.ext fun z => ?_)
  rw [← TwoSidedIdeal.mem_asIdeal, ← TwoSidedIdeal.mem_asIdeal, h1]

/-! ## The upper bound -/

theorem ringKrullDim_laurent : ringKrullDim (LaurentPolynomial ℚ) = 1 := ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_175_krullDim_eq)

/-- **`ringClassicalKrullDim R_119 ≤ 2`.** -/
theorem ringClassicalKrullDim_le_two : ringClassicalKrullDim R_119 ≤ 2 := by
  rw [ringClassicalKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  by_contra hcon
  push Not at hcon
  have h3 : 3 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hle : (p.length : WithBot ℕ∞) ≤ (2 : WithBot ℕ∞) := by
      have h2' : p.length ≤ 2 := by omega
      exact_mod_cast h2'
    exact absurd hle (not_le.mpr hcon)
  have h01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.strictMono (by simp [Fin.lt_def])
  have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.strictMono (by simp [Fin.lt_def])
  have h23 : p ⟨2, by omega⟩ < p ⟨3, by omega⟩ := p.strictMono (by simp [Fin.lt_def])
  have hne : (p ⟨1, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val ≠ ⊥ := by
    intro hbot
    have : (p ⟨0, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val < ⊥ := hbot ▸ h01
    exact absurd this (not_lt_bot)
  have hK1 : Kid ≤ (p ⟨1, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val :=
    Kid_le_of_ne_bot hne
  have hK2 : Kid ≤ (p ⟨2, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val :=
    hK1.trans h12.le
  have hA : (push (p ⟨1, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val).IsPrime :=
    isPrime_push (p ⟨1, by omega⟩).property hK1
  have hB : (push (p ⟨2, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val).IsPrime :=
    isPrime_push (p ⟨2, by omega⟩).property hK2
  have hC : (push (p ⟨3, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val).IsPrime :=
    isPrime_push (p ⟨3, by omega⟩).property (hK2.trans h23.le)
  have hAB := push_lt_push hK1 h12
  have hBC := push_lt_push hK2 h23
  have h1 : (1 : ℕ∞) ≤ (push (p ⟨2, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val).height :=
    le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hAB)
  have h2 : (2 : ℕ∞) ≤ (push (p ⟨3, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val).height := by
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hBC
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ + 1 := by gcongr
      _ ≤ _ := hstep
  have h3' := Ideal.height_le_ringKrullDim_of_ne_top
    (I := push (p ⟨3, by omega⟩ : {P : TwoSidedIdeal R_119 // IsPrimeIdeal P}).val) hC.ne_top
  rw [ringKrullDim_laurent] at h3'
  have : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := le_trans (by exact_mod_cast h2) h3'
  norm_num at this

/-- **DART's `DIM_000001` for `RING_000119`**: `ringClassicalKrullDim R_119 = 2`. -/
theorem R_119_krullDim_eq' : ringClassicalKrullDim R_119 = 2 :=
  le_antisymm ringClassicalKrullDim_le_two two_le_ringClassicalKrullDim

end R_119Krull

end DartLean
