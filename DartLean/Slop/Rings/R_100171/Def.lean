module

public import Mathlib.Algebra.Field.ULift
public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import TauCeti.RingTheory.PowerSeries.Adic.Complete
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import TauCeti.RingTheory.AdicCompletion.Nilpotent

@[expose] public section

/-! # A complete local ring with a non-closed ideal

`PROP_000143` ("complete local", `IsLocalRing R ∧ IsAdicComplete 𝔪 R`, no Noetherian hypothesis)
is **not** inherited by quotient rings.

**Witness.**  `B := k ⋉ k^ℕ` (trivial square-zero extension of a field by an infinite-dimensional
vector space) is local with `𝔪_B² = 0`, hence complete; so `R := B⟦X⟧` is complete local
(`PowerSeries.isAdicComplete_maximalIdeal`, no Noetherian hypothesis needed).  Let `eᵢ ∈ R` be the
constant series at the `i`-th basis vector of `k^ℕ` and `I := (eᵢ - X eᵢ₊₁ : i ∈ ℕ)`.  Then
`e₀ = Xⁿ eₙ + (element of I)` for every `n`, so `e₀ ∈ ⋂ₙ (𝔪ⁿ + I)`; but `e₀ ∉ I`.  Hence `R ⧸ I`
is local but not `𝔪`-adically Hausdorff.

**Why `e₀ ∉ I`.**  Every `f ∈ I` has vanishing constant part `ρ f := (fst ∘ coeff) f = 0`, only
finitely many nonzero coordinate series `πᵢ f ∈ k⟦X⟧`, and weighted sum
`s_L f := Σ_{i<L} X^{L-i} πᵢ f = 0` for `L` past the support.  This is closed under addition and
under multiplication by `R` (since `πᵢ (r f) = ρ r · πᵢ f` when `ρ f = 0`), and holds for the
generators; `s_L e₀ = X^L ≠ 0`.  (This is `Σᵢ πᵢ f · X^{-i} = 0` in `k((X))`, i.e. the functional
"evaluate at `eᵢ ↦ X^{-i}`", cleared of denominators.) -/

namespace DartLean

namespace R_100171

open PowerSeries IsLocalRing

universe u

/-- The coefficient ring `k ⋉ k^ℕ`. -/
abbrev B (k : Type u) [Field k] : Type u := TrivSqZeroExt k (ℕ → k)

end R_100171

/-- The parameters of `R_100171`: the base field `K`. -/
structure R_100171.Param where
  K : Type u
  [field : Field K]

attribute [instance] R_100171.Param.field

instance R_100171.Param.nonempty : Nonempty R_100171.Param.{u} := ⟨⟨ULift.{u} ℚ⟩⟩

/-- **R_100171**: the complete local ring `(k ⋉ k^ℕ)⟦X⟧`. -/
abbrev R_100171 (prm : R_100171.Param.{u}) : Type u := PowerSeries (R_100171.B prm.K)

namespace R_100171

open PowerSeries IsLocalRing

universe u

variable {k : Type u} [Field k]

theorem maximalIdeal_B_sq : maximalIdeal (B k) ^ 2 = ⊥ := by
  have hfst : ∀ x ∈ maximalIdeal (B k), TrivSqZeroExt.fst x = 0 := by
    intro x hx
    by_contra h
    exact hx (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [hfst x hx]
  · simp [TrivSqZeroExt.snd_mul, hfst x hx, hfst y hy]

instance : IsAdicComplete (maximalIdeal (B k)) (B k) :=
  TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := 2) <| by
    rw [maximalIdeal_B_sq, Submodule.bot_smul]

end R_100171

/-- `(k ⋉ k^ℕ)⟦X⟧` is complete local. -/
theorem P_143_R_100171 (prm : R_100171.Param.{u}) : P_143 (R_100171 prm) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (R_100171 prm)) (R_100171 prm) :=
    inferInstance
  exact P_143_of_isAdicComplete _

namespace R_100171

open PowerSeries IsLocalRing

variable {prm : R_100171.Param.{u}}

/-- The constant part `ρ : R → k⟦X⟧`. -/
noncomputable def ρ : R_100171 prm →+* prm.K⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.fstHom prm.K prm.K (ℕ → prm.K)).toRingHom

/-- The `i`-th coordinate series `πᵢ : R → k⟦X⟧`. -/
noncomputable def π (i : ℕ) (f : R_100171 prm) : prm.K⟦X⟧ :=
  PowerSeries.mk fun n => (TrivSqZeroExt.snd (coeff n f)) i

theorem coeff_ρ (n : ℕ) (f : R_100171 prm) : coeff n (ρ f) = TrivSqZeroExt.fst (coeff n f) := by
  simp [ρ, coeff_map]

theorem π_add (i : ℕ) (f g : R_100171 prm) : π i (f + g) = π i f + π i g := by
  ext n; simp [π]

theorem π_zero (i : ℕ) : π i (0 : R_100171 prm) = 0 := by
  ext n; simp [π]

theorem π_mul (i : ℕ) (f g : R_100171 prm) : π i (f * g) = ρ f * π i g + π i f * ρ g := by
  ext n
  simp only [π, coeff_mk, coeff_mul, map_add, coeff_ρ, TrivSqZeroExt.snd_sum,
    TrivSqZeroExt.snd_mul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib]

/-- The constant series at the `i`-th basis vector. -/
noncomputable def e (i : ℕ) : R_100171 prm := C (TrivSqZeroExt.inr (Pi.single i 1))

theorem ρ_e (i : ℕ) : ρ (e (prm := prm) i) = 0 := by
  ext n; simp [e, coeff_ρ, coeff_C]; split_ifs <;> simp

theorem π_e (j i : ℕ) : π j (e (prm := prm) i) = C ((Pi.single i (1 : prm.K) : ℕ → prm.K) j) := by
  ext n; simp [e, π, coeff_C]; split_ifs <;> simp

theorem ρ_X : ρ (X : R_100171 prm) = X := by simp [ρ]

/-- The generators `eᵢ - X eᵢ₊₁`. -/
noncomputable def g (i : ℕ) : R_100171 prm := e i - X * e (i + 1)

/-- The ideal `I = (eᵢ - X eᵢ₊₁)`. -/
noncomputable def I : Ideal (R_100171 prm) := Ideal.span (Set.range (g (prm := prm)))

theorem π_g (j i : ℕ) :
    π j (g (prm := prm) i) = C ((Pi.single i (1 : prm.K) : ℕ → prm.K) j)
      - X * C ((Pi.single (i + 1) (1 : prm.K) : ℕ → prm.K) j) := by
  have hsub : ∀ a b : R_100171 prm, π j (a - b) = π j a - π j b := fun a b => by
    rw [eq_sub_iff_add_eq, ← π_add, sub_add_cancel]
  rw [g, hsub, π_mul, π_e, π_e, ρ_e, ρ_X, mul_zero, add_zero]

/-- The weighted sum `s_L f = Σ_{i<L} X^{L-i} πᵢ f`. -/
noncomputable def s (L : ℕ) (f : R_100171 prm) : prm.K⟦X⟧ :=
  ∑ i ∈ Finset.range L, X ^ (L - i) * π i f

theorem s_succ {L : ℕ} {f : R_100171 prm} (hL : π L f = 0) : s (L + 1) f = X * s L f := by
  rw [s, s, Finset.sum_range_succ, hL, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show L + 1 - i = L - i + 1 by omega, pow_succ]
  ring

/-- The invariant satisfied by every element of `I`. -/
def Good (f : R_100171 prm) : Prop :=
  ρ f = 0 ∧ ∃ L, (∀ i, L ≤ i → π i f = 0) ∧ s L f = 0

theorem Good.mono {f : R_100171 prm} {L : ℕ} (h0 : ∀ i, L ≤ i → π i f = 0) (hs : s L f = 0) :
    ∀ m, s (L + m) f = 0 := by
  intro m
  induction m with
  | zero => simpa using hs
  | succ m ih => rw [← add_assoc, s_succ (h0 _ (by omega)), ih, mul_zero]

theorem good_add {f f' : R_100171 prm} (hf : Good f) (hf' : Good f') : Good (f + f') := by
  obtain ⟨hρ, L, h0, hs⟩ := hf
  obtain ⟨hρ', L', h0', hs'⟩ := hf'
  refine ⟨by rw [map_add, hρ, hρ', add_zero], L + L', fun i hi => ?_, ?_⟩
  · rw [π_add, h0 i (by omega), h0' i (by omega), add_zero]
  · have h1 := Good.mono h0 hs L'
    have h2 := Good.mono h0' hs' L
    rw [add_comm L' L] at h2
    simp only [s, π_add, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]

theorem good_mul {r f : R_100171 prm} (hf : Good f) : Good (r * f) := by
  obtain ⟨hρ, L, h0, hs⟩ := hf
  have hπ : ∀ i, π i (r * f) = ρ r * π i f := fun i => by rw [π_mul, hρ, mul_zero, add_zero]
  refine ⟨by rw [map_mul, hρ, mul_zero], L, fun i hi => by rw [hπ, h0 i hi, mul_zero], ?_⟩
  simp only [s, hπ] at hs ⊢
  rw [show (∑ i ∈ Finset.range L, X ^ (L - i) * (ρ r * π i f))
      = ρ r * ∑ i ∈ Finset.range L, X ^ (L - i) * π i f by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hs, mul_zero]

theorem good_g (i : ℕ) : Good (g (prm := prm) i) := by
  refine ⟨by rw [g, map_sub, map_mul, ρ_e, ρ_e, mul_zero, sub_zero], i + 2, fun j hj => ?_, ?_⟩
  · rw [π_g, Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]
    simp
  · rw [s, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [π_g, π_g]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show i + 1 ≠ i by omega),
        Pi.single_eq_of_ne (show i ≠ i + 1 by omega), map_one, map_zero, mul_zero, sub_zero,
        mul_one, zero_sub, show i + 2 - i = 2 by omega, show i + 2 - (i + 1) = 1 by omega]
      ring
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [π_g, Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]
      simp

theorem good_of_mem {f : R_100171 prm} (hf : f ∈ I (prm := prm)) : Good f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact good_g i
  | zero => exact ⟨map_zero _, 0, fun i _ => π_zero i, by simp [s]⟩
  | add x y _ _ hx hy => exact good_add hx hy
  | smul r x _ hx => exact good_mul hx

theorem e_zero_not_mem : e (prm := prm) 0 ∉ I (prm := prm) := by
  intro h
  obtain ⟨_, L, h0, hs⟩ := good_of_mem h
  have h1 := Good.mono h0 hs 1
  rw [s, Finset.sum_eq_single 0] at h1
  · rw [π_e, Pi.single_eq_same, map_one, mul_one, Nat.sub_zero] at h1
    exact pow_ne_zero _ X_ne_zero h1
  · intro j _ hj
    rw [π_e, Pi.single_eq_of_ne hj, map_zero, mul_zero]
  · intro h; simp at h

theorem one_not_mem : (1 : R_100171 prm) ∉ I (prm := prm) := by
  intro h
  have := (good_of_mem h).1
  rw [map_one] at this
  exact one_ne_zero this

theorem e_zero_sub_mem (n : ℕ) : e (prm := prm) 0 - X ^ n * e n ∈ I (prm := prm) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg : g (prm := prm) n ∈ I (prm := prm) := Ideal.subset_span ⟨n, rfl⟩
    have := (I (prm := prm)).add_mem ih ((I (prm := prm)).mul_mem_left (X ^ n) hg)
    convert this using 1
    rw [g]; ring

/-- The quotient `(k ⋉ k^ℕ)⟦X⟧ ⧸ (eᵢ - X eᵢ₊₁)`. -/
abbrev Q (prm : R_100171.Param.{u}) : Type u := R_100171 prm ⧸ I (prm := prm)

noncomputable instance : CommRing (Q prm) := Ideal.Quotient.commRing _

instance : Nontrivial (Q prm) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h => one_not_mem (h ▸ Submodule.mem_top)

instance : IsLocalRing (Q prm) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- `(k ⋉ k^ℕ)⟦X⟧ ⧸ (eᵢ - X eᵢ₊₁)` is not `𝔪`-adically Hausdorff. -/
theorem not_isHausdorff_quotient :
    ¬ IsHausdorff (maximalIdeal (Q prm)) (Q prm) := by
  intro hH
  have hne : Ideal.Quotient.mk (I (prm := prm)) (e 0) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact e_zero_not_mem
  refine hne (hH.haus' _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one,
    ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
  have heq : Ideal.Quotient.mk (I (prm := prm)) (e 0) = Ideal.Quotient.mk _ (X ^ n * e n) :=
    Ideal.Quotient.eq.mpr (e_zero_sub_mem n)
  rw [heq]
  exact Ideal.mem_map_of_mem _
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow TauCeti.PowerSeries.X_mem_maximalIdeal n))

/-- The quotient is **not** complete local. -/
theorem not_P_143_quotient : ¬ P_143 (Q prm) := by
  intro hP
  obtain ⟨_, _, hcomplete⟩ := hP
  have : IsAdicComplete (maximalIdeal (Q prm)) (Q prm) := hcomplete
  exact not_isHausdorff_quotient (prm := prm) inferInstance

end R_100171

end DartLean
