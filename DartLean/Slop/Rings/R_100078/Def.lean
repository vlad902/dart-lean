module

public import DartLean.Slop.Rings.R_187.P_26
public import DartLean.Slop.Products.EventuallyConstSubring
public import DartLean.Slop.RingProperties.P_146.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

/-! # `R_100078`: a commutative potent ring whose `2 × 2` matrix ring is not potent

The witness for `not_MP_2_P_146` (`P_146/MetaRefutations.lean`): with `S = R_186` (Diesl–Dittmer–
Nielsen's ring, `J(S) = ker (S ↠ ℚ[a,b,c]/(a² - a + bc))`, a prime ideal), let
`D = S_{J(S)}` (local) and `W = R_100078 = R(D, S) ⊆ ∏_ℕ D`, the sequences that are eventually
equal to (the image of) an element of `S`.

* `J(W)` is exactly the set of sequences with every coordinate in `𝔪_D` (`mem_jacobson_W_iff`),
  because `ψ⁻¹(𝔪_D) = J(S)` and elements of `1 + J(S)` are units of `S`.
* `W` is `I₀` (`P_48_R_100078`): an element outside `J(W)` has a unit coordinate `xᵢ`, and then
  `εᵢ = (εᵢ xᵢ⁻¹) x` is a nonzero idempotent of the ideal.
* `W` is lift/rad (`liftRad_W`): if `x² - x ∈ J(W)` then each `xᵢ` is `≡ 0` or `≡ 1` modulo
  `𝔪_D`, and the `0/1` pattern `e` lies in `W` (it is eventually constant with value `0` or `1`).
* `M₂(W)` is not lift/rad (`not_liftRad_M2W`): DDN's matrix `X`, viewed as a constant sequence,
  is idempotent modulo `J(M₂(W)) = M₂(J(W))`; an idempotent lift `E`, evaluated at a coordinate
  past which all four entries are constant, would give an idempotent of `M₂(S)` lifting `X̄`,
  which does not exist (`not_exists_idem_lift`, the argument of `not_P_26_R_187`). -/

open MvPolynomial

namespace DartLean

namespace R_100078

instance : IsDomain R_186.Core.A := Ideal.Quotient.isDomain R_186.Core.I

/-- `J(S) = ker (S ↠ A)`, a prime ideal. -/
noncomputable abbrev P : Ideal R_186 := RingHom.ker R_186.Core.toA

instance : P.IsPrime := RingHom.ker_isPrime _

theorem jacobson_eq : Ring.jacobson R_186 = P := DartLean.R_186_jacobson_eq

/-- `D = S_{J(S)}`. -/
abbrev D : Type := Localization.AtPrime P

/-- `ψ : S → D`. -/
noncomputable abbrev ψ : R_186 →+* D := algebraMap R_186 D

theorem comap_ψ : (IsLocalRing.maximalIdeal D).comap ψ = P :=
  Localization.AtPrime.under_maximalIdeal

theorem ψ_mem_iff {s : R_186} : ψ s ∈ IsLocalRing.maximalIdeal D ↔ s ∈ Ring.jacobson R_186 := by
  rw [jacobson_eq]; exact SetLike.ext_iff.mp comap_ψ s

theorem ψ_injective : Function.Injective ψ :=
  IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors P)

/-- The image of `S` in `D`. -/
noncomputable abbrev T : Subring D := ψ.range

end R_100078

/-- `R_100078 = R(D, S)`: the sequences in `∏_ℕ D` that are eventually equal to (the image of) an
element of `S = R_186`, where `D = S_{J(S)}`. -/
abbrev R_100078 : Type := EvConst R_100078.T

namespace R_100078

/-- The sequence supported at `i` with value `d`. -/
noncomputable def sing (i : ℕ) (d : D) : R_100078 :=
  ⟨(Pi.single i d : ℕ → D), evZero_subset_EvConst ⟨i + 1, fun j hj => by
    exact Pi.single_eq_of_ne (M := fun _ : ℕ => D) (show j ≠ i by omega) d⟩⟩

theorem sing_apply (i j : ℕ) (d : D) : (sing i d : ℕ → D) j = (Pi.single i d : ℕ → D) j := rfl

theorem isUnit_of_one_add_mem {s : R_186} (hs : s - 1 ∈ Ring.jacobson R_186) : IsUnit s := by
  rw [Ring.mem_jacobson_iff] at hs
  simpa using hs 1

/-- **`J(R_100078)` is the set of sequences with every coordinate in `𝔪_D`.** -/
theorem mem_jacobson_W_iff (y : R_100078) :
    y ∈ Ring.jacobson R_100078 ↔ ∀ i, (y : ℕ → D) i ∈ IsLocalRing.maximalIdeal D := by
  rw [Ring.mem_jacobson_iff]
  constructor
  · intro h i
    by_contra hi
    have hu : IsUnit ((y : ℕ → D) i) := by
      by_contra hnu; exact hi ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h2 := (h (sing i (-v))).map (EvConst.eval T i)
    have : EvConst.eval T i (y * sing i (-v) + 1) = 0 := by
      change (y : ℕ → D) i * (Pi.single i (-v) : ℕ → D) i + 1 = 0
      rw [Pi.single_eq_same, mul_neg, hv, neg_add_cancel]
    rw [this] at h2
    exact not_isUnit_zero h2
  · intro h r
    set u : R_100078 := y * r + 1 with hu
    have hcoord : ∀ i, IsUnit ((u : ℕ → D) i) := fun i => by
      have : (u : ℕ → D) i = (y : ℕ → D) i * (r : ℕ → D) i + 1 := rfl
      rw [this]
      by_contra hnu
      have hm := (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hy : (y : ℕ → D) i * (r : ℕ → D) i ∈ IsLocalRing.maximalIdeal D :=
        Ideal.mul_mem_right _ _ (h i)
      exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.sub_mem _ hm hy))
    obtain ⟨b, ⟨s, rfl⟩, N, hN⟩ := mem_EvConst.mp u.property
    have hs : IsUnit s := by
      refine isUnit_of_one_add_mem (ψ_mem_iff.mp ?_)
      have e : ψ (s - 1) = (y : ℕ → D) N * (r : ℕ → D) N := by
        rw [map_sub, map_one, ← hN N le_rfl]
        change (y : ℕ → D) N * (r : ℕ → D) N + 1 - 1 = _
        ring
      rw [e]; exact Ideal.mul_mem_right _ _ (h N)
    refine isUnit_iff_exists_inv.mpr ⟨⟨fun i => ((hcoord i).unit⁻¹ : Dˣ), ?_⟩, ?_⟩
    · refine mem_EvConst.mpr ⟨ψ ((hs.unit⁻¹ : R_186ˣ) : R_186), ⟨_, rfl⟩, N, fun i hi => ?_⟩
      have hi' : (u : ℕ → D) i = ψ s := hN i hi
      have h1 : ((hcoord i).unit : D) * ψ ((hs.unit⁻¹ : R_186ˣ) : R_186) = 1 := by
        rw [IsUnit.unit_spec, hi', ← map_mul, IsUnit.mul_val_inv, map_one]
      exact (Units.inv_eq_of_mul_eq_one_right h1)
    · apply Subtype.ext; funext i
      change (u : ℕ → D) i * ((hcoord i).unit⁻¹ : Dˣ) = 1
      exact (hcoord i).mul_val_inv

end R_100078

open R_100078 in
/-- **`R_100078` is `I₀`.** -/
theorem P_48_R_100078 : P_48 R_100078 := by
  intro I hI
  obtain ⟨x, hxI, hxJ⟩ := Set.not_subset.mp hI
  rw [SetLike.mem_coe, mem_jacobson_W_iff] at hxJ
  push Not at hxJ
  obtain ⟨i, hi⟩ := hxJ
  have hu : IsUnit ((x : ℕ → D) i) := by
    by_contra hnu; exact hi ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨sing i 1, ?_, ?_, ?_⟩
  · have : sing i 1 = sing i v * x := by
      apply Subtype.ext; funext j
      change (Pi.single i (1 : D) : ℕ → D) j = (Pi.single i v : ℕ → D) j * (x : ℕ → D) j
      by_cases hj : j = i
      · subst hj; simp [hv]
      · simp [hj]
    rw [this]; exact I.mul_mem_left _ hxI
  · apply Subtype.ext; funext j
    change (Pi.single i (1 : D) : ℕ → D) j * (Pi.single i (1 : D) : ℕ → D) j =
      (Pi.single i (1 : D) : ℕ → D) j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · intro h
    have := congrArg (fun w : R_100078 => (w : ℕ → D) i) h
    simp [sing_apply] at this

namespace R_100078

/-- **`R_100078` is lift/rad.** -/
theorem liftRad_W : P146.LiftRad R_100078 := by
  classical
  rw [P146.liftRad_iff]
  intro x hx
  rw [mem_jacobson_W_iff] at hx
  have hdich : ∀ i, (x : ℕ → D) i ∈ IsLocalRing.maximalIdeal D ∨
      (x : ℕ → D) i - 1 ∈ IsLocalRing.maximalIdeal D := fun i => by
    have h := hx i
    have : ((x * x - x : R_100078) : ℕ → D) i = (x : ℕ → D) i * ((x : ℕ → D) i - 1) := by
      change (x : ℕ → D) i * (x : ℕ → D) i - (x : ℕ → D) i = _; ring
    rw [this] at h
    exact (IsLocalRing.maximalIdeal.isMaximal D).isPrime.mem_or_mem h
  let f : ℕ → D := fun i => if (x : ℕ → D) i ∈ IsLocalRing.maximalIdeal D then 0 else 1
  have hf : f ∈ EvConst T := by
    obtain ⟨b, hb, N, hN⟩ := mem_EvConst.mp x.property
    refine mem_EvConst.mpr ⟨if b ∈ IsLocalRing.maximalIdeal D then 0 else 1, ?_, N,
      fun i hi => by simp only [f, hN i hi]⟩
    split_ifs
    · exact T.zero_mem
    · exact T.one_mem
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · apply Subtype.ext; funext i
    change f i * f i = f i
    simp only [f]; split_ifs <;> simp
  · rw [mem_jacobson_W_iff]
    intro i
    change f i - (x : ℕ → D) i ∈ _
    simp only [f]
    split_ifs with h
    · simpa using (IsLocalRing.maximalIdeal D).neg_mem h
    · have := (hdich i).resolve_left h
      rw [← neg_sub]; exact (IsLocalRing.maximalIdeal D).neg_mem this

end R_100078

/-- **`R_100078` is potent.** -/
theorem P_146_R_100078 : P_146 R_100078 := ⟨P_48_R_100078, R_100078.liftRad_W⟩

namespace R_100078

/-! ### `M₂(R_100078)` is not lift/rad -/

/-- The constant sequences `κ : S → R_100078`. -/
noncomputable def κ : R_186 →+* R_100078 :=
  ((Pi.constRingHom ℕ D).comp ψ).codRestrict (EvConst T)
    fun s => constSeq_mem_EvConst ⟨s, rfl⟩

theorem κ_apply (s : R_186) (i : ℕ) : (κ s : ℕ → D) i = ψ s := rfl

theorem κ_mem_jacobson {s : R_186} (hs : s ∈ Ring.jacobson R_186) : κ s ∈ Ring.jacobson R_100078 :=
  (mem_jacobson_W_iff _).mpr fun _ => ψ_mem_iff.mpr hs

/-- The argument of `not_P_26_R_187`: DDN's `X̄` has no idempotent lift to `M₂(S)`. -/
theorem not_exists_idem_lift (E : Matrix (Fin 2) (Fin 2) R_186) (hEidem : IsIdempotentElem E)
    (hΘ : R_187.Core.Θ E = R_187.Core.Xbar) : False := by
  have h00 : R_187.Core.toAq (E 0 0) = R_187.Core.α := by
    have h := congrFun (congrFun hΘ 0) 0
    simpa [R_187.Core.Θ_apply, R_187.Core.Xbar] using h
  have h01 : R_187.Core.toAq (E 0 1) = R_187.Core.ι (X 0) := by
    have h := congrFun (congrFun hΘ 0) 1
    simpa [R_187.Core.Θ_apply, R_187.Core.Xbar] using h
  have h10 : R_187.Core.toAq (E 1 0) = R_187.Core.ι (X 1) := by
    have h := congrFun (congrFun hΘ 1) 0
    simpa [R_187.Core.Θ_apply, R_187.Core.Xbar] using h
  have hmul : E 0 0 * E 0 0 + E 0 1 * E 1 0 = E 0 0 := by
    have h : (E * E) 0 0 = E 0 0 := congrFun (congrFun hEidem 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have hvw : E 0 1 * E 1 0 = E 0 0 * (1 - E 0 0) := by linear_combination hmul
  have hu0 : E 0 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h00
    exact R_187.Core.alpha_ne_zero h00.symm
  have hunit : ¬ IsUnit (E 0 0) := fun h =>
    R_187.Core.not_isUnit_alpha (h00 ▸ h.map R_187.Core.toAq)
  obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hu0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  have hpvw : p ∣ E 0 1 * E 1 0 := hvw ▸ hpdvd.mul_right _
  have hpa : R_187.Core.toAq p ∣ R_187.Core.α := h00 ▸ map_dvd R_187.Core.toAq hpdvd
  rcases hp.2.2 _ _ hpvw with hv | hw
  · exact hpirr.not_isUnit (R_187.Core.isUnit_of_isUnit_toAq
      (R_187.Core.isUnit_of_dvd_alpha_of_dvd_X 0 hpa (h01 ▸ map_dvd R_187.Core.toAq hv)))
  · exact hpirr.not_isUnit (R_187.Core.isUnit_of_isUnit_toAq
      (R_187.Core.isUnit_of_dvd_alpha_of_dvd_X 1 hpa (h10 ▸ map_dvd R_187.Core.toAq hw)))

theorem mem_jacobson_matrix_iff {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R]
    (M : Matrix n n R) : M ∈ Ring.jacobson (Matrix n n R) ↔ ∀ i j, M i j ∈ Ring.jacobson R := by
  rw [ring_jacobson_matrix, Ideal.mem_matrix]

/-- **`M₂(R_100078)` is not lift/rad.** -/
theorem not_liftRad_M2W : ¬ P146.LiftRad (Matrix (Fin 2) (Fin 2) R_100078) := by
  rw [P146.liftRad_iff]
  intro h
  obtain ⟨F, hF⟩ := R_187.Core.Θ_surjective R_187.Core.Xbar
  have hFJ : ∀ i j, (F * F - F) i j ∈ Ring.jacobson R_186 := by
    have h0 : R_187.Core.Θ (F * F - F) = 0 := by
      rw [map_sub, map_mul, hF]; exact sub_eq_zero.mpr R_187.Core.Xbar_idem
    have := (R_187.Core.Θ_eq_zero_iff _).mp h0
    exact (mem_jacobson_matrix_iff (R := R_186) _).mp this
  set x : Matrix (Fin 2) (Fin 2) R_100078 := κ.mapMatrix F with hx
  have hxJ : x * x - x ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) R_100078) := by
    rw [mem_jacobson_matrix_iff]
    intro i j
    have : (x * x - x) i j = κ ((F * F - F) i j) := by
      rw [hx, ← map_mul, ← map_sub]; rfl
    rw [this]; exact κ_mem_jacobson (hFJ i j)
  obtain ⟨E, hEidem, hEx⟩ := h x hxJ
  rw [mem_jacobson_matrix_iff] at hEx
  -- all four entries of `E` are eventually constant
  have hev : ∀ i j, ∃ s : R_186, ∃ N, ∀ n ≥ N, ((E i j : R_100078) : ℕ → D) n = ψ s := fun i j => by
    obtain ⟨b, ⟨s, rfl⟩, N, hN⟩ := mem_EvConst.mp (E i j).property
    exact ⟨s, N, hN⟩
  choose s Nf hsN using hev
  set N := Nf 0 0 + Nf 0 1 + Nf 1 0 + Nf 1 1 with hN
  have hle : ∀ i j, Nf i j ≤ N := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hN] <;> omega
  set E' : Matrix (Fin 2) (Fin 2) R_186 := Matrix.of s with hE'
  have hψE : ψ.mapMatrix E' = (EvConst.eval T N).mapMatrix E := by
    ext i j
    change ψ (s i j) = ((E i j : R_100078) : ℕ → D) N
    rw [hsN i j N (hle i j)]
  have hE'idem : IsIdempotentElem E' := by
    have hinj : Function.Injective (ψ.mapMatrix : Matrix (Fin 2) (Fin 2) R_186 →+* _) :=
      fun A B hAB => by ext i j; exact ψ_injective (congrFun (congrFun hAB i) j)
    apply hinj
    rw [map_mul, hψE, ← map_mul, hEidem]
  refine not_exists_idem_lift E' hE'idem ?_
  rw [← hF, ← sub_eq_zero, ← map_sub, R_187.Core.Θ_eq_zero_iff]
  refine (mem_jacobson_matrix_iff (R := R_186) _).mpr fun i j => ?_
  rw [← ψ_mem_iff]
  have h1 := (mem_jacobson_W_iff _).mp (hEx i j) N
  have e : ψ ((E' - F) i j) = (((E - x) i j : R_100078) : ℕ → D) N := by
    change ψ (s i j - F i j) = ((E i j : R_100078) : ℕ → D) N - (κ (F i j) : ℕ → D) N
    rw [map_sub, hsN i j N (hle i j), κ_apply]
  rw [e]; exact h1

end R_100078

end DartLean
