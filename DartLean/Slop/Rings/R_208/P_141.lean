module

public import DartLean.Slop.Rings.R_208.Components
public import DartLean.Slop.Excellence.UltraJ1Transfer
public import DartLean.Slop.Products.PiIntegerRegularLocus

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000208` is not J-1 (`PROP_000141`, **lacks**)

Killing every `yᵢ` gives `R ↠ ∏ₙ ℚ[x]`, hence `ψ : R ↠ V = ∏_𝒰 ℚ[x]` (non-principal `𝒰` on `ℕ`).
Use the prime `π = x - 1` of `ℚ[x]` in `PiPrimeOrderJ1` (heights `hₙ = n`): `Reg(∏ ℚ[x])` is not
open near the nil-germ, and the obstruction transfers along `ψ`
(`UltraJ1.not_isOpen_regularLocus_of_surjective_ultra`) because the kernel of `ψ` dies at every
relevant prime: an `a ∈ ker ψ` has `aₙ ∈ (y)` for `n ∈ Z ∈ 𝒰`, so it is killed by
`s = (x·[n ∈ Z])ₙ`, and `ψ s = [x·1_Z]` avoids every prime `P ⊇ nilGerm` not containing `(x)ₙ`
— which the primes `Q_g` of `PiPrimeOrderJ1` never contain (`ord_{x-1}(x) = 0`).

(The write-up uses the maximal ideals `(y, x - cₙ)` directly; this is the same mechanism with
`cₙ = 1`.) -/

namespace R_208.J1

open UPi PiPrimeOrderJ1

abbrev A (_ : ℕ) := Polynomial ℚ

/-- `R → ∏ ℚ[x]`. -/
noncomputable def ψ0 : R_208 →+* ∀ n, A n :=
  RingHom.pi fun n => (R_208.phiB (n + 1)).comp
    (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) n)

theorem ψ0_apply (a : R_208) (n : ℕ) : ψ0 a n = R_208.phiB (n + 1) (a n) := rfl

theorem ψ0_surjective : Function.Surjective ψ0 := by
  intro b
  refine ⟨fun n => Ideal.Quotient.mk (I_208 (n + 1)) (MvPolynomial.C (b n)), funext fun n => ?_⟩
  rw [ψ0_apply]
  change R_208.phiB (n + 1) (Ideal.Quotient.mk _ (MvPolynomial.C (b n))) = b n
  rw [R_208.phiB_mk, MvPolynomial.constantCoeff_C]

noncomputable def ψ : R_208 →+* (∀ n, A n) ⧸ nilGerm (R := A) DartLean.PiIntJ1.Uf := (UltraJ1.mkN DartLean.PiIntJ1.Uf).comp ψ0

theorem ψ_surjective : Function.Surjective ψ :=
  Ideal.Quotient.mk_surjective.comp ψ0_surjective

/-- `π = x - 1`. -/
noncomputable def π : ∀ n, A n := fun _ => X - C 1

theorem π_prime (n : ℕ) : Prime (π n) := Polynomial.prime_X_sub_C 1

theorem π_fin (n : ℕ) (a : A n) (ha : a ≠ 0) : FiniteMultiplicity (π n) a :=
  FiniteMultiplicity.of_prime_left (π_prime n) ha

theorem tail (k : ℕ) : {n : ℕ | k ≤ id n} ∈ DartLean.PiIntJ1.Uf :=
  Filter.mem_hyperfilter_of_finite_compl (by
    have : ({n : ℕ | k ≤ id n}ᶜ) = Set.Iio k := by ext n; simp
    rw [this]; exact Set.finite_Iio k)

/-- `w = (x)ₙ`. -/
noncomputable def w : ∀ n, A n := fun _ => X

theorem w_notMem_Q (g : ∀ n, A n) : w ∉ Q π DartLean.PiIntJ1.Uf g := by
  intro hw
  have h1 := hw 1
  have hord : ∀ n, ord π n (w n) = 0 := fun n => by
    rw [ord, emultiplicity_eq_zero]
    intro hdvd
    have := Polynomial.eval_dvd (x := 1) hdvd
    simp [π, w] at this
  have : {i | ((1 * e π g i : ℕ) : ℕ∞) ≤ ord π i (w i)} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hord, not_le, e]
    exact_mod_cast Nat.succ_pos _
  rw [this] at h1
  exact Filter.empty_notMem _ h1

theorem ker_dies (P : Ideal (∀ n, A n)) (hP : P.IsPrime) (hle : nilGerm (R := A) DartLean.PiIntJ1.Uf ≤ P)
    (hwP : w ∉ P) (a : R_208) (ha : ψ a = 0) :
    ∃ (s : R_208) (t : ∀ n, A n), ψ s = UltraJ1.mkN DartLean.PiIntJ1.Uf t ∧ t ∉ P ∧ s * a = 0 := by
  classical
  have ha' : ψ0 a ∈ nilGerm (R := A) DartLean.PiIntJ1.Uf := (Ideal.Quotient.eq_zero_iff_mem).mp ha
  rw [mem_nilGerm] at ha'
  set Z : Set ℕ := {n | ψ0 a n = 0}
  let s : R_208 := fun n => if n ∈ Z then R_208.xx (n + 1) else 0
  refine ⟨s, w * ind A Z, ?_, fun hmem => ?_, ?_⟩
  · change UltraJ1.mkN DartLean.PiIntJ1.Uf (ψ0 s) = _
    congr 1
    funext n
    rw [ψ0_apply]
    by_cases hn : n ∈ Z
    · simp [s, hn, w, ind]
    · simp [s, hn, w, ind]
  · rcases hP.mem_or_mem hmem with h | h
    · exact hwP h
    · exact ind_notMem_of_nilGerm_le hP hle ha' h
  · funext n
    change s n * a n = 0
    by_cases hn : n ∈ Z
    · simp only [s, hn, ite_true]
      refine R_208.eq_zero_of_phi ?_ ?_
      · rw [map_mul, R_208.phiA_xx, zero_mul]
      · have : R_208.phiB (n + 1) (a n) = 0 := hn
        rw [map_mul, this, mul_zero]
    · simp [s, hn]

end R_208.J1

open R_208.J1 in
/-- **`RING_000208` is not J-1**: its regular locus is not open. -/
@[dart_ring_property]
theorem not_P_141_R_208 : ¬ P_141 R_208 := by
  rintro ⟨_, hopen⟩
  exact UltraJ1.not_isOpen_regularLocus_of_surjective_ultra (A := A) π DartLean.PiIntJ1.Uf π_prime π_fin
    (h := id) tail ψ ψ_surjective w w_notMem_Q
    (fun P hP hle hwP a ha => ker_dies P hP hle hwP a ha) hopen

end DartLean
