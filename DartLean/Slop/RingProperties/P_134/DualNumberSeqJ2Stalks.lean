module

public import DartLean.Slop.Rings.R_100204.Def
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.RingProperties.P_134.Def

@[expose] public section

/-! # The stalks of `R_100204` are J-2

`A = 𝔽₂·1 ⊕ ⨁_ℕ 𝔽₂[ε]` (`R_100204`, `DartLean/Slop/Rings/R_100204/Def.lean`) is not J-1, hence
not J-2.  Every stalk `A_𝔭` is **finite** (it is `𝔽₂[ε]` at a coordinate prime and `𝔽₂` at a prime
containing the eventually-zero sequences), so it is a finite `𝔽₂`-algebra, hence J-2
(`isJ2_of_finiteType_field`, Stacks 07QU).

* `x²` is idempotent for every `x ∈ A`, so every `s ∉ 𝔭` has `s² ↦ 1` in `A_𝔭`; hence `A → A_𝔭`
  is surjective (`a/s = a s`).
* If some coordinate indicator `eₙ ∉ 𝔭`, then `eₙ ↦ 1` and `x ↦ x eₙ = single n (xₙ)`, so the
  stalk is the image of `𝔽₂[ε]`.
* Otherwise every indicator of `[0, N)` lies in `𝔭`, so every tail indicator `1_{[N,∞)} ↦ 1`,
  and every eventually-constant `x` maps to `0` or `1`. -/

universe u

namespace DartLean

namespace DualSeq

open TrivSqZeroExt

/-- The sequence supported at coordinate `n` with value `d`. -/
def single (n : ℕ) (d : D) : R_100204.{u} :=
  ⟨(Pi.single (ULift.up n) d : ι.{u} → D), ⟨n + 1, 0, fun m hm => by
    have : m ≠ ULift.up n := fun h => by subst h; simp at hm
    simp [this]⟩⟩

theorem mul_single_one (x : R_100204.{u}) (n : ℕ) :
    x * single n 1 = single n (x.val (ULift.up n)) := by
  apply Subtype.ext; funext m
  change x.val m * (Pi.single (ULift.up n) (1 : D) : ι.{u} → D) m =
    (Pi.single (ULift.up n) (x.val (ULift.up n)) : ι.{u} → D) m
  by_cases hm : m = ULift.up n
  · subst hm; simp
  · simp [hm]

theorem single_one_idem (n : ℕ) : single.{u} n 1 * single n 1 = single n 1 := by
  rw [mul_single_one]; congr 1; simp [single]

theorem one_sub_tail_succ (N : ℕ) :
    1 - tail.{u} (N + 1) = (1 - tail N) + single N 1 := by
  apply Subtype.ext; funext m
  change (1 : ι.{u} → D) m - (if N + 1 ≤ m.down then 1 else 0) =
    ((1 : ι.{u} → D) m - (if N ≤ m.down then 1 else 0)) +
      (Pi.single (ULift.up N) (1 : D) : ι.{u} → D) m
  by_cases hm : m = ULift.up N
  · subst hm; simp
  · have : m.down ≠ N := fun h => hm (by rw [← h])
    by_cases h1 : N + 1 ≤ m.down
    · simp [hm, h1, show N ≤ m.down by omega]
    · simp [hm, h1, show ¬ N ≤ m.down by omega]

variable (p : Ideal R_100204.{u}) [p.IsPrime]

local notation "S" => Localization.AtPrime p

theorem algebraMap_mul_self_eq_one {x : R_100204.{u}} (hx : x ∉ p) :
    algebraMap R_100204.{u} S (x * x) = 1 := by
  have hu : IsUnit (algebraMap R_100204.{u} S (x * x)) :=
    IsLocalization.map_units S (⟨x * x, p.primeCompl.mul_mem hx hx⟩ : p.primeCompl)
  have h := congrArg (algebraMap R_100204.{u} S) (R_sq_idem x)
  rw [map_mul] at h
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at h ⊢
  simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Sˣ) : S)) h

theorem algebraMap_surjective : Function.Surjective (algebraMap R_100204.{u} S) := by
  intro y
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
  refine ⟨a * s, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc,
    map_mul, algebraMap_mul_self_eq_one p s.property, mul_one]

theorem algebraMap_eq_one_of_idem {e : R_100204.{u}} (he : e * e = e) (hep : e ∉ p) :
    algebraMap R_100204.{u} S e = 1 := by
  rw [← algebraMap_mul_self_eq_one p hep, he]

/-- **Every stalk of `A` is finite.** -/
theorem finite_stalk : Finite S := by
  by_cases h : ∃ n, single.{u} n 1 ∉ p
  · obtain ⟨n, hn⟩ := h
    have : Finite D := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
    refine Finite.of_surjective (fun d : D => algebraMap R_100204.{u} S (single n d)) fun y => ?_
    obtain ⟨x, rfl⟩ := algebraMap_surjective p y
    refine ⟨x.val (ULift.up n), ?_⟩
    simp only
    rw [← mul_single_one, map_mul, algebraMap_eq_one_of_idem p (single_one_idem n) hn, mul_one]
  · push Not at h
    have htail : ∀ N, tail.{u} N ∉ p := by
      intro N hN
      have h1 : ∀ N, 1 - tail.{u} N ∈ p := by
        intro N
        induction N with
        | zero =>
          have : 1 - tail.{u} 0 = 0 := by
            apply Subtype.ext; funext m
            change (1 : ι.{u} → D) m - (if 0 ≤ m.down then 1 else 0) = 0
            simp
          rw [this]; exact p.zero_mem
        | succ N ih => rw [one_sub_tail_succ]; exact p.add_mem ih (h N)
      exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr (by
        simpa using p.add_mem (h1 N) hN))
    have hidem : ∀ N, tail.{u} N * tail N = tail N := fun N => by
      apply Subtype.ext; funext m
      change (if N ≤ m.down then (1 : D) else 0) * (if N ≤ m.down then 1 else 0) =
        if N ≤ m.down then 1 else 0
      split_ifs <;> simp
    refine Finite.of_surjective (fun b : Bool => if b then (1 : S) else 0) fun y => ?_
    obtain ⟨x, rfl⟩ := algebraMap_surjective p y
    obtain ⟨N, c, hN⟩ := x.property
    have hx : algebraMap R_100204.{u} S x = algebraMap R_100204.{u} S (x * tail N) := by
      rw [map_mul, algebraMap_eq_one_of_idem p (hidem N) (htail N), mul_one]
    rcases zmod2_cases c with rfl | rfl
    · refine ⟨false, ?_⟩
      have : x * tail N = 0 := by
        apply Subtype.ext; funext m
        change x.val m * (if N ≤ m.down then (1 : D) else 0) = 0
        by_cases hm : N ≤ m.down
        · simp [hm, hN m hm]
        · simp [hm]
      simp [hx, this]
    · refine ⟨true, ?_⟩
      have : x * tail N = tail N := by
        apply Subtype.ext; funext m
        change x.val m * (if N ≤ m.down then (1 : D) else 0) = if N ≤ m.down then 1 else 0
        by_cases hm : N ≤ m.down
        · simp [hm, hN m hm]
        · simp [hm]
      simp [hx, this, algebraMap_eq_one_of_idem p (hidem N) (htail N)]

theorem two_eq_zero : (2 : R_100204.{u}) = 0 := by
  apply Subtype.ext; funext m
  change (2 : D) = 0
  ext
  · change (2 : ZMod 2) = 0; decide
  · rfl

/-- **Every stalk of `A` is J-2**: it is a finite `𝔽₂`-algebra. -/
theorem isJ2_stalk : IsJ2 S := by
  have := finite_stalk p
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP S 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by
    have h2 := congrArg (algebraMap R_100204.{u} S) two_eq_zero
    rw [map_ofNat, map_zero] at h2
    exact_mod_cast h2)
  let f : ULift.{u} (ZMod 2) →+* S := (ZMod.castHom (dvd_refl 2) S).comp ULift.ringEquiv.toRingHom
  let : Algebra (ULift.{u} (ZMod 2)) S := f.toAlgebra
  exact isJ2_of_finiteType_field S (Module.Finite.finiteType (R := ULift.{u} (ZMod 2)) S)

end DualSeq

end DartLean
