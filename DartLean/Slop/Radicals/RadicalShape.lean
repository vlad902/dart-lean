module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingTheorems.T_147

@[expose] public section

namespace DartLean

/-! # Generic tools for the four "shape of the radical" properties

`PROP_000021` (nilpotent radical), `PROP_000022` (nil radical), `PROP_000033` (NI: the
nilpotents form an ideal) and `PROP_000034` (2-primal: every minimal prime is completely prime)
are all statements about a radical, and the same handful of arguments settles them for most
concrete rings.  This file collects those arguments once.

* `not_P_21_of_forall_pow_ne_bot` / `P_21_of_le_of_pow_eq_bot` — `J(R)` nilpotent or not.
* `not_P_22_of_mem_jacobson` — one non-nilpotent radical element kills `PROP_000022`.
* `P_33_of_isReduced_quotient` — if the nilpotents are exactly the kernel of a homomorphism onto
  a reduced ring, they form an ideal.  This is the reason *every* "triangular-shaped" ring in
  DART is NI, and it generalizes `Triangular.P_33_of_isReduced`.
* `not_P_33_of_add` / `not_P_34_of_add` — DART's uniform witness for the whole "not NI" column:
  two nilpotents with a non-nilpotent sum (`not_P_34_of_add` routes through `T_147`).
* `P_34_of_sqZero_comm` — **the square-zero/commutative criterion**: if `R` has a ring
  homomorphism onto a commutative ring whose kernel squares to zero, then *every* prime
  two-sided ideal of `R` is completely prime, so `R` is 2-primal.  This is the ring-level
  content of `Triangular.P_34` (`TriangularCommCorners.lean`) with the triangular shape removed;
  it applies verbatim to any `TrivSqZeroExt` over a commutative ring and to any
  `k⟨x,y⟩/(quadratic monomials)` whose relations make the commutators square-zero.
-/

namespace RadicalShape

variable {R : Type*} [Ring R]

/-! ### `PROP_000021` — nilpotent radical -/

/-- If some power of `J(R)` bounded by a nilpotent ideal vanishes, the radical is nilpotent. -/
theorem P_21_of_le_of_pow_eq_bot {I : Ideal R} (hle : Ring.jacobson R ≤ I) {n : ℕ}
    (hI : I ^ n = ⊥) : P_21 R := by
  have hmono : ∀ m : ℕ, Ring.jacobson R ^ m ≤ I ^ m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      exact Ideal.mul_le.2 fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hle hy)
  exact ⟨n, by rw [Submodule.zero_eq_bot, eq_bot_iff, ← hI]; exact hmono n⟩

/-- The radical is nilpotent as soon as any two of its elements multiply to zero. -/
theorem P_21_of_mul_eq_zero (h : ∀ x ∈ Ring.jacobson R, ∀ y ∈ Ring.jacobson R, x * y = 0) :
    P_21 R := by
  refine ⟨2, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff, Submodule.pow_succ, Submodule.pow_one]
  exact Ideal.mul_le.2 fun x hx y hy => by rw [h x hx y hy]; exact Ideal.zero_mem _

/-- The radical is nilpotent (of index `3`) as soon as any three of its elements have zero
product. -/
theorem P_21_of_mul_mul_eq_zero
    (h : ∀ x ∈ Ring.jacobson R, ∀ y ∈ Ring.jacobson R, ∀ z ∈ Ring.jacobson R, x * y * z = 0) :
    P_21 R := by
  refine ⟨3, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff, show (3 : ℕ) = 1 + 1 + 1 from rfl,
    Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
  refine Ideal.mul_le.2 fun a ha c hc => ?_
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun u v hu hv => ?_)
  · rw [h x hx y hy c hc]; exact Ideal.zero_mem _
  · rw [add_mul]; exact Ideal.add_mem _ hu hv

/-- **`PROP_000021` fails** when no power of the radical vanishes. -/
theorem not_P_21_of_forall_pow_ne_bot (h : ∀ n : ℕ, Ring.jacobson R ^ n ≠ ⊥) :
    ¬ P_21 R := by
  rintro ⟨n, hn⟩
  exact h n (by rwa [Submodule.zero_eq_bot] at hn)

/-! ### `PROP_000022` — nil radical -/

/-- **`PROP_000022` fails** as soon as one radical element is not nilpotent. -/
theorem not_P_22_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) (h : ¬ IsNilpotent x) :
    ¬ P_22 R := fun hP => h (hP x hx)

/-- An element of the Jacobson radical of a nontrivial ring is never a unit. -/
theorem not_isUnit_of_mem_jacobson [Nontrivial R] {x : R} (hx : x ∈ Ring.jacobson R) :
    ¬ IsUnit x := by
  intro hu
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have := hm
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m (Ring.jacobson_le_of_isMaximal m hx) hu)

/-- **`PROP_000022` for a ring in which every element is a unit or nilpotent** — the usual shape
of a local ring with nil maximal ideal. -/
theorem P_22_of_isUnit_or_isNilpotent [Nontrivial R]
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) : P_22 R := by
  intro x hx
  rcases h x with hu | hn
  · exact absurd hu (not_isUnit_of_mem_jacobson hx)
  · exact hn

/-- `PROP_000022` from a description of the radical as a set of nilpotent elements. -/
theorem P_22_of_isNilpotent (h : ∀ x : R, x ∈ Ring.jacobson R → IsNilpotent x) :
    P_22 R := h

/-! ### `PROP_000033` — NI rings -/

/-- An element whose square is a nonzero idempotent is not nilpotent. -/
theorem not_isNilpotent_of_sq_isIdempotentElem {u : R} (h : IsIdempotentElem (u * u))
    (hne : u * u ≠ 0) : ¬ IsNilpotent u := by
  rintro ⟨n, hn⟩
  refine hne (IsIdempotentElem.eq_zero_of_isNilpotent h ⟨n, ?_⟩)
  have hrw : (u * u) ^ n = (u ^ n) ^ 2 := by
    rw [← pow_two, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hrw, hn, pow_two, mul_zero]

/-- **DART's uniform witness for "not NI"**: two nilpotent elements whose sum is not
nilpotent. -/
theorem not_P_33_of_add {a b : R} (ha : IsNilpotent a) (hb : IsNilpotent b)
    (hab : ¬ IsNilpotent (a + b)) : ¬ P_33 R := fun h => hab (h.1 a b ha hb)

/-- The same witness refutes 2-primality, via `T_147` (`P_34 ⟹ P_33`). -/
theorem not_P_34_of_add {a b : R} (ha : IsNilpotent a) (hb : IsNilpotent b)
    (hab : ¬ IsNilpotent (a + b)) : ¬ P_34 R := fun h =>
  not_P_33_of_add ha hb hab (T_147 h)

/-- **The nilpotents form an ideal whenever they are the kernel of a map to a reduced ring.**
Given `f : R →+* S` with `S` reduced and every element of `ker f` nilpotent, we have
`IsNilpotent x ↔ f x = 0`, a condition manifestly closed under sums and under multiplication by
arbitrary elements on either side. -/
theorem P_33_of_isReduced_quotient {S : Type*} [Ring S] [IsReduced S] (f : R →+* S)
    (h : ∀ x : R, f x = 0 → IsNilpotent x) : P_33 R := by
  have key : ∀ x : R, IsNilpotent x ↔ f x = 0 :=
    fun x => ⟨fun hx => IsReduced.eq_zero _ (hx.map f), h x⟩
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
  · rw [key] at ha hb ⊢; rw [map_add, ha, hb, add_zero]
  · rw [key] at ha ⊢; rw [map_mul, ha, mul_zero]
  · rw [key] at ha ⊢; rw [map_mul, ha, zero_mul]

section MatrixTwo

variable (S : Type*) [Ring S]

/-- The matrix unit `E₀₁` of `M₂(S)`. -/
def m2e01 : Matrix (Fin 2) (Fin 2) S := Matrix.of ![![0, 1], ![0, 0]]

/-- The matrix unit `E₁₀` of `M₂(S)`. -/
def m2e10 : Matrix (Fin 2) (Fin 2) S := Matrix.of ![![0, 0], ![1, 0]]

theorem m2e01_sq : m2e01 S * m2e01 S = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2e01, Matrix.mul_apply, Fin.sum_univ_two]

theorem m2e10_sq : m2e10 S * m2e10 S = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2e10, Matrix.mul_apply, Fin.sum_univ_two]

theorem isNilpotent_m2e01 : IsNilpotent (m2e01 S) := ⟨2, by rw [pow_two]; exact m2e01_sq S⟩

theorem isNilpotent_m2e10 : IsNilpotent (m2e10 S) := ⟨2, by rw [pow_two]; exact m2e10_sq S⟩

/-- `E₀₁ + E₁₀` is the swap involution. -/
theorem m2swap_sq : (m2e01 S + m2e10 S) * (m2e01 S + m2e10 S) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m2e01, m2e10, Matrix.mul_apply, Fin.sum_univ_two]

theorem isUnit_m2swap : IsUnit (m2e01 S + m2e10 S) :=
  ⟨⟨_, _, m2swap_sq S, m2swap_sq S⟩, rfl⟩

theorem not_isNilpotent_m2swap [Nontrivial S] : ¬ IsNilpotent (m2e01 S + m2e10 S) :=
  (isUnit_m2swap S).not_isNilpotent

/-- **`M₂(S)` is never an NI ring**, for any nontrivial `S`: the matrix units `E₀₁` and `E₁₀` are
square-zero, but their sum is the swap involution, a unit.  DART's uniform reason for the whole
"matrix ring, hence not NI" column (`RING_000173`, `RING_000199`, `RING_000204`, …). -/
theorem not_P_33_matrix_two [Nontrivial S] : ¬ P_33 (Matrix (Fin 2) (Fin 2) S) :=
  not_P_33_of_add (isNilpotent_m2e01 S) (isNilpotent_m2e10 S) (not_isNilpotent_m2swap S)

end MatrixTwo

/-! ### `PROP_000034` — 2-primal rings -/

section SqZeroComm

variable {S : Type*} [Ring S] (f : R →+* S)
  (hcomm : ∀ s t : S, s * t = t * s)
  (hsq : ∀ x y : R, f x = 0 → f y = 0 → x * y = 0)

include hcomm hsq

omit hcomm in
/-- Every element of `ker f` lies in every prime two-sided ideal, because `ker f` squares to
zero: `z * r * z = 0` for `z ∈ ker f`. -/
theorem mem_of_isPrimeIdeal_of_sqZero {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) {z : R}
    (hz : f z = 0) : z ∈ P := by
  have key : ∀ r : R, z * r * z ∈ P := by
    intro r
    rw [hsq (z * r) z (by rw [map_mul, hz, zero_mul]) hz]
    exact P.zero_mem
  rcases hP.2 z z key with h | h <;> exact h

/-- **Every prime two-sided ideal is completely prime**, for a ring that is commutative modulo a
square-zero ideal.  Minimality is never used. -/
theorem isPrime_asIdeal_of_sqZero_comm {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    P.asIdeal.IsPrime := by
  refine ⟨(asIdeal_ne_top_iff P).mpr hP.1, ?_⟩
  intro a b hab
  have hab' : a * b ∈ P := TwoSidedIdeal.mem_asIdeal.mp hab
  have hsand : ∀ r : R, a * r * b ∈ P := by
    intro r
    have h1 : a * r * b - r * (a * b) ∈ P := by
      refine mem_of_isPrimeIdeal_of_sqZero f hsq hP ?_
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, hcomm (f a) (f r)]
      rw [mul_assoc, sub_self]
    have h2 : r * (a * b) ∈ P := P.mul_mem_left _ _ hab'
    simpa using P.add_mem h1 h2
  rcases hP.2 a b hsand with h | h
  · exact Or.inl (TwoSidedIdeal.mem_asIdeal.mpr h)
  · exact Or.inr (TwoSidedIdeal.mem_asIdeal.mpr h)

/-- **`PROP_000034` (2-primal) for a ring that is commutative modulo a square-zero ideal.** -/
theorem P_34_of_sqZero_comm : P_34 R :=
  fun _ hP => isPrime_asIdeal_of_sqZero_comm f hcomm hsq hP.1

end SqZeroComm

end RadicalShape

end DartLean
