module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.Products.PiIdealLattice
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

universe u

namespace DartLean

namespace CenterTopRegular

open IncidenceAlgebra

/-! # The centre of a top-regular ring need not be top regular (`¬ MP_10 P_31`)

**Result.** `MP_10` fails for `PROP_000031` ("top regular", `R ⧸ J(R)` von Neumann regular):
the ring

* `RR := {f : IncidenceAlgebra ℚ ℕ | (∀ n, f n n ∈ ℤ_(pₙ)) ∧ f has bounded off-diagonal columns}`

— upper triangular `ℕ × ℕ` matrices over `ℚ` whose `n`-th diagonal entry is required to be
`pₙ`-integral (`pₙ` = the `n`-th prime), and whose off-diagonal entries occupy only finitely many
columns — satisfies `RR ⧸ J(RR) ≅ ∏ₚ 𝔽ₚ`, which is von Neumann regular, while
`Z(RR) = ℤ`, which is not (`J(ℤ) = 0` and `2 ≠ 2·y·2`).

## Why it works

* `N := {f ∈ RR | f n n = 0 ∀ n}` is a two-sided ideal of `RR` consisting of **nilpotent**
  elements (`isNilpotent_of_diag_zero`: strict upper-triangularity forces `(f^k) a b = 0` unless
  `a + k ≤ b`, and the column bound then caps `k`), so `N ≤ J(RR)`; and `RR ⧸ N ≅ ∏ₙ ℤ_(pₙ)`
  (`dHom`), a product of *local* rings, hence top regular. Since `N ≤ J(RR)`, top regularity of
  `RR ⧸ N` gives top regularity of `RR` (`P_31_of_le_jacobson`).
* Centrality is tested against the matrix units `e_{ij} ∈ RR` (`i < j`): the entry `(i,j)` of
  `f e_{ij} = e_{ij} f` forces `f i i = f j j`, and the entry `(a,j)` with `a < i` forces
  `f a i = 0`. So a central element is a scalar `c · 1` with `c ∈ ⋂ₚ ℤ_(p) = ℤ`.

## Why the obvious engines could not do this

The ideal `N` is **not square-zero** (`e_{12} e_{23} = e_{13}`), and that is essential: if
`0 → K → R → B → 0` with `K² = 0` and `B` von Neumann regular, then the image of `Z(R)` in `Z(B)`
is the kernel of a derivation on the subring `E = {b ∈ Z(B) : bk = kb ∀ k ∈ K}`, and both "being
in `E`" and "being killed by a derivation" are closed under the (unique!) group inverse of a
commutative von Neumann regular ring — so `Z(R) ⧸ J(Z(R))` is *always* regular for a square-zero
extension. Likewise a *nil* radical is impossible: if `J(R)` is nil and `R ⧸ J(R)` is regular,
central idempotents and units both lift, so `Z(R) ⧸ J(Z(R)) ≅ Z(R)/(Z(R) ∩ J(R))` is regular.
Here `J(RR)` is neither square-zero nor nil (it contains `diag(p₀, p₁, …)`), which is exactly the
room the construction needs. Infinitely many diagonal blocks are also necessary: with finitely
many local blocks `Z(R)` is semilocal, hence top regular (Camps–Dicks). -/

/-! ## `ℤ_(p) ⊆ ℚ` -/

/-- The localization `ℤ_(p)` of `ℤ` at a prime `p`, realized as a subring of `ℚ`:
the rationals whose denominator is prime to `p`. -/
def Zp (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  zero_mem' := by simp [hp.ne_one]
  one_mem' := by simp [hp.ne_one]
  add_mem' := by
    intro a b ha hb h
    rcases (Nat.Prime.dvd_mul hp).mp (h.trans (Rat.add_den_dvd a b)) with h1 | h1
    exacts [ha h1, hb h1]
  neg_mem' := by
    intro a ha h
    exact ha (by simpa using h)
  mul_mem' := by
    intro a b ha hb h
    rcases (Nat.Prime.dvd_mul hp).mp (h.trans (Rat.mul_den_dvd a b)) with h1 | h1
    exacts [ha h1, hb h1]

theorem mem_Zp {p : ℕ} {hp : p.Prime} {q : ℚ} : q ∈ Zp p hp ↔ ¬ p ∣ q.den := Iff.rfl

theorem num_eq_mul_den (q : ℚ) : (q.num : ℚ) = q * (q.den : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  exact (div_eq_iff hden).mp (Rat.num_div_den q)

/-- If `p` does not divide the numerator of `q`, then `q⁻¹ ∈ ℤ_(p)`. -/
theorem inv_mem_Zp {p : ℕ} (hp : p.Prime) {q : ℚ} (h : ¬ (p : ℤ) ∣ q.num) :
    q⁻¹ ∈ Zp p hp := by
  have hnum : q.num ≠ 0 := fun h0 => h (by simp [h0])
  have hq0 : q ≠ 0 := Rat.num_ne_zero.mp hnum
  have hnumQ : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum
  have hq : q⁻¹ = Rat.divInt (q.den : ℤ) q.num := by
    rw [Rat.divInt_eq_div, eq_div_iff hnumQ, num_eq_mul_den q, ← mul_assoc,
      inv_mul_cancel₀ hq0, one_mul]
    norm_cast
  intro hd
  refine h (dvd_trans ?_ (hq ▸ Rat.den_dvd (q.den : ℤ) q.num))
  exact_mod_cast hd

/-- If `p` divides the numerator of `q ∈ ℤ_(p)`, then `q / p ∈ ℤ_(p)`. -/
theorem div_p_mem_Zp {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ∈ Zp p hp)
    (h : (p : ℤ) ∣ q.num) : q / (p : ℚ) ∈ Zp p hp := by
  obtain ⟨m, hm⟩ := h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have h1 : (p : ℚ) * (m : ℚ) = q * (q.den : ℚ) := by
    have h0 := num_eq_mul_den q
    rw [hm] at h0
    exact_mod_cast h0
  have hden' : (((q.den : ℤ)) : ℚ) ≠ 0 := by exact_mod_cast hden
  have hq' : q / (p : ℚ) = Rat.divInt m (q.den : ℤ) := by
    rw [Rat.divInt_eq_div, div_eq_div_iff hp0 hden']
    push_cast
    linear_combination -h1
  intro hd
  refine hq (?_ : p ∣ q.den)
  have hdvd : ((q / (p : ℚ)).den : ℤ) ∣ (q.den : ℤ) := hq' ▸ Rat.den_dvd m (q.den : ℤ)
  have : (p : ℤ) ∣ (q.den : ℤ) := dvd_trans (by exact_mod_cast hd) hdvd
  exact_mod_cast this

/-- `1/p` is not in `ℤ_(p)`. -/
theorem inv_p_not_mem_Zp {p : ℕ} (hp : p.Prime) : ((p : ℚ))⁻¹ ∉ Zp p hp := by
  intro hmem
  set r : ℚ := ((p : ℚ))⁻¹ with hr
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hrp : r * (p : ℚ) = 1 := inv_mul_cancel₀ hp0
  have key : (r.num : ℚ) * (p : ℚ) = (r.den : ℚ) := by
    rw [num_eq_mul_den r, mul_right_comm, hrp, one_mul]
  have hz : r.num * (p : ℤ) = (r.den : ℤ) := by exact_mod_cast key
  exact hmem (by exact_mod_cast (Dvd.intro_left r.num hz))

instance nontrivial_Zp {p : ℕ} (hp : p.Prime) : Nontrivial (Zp p hp) :=
  ⟨⟨0, 1, by simp⟩⟩

instance isLocalRing_Zp {p : ℕ} (hp : p.Prime) : IsLocalRing (Zp p hp) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  have hunit : ∀ b : Zp p hp, ¬ (p : ℤ) ∣ (b : ℚ).num → IsUnit b := by
    intro b hb
    have hnum : (b : ℚ).num ≠ 0 := fun h0 => hb (by simp [h0])
    have hb0 : (b : ℚ) ≠ 0 := Rat.num_ne_zero.mp hnum
    exact ⟨⟨b, ⟨(b : ℚ)⁻¹, inv_mem_Zp hp hb⟩,
      Subtype.ext (by simpa using mul_inv_cancel₀ hb0),
      Subtype.ext (by simpa using inv_mul_cancel₀ hb0)⟩, rfl⟩
  by_cases h : (p : ℤ) ∣ (a : ℚ).num
  · right
    refine hunit (1 - a) ?_
    intro h2
    have h3 : ((1 : ℚ) - (a : ℚ)) / (p : ℚ) ∈ Zp p hp := by
      refine div_p_mem_Zp hp (sub_mem (one_mem _) a.property) ?_
      simpa using h2
    have h4 : ((a : ℚ)) / (p : ℚ) ∈ Zp p hp := div_p_mem_Zp hp a.property h
    refine inv_p_not_mem_Zp hp ?_
    have heq : ((1 : ℚ) - (a : ℚ)) / (p : ℚ) + ((a : ℚ)) / (p : ℚ) = ((p : ℚ))⁻¹ := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      field_simp
      ring
    exact heq ▸ add_mem h3 h4
  · exact Or.inl (hunit a h)

/-- The `n`-th member of the family of local rings on the diagonal: `ℤ_(pₙ)`. -/
noncomputable def AA (n : ℕ) : Subring ℚ := Zp (Nat.nth Nat.Prime n) (Nat.prime_nth_prime n)

instance isLocalRing_AA (n : ℕ) : IsLocalRing (AA n) := isLocalRing_Zp (Nat.prime_nth_prime n)

/-- A rational lying in `ℤ_(p)` for *every* prime `p` is an integer. -/
theorem den_eq_one_of_mem_all {q : ℚ} (h : ∀ n, q ∈ AA n) : q.den = 1 := by
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have h2 : ¬ Nat.nth Nat.Prime (Nat.count Nat.Prime p) ∣ q.den :=
    mem_Zp.mp (h (Nat.count Nat.Prime p))
  rw [Nat.nth_count hp] at h2
  exact h2 hpd


/-! ## The upper-triangular `ℕ × ℕ` ring -/

/-- "Upper triangular `ℕ × ℕ` matrices over `ℚ`", i.e. the incidence algebra of `ℕ`. -/
abbrev IA : Type := IncidenceAlgebra ℚ ℕ

theorem mul_diag (f g : IA) (n : ℕ) : (f * g) n n = f n n * g n n := by
  simp [IncidenceAlgebra.mul_apply]

/-- Reading off the diagonal is a ring homomorphism. -/
def diagHom : IA →+* (ℕ → ℚ) where
  toFun f n := f n n
  map_one' := by funext n; simp
  map_mul' f g := by funext n; exact mul_diag f g n
  map_zero' := by funext n; simp
  map_add' f g := by funext n; simp

/-- An element has *bounded columns* if all its off-diagonal entries vanish in far columns. -/
def BddCol (f : IA) : Prop := ∃ M : ℕ, ∀ i j : ℕ, i ≠ j → M ≤ j → f i j = 0

/-- **The witness ring**: upper triangular `ℕ × ℕ` matrices over `ℚ` whose `n`-th diagonal
entry lies in `ℤ_(pₙ)` and whose off-diagonal entries occupy only finitely many columns. -/
noncomputable def RR : Subring IA where
  carrier := {f | (∀ n, f n n ∈ AA n) ∧ BddCol f}
  zero_mem' := ⟨fun n => zero_mem _, ⟨0, fun _ _ _ _ => rfl⟩⟩
  one_mem' := ⟨fun n => by simp, ⟨0, fun i j hij _ => by simp [hij]⟩⟩
  add_mem' := by
    rintro f g ⟨hf, Mf, hMf⟩ ⟨hg, Mg, hMg⟩
    refine ⟨fun n => by simpa using add_mem (hf n) (hg n), ⟨max Mf Mg, fun i j hij hj => ?_⟩⟩
    have h1 := hMf i j hij (le_trans (le_max_left _ _) hj)
    have h2 := hMg i j hij (le_trans (le_max_right _ _) hj)
    simp [h1, h2]
  neg_mem' := by
    rintro f ⟨hf, Mf, hMf⟩
    refine ⟨fun n => by simpa using neg_mem (hf n), ⟨Mf, fun i j hij hj => ?_⟩⟩
    simp [hMf i j hij hj]
  mul_mem' := by
    rintro f g ⟨hf, Mf, hMf⟩ ⟨hg, Mg, hMg⟩
    refine ⟨fun n => by rw [mul_diag]; exact mul_mem (hf n) (hg n),
      ⟨max Mf Mg, fun i j hij hj => ?_⟩⟩
    rw [IncidenceAlgebra.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxj : x = j
    · subst hxj
      rw [hMf i x hij (le_trans (le_max_left _ _) hj), zero_mul]
    · rw [hMg x j hxj (le_trans (le_max_right _ _) hj), mul_zero]

theorem mem_RR {f : IA} : f ∈ RR ↔ (∀ n, f n n ∈ AA n) ∧ BddCol f := Iff.rfl

/-- A diagonal element of `IA`. -/
def diagElt (a : ℕ → ℚ) : IA :=
  ⟨fun i j => if i = j then a i else 0, by
    intro i j h
    have hne : i ≠ j := fun he => h (he ▸ le_rfl)
    simp [hne]⟩

@[simp] theorem diagElt_apply (a : ℕ → ℚ) (i j : ℕ) :
    diagElt a i j = if i = j then a i else 0 := rfl

/-- The diagonal ring homomorphism of the witness ring onto `∏ₙ ℤ_(pₙ)`. -/
noncomputable def dHom : RR →+* (∀ n, AA n) where
  toFun f := fun n => ⟨(f : IA) n n, f.property.1 n⟩
  map_one' := by funext n; exact Subtype.ext (by simp)
  map_mul' f g := by funext n; exact Subtype.ext (mul_diag (f : IA) g n)
  map_zero' := by funext n; exact Subtype.ext (by simp)
  map_add' f g := by funext n; exact Subtype.ext (by simp)

theorem dHom_surjective : Function.Surjective dHom := by
  intro a
  refine ⟨⟨diagElt (fun n => ((a n : ℚ))), ⟨fun n => by simp,
    ⟨0, fun i j hij _ => by simp [hij]⟩⟩⟩, ?_⟩
  funext n
  exact Subtype.ext (by simp [dHom])

theorem mem_ker_dHom {f : RR} : f ∈ RingHom.ker dHom ↔ ∀ n, (f : IA) n n = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h n
    exact congrArg Subtype.val (congrFun h n)
  · intro h
    funext n
    exact Subtype.ext (h n)

/-! ### The strictly upper triangular elements are nilpotent -/

theorem lt_of_apply_ne_zero {g : IA} (hd : ∀ n, g n n = 0) {a b : ℕ} (h : g a b ≠ 0) : a < b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · exact absurd (heq ▸ hd a) h
  · exact absurd (IncidenceAlgebra.apply_eq_zero_of_not_le (not_le.mpr hgt) g) h

theorem add_le_of_pow_apply_ne_zero {g : IA} (hd : ∀ n, g n n = 0) :
    ∀ (k a b : ℕ), (g ^ k) a b ≠ 0 → a + k ≤ b := by
  intro k
  induction k with
  | zero =>
    intro a b h
    simp only [pow_zero, IncidenceAlgebra.one_apply] at h
    by_cases hab : a = b
    · omega
    · simp [hab] at h
  | succ k ih =>
    intro a b h
    rw [pow_succ, IncidenceAlgebra.mul_apply] at h
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : a + k ≤ x := ih a x (left_ne_zero_of_mul hx)
    have h2 : x < b := lt_of_apply_ne_zero hd (right_ne_zero_of_mul hx)
    omega

theorem isNilpotent_of_diag_zero {f : IA} (hd : ∀ n, f n n = 0) (hb : BddCol f) :
    IsNilpotent f := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨M + 1, IncidenceAlgebra.ext fun a b _ => ?_⟩
  by_contra hne
  rw [IncidenceAlgebra.zero_apply] at hne
  rw [pow_succ, IncidenceAlgebra.mul_apply] at hne
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 : a + M ≤ x := add_le_of_pow_apply_ne_zero hd M a x (left_ne_zero_of_mul hx)
  have h2 : x < b := lt_of_apply_ne_zero hd (right_ne_zero_of_mul hx)
  have h3 : ¬ M ≤ b := fun hMb => (right_ne_zero_of_mul hx) (hM x b (by omega) hMb)
  omega

theorem ker_le_jacobson : RingHom.ker dHom ≤ Ring.jacobson RR := by
  refine le_jacobson_of_forall_isNilpotent fun x hx => ?_
  have hd : ∀ n, ((x : RR) : IA) n n = 0 := mem_ker_dHom.mp hx
  obtain ⟨k, hk⟩ : IsNilpotent ((x : IA)) := isNilpotent_of_diag_zero hd x.property.2
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

/-! ## `RR` is top regular -/

/-- Von Neumann regularity transports along a ring isomorphism, *across universes*. -/
theorem vnr_of_ringEquiv' {A : Type*} {B : Type*} [Ring A] [Ring B] (φ : A ≃+* B)
    (h : ∀ x : A, ∃ y : A, x = x * y * x) : ∀ x : B, ∃ y : B, x = x * y * x := by
  intro x
  obtain ⟨y, hy⟩ := h (φ.symm x)
  refine ⟨φ y, ?_⟩
  have := congrArg φ hy
  simpa using this

/-- `P_31` transports along a ring isomorphism, *across universes*. -/
theorem P_31_of_ringEquiv {A : Type*} {B : Type*} [Ring A] [Ring B] (φ : A ≃+* B)
    (h : P_31 A) : P_31 B := by
  have heq := Ideal.map_jacobson_of_surjective (f := (φ : A →+* B)) φ.surjective (I := ⊥) (by simp)
  simp only [Ideal.jacobson_bot, Ideal.map_bot] at heq
  exact vnr_of_ringEquiv' (Ideal.quotientEquiv (Ring.jacobson A) (Ring.jacobson B) φ heq.symm) h

/-- A local ring is top regular: its radical quotient is the residue field. -/
theorem P_31_of_isLocalRing {A : Type u} [CommRing A] [IsLocalRing A] : P_31 A := by
  have h : ∀ x : IsLocalRing.ResidueField A, ∃ y, x = x * y * x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    · exact ⟨x⁻¹, by rw [mul_inv_cancel₀ hx, one_mul]⟩
  exact vnr_of_ringEquiv'
    (Ideal.quotEquivOfEq (IsLocalRing.ringJacobson_eq_maximalIdeal A)).symm h

/-- An arbitrary product of top regular rings is top regular (this is `MP_6_P_31`, re-proved
here to keep this file independent of `P_31/Meta.lean`, which imports it). -/
theorem P_31_pi {ι : Type*} (A : ι → Type u) [∀ i, Ring (A i)] (h : ∀ i, P_31 (A i)) :
    P_31 (∀ i, A i) := by
  classical
  have hreg : ∀ x : (∀ i, A i ⧸ Ring.jacobson (A i)), ∃ y, x = x * y * x := by
    intro x
    choose y hy using fun i => h i (x i)
    exact ⟨y, funext hy⟩
  exact vnr_of_ringEquiv' PiIdeal.piQuotJacobsonEquiv.symm hreg

/-- If `I ≤ J(R)` then `R` is top regular as soon as `R ⧸ I` is: the two radical quotients
agree. -/
theorem P_31_of_le_jacobson {R : Type u} [Ring R] {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) (h : P_31 (R ⧸ I)) : P_31 R := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y', hy'⟩ := h (Ideal.Quotient.mk (Ring.jacobson (R ⧸ I)) (Ideal.Quotient.mk I r))
  obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y'
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y0
  refine ⟨Ideal.Quotient.mk (Ring.jacobson R) y, ?_⟩
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at hy'
  have h1 : (Ideal.Quotient.mk I r) - (Ideal.Quotient.mk I (r * y * r))
      ∈ Ring.jacobson (R ⧸ I) := Ideal.Quotient.eq.mp hy'
  rw [Ring.jacobson_quotient_of_le hI] at h1
  obtain ⟨j, hj, hjeq⟩ := h1
  have h2 : j - (r - r * y * r) ∈ I := by
    refine Ideal.Quotient.eq.mp ?_
    rw [map_sub, map_mul, map_mul]
    exact hjeq
  have h3 : r - r * y * r ∈ Ring.jacobson R := by
    have hrw : r - r * y * r = j - (j - (r - r * y * r)) := (sub_sub_cancel _ _).symm
    rw [hrw]
    exact sub_mem hj (hI h2)
  have h4 := Ideal.Quotient.eq_zero_iff_mem.mpr h3
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h4
  exact h4

/-- **The witness ring is top regular**: `RR ⧸ J(RR) ≅ ∏ₚ 𝔽ₚ`. -/
theorem P_31_RR : P_31 RR := by
  refine P_31_of_le_jacobson ker_le_jacobson ?_
  refine P_31_of_ringEquiv (RingHom.quotientKerEquivOfSurjective dHom_surjective).symm ?_
  exact P_31_pi _ fun n => P_31_of_isLocalRing

/-! ## The centre of `RR` is `ℤ` -/

/-- The matrix unit `e_{ij}` (`i ≤ j`). -/
def eu (i j : ℕ) (hij : i ≤ j) : IA :=
  ⟨fun a b => if a = i ∧ b = j then 1 else 0, by
    intro a b hab
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd hij hab
    · simp [h]⟩

@[simp] theorem eu_apply (i j : ℕ) (hij : i ≤ j) (a b : ℕ) :
    eu i j hij a b = if a = i ∧ b = j then 1 else 0 := rfl

theorem eu_mem {i j : ℕ} (hij : i < j) : eu i j hij.le ∈ RR := by
  refine ⟨fun n => ?_, ⟨j + 1, fun a b _ hb => ?_⟩⟩
  · have hn : ¬ (n = i ∧ n = j) := by rintro ⟨rfl, rfl⟩; exact absurd hij (lt_irrefl _)
    simp [hn]
  · have : b ≠ j := by omega
    simp [this]

/-- Testing centrality against `e_{ij}` at the entry `(i, j)`: all diagonal entries agree. -/
theorem diag_eq_of_comm {f : IA} {i j : ℕ} (hij : i < j)
    (hc : f * eu i j hij.le = eu i j hij.le * f) : f i i = f j j := by
  have h := congrArg (fun (g : IA) => g i j) hc
  simp only [IncidenceAlgebra.mul_apply] at h
  have hL : ∑ x ∈ Finset.Icc i j, f i x * eu i j hij.le x j = f i i := by
    refine Finset.sum_eq_single_of_mem i (Finset.mem_Icc.mpr ⟨le_rfl, hij.le⟩) ?_ |>.trans ?_
    · intro x _ hx
      simp [hx]
    · simp
  have hR : ∑ x ∈ Finset.Icc i j, eu i j hij.le i x * f x j = f j j := by
    refine Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr ⟨hij.le, le_rfl⟩) ?_ |>.trans ?_
    · intro x _ hx
      simp [hx]
    · simp
  rw [hL, hR] at h
  exact h

/-- Testing centrality against `e_{ij}` at the entry `(a, j)` for `a < i`: entries strictly
above the diagonal vanish. -/
theorem offdiag_zero_of_comm {f : IA} {a i j : ℕ} (hai : a < i) (hij : i ≤ j)
    (hc : f * eu i j hij = eu i j hij * f) : f a i = 0 := by
  have h := congrArg (fun (g : IA) => g a j) hc
  simp only [IncidenceAlgebra.mul_apply] at h
  have hL : ∑ x ∈ Finset.Icc a j, f a x * eu i j hij x j = f a i := by
    refine Finset.sum_eq_single_of_mem i
      (Finset.mem_Icc.mpr ⟨hai.le, hij⟩) ?_ |>.trans ?_
    · intro x _ hx
      simp [hx]
    · simp
  have hR : ∑ x ∈ Finset.Icc a j, eu i j hij a x * f x j = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have : a ≠ i := ne_of_lt hai
    simp [this]
  rw [hL, hR] at h
  exact h

theorem intCast_IA_apply (z : ℤ) (a b : ℕ) :
    ((z : IA)) a b = if a = b then (z : ℚ) else 0 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, IncidenceAlgebra.add_apply, ih, IncidenceAlgebra.one_apply]
    split <;> push_cast <;> ring
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, IncidenceAlgebra.sub_apply, ih, IncidenceAlgebra.one_apply]
    split <;> push_cast <;> ring

/-- **The centre of `RR` consists exactly of the integer scalars.** -/
theorem exists_intCast_of_mem_center {f : RR} (hf : f ∈ Subring.center RR) :
    ∃ m : ℤ, (f : IA) = (m : IA) := by
  -- the commutation relations with the matrix units
  have hc : ∀ (i j : ℕ) (hij : i < j),
      (f : IA) * eu i j hij.le = eu i j hij.le * (f : IA) := by
    intro i j hij
    have := (Subring.mem_center_iff.mp hf) ⟨eu i j hij.le, eu_mem hij⟩
    exact congrArg Subtype.val this.symm
  -- all diagonal entries agree with the `0`-th one
  have hdiag : ∀ n : ℕ, (f : IA) n n = (f : IA) 0 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact (diag_eq_of_comm hn (hc 0 n hn)).symm
  obtain ⟨c, hc0⟩ : ∃ c : ℚ, ∀ n, (f : IA) n n = c := ⟨(f : IA) 0 0, hdiag⟩
  have hcmem : ∀ n, c ∈ AA n := fun n => hc0 n ▸ f.property.1 n
  have hden : c.den = 1 := den_eq_one_of_mem_all hcmem
  have hcnum : ((c.num : ℤ) : ℚ) = c := by
    have h := num_eq_mul_den c
    rw [hden] at h
    simpa using h
  refine ⟨c.num, IncidenceAlgebra.ext fun a b hab => ?_⟩
  rw [intCast_IA_apply]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [hc0 a]
    simp [hcnum]
  · have h0 : (f : IA) a b = 0 :=
      offdiag_zero_of_comm hlt (Nat.le_succ b) (hc b (b + 1) (Nat.lt_succ_self b))
    rw [h0]
    simp [Nat.ne_of_lt hlt]

/-- The evaluation `Z(RR) →+* ℚ` at the `(0,0)` entry (a ring hom because it factors through
the diagonal). -/
noncomputable def ev : Subring.center RR →+* ℚ :=
  (Pi.evalRingHom (fun _ : ℕ => ℚ) 0).comp
    (diagHom.comp (RR.subtype.comp (Subring.center RR).subtype))

/-- **`Z(RR) ≅ ℤ`.** -/
noncomputable def centerEquiv : ℤ ≃+* Subring.center RR := by
  refine RingEquiv.ofBijective (Int.castRingHom (Subring.center RR)) ⟨?_, ?_⟩
  · intro m n hmn
    have h : ev (m : Subring.center RR) = ev (n : Subring.center RR) := by
      rw [show ((m : ℤ) : Subring.center RR) = Int.castRingHom (Subring.center RR) m from rfl,
        show ((n : ℤ) : Subring.center RR) = Int.castRingHom (Subring.center RR) n from rfl, hmn]
    rw [map_intCast, map_intCast] at h
    exact_mod_cast h
  · rintro f
    obtain ⟨m, hm⟩ := exists_intCast_of_mem_center f.property
    have hval : (((m : Subring.center RR) : RR) : IA) = ((m : ℤ) : IA) :=
      map_intCast (RR.subtype.comp (Subring.center RR).subtype) m
    refine ⟨m, Subtype.ext (Subtype.ext ?_)⟩
    change ((((m : ℤ) : Subring.center RR) : RR) : IA) = ((f : RR) : IA)
    rw [hval, ← hm]

/-! ## `ℤ` is not top regular -/

theorem jacobson_int : Ring.jacobson ℤ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Ring.mem_jacobson_iff] at hx
  have h := hx x
  rw [Int.isUnit_iff] at h
  have hx0 : x = 0 := by
    rcases h with h | h
    · exact mul_self_eq_zero.mp (by omega)
    · nlinarith [mul_self_nonneg x]
  simpa using hx0

theorem not_P_31_int : ¬ P_31 ℤ := by
  intro h
  obtain ⟨y, hy⟩ := h (Ideal.Quotient.mk (Ring.jacobson ℤ) 2)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul] at hy
  have hmem := Ideal.Quotient.eq.mp hy
  rw [jacobson_int] at hmem
  have h2 : (2 : ℤ) - 2 * b * 2 = 0 := by simpa using hmem
  omega

/-! ## `MP_10` fails for `P_31` -/

/-- **The centre of the top-regular ring `RR` is `ℤ`, which is not top regular.** -/
theorem not_P_31_center : ¬ P_31 (Subring.center RR) := fun h =>
  not_P_31_int (P_31_of_ringEquiv centerEquiv.symm h)

end CenterTopRegular

end DartLean
