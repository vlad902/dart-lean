module

public import DartLean.Slop.Rings.R_73.CyclotomicExpand
public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.OreExtension.SkewPolynomialMap

@[expose] public section

namespace DartLean

open _root_.Polynomial Multiplicative

/-! # `ℚ[X][Y; α]` and its reductions modulo an odd cyclotomic polynomial

The setting for Bergman's Proposition 2 (`Rings/R_73/P_74.lean`).  Two skew polynomial rings sit
under his `A = ℚ(X)[Y; α]`:

* `ℚ[X][Y; α]` — the elements of `A` all of whose coefficients are *polynomials*.  Every element
  of `A` becomes one after multiplication on the left by a suitable nonzero constant, and every
  element of `B` after multiplication by a constant coprime to all the `Φ_n`.
* `k_m[Y; ᾱ]` where `k_m = ℚ[X]/(Φ_{2m+1})` — its reduction.  Since `α` preserves the exact power
  of `Φ_n` dividing a polynomial (`CyclotomicExpand.expand_two_pow_mul`), `α` descends to `k_m`,
  and the reduction is a *ring homomorphism* `ℚ[X][Y; α] → k_m[Y; ᾱ]` (`SkewPolynomial.mapRingHom`).

Indexing the cyclotomic polynomial by `m` with `n = 2m+1` makes oddness of `n` structural, so the
descended twist `ᾱ` and the `MulSemiringAction` it generates can be *global instances* rather than
hypotheses.

`ℚ[X]` carries `MulSemiringAction (Multiplicative ℕ)` by iterates of `expandTwo : q ↦ q(X²)`; this
is the polynomial analogue of `Rings/R_73/Def.lean`'s `ratFuncAlphaAction`.
-/

/-! ### `α` on `ℚ[X]` -/

/-- `q(X) ↦ q(X²)` on `ℚ[X]`, as a ring homomorphism. -/
noncomputable def expandTwo : ℚ[X] →+* ℚ[X] := (Polynomial.expand ℚ 2).toRingHom

@[simp] theorem expandTwo_apply (q : ℚ[X]) : expandTwo q = Polynomial.expand ℚ 2 q := rfl

theorem expandTwo_injective : Function.Injective expandTwo :=
  Polynomial.expand_injective (by norm_num)

/-- Powers of `α` acting on `ℚ[X]`, making `SkewPolynomial ℚ[X] = ℚ[X][Y; α]` available. -/
noncomputable instance polyAlphaAction : MulSemiringAction (Multiplicative ℕ) ℚ[X] where
  smul m q := (⇑expandTwo)^[m.toAdd] q
  one_smul _ := rfl
  mul_smul m k q := by
    change (⇑expandTwo)^[(m * k).toAdd] q = (⇑expandTwo)^[m.toAdd] ((⇑expandTwo)^[k.toAdd] q)
    rw [← Function.iterate_add_apply]
    rfl
  smul_zero m := iterate_map_zero expandTwo m.toAdd
  smul_add m q r := iterate_map_add expandTwo m.toAdd q r
  smul_one m := iterate_map_one expandTwo m.toAdd
  smul_mul m q r := iterate_map_mul expandTwo m.toAdd q r

theorem smul_poly_def (m : Multiplicative ℕ) (q : ℚ[X]) :
    m • q = (⇑expandTwo)^[m.toAdd] q := rfl

theorem phi_poly : (SkewPolynomial.φ : ℚ[X] →+* ℚ[X]) = expandTwo := by
  refine RingHom.ext fun q => ?_
  change (⇑expandTwo)^[(ofAdd 1 : Multiplicative ℕ).toAdd] q = expandTwo q
  rfl

noncomputable instance : IsDomain (SkewPolynomial ℚ[X]) :=
  SkewPolynomial.isDomain_of_injective (R := ℚ[X]) (by rw [phi_poly]; exact expandTwo_injective)

/-! ### The odd cyclotomic polynomials, indexed so that oddness is structural -/

/-- `Φ_{2m+1}`, the `(2m+1)`-st cyclotomic polynomial over `ℚ`. -/
noncomputable def oddCyc (m : ℕ) : ℚ[X] := cyclotomic (2 * m + 1) ℚ

theorem oddCyc_index_odd (m : ℕ) : Odd (2 * m + 1) := ⟨m, by ring⟩

theorem oddCyc_index_pos (m : ℕ) : 0 < 2 * m + 1 := by omega

theorem oddCyc_prime (m : ℕ) : Prime (oddCyc m) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (cyclotomic.irreducible_rat (oddCyc_index_pos m))

theorem oddCyc_ne_zero (m : ℕ) : oddCyc m ≠ 0 := (oddCyc_prime m).ne_zero

theorem oddCyc_not_isUnit (m : ℕ) : ¬ IsUnit (oddCyc m) := (oddCyc_prime m).not_isUnit

/-- Every odd cyclotomic polynomial occurs as some `oddCyc m`. -/
theorem oddCyc_of_odd {n : ℕ} (hn : Odd n) (_hpos : 0 < n) :
    ∃ m : ℕ, oddCyc m = cyclotomic n ℚ := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by rw [oddCyc, hk]⟩

/-- The multiplicity form of Bergman's footnote, restated for `oddCyc`. -/
theorem expandTwo_iterate_pow_mul (m : ℕ) (j t : ℕ) {y : ℚ[X]} (hy : ¬ oddCyc m ∣ y) :
    ∃ z : ℚ[X], (⇑expandTwo)^[j] (oddCyc m ^ t * y) = oddCyc m ^ t * z ∧ ¬ oddCyc m ∣ z :=
  expand_two_iterate_pow_mul (oddCyc_index_odd m) (oddCyc_index_pos m) j t hy

/-! ### The residue field `k_m = ℚ[X]/(Φ_{2m+1})` -/

/-- The maximal ideal `(Φ_{2m+1})` of `ℚ[X]`. -/
noncomputable def cycloIdeal (m : ℕ) : Ideal ℚ[X] := Ideal.span {oddCyc m}

theorem cycloIdeal_isMaximal (m : ℕ) : (cycloIdeal m).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (cyclotomic.irreducible_rat (oddCyc_index_pos m))

instance cycloIdeal_isPrime (m : ℕ) : (cycloIdeal m).IsPrime :=
  (cycloIdeal_isMaximal m).isPrime

/-- `k_m = ℚ[X]/(Φ_{2m+1})`, the residue field at the `Φ_{2m+1}`-adic place. -/
def CycloRes (m : ℕ) : Type := ℚ[X] ⧸ cycloIdeal m

noncomputable instance (m : ℕ) : CommRing (CycloRes m) :=
  inferInstanceAs (CommRing (ℚ[X] ⧸ cycloIdeal m))

instance (m : ℕ) : IsDomain (CycloRes m) := inferInstanceAs (IsDomain (ℚ[X] ⧸ cycloIdeal m))

instance (m : ℕ) : Nontrivial (CycloRes m) := inferInstanceAs (Nontrivial (ℚ[X] ⧸ cycloIdeal m))

/-- Reduction of a polynomial modulo `Φ_{2m+1}`. -/
noncomputable def cycRes (m : ℕ) : ℚ[X] →+* CycloRes m := Ideal.Quotient.mk (cycloIdeal m)

theorem cycRes_eq_zero_iff {m : ℕ} {q : ℚ[X]} : cycRes m q = 0 ↔ oddCyc m ∣ q := by
  change Ideal.Quotient.mk (cycloIdeal m) q = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, cycloIdeal, Ideal.mem_span_singleton]

theorem cycRes_ne_zero {m : ℕ} {q : ℚ[X]} (h : ¬ oddCyc m ∣ q) : cycRes m q ≠ 0 :=
  fun h0 => h (cycRes_eq_zero_iff.mp h0)

@[simp] theorem cycRes_oddCyc (m : ℕ) : cycRes m (oddCyc m) = 0 :=
  cycRes_eq_zero_iff.mpr dvd_rfl

theorem cycRes_surjective (m : ℕ) : Function.Surjective (cycRes m) :=
  Ideal.Quotient.mk_surjective

/-- `ᾱ`: the endomorphism of `k_m` induced by `X ↦ X²`.  It is well defined because
`Φ_{2m+1} ∣ q` implies `Φ_{2m+1} ∣ q(X²)`. -/
noncomputable def expandRes (m : ℕ) : CycloRes m →+* CycloRes m :=
  Ideal.Quotient.lift (cycloIdeal m) ((cycRes m).comp expandTwo)
    (by
      intro a ha
      simp only [RingHom.coe_comp, Function.comp_apply, expandTwo_apply]
      rw [cycRes_eq_zero_iff]
      exact dvd_expand_two_of_dvd (oddCyc_index_odd m)
        (by rw [cycloIdeal, Ideal.mem_span_singleton] at ha; exact ha))

@[simp] theorem expandRes_cycRes (m : ℕ) (q : ℚ[X]) :
    expandRes m (cycRes m q) = cycRes m (expandTwo q) := rfl

/-- The reduction map intertwines `α` on `ℚ[X]` with `ᾱ` on `k_m`. -/
theorem cycRes_equivariant (m : ℕ) (q : ℚ[X]) :
    cycRes m ((SkewPolynomial.φ : ℚ[X] →+* ℚ[X]) q)
      = expandRes m (cycRes m q) := by
  rw [phi_poly, expandRes_cycRes]

theorem expandRes_injective (m : ℕ) : Function.Injective (expandRes m) := by
  intro a b hab
  obtain ⟨qa, rfl⟩ := cycRes_surjective m a
  obtain ⟨qb, rfl⟩ := cycRes_surjective m b
  rw [expandRes_cycRes, expandRes_cycRes, ← sub_eq_zero, ← map_sub, cycRes_eq_zero_iff,
    ← map_sub (f := expandTwo)] at hab
  rw [← sub_eq_zero, ← map_sub, cycRes_eq_zero_iff]
  exact (cyclotomic_dvd_expand_two_iff (oddCyc_index_odd m) (oddCyc_index_pos m) _).mp hab

/-- Powers of `ᾱ` acting on `k_m`, making `SkewPolynomial (CycloRes m) = k_m[Y; ᾱ]` available. -/
noncomputable instance cycloResAlphaAction (m : ℕ) :
    MulSemiringAction (Multiplicative ℕ) (CycloRes m) where
  smul j a := (⇑(expandRes m))^[j.toAdd] a
  one_smul _ := rfl
  mul_smul j k a := by
    change (⇑(expandRes m))^[(j * k).toAdd] a
      = (⇑(expandRes m))^[j.toAdd] ((⇑(expandRes m))^[k.toAdd] a)
    rw [← Function.iterate_add_apply]
    rfl
  smul_zero j := iterate_map_zero (expandRes m) j.toAdd
  smul_add j a b := iterate_map_add (expandRes m) j.toAdd a b
  smul_one j := iterate_map_one (expandRes m) j.toAdd
  smul_mul j a b := iterate_map_mul (expandRes m) j.toAdd a b

theorem phi_cycloRes (m : ℕ) : (SkewPolynomial.φ : CycloRes m →+* CycloRes m) = expandRes m := by
  refine RingHom.ext fun a => ?_
  change (⇑(expandRes m))^[(ofAdd 1 : Multiplicative ℕ).toAdd] a = expandRes m a
  rfl

noncomputable instance (m : ℕ) : IsDomain (SkewPolynomial (CycloRes m)) :=
  SkewPolynomial.isDomain_of_injective (R := CycloRes m)
    (by rw [phi_cycloRes]; exact expandRes_injective m)

/-! ### The reduction `ℚ[X][Y; α] → k_m[Y; ᾱ]` -/

/-- Coefficientwise reduction modulo `Φ_{2m+1}`, a ring homomorphism
`ℚ[X][Y; α] →+* k_m[Y; ᾱ]`. -/
noncomputable def redY (m : ℕ) : SkewPolynomial ℚ[X] →+* SkewPolynomial (CycloRes m) :=
  SkewPolynomial.mapRingHom (cycRes m) (fun q => by
    rw [cycRes_equivariant, phi_cycloRes])

@[simp] theorem coeff_redY (m : ℕ) (p : SkewPolynomial ℚ[X]) (j : ℕ) :
    SkewPolynomial.coeff (redY m p) j = cycRes m (SkewPolynomial.coeff p j) :=
  SkewPolynomial.coeff_mapRingHom _ _ _ _

theorem redY_C (m : ℕ) (q : ℚ[X]) :
    redY m (SkewPolynomial.C q) = SkewPolynomial.C (cycRes m q) :=
  SkewPolynomial.mapRingHom_monomial _ _ 0 q

theorem redY_eq_zero_iff (m : ℕ) {p : SkewPolynomial ℚ[X]} :
    redY m p = 0 ↔ ∀ j, oddCyc m ∣ SkewPolynomial.coeff p j := by
  constructor
  · intro h j
    have := coeff_redY m p j
    rw [h] at this
    exact cycRes_eq_zero_iff.mp (by simpa using this.symm)
  · intro h
    refine SkewPolynomial.eq_zero_of_forall_coeff_eq_zero fun j => ?_
    rw [coeff_redY, cycRes_eq_zero_iff]
    exact h j

/-- Division of every coefficient by `Φ_{2m+1}`, available exactly when the reduction vanishes. -/
theorem exists_C_oddCyc_mul (m : ℕ) {p : SkewPolynomial ℚ[X]} (h : redY m p = 0) :
    ∃ p' : SkewPolynomial ℚ[X], p = SkewPolynomial.C (oddCyc m) * p' := by
  classical
  rw [redY_eq_zero_iff] at h
  choose v hv using h
  refine ⟨SkewPolynomial.mk (SkewPolynomial.support p) v, SkewPolynomial.ext fun j => ?_⟩
  rw [← SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_monomial_mul, ite_eq_left (Nat.zero_le _),
    Function.iterate_zero_apply, Nat.sub_zero, SkewPolynomial.coeff_mk]
  split_ifs with hj
  · exact hv j
  · rw [mul_zero]
    exact SkewPolynomial.notMem_support_iff.mp hj

/-- **The `Φ`-adic primitive part.**  Every nonzero `p ∈ ℚ[X][Y; α]` factors as `Φᵗ·p°` with the
reduction of `p°` nonzero, and `t` and `p°` are determined by `p`. -/
theorem exists_primPart (m : ℕ) {p : SkewPolynomial ℚ[X]} (hp : p ≠ 0) :
    ∃ (t : ℕ) (p' : SkewPolynomial ℚ[X]),
      p = SkewPolynomial.C (oddCyc m) ^ t * p' ∧ redY m p' ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := SkewPolynomial.exists_coeff_ne_zero hp
  obtain ⟨e, y, hey, hny⟩ := exists_pow_mul_not_dvd (oddCyc_prime m) _ hj₀
  -- Induct on the `Φ`-multiplicity of the fixed nonzero coefficient `p.coeff j₀`.
  induction e generalizing p with
  | zero =>
    refine ⟨0, p, by rw [pow_zero, one_mul], ?_⟩
    intro h0
    rw [redY_eq_zero_iff] at h0
    exact hny (by simpa [hey] using h0 j₀)
  | succ e ih =>
    by_cases hzero : redY m p = 0
    · obtain ⟨p', hp'⟩ := exists_C_oddCyc_mul m hzero
      have hp'0 : p' ≠ 0 := by
        rintro rfl
        exact hp (by rw [hp', mul_zero])
      have hcoeff : SkewPolynomial.coeff p j₀
          = oddCyc m * SkewPolynomial.coeff p' j₀ := by
        rw [hp', ← SkewPolynomial.monomial_zero_left, SkewPolynomial.coeff_monomial_mul,
          ite_eq_left (Nat.zero_le _), Function.iterate_zero_apply, Nat.sub_zero]
      have hc' : SkewPolynomial.coeff p' j₀ ≠ 0 := by
        intro h0
        exact hj₀ (by rw [hcoeff, h0, mul_zero])
      have hey' : SkewPolynomial.coeff p' j₀ = oddCyc m ^ e * y :=
        mul_left_cancel₀ (oddCyc_ne_zero m) (by rw [← hcoeff, hey, pow_succ']; ring)
      obtain ⟨t, p'', hp'', hne⟩ := ih hp'0 hc' hey'
      exact ⟨t + 1, p'', by rw [hp', hp'', pow_succ', ← mul_assoc], hne⟩
    · exact ⟨0, p, by rw [pow_zero, one_mul], hzero⟩

/-- Uniqueness of the primitive-part decomposition. -/
theorem primPart_unique (m : ℕ) {e t : ℕ} {u v : SkewPolynomial ℚ[X]}
    (h : SkewPolynomial.C (oddCyc m) ^ e * u = SkewPolynomial.C (oddCyc m) ^ t * v)
    (hu : redY m u ≠ 0) (hv : redY m v ≠ 0) : e = t ∧ u = v := by
  have hC : (SkewPolynomial.C (oddCyc m) : SkewPolynomial ℚ[X]) ≠ 0 := by
    simpa using oddCyc_ne_zero m
  have key : ∀ (a b : ℕ) (x z : SkewPolynomial ℚ[X]), a ≤ b →
      SkewPolynomial.C (oddCyc m) ^ a * x = SkewPolynomial.C (oddCyc m) ^ b * z →
      redY m x ≠ 0 → a = b ∧ x = z := by
    intro a b x z hab heq hx
    obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
    rw [pow_add, mul_assoc] at heq
    have hxz : x = SkewPolynomial.C (oddCyc m) ^ c * z :=
      mul_left_cancel₀ (pow_ne_zero a hC) heq
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact ⟨by omega, by rw [hxz, pow_zero, one_mul]⟩
    · exfalso
      apply hx
      rw [hxz, map_mul, map_pow, redY_C, cycRes_oddCyc]
      simp [zero_pow (by omega : c ≠ 0)]
  rcases le_total e t with hle | hle
  · exact key e t u v hle h hu
  · obtain ⟨h1, h2⟩ := key t e v u hle h.symm hv
    exact ⟨h1.symm, h2.symm⟩

end DartLean
