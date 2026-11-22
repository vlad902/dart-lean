module

public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.OreExtension.DifferentialPolynomialSimple
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DartLean

universe u

namespace DiffPoly

/-! # Coefficientwise derivations, simplicity over a commutative `d`-simple domain, non-Bezout

For `k[x; d]` (`DartLean.DiffPoly`):

* `coeffRingDeriv D hD`: a derivation `D` of `k` commuting with `d` extends to `k[x; d]`
  coefficientwise (`D (C a) = C (D a)`, `D x = 0`).  Built from the universal property
  (`DiffPoly.lift`) into the trivial square-zero extension `R ⊕ R`.
* `isSimpleRing_of_comm`: for `k` a commutative domain of characteristic `0` with `d ≠ 0` and
  no nonzero proper `d`-stable ideal, `k[x; d]` is simple.  (E.g. `A₁(K) = K[q][p; ∂_q]`.)
* `not_isBezout_of`: if `k` has no zero divisors and `p ∈ k` is a nonzero `d`-constant with no
  left inverse, then the left ideal `R p + R x` is not principal, so `k[x; d]` is not left Bezout.
-/

variable {k : Type u} [Ring k] {d : RingDerivation k}

theorem coeff_add_eq (f g : DiffPoly d) (n : ℕ) : coeff d (f + g) n = coeff d f n + coeff d g n :=
  rfl

theorem coeff_sub_eq (f g : DiffPoly d) (n : ℕ) : coeff d (f - g) n = coeff d f n - coeff d g n :=
  rfl

theorem coeff_zero_eq (n : ℕ) : coeff d (0 : DiffPoly d) n = 0 := rfl

theorem coeff_one_zero : coeff d (1 : DiffPoly d) 0 = 1 := by
  rw [one_def, coeff_monomial, ite_eq_left rfl]

/-- Induction over the left `k`-basis `xⁿ`. -/
theorem induction_on' {P : DiffPoly d → Prop} (f : DiffPoly d) (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g)) (hmon : ∀ (n : ℕ) (a : k), P (C d a * X d ^ n)) :
    P f :=
  Finsupp.induction_linear (motive := fun g : ℕ →₀ k => P g) f h0 hadd fun n a => by
    have := hmon n a
    rwa [← monomial_eq] at this

/-- An element of degree `≤ 0` is a constant. -/
theorem eq_C_of_degLe_zero {f : DiffPoly d} (hf : DegLe d f 0) : f = C d (coeff d f 0) := by
  refine sub_eq_zero.mp (eq_zero_of_suppLe_zero (suppLe_sub hf (degLe_C (d := d) _)) ?_)
  change coeff d f 0 - coeff d (C d (coeff d f 0)) 0 = 0
  rw [coeff_C, ite_eq_left rfl, sub_self]

theorem coeff_mul_X_zero (f : DiffPoly d) : coeff d (f * X d) 0 = 0 := by
  induction f using induction_on' with
  | h0 => rw [zero_mul]; rfl
  | hadd f g hf hg => rw [add_mul, coeff_add_eq, hf, hg, add_zero]
  | hmon n a =>
    rw [mul_assoc, ← pow_succ, ← monomial_eq, coeff_monomial, ite_eq_right (by omega)]

theorem coeff_mul_C_zero_of {c : k} (hc : d c = 0) (f : DiffPoly d) :
    coeff d (f * C d c) 0 = coeff d f 0 * c := by
  have hXc : Commute (X d) (C d c) := by
    rw [Commute, SemiconjBy, X_mul_C, hc, map_zero, add_zero]
  induction f using induction_on' with
  | h0 => rw [zero_mul, coeff_zero_eq, zero_mul]
  | hadd f g hf hg => rw [add_mul, coeff_add_eq, hf, hg, coeff_add_eq, add_mul]
  | hmon n a =>
    rw [mul_assoc, (hXc.pow_left n).eq, ← mul_assoc, ← map_mul, ← monomial_eq, ← monomial_eq,
      coeff_monomial, coeff_monomial]
    split_ifs <;> simp

/-! ### The coefficientwise derivation -/

section CoeffDeriv

variable (D : RingDerivation k) (hD : ∀ a, d (D a) = D (d a))

/-- `a ↦ (C a, C (D a))` into the trivial square-zero extension. -/
noncomputable def coeffLiftC : k →+* TrivSqZeroExt (DiffPoly d) (DiffPoly d) where
  toFun a := TrivSqZeroExt.inl (C d a) + TrivSqZeroExt.inr (C d (D a))
  map_one' := by
    ext
    · simp [-C_apply]
    · simp [-C_apply]
  map_mul' a b := by
    ext
    · simp [-C_apply]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, zero_add, add_zero, smul_eq_mul, op_smul_eq_mul,
        D.leibniz, map_add, map_mul]
      abel
  map_zero' := by ext <;> simp [-C_apply]
  map_add' a b := by ext <;> simp [-C_apply, add_add_add_comm]

include hD in
theorem coeffLiftC_hY (a : k) :
    TrivSqZeroExt.inl (X d) * coeffLiftC D a
      = coeffLiftC D a * TrivSqZeroExt.inl (X d) + coeffLiftC D (d a) := by
  ext
  · simp [-C_apply, coeffLiftC, X_mul_C]
  · simp only [coeffLiftC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul,
      op_smul_eq_mul, smul_zero, zero_add, mul_zero, X_mul_C, hD]

/-- The ring hom `f ↦ (f, D f)`. -/
noncomputable def coeffLift : DiffPoly d →+* TrivSqZeroExt (DiffPoly d) (DiffPoly d) :=
  lift (coeffLiftC D) (TrivSqZeroExt.inl (X d)) (coeffLiftC_hY D hD)

theorem fst_coeffLift (f : DiffPoly d) : (coeffLift D hD f).fst = f := by
  let fstH : TrivSqZeroExt (DiffPoly d) (DiffPoly d) →+* DiffPoly d :=
    { toFun := TrivSqZeroExt.fst
      map_one' := TrivSqZeroExt.fst_one
      map_mul' := TrivSqZeroExt.fst_mul
      map_zero' := TrivSqZeroExt.fst_zero
      map_add' := TrivSqZeroExt.fst_add }
  have h : fstH.comp (coeffLift D hD) = RingHom.id _ := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp [-C_apply, fstH, coeffLift, coeffLiftC]
    · simp [-C_apply, fstH, coeffLift]
  exact congrArg (fun φ : DiffPoly d →+* DiffPoly d => φ f) h

/-- **The coefficientwise derivation** of `k[x; d]` extending a derivation `D` of `k` that
commutes with `d`: `D (C a) = C (D a)`, `D x = 0`. -/
noncomputable def coeffRingDeriv : RingDerivation (DiffPoly d) where
  toFun f := (coeffLift D hD f).snd
  map_add' f g := by rw [map_add]; rfl
  leibniz' f g := by
    rw [map_mul, TrivSqZeroExt.snd_mul, fst_coeffLift, fst_coeffLift, smul_eq_mul,
      op_smul_eq_mul, add_comm]

theorem coeffRingDeriv_C (a : k) : coeffRingDeriv D hD (C d a) = C d (D a) := by
  change (coeffLift D hD (C d a)).snd = _
  simp [-C_apply, coeffLift, coeffLiftC]

theorem coeffRingDeriv_X : coeffRingDeriv D hD (X d) = 0 := by
  change (coeffLift D hD (X d)).snd = _
  simp [coeffLift]

end CoeffDeriv

/-! ### Simplicity over a commutative `d`-simple domain -/

/-- **`k[x; d]` is simple** for `k` a commutative domain of characteristic `0`, `d ≠ 0`, with no
nonzero proper `d`-stable ideal.

A nonzero ideal `I` has an element `f` of least degree `n`; `f · C b − C b · f ∈ I` has degree `< n`
(commutativity of `k`), hence vanishes, and its `xⁿ⁻¹`-coefficient is `n · lc f · d b`.  Choosing
`d b ≠ 0` forces `n = 0`, so `I ∩ k` is a nonzero `d`-stable ideal of `k`, hence all of `k`. -/
theorem isSimpleRing_of_comm {k : Type u} [CommRing k] [IsDomain k] [CharZero k]
    (d : RingDerivation k) (hd : ∃ b, d b ≠ 0)
    (hstable : ∀ J : Ideal k, J ≠ ⊥ → (∀ a ∈ J, d a ∈ J) → J = ⊤) :
    IsSimpleRing (DiffPoly d) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n, ∃ f, f ∈ I ∧ f ≠ 0 ∧ DegLe d f n := by
    obtain ⟨n, hn, -⟩ := exists_degLe_coeff_ne_zero hx0'
    exact ⟨n, x, hxI, hx0', hn⟩
  obtain ⟨f, hfI, hf0, hfdeg⟩ := Nat.find_spec hex
  have hmin : ∀ h ∈ I, h ≠ 0 → ∀ m, DegLe d h m → Nat.find hex ≤ m :=
    fun h hhI hh0 m hm => Nat.find_min' hex ⟨h, hhI, hh0, hm⟩
  set n := Nat.find hex with hn
  clear_value n
  have hlc : coeff d f n ≠ 0 := by
    intro hc
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact hf0 (eq_zero_of_suppLe_zero hfdeg hc)
    · have hdeg' : DegLe d f (n - 1) := by
        intro j hj
        rcases eq_or_ne j n with rfl | hne
        · exact hc
        · exact hfdeg j (by omega)
      have := hmin f hfI hf0 (n - 1) hdeg'
      omega
  -- step A: `n = 0`
  have hn0 : n = 0 := by
    by_contra hne
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, hb⟩ := hd
    have hdegL : DegLe d (f * C d b) (m + 1) := by
      simpa using degLe_mul hfdeg (degLe_C (d := d) b)
    have hdegR : DegLe d (C d b * f) (m + 1) := by
      simpa using degLe_mul (degLe_C (d := d) b) hfdeg
    have htopL : coeff d (f * C d b) (m + 1) = coeff d f (m + 1) * b := by
      have h := coeff_mul_top hfdeg (degLe_C (d := d) b)
      rw [Nat.add_zero] at h
      rw [h, coeff_C, ite_eq_left rfl]
    have hcomm : f * C d b = C d b * f := by
      have hmem : f * C d b - C d b * f ∈ I :=
        I.sub_mem (I.mul_mem_right _ _ hfI) (I.mul_mem_left _ _ hfI)
      have hdeg : DegLe d (f * C d b - C d b * f) m := by
        intro j hj
        change coeff d (f * C d b - C d b * f) j = 0
        rcases eq_or_ne j (m + 1) with rfl | hne
        · rw [coeff_sub_eq, htopL, coeff_C_mul, mul_comm, sub_self]
        · exact suppLe_sub hdegL hdegR j (by omega)
      by_contra hne0
      have := hmin _ hmem (sub_ne_zero.mpr hne0) m hdeg
      omega
    -- the `xᵐ`-coefficient
    set lc := coeff d f (m + 1)
    set g := f - C d lc * X d ^ (m + 1) with hg
    have hXtop : coeff d (X d ^ (m + 1) : DiffPoly d) (m + 1) = 1 := coeff_X_pow_self _
    have hXpred : coeff d (X d ^ (m + 1) : DiffPoly d) m = 0 := by
      rw [X_pow, coeff_monomial, ite_eq_right (by omega)]
    have hCX : ∀ j, coeff d (C d lc * X d ^ (m + 1)) j = lc * coeff d (X d ^ (m + 1)) j :=
      fun j => coeff_C_mul _ _ _
    have hlow : DegLe d g m := by
      intro j hj
      change coeff d (f - C d lc * X d ^ (m + 1)) j = 0
      rw [coeff_sub_eq, hCX]
      rcases eq_or_ne j (m + 1) with rfl | hne
      · rw [hXtop, mul_one, sub_self]
      · rw [degLe_iff.mp hfdeg j (by omega), degLe_iff.mp (degLe_X_pow (d := d) (m + 1)) j (by omega),
          mul_zero, sub_zero]
    have hgm : coeff d g m = coeff d f m := by
      rw [hg, coeff_sub_eq, hCX, hXpred, mul_zero, sub_zero]
    have hL : coeff d (f * C d b) m = lc * ((m + 1) • d b) + coeff d f m * b := by
      have hsplit : f * C d b = C d lc * (X d ^ (m + 1) * C d b) + g * C d b := by
        rw [hg]; noncomm_ring
      have h2 : coeff d (g * C d b) m = coeff d g m * b := by
        have h := coeff_mul_top hlow (degLe_C (d := d) b)
        rw [Nat.add_zero] at h
        rw [h, coeff_C, ite_eq_left rfl]
      rw [hsplit, coeff_add_eq, coeff_C_mul, coeff_X_pow_mul_C_pred, h2, hgm]
    have hR : coeff d (C d b * f) m = b * coeff d f m := coeff_C_mul _ _ _
    have key : lc * ((m + 1) • d b) = 0 := by
      have := hL
      rw [hcomm, hR, mul_comm b] at this
      linear_combination -this
    rw [nsmul_eq_mul] at key
    rcases mul_eq_zero.mp key with h | h
    · exact hlc h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) h'
      · exact hb h'
  subst hn0
  have hfC : f = C d (coeff d f 0) := eq_C_of_degLe_zero hfdeg
  let J : Ideal k :=
    { carrier := {a | C d a ∈ I}
      add_mem' := fun {a b} ha hb => by
        change C d (a + b) ∈ I
        rw [map_add]; exact I.add_mem ha hb
      zero_mem' := by
        change C d 0 ∈ I
        rw [map_zero]; exact I.zero_mem
      smul_mem' := fun c a ha => by
        change C d (c * a) ∈ I
        rw [map_mul]; exact I.mul_mem_left _ _ ha }
  have hJ0 : J ≠ ⊥ := by
    intro hJ
    have hmem : coeff d f 0 ∈ J := by
      change C d (coeff d f 0) ∈ I
      rw [← hfC]; exact hfI
    rw [hJ, Ideal.mem_bot] at hmem
    exact hf0 (by rw [hfC, hmem, map_zero])
  have hJd : ∀ a ∈ J, d a ∈ J := fun a ha => by
    change C d (d a) ∈ I
    have ha' : C d a ∈ I := ha
    have : C d (d a) = X d * C d a - C d a * X d := by rw [X_mul_C]; abel
    rw [this]
    exact I.sub_mem (I.mul_mem_left _ _ ha') (I.mul_mem_right _ _ ha')
  have h1 : (1 : k) ∈ J := by rw [hstable J hJ0 hJd]; trivial
  have : C d (1 : k) ∈ I := h1
  rwa [map_one] at this

/-! ### Not left Bezout -/

/-- **`k[x; d]` is not left Bezout** when `k` has no zero divisors and has a nonzero `d`-constant
`p` with no left inverse: `R p + R x` is not principal.  A generator `h` has degree `0` (it divides
`p`), and `x = β h` forces `lc β · h = 1`, so `1 = a p + b x`; the constant term then gives
`(coeff a 0) p = 1`. -/
theorem not_isBezout_of [NoZeroDivisors k] {p : k} (hp0 : p ≠ 0) (hpd : d p = 0)
    (hpu : ∀ a : k, a * p ≠ 1) : ¬ IsBezout (DiffPoly d) := by
  classical
  intro hB
  have : Nontrivial k := ⟨⟨p, 0, hp0⟩⟩
  set I : Ideal (DiffPoly d) := Ideal.span {C d p, X d} with hIdef
  obtain ⟨h, hh⟩ := (IsBezout.isPrincipal_of_FG I ⟨{C d p, X d}, by simp [hIdef]⟩).principal
  have hh' : I = Ideal.span {h} := hh
  have hCp : C d p ∈ I := Ideal.subset_span (by simp)
  have hX : X d ∈ I := Ideal.subset_span (by simp)
  rw [hh', Ideal.mem_span_singleton'] at hCp hX
  obtain ⟨α, hα⟩ := hCp
  obtain ⟨β, hβ⟩ := hX
  have hCp0 : C d p ≠ 0 := fun hc => hp0 (C_injective d (by rw [hc, map_zero]))
  have hα0 : α ≠ 0 := by rintro rfl; rw [zero_mul] at hα; exact hCp0 hα.symm
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hα; exact hCp0 hα.symm
  obtain ⟨M, hM, hM0⟩ := exists_degLe_coeff_ne_zero hα0
  obtain ⟨m, hm, hm0⟩ := exists_degLe_coeff_ne_zero hh0
  have hm' : m = 0 := by
    have key := coeff_mul_top hM hm
    rw [hα] at key
    by_contra hne
    rw [degLe_iff.mp (degLe_C (d := d) p) (M + m) (by omega)] at key
    exact mul_ne_zero hM0 hm0 key.symm
  subst hm'
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_mul] at hβ; exact X_ne_zero hβ.symm
  obtain ⟨N, hN, hN0⟩ := exists_degLe_coeff_ne_zero hβ0
  have key := coeff_mul_top hN hm
  rw [hβ, Nat.add_zero] at key
  have hXN : coeff d (X d) N = if 1 = N then 1 else 0 := coeff_monomial d 1 N 1
  have hN1 : N = 1 := by
    by_contra hne
    rw [hXN, ite_eq_right (Ne.symm hne)] at key
    exact mul_ne_zero hN0 hm0 key.symm
  subst hN1
  rw [hXN, ite_eq_left rfl] at key
  have h1 : (1 : DiffPoly d) ∈ I := by
    rw [hh', Ideal.mem_span_singleton']
    refine ⟨C d (coeff d β 1), ?_⟩
    rw [eq_C_of_degLe_zero hm, ← map_mul, ← key, map_one]
  rw [hIdef, Ideal.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  have := congrArg (fun f => coeff d f 0) hab
  simp only [coeff_add_eq, coeff_mul_C_zero_of hpd, coeff_mul_X_zero, add_zero,
    coeff_one_zero] at this
  exact hpu _ this

/-! ### The left ideal `R p + R x` and the left kernel of `(x, p)ᵀ` -/

/-- `1 ∉ R p + R x` when the `d`-constant `p` has no left inverse in `k`. -/
theorem mul_C_add_mul_X_ne_one {p : k} (hpd : d p = 0) (hpu : ∀ a : k, a * p ≠ 1)
    (a b : DiffPoly d) : a * C d p + b * X d ≠ 1 := by
  intro hab
  have := congrArg (fun f => coeff d f 0) hab
  simp only [coeff_add_eq, coeff_mul_C_zero_of hpd, coeff_mul_X_zero, add_zero,
    coeff_one_zero] at this
  exact hpu _ this

theorem coeff_mul_X_succ (f : DiffPoly d) (i : ℕ) : coeff d (f * X d) (i + 1) = coeff d f i := by
  induction f using induction_on' with
  | h0 => rw [zero_mul]; rfl
  | hadd f g hf hg => rw [add_mul, coeff_add_eq, hf, hg, coeff_add_eq]
  | hmon n a =>
    rw [mul_assoc, ← pow_succ, ← monomial_eq, ← monomial_eq, coeff_monomial, coeff_monomial]
    simp

theorem coeff_mul_C_of {c : k} (hc : d c = 0) (f : DiffPoly d) (i : ℕ) :
    coeff d (f * C d c) i = coeff d f i * c := by
  have hXc : Commute (X d) (C d c) := by
    rw [Commute, SemiconjBy, X_mul_C, hc, map_zero, add_zero]
  induction f using induction_on' with
  | h0 => rw [zero_mul, coeff_zero_eq, zero_mul]
  | hadd f g hf hg => rw [add_mul, coeff_add_eq, hf, hg, coeff_add_eq, add_mul]
  | hmon n a =>
    rw [mul_assoc, (hXc.pow_left n).eq, ← mul_assoc, ← map_mul, ← monomial_eq, ← monomial_eq,
      coeff_monomial, coeff_monomial]
    split_ifs <;> simp

theorem ext_coeff {f g : DiffPoly d} (h : ∀ i, coeff d f i = coeff d g i) : f = g :=
  Finsupp.ext h

/-- An element with zero constant term is a left multiple of `x`. -/
theorem exists_eq_mul_X {f : DiffPoly d} (hf : coeff d f 0 = 0) : ∃ s, f = s * X d := by
  let s : DiffPoly d := Finsupp.comapDomain Nat.succ (show ℕ →₀ k from f)
    Nat.succ_injective.injOn
  refine ⟨s, ext_coeff fun i => ?_⟩
  rcases i with _ | i
  · rw [hf, coeff_mul_X_zero]
  · rw [coeff_mul_X_succ]; rfl

/-- **The left kernel of `(x, C c)ᵀ`** for a nonzero `d`-constant `c` (no zero divisors in `k`):
`r₁ x + r₂ c = 0` forces `(r₁, r₂) = s (−c, x)`. -/
theorem exists_of_mul_X_add_mul_C_eq_zero [NoZeroDivisors k] {c : k} (hc0 : c ≠ 0)
    (hc : d c = 0) {r₁ r₂ : DiffPoly d} (h : r₁ * X d + r₂ * C d c = 0) :
    ∃ s, r₂ = s * X d ∧ r₁ = -(s * C d c) := by
  have hco : ∀ i, coeff d (r₁ * X d) i + coeff d r₂ i * c = 0 := fun i => by
    rw [← coeff_mul_C_of hc, ← coeff_add_eq, h]; rfl
  have h0 : coeff d r₂ 0 = 0 := by
    have := hco 0
    rw [coeff_mul_X_zero, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hc0
  obtain ⟨s, hs⟩ := exists_eq_mul_X h0
  refine ⟨s, hs, ext_coeff fun i => ?_⟩
  have := hco (i + 1)
  rw [coeff_mul_X_succ, hs, coeff_mul_X_succ] at this
  change coeff d r₁ i = -coeff d (s * C d c) i
  rw [coeff_mul_C_of hc]
  exact eq_neg_of_add_eq_zero_left this

end DiffPoly

end DartLean
