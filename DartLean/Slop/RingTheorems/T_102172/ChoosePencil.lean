module

public import DartLean.Slop.RingTheorems.T_101512.KrullSections
public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Derivation.Basic
public import DartLean.Slop.Excellence.CompleteLocalDomains

@[expose] public section

/-! # Squarefree pencils on the complete surface -/

section

/-! ## Avoiding multiple zeros in a linear pencil

A derivation puts every potential multiple zero of the pencil in the support of
a single nonzero element. A family of parameter values with distinct residues
then avoids the finitely many bad values. -/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing Polynomial

variable {T : Type*} [CommRing T]

/-- A multiple zero of a shifted numerator forces the numerator of the
derivative of the unshifted ratio to vanish modulo the prime. -/
theorem critical_mem_of_pencil_square (D : Derivation ℤ T T) (P : KrullSections.HeightOne T)
    {a b c : T} (hc : D c = 0)
    (h : algebraMap T (KrullSections.Loc P) (a + c * b) ∈ maximalIdeal (KrullSections.Loc P) ^ 2) :
    b * D a - a * D b ∈ P.val := by
  have hx : a + c * b ∈ P.val :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
      (Ideal.pow_le_self (by decide : 2 ≠ 0) h)
  have hd : D (a + c * b) ∈ P.val :=
    not_not.mp (fun hn => Derivation.algebraMap_notMem_maximalIdeal_sq D hn h)
  have he : b * D a - a * D b = b * D (a + c * b) - (a + c * b) * D b := by
    simp [D.leibniz, hc, smul_eq_mul]
    ring
  rw [he]
  exact P.val.sub_mem (P.val.mul_mem_left _ hd) (P.val.mul_mem_right _ hx)

/-- The bad parameters at any one prime are a subsingleton when their residues
are distinct and the pencil direction is a unit there. -/
theorem badPencil_subsingleton (P : KrullSections.HeightOne T)
    {a b : T} (hb : b ∉ P.val) {C : Set T}
    (hC : Set.InjOn (Ideal.Quotient.mk P.val) C) :
    {c ∈ C | a + c * b ∈ P.val}.Subsingleton := by
  intro c hc d hd
  refine hC hc.1 hd.1 ?_
  have hsub : (c - d) * b ∈ P.val := by
    convert P.val.sub_mem hc.2 hd.2 using 1
    ring
  exact Ideal.Quotient.eq.mpr ((P.property.1.mem_or_mem hsub).resolve_right hb)

/-- Restricting bad parameters to a finite set of primes makes the total bad set
finite whenever each prime admits only finitely many bad parameters. -/
private theorem finite_bad_parameters [IsDomain T] (hT : IsKrullDomainPred T)
    {t : T} (ht : t ≠ 0) {C : Set T}
    (U : Set (KrullSections.HeightOne T)) (bad : KrullSections.HeightOne T → T → Prop)
    (hcrit : ∀ P ∈ U, ∀ c ∈ C, bad P c → t ∈ P.val)
    (hfin : ∀ P ∈ U, {c ∈ C | bad P c}.Finite) :
    {c ∈ C | ∃ P ∈ U, bad P c}.Finite := by
  let H := {P : KrullSections.HeightOne T | t ∈ P.val}
  have hH : H.Finite :=
    (hT.2.2 _ ht).preimage (Subtype.val_injective.injOn) |>.subset fun P hP =>
      ⟨P.property.1, P.property.2, hP⟩
  let G := H ∩ U
  have hG : G.Finite := hH.inter_of_left _
  apply (hG.biUnion fun P hP => hfin P hP.2).subset
  rintro c ⟨hc, P, hP, hbad⟩
  exact Set.mem_biUnion ⟨hcrit P hP c hc hbad, hP⟩ ⟨hc, hbad⟩

/-- Only finitely many shifts produce a multiple zero at an included prime,
assuming the parameters have distinct residues at each such prime. -/
theorem finite_bad_linear_pencil [IsDomain T] (hT : IsKrullDomainPred T)
    (D : Derivation ℤ T T) {a b : T} (hcrit : b * D a - a * D b ≠ 0)
    {C : Set T} (hker : ∀ c ∈ C, D c = 0)
    (U : Set (KrullSections.HeightOne T))
    (hres : ∀ P ∈ U, b ∉ P.val → Set.InjOn (Ideal.Quotient.mk P.val) C) :
    {c ∈ C | ∃ P ∈ U, b ∉ P.val ∧
      algebraMap T (KrullSections.Loc P) (a + c * b) ∈ maximalIdeal (KrullSections.Loc P) ^ 2}.Finite := by
  apply finite_bad_parameters hT hcrit U
  · intro P _ c hc h
    exact critical_mem_of_pencil_square D P (hker c hc) h.2
  · intro P hP
    by_cases hbP : b ∈ P.val
    · simp [hbP]
    · apply (badPencil_subsingleton P hbP (hres P hP hbP)).finite.subset
      exact fun c ⟨hc, _, hm⟩ => ⟨hc, (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
        (Ideal.pow_le_self (by decide : 2 ≠ 0) hm)⟩

/-- A multiple zero of the cubic slope test is also a critical prime of the
underlying linear pencil, provided the denominator and 3 are units. -/
theorem critical_mem_of_pencil_cubic_square (D : Derivation ℤ T T) (P : KrullSections.HeightOne T)
    {a b c k : T} (hc : D c = 0) (hk : D k = 0) (hb : b ∉ P.val) (h3 : (3 : T) ∉ P.val)
    (h : algebraMap T (KrullSections.Loc P) (b ^ 3 + k * (a + c * b) ^ 3) ∈
      maximalIdeal (KrullSections.Loc P) ^ 2) :
    b * D a - a * D b ∈ P.val := by
  let x := a + c * b
  let f := b ^ 3 + k * x ^ 3
  have hf : f ∈ P.val :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
      (Ideal.pow_le_self (by decide : 2 ≠ 0) h)
  have hd : D f ∈ P.val :=
    not_not.mp (fun hn => Derivation.algebraMap_notMem_maximalIdeal_sq D hn h)
  have he : 3 * b ^ 2 * (b * D a - a * D b) = 3 * D x * f - x * D f := by
    simp [f, x, D.leibniz, D.leibniz_pow, hc, hk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hm := P.val.sub_mem (P.val.mul_mem_left (3 * D x) hf) (P.val.mul_mem_left x hd)
  rw [← he] at hm
  exact (P.property.1.mem_or_mem hm).resolve_left fun h' =>
    (P.property.1.mem_or_mem h').elim h3 fun h'' => hb (P.property.1.mem_of_pow_mem 2 h'')

/-- Over the residue domain a nonzero cubic has finitely many roots, so the
same critical-prime argument applies to the cubic slope test. -/
theorem finite_bad_cubic_pencil [IsDomain T] (hT : IsKrullDomainPred T)
    (D : Derivation ℤ T T) {a b k : T} (hcrit : b * D a - a * D b ≠ 0)
    {C : Set T} (hker : ∀ c ∈ C, D c = 0) (hk : D k = 0)
    (U : Set (KrullSections.HeightOne T))
    (hres : ∀ P ∈ U, b ∉ P.val → k ∉ P.val → (3 : T) ∉ P.val →
      Set.InjOn (Ideal.Quotient.mk P.val) C) :
    {c ∈ C | ∃ P ∈ U, b ∉ P.val ∧ k ∉ P.val ∧ (3 : T) ∉ P.val ∧
      algebraMap T (KrullSections.Loc P) (b ^ 3 + k * (a + c * b) ^ 3) ∈
        maximalIdeal (KrullSections.Loc P) ^ 2}.Finite := by
  apply finite_bad_parameters hT hcrit U
  · rintro P _ c hc ⟨hb, _, h3, hm⟩
    exact critical_mem_of_pencil_cubic_square D P (hker c hc) hk hb h3 hm
  · intro P hP
    let π := Ideal.Quotient.mk P.val
    by_cases hh : b ∉ P.val ∧ k ∉ P.val ∧ (3 : T) ∉ P.val
    · let f : (T ⧸ P.val)[X] := Polynomial.C (π b ^ 3) + Polynomial.C (π k) *
        (Polynomial.C (π a) + Polynomial.X * Polynomial.C (π b)) ^ 3
      have hb0 : π b ≠ 0 := fun h => hh.1 (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have hk0 : π k ≠ 0 := fun h => hh.2.1 (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have hlin : (Polynomial.C (π a) + Polynomial.X * Polynomial.C (π b)).natDegree = 1 := by
        have hx := Polynomial.natDegree_X_mul (Polynomial.C_ne_zero.mpr hb0)
        rw [Polynomial.natDegree_C, zero_add] at hx
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, hx]
        rw [Polynomial.natDegree_C, hx]
        decide
      have hcube : (Polynomial.C (π k) *
          (Polynomial.C (π a) + Polynomial.X * Polynomial.C (π b)) ^ 3).natDegree = 3 := by
        rw [Polynomial.natDegree_C_mul hk0, Polynomial.natDegree_pow, hlin, mul_one]
      have hdeg : f.natDegree = 3 := by
        rw [show f = _ from rfl, Polynomial.natDegree_add_eq_right_of_natDegree_lt, hcube]
        rw [Polynomial.natDegree_C, hcube]
        decide
      have hf : f ≠ 0 := fun hz => by simp [hz] at hdeg
      apply Set.Finite.of_finite_image (f := π)
      · apply (Polynomial.finite_setOfPred_isRoot hf).subset
        rintro _ ⟨c, ⟨_, _, _, _, hc⟩, rfl⟩
        have hm : b ^ 3 + k * (a + c * b) ^ 3 ∈ P.val :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
            (Ideal.pow_le_self (by decide : 2 ≠ 0) hc)
        change f.eval (π c) = 0
        simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, ← map_mul, ← map_pow, ← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
      · exact (hres P hP hh.1 hh.2.1 hh.2.2).mono fun _ h => h.1
    · apply Set.finite_empty.subset
      exact fun _ h => (hh ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩).elim

section Multipliers

variable {A : Type*} [CommRing A] [IsDomain T] [IsLocalRing T]
  (f : A →+* T) (D : Derivation ℤ T T)

/-- A unit from the source with nonzero derivative can be chosen by adding one
when the initial element lies in the maximal ideal. In mixed characteristic
one may take 1 + p*z, which is one at every prime containing the residue
characteristic. -/
theorem exists_unit_mul_derivative {z : A} (hz : D (f z) ≠ 0) {p : ℕ}
    (hp : (p : T) ∈ maximalIdeal T → (p : T) ≠ 0) :
    ∃ u : A, IsUnit (f u) ∧ D (f u) ≠ 0 ∧
      ∀ P : Ideal T, (p : T) ∈ P → P ≠ ⊤ → f u - 1 ∈ P := by
  by_cases hm : (p : T) ∈ maximalIdeal T
  · have h := hp hm
    refine ⟨1 + p * z, ?_, ?_, ?_⟩
    · rw [map_add, map_one, map_mul, map_natCast, ← IsLocalRing.notMem_maximalIdeal]
      intro h1
      have hh := (maximalIdeal T).sub_mem h1 ((maximalIdeal T).mul_mem_right (f z) hm)
      simp at hh
    · rw [map_add, map_one, map_mul, map_natCast, map_add, D.map_one_eq_zero, zero_add,
        D.leibniz, D.map_natCast, smul_zero, add_zero, smul_eq_mul]
      exact mul_ne_zero h hz
    · intro P hP _
      simpa using P.mul_mem_right (f z) hP
  · have hn (P : Ideal T) (hP : (p : T) ∈ P) (hPt : P ≠ ⊤) : False :=
      hm (IsLocalRing.le_maximalIdeal hPt hP)
    by_cases h : IsUnit (f z)
    · exact ⟨z, h, hz, fun P hP hPt => (hn P hP hPt).elim⟩
    · refine ⟨1 + z, ?_, by simpa using hz, fun P hP hPt => (hn P hP hPt).elim⟩
      rw [map_add, map_one, ← IsLocalRing.notMem_maximalIdeal]
      intro hs
      have hh := (maximalIdeal T).sub_mem hs ((mem_maximalIdeal (f z)).mpr h)
      simp at hh

omit [IsLocalRing T] in
/-- Multiplication by a unit with nonzero derivative makes the numerator of
the derivative of a nonzero ratio nonzero whenever needed. -/
theorem exists_critical_multiplier {a b u : A} (ha : f a ≠ 0) (hb : f b ≠ 0)
    (hu : IsUnit (f u)) (hDu : D (f u) ≠ 0) :
    ∃ m ∈ ({1, u} : Set A), IsUnit (f m) ∧
      f b * D (f (m * a)) - f (m * a) * D (f b) ≠ 0 := by
  by_cases h : f b * D (f a) - f a * D (f b) = 0
  · refine ⟨u, by simp, hu, ?_⟩
    have he : f b * D (f (u * a)) - f (u * a) * D (f b) =
        f u * (f b * D (f a) - f a * D (f b)) + f b * f a * D (f u) := by
      simp only [map_mul, D.leibniz, smul_eq_mul]
      ring
    rw [he, h, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero hb ha) hDu
  · exact ⟨1, by simp, by simp, by simpa using h⟩

end Multipliers

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Residues for choosing a pencil on the transverse surface -/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing

section Powers

variable {A T : Type*} [CommRing A] [CommRing T] [IsLocalRing A] [IsLocalRing T]
  (f : A →+* T)

/-- A parameter that is a nonunit of the original ring but a unit on the surface
has pairwise distinct powers in the surface residue field when the contracted
maximal ideal is prime. -/
theorem injective_residue_pow (q : Ideal A) [q.IsPrime]
    (hq : (maximalIdeal T).comap f = q) {y : A} (hyq : y ∉ q) (hym : y ∈ maximalIdeal A) :
    Function.Injective (fun n : ℕ => residue T (f (y ^ n))) := by
  let π := Ideal.Quotient.mk q
  have H (i j : ℕ) (hij : i < j) : residue T (f (y ^ i)) ≠ residue T (f (y ^ j)) := by
    intro he
    have hh : π (y ^ i) = π (y ^ j) := by
      apply Ideal.Quotient.eq.mpr
      rw [← hq]
      change f (y ^ i - y ^ j) ∈ maximalIdeal T
      rw [map_sub]
      exact Ideal.Quotient.eq.mp he
    have hπy : π y ≠ 0 := fun h => hyq (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
    rw [hk, map_pow, map_pow, Nat.add_assoc, pow_add, pow_succ (π y) k] at hh
    have hy1 : (1 : A ⧸ q) = π y ^ k * π y :=
      mul_left_cancel₀ (pow_ne_zero i hπy) (by rwa [mul_one])
    let ρ := Ideal.Quotient.lift q (residue A) fun x hx => by
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (IsLocalRing.le_maximalIdeal
        (Ideal.IsPrime.ne_top ‹q.IsPrime›) hx)
    have hy0 : ρ (π y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hym
    have hz := congrArg ρ hy1
    rw [map_one, map_mul, hy0, mul_zero] at hz
    exact one_ne_zero hz
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (H i j hij h).elim
  · rfl
  · exact (H j i hji h.symm).elim

/-- Distinct residues in the residue field remain distinct modulo any prime. -/
theorem injective_quotient_of_residue (P : KrullSections.HeightOne T) {α : Type*} {a : α → T}
    (h : Function.Injective ((residue T) ∘ a)) :
    Function.Injective ((Ideal.Quotient.mk P.val) ∘ a) := by
  intro i j he
  apply h
  exact Ideal.Quotient.eq.mpr
    (IsLocalRing.le_maximalIdeal P.property.1.ne_top (Ideal.Quotient.eq.mp he))

end Powers

section Characteristic

variable {T : Type*} [CommRing T] [IsDomain T] [IsLocalRing T]

omit [IsDomain T] in
/-- A nonzero integer cannot vanish at a nonvertical prime of a local domain
of characteristic zero. -/
theorem charZero_quotient_of_notMem_residueChar (P : KrullSections.HeightOne T)
    (h : ((ringChar (ResidueField T) : ℕ) : T) ∉ P.val) :
    CharZero (T ⧸ P.val) := by
  let R := T ⧸ P.val
  let p := ringChar R
  let : CharP R p := ringChar.charP R
  rcases CharP.char_is_prime_or_zero R p with hp | hp
  · have hpm : (p : T) ∈ maximalIdeal T := IsLocalRing.le_maximalIdeal P.property.1.ne_top
      (Ideal.Quotient.eq_zero_iff_mem.mp (by exact CharP.cast_eq_zero R p))
    have hdvd : ringChar (ResidueField T) ∣ p :=
      ringChar.dvd (Ideal.Quotient.eq_zero_iff_mem.mpr hpm)
    rcases (Nat.dvd_prime hp).mp hdvd with hd | hd
    · exact (CharP.ringChar_ne_one (R := ResidueField T) hd).elim
    · exact (h (hd.symm ▸ (Ideal.Quotient.eq_zero_iff_mem.mp (by exact CharP.cast_eq_zero R p)))).elim
  · let : CharP R 0 := hp ▸ (ringChar.charP R)
    exact CharP.charP_to_charZero R

end Characteristic

section Shifts

variable {A T : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsLocalRing T]
  (f : A →+* T) (D : Derivation ℤ T T)

/-- Infinitely many shifts that fix the vertical residues and have pairwise
different residues outside them. -/
structure PencilShifts where
  verticalChar : ℕ
  char_nonzero : (verticalChar : T) ≠ 0
  seq : ℕ → A
  inj : Function.Injective (f ∘ seq)
  kills : ∀ n, D (f (seq n)) = 0
  zero_vertical : ∀ (P : KrullSections.HeightOne T), (verticalChar : T) ∈ P.val →
    ∀ n, f (seq n) ∈ P.val
  distinct : ∀ (P : KrullSections.HeightOne T), (verticalChar : T) ∉ P.val →
    Function.Injective (Ideal.Quotient.mk P.val ∘ f ∘ seq)
  two_vertical : CharZero T → ∀ P : KrullSections.HeightOne T, (2 : T) ∈ P.val →
    (verticalChar : T) ∈ P.val
  vertical_over_two : ¬ IsUnit (2 : T) → ∀ P : KrullSections.HeightOne T,
    (verticalChar : T) ∈ P.val → (2 : T) ∈ P.val

/-- In characteristic zero use integer multiples of the residue characteristic.
In positive characteristic use characteristic powers of the given unit, whose
residue has infinite multiplicative order. -/
theorem exists_pencilShifts {y : A}
    (hy : Function.Injective (fun n : ℕ => residue T (f (y ^ n)))) :
    Nonempty (PencilShifts f D) := by
  let p := ringChar T
  let : CharP T p := ringChar.charP T
  rcases CharP.char_is_prime_or_zero T p with hp | hp
  · have hinj (P : KrullSections.HeightOne T) :
        Function.Injective (Ideal.Quotient.mk P.val ∘ f ∘ (fun n : ℕ => y ^ (p * n))) := by
      intro i j h
      have hh := injective_quotient_of_residue P hy h
      exact Nat.eq_of_mul_eq_mul_left hp.pos hh
    refine ⟨{ verticalChar := 1
              char_nonzero := by norm_num
              seq := fun n => y ^ (p * n)
              inj := ?_
              kills := ?_
              zero_vertical := ?_
              distinct := fun P _ => hinj P
              two_vertical := ?_
              vertical_over_two := ?_ }⟩
    · intro i j h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (hy (congrArg (residue T) h))
    · intro n
      simp only [map_pow, pow_mul]
      rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul T]
      have h := Derivation.map_pow_eq_zero_of_natCast_eq_zero D (CharP.cast_eq_zero T p) (f y)
      rw [h, smul_zero, smul_zero]
    · intro P hP
      exact (P.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hP (by norm_num))).elim
    · intro hz
      let : CharZero T := hz
      exact ((Nat.cast_ne_zero.mpr hp.ne_zero) (CharP.cast_eq_zero T p)).elim
    · intro _ P hP
      exact (P.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hP (by norm_num))).elim
  · let : CharP T 0 := hp ▸ ringChar.charP T
    let : CharZero T := CharP.charP_to_charZero T
    let r := ringChar (ResidueField T)
    let k := if r = 0 then 1 else r
    have hk : k ≠ 0 := by by_cases hr : r = 0 <;> simp [k, hr]
    have hQ (P : KrullSections.HeightOne T) (hP : (k : T) ∉ P.val) :
        CharZero (T ⧸ P.val) := by
      by_cases hr : r = 0
      · let : CharP (ResidueField T) r := ringChar.charP _
        let : CharP (ResidueField T) 0 := hr ▸ (ringChar.charP _)
        let : CharZero (ResidueField T) := CharP.charP_to_charZero _
        let g := Ideal.Quotient.lift P.val (residue T) fun x hx =>
          Ideal.Quotient.eq_zero_iff_mem.mpr (IsLocalRing.le_maximalIdeal P.property.1.ne_top hx)
        refine ⟨fun i j he => Nat.cast_injective (R := ResidueField T) ?_⟩
        simpa using congrArg g he
      · exact charZero_quotient_of_notMem_residueChar P (by simpa [k, hr] using hP)
    refine ⟨{ verticalChar := k
              char_nonzero := Nat.cast_ne_zero.mpr hk
              seq := fun n => (k * n : ℕ)
              inj := ?_
              kills := ?_
              zero_vertical := ?_
              distinct := ?_
              two_vertical := ?_
              vertical_over_two := ?_ }⟩
    · intro i j he
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk)
        (Nat.cast_injective (R := T) (by simpa using he))
    · intro n
      simp
    · intro P hP n
      simpa using P.val.mul_mem_right (n : T) hP
    · intro P hP i j he
      let : CharZero (T ⧸ P.val) := hQ P hP
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk)
        (Nat.cast_injective (R := T ⧸ P.val) (by simpa using he))
    · intro _ P hP
      by_contra hn
      let : CharZero (T ⧸ P.val) := hQ P hn
      exact (show (2 : T ⧸ P.val) ≠ 0 from two_ne_zero)
        (by rw [← map_ofNat (Ideal.Quotient.mk P.val) 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hP)
    · intro h2 P hP
      have hm : (2 : T) ∈ maximalIdeal T := (mem_maximalIdeal _).mpr h2
      have hdvd : r ∣ 2 := ringChar.dvd (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      have hr : r = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
        (CharP.ringChar_ne_one (R := ResidueField T))
      simpa [k, hr] using hP

end Shifts

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Choosing the slopes of the cover on the complete surface -/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing

variable {A T : Type*} [CommRing A] [CommRing T] [IsDomain T] [IsLocalRing T]
  (f : A →+* T)

def vanishesTwice (P : KrullSections.HeightOne T) (x : T) : Prop :=
  algebraMap T (KrullSections.Loc P) x ∈ maximalIdeal (KrullSections.Loc P) ^ 2

omit [IsDomain T] [IsLocalRing T] in
private theorem mem_of_vanishesTwice {P : KrullSections.HeightOne T} {x : T}
    (h : vanishesTwice P x) : x ∈ P.val :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
    (Ideal.pow_le_self (by decide : 2 ≠ 0) h)

omit [IsLocalRing T] in
private theorem finite_heightOne_support (hT : IsKrullDomainPred T) {x : T} (hx : x ≠ 0) :
    {P : KrullSections.HeightOne T | x ∈ P.val}.Finite :=
  (hT.2.2 _ hx).preimage (Subtype.val_injective.injOn) |>.subset fun P hP =>
    ⟨P.property.1, P.property.2, hP⟩

omit [IsDomain T] [IsLocalRing T] in
private theorem notMem_of_add_mul_mem_direction {P : KrullSections.HeightOne T} {a b c : T}
    (ha : a ∉ P.val) (hb : b ∈ P.val) : a + c * b ∉ P.val := by
  intro h
  exact ha (by simpa using P.val.sub_mem h (P.val.mul_mem_left c hb))

omit [IsDomain T] [IsLocalRing T] in
private theorem shift_critical (D : Derivation ℤ T T) {a b c : T} (hc : D c = 0) :
    b * D (a + c * b) - (a + c * b) * D b = b * D a - a * D b := by
  simp [D.leibniz, hc, smul_eq_mul]
  ring

omit [IsDomain T] [IsLocalRing T] in
private theorem shift_ne_zero (D : Derivation ℤ T T) {a b c : T} (hc : D c = 0)
    (hcrit : b * D a - a * D b ≠ 0) : a + c * b ≠ 0 := by
  intro h
  apply hcrit
  rw [← shift_critical D hc, h, map_zero, mul_zero, zero_mul, sub_zero]

namespace PencilShifts

omit [IsDomain T] [IsLocalRing T]

variable {f} {D : Derivation ℤ T T} (S : PencilShifts f D)

private def values : Set T := Set.range (f ∘ S.seq)

private theorem infinite_values : S.values.Infinite := Set.infinite_range_of_injective S.inj

private theorem kills_values {c} (hc : c ∈ S.values) : D c = 0 := by
  obtain ⟨n, rfl⟩ := hc
  exact S.kills n

private theorem injective_values (P : KrullSections.HeightOne T) (hP : (S.verticalChar : T) ∉ P.val) :
    Set.InjOn (Ideal.Quotient.mk P.val) S.values := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
  rw [S.distinct P hP he]

private theorem exists_parameter_avoiding {B : Set T} (hB : B.Finite) :
    ∃ n : ℕ, f (S.seq n) ∉ B := by
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := Set.not_subset.mp fun hn => S.infinite_values (hB.subset hn)
  exact ⟨n, h⟩

end PencilShifts

/-- Choose and adjust the denominator so that its divisor is reduced and
misses every vertical prime. -/
theorem exists_squarefree_denominator
    (hT : IsKrullDomainPred T) (hdim : 1 < ringKrullDim T)
    (J : Ideal A) (hJ : (J.map f).radical = maximalIdeal T)
    (D : Derivation ℤ T T) (S : PencilShifts f D) {u : A}
    (hu : IsUnit (f u)) (hDu : D (f u) ≠ 0) :
    ∃ b ∈ J, f b ≠ 0 ∧ (∀ P, ¬ vanishesTwice P (f b)) ∧
      ∀ P : KrullSections.HeightOne T, (S.verticalChar : T) ∈ P.val → f b ∉ P.val := by
  let V := {P : KrullSections.HeightOne T | (S.verticalChar : T) ∈ P.val}
  obtain ⟨b₀, hb₀J, hb₀, hb₀V⟩ := exists_avoiding_heightOne f hdim J hJ V
    (finite_heightOne_support hT S.char_nonzero)
  obtain ⟨g, hgJ, hg, hgb⟩ := exists_avoiding_heightOne f hdim J hJ
    {P | f b₀ ∈ P.val} (finite_heightOne_support hT hb₀)
  obtain ⟨m, _, hm, hcrit⟩ := exists_critical_multiplier f D hb₀ hg hu hDu
  let a := m * b₀
  have haJ : a ∈ J := J.mul_mem_left _ hb₀J
  have haV (P : KrullSections.HeightOne T) (hP : P ∈ V) : f a ∉ P.val := by
    rw [map_mul]
    exact fun h => (P.property.1.mem_or_mem h).elim
      (fun hh => P.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hh hm)) (hb₀V P hP)
  have haG (P : KrullSections.HeightOne T) (hP : f g ∈ P.val) : f a ∉ P.val := by
    rw [map_mul]
    exact fun h => (P.property.1.mem_or_mem h).elim
      (fun hh => P.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hh hm))
      (fun hh => hgb P hh hP)
  have hbad := finite_bad_linear_pencil hT D hcrit (fun _ hc => S.kills_values hc)
    Vᶜ (fun P hP _ => S.injective_values P hP)
  obtain ⟨n, hn⟩ := S.exists_parameter_avoiding hbad
  let b := a + S.seq n * g
  refine ⟨b, J.add_mem haJ (J.mul_mem_left _ hgJ), ?_, ?_, ?_⟩
  · simpa only [b, map_add, map_mul, a] using shift_ne_zero D (S.kills n) hcrit
  · intro P hP
    have hs : vanishesTwice P (f a + f (S.seq n) * f g) := by
      simpa only [b, map_add, map_mul] using hP
    by_cases hV : P ∈ V
    · exact notMem_of_add_mul_mem_direction (haV P hV) (S.zero_vertical P hV n)
        (by simpa only [mul_comm] using mem_of_vanishesTwice hs)
    · by_cases hgP : f g ∈ P.val
      · exact notMem_of_add_mul_mem_direction (haG P hgP) hgP (mem_of_vanishesTwice hs)
      · exact hn ⟨⟨n, rfl⟩, P, hV, hgP, hs⟩
  · intro P hP
    simp only [b, map_add, map_mul, mul_comm (f (S.seq n))]
    exact notMem_of_add_mul_mem_direction (haV P hP) (S.zero_vertical P hP n)

omit [IsDomain T] in
/-- Powers of the transverse unit can make both signed differences units simultaneously
at a finite set of height-one localizations. -/
private theorem exists_vertical_multiplier {y a b : A}
    (hy : Function.Injective (fun n : ℕ => residue T (f (y ^ n))))
    (U : Set (KrullSections.HeightOne T)) (hU : U.Finite)
    (ha : ∀ P ∈ U, f a ∉ P.val) :
    ∃ n : ℕ, ∀ P ∈ U, f (y ^ n * a) + f b ∉ P.val ∧ f (y ^ n * a) - f b ∉ P.val := by
  let bad (P : KrullSections.HeightOne T) := {n : ℕ |
    (Ideal.Quotient.mk P.val) (f (y ^ n * a)) ∈
      ({-(Ideal.Quotient.mk P.val) (f b), (Ideal.Quotient.mk P.val) (f b)} : Set (T ⧸ P.val))}
  have hbad : (⋃ P ∈ U, bad P).Finite := hU.biUnion fun P hP => by
    refine (Set.finite_singleton _ |>.insert _).preimage ?_
    intro i _ j _ he
    simp only [map_mul] at he
    exact injective_quotient_of_residue P hy
      (mul_right_cancel₀ (fun h => ha P hP (Ideal.Quotient.eq_zero_iff_mem.mp h)) he)
  obtain ⟨n, -, hn⟩ := Set.not_subset.mp fun h => Set.infinite_univ (hbad.subset h)
  refine ⟨n, fun P hP => ⟨fun h => hn ?_, fun h => hn ?_⟩⟩
  · apply Set.mem_biUnion hP
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_add] at hh
    change (Ideal.Quotient.mk P.val) (f (y ^ n * a)) ∈
      ({-(Ideal.Quotient.mk P.val) (f b), (Ideal.Quotient.mk P.val) (f b)} : Set (T ⧸ P.val))
    rw [eq_neg_of_add_eq_zero_left hh]
    exact Set.mem_insert _ _
  · apply Set.mem_biUnion hP
    exact Set.mem_insert_of_mem _ (Ideal.Quotient.eq.mpr h)

/-- The selected pencil, with the homogeneous forms of the valuation tests. -/
structure SquarefreePencil (J : Ideal A) (n : ℕ) where
  a : A
  b : A
  a_mem : a ∈ J
  b_mem : b ∈ J
  a_ne : f a ≠ 0
  b_ne : f b ≠ 0
  disjoint : ∀ P : KrullSections.HeightOne T, f a ∉ P.val ∨ f b ∉ P.val
  a_squarefree : ∀ P, ¬ vanishesTwice P (f a)
  b_squarefree : ∀ P, ¬ vanishesTwice P (f b)
  add_squarefree : IsUnit (2 : T) → ∀ P, ¬ vanishesTwice P (f a + f b)
  sub_squarefree : IsUnit (2 : T) → ∀ P, ¬ vanishesTwice P (f a - f b)
  add_ne : f a + f b ≠ 0
  sub_ne : f a - f b ≠ 0
  cubic_squarefree : ¬ IsUnit (2 : T) → ∀ P : KrullSections.HeightOne T,
    (2 : T) ∉ P.val → (3 : T) ∉ P.val → ¬ vanishesTwice P (f b ^ 3 + 4 ^ n * f a ^ 3)
  cubic_ne : ¬ IsUnit (2 : T) → f b ^ 3 + 4 ^ n * f a ^ 3 ≠ 0
  two_vertical : CharZero T → ∀ P : KrullSections.HeightOne T, (2 : T) ∈ P.val → f b ∉ P.val

/-- Choose a pencil satisfying the squarefreeness and generic nonvanishing needed
for the étale and Eisenstein calculations at the height-one localizations. -/
theorem exists_squarefreePencil (hT : IsKrullDomainPred T) (hdim : 1 < ringKrullDim T)
    (J : Ideal A) (hJ : (J.map f).radical = maximalIdeal T) (n : ℕ)
    (D : Derivation ℤ T T) {y z : A} (hz : D (f z) ≠ 0)
    (hy : Function.Injective (fun i : ℕ => residue T (f (y ^ i)))) :
    Nonempty (SquarefreePencil f J n) := by
  classical
  obtain ⟨S⟩ := exists_pencilShifts f D hy
  let V := {P : KrullSections.HeightOne T | (S.verticalChar : T) ∈ P.val}
  have hV : V.Finite := finite_heightOne_support hT S.char_nonzero
  obtain ⟨u, hu, hDu, huV⟩ := exists_unit_mul_derivative f D hz (fun _ => S.char_nonzero)
  obtain ⟨b, hbJ, hb, hbSq, hbV⟩ := exists_squarefree_denominator f hT hdim J hJ D S hu hDu
  let B := {P : KrullSections.HeightOne T | f b ∈ P.val}
  have hB : B.Finite := finite_heightOne_support hT hb
  obtain ⟨a₀, ha₀J, ha₀, ha₀Avoid⟩ := exists_avoiding_heightOne f hdim J hJ (B ∪ V) (hB.union hV)
  have hyUnit : IsUnit (f y) := IsLocalRing.notMem_maximalIdeal.mp fun hm => by
    have he : residue T (f (y ^ 1)) = residue T (f (y ^ 2)) := by
      have hy0 : residue T (f y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      simp [hy0]
    exact (by decide : (1 : ℕ) ≠ 2) (hy he)
  let signs : Set T := if IsUnit (2 : T) then {0, 1, -1} else {0}
  have hsfin : signs.Finite := by
    dsimp [signs]
    split <;> simp
  have hsD (s : T) (hs : s ∈ signs) : D s = 0 := by
    by_cases h : IsUnit (2 : T) <;>
      simp only [signs, h, ite_true, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    · rcases hs with rfl | rfl | rfl <;> simp
    · simp [hs]
  obtain ⟨j, hj⟩ := exists_vertical_multiplier (a := a₀) (b := b) f hy V hV
    (fun P hP => ha₀Avoid P (Or.inr hP))
  let a₁ := y ^ j * a₀
  have ha₁J : a₁ ∈ J := J.mul_mem_left _ ha₀J
  have hm₁ : IsUnit (f (y ^ j)) := by simpa using hyUnit.pow j
  have ha₁ : f a₁ ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hm₁.ne_zero ha₀
  have ha₁Avoid (P : KrullSections.HeightOne T) (hP : P ∈ B ∪ V) : f a₁ ∉ P.val := by
    intro hm
    rw [map_mul] at hm
    exact (P.property.1.mem_or_mem hm).elim
      (fun he => P.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ he hm₁)) (ha₀Avoid P hP)
  have hsV (s : T) (hs : s ∈ signs) (P : KrullSections.HeightOne T) (hP : P ∈ V) :
      f a₁ + s * f b ∉ P.val := by
    by_cases h : IsUnit (2 : T) <;>
      simp only [signs, h, ite_true, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    · rcases hs with rfl | rfl | rfl
      · simpa using ha₁Avoid P (Or.inr hP)
      · simpa [a₁] using (hj P hP).1
      · simpa [a₁, sub_eq_add_neg] using (hj P hP).2
    · simpa [hs] using ha₁Avoid P (Or.inr hP)
  obtain ⟨m, hmChoice, hm, hcrit⟩ := exists_critical_multiplier f D ha₁ hb hu hDu
  let a₂ := m * a₁
  have ha₂J : a₂ ∈ J := J.mul_mem_left _ ha₁J
  have hs₂V (s : T) (hs : s ∈ signs) (P : KrullSections.HeightOne T) (hP : P ∈ V) :
      f a₂ + s * f b ∉ P.val := by
    have hh : f m - 1 ∈ P.val := by
      rcases Set.mem_insert_iff.mp hmChoice with rfl | hm'
      · simp
      · obtain rfl := Set.mem_singleton_iff.mp hm'
        exact huV P.val hP P.property.1.ne_top
    intro hz'
    have hmem := P.val.sub_mem hz' (P.val.mul_mem_right (f a₁) hh)
    have he : f a₂ + s * f b - (f m - 1) * f a₁ = f a₁ + s * f b := by
      simp only [a₂, map_mul]
      ring
    exact hsV s hs P hP (he ▸ hmem)
  have ha₂B (P : KrullSections.HeightOne T) (hP : P ∈ B) : f a₂ ∉ P.val := by
    intro h
    rw [map_mul] at h
    exact (P.property.1.mem_or_mem h).elim
      (fun he => P.property.1.ne_top (Ideal.eq_top_of_isUnit_mem _ he hm))
      (ha₁Avoid P (Or.inl hP))
  let linearBad (s : T) := {c ∈ S.values | ∃ P ∈ Vᶜ, f b ∉ P.val ∧
    vanishesTwice P (f a₂ + s * f b + c * f b)}
  have hlinear : (⋃ s ∈ signs, linearBad s).Finite := hsfin.biUnion fun s hs => by
    have hcrit' : f b * D (f a₂ + s * f b) - (f a₂ + s * f b) * D (f b) ≠ 0 := by
      rw [shift_critical D (hsD s hs)]
      exact hcrit
    exact finite_bad_linear_pencil hT D hcrit' (fun _ hc => S.kills_values hc)
      Vᶜ (fun P hP _ => S.injective_values P hP)
  let k : T := 4 ^ n
  have hk : D k = 0 := by simp [k, D.leibniz_pow]
  let cubicBad := {c ∈ S.values | ∃ P ∈ Vᶜ, f b ∉ P.val ∧ k ∉ P.val ∧
    (3 : T) ∉ P.val ∧ vanishesTwice P (f b ^ 3 + k * (f a₂ + c * f b) ^ 3)}
  have hcubic : cubicBad.Finite := finite_bad_cubic_pencil hT D hcrit
    (fun _ hc => S.kills_values hc) hk Vᶜ (fun P hP _ _ _ => S.injective_values P hP)
  obtain ⟨i, hi⟩ := S.exists_parameter_avoiding (hlinear.union hcubic)
  let a := a₂ + S.seq i * b
  have haJ : a ∈ J := J.add_mem ha₂J (J.mul_mem_left _ hbJ)
  have haEq : f a = f a₂ + f (S.seq i) * f b := by simp only [a, map_add, map_mul]
  have hcritA : f b * D (f a) - f a * D (f b) ≠ 0 := by
    rw [haEq, shift_critical D (S.kills i)]
    exact hcrit
  have hlinearA (s : T) (hs : s ∈ signs) (P : KrullSections.HeightOne T) :
      ¬ vanishesTwice P (f a + s * f b) := by
    intro hmul
    have hsum : f a + s * f b = f a₂ + s * f b + f (S.seq i) * f b := by rw [haEq]; ring
    rw [hsum] at hmul
    by_cases hP : P ∈ V
    · exact notMem_of_add_mul_mem_direction (hs₂V s hs P hP) (S.zero_vertical P hP i)
        (by simpa only [mul_comm] using mem_of_vanishesTwice hmul)
    · by_cases hbP : P ∈ B
      · apply notMem_of_add_mul_mem_direction (c := s + f (S.seq i)) (ha₂B P hbP) hbP
        rw [add_mul, ← add_assoc]
        exact mem_of_vanishesTwice hmul
      · exact hi (Or.inl (Set.mem_biUnion hs ⟨⟨i, rfl⟩, P, hP, hbP, hmul⟩))
  have haB (P : KrullSections.HeightOne T) (hP : P ∈ B) : f a ∉ P.val := by
    rw [haEq]
    exact notMem_of_add_mul_mem_direction (ha₂B P hP) hP
  have hcubicA (hh : ¬ IsUnit (2 : T)) (P : KrullSections.HeightOne T)
      (h2 : (2 : T) ∉ P.val) (h3 : (3 : T) ∉ P.val) :
      ¬ vanishesTwice P (f b ^ 3 + k * f a ^ 3) := by
    intro hmul
    have hkP : k ∉ P.val := fun hm =>
      h2 (P.property.1.mem_of_pow_mem 2 (by
        have h4 := P.property.1.mem_of_pow_mem n hm
        norm_num at h4 ⊢
        convert h4 using 1))
    by_cases hbP : P ∈ B
    · have h := P.val.sub_mem (mem_of_vanishesTwice hmul) (P.val.pow_mem_of_mem hbP 3 (by decide))
      rw [add_sub_cancel_left] at h
      exact (P.property.1.mem_or_mem h).elim hkP (fun he =>
        haB P hbP (P.property.1.mem_of_pow_mem 3 he))
    · have hP : P ∉ V := fun hv => h2 (S.vertical_over_two hh P hv)
      exact hi (Or.inr ⟨⟨i, rfl⟩, P, hP, hbP, hkP, h3, haEq ▸ hmul⟩)
  have hcubicNe (hh : ¬ IsUnit (2 : T)) : f b ^ 3 + k * f a ^ 3 ≠ 0 := by
    have h3 : IsUnit (3 : T) := IsLocalRing.notMem_maximalIdeal.mp fun hm => by
      have hh' := (maximalIdeal T).sub_mem hm ((mem_maximalIdeal _).mpr hh)
      norm_num at hh'
    intro hz'
    have he : 3 * f b ^ 2 * (f b * D (f a) - f a * D (f b)) =
        3 * D (f a) * (f b ^ 3 + k * f a ^ 3) - f a * D (f b ^ 3 + k * f a ^ 3) := by
      simp [D.leibniz, D.leibniz_pow, hk, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [hz', map_zero, mul_zero, mul_zero, sub_zero] at he
    exact (mul_ne_zero (mul_ne_zero h3.ne_zero (pow_ne_zero _ hb)) hcritA) he
  refine ⟨⟨a, b, haJ, hbJ, ?_, hb, ?_, ?_, hbSq, ?_, ?_, ?_, ?_, hcubicA,
    hcubicNe, fun h P hP => hbV P (S.two_vertical h P hP)⟩⟩
  · intro hn
    simp [hn] at hcritA
  · intro P
    by_cases h : f b ∈ P.val
    · exact Or.inl (haB P h)
    · exact Or.inr h
  · intro P
    simpa using hlinearA 0 (by by_cases h : IsUnit (2 : T) <;> simp [signs, h]) P
  · intro h P
    simpa using hlinearA 1 (by simp [signs, h]) P
  · intro h P
    simpa [sub_eq_add_neg] using hlinearA (-1) (by simp [signs, h]) P
  · simpa using shift_ne_zero D (D.map_one_eq_zero) hcritA
  · have hh := shift_ne_zero D (c := -1) (by simp) hcritA
    simpa [sub_eq_add_neg] using hh

end DartLean.J2JapaneseSemiNoetherian

end
