module

public import DartLean.Slop.Excellence.JapaneseCoherence.Row
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Recovering relations by coefficient extraction

Specializing a chart at an entry which divides the row over a valuation overring preserves
integrality. A coefficient of the specialization recovers the corresponding relation coordinate. -/

namespace DartLean.JapaneseCoherence

open MvPolynomial
open scoped BigOperators Polynomial

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable section

/-- Linear reconstruction of all coordinates from the entries away from the pivot. -/
def completeLinear (a : ι → K R) (p : ι) :
    ({i // i ≠ p} → K R) →ₗ[K R] (ι → K R) where
  toFun := complete a p
  map_add' x z := by
    funext i
    by_cases hi : i = p
    · subst i
      simp only [complete, dite_true, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · simp [complete, hi]
  map_smul' c x := by
    funext i
    by_cases hi : i = p
    · subst i
      simp only [complete, dite_true, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        mul_left_comm _ c, RingHom.id_apply]
      ring
    · simp [complete, hi]

theorem complete_expansion (a : ι → K R) (p i : ι) (x : {l // l ≠ p} → K R) :
    ∑ l : {l // l ≠ p}, x l * complete a p (Pi.single l 1) i = complete a p x i := by
  let L := completeLinear a p
  have heq : ∑ l, x l • Pi.single l (1 : K R) = x := by
    funext l
    simp [Pi.single_apply]
  have hh := congrFun (congrArg L heq) i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
  exact hh

variable (a : ι → R) {p : ι}

def probeWeight (k : Vars p) : ℕ := if k = none then 1 else 2

def probeScalar (p j i : ι) (d : K R) (keep : Bool) (k : Vars p) : K R :=
  match k with
  | none => d
  | some (.inl l) => if (l : ι) = j then 1 else 0
  | some (.inr l) =>
    if keep then complete (algebraMap R (K R) ∘ a) p (Pi.single l 1) i / d else 0

/-- Sends the quadratic variable to `d T`, retained parameter `j` to `T^2`,
and the relation coordinates to multiples of `T^2/d`. -/
def specialize (p j i : ι) (d : K R) (keep : Bool) : Chart R p →+* (K R)[X] :=
  MvPolynomial.eval₂Hom Polynomial.C fun k =>
    Polynomial.C (probeScalar a p j i d keep k) * Polynomial.X ^ probeWeight k

theorem specialize_h (j i : ι) (d : K R) (keep : Bool) :
    specialize a p j i d keep (h p) = Polynomial.C d * Polynomial.X := by
  simp [specialize, probeScalar, probeWeight]

theorem specialize_form (j i : ι) (d : K R) (keep : Bool) (x : ι → K R) :
    specialize a p j i d keep (form p x) =
      if keep then Polynomial.C (complete (algebraMap R (K R) ∘ a) p (fun l => x l) i / d) *
        Polynomial.X ^ 2 else 0 := by
  have hy (l : {l // l ≠ p}) : specialize a p j i d keep (y l) =
      if keep then Polynomial.C (complete (algebraMap R (K R) ∘ a) p
        (Pi.single l 1) i / d) * Polynomial.X ^ 2 else 0 := by
    cases keep <;> simp [specialize, probeScalar, probeWeight]
  have hc (z : K R) : specialize a p j i d keep (C z) = Polynomial.C z := by
    simp [specialize, probeScalar, probeWeight]
  simp only [form, map_sum, map_mul, hy, hc]
  cases keep
  · simp
  · simp only [ite_true, ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
      ← mul_div_assoc, ← Finset.sum_div, complete_expansion]

theorem specialize_parameter (hp : a p ≠ 0) (j i : ι) (keep : Bool) (l : ι) :
    specialize a p j i (algebraMap R (K R) (a j)) keep (parameter a p l) =
      if l = j then Polynomial.X ^ 2 else 0 := by
  classical
  by_cases hl : l = p
  · subst l
    have hc (z : K R) : specialize a p j i (algebraMap R (K R) (a j)) keep (C z) =
        Polynomial.C z := by simp [specialize, probeScalar, probeWeight]
    have hx (l : {l // l ≠ p}) :
        specialize a p j i (algebraMap R (K R) (a j)) keep (X (some (.inl l))) =
          (if (l : ι) = j then Polynomial.X ^ 2 else 0) := by simp [specialize, probeScalar, probeWeight]
    have hp' : algebraMap R (K R) (a p) ^ 2 ≠ 0 :=
      pow_ne_zero _ (fun h => hp ((IsFractionRing.injective R (K R)) (by simpa using h)))
    simp only [parameter, dite_true]
    rw [map_mul, map_sub, map_pow, specialize_h, mul_pow, ← map_pow]
    simp only [map_sum, map_mul, hc, hx]
    by_cases hj : j = p
    · subst j
      have hz : (∑ l : {l // l ≠ p}, Polynomial.C (algebraMap R (K R) (a l) ^ 2) *
          (if (l : ι) = p then Polynomial.X ^ 2 else 0)) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [ite_eq_right l.property, mul_zero]
      rw [hz, sub_zero, map_pow (algebraMap R (K R)), ← map_pow Polynomial.C,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp', map_one, one_mul, ite_eq_left rfl]
    · have hnot : p ≠ j := Ne.symm hj
      let q : {l // l ≠ p} := ⟨j, hj⟩
      rw [Finset.sum_eq_single q]
      · simp [q, hnot]
      · intro l _ hl
        have hlj : (l : ι) ≠ j := fun h => hl (Subtype.ext h)
        simp [hlj]
      · simp
  · simp [parameter, hl, specialize, probeScalar, probeWeight]

theorem specialize_monomial (j i : ι) (d : K R) (keep : Bool)
    (m : Vars p →₀ ℕ) (c : K R) :
    specialize a p j i d keep (monomial m c) =
      Polynomial.C (c * ∏ k, probeScalar a p j i d keep k ^ m k) *
        Polynomial.X ^ (∑ k, probeWeight k * m k) := by
  classical
  rw [specialize, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, pow_mul, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← Finset.prod_pow_eq_pow_sum,
    ← mul_assoc, ← map_mul]

def probe (p j i : ι) (d : K R) (q : Chart R p) : K R :=
  (specialize a p j i d true q).coeff 3 - (specialize a p j i d false q).coeff 3

private theorem eq_single_of_weight_eq_three (m : Vars p →₀ ℕ) (l : {i // i ≠ p})
    (hl : m (some (.inr l)) ≠ 0) (hm : ∑ k, probeWeight k * m k = 3) :
    m = Finsupp.single none 1 + Finsupp.single (some (.inr l)) 1 := by
  classical
  let k : Vars p := some (.inr l)
  have hc : k ∈ Finset.univ.erase (none : Vars p) := by simp [k]
  have hs := Finset.sum_erase_add Finset.univ (fun j => probeWeight j * m j)
    (Finset.mem_univ (none : Vars p))
  have hs' := Finset.sum_erase_add (Finset.univ.erase (none : Vars p))
    (fun j => probeWeight j * m j) hc
  rw [hm] at hs
  have heven : (∑ j ∈ (Finset.univ.erase (none : Vars p)).erase k, probeWeight j * m j) =
      2 * ∑ j ∈ (Finset.univ.erase (none : Vars p)).erase k, m j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      have hne := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [probeWeight, hne]
  have hn0 : probeWeight (none : Vars p) = 1 := by simp [probeWeight]
  have hk0 : probeWeight k = 2 := by simp [probeWeight, k]
  rw [hn0, one_mul, ← hs', hk0, heven] at hs
  have hkn : m k ≠ 0 := hl
  have hk : m k = 1 := by omega
  have hn : m none = 1 := by omega
  have hz : (∑ j ∈ (Finset.univ.erase (none : Vars p)).erase k, m j) = 0 := by omega
  ext j
  by_cases hj : j = none
  · subst j
    simp [hn]
  by_cases hj' : j = k
  · subst j
    simpa [k] using hk
  · have hjmem : j ∈ (Finset.univ.erase (none : Vars p)).erase k := by
      simp [hj, hj']
    have hle : m j ≤ ∑ j ∈ (Finset.univ.erase (none : Vars p)).erase k, m j :=
      Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hjmem
    simp only [hz, nonpos_iff_eq_zero] at hle
    simp [hj, hj', hle, k]

theorem probe_add (j i : ι) (d : K R) (z w : Chart R p) :
    probe a p j i d (z + w) = probe a p j i d z + probe a p j i d w := by
  simp only [probe, map_add, Polynomial.coeff_add]
  abel

theorem probe_h_form (j i : ι) (d : K R) (hd : d ≠ 0) (x : ι → K R) :
    probe a p j i d (h p * form p x) =
      complete (algebraMap R (K R) ∘ a) p (fun l => x l) i := by
  simp only [probe, map_mul, specialize_h, specialize_form, ite_true, Bool.false_eq_true,
    ite_false, mul_zero, Polynomial.coeff_zero, sub_zero]
  have he (z : K R) :
      Polynomial.C d * Polynomial.X * (Polynomial.C (z / d) * Polynomial.X ^ 2) =
        Polynomial.C z * Polynomial.X ^ 3 := by
    have hc : d * (z / d) = z := by field_simp
    calc
      _ = Polynomial.C (d * (z / d)) * Polynomial.X ^ 3 := by simp only [map_mul]; ring
      _ = _ := by rw [hc]
  rw [he, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]

theorem probe_c_mul (j i : ι) (d c : K R) (z : Chart R p) :
    probe a p j i d (C c * z) = c * probe a p j i d z := by
  simp only [probe, map_mul, show ∀ keep, specialize a p j i d keep (C c) = Polynomial.C c from
    fun _ => eval₂Hom_C _ _ _, Polynomial.coeff_C_mul, mul_sub]

private theorem probe_single (j i : ι) (d : K R) (hd : d ≠ 0)
    (l : {i // i ≠ p}) (c : K R) :
    probe a p j i d (monomial (Finsupp.single none 1 + Finsupp.single (some (.inr l)) 1) c) =
      c * complete (algebraMap R (K R) ∘ a) p (Pi.single l 1) i := by
  have he : form (R := R) p (fun k => if k = (l : ι) then 1 else 0) = y l := by
    rw [form, Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      have hk : (k : ι) ≠ l := fun h => hkl (Subtype.ext h)
      simp [hk]
    · simp
  have hm : monomial (Finsupp.single none 1 + Finsupp.single (some (.inr l)) 1) c =
      C c * (h p * y l) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, C_mul_monomial]
  rw [hm, probe_c_mul, ← he, probe_h_form a j i d hd]
  congr 2
  funext k
  have hk : ((k : ι) = l) ↔ k = l := Subtype.ext_iff.symm
  simp [Pi.single_apply, hk]

private theorem probe_zero_of_weight_ne (j i : ι) (d : K R) (m : Vars p →₀ ℕ) (c : K R)
    (hm : (∑ k, probeWeight k * m k) ≠ 3) : probe a p j i d (monomial m c) = 0 := by
  have hm' : 3 ≠ (∑ k, probeWeight k * m k) := Ne.symm hm
  simp only [probe, specialize_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm',
    ite_false, mul_zero, sub_self]

private theorem probe_zero_of_no_linear (j i : ι) (d : K R) (m : Vars p →₀ ℕ) (c : K R)
    (hm : ∀ l : {i // i ≠ p}, m (some (.inr l)) = 0) :
    probe a p j i d (monomial m c) = 0 := by
  simp only [probe, specialize_monomial]
  have he : (∏ v, probeScalar a p j i d true v ^ m v) =
      ∏ v, probeScalar a p j i d false v ^ m v := by
    apply Finset.prod_congr rfl
    intro v _
    rcases v with _ | v
    · rfl
    rcases v with v | v
    · rfl
    · simp [hm v]
  rw [he, sub_self]

/-- The selected coefficient is independent of the scaling and of the retained parameters.
Only monomials with one quadratic variable and one linear coordinate contribute. -/
theorem probe_independent (j i : ι) (d : K R) (hd : d ≠ 0) (q : Chart R p) :
    probe a p j i d q = probe a p p i 1 q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add z w hz hw => rw [probe_add, probe_add, hz, hw]
  | monomial m c =>
    by_cases hm : (∑ k, probeWeight k * m k) = 3
    · by_cases hY : ∃ l : {i // i ≠ p}, m (some (.inr l)) ≠ 0
      · obtain ⟨l, hl⟩ := hY
        rw [eq_single_of_weight_eq_three m l hl hm, probe_single a j i d hd,
          probe_single a p i 1 one_ne_zero]
      · push Not at hY
        rw [probe_zero_of_no_linear a j i d m c hY, probe_zero_of_no_linear a p i 1 m c hY]
    · rw [probe_zero_of_weight_ne a j i d m c hm, probe_zero_of_weight_ne a p i 1 m c hm]

theorem probe_row (hp : a p ≠ 0) (q : Chart R p) :
    ∑ i, algebraMap R (K R) (a i) * probe a p p i 1 q = 0 := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add z w hz hw =>
    simp only [probe_add, mul_add, Finset.sum_add_distrib, hz, hw, add_zero]
  | monomial m c =>
    by_cases hm : (∑ k, probeWeight k * m k) = 3
    · by_cases hY : ∃ l : {i // i ≠ p}, m (some (.inr l)) ≠ 0
      · obtain ⟨l, hl⟩ := hY
        rw [eq_single_of_weight_eq_three m l hl hm]
        simp only [probe_single a p _ 1 one_ne_zero, mul_left_comm _ c, ← Finset.mul_sum]
        rw [show (∑ i, algebraMap R (K R) (a i) *
            complete (algebraMap R (K R) ∘ a) p (Pi.single l 1) i) = 0 from
          complete_row _ ((map_ne_zero_iff _ (IsFractionRing.injective R (K R))).mpr hp) _, mul_zero]
      · push Not at hY
        simp only [probe_zero_of_no_linear a p _ 1 m c hY, mul_zero, Finset.sum_const_zero]
    · simp only [probe_zero_of_weight_ne a p _ 1 m c hm, mul_zero, Finset.sum_const_zero]

end
end DartLean.JapaneseCoherence
