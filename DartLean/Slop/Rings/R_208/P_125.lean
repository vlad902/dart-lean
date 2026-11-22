module

public import DartLean.Slop.Rings.R_208.Components
public import DartLean.Slop.Products.UltraproductLocal
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Products.PiIntegerRegularLocus

@[expose] public section

open Polynomial

namespace DartLean

open UPi

/-! # `RING_000208` is not Jacobson (`PROP_000125`, **lacks**)

`R = ∏ Rₙ` surjects (kill every `yᵢ`, then truncate) onto `∏ₙ Aₙ`, `Aₙ = ℚ[x]/(x^{n+1})`, and
hence onto the ultraproduct `V = ∏_𝒰 Aₙ` for a non-principal ultrafilter `𝒰` on `ℕ`.  Each `Aₙ`
is local (its non-units are the elements vanishing at `0`), so `V` is local
(`UltraLocal.isLocalRing`); the class of `(x)ₙ` is a non-unit of `V` that is not nilpotent
(`x^k ≠ 0` in `Aₙ` once `n ≥ k`).  A Jacobson ring has no such quotient
(`not_isJacobsonRing_of_surjective_isLocalRing`).

This replaces the write-up's valuation argument on `∏_𝒰 ℚ[x]` by the truncations `ℚ[x]/(x^{n+1})`,
whose ultraproduct is local outright. -/

namespace R_208.Jac

/-- `Aₙ = ℚ[x]/(x^{n+1})`. -/
abbrev A (n : ℕ) := Polynomial ℚ ⧸ Ideal.span {(X : Polynomial ℚ) ^ (n + 1)}

/-- Evaluation at `0` on `Aₙ`. -/
noncomputable def ev (n : ℕ) : A n →+* ℚ :=
  Ideal.Quotient.lift _ (Polynomial.constantCoeff) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp)

@[simp] theorem ev_mk (n : ℕ) (p : Polynomial ℚ) :
    ev n (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  simp [ev]

theorem isNilpotent_X (n : ℕ) :
    IsNilpotent (Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℚ) ^ (n + 1)}) X) :=
  ⟨n + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _⟩

theorem isUnit_of_ev (n : ℕ) (a : A n) (h : ev n a ≠ 0) : IsUnit a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [ev_mk] at h
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℚ) ^ (n + 1)})
      (p - C (p.coeff 0))) := by
    rw [hq, map_mul]
    obtain ⟨k, hk⟩ := isNilpotent_X n
    exact ⟨k, by rw [mul_pow, hk, zero_mul]⟩
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(X : Polynomial ℚ) ^ (n + 1)})
      (C (p.coeff 0))) :=
    ((isUnit_iff_ne_zero.mpr h).map C).map _
  have := hnil.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

theorem ev_eq_zero_of_not_isUnit {n : ℕ} {a : A n} (h : ¬ IsUnit a) : ev n a = 0 := by
  by_contra h'
  exact h (isUnit_of_ev n a h')

instance (n : ℕ) : Nontrivial (A n) :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop => by
    rw [Ideal.span_singleton_eq_top] at htop
    have := htop.map (Polynomial.constantCoeff : Polynomial ℚ →+* ℚ)
    simp at this

instance (n : ℕ) : IsLocalRing (A n) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  intro hab
  have := hab.map (ev n)
  rw [map_add, ev_eq_zero_of_not_isUnit ha, ev_eq_zero_of_not_isUnit hb, add_zero] at this
  exact not_isUnit_zero this

/-- `V = ∏_𝒰 Aₙ`. -/
abbrev V := (∀ n, A n) ⧸ nilGerm (R := A) DartLean.PiIntJ1.Uf

instance : IsLocalRing V := UltraLocal.isLocalRing DartLean.PiIntJ1.Uf

/-- `R → ∏ Aₙ`. -/
noncomputable def ψ : R_208 →+* ∀ n, A n :=
  RingHom.pi fun n => (Ideal.Quotient.mk _).comp
    ((R_208.phiB (n + 1)).comp (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) n))

theorem ψ_surjective : Function.Surjective ψ := by
  intro b
  choose p hp using fun n => Ideal.Quotient.mk_surjective (b n)
  refine ⟨fun n => Ideal.Quotient.mk (I_208 (n + 1)) (MvPolynomial.C (p n)), funext fun n => ?_⟩
  change Ideal.Quotient.mk _ (R_208.phiB (n + 1) (Ideal.Quotient.mk _ (MvPolynomial.C (p n)))) = b n
  rw [R_208.phiB_mk, MvPolynomial.constantCoeff_C, hp]

noncomputable def Φ : R_208 →+* V := (Ideal.Quotient.mk _).comp ψ

theorem Φ_surjective : Function.Surjective Φ :=
  Ideal.Quotient.mk_surjective.comp ψ_surjective

/-- The class of `(x)ₙ`. -/
noncomputable def m : V := Ideal.Quotient.mk _ (fun _ => Ideal.Quotient.mk _ X)

theorem m_not_isUnit : ¬ IsUnit m := by
  rw [m, UltraLocal.isUnit_mk_iff]
  have : {n | IsUnit ((fun _ => (Ideal.Quotient.mk
      (Ideal.span {(X : Polynomial ℚ) ^ (n + 1)}) X : A n)) n)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h.map (ev n)
    rw [ev_mk, coeff_X_zero] at this
    exact not_isUnit_zero this
  rw [this]
  exact Filter.empty_notMem _

theorem m_notMem_nilradical : m ∉ nilradical V := by
  rw [mem_nilradical]
  rintro ⟨k, hk⟩
  rw [m, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nilGerm] at hk
  refine Filter.notMem_hyperfilter_of_finite (Set.finite_lt_nat k) (Filter.mem_of_superset hk ?_)
  intro n hn
  simp only [Set.mem_ofPred_eq, Pi.pow_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, X_pow_dvd_iff] at hn
  by_contra hkn
  have := hn k (by simp only [Set.mem_ofPred_eq, not_lt] at hkn; omega)
  simp at this

end R_208.Jac

open R_208.Jac in
/-- **`RING_000208` is not a Jacobson ring.** -/
@[dart_ring_property]
theorem not_P_125_R_208 : ¬ P_125 R_208 := by
  rintro ⟨_, hjac⟩
  exact not_isJacobsonRing_of_surjective_isLocalRing (S := V) Φ Φ_surjective m_not_isUnit
    m_notMem_nilradical hjac

end DartLean
