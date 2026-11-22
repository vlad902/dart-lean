module

public import Mathlib.Algebra.Field.ULift
public import DartLean.RingMetaProperty

@[expose] public section

/-! # A domain whose adic completion has a nonzero square-zero element

For a field `D`, a subring `S ⊆ D` and `p ∈ S` that is not a unit of `S`, let

  `R := {f ∈ D[X] : f.coeff 0 ∈ S, f.coeff 1 ∈ S}`

(a subring: the first two coefficients of `f * g` are `f₀ g₀` and `f₀ g₁ + f₁ g₀`).  `R` is a
domain, being a subring of `D[X]`.  Complete it at `I := p R`:

* `X² ∈ Iⁿ` for every `n`, since `X² = pⁿ · (p⁻ⁿ X²)` and `p⁻ⁿ X²` has vanishing coefficients in
  degrees `0` and `1`; so `X²` dies in `R̂`;
* `X ∉ I`, since the degree-`1` coefficient of `p g` lies in `p S ∌ 1`; so `X` survives in `R̂`.

Hence the image of `X` is a **nonzero square-zero element of the `I`-adic completion of a domain**
(`exists_sq_eq_zero`).  Concretely `S = ℤ ⊆ ℚ = D` and `p = 2`: `R = ℤ + ℤX + X²ℚ[X]`.

This is a cheap non-Noetherian stand-in for Nagata's analytically ramified Noetherian local
domain: it refutes `MP_13` for every property that holds for domains and forbids nonzero
central square-zero elements (reduced, semiprime, Rickart, nonsingular, …). -/

universe u

namespace DartLean

namespace R_100190

open Polynomial

variable {D : Type u} [Field D] (S : Subring D)

/-- `R = {f ∈ D[X] : f₀, f₁ ∈ S}`. -/
def sqzRing : Subring D[X] where
  carrier := {f | f.coeff 0 ∈ S ∧ f.coeff 1 ∈ S}
  one_mem' := ⟨by simp [S.one_mem], by simp [coeff_one, S.zero_mem]⟩
  zero_mem' := ⟨by simp [S.zero_mem], by simp [S.zero_mem]⟩
  add_mem' {f g} hf hg := ⟨by simpa using S.add_mem hf.1 hg.1, by simpa using S.add_mem hf.2 hg.2⟩
  neg_mem' {f} hf := ⟨by simpa using S.neg_mem hf.1, by simpa using S.neg_mem hf.2⟩
  mul_mem' {f g} hf hg := by
    refine ⟨by simpa [mul_coeff_zero] using S.mul_mem hf.1 hg.1, ?_⟩
    rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
    simp only [Finset.map_singleton, Finset.sum_singleton, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Prod.map_apply]
    exact S.add_mem (S.mul_mem hf.1 hg.2) (S.mul_mem hf.2 hg.1)

/-- The ring `R` as a type. -/
abbrev Rg := ↥(sqzRing S)

variable {S}

theorem mem_sqzRing {f : D[X]} : f ∈ sqzRing S ↔ f.coeff 0 ∈ S ∧ f.coeff 1 ∈ S := Iff.rfl

theorem mem_sqzRing_of_coeff_le_one {f : D[X]} (h0 : f.coeff 0 = 0) (h1 : f.coeff 1 = 0) :
    f ∈ sqzRing S := ⟨h0 ▸ S.zero_mem, h1 ▸ S.zero_mem⟩

instance : IsDomain (Rg S) := inferInstance

variable {p : D} (hpS : p ∈ S)

/-- The constant `p` as an element of `R`. -/
noncomputable def cp : Rg S := ⟨C p, ⟨by simpa using hpS, by simp [S.zero_mem]⟩⟩

/-- The variable `X` as an element of `R`. -/
noncomputable def x : Rg S := ⟨X, ⟨by simp [S.zero_mem], by simp [S.one_mem]⟩⟩

/-- The ideal `I = p R`. -/
noncomputable def Ip : Ideal (Rg S) := Ideal.span {cp hpS}

/-- If `c p = f` with `c ∈ R`, then the degree-`i` coefficient of `f` (`i ≤ 1`) is `p` times an
element of `S`. -/
theorem coeff_mem_of_mem_Ip {f : Rg S} (hf : f ∈ Ip hpS) {i : ℕ} (hi : i ≤ 1) :
    ∃ s ∈ S, (f : D[X]).coeff i = p * s := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  refine ⟨(g : D[X]).coeff i, ?_, ?_⟩
  · interval_cases i
    · exact g.property.1
    · exact g.property.2
  · change ((g : D[X]) * C p).coeff i = _
    rw [coeff_mul_C, mul_comm]

variable (hp : ∀ s ∈ S, p * s ≠ 1)

include hp in
theorem Ip_ne_top : Ip hpS ≠ ⊤ := by
  intro h
  obtain ⟨s, hs, h1⟩ := coeff_mem_of_mem_Ip hpS (h ▸ Submodule.mem_top : (1 : Rg S) ∈ Ip hpS)
    (i := 0) (by omega)
  exact hp s hs (by simpa using h1.symm)

include hp in
theorem x_notMem_Ip : (x : Rg S) ∉ Ip hpS := by
  intro h
  obtain ⟨s, hs, h1⟩ := coeff_mem_of_mem_Ip hpS h (i := 1) le_rfl
  exact hp s hs (by simpa [x] using h1.symm)

variable (hp0 : p ≠ 0)

include hp0 in
theorem x_sq_mem_pow (n : ℕ) : (x : Rg S) ^ 2 ∈ Ip hpS ^ n := by
  have hmem : (C (p⁻¹ ^ n) * X ^ 2 : D[X]) ∈ sqzRing S :=
    mem_sqzRing_of_coeff_le_one (by simp) (by simp [coeff_C_mul, coeff_X_pow])
  have : (x : Rg S) ^ 2 = cp hpS ^ n * ⟨_, hmem⟩ := by
    apply Subtype.ext
    simp only [x, cp, SubmonoidClass.coe_pow, Subring.coe_mul]
    rw [← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hp0, one_pow, C_1, one_mul]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)

include hp hp0 in
/-- **The completion `R̂` of the domain `R` at `p R` has a nonzero square-zero element.** -/
theorem exists_sq_eq_zero :
    ∃ z : AdicCompletion (Ip hpS) (Rg S), z ≠ 0 ∧ z * z = 0 := by
  refine ⟨algebraMap (Rg S) _ ((x : Rg S)), fun h => x_notMem_Ip hpS hp ?_, ?_⟩
  · have := congrArg (AdicCompletion.evalₐ (Ip hpS) 1) h
    rw [AlgHom.commutes, map_zero, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
    exact this
  · rw [← map_mul, ← sq]
    refine AdicCompletion.ext fun n => ?_
    rw [AdicCompletion.algebraMap_apply]
    rw [AdicCompletion.of_apply, AdicCompletion.val_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by simpa using x_sq_mem_pow hpS hp0 n)

/-! ### The concrete witness `ℤ + ℤX + X²ℚ[X]` at `(2)` and the `MP_13` engine -/

/-- `ℚ` in `Type u`. -/
abbrev QU := ULift.{u} ℚ

/-- `ℤ ⊆ ℚ`, in `Type u`. -/
abbrev ZU : Subring QU.{u} := (Int.castRingHom QU.{u}).range

theorem two_mem_ZU : (2 : QU.{u}) ∈ ZU.{u} := ⟨2, by simp⟩

theorem two_mul_ne_one : ∀ s ∈ ZU.{u}, (2 : QU.{u}) * s ≠ 1 := by
  rintro _ ⟨n, rfl⟩ h
  have h' : ((2 * n : ℤ) : ℚ) = 1 := by
    have := congrArg ULift.down h
    simpa using this
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h'
  omega

/-- **`MP_13` fails for every property that holds for all commutative domains and forbids a
nonzero square-zero element in a commutative ring**: the `(2)`-adic completion of the domain
`ℤ + ℤX + X²ℚ[X]` has one (`exists_sq_eq_zero`). -/
theorem not_MP_13_of_domain_sq_zero {P : RingProperty.{u}}
    (hdom : ∀ (A : Type u) [CommRing A] [IsDomain A], P.left A)
    (hsq : ∀ (B : Type u) [CommRing B], P.left B → ∀ z : B, z * z = 0 → z = 0) :
    ¬ MP_13.{u} P := by
  intro h
  obtain ⟨z, hz0, hz⟩ := exists_sq_eq_zero two_mem_ZU two_mul_ne_one (fun h0 => by
    have := congrArg ULift.down h0
    norm_num at this)
  exact hz0 (hsq _ (h _ (Ip_ne_top two_mem_ZU two_mul_ne_one) (hdom _)) z hz)

end R_100190

end DartLean
