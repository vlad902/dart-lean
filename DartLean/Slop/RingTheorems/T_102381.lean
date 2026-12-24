module

public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.RingTheorems.T_102304

@[expose] public section

universe u

namespace DartLean

/-! # `T_102381` — left FI-injective left McCoy rings are right UGP

**Statement.** *"ring is FI-injective on the left AND ring is McCoy on the left ===> ring is UGP
ring on the right"* (`T_102381/LOG.yaml`).

No published source is known; the proof is this project's own.

**Proof.** Let `R` be left FI-injective (`P_108.left`) and left McCoy (`P_156.left`).

1. *No disjoint principal left ideals with the same left annihilator.*  Suppose `u, v ≠ 0` have
   `ℓ(u) = ℓ(v)` and `Ru ∩ Rv = 0`. Left P-injectivity gives `v = u d`; the square-zero
   multiplier lemma gives `p` with `p² = 0` and `u p = v` (similarly `q` with `v q = u`).
   With `b = p q`, we have `u(1-b) = 0`, `v(1-b) = v`, `v p = 0`. The polynomials
   `F(X) = -u + v X`, `G(X) = (1-b) + p X` satisfy `F G = 0`; left McCoy yields `0 ≠ s`
   with `s G = 0`, i.e. `s(1-b) = s p = 0`, whence `s = s b = (s p)q = 0`, contradiction.
2. *Dedekind finiteness.*  If `x y = 1` and `e = 1 - y x ≠ 0`, then `e² = e`, `x e = 0`,
   `e y = 0`; `u = e` and `v = e x ≠ 0` have `Ru ∩ Rv = 0` and equal left annihilators, contradicting
   Step 1. Hence `y x = 1`.
3. *Essential intersection.*  If `a R = b R`, write `a = b v` and `b = a w`. For nonzero
   `t = r a ∈ R a`, put `s = t w = r b`; then `s v = t`, so `t, s` have equal left annihilators and
   Step 1 gives `0 ≠ R t ∩ R s ⊆ R a ∩ R b`. Thus `R a ∩ R b ≤ₑ R a`.
4. *Unit construction.*  Pick `K` maximal with `K ∩ R b = 0`. Then `K ∩ R a = 0`. Left
   FI-injectivity on the projection `K ⊕ R b → R b` gives `c` with `K c = 0` and `b c = b`.
   Put `u = c v + (1 - c)`. Then `b u = a`, and `ℓ(u) ∩ (K ⊕ R b) = 0`: if `k + r b ∈ ℓ(u)`,
   then `0 = k + r a` gives `k ∈ K ∩ R a = 0`, so `r a = 0` and `r b = r a w = 0`. Since
   `K ⊕ R b ≤ₑ R`, `ℓ(u) = 0`. Left P-injectivity yields `u u' = 1`, and Step 2 makes `u` a unit
   with `a = b u`.
-/

namespace FIMcCoyUGP

open Polynomial

variable {R : Type u} [Ring R]

/-- **Step 1.**  Under left FI-injectivity and left McCoy, two nonzero elements with the same
left annihilator cannot generate disjoint principal left ideals. -/
theorem not_disjoint_span_of_ann_eq (hfi : P_108.left R) (hmc : P_156.left R)
    {u v : R} (hu : u ≠ 0) (hv : v ≠ 0)
    (hann : ∀ x : R, x * u = 0 ↔ x * v = 0) :
    ¬ Disjoint (Ideal.span {u}) (Ideal.span {v}) := by
  intro hdisj
  have hpi : P_95.left R := T_160 hfi
  obtain ⟨d, hd⟩ := (P_95_iff R).mp hpi u v fun x hx => (hann x).mp hx
  obtain ⟨p, hp2, hup⟩ :=
    FIInjectiveSquareFree.exists_square_zero_mul_eq_of_disjoint_span_of_P_108_left
      hfi hdisj hd.symm
  obtain ⟨d', hd'⟩ := (P_95_iff R).mp hpi v u fun x hx => (hann x).mpr hx
  obtain ⟨q, _, hvq⟩ :=
    FIInjectiveSquareFree.exists_square_zero_mul_eq_of_disjoint_span_of_P_108_left
      hfi hdisj.symm hd'.symm
  have hvp : v * p = 0 := by rw [← hup, mul_assoc, hp2, mul_zero]
  set b : R := p * q with hb
  have hub : u * b = u := by rw [hb, ← mul_assoc, hup, hvq]
  have hu1b : u * (1 - b) = 0 := by rw [mul_sub, mul_one, hub, sub_self]
  have hv1b : v * (1 - b) = v := by
    have hvb : v * b = 0 := by rw [hb, ← mul_assoc, hvp, zero_mul]
    rw [mul_sub, mul_one, hvb, sub_zero]
  have hp0 : p ≠ 0 := fun h => hv (by rw [← hup, h, mul_zero])
  set F : R[X] := C (-u) + C v * X with hF
  set G : R[X] := C (1 - b) + C p * X with hG
  have hFG : F * G = 0 := by
    have e1 : F * G = C (-u) * C (1 - b) +
        (C (-u) * C p + C v * C (1 - b)) * X + C v * C p * X ^ 2 := by
      rw [hF, hG, pow_two]
      calc (C (-u) + C v * X) * (C (1 - b) + C p * X)
          = C (-u) * C (1 - b) + C (-u) * C p * X + C v * (X * C (1 - b))
            + C v * (X * C p) * X := by noncomm_ring
        _ = _ := by rw [X_mul_C, X_mul_C]; noncomm_ring
    rw [e1, ← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_add]
    have z1 : -u * (1 - b) = 0 := by rw [neg_mul, hu1b, neg_zero]
    have z2 : -u * p + v * (1 - b) = 0 := by rw [neg_mul, hup, hv1b, neg_add_cancel]
    have z3 : v * p = 0 := hvp
    rw [z1, z2, z3]
    simp
  have hF0 : F ≠ 0 := fun h => hu (by
    have := congrArg (fun P : R[X] => P.coeff 0) h
    simpa [hF] using this)
  have hG0 : G ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun P : R[X] => P.coeff 1) h
    rw [hG] at hcoeff
    simp only [coeff_zero, coeff_add, coeff_C, coeff_C_mul, coeff_X] at hcoeff
    norm_num at hcoeff
    exact hp0 hcoeff
  obtain ⟨s, hs0, hsG⟩ := hmc F G hF0 hG0 hFG
  have hmul : C s * G = C (s * (1 - b)) + C (s * p) * X := by
    rw [hG, mul_add]
    congr 1
    · rw [← C_mul]
    · rw [← mul_assoc, ← C_mul]
  have hs1b : s * (1 - b) = 0 := by
    have hcoeff := congrArg (fun P : R[X] => P.coeff 0) hsG
    rw [hmul] at hcoeff
    simp only [coeff_zero, coeff_add, coeff_C, coeff_C_mul, coeff_X] at hcoeff
    norm_num at hcoeff
    exact hcoeff
  have hsp : s * p = 0 := by
    have hcoeff := congrArg (fun P : R[X] => P.coeff 1) hsG
    rw [hmul] at hcoeff
    simp only [coeff_zero, coeff_add, coeff_C, coeff_C_mul, coeff_X] at hcoeff
    norm_num at hcoeff
    exact hcoeff
  apply hs0
  calc s = s * b + s * (1 - b) := by rw [mul_sub, mul_one, add_sub_cancel]
    _ = s * b := by rw [hs1b, add_zero]
    _ = (s * p) * q := by rw [hb, mul_assoc]
    _ = 0 := by rw [hsp, zero_mul]

/-- **Step 2.**  If no disjoint principal left ideals have the same left annihilator, then `R` is
Dedekind finite. -/
theorem isDedekindFiniteMonoid_of_not_disjoint (h : ∀ u v : R, u ≠ 0 → v ≠ 0 →
    (∀ x : R, x * u = 0 ↔ x * v = 0) →
    ¬ Disjoint (Ideal.span {u}) (Ideal.span {v})) : IsDedekindFiniteMonoid R := by
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hyx
  set e : R := 1 - y * x with he
  have he0 : e ≠ 0 := by
    intro h0
    apply hyx
    have : 1 - y * x = 0 := h0
    exact (sub_eq_zero.mp this).symm
  have he2 : e * e = e := by
    rw [he]
    calc (1 - y * x) * (1 - y * x)
        = 1 - y * x - y * x + y * (x * y) * x := by noncomm_ring
      _ = 1 - y * x := by rw [hxy, mul_one]; noncomm_ring
  have hxe : x * e = 0 := by
    rw [he, mul_sub, mul_one, ← mul_assoc, hxy, one_mul, sub_self]
  have hey : e * y = 0 := by
    rw [he, sub_mul, one_mul, mul_assoc, hxy, mul_one, sub_self]
  have hex0 : e * x ≠ 0 := by
    intro h0
    apply he0
    calc e = e * (x * y) := by rw [hxy, mul_one]
      _ = (e * x) * y := by rw [← mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  have hdisj : Disjoint (Ideal.span {e}) (Ideal.span {e * x}) := by
    rw [Submodule.disjoint_def]
    intro z hze hzex
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hze
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hzex
    have h1 : (r * e) * y = 0 := by rw [mul_assoc, hey, mul_zero]
    have hse : s * e = 0 := by
      calc s * e = (s * (e * x)) * y := by rw [mul_assoc, mul_assoc, hxy, mul_one]
        _ = z * y := by rw [hs]
        _ = (r * e) * y := by rw [hr]
        _ = 0 := h1
    rw [← hs, ← mul_assoc, hse, zero_mul]
  have hann : ∀ z : R, z * e = 0 ↔ z * (e * x) = 0 := by
    intro z
    constructor
    · intro hz
      rw [← mul_assoc, hz, zero_mul]
    · intro hz
      calc z * e = z * e * (x * y) := by rw [hxy, mul_one]
        _ = (z * (e * x)) * y := by noncomm_ring
        _ = 0 := by rw [hz, zero_mul]
  exact h (e * x) e hex0 he0 (fun z => (hann z).symm) hdisj.symm

/-- **Step 3.**  If `a = b v` and `b = a w`, then under Step 1, `R a ∩ R b` is essential in
`R a`. -/
theorem isEssentialIn_inf_span_of_step1
    (hstep1 : ∀ u v : R, u ≠ 0 → v ≠ 0 →
      (∀ x : R, x * u = 0 ↔ x * v = 0) →
      ¬ Disjoint (Ideal.span {u}) (Ideal.span {v}))
    {a b v w : R} (hv : a = b * v) (hw : b = a * w) :
    IsEssentialIn (Ideal.span {a} ⊓ Ideal.span {b}) (Ideal.span {a}) := by
  refine ⟨inf_le_left, fun K hK hK0 => ?_⟩
  by_contra hbot
  obtain ⟨t, htK, ht0⟩ := (Submodule.ne_bot_iff K).mp hK0
  have htA : t ∈ Ideal.span {a} := hK htK
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp htA
  set s : R := r * a * w with hs
  have hsB : s ∈ Ideal.span {b} := by
    refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
    rw [hw, hs]
    noncomm_ring
  have hst : r * a = s * v := by
    rw [hs]
    exact (calc (r * a * w) * v = r * (a * w) * v := by noncomm_ring
      _ = r * b * v := by rw [← hw]
      _ = r * (b * v) := by rw [mul_assoc]
      _ = r * a := by rw [← hv]).symm
  have hs0 : s ≠ 0 := by
    intro hs0
    apply ht0
    rw [hst, hs0, zero_mul]
  have hann : ∀ x : R, x * (r * a) = 0 ↔ x * s = 0 := by
    intro x
    constructor
    · intro hx
      calc x * s = x * (r * a * w) := by rw [hs]
        _ = (x * (r * a)) * w := by noncomm_ring
        _ = 0 := by rw [hx, zero_mul]
    · intro hx
      rw [hst, ← mul_assoc, hx, zero_mul]
  have hnot := hstep1 (r * a) s ht0 hs0 hann
  apply hnot
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  have htA' : r * a ∈ Ideal.span {a} := Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  have hzmem : z ∈ (Ideal.span {a} ⊓ Ideal.span {b}) ⊓ K :=
    ⟨⟨((Ideal.span_singleton_le_iff_mem _).mpr htA') hz1,
      ((Ideal.span_singleton_le_iff_mem _).mpr hsB) hz2⟩,
      ((Ideal.span_singleton_le_iff_mem _).mpr htK) hz1⟩
  rw [hbot] at hzmem
  simpa using hzmem

/-- **Steps 3–4.**  Left FI-injective and left McCoy imply right UGP. -/
theorem p157_right (hfi : P_108.left R) (hmc : P_156.left R) : P_157.right R := by
  have hstep1 : ∀ u v : R, u ≠ 0 → v ≠ 0 →
      (∀ x : R, x * u = 0 ↔ x * v = 0) →
      ¬ Disjoint (Ideal.span {u}) (Ideal.span {v}) :=
    fun u v hu hv hann => not_disjoint_span_of_ann_eq hfi hmc hu hv hann
  have hdf := isDedekindFiniteMonoid_of_not_disjoint hstep1
  refine FIAbelianUGP.exists_of_rightIdeal_eq fun a b ⟨v, hv⟩ ⟨w, hw⟩ => ?_
  have hess := isEssentialIn_inf_span_of_step1 hstep1 hv hw
  obtain ⟨K, hKmax⟩ := exists_maximal_disjoint (Ideal.span {b})
  obtain ⟨c, hcK, hcB⟩ :=
    FIInjective.exists_mul_of_disjoint hfi hKmax.1.symm (Submodule.fg_span_singleton b)
  have hbc : b * c = b := hcB b (Ideal.mem_span_singleton_self b)
  have hKRa : K ⊓ Ideal.span {a} = ⊥ := by
    by_contra hne
    have hmeet := hess.2 (K ⊓ Ideal.span {a}) inf_le_right hne
    have hzero : (Ideal.span {a} ⊓ Ideal.span {b}) ⊓ (K ⊓ Ideal.span {a}) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hzB : z ∈ Ideal.span {b} := hz.1.2
      have hzK : z ∈ K := hz.2.1
      have hz0 : z = 0 := Submodule.disjoint_def.mp hKmax.1 z hzB hzK
      simpa using hz0
    exact hmeet hzero
  set u : R := c * v + (1 - c) with hu
  have hku : ∀ k ∈ K, k * u = k := by
    intro k hk
    simp only [hu, mul_add, mul_sub, mul_one]
    rw [← mul_assoc, hcK k hk, zero_mul, zero_add, sub_zero]
  have hbu : b * u = a := by
    rw [hu, mul_add, mul_sub, mul_one]
    rw [← mul_assoc, hbc, sub_self, add_zero]
    exact hv.symm
  have hzero : ∀ y ∈ K ⊔ Ideal.span {b}, y * u = 0 → y = 0 := by
    intro y hy hyu
    obtain ⟨k, hkK, l, hlB, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hlB
    rw [add_mul, mul_assoc, hbu, hku k hkK] at hyu
    have hkA : k ∈ Ideal.span {a} := by
      have hkneg : k = -(r * a) := by
        rw [eq_neg_iff_add_eq_zero]
        exact hyu
      rw [hkneg]
      exact Ideal.mem_span_singleton'.mpr ⟨-r, neg_mul r a⟩
    have hk0 : k = 0 := by
      have hmem : k ∈ K ⊓ Ideal.span {a} := ⟨hkK, hkA⟩
      rw [hKRa] at hmem
      simpa using hmem
    have hra0 : r * a = 0 := by
      rw [hk0, zero_add] at hyu
      exact hyu
    have hrb0 : r * b = 0 := by
      rw [hw, ← mul_assoc, hra0, zero_mul]
    rw [hk0, hrb0, add_zero]
  have hsupEss : IsEssential (K ⊔ Ideal.span {b}) := by
    rw [sup_comm]
    exact isEssential_sup_of_maximal_disjoint hKmax
  have hannBot : leftAnnihilator ({u} : Set R) = ⊥ := by
    by_contra hne
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hsupEss _ hne)
    exact hz0 (hzero z hz.1 (mem_leftAnnihilator_singleton.mp hz.2))
  have hann : ∀ x : R, x * u = 0 → x = 0 := by
    intro x hx
    have hxmem : x ∈ leftAnnihilator ({u} : Set R) := mem_leftAnnihilator_singleton.mpr hx
    have hxbot : x ∈ (⊥ : Ideal R) := hannBot ▸ hxmem
    simpa using hxbot
  obtain ⟨u', hu'⟩ := (P_95_iff R).mp (T_160 hfi) u 1 fun x hx => by
    rw [hann x hx]
    simp
  have hu'u : u' * u = 1 := hdf.mul_eq_one_symm hu'.symm
  exact ⟨u, ⟨⟨u, u', hu'.symm, hu'u⟩, rfl⟩, hbu.symm⟩

end FIMcCoyUGP

variable {R : Type u} [Ring R]

/-- **T_102381** (matching `T_102381/LOG.yaml`, `2:108 ∧ 2:156 ⟹ 3:157`):
*left FI-injective ∧ left McCoy ⟹ right UGP.* -/
@[dart_ring_theorem]
theorem T_102381 : P_108.left R ∧ P_156.left R → P_157.right R :=
  fun ⟨hfi, hmc⟩ => FIMcCoyUGP.p157_right hfi hmc

/-- Mirror of `T_102381`: *right FI-injective ∧ right McCoy ⟹ left UGP.* -/
theorem T_102381_mirror : P_108.right R ∧ P_156.right R → P_157.left R := by
  rintro ⟨hfi, hmc⟩
  exact (RingProperty.left_iff_right_op R).mpr (T_102381 (R := Rᵐᵒᵖ) ⟨hfi, hmc⟩)

end DartLean
