module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.Distributive.AzumayaExchange
public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Radicals.CampsDicksWF
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_100270
public import DartLean.Slop.RingTheorems.T_118
import TauCeti.RingTheory.Idempotents.Jacobson

@[expose] public section

universe u

namespace DartLean

/-! # `T_102042` — ACC on annihilators, CS and co-Hopfianity imply semiprimary

**Statement.**  A right ACC annihilator ring that is right CS and right co-Hopfian is
semiprimary.

**Proof.**  Work left-handedly (the right-handed statement follows by passing to `Rᵐᵒᵖ`; `P_20`
is symmetric).  In a left CS ring with ACC on left annihilators and co-Hopfianity on the left:

* ACC on left annihilators makes `R` orthogonally finite (`T_118`), so with left CS it has finite
  left uniform dimension (`T_100245`).  Thus `R` is left Goldie (`P_86`).
* Every element `a` of `J(R)` is nilpotent.  Choose `n ≥ 1` with `l(a ^ n) = l(a ^ (2n))`
  (`n = N + 1` for a stabilization index `N` of `l(a^k)`).  Put `b = a ^ n`.  Directly,
  `R b ∩ l(b) = 0`.  Split `R = D ⊕ E` with `l(b)` essential in `D` (if `l(b) = 0`, take
  `D = 0, E = R`).  Write `E = R e` with `e` idempotent.  If `y ∈ E` and `y b e = 0`, then
  `y b ∈ R b ∩ D = 0`, so `y ∈ l(b) ∩ E ⊆ D ∩ E = 0`: the map `y ↦ y b e` is injective on `E`.
  Extending it by the identity on `D` gives right multiplication by `g = 1 - e + e b e`, whose
  zero kernel yields a unit by `P_83`.  Hence `y ↦ y b e` is onto `E`; its image lies in `J(R)`,
  so `e ∈ E ⊆ J(R)`, forcing `e = 0` and `E = 0`.  Then `l(b)` is essential in all of `R`, and
  its disjointness from `R b` forces `b = 0`.  Thus `J(R)` is a nil ideal.
* Lanski's theorem (`T_100270`) makes `J(R)` nilpotent.  Camps–Dicks (`Theorem 3`) makes
  `R ⧸ J(R)` semisimple from ACC on left annihilators and left co-Hopfianity.

**Ingredients.**  A. W. Chatters and C. R. Hajarnavis, *Rings with Chain Conditions* (1980),
Theorem 1.35 (Lanski); R. Camps and W. Dicks, *On semilocal rings*, Israel J. Math. 81 (1993),
Theorem 3.  The reduction of `J(R)` to a nil ideal using CS and co-Hopfianity is proved here; it
gives the same-side weakening of `T_100238`.

The left-handed form is `T_102042_left`; `T_102042` is the right-handed form in
`T_102042/LOG.yaml` (`symmetric: false`). -/

variable {R : Type u} [Ring R]

/-- Core step: every element of the Jacobson radical is nilpotent under left ACC on annihilators,
left CS, and left co-Hopfianity. -/
private theorem T_102042_isNilpotent_of_mem_jacobson
    (h89 : P_89.left R) (h110 : P_110.left R) (h83 : P_83.left R) {a : R}
    (ha : a ∈ Ring.jacobson R) : IsNilpotent a := by
  classical
  -- Stabilize the ascending chain of left annihilators of powers of `a`.
  have hwf : WellFoundedGT (LeftAnnihilatorPoset R) := wellFoundedGT_leftAnnihilatorPoset h89
  let c : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun k => ⟨leftAnnihilator ({a ^ (k + 1)} : Set R), {a ^ (k + 1)}, rfl⟩,
      monotone_nat_of_le_succ fun k => by
        simpa [pow_succ] using leftAnnihilator_singleton_le_mul_right (a ^ (k + 1)) a⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (h := hwf) c
  let n : ℕ := N + 1
  have hn1 : 0 < n := Nat.succ_pos N
  have hK : leftAnnihilator ({a ^ n} : Set R) =
      leftAnnihilator ({a ^ (2 * n)} : Set R) := by
    have h := congrArg Subtype.val (hN (2 * N + 1) (by omega))
    have hpow : (2 * N + 1) + 1 = 2 * n := by omega
    simp only [c, OrderHom.coe_mk] at h
    rw [hpow] at h
    exact h
  let b : R := a ^ n
  have hbJ : b ∈ Ring.jacobson R := Ideal.pow_mem_of_mem _ ha n hn1
  have hKb : leftAnnihilator ({b} : Set R) = leftAnnihilator ({b * b} : Set R) := by
    have hpow : b * b = a ^ (2 * n) := by
      dsimp [b]
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    exact hK
  let K : Ideal R := leftAnnihilator ({b} : Set R)
  have hdisjspan : Ideal.span ({b} : Set R) ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx.1
    have hxK : (r * b) * b = 0 := mem_leftAnnihilator_singleton.mp hx.2
    have hr : r * (b * b) = 0 := by rw [← mul_assoc]; exact hxK
    have hrℓ : r ∈ leftAnnihilator ({b} : Set R) := by
      rw [hKb]
      exact mem_leftAnnihilator_singleton.mpr hr
    exact mem_leftAnnihilator_singleton.mp hrℓ
  -- Split off a direct summand in which `K = l(b)` is essential.
  have hsplit : ∃ D E : Ideal R, IsCompl D E ∧ IsEssentialIn K D := by
    by_cases hK0 : K = ⊥
    · refine ⟨⊥, ⊤, isCompl_bot_top, ?_⟩
      refine ⟨hK0 ▸ le_rfl, fun L hL hL0 => ?_⟩
      exact absurd (le_bot_iff.mp hL) hL0
    · obtain ⟨D, ⟨E, hcompl⟩, hess⟩ := h110 K hK0
      exact ⟨D, E, hcompl, hess⟩
  obtain ⟨D, E, hcompl, hess⟩ := hsplit
  -- Realize `E` and `D` as complementary principal ideals generated by an idempotent.
  obtain ⟨e, he, hEspan, hDspan⟩ :=
    AzumayaExchange.exists_idempotent_of_isCompl hcompl.symm.sup_eq_top
      hcompl.symm.inf_eq_bot
  have he_mem_E : e ∈ E := by
    rw [← hEspan]
    exact Ideal.mem_span_singleton_self e
  have hmul_e_mem_E : ∀ x : R, x * e ∈ E := fun x => by
    rw [← hEspan]
    exact Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩
  have hmul_one_sub_mem_D : ∀ x : R, x * (1 - e) ∈ D := fun x => by
    rw [← hDspan]
    exact Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩
  have hspanD : Ideal.span ({b} : Set R) ⊓ D = ⊥ := by
    by_contra hne
    have hKinter : K ⊓ (Ideal.span ({b} : Set R) ⊓ D) ≠ ⊥ :=
      hess.2 (Ideal.span ({b} : Set R) ⊓ D) inf_le_right hne
    have hle : K ⊓ (Ideal.span ({b} : Set R) ⊓ D) ≤ ⊥ := by
      refine le_trans ?_ (le_of_eq hdisjspan)
      intro x hx
      exact ⟨hx.2.1, hx.1⟩
    exact hKinter (le_bot_iff.mp hle)
  -- The map `y ↦ y * b * e` is injective on `E`.
  have hinj : ∀ y ∈ E, y * b * e = 0 → y = 0 := by
    intro y hy hye
    have hyb_span : y * b ∈ Ideal.span ({b} : Set R) :=
      Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩
    have hyb_D : y * b ∈ D := by
      have hdecomp : y * b = (y * b) * e + (y * b) * (1 - e) := by
        rw [mul_sub, mul_one]
        abel
      have hval : y * b = (y * b) * (1 - e) := by
        calc y * b = (y * b) * e + (y * b) * (1 - e) := hdecomp
          _ = 0 + (y * b) * (1 - e) := by rw [hye]
          _ = (y * b) * (1 - e) := zero_add _
      exact hval ▸ hmul_one_sub_mem_D (y * b)
    have hyb0 : y * b = 0 := by
      have hmem : y * b ∈ Ideal.span ({b} : Set R) ⊓ D := ⟨hyb_span, hyb_D⟩
      rw [hspanD] at hmem
      simpa using hmem
    have hyK : y ∈ K := mem_leftAnnihilator_singleton.mpr hyb0
    have hmem : y ∈ D ⊓ E := ⟨hess.le hyK, hy⟩
    rw [hcompl.inf_eq_bot] at hmem
    simpa using hmem
  -- Extend the injective map to `R` by the identity on `D`; this is right multiplication by
  -- `g = 1 - e + e * b * e`, so `P_83` makes `g` a unit.
  let g : R := 1 - e + e * b * e
  have hg_kernel : ∀ x : R, x * g = 0 → x = 0 := by
    intro x hxg
    have hx_form : x * g = x * (1 - e) + (x * e) * b * e := by
      dsimp [g]
      rw [mul_add, mul_sub, mul_one]
      congr 1
      noncomm_ring
    have hsum : x * (1 - e) + (x * e) * b * e = 0 := by
      rw [← hx_form, hxg]
    have hzD : x * (1 - e) ∈ D := hmul_one_sub_mem_D x
    have hwE : (x * e) * b * e ∈ E := hmul_e_mem_E ((x * e) * b)
    have hzE : x * (1 - e) ∈ E := by
      have hz : x * (1 - e) = -((x * e) * b * e) := by
        rw [eq_neg_iff_add_eq_zero]
        exact hsum
      rw [hz]
      exact E.neg_mem hwE
    have hz0 : x * (1 - e) = 0 := by
      have hmem : x * (1 - e) ∈ D ⊓ E := ⟨hzD, hzE⟩
      rw [hcompl.inf_eq_bot] at hmem
      simpa using hmem
    have hw0 : (x * e) * b * e = 0 := by
      rw [hz0, zero_add] at hsum
      exact hsum
    have hxe0 : x * e = 0 := hinj (x * e) (hmul_e_mem_E x) hw0
    have hxeq : x = x * e := by
      calc x = x * e + x * (1 - e) := by rw [mul_sub, mul_one]; abel
        _ = x * e := by rw [hz0, add_zero]
    exact hxeq.trans hxe0
  have hgunit : IsUnit g := h83 g hg_kernel
  -- Surjectivity onto `E` and the image lying in `J(R)` force `E = 0`.
  have hE_le_J : E ≤ Ring.jacobson R := by
    intro y hyE
    obtain ⟨u, hu⟩ := hgunit
    let x : R := y * ↑u⁻¹
    have hx : x * g = y := by
      dsimp [x]
      rw [← hu]
      simp [mul_assoc]
    have hx_form : x * g = x * (1 - e) + (x * e) * b * e := by
      dsimp [g]
      rw [mul_add, mul_sub, mul_one]
      congr 1
      noncomm_ring
    have hzD : x * (1 - e) ∈ D := hmul_one_sub_mem_D x
    have hwE : (x * e) * b * e ∈ E := hmul_e_mem_E ((x * e) * b)
    have hzE : x * (1 - e) ∈ E := by
      have hz : x * (1 - e) = y - (x * e) * b * e := by
        rw [← hx, hx_form]
        abel
      rw [hz]
      exact E.sub_mem hyE hwE
    have hz0 : x * (1 - e) = 0 := by
      have hmem : x * (1 - e) ∈ D ⊓ E := ⟨hzD, hzE⟩
      rw [hcompl.inf_eq_bot] at hmem
      simpa using hmem
    have hweq : (x * e) * b * e = y := by
      have := hx_form
      rw [hx, hz0, zero_add] at this
      exact this.symm
    rw [← hweq]
    have hxbJ : (x * e) * b ∈ Ring.jacobson R :=
      (Ring.jacobson R).mul_mem_left (x * e) hbJ
    exact (Ring.jacobson R).mul_mem_right e hxbJ
  have heJ : e ∈ Ring.jacobson R := hE_le_J he_mem_E
  have he0 : e = 0 := IsIdempotentElem.eq_zero_of_mem_jacobson he heJ
  have hEbot : E = ⊥ := by
    rw [← hEspan, he0]
    simp
  have hDtop : D = ⊤ := by
    have hc : IsCompl D ⊥ := hEbot ▸ hcompl
    exact eq_top_of_isCompl_bot hc
  have hess_top : IsEssentialIn K ⊤ := by
    rwa [hDtop] at hess
  have hKess : IsEssential K := isEssentialIn_top_iff.mp hess_top
  have hspan_bot : Ideal.span ({b} : Set R) = ⊥ := by
    by_contra hne
    have hmeet := hKess (Ideal.span ({b} : Set R)) hne
    have hbot : K ⊓ Ideal.span ({b} : Set R) = ⊥ := by
      rw [inf_comm]
      exact hdisjspan
    exact hmeet hbot
  have hb0 : b = 0 := by
    have hmem : b ∈ Ideal.span ({b} : Set R) := Ideal.mem_span_singleton_self b
    rw [hspan_bot] at hmem
    simpa using hmem
  exact ⟨n, hb0⟩

/-- Left-handed form of `T_102042`: left ACC on annihilators, left CS and left co-Hopfianity
imply semiprimary. -/
theorem T_102042_left : P_89.left R ∧ P_110.left R ∧ P_83.left R → P_20 R := by
  rintro ⟨h89, h110, h83⟩
  have h22 : P_22 R := fun a ha => T_102042_isNilpotent_of_mem_jacobson h89 h110 h83 ha
  have h39 : P_39 R := T_118 (Or.inl h89)
  have h85 : P_85.left R := CSOrthFinite.P_85_left_of_P_110_left h39 h110
  have h86 : P_86.left R := ⟨h85, wellFoundedGT_leftAnnihilatorPoset h89⟩
  have h21 : P_21 R := T_100270_left ⟨h86, h22⟩
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    CampsDicks.isSemisimpleRing_quotient_jacobson_of_P89_P83 h89 h83
  exact ⟨hss, h21⟩

/-- **T_102042** (DaRT side codes `3, 3, 3 ⟹ 0`, `symmetric: false`): right ACC on annihilators,
right CS and right co-Hopfianity imply semiprimary. -/
@[dart_ring_theorem]
theorem T_102042 : P_89.right R ∧ P_110.right R ∧ P_83.right R → P_20 R := fun ⟨h89, h110, h83⟩ =>
  (P_20.symmetric_iff R).mpr (T_102042_left (R := Rᵐᵒᵖ) ⟨h89, h110, h83⟩)

end DartLean
