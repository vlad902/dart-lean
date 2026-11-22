module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Distributive.SerialAnnihilator
public import DartLean.Slop.Divisibility.PIRSerial
public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.Slop.RingTheorems.T_100002

@[expose] public section

universe u

namespace DartLean

/-! # `T_101239` — semiprimary ∧ serial (L) ∧ CS (R) ⟹ serial (R)

**Source.**  None: this project's own proof.

**Proof.**  Write `J = J(R)`, `Jᴺ = 0`, and `1 = ∑ xₗ` with idempotents `xₗ` such that every
`R xₗ` is uniserial (left serial).  Right CS makes `eR` uniform for every primitive idempotent `e`;
we show such a uniform `eR` is uniserial.  "Depth" means `J`-adic depth in `R`.

1. *(`mem_jacobson_mul_of_not_dvd`)*  For `u, v ∈ R xₗ` with `v ∈ R u`, `u ∉ R v`: `v ∈ J u`.
   The `R`-module `Ru / J u` is semisimple (`R/J` is semisimple) and uniserial, so its
   submodule `R v̄` is `0` or everything; in the second case `u = r v + j u`, and `1 - j` is a
   unit, so `u ∈ R v`.
2. *(`mem_jacobson_mul_of_mul_eq_zero`)*  For `u, w ∈ R xₗ` with `u r ≠ 0 = w r`: `w ∈ J u`
   (comparability in `R xₗ` plus step 1).
3. *(`key`)*  Let `a ∈ eR xᵢ ∩ Jᵐ`, `y ∈ eR xᵢ'` of exact depth `k ≤ m`, and `0 ≠ c = a r₀ = y r₀'`.
   Pick `l` with `c xₗ ≠ 0`, put `r = xᵢ r₀ xₗ`, `r' = xᵢ' r₀' xₗ` (so `a r = y r' = c xₗ`), and
   compare `r, r'` in the uniserial `R xₗ`.  If `r' = t r`, then `(y t − a) xᵢ` kills `r`, so by
   step 2 it is `j a ∈ Jᵐ⁺¹`: `a ∈ yR + (eR ∩ Jᵐ⁺¹)`.  Otherwise step 1 gives `r = j r'`; then
   `(a j − y) xᵢ'` kills `r'`, so lies in `J y`, forcing `y ∈ Jᵏ⁺¹`, a contradiction.
4. *(`layer`)*  Summing over the `z xₗ`: every `z ∈ eR ∩ Jᵐ` lies in `yR + (eR ∩ Jᵐ⁺¹)` for every
   `y ∈ eR` of exact depth `k ≤ m` (uniformity supplies the `c` of step 3).
5. *(`mem_mul_of_depth`)*  Downward induction on `m` (as `Jᴺ = 0`): `z ∈ yR`.  Comparing depths,
   any two elements of `eR` are comparable.

This avoids any division-ring dimension count: only uniseriality of the `R xₗ`, semisimplicity of `R/J` and nilpotency of `J` are
used, besides uniformity of the `eR`. -/

namespace SemiprimarySerial

open MulOpposite

section Core

variable {R : Type u} [Ring R]

/-- Elements of `J • ⊤` inside the principal left ideal `R u` are `J`-multiples of `u`. -/
theorem exists_mem_jacobson_of_mem_smul {u : R} {p : Ideal.span {u}}
    (hp : p ∈ (Ring.jacobson R • ⊤ : Submodule R (Ideal.span {u}))) :
    ∃ j ∈ Ring.jacobson R, (p : R) = j * u := by
  refine Submodule.smul_induction_on hp (fun j hj m _ => ?_) (fun p q ⟨j, hj, hp⟩ ⟨j', hj', hq⟩ =>
    ⟨j + j', add_mem hj hj', by rw [Submodule.coe_add, hp, hq, add_mul]⟩)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp m.property
  refine ⟨j * t, Ideal.mul_mem_right _ _ hj, ?_⟩
  change j * (m : R) = j * t * u
  rw [← ht, mul_assoc]

theorem mem_pow_succ_left {m : ℕ} {j a : R} (hj : j ∈ Ring.jacobson R)
    (ha : a ∈ Ring.jacobson R ^ m) : j * a ∈ Ring.jacobson R ^ (m + 1) := by
  rw [Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul hj ha

theorem mem_pow_succ_right {m : ℕ} {j a : R} (hj : j ∈ Ring.jacobson R)
    (ha : a ∈ Ring.jacobson R ^ m) : a * j ∈ Ring.jacobson R ^ (m + 1) := by
  rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
  exact Ideal.mul_mem_mul ha hj

variable [IsSemiprimaryRing R] {xl : R}
  (hrow : ∀ a b : R, (∃ r, a * xl = r * (b * xl)) ∨ (∃ r, b * xl = r * (a * xl)))
include hrow

/-- **Step 1.**  In a uniserial `R xₗ` over a semiprimary ring, if `v ∈ R u` but `u ∉ R v` then
`v ∈ J u`. -/
theorem mem_jacobson_mul_of_not_dvd {u v : R} (hu : u * xl = u) (hvu : ∃ t, v = t * u)
    (huv : ¬ ∃ t, u = t * v) : ∃ j ∈ Ring.jacobson R, v = j * u := by
  set I : Ideal R := Ideal.span {u}
  set N : Submodule R I := Ring.jacobson R • ⊤
  have hmemI : ∀ p : I, (p : R) * xl = p := by
    intro p
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp p.property
    rw [← ht, mul_assoc, hu]
  have htor : Module.IsTorsionBySet R (I ⧸ N) (Ring.jacobson R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    exact fun m i hi => Submodule.smul_mem_smul hi trivial
  let _ := htor.module
  have : IsSemisimpleModule R (I ⧸ N) :=
    (htor.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2
      inferInstance
  -- the quotient is uniserial
  have hchain : ∀ A B : Submodule R (I ⧸ N), A ≤ B ∨ B ≤ A := by
    intro A B
    by_contra hcon
    push Not at hcon
    obtain ⟨hAB, hBA⟩ := hcon
    obtain ⟨a, haA, haB⟩ := Set.not_subset.mp hAB
    obtain ⟨b, hbB, hbA⟩ := Set.not_subset.mp hBA
    induction a using Submodule.Quotient.induction_on with | H a => ?_
    induction b using Submodule.Quotient.induction_on with | H b => ?_
    rcases hrow a b with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hmemI, hmemI] at hr
      have : a = r • b := Subtype.ext hr
      exact haB (by rw [this, Submodule.Quotient.mk_smul]; exact B.smul_mem r hbB)
    · rw [hmemI, hmemI] at hr
      have : b = r • a := Subtype.ext hr
      exact hbA (by rw [this, Submodule.Quotient.mk_smul]; exact A.smul_mem r haA)
  have hvI : v ∈ I := by
    obtain ⟨t, ht⟩ := hvu
    exact Ideal.mem_span_singleton'.mpr ⟨t, ht.symm⟩
  have huI : u ∈ I := Ideal.mem_span_singleton_self u
  set A : Submodule R (I ⧸ N) := R ∙ Submodule.Quotient.mk (⟨v, hvI⟩ : I)
  obtain ⟨C, hC⟩ := exists_isCompl A
  rcases hchain A C with hle | hle
  · -- `v̄ = 0`
    have hA : A = ⊥ := eq_bot_iff.mpr (hC.inf_eq_bot ▸ le_inf le_rfl hle)
    have h0 : Submodule.Quotient.mk (⟨v, hvI⟩ : I) = (0 : I ⧸ N) := by
      rw [← Submodule.mem_bot R, ← hA]
      exact Submodule.mem_span_singleton_self _
    exact exists_mem_jacobson_of_mem_smul ((Submodule.Quotient.mk_eq_zero N).mp h0)
  · -- `R v̄` is everything: `u ∈ R v`
    have hCb : C = ⊥ := eq_bot_iff.mpr (hC.inf_eq_bot ▸ le_inf hle le_rfl)
    have hAt : A = ⊤ := by simpa [hCb] using hC.sup_eq_top
    have huA : Submodule.Quotient.mk (⟨u, huI⟩ : I) ∈ A := hAt ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp huA
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hr
    obtain ⟨j, hj, hjr⟩ := exists_mem_jacobson_of_mem_smul hr
    -- `r v - u = j u`, so `(1 + j) u = r v`
    have hjr' : r * v - u = j * u := hjr
    have hunit : IsUnit (1 + j) := by
      simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj) 1
    obtain ⟨w, hw⟩ := hunit.exists_left_inv
    have h1 : (1 + j) * u = r * v := by rw [add_mul, one_mul, ← hjr']; abel
    exfalso
    apply huv
    refine ⟨w * r, ?_⟩
    calc u = w * ((1 + j) * u) := by rw [← mul_assoc, hw, one_mul]
      _ = w * r * v := by rw [h1, mul_assoc]

/-- **Step 2.**  In a uniserial `R xₗ`: `u r ≠ 0 = w r` forces `w ∈ J u`. -/
theorem mem_jacobson_mul_of_mul_eq_zero {u w r : R} (hu : u * xl = u) (hw : w * xl = w)
    (hur : u * r ≠ 0) (hwr : w * r = 0) : ∃ j ∈ Ring.jacobson R, w = j * u := by
  rcases hrow w u with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [hw, hu] at ht
    refine mem_jacobson_mul_of_not_dvd hrow hu ⟨t, ht⟩ ?_
    rintro ⟨t', ht'⟩
    exact hur (by rw [ht', mul_assoc, hwr, mul_zero])
  · rw [hw, hu] at ht
    exact absurd (by rw [ht, mul_assoc, hwr, mul_zero]) hur

end Core

section Main

variable {R : Type u} [Ring R] [IsSemiprimaryRing R] {κ : Type*} [Fintype κ] {x : κ → R}
  (hsum : ∑ l, x l = 1) (hidem : ∀ l, IsIdempotentElem (x l))
  (hrow : ∀ l (a b : R), (∃ r, a * x l = r * (b * x l)) ∨ (∃ r, b * x l = r * (a * x l)))
include hsum hidem hrow

/-- **Step 3**, for "pure" elements `a = a xᵢ`, `y = y xᵢ'`. -/
theorem key {e : R} {i i' : κ} {m k : ℕ} (hkm : k ≤ m) {a y : R} (hae : e * a = a)
    (hai : a * x i = a) (ham : a ∈ Ring.jacobson R ^ m) (hye : e * y = y) (hyi : y * x i' = y)
    (hyk : y ∈ Ring.jacobson R ^ k) (hyk1 : y ∉ Ring.jacobson R ^ (k + 1)) {c r₀ r₀' : R}
    (hc0 : c ≠ 0) (hca : c = a * r₀) (hcy : c = y * r₀') :
    ∃ t w, a = y * t + w ∧ e * w = w ∧ w ∈ Ring.jacobson R ^ (m + 1) := by
  obtain ⟨l, hl⟩ : ∃ l, c * x l ≠ 0 := by
    by_contra h
    push Not at h
    apply hc0
    rw [← mul_one c, ← hsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  set r := x i * r₀ * x l with hr_def
  set r' := x i' * r₀' * x l with hr'_def
  have har : a * r = c * x l := by
    rw [hr_def, ← mul_assoc, ← mul_assoc, hai, hca]
  have hyr : y * r' = c * x l := by
    rw [hr'_def, ← mul_assoc, ← mul_assoc, hyi, hcy]
  have hrl : r * x l = r := by rw [hr_def, mul_assoc, (hidem l).eq]
  have hr'l : r' * x l = r' := by rw [hr'_def, mul_assoc, (hidem l).eq]
  have hir : x i * r = r := by rw [hr_def, ← mul_assoc, ← mul_assoc, (hidem i).eq]
  have hir' : x i' * r' = r' := by rw [hr'_def, ← mul_assoc, ← mul_assoc, (hidem i').eq]
  by_cases hcase : ∃ t, r' = t * r
  · obtain ⟨t, ht⟩ := hcase
    have hw0i : (y * t - a) * x i * x i = (y * t - a) * x i := by
      rw [mul_assoc, (hidem i).eq]
    have hw0r : (y * t - a) * x i * r = 0 := by
      rw [mul_assoc, hir, sub_mul, mul_assoc, ← ht, hyr, har, sub_self]
    obtain ⟨j, hj, hw0⟩ := mem_jacobson_mul_of_mul_eq_zero (hrow i) hai hw0i
      (by rw [har]; exact hl) hw0r
    have hw0' : y * (t * x i) - a = j * a := by
      rw [← hw0, sub_mul, hai, mul_assoc]
    refine ⟨t * x i, -(j * a), ?_, ?_, neg_mem (mem_pow_succ_left hj ham)⟩
    · rw [← hw0']; abel
    · rw [← hw0', mul_neg, mul_sub, ← mul_assoc, hye, hae]
  · exfalso
    have hrr' : ∃ t, r = t * r' := by
      rcases hrow l r r' with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [hrl, hr'l] at ht; exact ⟨t, ht⟩
      · rw [hrl, hr'l] at ht; exact absurd ⟨t, ht⟩ hcase
    obtain ⟨j, hj, hrj⟩ := mem_jacobson_mul_of_not_dvd (hrow l) hr'l hrr' hcase
    have hw1i : (a * j - y) * x i' * x i' = (a * j - y) * x i' := by
      rw [mul_assoc, (hidem i').eq]
    have hw1r : (a * j - y) * x i' * r' = 0 := by
      rw [mul_assoc, hir', sub_mul, mul_assoc, ← hrj, har, hyr, sub_self]
    obtain ⟨j₁, hj₁, hw1⟩ := mem_jacobson_mul_of_mul_eq_zero (hrow i') hyi hw1i
      (by rw [hyr]; exact hl) hw1r
    apply hyk1
    have hy : y = a * j * x i' - j₁ * y := by
      rw [← hw1, sub_mul, hyi]; abel
    rw [hy]
    refine sub_mem ?_ (mem_pow_succ_left hj₁ hyk)
    refine Ideal.mul_mem_right _ _ ?_
    exact Ideal.pow_le_pow_right (Nat.succ_le_succ hkm) (mem_pow_succ_right hj ham)

variable {e : R}
  (huni : ∀ a b : R, e * a = a → e * b = b → a ≠ 0 → b ≠ 0 →
    ∃ c, c ≠ 0 ∧ (∃ r, c = a * r) ∧ ∃ r, c = b * r)
include huni

/-- **Step 4.** -/
theorem layer {m k : ℕ} (hkm : k ≤ m) {z y : R} (hze : e * z = z)
    (hzm : z ∈ Ring.jacobson R ^ m) (hye : e * y = y) (hyk : y ∈ Ring.jacobson R ^ k)
    (hyk1 : y ∉ Ring.jacobson R ^ (k + 1)) :
    ∃ t w, z = y * t + w ∧ e * w = w ∧ w ∈ Ring.jacobson R ^ (m + 1) := by
  obtain ⟨i', hi'⟩ : ∃ i', y * x i' ∉ Ring.jacobson R ^ (k + 1) := by
    by_contra h
    push Not at h
    apply hyk1
    rw [← mul_one y, ← hsum, Finset.mul_sum]
    exact sum_mem fun l _ => h l
  have hy'e : e * (y * x i') = y * x i' := by rw [← mul_assoc, hye]
  have hy'i : y * x i' * x i' = y * x i' := by rw [mul_assoc, (hidem i').eq]
  have hy'k : y * x i' ∈ Ring.jacobson R ^ k := Ideal.mul_mem_right _ _ hyk
  have hy'0 : y * x i' ≠ 0 := fun h => hi' (h ▸ zero_mem _)
  have hl : ∀ l, ∃ t w, z * x l = y * t + w ∧ e * w = w ∧ w ∈ Ring.jacobson R ^ (m + 1) := by
    intro l
    by_cases hz0 : z * x l = 0
    · exact ⟨0, 0, by rw [hz0, mul_zero, add_zero], mul_zero e, zero_mem _⟩
    have hze' : e * (z * x l) = z * x l := by rw [← mul_assoc, hze]
    obtain ⟨c, hc0, ⟨r₀, hr₀⟩, ⟨r₀', hr₀'⟩⟩ := huni _ _ hze' hy'e hz0 hy'0
    obtain ⟨t, w, h1, h2, h3⟩ := key hsum hidem hrow hkm hze' (by rw [mul_assoc, (hidem l).eq])
      (Ideal.mul_mem_right _ _ hzm) hy'e hy'i hy'k hi' hc0 hr₀ hr₀'
    exact ⟨x i' * t, w, by rw [h1, mul_assoc], h2, h3⟩
  choose T W hz hW hWm using hl
  refine ⟨∑ l, T l, ∑ l, W l, ?_, ?_, sum_mem fun l _ => hWm l⟩
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_one z, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => hz l
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => hW l

/-- **Step 5.**  An element of `eR ∩ Jᵐ` lies in `yR` for every `y ∈ eR` of exact depth
`k ≤ m`. -/
theorem mem_mul_of_depth {N : ℕ} (hN : Ring.jacobson R ^ N = ⊥) :
    ∀ n m, N ≤ m + n → ∀ z, e * z = z → z ∈ Ring.jacobson R ^ m → ∀ y k, e * y = y →
      y ∈ Ring.jacobson R ^ k → y ∉ Ring.jacobson R ^ (k + 1) → k ≤ m → ∃ t, z = y * t := by
  intro n
  induction n with
  | zero =>
    intro m hm z _ hz y k _ _ _ _
    have : z ∈ Ring.jacobson R ^ N := Ideal.pow_le_pow_right (by omega) hz
    rw [hN, Submodule.mem_bot] at this
    exact ⟨0, by rw [this, mul_zero]⟩
  | succ n ih =>
    intro m hm z hze hz y k hye hyk hyk1 hkm
    obtain ⟨t, w, h1, h2, h3⟩ := layer hsum hidem hrow huni hkm hze hz hye hyk hyk1
    obtain ⟨t', ht'⟩ := ih (m + 1) (by omega) w h2 h3 y k hye hyk hyk1 (by omega)
    exact ⟨t + t', by rw [h1, ht', mul_add]⟩

omit [IsSemiprimaryRing R] hsum hidem hrow huni in
theorem exists_depth {N : ℕ} (hN : Ring.jacobson R ^ N = ⊥) {a : R} (ha : a ≠ 0) :
    ∃ k, a ∈ Ring.jacobson R ^ k ∧ a ∉ Ring.jacobson R ^ (k + 1) := by
  classical
  have hex : ∃ n, a ∉ Ring.jacobson R ^ n := ⟨N, by rw [hN, Submodule.mem_bot]; exact ha⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_add_one_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  refine ⟨k, ?_, hk ▸ Nat.find_spec hex⟩
  have := Nat.find_min hex (show k < Nat.find hex by omega)
  simpa using this

/-- **A uniform `eR` is uniserial**, for `R` semiprimary and left serial. -/
theorem chain (a b : R) (hae : e * a = a) (hbe : e * b = b) :
    (∃ r, a = b * r) ∨ (∃ r, b = a * r) := by
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  rw [Submodule.zero_eq_bot] at hN
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by rw [ha, mul_zero]⟩
  by_cases hb : b = 0
  · exact Or.inr ⟨0, by rw [hb, mul_zero]⟩
  obtain ⟨ka, ha1, ha2⟩ := exists_depth hN ha
  obtain ⟨kb, hb1, hb2⟩ := exists_depth hN hb
  rcases le_total ka kb with h | h
  · exact Or.inr (mem_mul_of_depth hsum hidem hrow huni hN N kb (by omega) b hbe hb1 a ka hae
      ha1 ha2 h)
  · exact Or.inl (mem_mul_of_depth hsum hidem hrow huni hN N ka (by omega) a hae ha1 b kb hbe
      hb1 hb2 h)

end Main

section Serial

variable {R : Type u} [Ring R]

/-- **semiprimary ∧ serial (L) ∧ CS (R) ⟹ serial (R).** -/
theorem P_77_right (h20 : P_20 R) (h77 : P_77.left R) (h110 : P_110.right R) :
    P_77.right R := by
  classical
  have : IsSemiprimaryRing R := h20
  obtain ⟨κ, _, x, hxsum, hxidem, hxcol⟩ := SerialAnn.exists_idempotents h77
  have h39 : P_39 R := (T_100002 (R := R)).mpr
    (KaschACCP.P_25_of_isSemiperfectRing IsSemiprimaryRing.isSemiperfectRing) |>.2
  have h39op : P_39 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_39).mp h39
  obtain ⟨n, e, hcomp, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (R := Rᵐᵒᵖ) h39op
  have hcs : IsCSRing Rᵐᵒᵖ := isCSRing_of_P_110 h110
  refine PIRSerial.P_77_left_of_completeOrthogonalIdempotents hcomp fun i N N' hN hN' => ?_
  have hei := (hprim i).isIdempotentElem
  have hmem : ∀ z : Rᵐᵒᵖ, z ∈ Ideal.span {e i} ↔ z * e i = z := fun z =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hei
  -- uniformity of `(e i) R`, read in `R`
  have huni : ∀ a b : R, unop (e i) * a = a → unop (e i) * b = b → a ≠ 0 → b ≠ 0 →
      ∃ c, c ≠ 0 ∧ (∃ r, c = a * r) ∧ ∃ r, c = b * r := by
    intro a b ha hb ha0 hb0
    have ha' : op a * e i = op a := by rw [← op_unop (e i), ← op_mul, ha]
    have hb' : op b * e i = op b := by rw [← op_unop (e i), ← op_mul, hb]
    have hne := CSOrthFinite.inf_ne_bot_of_le_span hcs (hprim i)
      (A := Ideal.span {op a}) (B := Ideal.span {op b})
      ((Ideal.span_singleton_le_iff_mem _).mpr ((hmem _).mpr ha'))
      ((Ideal.span_singleton_le_iff_mem _).mpr ((hmem _).mpr hb'))
      (fun h => ha0 (op_injective (by simpa using Ideal.span_singleton_eq_bot.mp h)))
      (fun h => hb0 (op_injective (by simpa using Ideal.span_singleton_eq_bot.mp h)))
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hc).1
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hc).2
    refine ⟨unop c, fun h => hc0 (unop_injective h), ⟨unop r₁, ?_⟩, ⟨unop r₂, ?_⟩⟩
    · rw [← hr₁, unop_mul, unop_op]
    · rw [← hr₂, unop_mul, unop_op]
  by_contra hcon
  push Not at hcon
  obtain ⟨hNN', hN'N⟩ := hcon
  obtain ⟨a, haN, haN'⟩ := IsConcreteLE.not_le_iff_exists.mp hNN'
  obtain ⟨b, hbN', hbN⟩ := IsConcreteLE.not_le_iff_exists.mp hN'N
  have ha : unop (e i) * unop a = unop a := by
    rw [← unop_mul, (hmem a).mp (hN haN)]
  have hb : unop (e i) * unop b = unop b := by
    rw [← unop_mul, (hmem b).mp (hN' hbN')]
  rcases chain hxsum hxidem hxcol huni (unop a) (unop b) ha hb with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : a = op r * b := by rw [← op_unop a, hr, op_mul, op_unop]
    exact haN' (this ▸ N'.smul_mem (op r) hbN')
  · have : b = op r * a := by rw [← op_unop b, hr, op_mul, op_unop]
    exact hbN (this ▸ N.smul_mem (op r) haN)

end Serial

end SemiprimarySerial

variable {R : Type u} [Ring R]

/-- **T_101239**: semiprimary ∧ serial (L) ∧ CS (R) ⟹ serial (R). -/
@[dart_ring_theorem]
theorem T_101239 : P_20 R ∧ P_77.left R ∧ P_110.right R → P_77.right R :=
  fun ⟨h20, h77, h110⟩ => SemiprimarySerial.P_77_right h20 h77 h110

/-- Mirror of **T_101239**: semiprimary ∧ serial (R) ∧ CS (L) ⟹ serial (L). -/
theorem T_101239_mirror : P_20 R ∧ P_77.right R ∧ P_110.left R → P_77.left R := by
  rintro ⟨h20, h77, h110⟩
  have := SemiprimarySerial.P_77_right (R := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_20).mp h20) h77
    ((P_110.well_defined (RingEquiv.opOp R)) h110)
  exact (P_77.well_defined (RingEquiv.opOp R).symm) this

end DartLean
