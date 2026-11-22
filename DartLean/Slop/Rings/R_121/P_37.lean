module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.Rings.R_121.P_3
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Multiplicative SkewMonoidAlgebra

namespace DartLean

universe u

namespace R_121

/-! # `RING_000121` has no nontrivial idempotents

This is the defining feature of the Zalesskii–Neroslavskii ring (A. E. Zalesskii and
O. M. Neroslavskii, *There exists a simple noetherian ring with divisors of zero but without
idempotents*, Comm. Algebra 5 (1977), 231–244; K. R. Goodearl, *Simple Noetherian rings — the
Zalesskii–Neroslavskii examples*, LNM 734 (1979), Example II, pp. 124–128).  Goodearl's proof is a
long coefficient induction (his formulas (4)–(15)).  We give a shorter **trace argument**:

* `tr : S → k`, the coefficient of `y⁰x⁰`, is a trace (`tr (st) = tr (ts)`) and is `h`-invariant.
* If `e = f + g h` is idempotent then (comparing `h`-coefficients) `(1 − f) g = g f^h`.
* If `g ≠ 0`, choose a weight `ℓ(a, b) = B a + b` injective on the support of `g` and write
  `g = u (1 − δ)` with `u = c y^b x^a` the `ℓ`-leading monomial (a unit) and `δ` supported in
  `ℓ ≤ −1`.  With `W = 1 + δ + ⋯ + δ^{N−1}` and `A = u⁻¹(1 − f)u`, the relation gives
  `A (1 − δ^N) = (1 − δ) f^h W`, hence `tr A − tr (A δ^N) = tr f^h − tr (f^h δ^N)`.  For `N`
  large both `A δ^N` and `f^h δ^N` are supported in `ℓ ≤ −1`, so their traces vanish, leaving
  `1 − tr f = tr f`, i.e. `1 = 2 tr f = 0` in characteristic `2`.
* If `g = 0` then `f` is an idempotent of the domain `S` (`S_mul_eq_zero`, by `ℓ`-leading terms).

(In characteristic `≠ 2` the same computation only gives `tr f = 1/2`, matching the idempotent
`(1 + h)/2`: characteristic `2` is exactly what the argument uses.)
-/

open R_121

variable (prm : R_121.Param.{u})

/-- The monomial `c y^b x^a` of the quantum torus `S`. -/
noncomputable abbrev mono (a b : ℤ) (c : prm.k) : R_121.S prm :=
  single (ofAdd a) (MonoidAlgebra.single (ofAdd b) c)

/-- The coefficient of `y^b x^a`. -/
noncomputable abbrev cf (s : R_121.S prm) (a b : ℤ) : prm.k :=
  (s.coeff (ofAdd a)).coeff (ofAdd b)

lemma cf_add (s s' : R_121.S prm) (a b : ℤ) :
    cf prm (s + s') a b = cf prm s a b + cf prm s' a b := by
  simp only [cf, coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_add]

lemma cf_neg (s : R_121.S prm) (a b : ℤ) : cf prm (-s) a b = -cf prm s a b := by
  simp only [cf, coeff_neg, Finsupp.neg_apply, MonoidAlgebra.coeff_neg]

lemma cf_sub (s s' : R_121.S prm) (a b : ℤ) :
    cf prm (s - s') a b = cf prm s a b - cf prm s' a b := by
  rw [sub_eq_add_neg, cf_add, cf_neg, ← sub_eq_add_neg]

lemma cf_zero (a b : ℤ) : cf prm 0 a b = 0 := by
  simp only [cf, coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MonoidAlgebra.coeff_zero]

lemma cf_sum {ι : Type*} (s : Finset ι) (F : ι → R_121.S prm) (a b : ℤ) :
    cf prm (∑ i ∈ s, F i) a b = ∑ i ∈ s, cf prm (F i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cf_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cf_add, ih]

lemma cf_mono (a b : ℤ) (c : prm.k) (a' b' : ℤ) :
    cf prm (mono prm a b c) a' b' = if a = a' ∧ b = b' then c else 0 := by
  classical
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [cf, mono, ha, hb]

lemma ext_cf {s s' : R_121.S prm} (h : ∀ a b, cf prm s a b = cf prm s' a b) : s = s' := by
  apply SkewMonoidAlgebra.ext
  intro g
  apply MonoidAlgebra.coeff_injective
  ext m
  exact h (toAdd g) (toAdd m)

lemma mono_mul (a b a' b' : ℤ) (c c' : prm.k) :
    mono prm a b c * mono prm a' b' c' =
      mono prm (a + a') (b + b') (c * c' * Lam prm (a * b')) := by
  simp only [mono, single_mul_single, R_121.smul_eq, QuantumTorus.autHom_single,
    MonoidAlgebra.single_mul_single, toAdd_ofAdd, one_mul, ← ofAdd_add, Lam, ← zpow_mul,
    mul_assoc]

lemma mono_zero_zero_one : mono prm 0 0 1 = 1 := by
  simp only [mono, ofAdd_zero, ← MonoidAlgebra.one_def, single_one_one]

lemma Lam_mul (m n : ℤ) : Lam prm m * Lam prm n = Lam prm (m + n) := by
  simp only [Lam, zpow_add, Units.val_mul]

lemma Lam_zero : Lam prm 0 = 1 := by simp [Lam]

lemma hInv_mono (a b : ℤ) (c : prm.k) :
    R_121.hInv prm (mono prm a b c) = mono prm (-a) (-b) c := by
  simp [R_121.hInv, mono, SkewGroup.flip_single, QuantumTorus.autHom_single]

/-- Induction over sums of monomials. -/
lemma S_induction {P : R_121.S prm → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hm : ∀ a b c, P (mono prm a b c)) (s : R_121.S prm) : P s := by
  induction s using SkewMonoidAlgebra.induction_on with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single g t =>
    induction t using MonoidAlgebra.induction_linear with
    | zero => rw [single_zero]; exact h0
    | add t₁ t₂ h₁ h₂ => rw [single_add]; exact hadd _ _ h₁ h₂
    | single m c => exact hm (toAdd g) (toAdd m) c

/-! ## The trace -/

/-- The trace `tr s = s_{0,0}`. -/
noncomputable def tr (s : R_121.S prm) : prm.k := cf prm s 0 0

lemma tr_def (s : R_121.S prm) : tr prm s = cf prm s 0 0 := rfl

lemma tr_add (s s' : R_121.S prm) : tr prm (s + s') = tr prm s + tr prm s' := cf_add prm s s' 0 0

lemma tr_sub (s s' : R_121.S prm) : tr prm (s - s') = tr prm s - tr prm s' := cf_sub prm s s' 0 0

lemma tr_zero : tr prm (0 : R_121.S prm) = 0 := cf_zero prm 0 0

lemma tr_mono (a b : ℤ) (c : prm.k) :
    tr prm (mono prm a b c) = if a = 0 ∧ b = 0 then c else 0 := cf_mono prm a b c 0 0

lemma mono_congr {a a' b b' : ℤ} {c c' : prm.k} (ha : a = a') (hb : b = b') (hc : c = c') :
    mono prm a b c = mono prm a' b' c' := by subst ha hb hc; rfl

lemma tr_mul_comm (s s' : R_121.S prm) : tr prm (s * s') = tr prm (s' * s) := by
  refine S_induction prm (P := fun s => ∀ s', tr prm (s * s') = tr prm (s' * s)) ?_ ?_ ?_ s s'
  · intro s'; simp [tr_zero]
  · intro x y hx hy s'
    rw [add_mul, mul_add, tr_add, tr_add, hx, hy]
  · intro a b c s'
    refine S_induction prm (P := fun s' => tr prm (mono prm a b c * s') =
      tr prm (s' * mono prm a b c)) ?_ ?_ ?_ s'
    · simp [tr_zero]
    · intro x y hx hy
      rw [add_mul, mul_add, tr_add, tr_add, hx, hy]
    · intro a' b' c'
      rw [mono_mul, mono_mul, tr_mono, tr_mono]
      by_cases h : a + a' = 0 ∧ b + b' = 0
      · have h' : a' + a = 0 ∧ b' + b = 0 := ⟨by omega, by omega⟩
        rw [ite_eq_left h, ite_eq_left h']
        have ha : a' = -a := by omega
        have hb : b' = -b := by omega
        subst ha hb
        rw [mul_comm c c']
        congr 2
        ring
      · have h' : ¬ (a' + a = 0 ∧ b' + b = 0) := fun h' => h ⟨by omega, by omega⟩
        rw [ite_eq_right h, ite_eq_right h']

lemma tr_hInv (s : R_121.S prm) : tr prm (R_121.hInv prm s) = tr prm s := by
  refine S_induction prm (P := fun s => tr prm (R_121.hInv prm s) = tr prm s) ?_ ?_ ?_ s
  · simp [tr_zero]
  · intro x y hx hy; rw [map_add, tr_add, tr_add, hx, hy]
  · intro a b c
    rw [hInv_mono, tr_mono, tr_mono]
    by_cases h : a = 0 ∧ b = 0
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨by omega, by omega⟩]

lemma tr_one : tr prm (1 : R_121.S prm) = 1 := by
  rw [← mono_zero_zero_one, tr_mono, ite_eq_left ⟨rfl, rfl⟩]

/-! ## The weight filtration `ℓ(a, b) = B a + b` -/

/-- Elements supported in `ℓ ≤ M`. -/
noncomputable def Fl (B M : ℤ) : AddSubgroup (R_121.S prm) where
  carrier := {s | ∀ a b, cf prm s a b ≠ 0 → B * a + b ≤ M}
  zero_mem' := by intro a b h; exact absurd (cf_zero prm a b) h
  add_mem' := by
    intro s s' hs hs' a b h
    rw [cf_add] at h
    by_cases h1 : cf prm s a b = 0
    · rw [h1, zero_add] at h; exact hs' a b h
    · exact hs a b h1
  neg_mem' := by
    intro s hs a b h
    rw [cf_neg, neg_ne_zero] at h
    exact hs a b h

lemma mem_Fl {B M : ℤ} {s : R_121.S prm} :
    s ∈ Fl prm B M ↔ ∀ a b, cf prm s a b ≠ 0 → B * a + b ≤ M := Iff.rfl

lemma Fl_mono {B M M' : ℤ} (h : M ≤ M') : Fl prm B M ≤ Fl prm B M' :=
  fun _ hs a b hab => (hs a b hab).trans h

lemma mono_mem {B M a b : ℤ} (c : prm.k) (h : B * a + b ≤ M) : mono prm a b c ∈ Fl prm B M := by
  intro a' b' hab
  rw [cf_mono] at hab
  by_cases h' : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h'; exact h
  · rw [ite_eq_right h'] at hab; exact absurd rfl hab

lemma tr_eq_zero_of_mem {B : ℤ} {s : R_121.S prm} (hs : s ∈ Fl prm B (-1)) : tr prm s = 0 := by
  rw [tr_def]
  by_contra h
  have := hs 0 0 h
  simp at this

lemma exists_Fl (B : ℤ) (s : R_121.S prm) : ∃ M : ℤ, 0 ≤ M ∧ s ∈ Fl prm B M := by
  refine S_induction prm (P := fun s => ∃ M : ℤ, 0 ≤ M ∧ s ∈ Fl prm B M) ?_ ?_ ?_ s
  · exact ⟨0, le_rfl, (Fl prm B 0).zero_mem⟩
  · rintro x y ⟨M, hM, hx⟩ ⟨M', hM', hy⟩
    exact ⟨max M M', le_max_of_le_left hM, (Fl prm B _).add_mem
      (Fl_mono prm (le_max_left _ _) hx) (Fl_mono prm (le_max_right _ _) hy)⟩
  · intro a b c
    exact ⟨max 0 (B * a + b), le_max_left _ _, mono_mem prm c (le_max_right _ _)⟩

/-- The pairs `(a, b)` with `s_{a,b} ≠ 0`. -/
noncomputable def supp2 (s : R_121.S prm) : Finset (ℤ × ℤ) :=
  s.support.biUnion fun g => (s.coeff g).coeff.support.image fun m => (toAdd g, toAdd m)

lemma mem_supp2 {s : R_121.S prm} {p : ℤ × ℤ} : p ∈ supp2 prm s ↔ cf prm s p.1 p.2 ≠ 0 := by
  classical
  constructor
  · intro hp
    simp only [supp2, Finset.mem_biUnion, Finset.mem_image, Finsupp.mem_support_iff] at hp
    obtain ⟨g, _, m, hm, rfl⟩ := hp
    exact hm
  · intro hp
    simp only [supp2, Finset.mem_biUnion, Finset.mem_image, Finsupp.mem_support_iff]
    refine ⟨ofAdd p.1, ?_, ofAdd p.2, hp, rfl⟩
    rw [mem_support_iff]
    intro h0
    apply hp
    simp only [cf, h0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- Reconstruction of `s` from its monomials. -/
lemma recon (s : R_121.S prm) :
    s = ∑ p ∈ supp2 prm s, mono prm p.1 p.2 (cf prm s p.1 p.2) := by
  classical
  apply ext_cf prm
  intro a b
  rw [cf_sum]
  simp_rw [cf_mono]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro p _ hp
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hp (Prod.ext h1 h2)
  · intro hab
    rw [ite_eq_left ⟨rfl, rfl⟩]
    by_contra h
    exact hab (mem_supp2 prm |>.mpr h)

lemma mul_mem_Fl {B M M' : ℤ} {s s' : R_121.S prm} (hs : s ∈ Fl prm B M)
    (hs' : s' ∈ Fl prm B M') : s * s' ∈ Fl prm B (M + M') := by
  rw [recon prm s, recon prm s', Finset.sum_mul_sum]
  refine AddSubgroup.sum_mem _ fun p hp => AddSubgroup.sum_mem _ fun q hq => ?_
  rw [mono_mul]
  apply mono_mem
  have h1 := hs _ _ ((mem_supp2 prm).mp hp)
  have h2 := hs' _ _ ((mem_supp2 prm).mp hq)
  linarith

lemma pow_mem_Fl {B : ℤ} {d : R_121.S prm} (hd : d ∈ Fl prm B (-1)) (n : ℕ) :
    d ^ n ∈ Fl prm B (-(n : ℤ)) := by
  induction n with
  | zero =>
    rw [pow_zero, ← mono_zero_zero_one]
    exact mono_mem prm 1 (by simp)
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_Fl prm ih hd
    push_cast
    convert this using 2
    ring

/-- The `ℓ`-leading monomial, for a weight injective on the support. -/
lemma gen (s : R_121.S prm) (hs : s ≠ 0) (B : ℤ) (hB : ∀ p ∈ supp2 prm s, 2 * |p.2| < B) :
    ∃ a b, cf prm s a b ≠ 0 ∧ s - mono prm a b (cf prm s a b) ∈ Fl prm B (B * a + b - 1) := by
  classical
  have hne : (supp2 prm s).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hs
    apply ext_cf prm
    intro a b
    rw [cf_zero]
    by_contra hab
    have : (a, b) ∈ supp2 prm s := (mem_supp2 prm).mpr hab
    rw [h] at this
    exact Finset.notMem_empty _ this
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (supp2 prm s) (fun p => B * p.1 + p.2) hne
  refine ⟨p.1, p.2, (mem_supp2 prm).mp hp, ?_⟩
  intro a b hab
  rw [cf_sub, cf_mono] at hab
  by_cases hq : p.1 = a ∧ p.2 = b
  · obtain ⟨h1, h2⟩ := hq
    subst h1 h2
    simp at hab
  · rw [ite_eq_right hq, sub_zero] at hab
    have hq' : (a, b) ∈ supp2 prm s := (mem_supp2 prm).mpr hab
    have h1 : B * a + b ≤ B * p.1 + p.2 := hmax _ hq'
    have h2 := hB _ hq'
    have h3 := hB _ hp
    simp only at h2 h3
    have hBpos : 0 < B := by have := abs_nonneg p.2; linarith
    have hb1 := le_abs_self b
    have hb2 := neg_abs_le b
    have hp1 := le_abs_self p.2
    have hp2 := neg_abs_le p.2
    by_contra hlt
    push Not at hlt
    have heq : B * a + b = B * p.1 + p.2 := le_antisymm h1 (Int.le_of_sub_one_lt hlt)
    apply hq
    rcases lt_trichotomy a p.1 with h | h | h
    · exfalso
      have : B * (p.1 - a - 1) ≥ 0 := mul_nonneg hBpos.le (by omega)
      linarith
    · refine ⟨h.symm, ?_⟩
      rw [h] at heq
      linarith
    · exfalso
      have : B * (a - p.1 - 1) ≥ 0 := mul_nonneg hBpos.le (by omega)
      linarith

/-- A weight that separates the support of `s`. -/
lemma exists_B (s : R_121.S prm) (N₀ : ℕ) : ∃ B : ℤ, ∀ p ∈ supp2 prm s, 2 * |p.2| < B ∧
    (N₀ : ℤ) < B := by
  refine ⟨2 * ((supp2 prm s).sup fun p => p.2.natAbs : ℕ) + 2 * N₀ + 1, fun p hp => ?_⟩
  have h := Finset.le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) hp
  have h' : (p.2.natAbs : ℤ) ≤ (((supp2 prm s).sup fun p => p.2.natAbs : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Int.abs_eq_natAbs]
  constructor <;> omega

/-! ## `S` is a domain -/

theorem S_mul_eq_zero {s s' : R_121.S prm} (h : s * s' = 0) : s = 0 ∨ s' = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hs, hs'⟩ := hc
  obtain ⟨B₁, hB₁⟩ := exists_B prm s 0
  obtain ⟨B₂, hB₂⟩ := exists_B prm s' 0
  set B := max B₁ B₂
  obtain ⟨a₁, b₁, hc₁, hr₁⟩ := gen prm s hs B fun p hp =>
    lt_of_lt_of_le (hB₁ p hp).1 (le_max_left _ _)
  obtain ⟨a₂, b₂, hc₂, hr₂⟩ := gen prm s' hs' B fun p hp =>
    lt_of_lt_of_le (hB₂ p hp).1 (le_max_right _ _)
  set u₁ := mono prm a₁ b₁ (cf prm s a₁ b₁) with hu₁def
  set u₂ := mono prm a₂ b₂ (cf prm s' a₂ b₂) with hu₂def
  set r₁ := s - u₁ with hr₁def
  set r₂ := s' - u₂ with hr₂def
  have hu₁ : u₁ ∈ Fl prm B (B * a₁ + b₁) := mono_mem prm _ le_rfl
  have hu₂ : u₂ ∈ Fl prm B (B * a₂ + b₂) := mono_mem prm _ le_rfl
  set L := B * a₁ + b₁ + (B * a₂ + b₂)
  have hX : u₁ * r₂ + r₁ * u₂ + r₁ * r₂ ∈ Fl prm B (L - 1) := by
    refine (Fl prm B _).add_mem ((Fl prm B _).add_mem ?_ ?_) ?_
    · have := mul_mem_Fl prm hu₁ hr₂
      convert this using 2; ring
    · have := mul_mem_Fl prm hr₁ hu₂
      convert this using 2; ring
    · exact Fl_mono prm (by linarith) (mul_mem_Fl prm hr₁ hr₂)
  have hexp : s * s' = u₁ * u₂ + (u₁ * r₂ + r₁ * u₂ + r₁ * r₂) := by
    have e1 : s = u₁ + r₁ := by rw [hr₁def]; abel
    have e2 : s' = u₂ + r₂ := by rw [hr₂def]; abel
    rw [e1, e2]; noncomm_ring
  have hcoef := congrArg (fun t => cf prm t (a₁ + a₂) (b₁ + b₂)) hexp
  rw [h, cf_zero, cf_add, hu₁def, hu₂def, mono_mul, cf_mono, ite_eq_left ⟨rfl, rfl⟩] at hcoef
  have hX0 : cf prm (u₁ * r₂ + r₁ * u₂ + r₁ * r₂) (a₁ + a₂) (b₁ + b₂) = 0 := by
    by_contra hne
    have := hX _ _ hne
    have : B * (a₁ + a₂) + (b₁ + b₂) = L := by ring
    omega
  rw [hX0, add_zero] at hcoef
  exact mul_ne_zero (mul_ne_zero hc₁ hc₂) (lam_ne_zero prm _) hcoef.symm

/-! ## The trace argument -/

/-- **No intertwiner in characteristic `2`.**  `(1 − f) g = g f^h` forces `g = 0`. -/
theorem no_intertwiner (f g : R_121.S prm) (hg : g ≠ 0)
    (h : (1 - f) * g = g * R_121.hInv prm f) : False := by
  obtain ⟨B, hB⟩ := exists_B prm g 0
  obtain ⟨a, b, hc, hr⟩ := gen prm g hg B fun p hp => (hB p hp).1
  set c := cf prm g a b with hcdef
  set u := mono prm a b c with hudef
  set r := g - u with hrdef
  set u' := mono prm (-a) (-b) (c⁻¹ * Lam prm (a * b)) with hu'def
  have huu' : u * u' = 1 := by
    rw [hudef, hu'def, mono_mul, ← mono_zero_zero_one]
    refine mono_congr prm (by ring) (by ring) ?_
    rw [show c * (c⁻¹ * Lam prm (a * b)) * Lam prm (a * -b) =
        (c * c⁻¹) * (Lam prm (a * b) * Lam prm (a * -b)) by ring, mul_inv_cancel₀ hc, one_mul,
      Lam_mul, show a * b + a * -b = 0 by ring, Lam_zero]
  have hu'u : u' * u = 1 := by
    rw [hudef, hu'def, mono_mul, ← mono_zero_zero_one]
    refine mono_congr prm (by ring) (by ring) ?_
    rw [show c⁻¹ * Lam prm (a * b) * c * Lam prm (-a * b) =
        (c⁻¹ * c) * (Lam prm (a * b) * Lam prm (-a * b)) by ring, inv_mul_cancel₀ hc, one_mul,
      Lam_mul, show a * b + -a * b = 0 by ring, Lam_zero]
  have hu'mem : u' ∈ Fl prm B (-(B * a + b)) := mono_mem prm _ (by linarith)
  set δ := -(u' * r) with hδdef
  have hδ : δ ∈ Fl prm B (-1) := by
    refine (Fl prm B _).neg_mem ?_
    have := mul_mem_Fl prm hu'mem hr
    convert this using 2; ring
  have hg_eq : g = u * (1 - δ) := by
    rw [hδdef, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, huu', one_mul, hrdef]
    abel
  set F := R_121.hInv prm f with hF
  set A := u' * (1 - f) * u with hA
  have key : A * (1 - δ) = (1 - δ) * F := by
    have h' := congrArg (fun t => u' * t) h
    rw [hg_eq] at h'
    calc A * (1 - δ) = u' * ((1 - f) * (u * (1 - δ))) := by rw [hA]; noncomm_ring
      _ = u' * (u * (1 - δ) * F) := h'
      _ = (u' * u) * (1 - δ) * F := by noncomm_ring
      _ = (1 - δ) * F := by rw [hu'u, one_mul]
  obtain ⟨QA, hQA0, hQA⟩ := exists_Fl prm B A
  obtain ⟨QF, hQF0, hQF⟩ := exists_Fl prm B F
  set N : ℕ := (max QA QF).toNat + 1 with hN
  set W : R_121.S prm := ∑ i ∈ Finset.range N, δ ^ i with hW
  have hW1 : (1 - δ) * W = 1 - δ ^ N := mul_neg_geom_sum δ N
  have hW2 : W * (1 - δ) = 1 - δ ^ N := geom_sum_mul_neg δ N
  have hδN := pow_mem_Fl prm hδ N
  have hNge : max QA QF + 1 ≤ (N : ℤ) := by
    rw [hN]; push_cast; omega
  have hAδ : tr prm (A * δ ^ N) = 0 := by
    refine tr_eq_zero_of_mem prm (Fl_mono prm ?_ (mul_mem_Fl prm hQA hδN))
    have := le_max_left QA QF; omega
  have hFδ : tr prm (F * δ ^ N) = 0 := by
    refine tr_eq_zero_of_mem prm (Fl_mono prm ?_ (mul_mem_Fl prm hQF hδN))
    have := le_max_right QA QF; omega
  have hmain : A * (1 - δ ^ N) = (1 - δ) * (F * W) := by
    rw [← hW1, ← mul_assoc, key, mul_assoc]
  have e1 : tr prm (A * (1 - δ ^ N)) = tr prm A - tr prm (A * δ ^ N) := by
    rw [mul_sub, mul_one, tr_sub]
  have e2 : tr prm ((1 - δ) * (F * W)) = tr prm F - tr prm (F * δ ^ N) := by
    rw [tr_mul_comm, mul_assoc, hW2, mul_sub, mul_one, tr_sub]
  have htr := congrArg (tr prm) hmain
  rw [e1, e2, hAδ, hFδ, sub_zero, sub_zero] at htr
  -- `tr A = tr (1 − f)`
  have htrA : tr prm A = tr prm (1 - f) := by
    rw [hA, tr_mul_comm, ← mul_assoc, huu', one_mul]
  rw [htrA, hF, tr_hInv, tr_sub, tr_one] at htr
  have h2 : (2 : prm.k) = 0 := by
    have := CharP.cast_eq_zero prm.k 2
    simpa using this
  have : (1 : prm.k) = 2 * tr prm f := by linear_combination htr
  rw [h2, zero_mul] at this
  exact one_ne_zero this

end R_121

open R_121 R_121 in
/-- **`PROP_000037` (no nontrivial idempotents) for `RING_000121`** — the Zalesskii–Neroslavskii
theorem (Goodearl, LNM 734, Example II), by the trace argument of `R_121.no_intertwiner`. -/
@[dart_ring_property]
theorem P_37_R_121 (prm : R_121.Param.{u}) : P_37 (R_121 prm) := by
  classical
  have hne := one_ne_hTwo
  have key : ∀ E : SkewMonoidAlgebra (R_121.S prm) (Multiplicative (ZMod 2)),
      E * E = E → E = 0 ∨ E = 1 := by
    intro E hE
    have hdecomp := decompTwo E
    generalize E.coeff 1 = f at hdecomp
    generalize E.coeff hTwo = g at hdecomp
    subst hdecomp
    have hsq : (single 1 f + single hTwo g) * (single 1 f + single hTwo g) =
        single 1 (f * f + g * (hTwo • g)) + single hTwo (f * g + g * (hTwo • f)) := by
      simp only [add_mul, mul_add, single_mul_single, hTwo_mul_hTwo, one_mul, mul_one,
        one_smul, single_add]
      abel
    rw [hsq] at hE
    have h1 := congrArg (fun t => SkewMonoidAlgebra.coeff t 1) hE
    have h2 := congrArg (fun t => SkewMonoidAlgebra.coeff t hTwo) hE
    simp only [coeff_add, Finsupp.add_apply, coeff_single_apply, ite_true, hne, hne.symm,
      ite_false, add_zero, zero_add] at h1 h2
    by_cases hg0 : g = 0
    · subst hg0
      have hff : f * f = f := by simpa using h1
      have : f * (f - 1) = 0 := by rw [mul_sub, hff, mul_one, sub_self]
      rcases S_mul_eq_zero prm this with h0 | h0
      · left; rw [h0, single_zero, single_zero, add_zero]
      · right; rw [sub_eq_zero.mp h0, single_zero, add_zero, single_one_one]
    · exfalso
      apply no_intertwiner prm f g hg0
      rw [← smul_h, sub_mul, one_mul, sub_eq_iff_eq_add]
      conv_lhs => rw [← h2]
      abel
  intro e he
  exact key e he

end DartLean
