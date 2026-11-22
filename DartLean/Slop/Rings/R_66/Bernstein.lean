module

public import DartLean.Slop.Rings.R_66.P_70
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

namespace DartLean

open Polynomial

/-! # Bernstein's inequality and Krull dimension one for `A₁(ℚ) = R_66`

For every nonzero left ideal `I` of the first Weyl algebra, `A₁/I` has finite length
(`R_66.isArtinian_quotient`).  This is the "Krull dimension `1`" fact behind Stafford's theorem
(McConnell–Robson, *Noncommutative Noetherian Rings*, 5.4.5 / 6.6.15; the Bernstein-filtration
argument of Coutinho, *A Primer of Algebraic D-modules*, Ch. 9–10).

* `F n` is the Bernstein filtration: the `ℚ`-span of the PBW monomials `yⁱxʲ`, `i + j ≤ n`;
  the monomials are linearly independent (`linearIndependent_mono`), so
  `2 · dim F n = (n+1)(n+2)`.
* **Bernstein's lemma** (`card_mon_le_finrank_mul`): if a module `Q` carries a filtration `Γ`
  compatible with `F` and `Γ c ≠ 0`, then `F n ↪ Hom(Γ (n+c), Γ (2n+c))`, because a nonzero element
  of `F n` killing `Γ (n+c)` would give (by commutators with `x` and `y`) a nonzero element of
  `F (n-1)` killing `Γ (n-1+c)`, down to a nonzero scalar killing `Γ c`.
* So every nonzero subquotient of `A₁/A₁g` (with `g ∈ F m`) has at least linear growth, while
  `A₁/A₁g` itself has growth `≤ m·n`; a chain of submodules therefore has length `≤ 4m`. -/

namespace R_66

/-! ### PBW monomials -/

/-- The PBW monomial `yⁱxʲ`. -/
def mono (p : ℕ × ℕ) : R_66 := y ^ p.1 * x ^ p.2

/-- Exponents of total degree `≤ n`. -/
def mon (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range (n + 1)).biUnion Finset.antidiagonal

theorem mem_mon {n : ℕ} {p : ℕ × ℕ} : p ∈ mon n ↔ p.1 + p.2 ≤ n := by
  simp only [mon, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
  constructor
  · rintro ⟨t, ht, rfl⟩; omega
  · intro h; exact ⟨p.1 + p.2, by omega, rfl⟩

theorem two_mul_card_mon (n : ℕ) : 2 * (mon n).card = (n + 1) * (n + 2) := by
  have hcard : (mon n).card = ∑ t ∈ Finset.range (n + 1), (t + 1) := by
    rw [mon, Finset.card_biUnion]
    · simp
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun p ha hb => hab
        ((Finset.mem_antidiagonal.1 ha).symm.trans (Finset.mem_antidiagonal.1 hb))
  rw [hcard]
  clear hcard
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem linearIndependent_mono : LinearIndependent ℚ mono := by
  rw [linearIndependent_iff']
  -- strong statement: bounded second coordinate
  suffices H : ∀ m : ℕ, ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℚ), (∀ p ∈ s, p.2 ≤ m) →
      ∑ p ∈ s, g p • mono p = 0 → ∀ p ∈ s, g p = 0 by
    intro s g hs p hp
    exact H (s.sup Prod.snd) s g (fun q hq => Finset.le_sup (f := Prod.snd) hq) hs p hp
  intro m
  induction m with
  | zero =>
    intro s g hle hsum p hp
    -- all monomials are powers of `y`
    have hsum' : Ymap (∑ q ∈ s, g q • X ^ q.1) = 0 := by
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have : q.2 = 0 := Nat.le_zero.1 (hle q hq)
      rw [map_smul, Ymap_X_pow, mono, this, pow_zero, mul_one]
    have hpoly : ∑ q ∈ s, g q • (X ^ q.1 : ℚ[X]) = 0 := Ymap_injective (by rw [hsum', map_zero])
    have hcoeff := congrArg (fun f : ℚ[X] => f.coeff p.1) hpoly
    simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero, coeff_zero] at hcoeff
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero] at hcoeff
    have hfilt : s.filter (fun q => p.1 = q.1) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, h1⟩
        have h2 : q.2 = 0 := Nat.le_zero.1 (hle q hq)
        have h3 : p.2 = 0 := Nat.le_zero.1 (hle p hp)
        exact Prod.ext h1.symm (h2.trans h3.symm)
      · rintro rfl; exact ⟨hp, rfl⟩
    rw [hfilt, Finset.sum_singleton] at hcoeff
    exact hcoeff
  | succ m ih =>
    intro s g hle hsum p hp
    -- apply `(ad y)^(m+1)`: only the monomials with `x`-degree exactly `m+1` survive
    set c : ℚ := (-1 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ) with hc
    have hc0 : c ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    have htop : ∀ q ∈ s, ((adAlg ℚ y) ^ (m + 1)) (g q • mono q) =
        if q.2 = m + 1 then (g q * c) • y ^ q.1 else 0 := by
      intro q hq
      rw [map_smul, mono, ady_pow_monomial]
      split_ifs with h
      · rw [h, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, smul_smul, hc]
      · have : q.2.descFactorial (m + 1) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_le_of_ne (hle q hq) h)
        rw [this]; simp
    have hsumtop : Ymap (∑ q ∈ s, (if q.2 = m + 1 then (g q * c) • X ^ q.1 else 0)) = 0 := by
      have h0 := congrArg ((adAlg ℚ y) ^ (m + 1)) hsum
      rw [map_sum, map_zero, Finset.sum_congr rfl htop] at h0
      rw [map_sum, ← h0]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    have hpoly := Ymap_injective (a₂ := 0) (by rw [hsumtop, map_zero])
    -- the top coefficients vanish
    have htopzero : ∀ q ∈ s, q.2 = m + 1 → g q = 0 := by
      intro q hq hq2
      have hcoeff := congrArg (fun f : ℚ[X] => f.coeff q.1) hpoly
      simp only [finsetSum_coeff, coeff_zero] at hcoeff
      rw [Finset.sum_eq_single q] at hcoeff
      · simp only [hq2, ↓reduceIte, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_one] at hcoeff
        exact (mul_eq_zero.1 hcoeff).resolve_right hc0
      · intro r hr hrq
        split_ifs with h
        · have h1 : q.1 ≠ r.1 := fun h1 => hrq (Prod.ext h1.symm (h.trans hq2.symm))
          simp [Polynomial.coeff_X_pow, h1]
        · simp
      · intro h; exact absurd hq h
    -- the rest has `x`-degree `≤ m`
    have hrest : ∑ q ∈ s.filter (fun q => q.2 ≤ m), g q • mono q = 0 := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun q => q.2 ≤ m)]
      have : ∑ q ∈ s.filter (fun q => ¬ q.2 ≤ m), g q • mono q = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        obtain ⟨hq, hq2⟩ := Finset.mem_filter.1 hq
        rw [htopzero q hq (by have := hle q hq; omega), zero_smul]
      rw [this, add_zero]
    by_cases hp2 : p.2 ≤ m
    · exact ih _ g (fun q hq => (Finset.mem_filter.1 hq).2) hrest p (Finset.mem_filter.2 ⟨hp, hp2⟩)
    · exact htopzero p hp (by have := hle p hp; omega)

/-! ### The Bernstein filtration -/

/-- The Bernstein filtration `F n = span {yⁱxʲ : i + j ≤ n}`. -/
def F (n : ℕ) : Submodule ℚ R_66 := Submodule.span ℚ (mono '' (mon n : Set (ℕ × ℕ)))

theorem mono_mem_F {n : ℕ} {p : ℕ × ℕ} (hp : p.1 + p.2 ≤ n) : mono p ∈ F n :=
  Submodule.subset_span ⟨p, mem_mon.2 hp, rfl⟩

theorem F_mono : Monotone F := by
  intro a b hab
  refine Submodule.span_mono (Set.image_mono fun p hp => ?_)
  exact mem_mon.2 ((mem_mon.1 hp).trans hab)

instance (n : ℕ) : FiniteDimensional ℚ (F n) :=
  FiniteDimensional.span_of_finite ℚ ((mon n).finite_toSet.image _)

theorem finrank_F (n : ℕ) : Module.finrank ℚ (F n) = (mon n).card := by
  classical
  rw [F, ← Finset.coe_image, finrank_span_finset_eq_card,
    Finset.card_image_of_injective _ linearIndependent_mono.injective]
  exact LinearIndepOn.mono linearIndependent_mono.linearIndepOn_id (by
    rw [Finset.coe_image]; exact Set.image_subset_range _ _)

theorem mono_zero : mono (0, 0) = 1 := by simp [mono]

theorem y_mul_mono (p : ℕ × ℕ) : y * mono p = mono (p.1 + 1, p.2) := by
  simp only [mono]; rw [← mul_assoc, ← pow_succ']

theorem x_mul_mono (p : ℕ × ℕ) :
    x * mono p = mono (p.1, p.2 + 1) + (p.1 : ℚ) • mono (p.1 - 1, p.2) := by
  simp only [mono]
  rw [← mul_assoc, x_mul_y_pow, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc]

/-- `(i : ℚ) • mono (i - 1, j)` lies in `F n` as soon as `i + j ≤ n + 1`. -/
theorem natCast_smul_mono_mem {n i j : ℕ} (h : i + j ≤ n + 1) :
    (i : ℚ) • mono (i - 1, j) ∈ F n := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · exact Submodule.smul_mem _ _ (mono_mem_F (by simp only; omega))

theorem y_mul_mem_F {n : ℕ} {a : R_66} (ha : a ∈ F n) : y * a ∈ F (n + 1) := by
  refine Submodule.span_induction (p := fun a _ => y * a ∈ F (n + 1)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    rw [y_mul_mono]
    exact mono_mem_F (by have := mem_mon.1 hp; simp only; omega)
  · simp
  · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
  · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

theorem x_mul_mem_F {n : ℕ} {a : R_66} (ha : a ∈ F n) : x * a ∈ F (n + 1) := by
  refine Submodule.span_induction (p := fun a _ => x * a ∈ F (n + 1)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := mem_mon.1 hp
    rw [x_mul_mono]
    exact add_mem (mono_mem_F (by simp only; omega))
      (F_mono (Nat.le_succ n) (natCast_smul_mono_mem (by omega)))
  · simp
  · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
  · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

/-- Induction principle for the Bernstein filtration. -/
theorem F_induction {P : ℕ → R_66 → Prop} (h1 : P 0 1)
    (hy : ∀ n a, P n a → P (n + 1) (y * a)) (hx : ∀ n a, P n a → P (n + 1) (x * a))
    (hsucc : ∀ n a, P n a → P (n + 1) a) (hzero : ∀ n, P n 0)
    (hadd : ∀ n a b, P n a → P n b → P n (a + b)) (hsmul : ∀ n (q : ℚ) a, P n a → P n (q • a)) :
    ∀ n a, a ∈ F n → P n a := by
  have hle : ∀ n m a, n ≤ m → P n a → P m a := by
    intro n m a hnm h
    induction m, hnm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact hsucc m a ih
  have hmono : ∀ k, ∀ p : ℕ × ℕ, p.1 + p.2 = k → P k (mono p) := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have : p = (0, 0) := Prod.ext (by omega) (by omega)
      rw [this, mono_zero]; exact h1
    | succ k ih =>
      intro p hp
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · have hp2 : p = (0, k + 1) := Prod.ext h0 (by omega)
        have : mono p = x * mono (0, k) := by
          rw [hp2]; simp [mono, pow_succ']
        rw [this]; exact hx k _ (ih _ (by simp only; omega))
      · have : mono p = y * mono (p.1 - 1, p.2) := by
          rw [y_mul_mono, Nat.sub_add_cancel hpos]
        rw [this]; exact hy k _ (ih _ (by simp only; omega))
  intro n a ha
  refine Submodule.span_induction (p := fun a _ => P n a) ?_ (hzero n) ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    exact hle _ _ _ (mem_mon.1 hp) (hmono _ p rfl)
  · intro a b _ _ ha hb; exact hadd n a b ha hb
  · intro r a _ ha; exact hsmul n r a ha

theorem mul_mem_F {m n : ℕ} {a b : R_66} (ha : a ∈ F m) (hb : b ∈ F n) : a * b ∈ F (m + n) := by
  refine F_induction (P := fun k a => a * b ∈ F (k + n)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ m a ha
  · simpa using hb
  · intro k a h; rw [mul_assoc, show k + 1 + n = k + n + 1 by omega]; exact y_mul_mem_F h
  · intro k a h; rw [mul_assoc, show k + 1 + n = k + n + 1 by omega]; exact x_mul_mem_F h
  · intro k a h; exact F_mono (by omega) h
  · intro k; simp
  · intro k a b ha hb; rw [add_mul]; exact add_mem ha hb
  · intro k q a h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q h

theorem exists_mem_F (a : R_66) : ∃ n, a ∈ F n := by
  have hmem : a ∈ Submodule.span ℚ (Set.range mono) := by
    have := span_monomials
    rw [show (Set.range fun p : ℕ × ℕ => y ^ p.1 * x ^ p.2) = Set.range mono from rfl] at this
    rw [this]; trivial
  refine Submodule.span_induction (p := fun a _ => ∃ n, a ∈ F n) ?_ ⟨0, zero_mem _⟩ ?_ ?_ hmem
  · rintro _ ⟨p, rfl⟩; exact ⟨p.1 + p.2, mono_mem_F le_rfl⟩
  · rintro a b _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, add_mem (F_mono (le_max_left _ _) hm) (F_mono (le_max_right _ _) hn)⟩
  · rintro r a _ ⟨m, hm⟩; exact ⟨m, Submodule.smul_mem _ r hm⟩

/-! ### Commutators lower the filtration; the centre is `ℚ` -/

theorem mul_x_sub_mem_F {n : ℕ} {a : R_66} (ha : a ∈ F (n + 1)) : a * x - x * a ∈ F n := by
  refine Submodule.span_induction (p := fun a _ => a * x - x * a ∈ F n) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := mem_mon.1 hp
    have h : mono p * x - x * mono p = -((p.1 : ℚ) • mono (p.1 - 1, p.2)) := by
      rw [x_mul_mono]; simp only [mono]; rw [mul_assoc, ← pow_succ]; abel
    rw [h]; exact neg_mem (natCast_smul_mono_mem (by omega))
  · simp
  · intro a b _ _ ha hb
    rw [show (a + b) * x - x * (a + b) = (a * x - x * a) + (b * x - x * b) by noncomm_ring]
    exact add_mem ha hb
  · intro r a _ ha
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ r ha

theorem mul_y_sub_mem_F {n : ℕ} {a : R_66} (ha : a ∈ F (n + 1)) : a * y - y * a ∈ F n := by
  refine Submodule.span_induction (p := fun a _ => a * y - y * a ∈ F n) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := mem_mon.1 hp
    have h : mono p * y - y * mono p = (p.2 : ℚ) • mono (p.1, p.2 - 1) := by
      rw [y_mul_mono]; simp only [mono]
      rw [mul_assoc, x_pow_mul_y, mul_add, ← mul_assoc, ← pow_succ, mul_smul_comm]; abel
    rw [h]
    rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
    · rw [h0]; simp
    · exact Submodule.smul_mem _ _ (mono_mem_F (by simp only; omega))
  · simp
  · intro a b _ _ ha hb
    rw [show (a + b) * y - y * (a + b) = (a * y - y * a) + (b * y - y * b) by noncomm_ring]
    exact add_mem ha hb
  · intro r a _ ha
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ r ha

/-- The centre of `A₁(ℚ)` is `ℚ`. -/
theorem exists_eq_algebraMap_of_comm {a : R_66} (hx : a * x = x * a) (hy : a * y = y * a) :
    ∃ q : ℚ, a = algebraMap ℚ R_66 q := by
  have h1 : adAlg ℚ y a = 0 := by rw [adAlg_apply, hy, sub_self]
  obtain ⟨u, rfl⟩ := exists_Ymap_of_ady_eq_zero h1
  have h2 : Ymap (derivative u) = 0 := by rw [← adx_Ymap, adAlg_apply, hx, sub_self]
  have h3 : derivative u = 0 := Ymap_injective (by rw [h2, map_zero])
  have h4 : u.natDegree = 0 := derivative_eq_zero.1 h3
  refine ⟨u.coeff 0, ?_⟩
  rw [eq_C_of_natDegree_eq_zero h4]
  simp [Ymap]

theorem mem_F_zero {a : R_66} (ha : a ∈ F 0) : ∃ q : ℚ, a = algebraMap ℚ R_66 q := by
  refine Submodule.span_induction (p := fun a _ => ∃ q : ℚ, a = algebraMap ℚ R_66 q)
    ?_ ⟨0, by simp⟩ ?_ ?_ ha
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := mem_mon.1 hp
    have : p = (0, 0) := Prod.ext (by omega) (by omega)
    exact ⟨1, by rw [this, mono_zero, map_one]⟩
  · rintro a b _ _ ⟨q, rfl⟩ ⟨r, rfl⟩; exact ⟨q + r, by rw [map_add]⟩
  · rintro r a _ ⟨q, rfl⟩; exact ⟨r * q, by rw [Algebra.smul_def, map_mul]⟩

/-! ### Bernstein's lemma -/

section Bernstein

variable {Q : Type*} [AddCommGroup Q] [Module R_66 Q] [Module ℚ Q] [IsScalarTower ℚ R_66 Q]

/-- A filtration of an `A₁`-module compatible with the Bernstein filtration. -/
structure IsFilt (Γ : ℕ → Submodule ℚ Q) : Prop where
  mono : Monotone Γ
  x_smul : ∀ n v, v ∈ Γ n → x • v ∈ Γ (n + 1)
  y_smul : ∀ n v, v ∈ Γ n → y • v ∈ Γ (n + 1)

variable {Γ : ℕ → Submodule ℚ Q}

theorem IsFilt.smul_mem (hΓ : IsFilt Γ) {n t : ℕ} {a : R_66} {v : Q} (ha : a ∈ F n)
    (hv : v ∈ Γ t) : a • v ∈ Γ (n + t) := by
  refine F_induction (P := fun k a => a • v ∈ Γ (k + t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ n a ha
  · simpa using hv
  · intro k a h; rw [mul_smul, show k + 1 + t = k + t + 1 by omega]; exact hΓ.y_smul _ _ h
  · intro k a h; rw [mul_smul, show k + 1 + t = k + t + 1 by omega]; exact hΓ.x_smul _ _ h
  · intro k a h; exact hΓ.mono (by omega) h
  · intro k; simp
  · intro k a b ha hb; rw [add_smul]; exact add_mem ha hb
  · intro k q a h; rw [smul_assoc]; exact Submodule.smul_mem _ q h

theorem IsFilt.eq_zero_of_forall_smul_eq_zero (hΓ : IsFilt Γ) {c : ℕ} {v₀ : Q} (hv₀ : v₀ ∈ Γ c)
    (hne : v₀ ≠ 0) : ∀ n (a : R_66), a ∈ F n → (∀ v ∈ Γ (n + c), a • v = 0) → a = 0 := by
  have hscalar : ∀ n (q : ℚ), (∀ v ∈ Γ (n + c), (algebraMap ℚ R_66 q) • v = 0) →
      algebraMap ℚ R_66 q = 0 := by
    intro n q h
    have h0 := h v₀ (hΓ.mono (by omega) hv₀)
    rw [algebraMap_smul, smul_eq_zero] at h0
    rw [h0.resolve_right hne, map_zero]
  intro n
  induction n with
  | zero =>
    intro a ha h
    obtain ⟨q, rfl⟩ := mem_F_zero ha
    exact hscalar 0 q h
  | succ n ih =>
    intro a ha h
    have hx : a * x = x * a := by
      refine sub_eq_zero.1 (ih _ (mul_x_sub_mem_F ha) fun v hv => ?_)
      rw [sub_smul, mul_smul, mul_smul, h v (hΓ.mono (by omega) hv),
        h (x • v) (by rw [show n + 1 + c = n + c + 1 by omega]; exact hΓ.x_smul _ _ hv)]
      simp
    have hy : a * y = y * a := by
      refine sub_eq_zero.1 (ih _ (mul_y_sub_mem_F ha) fun v hv => ?_)
      rw [sub_smul, mul_smul, mul_smul, h v (hΓ.mono (by omega) hv),
        h (y • v) (by rw [show n + 1 + c = n + c + 1 by omega]; exact hΓ.y_smul _ _ hv)]
      simp
    obtain ⟨q, rfl⟩ := exists_eq_algebraMap_of_comm hx hy
    exact hscalar (n + 1) q h

/-- **Bernstein's inequality** (in the form needed here): if `Γ c ≠ 0` then
`dim F n ≤ dim Γ (n + c) · dim Γ (n + (n + c))`. -/
theorem IsFilt.card_mon_le (hΓ : IsFilt Γ) (hfin : ∀ t, FiniteDimensional ℚ (Γ t)) {c : ℕ}
    {v₀ : Q} (hv₀ : v₀ ∈ Γ c) (hne : v₀ ≠ 0) (n : ℕ) :
    (mon n).card ≤ Module.finrank ℚ (Γ (n + c)) * Module.finrank ℚ (Γ (n + (n + c))) := by
  let Φ : F n →ₗ[ℚ] Γ (n + c) →ₗ[ℚ] Γ (n + (n + c)) :=
    LinearMap.mk₂ ℚ (fun a v => ⟨a.val • v.val, hΓ.smul_mem a.property v.property⟩)
      (fun a a' v => Subtype.ext (add_smul _ _ _))
      (fun q a v => Subtype.ext (smul_assoc q a.val v.val))
      (fun a v v' => Subtype.ext (smul_add _ _ _))
      (fun q a v => Subtype.ext (smul_comm a.val q v.val))
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h0 := hΓ.eq_zero_of_forall_smul_eq_zero hv₀ hne n a.val a.property fun v hv => by
      have := LinearMap.congr_fun ha ⟨v, hv⟩
      exact congrArg Subtype.val this
    exact Subtype.ext h0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_linearMap, finrank_F] at hle
  exact hle

theorem IsFilt.succ_le_two_mul_finrank (hΓ : IsFilt Γ) (hfin : ∀ t, FiniteDimensional ℚ (Γ t))
    {c : ℕ} {v₀ : Q} (hv₀ : v₀ ∈ Γ c) (hne : v₀ ≠ 0) (n : ℕ) :
    n + 1 ≤ 2 * Module.finrank ℚ (Γ (n + (n + c))) := by
  have h1 := hΓ.card_mon_le hfin hv₀ hne n
  have h2 : Module.finrank ℚ (Γ (n + c)) ≤ Module.finrank ℚ (Γ (n + (n + c))) :=
    Submodule.finrank_mono (hΓ.mono (by omega))
  have h3 := two_mul_card_mon n
  set d := Module.finrank ℚ (Γ (n + (n + c)))
  have h4 : (mon n).card ≤ d * d := h1.trans (Nat.mul_le_mul_right _ h2)
  by_contra hcon
  push Not at hcon
  nlinarith

end Bernstein

/-! ### Relative filtrations and the length bound -/

section Relative

variable {M : Type*} [AddCommGroup M] [Module R_66 M] [Module ℚ M] [IsScalarTower ℚ R_66 M]

/-- The filtration induced by `Γ` on `B / A`, living in `M ⧸ A`. -/
def relFilt (Γ : ℕ → Submodule ℚ M) (A B : Submodule R_66 M) (t : ℕ) : Submodule ℚ (M ⧸ A) :=
  (Γ t ⊓ B.restrictScalars ℚ).map ((A.mkQ).restrictScalars ℚ)

variable {Γ : ℕ → Submodule ℚ M}

theorem IsFilt.rel (hΓ : IsFilt Γ) (A B : Submodule R_66 M) : IsFilt (relFilt Γ A B) where
  mono a b hab := Submodule.map_mono (inf_le_inf_right _ (hΓ.mono hab))
  x_smul n v hv := by
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hv
    refine ⟨x • w, ⟨hΓ.x_smul _ _ hw1, B.smul_mem x hw2⟩, ?_⟩
    simp
  y_smul n v hv := by
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hv
    refine ⟨y • w, ⟨hΓ.y_smul _ _ hw1, B.smul_mem y hw2⟩, ?_⟩
    simp

theorem finrank_relFilt_add (hfin : ∀ t, FiniteDimensional ℚ (Γ t)) {A B : Submodule R_66 M}
    (hAB : A ≤ B) (t : ℕ) :
    Module.finrank ℚ (relFilt Γ A B t) + Module.finrank ℚ (Γ t ⊓ A.restrictScalars ℚ : Submodule ℚ M) =
      Module.finrank ℚ (Γ t ⊓ B.restrictScalars ℚ : Submodule ℚ M) := by
  set W : Submodule ℚ M := Γ t ⊓ B.restrictScalars ℚ
  have : FiniteDimensional ℚ W := Submodule.finiteDimensional_inf_left _ _
  set g := ((A.mkQ).restrictScalars ℚ).domRestrict W
  have hker : LinearMap.ker g ≃ₗ[ℚ] (Γ t ⊓ A.restrictScalars ℚ : Submodule ℚ M) :=
    { toFun := fun z => ⟨z.val.val, z.val.property.1, by
        have h : (A.mkQ) z.val.val = 0 := z.property
        exact (Submodule.Quotient.mk_eq_zero A).1 h⟩
      invFun := fun w => ⟨⟨w.val, w.property.1, hAB w.property.2⟩, by
        change (A.mkQ) w.val = 0
        exact (Submodule.Quotient.mk_eq_zero A).2 w.property.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_domRestrict, hker.finrank_eq] at h
  exact h

theorem exists_uniform_bound {L : ℕ} {P : ℕ → ℕ → Prop} (h : ∀ i < L, ∃ c, P i c)
    (hmono : ∀ i c c', c ≤ c' → P i c → P i c') : ∃ c, ∀ i < L, P i c := by
  induction L with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨c, hc⟩ := ih fun i hi => h i (by omega)
    obtain ⟨c', hc'⟩ := h L (by omega)
    refine ⟨max c c', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hmono i _ _ (le_max_left _ _) (hc i hi)
    · exact hmono i _ _ (le_max_right _ _) hc'

/-- **The length bound.**  If `M` has a compatible exhaustive finite-dimensional filtration of
growth `2 dim Γ T ≤ m (2T + 3)`, every strictly increasing chain of submodules has length
`≤ 4m`. -/
theorem IsFilt.chain_length_le (hΓ : IsFilt Γ) (hfin : ∀ t, FiniteDimensional ℚ (Γ t))
    (hexh : ∀ v, ∃ t, v ∈ Γ t) {m : ℕ}
    (hgrowth : ∀ T, 2 * Module.finrank ℚ (Γ T) ≤ m * (2 * T + 3))
    (L : ℕ) (C : ℕ → Submodule R_66 M) (hC : ∀ i < L, C i < C (i + 1)) : L ≤ 4 * m := by
  -- a uniform level at which every subquotient is nonzero
  obtain ⟨c, hc⟩ := exists_uniform_bound (L := L)
    (P := fun i c => ∃ v ∈ relFilt Γ (C i) (C (i + 1)) c, v ≠ 0)
    (fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := IsConcreteLE.exists_of_lt (hC i hi)
      obtain ⟨t, ht⟩ := hexh w
      exact ⟨t, (C i).mkQ w, ⟨w, ⟨ht, hw1⟩, rfl⟩,
        fun h => hw2 ((Submodule.Quotient.mk_eq_zero _).1 h)⟩)
    (fun i c c' hcc' ⟨v, hv, hne⟩ => ⟨v, (hΓ.rel _ _).mono hcc' hv, hne⟩)
  set n := m * (2 * c + 3)
  set T := n + (n + c)
  -- each subquotient contributes at least `(n + 1) / 2` at level `T`
  have hlow : ∀ i < L, n + 1 ≤ 2 * Module.finrank ℚ (relFilt Γ (C i) (C (i + 1)) T) := by
    intro i hi
    obtain ⟨v, hv, hne⟩ := hc i hi
    have hfin' : ∀ t, FiniteDimensional ℚ (relFilt Γ (C i) (C (i + 1)) t) := fun t => by
      have : FiniteDimensional ℚ (Γ t ⊓ (C (i + 1)).restrictScalars ℚ : Submodule ℚ M) :=
        Submodule.finiteDimensional_inf_left _ _
      unfold relFilt; infer_instance
    exact (hΓ.rel _ _).succ_le_two_mul_finrank hfin' hv hne n
  -- telescoping
  set a : ℕ → ℕ := fun i => Module.finrank ℚ (Γ T ⊓ (C i).restrictScalars ℚ : Submodule ℚ M)
  have htele : ∀ j ≤ L, j * (n + 1) + 2 * a 0 ≤ 2 * a j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := finrank_relFilt_add (Γ := Γ) hfin (hC j (by omega)).le T
      have h3 := hlow j (by omega)
      simp only [a] at h1 ⊢
      rw [← h2]
      nlinarith
  have hL := htele L le_rfl
  have haL : a L ≤ Module.finrank ℚ (Γ T) := Submodule.finrank_mono inf_le_left
  have hg := hgrowth T
  have key : L * (n + 1) ≤ m * (2 * T + 3) := by omega
  -- `m (2T + 3) = 4 m n + n`
  have hT : m * (2 * T + 3) = 4 * m * n + n := by simp only [T, n]; ring
  rw [hT] at key
  by_contra hcon
  push Not at hcon
  have : (4 * m + 1) * (n + 1) ≤ L * (n + 1) := Nat.mul_le_mul_right _ hcon
  nlinarith

end Relative

/-! ### Finite length of `A₁ / A₁ g` -/

section Quotient

variable (g : R_66)

/-- The Bernstein filtration pushed to `A₁ / A₁ g`. -/
def quotFilt (t : ℕ) : Submodule ℚ (R_66 ⧸ Submodule.span R_66 {g}) :=
  (F t).map ((Submodule.span R_66 {g}).mkQ.restrictScalars ℚ)

theorem isFilt_quotFilt : IsFilt (quotFilt g) where
  mono a b hab := Submodule.map_mono (F_mono hab)
  x_smul n v hv := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨x * w, x_mul_mem_F hw, Submodule.Quotient.mk_smul _ x w⟩
  y_smul n v hv := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨y * w, y_mul_mem_F hw, Submodule.Quotient.mk_smul _ y w⟩

theorem finrank_quotFilt_add {m : ℕ} (hg : g ∈ F m) (hg0 : g ≠ 0) (s : ℕ) :
    Module.finrank ℚ (quotFilt g (s + m)) + (mon s).card ≤ (mon (s + m)).card := by
  have := R_66_isDomain
  set f := ((Submodule.span R_66 {g}).mkQ.restrictScalars ℚ).domRestrict (F (s + m))
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, finrank_F] at h
  let φ : F s →ₗ[ℚ] LinearMap.ker f :=
    { toFun := fun b => ⟨⟨b.val * g, mul_mem_F b.property hg⟩, by
        change (Submodule.span R_66 {g}).mkQ (b.val * g) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem _ b.val (Submodule.mem_span_singleton_self g)⟩
      map_add' := fun a b => by ext; simp [add_mul]
      map_smul' := fun q a => by ext; simp }
  have hinj : Function.Injective φ := by
    intro a b hab
    have : a.val * g = b.val * g := congrArg (fun z : LinearMap.ker f => z.val.val) hab
    exact Subtype.ext (mul_right_cancel₀ hg0 this)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_F] at hle
  unfold quotFilt
  omega

theorem growth_quotFilt {m : ℕ} (hg : g ∈ F m) (hg0 : g ≠ 0) (T : ℕ) :
    2 * Module.finrank ℚ (quotFilt g T) ≤ m * (2 * T + 3) := by
  by_cases hT : m ≤ T
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hT
    have h1 := finrank_quotFilt_add g hg hg0 s
    have h2 := two_mul_card_mon (s + m)
    have h3 := two_mul_card_mon s
    nlinarith
  · push Not at hT
    have h1 : Module.finrank ℚ (quotFilt g T) ≤ (mon T).card := by
      rw [← finrank_F]
      exact Submodule.finrank_map_le _ _
    have h2 := two_mul_card_mon T
    nlinarith

/-- **`A₁ / A₁ g` has finite length** for `g ≠ 0`: it is Artinian (and Noetherian). -/
theorem isArtinian_quot_span (hg0 : g ≠ 0) :
    IsArtinian R_66 (R_66 ⧸ Submodule.span R_66 {g}) := by
  obtain ⟨m, hg⟩ := exists_mem_F g
  have hbound := (isFilt_quotFilt g).chain_length_le (fun t => by unfold quotFilt; infer_instance)
    (fun v => by
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
      obtain ⟨t, ht⟩ := exists_mem_F w
      exact ⟨t, w, ht, rfl⟩)
    (growth_quotFilt g hg hg0)
  refine RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => ?_⟩
  have := hbound (4 * m + 1) (fun i => f (4 * m + 1 - i)) fun i hi => by
    change f _ < f _
    rw [f.map_rel_iff]
    omega
  omega

/-- For a nonzero left ideal `I`, `A₁ / I` is Artinian. -/
theorem isArtinian_quotient {I : Submodule R_66 R_66} (hI : I ≠ ⊥) : IsArtinian R_66 (R_66 ⧸ I) := by
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have := isArtinian_quot_span g hg0
  refine isArtinian_of_surjective (R_66 ⧸ Submodule.span R_66 {g})
    (Submodule.factor (p := Submodule.span R_66 {g}) (p' := I) (Submodule.span_le.2 ?_)) ?_
  · simpa using hgI
  · exact Submodule.factor_surjective _

end Quotient

end R_66

end DartLean
