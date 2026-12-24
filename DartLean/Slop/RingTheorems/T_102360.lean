module

public import DartLean.Slop.Injectivity.FIKernelExtension
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Radicals.MSystem
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

/-! # Semiprime left FI-injective rings with nil Jacobson radical are semiprimitive

No published source for this rule is known; the proof is this project's own. It shows more: a
semiprime left FI-injective ring has no nonzero nil one-sided ideal
(`eq_zero_of_isNilpotent_mul`, stated for a nil right ideal `wR`; `Rw` is nil iff `wR` is).

1. *Main step* (`map_eq_zero_of_mul_eq_zero`). Let `wR` be nil, `wz = 0` and `tq₀ = 0`. Then
   `tzwq₀` lies in every prime ideal `P`. Suppose not, and put `c = tz`. We build `Yₙ` and `qₙ`
   with `Y₀ = z`, `Yₙ₊₁ - Yₙ ∈ qₙR ∩ Rc`, `qₙ₊₁ ∈ qₙR` and, modulo `P`,
   `wYₙ·wqₙ = 0`, `cwqₙ ≠ 0`, `c(wYₙ)ⁿ ≠ 0 = c(wYₙ)ⁿ⁺¹`, and some `l` with `lwqₙ = 0` and
   `l(wYₙ)ⁿ ≠ 0`.
2. *One step* (`exists_data`, `step`). With `g = cwqₙ` and `a = c(wYₙ)ⁿ`, primeness and nilpotence
   give `u, b, b₀` with `gu ≠ 0`, `bgu = bgb = b₀gu = 0` and `b₀gba ≠ 0`. Take
   `Yₙ₊₁ = Yₙ + qₙbc`, `qₙ₊₁ = qₙu` and `l = b₀c`.
3. *Gluing* (`exists_common`). On `{l | lz ∈ Rc, lqₙ = 0 for some n}` the map
   `l ↦ lYₙ` (`n` large) is well defined with image `Rc`, so it is right multiplication by some
   `y`. Then `wy ∈ wYₙ + wqₙR` for all `n`, so `l(wy)ⁿ ≡ l(wYₙ)ⁿ ≢ 0` for the `l` of stage `n`,
   and `wy` is not nilpotent.
4. *Start* (`eq_zero_of_isNilpotent_mul`). If `R` is semiprime and `wR ≠ 0` is nil, we may take
   `w² = 0` and find `m` with `e = wmw ≠ 0` and `wm²w = 0`, then `n` with `ene ≠ 0`. Step 1 applies
   to `nw(1 - m)`, `z = (1 + m)w` and `t = q₀ = w`, whose product is `-ene`.
-/

universe u

namespace DartLean

namespace SemiprimeFINil

section Prime

variable {A : Type*} [Ring A]

theorem exists_last_pow {x : A} (hx : IsNilpotent x) (hx0 : x ≠ 0) :
    ∃ n : ℕ, x ^ (n + 1) ≠ 0 ∧ x ^ (n + 2) = 0 := by
  classical
  have hs := Nat.find_spec hx
  have hmin (j : ℕ) (hj : j < Nat.find hx) : x ^ j ≠ 0 := Nat.find_min hx hj
  obtain h | h | ⟨n, h⟩ : Nat.find hx = 0 ∨ Nat.find hx = 1 ∨ ∃ n, Nat.find hx = n + 2 := by
    rcases Nat.find hx with _ | _ | n <;> simp
  · rw [h, pow_zero] at hs
    exact absurd (by rw [← mul_one x, hs, mul_zero]) hx0
  · rw [h, pow_one] at hs
    exact absurd hs hx0
  · exact ⟨n, hmin _ (by omega), h ▸ hs⟩

variable (hA : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ r : A, a * r * b ≠ 0)

include hA in
theorem exists_kill {g a : A} (hg : ∀ r, IsNilpotent (g * r)) (hg0 : g ≠ 0) (ha : a ≠ 0) :
    ∃ u f : A, g * u ≠ 0 ∧ f * (g * u) = 0 ∧ f * a ≠ 0 := by
  obtain ⟨r, hr⟩ := hA g a hg0 ha
  obtain ⟨n, hn, hn'⟩ := exists_last_pow (hg r) fun h => hr (by rw [h, zero_mul])
  refine ⟨r * (g * r) ^ n, g * r, ?_, ?_, hr⟩
  · rwa [← mul_assoc, ← pow_succ']
  · rwa [← mul_assoc g, ← pow_succ', ← pow_succ']

include hA in
theorem exists_data {g a : A} (hg : ∀ r, IsNilpotent (g * r)) (hg0 : g ≠ 0) (ha : a ≠ 0) :
    ∃ u b b₀ : A, g * u ≠ 0 ∧ b * (g * u) = 0 ∧ b * g * b = 0 ∧ b₀ * (g * u) = 0 ∧
      b₀ * g * b * a ≠ 0 := by
  obtain ⟨u₁, f, hu₁, hf, hfa⟩ := exists_kill hA hg hg0 ha
  obtain ⟨u₂, b₀, hu₂, hb₀, hb₀g⟩ :=
    exists_kill hA (fun r => by rw [mul_assoc]; exact hg (u₁ * r)) hu₁ hu₁
  obtain ⟨r, hr⟩ := hA _ _ hb₀g hfa
  refine ⟨u₁ * u₂, u₁ * r * f, b₀, by rwa [← mul_assoc], ?_, ?_, by rwa [← mul_assoc g], ?_⟩
  · calc u₁ * r * f * (g * (u₁ * u₂)) = u₁ * r * (f * (g * u₁)) * u₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hf, mul_zero, zero_mul]
  · calc u₁ * r * f * g * (u₁ * r * f) = u₁ * r * (f * (g * u₁)) * r * f := by
          simp only [mul_assoc]
      _ = 0 := by rw [hf, mul_zero, zero_mul, zero_mul]
  · simpa only [mul_assoc] using hr

theorem add_pow_succ {θ ζ : A} (h : θ * ζ = 0) (h' : ζ * ζ = 0) (n : ℕ) :
    (θ + ζ) ^ (n + 1) = θ ^ (n + 1) + ζ * θ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, mul_add, mul_add, ← mul_assoc θ ζ, h, ← mul_assoc ζ ζ, h',
      ← pow_succ', zero_mul, add_zero, add_zero]

/-- One step of the construction, in the prime quotient. -/
theorem step {θ v c u b b₀ : A} {n : ℕ} (hθ : θ * v = 0) (hn : c * θ ^ (n + 1) = 0)
    (hbu : b * (c * v * u) = 0) (hb : b * (c * v) * b = 0)
    (hne : b₀ * (c * v) * b * (c * θ ^ n) ≠ 0) :
    (θ + v * b * c) * (v * u) = 0 ∧ c * (θ + v * b * c) ^ (n + 2) = 0 ∧
      b₀ * c * (θ + v * b * c) ^ (n + 1) ≠ 0 := by
  have h₁ : θ * (v * b * c) = 0 := by rw [← mul_assoc, ← mul_assoc, hθ, zero_mul, zero_mul]
  have h₂ : v * b * c * (v * b * c) = 0 := by
    calc _ = v * (b * (c * v) * b) * c := by simp only [mul_assoc]
      _ = 0 := by rw [hb, mul_zero, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc _ = θ * v * u + v * (b * (c * v * u)) := by rw [add_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hθ, hbu, zero_mul, mul_zero, add_zero]
  · rw [add_pow_succ h₁ h₂]
    calc _ = c * θ ^ (n + 1) * θ + c * v * b * (c * θ ^ (n + 1)) := by
          rw [mul_add, pow_succ θ (n + 1)]; simp only [mul_assoc]
      _ = 0 := by rw [hn, zero_mul, mul_zero, add_zero]
  · rw [add_pow_succ h₁ h₂]
    convert hne using 1
    calc _ = b₀ * (c * θ ^ (n + 1)) + b₀ * (c * v) * b * (c * θ ^ n) := by
          rw [mul_add]; simp only [mul_assoc]
      _ = _ := by rw [hn, mul_zero, zero_add]

end Prime

variable {R : Type u} [Ring R]

/-- **Gluing.** The left multiplications `l ↦ lYₙ` on `{l | lY₀ ∈ Rc, lqₙ = 0}` come from a single
element `y`. The map glued from them has cyclic image `Rc`, because `t ↦ c`. -/
theorem exists_common (hFI : P_108.left R) {Y q : ℕ → R} {c t : R}
    (hY : ∀ n, ∃ r, Y (n + 1) = Y n + q n * r * c) (hq : ∀ n, ∃ r, q (n + 1) = q n * r)
    (htq : t * q 0 = 0) (htY : t * Y 0 = c) :
    ∃ y : R, ∀ (n : ℕ) (l : R), l * q n = 0 → (∃ r, l * Y 0 = r * c) → l * y = l * Y n := by
  have hstab {n : ℕ} {l : R} (hl : l * q n = 0) (m : ℕ) (hm : n ≤ m) :
      l * q m = 0 ∧ l * Y m = l * Y n := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hl, rfl⟩
    | succ m _ ih =>
      obtain ⟨r, hr⟩ := hY m
      obtain ⟨s, hs⟩ := hq m
      rw [hr, hs, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ih.1]
      simpa using ih.2
  have hRc {l : R} (hl : ∃ r, l * Y 0 = r * c) (n : ℕ) : ∃ r, l * Y n = r * c := by
    induction n with
    | zero => exact hl
    | succ n ih =>
      obtain ⟨r, hr⟩ := hY n
      obtain ⟨s, hs⟩ := ih
      exact ⟨s + l * (q n * r), by rw [hr, mul_add, hs, add_mul, mul_assoc l]⟩
  let G : Submodule R (R × R) :=
    { carrier := {p | (∃ r, p.1 * Y 0 = r * c) ∧ ∃ N, ∀ n ≥ N, p.1 * q n = 0 ∧ p.2 = p.1 * Y n}
      zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
      add_mem' := by
        rintro p p' ⟨⟨r, hr⟩, N, hN⟩ ⟨⟨r', hr'⟩, N', hN'⟩
        refine ⟨⟨r + r', by rw [Prod.fst_add, add_mul, add_mul, hr, hr']⟩, max N N',
          fun n hn => ?_⟩
        obtain ⟨h₁, h₂⟩ := hN n (le_of_max_le_left hn)
        obtain ⟨h₁', h₂'⟩ := hN' n (le_of_max_le_right hn)
        exact ⟨by rw [Prod.fst_add, add_mul, h₁, h₁', add_zero],
          by rw [Prod.snd_add, Prod.fst_add, add_mul, h₂, h₂']⟩
      smul_mem' := by
        rintro s p ⟨⟨r, hr⟩, N, hN⟩
        refine ⟨⟨s * r, by rw [Prod.smul_fst, smul_eq_mul, mul_assoc, hr, mul_assoc]⟩, N,
          fun n hn => ?_⟩
        rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
          (hN n hn).1, ← (hN n hn).2]
        simp }
  have hmem {n : ℕ} {l : R} (hl : l * q n = 0) (hl' : ∃ r, l * Y 0 = r * c) :
      (l, l * Y n) ∈ G :=
    ⟨hl', n, fun m hm => ⟨(hstab hl m hm).1, (hstab hl m hm).2.symm⟩⟩
  obtain ⟨y, hy⟩ := FIInjective.exists_mul_eq_of_ker_le hFI
    (LinearMap.fst R R R ∘ₗ G.subtype) (LinearMap.snd R R R ∘ₗ G.subtype)
    (by
      rintro ⟨⟨l, v⟩, _, N, hN⟩ hl
      have hl : l = 0 := hl
      change v = 0
      simpa [hl] using (hN N le_rfl).2)
    (by
      convert Submodule.fg_span_singleton (R := R) c
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨⟨_, hmem htq ⟨1, by rw [htY, one_mul]⟩⟩, htY⟩)
      rintro _ ⟨⟨⟨l, v⟩, hl, N, hN⟩, rfl⟩
      obtain ⟨r, hr⟩ := hRc hl N
      exact Submodule.mem_span_singleton.mpr ⟨r, ((hN N le_rfl).2.trans hr).symm⟩)
  exact ⟨y, fun n l hl hl' => (hy ⟨_, hmem hl hl'⟩).symm⟩

/-- The data at stage `n`; see step 1 of the module docstring. -/
structure Stage {A : Type*} [Ring A] (π : R →+* A) (w c : R) (n : ℕ) where
  /-- The approximation `Yₙ`. -/
  Y : R
  /-- The element `qₙ`. -/
  q : R
  mul_eq_zero : π (w * Y) * π (w * q) = 0
  ne_zero : π c * π (w * q) ≠ 0
  pow_succ : π c * π (w * Y) ^ (n + 1) = 0
  exists_left : ∃ l : R, π (l * c) * π (w * q) = 0 ∧ π (l * c) * π (w * Y) ^ n ≠ 0

/-- **Main step.** The product `tzwq₀` vanishes in every prime quotient. -/
theorem map_eq_zero_of_mul_eq_zero (hFI : P_108.left R) {A : Type*} [Ring A] {π : R →+* A}
    (hπ : Function.Surjective π) (hA : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ r : A, a * r * b ≠ 0)
    {t z w q₀ : R} (hw : ∀ r, IsNilpotent (w * r)) (hwz : w * z = 0) (htq : t * q₀ = 0) :
    π (t * z * w * q₀) = 0 := by
  by_contra hne
  let c := t * z
  have hnil (q : R) (r : A) : IsNilpotent (π c * π (w * q) * r) := by
    obtain ⟨r, rfl⟩ := hπ r
    rw [← map_mul, ← map_mul]
    refine IsNilpotent.map ?_ π
    rw [mul_assoc]
    refine NITwoPrimal.isNilpotent_mul_swap ?_
    simpa only [mul_assoc] using hw (q * r * c)
  have hg0 : π c * π (w * q₀) ≠ 0 := by rwa [← map_mul, ← mul_assoc]
  have hc0 : π c ≠ 0 := left_ne_zero_of_mul hg0
  -- The initial stage.
  obtain ⟨s₀, hs₀Y, r₀, hs₀q⟩ :
      ∃ s : Stage π w c 0, s.Y = z ∧ ∃ r, s.q = q₀ * r := by
    obtain ⟨u, f, hu, hfu, hfc⟩ := exists_kill hA (hnil q₀) hg0 hc0
    obtain ⟨u, rfl⟩ := hπ u
    obtain ⟨f, rfl⟩ := hπ f
    refine ⟨⟨z, q₀ * u, by simp [hwz], ?_, by simp [hwz], f, ?_, ?_⟩, rfl, u, rfl⟩
    · simpa only [map_mul, mul_assoc] using hu
    · simpa only [map_mul, mul_assoc] using hfu
    · simpa using hfc
  -- The inductive step.
  have hstep (n : ℕ) (s : Stage π w c n) : ∃ s' : Stage π w c (n + 1),
      (∃ r, s'.Y = s.Y + s.q * r * c) ∧ ∃ r, s'.q = s.q * r := by
    obtain ⟨l, -, hl⟩ := s.exists_left
    obtain ⟨u, b, b₀, hu, hbu, hb, hb₀u, hne⟩ := exists_data hA (hnil s.q) s.ne_zero
      (a := π c * π (w * s.Y) ^ n) fun h => hl (by rw [map_mul, mul_assoc, h, mul_zero])
    obtain ⟨u, rfl⟩ := hπ u
    obtain ⟨b, rfl⟩ := hπ b
    obtain ⟨b₀, rfl⟩ := hπ b₀
    obtain ⟨h₁, h₂, h₃⟩ := step s.mul_eq_zero s.pow_succ hbu hb hne
    have hY : π (w * (s.Y + s.q * b * c)) = π (w * s.Y) + π (w * s.q) * π b * π c := by
      simp only [mul_add, map_add, map_mul, mul_assoc]
    have hq : π (w * (s.q * u)) = π (w * s.q) * π u := by simp only [map_mul, mul_assoc]
    refine ⟨⟨s.Y + s.q * b * c, s.q * u, by rwa [hY, hq], ?_, by rwa [hY], b₀, ?_, ?_⟩,
      ⟨b, rfl⟩, u, rfl⟩
    · rwa [hq, ← mul_assoc]
    · rw [hq, map_mul, mul_assoc, ← mul_assoc (π c)]
      exact hb₀u
    · rwa [hY, map_mul]
  choose next hnextY hnextq using hstep
  let S : (n : ℕ) → Stage π w c n := fun n => Nat.rec s₀ next n
  obtain ⟨y, hy⟩ := exists_common hFI (Y := fun n => (S n).Y) (q := fun n => (S n).q) (c := c)
    (t := t) (fun n => hnextY n (S n)) (fun n => hnextq n (S n))
    (by change t * s₀.q = 0; rw [hs₀q, ← mul_assoc, htq, zero_mul])
    (by change t * s₀.Y = c; rw [hs₀Y])
  obtain ⟨M, hM⟩ := hw y
  obtain ⟨h, hh⟩ := (P_95_iff R).mp (T_160 hFI) (w * (S M).q) (w * y - w * (S M).Y) fun l hl => by
    rw [← mul_assoc] at hl
    rw [mul_sub, ← mul_assoc, ← mul_assoc, sub_eq_zero]
    refine hy M (l * w) hl ⟨0, ?_⟩
    change l * w * s₀.Y = 0 * c
    rw [hs₀Y, mul_assoc, hwz, mul_zero, zero_mul]
  obtain ⟨l, hl, hlM⟩ := (S M).exists_left
  have hpow (j : ℕ) : π (l * c) * π (w * y) ^ j = π (l * c) * π (w * (S M).Y) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hz : π (l * c) * π (w * (S M).Y) ^ j * π (w * (S M).q) = 0 := by
        cases j with
        | zero => simpa using hl
        | succ j => rw [_root_.pow_succ, mul_assoc, mul_assoc, (S M).mul_eq_zero, mul_zero, mul_zero]
      rw [_root_.pow_succ, _root_.pow_succ, ← mul_assoc, ih, eq_add_of_sub_eq' hh, map_add,
        map_mul π (w * (S M).q), mul_add, ← mul_assoc _ _ (π h), hz, zero_mul, add_zero, mul_assoc]
  exact hlM (by rw [← hpow, ← map_pow, hM, map_zero, mul_zero])

/-- **A semiprime left FI-injective ring has no nonzero nil right ideal `wR`.** -/
theorem eq_zero_of_isNilpotent_mul (hR : P_11 R) (hFI : P_108.left R) {w : R}
    (hw : ∀ r, IsNilpotent (w * r)) : w = 0 := by
  by_contra hw0
  -- Reduce to `w² = 0`.
  wlog hww : w * w = 0 generalizing w
  · obtain ⟨n, hn, hn'⟩ := exists_last_pow (by simpa using hw 1) hw0
    refine this (w := w ^ (n + 1)) (fun r => ?_) hn ?_
    · rw [pow_succ', mul_assoc]
      exact hw _
    · rw [← pow_add, show n + 1 + (n + 1) = n + 2 + n by ring, pow_add, hn', zero_mul]
  have hsemi {a : R} (ha : a ≠ 0) : ∃ r, a * r * a ≠ 0 := by
    by_contra! h
    exact ha (hR a h)
  -- Find `m` with `wmw ≠ 0 = wm²w`.
  obtain ⟨m, hm, hm'⟩ : ∃ m, w * m * w ≠ 0 ∧ w * (m * m) * w = 0 := by
    classical
    obtain ⟨r, hr⟩ := hsemi hw0
    obtain ⟨s, hs⟩ := hsemi hr
    obtain ⟨N, hN⟩ : IsNilpotent (r * (w * s * w * r)) :=
      NITwoPrimal.isNilpotent_mul_swap (by simpa only [mul_assoc] using hw (s * w * r * r))
    set m := r * (w * s * w * r)
    have hm1 : w * m ^ 1 * w ≠ 0 := by simpa only [m, pow_one, mul_assoc] using hs
    have hzero {i : ℕ} (hi : N ≤ i) : w * m ^ i * w = 0 := by
      rw [pow_eq_zero_of_le hi hN, mul_zero, zero_mul]
    have hN1 : 1 ≤ N := by
      by_contra h
      exact hm1 (hzero (by omega))
    let j := Nat.findGreatest (fun i => w * m ^ i * w ≠ 0) N
    have hj : 1 ≤ j := Nat.le_findGreatest hN1 hm1
    refine ⟨m ^ j, Nat.findGreatest_spec (P := fun i => w * m ^ i * w ≠ 0) hN1 hm1, ?_⟩
    rw [← pow_add]
    rcases le_total N (j + j) with h | h
    · exact hzero h
    · exact not_not.mp (Nat.findGreatest_is_greatest (P := fun i => w * m ^ i * w ≠ 0)
        (by change j < j + j; omega) h)
  obtain ⟨n, hn⟩ := hsemi hm
  refine hn (eq_zero_of_semiprime_of_mem_minimalPrimes hR fun P hP => ?_)
  have hπ (x : R) : Ideal.Quotient.mk P.asIdeal x = 0 ↔ x ∈ P := by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have h := map_eq_zero_of_mul_eq_zero hFI (π := Ideal.Quotient.mk P.asIdeal)
    Ideal.Quotient.mk_surjective
    (fun a b ha hb => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      by_contra! hab
      exact (hP.prop.2 a b fun r => (hπ _).mp (by simpa using hab (Ideal.Quotient.mk _ r))).elim
        (fun h => ha ((hπ a).mpr h)) fun h => hb ((hπ b).mpr h))
    (t := w) (z := (1 + m) * w) (w := n * (w * (1 - m))) (q₀ := w)
    (fun r => by
      rw [mul_assoc]
      refine NITwoPrimal.isNilpotent_mul_swap ?_
      simpa only [mul_assoc] using hw ((1 - m) * (r * n)))
    (by
      calc _ = n * (w * w - w * (m * m) * w) := by noncomm_ring
        _ = 0 := by rw [hww, hm', sub_zero, mul_zero])
    hww
  rw [hπ] at h
  have he : w * ((1 + m) * w) * (n * (w * (1 - m))) * w = -(w * m * w * n * (w * m * w)) := by
    calc _ = (w * w + w * m * w) * n * (w * w - w * m * w) := by noncomm_ring
      _ = _ := by rw [hww, zero_add, zero_sub, mul_neg]
  rw [he] at h
  simpa using P.neg_mem h

end SemiprimeFINil

@[dart_ring_theorem]
theorem T_102360 {R : Type u} [Ring R] : P_11 R ∧ P_108.left R ∧ P_22 R → P_6 R := by
  rintro ⟨h11, h108, h22⟩
  exact (Submodule.eq_bot_iff _).mpr fun x hx =>
    SemiprimeFINil.eq_zero_of_isNilpotent_mul h11 h108 fun r =>
      h22 _ (Ideal.mul_mem_right r _ hx)

/-- The opposite-ring mirror of `T_102360`. -/
theorem T_102360_mirror {R : Type u} [Ring R] : P_11 R ∧ P_108.right R ∧ P_22 R → P_6 R :=
  fun ⟨h11, h108, h22⟩ => (SymmetricRingProperty.symmetric_iff' R P_6).mpr
    (T_102360 ⟨P_11.symmetric h11, h108, P_22.symmetric h22⟩)

end DartLean
