module

public import DartLean.Slop.RingTheorems.T_101349.HLocalPruferStableRange

@[expose] public section

universe u

namespace DartLean

/-! # An `h`-local Prüfer domain henselian at a nonzero prime is Bézout

Let `D` be an `h`-local arithmetical domain (= Prüfer domain), `Q ≠ 0` a prime at which simple
roots of monic polynomials lift (`HLocalSR.HenselCubic Q`), and `𝔫₀ ⊇ Q` maximal.  Then `D` is
Bézout (`HLocalPBez.isBezout`).

Write `c ∣_N x` (`HLocalSR.LD N c x`) for "`c` divides `x` in `D_N`".  Call `g` a **local
generator of `a` at `𝔫`** (`IsLocGen 𝔫 a g`) if `g` and `a` divide each other at `𝔫` and `g`
lies in no other maximal ideal; in valuation language, `g` has the value of `a` at `𝔫` and value
`0` everywhere else.

* **Root lemma** (`LD_root`): if `x, y ≠ 0` and `(xy)² ∣_N (x + y)`, then `x` and `y` divide each
  other at `N`.  (`x = ky` locally with `k ∈ N` would give `k² y³ ∣ (k + 1)`.)
* **At `𝔫₀`** (`locGen_at_place`, `a ∈ 𝔫₀`).  By CRT choose `c₁ ≡ -1 - a mod Q` and
  `c₁ ≡ 0 mod a²` at the other maximal ideals containing `a`.  `X² + c₁X + a ≡ (X - 1)(X - a)`
  mod `Q` has the simple root `1`, so Hensel gives roots `θ ≡ 1` and `θ'` with `θθ' = a`.  At the
  other zeros of `a` the root lemma makes `θ, θ'` associated, so `g = θ'/θ ∈ D` is a local
  generator of `a` at `𝔫₀`.
* **Off `𝔫₀`** (`locGen_off_place`, `a ∈ 𝔫 ≠ 𝔫₀`).  By CRT choose `c₀ ≡ 0 mod Q`,
  `c₀ ≡ a mod a²` at `𝔫`, and then `c₁ ≡ -1 mod Q`, `c₁ ≡ 1` at `𝔫`, `c₁ ≡ 0 mod c₀²` at the
  other zeros of `c₀`.  `X² + c₁X + c₀ ≡ X(X - 1)` mod `Q`; Hensel gives roots `θ ≡ 1`, `θ'`.  At
  `𝔫` one root is a unit and the other has the value of `a`; at `𝔫₀`, `θ` is a unit and `θ'` has
  the value of `c₀`; elsewhere the roots are associated.  Dividing by (or multiplying with) the
  local generator `h` of `c₀` at `𝔫₀` gives `g = θ'/(θh)` or `g = θh/θ'` in `D`, a local generator
  of `a` at `𝔫`.
* **Bézout** (`isBezout`).  For `a ≠ 0`, at each of the finitely many maximal ideals `N ∋ a` pick
  `c_N ∈ {a, b}` dividing both at `N` (arithmetical comparability) and a local generator `g_N` of
  `c_N` at `N`; then `(a, b) = (∏ g_N)` by the local–global principle.

Using the residues `1, a` (at `𝔫₀`) and `1, 0` (off `𝔫₀`) modulo `Q`, together with the `𝔫₀`
step, avoids any case split on the residue field at `Q`.
-/

namespace HLocalPBez

open Polynomial HLocalSR

variable {D : Type u} [CommRing D]

section Basic

variable {N : Ideal D} [hN : N.IsPrime]

omit hN in
theorem LD_one_iff {x : D} : LD N x 1 ↔ x ∉ N := by
  constructor
  · rintro ⟨s, hs, k, hk⟩ hx
    exact hs (by rw [mul_one] at hk; rw [hk]; exact N.mul_mem_right k hx)
  · intro hx
    exact ⟨x, hx, by rw [mul_one]⟩

theorem LD.mul_unit_left {c x u : D} (hu : u ∉ N) (h : LD N c x) : LD N (u * c) x := by
  obtain ⟨s, hs, k, hk⟩ := h
  exact ⟨u * s, mul_notMem hu hs, k, by linear_combination u * hk⟩

theorem LD.of_mul_unit {c x u : D} (hu : u ∉ N) (h : LD N c (u * x)) : LD N c x := by
  obtain ⟨s, hs, k, hk⟩ := h
  exact ⟨s * u, mul_notMem hs hu, k, by linear_combination hk⟩

/-- `c ≡ a mod a²` at `N ∋ a` makes `a` and `c` divide each other at `N`. -/
theorem LD_assoc_of_sq {a c : D} (ha : a ∈ N) (h : LD N (a ^ 2) (c - a)) :
    LD N a c ∧ LD N c a := by
  refine ⟨?_, ?_⟩
  · have := (h.mono (dvd_pow_self a two_ne_zero)).add (LD.of_dvd (N := N) (dvd_refl a))
    rwa [sub_add_cancel] at this
  · obtain ⟨s, hs, k, hk⟩ := h
    refine ⟨s + a * k, fun h' => hs ?_, s, by linear_combination -hk⟩
    have := N.sub_mem h' (N.mul_mem_right k ha)
    rwa [add_sub_cancel_right] at this

/-- Congruences modulo a prime `Q ⊆ 𝔫₀` are encoded at `𝔫₀` with a modulus `q ∈ Q`. -/
theorem mem_of_LD {Q 𝔫₀ : Ideal D} [hQ : Q.IsPrime] (hQ𝔫 : Q ≤ 𝔫₀) {q z : D} (hq : q ∈ Q)
    (h : LD 𝔫₀ q z) : z ∈ Q := by
  obtain ⟨s, hs, k, hk⟩ := h
  have : s * z ∈ Q := hk ▸ Q.mul_mem_right k hq
  exact (hQ.mem_or_mem this).resolve_left fun h => hs (hQ𝔫 h)

variable [IsDomain D]

/-- One half of the root lemma. -/
theorem LD_root_symm {x y : D} (hy : y ≠ 0) (h : LD N ((x * y) ^ 2) (x + y))
    (hxy : LD N y x) : LD N x y := by
  obtain ⟨s, hs, k, hk⟩ := hxy
  obtain ⟨t, ht, m, hm⟩ := h
  have hk' : k ∉ N := by
    intro hkN
    have key : y * (t * (k + s) * s ^ 2 - s * k ^ 2 * y ^ 3 * m) = 0 := by
      linear_combination s ^ 3 * hm + (s * y ^ 2 * m * (s * x + y * k) - t * s ^ 2) * hk
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hy)
    have hks : k + s ∉ N := fun h' => hs (by simpa using N.sub_mem h' hkN)
    apply mul_notMem (mul_notMem ht hks) (fun h' => hs (hN.mem_of_pow_mem 2 h'))
    rw [heq]
    exact N.mul_mem_right _ (N.mul_mem_right _ (N.mul_mem_left _ (N.pow_mem_of_mem hkN 2
      two_pos)))
  exact ⟨k, hk', s, by linear_combination -hk⟩

/-- **Root lemma**: `(xy)² ∣_N (x + y)` makes `x` and `y` divide each other at `N`. -/
theorem LD_root (harith : ArithCriterion D) {x y : D} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : LD N ((x * y) ^ 2) (x + y)) : LD N x y ∧ LD N y x := by
  rcases HLocalPSR.LD_total harith N x y with h1 | h1
  · exact ⟨h1, LD_root_symm hx (by rwa [mul_comm y x, add_comm]) h1⟩
  · exact ⟨LD_root_symm hy h h1, h1⟩

end Basic

/-- The maximal ideals containing a nonzero element of an `h`-local domain form a finite set. -/
theorem exists_finset_max (hhl : IsHLocal D) {c : D} (hc : c ≠ 0) :
    ∃ S : Finset (Ideal D), ∀ N, N ∈ S ↔ N.IsMaximal ∧ c ∈ N := by
  classical
  by_cases hcu : IsUnit c
  · refine ⟨∅, fun N => ?_⟩
    simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun hN hcN => hN.ne_top (Ideal.eq_top_of_isUnit_mem _ hcN hcu)
  · have hspan : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have hspan' : Ideal.span {c} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
    have hfin := hhl.1 _ hspan hspan'
    refine ⟨hfin.toFinset, fun N => ?_⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.span_singleton_le_iff_mem]

/-- `g` is a local generator of `a` at `𝔫`: `g` and `a` divide each other at `𝔫`, and `g` lies in
no other maximal ideal. -/
def IsLocGen (𝔫 : Ideal D) (a g : D) : Prop :=
  LD 𝔫 g a ∧ LD 𝔫 a g ∧ ∀ N : Ideal D, N.IsMaximal → N ≠ 𝔫 → g ∉ N

/-- The Hensel step: `X² + c₁X + c₀` with `1 + c₁ + c₀ ∈ Q` and `1 - c₀ ∉ Q` has roots `θ ≡ 1`
and `θ'` in `D`. -/
theorem exists_roots {Q : Ideal D} [hQ : Q.IsPrime] (H : HenselCubic Q) {c₀ c₁ : D}
    (h1 : 1 + c₁ + c₀ ∈ Q) (h2 : 1 - c₀ ∉ Q) :
    ∃ θ θ' : D, θ - 1 ∈ Q ∧ θ + θ' = -c₁ ∧ θ * θ' = c₀ := by
  let f : D[X] := X ^ 2 + (C c₁ * X + C c₀)
  have hf : f.Monic := monic_X_pow_add (by compute_degree!)
  have hfe : ∀ x, f.eval x = x ^ 2 + c₁ * x + c₀ := fun x => by simp [f]; ring
  have hfd : f.derivative.eval 1 = 2 + c₁ := by simp [f]; ring
  have hf1 : f.eval 1 ∈ Q := by rw [hfe]; simpa [add_comm, add_left_comm, add_assoc] using h1
  have hfd1 : f.derivative.eval 1 ∉ Q := by
    rw [hfd]
    intro h
    apply h2
    have := Q.sub_mem h h1
    rwa [show 2 + c₁ - (1 + c₁ + c₀) = 1 - c₀ by ring] at this
  obtain ⟨θ, hθ, hθ1⟩ := H f hf 1 hf1 hfd1
  rw [hfe] at hθ
  exact ⟨θ, -c₁ - θ, LD.mem hf1 hθ1, by ring, by linear_combination -hθ⟩

section Main

variable [IsDomain D] (harith : ArithCriterion D) (hhl : IsHLocal D) {𝔫₀ Q : Ideal D}
  (h𝔫₀ : 𝔫₀.IsMaximal) [hQp : Q.IsPrime] (hQ𝔫 : Q ≤ 𝔫₀) (hQ0 : Q ≠ ⊥) (H : HenselCubic Q)
include harith hhl h𝔫₀ hQ𝔫 hQ0 H

/-- **A local generator at `𝔫₀`.** -/
theorem locGen_at_place {a : D} (ha : a ≠ 0) (haJ : a ∈ 𝔫₀) : ∃ g, IsLocGen 𝔫₀ a g := by
  classical
  have : 𝔫₀.IsPrime := h𝔫₀.isPrime
  obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  obtain ⟨S, hS⟩ := exists_finset_max hhl ha
  have hSm : ∀ N ∈ S, N.IsMaximal := fun N hN => ((hS N).1 hN).1
  obtain ⟨c₁, hc₁⟩ := exists_LD_crt hhl (mul_ne_zero hq0 (pow_ne_zero 2 ha)) S hSm
    (fun N => if N = 𝔫₀ then -1 - a else 0)
  have hJ : LD 𝔫₀ q (c₁ - (-1 - a)) := by
    have := hc₁ 𝔫₀ ((hS _).2 ⟨h𝔫₀, haJ⟩)
    rw [ite_eq_left rfl] at this
    exact this.mono (dvd_mul_right q _)
  have hQc : 1 + c₁ + a ∈ Q := by
    have := mem_of_LD hQ𝔫 hqQ hJ
    rwa [show c₁ - (-1 - a) = 1 + c₁ + a by ring] at this
  have hoth : ∀ N ∈ S, N ≠ 𝔫₀ → LD N (a ^ 2) c₁ := by
    intro N hN hne
    have := hc₁ N hN
    rw [ite_eq_right hne, sub_zero] at this
    exact this.mono (dvd_mul_left _ q)
  have h2 : 1 - a ∉ Q := fun h => h𝔫₀.ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using 𝔫₀.add_mem (hQ𝔫 h) haJ))
  obtain ⟨θ, θ', hθ1, hθs, hθp⟩ := exists_roots H hQc h2
  have hθJ : θ ∉ 𝔫₀ := fun h => h𝔫₀.ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using 𝔫₀.sub_mem h (hQ𝔫 hθ1)))
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul (hθp ▸ ha)
  have hθ'0 : θ' ≠ 0 := right_ne_zero_of_mul (hθp ▸ ha)
  have hloc : ∀ N : Ideal D, N.IsMaximal → N ≠ 𝔫₀ → a ∈ N → LD N θ θ' ∧ LD N θ' θ := by
    intro N hN hne haN
    have : N.IsPrime := hN.isPrime
    refine LD_root harith hθ0 hθ'0 ?_
    rw [hθp, hθs]
    exact (hoth N ((hS N).2 ⟨hN, haN⟩) hne).neg
  obtain ⟨g, hg⟩ : θ ∣ θ' := dvd_of_forall_LD fun N hN hθN => by
    have : N.IsPrime := hN.isPrime
    exact (hloc N hN (fun h => hθJ (h ▸ hθN)) (hθp ▸ N.mul_mem_right _ hθN)).1
  refine ⟨g, LD.of_dvd ⟨θ * θ, by rw [← hθp, hg]; ring⟩,
    ⟨θ ^ 2, fun h => hθJ (this.mem_of_pow_mem 2 h), 1, by rw [← hθp, hg]; ring⟩, ?_⟩
  intro N hN hne hgN
  have : N.IsPrime := hN.isPrime
  have haN : a ∈ N := by rw [← hθp, hg]; exact N.mul_mem_left _ (N.mul_mem_left _ hgN)
  obtain ⟨t, ht, k, hk⟩ := (hloc N hN hne haN).2
  apply ht
  have : θ * (t - g * k) = 0 := by rw [hg] at hk; linear_combination hk
  rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hθ0)]
  exact N.mul_mem_right _ hgN

/-- **A local generator off `𝔫₀`.** -/
theorem locGen_off_place {𝔫 : Ideal D} (h𝔫 : 𝔫.IsMaximal) (hne : 𝔫 ≠ 𝔫₀) {a : D} (ha : a ≠ 0)
    (ha𝔫 : a ∈ 𝔫) : ∃ g, IsLocGen 𝔫 a g := by
  classical
  have : 𝔫₀.IsPrime := h𝔫₀.isPrime
  have : 𝔫.IsPrime := h𝔫.isPrime
  obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  -- the constant term
  have hT₀ : ∀ N ∈ ({𝔫₀, 𝔫} : Finset (Ideal D)), N.IsMaximal := by
    intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact h𝔫₀
    · rw [Finset.mem_singleton.1 hN]; exact h𝔫
  obtain ⟨c₀, hc₀⟩ := exists_LD_crt hhl (mul_ne_zero hq0 (pow_ne_zero 2 ha)) {𝔫₀, 𝔫} hT₀
    (fun N => if N = 𝔫₀ then 0 else a)
  have hc₀Q : c₀ ∈ Q := by
    have := hc₀ 𝔫₀ (by simp)
    rw [ite_eq_left rfl, sub_zero] at this
    exact mem_of_LD hQ𝔫 hqQ (this.mono (dvd_mul_right q _))
  have hA : LD 𝔫 a c₀ ∧ LD 𝔫 c₀ a := by
    have := hc₀ 𝔫 (by simp)
    rw [ite_eq_right hne] at this
    exact LD_assoc_of_sq ha𝔫 (this.mono (dvd_mul_left _ q))
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    obtain ⟨s, hs, k, hk⟩ := hA.2
    rw [zero_mul] at hk
    exact hs (((mul_eq_zero.mp hk).resolve_right ha) ▸ 𝔫.zero_mem)
  -- the middle coefficient
  obtain ⟨S, hS⟩ := exists_finset_max hhl hc₀0
  have hT₁ : ∀ N ∈ insert 𝔫₀ (insert 𝔫 S), N.IsMaximal := by
    intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact h𝔫₀
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact h𝔫
    · exact ((hS N).1 hN).1
  obtain ⟨c₁, hc₁⟩ := exists_LD_crt hhl
    (mul_ne_zero (mul_ne_zero hq0 ha) (pow_ne_zero 2 hc₀0)) (insert 𝔫₀ (insert 𝔫 S)) hT₁
    (fun N => if N = 𝔫₀ then -1 else if N = 𝔫 then 1 else 0)
  have hc₁Q : c₁ + 1 ∈ Q := by
    have := hc₁ 𝔫₀ (by simp)
    rw [ite_eq_left rfl, sub_neg_eq_add] at this
    exact mem_of_LD hQ𝔫 hqQ (this.mono (dvd_mul_of_dvd_left (dvd_mul_right q a) _))
  have hc₁𝔫 : c₁ ∉ 𝔫 := by
    have := hc₁ 𝔫 (by simp)
    rw [ite_eq_right hne, ite_eq_left rfl] at this
    have h1 : c₁ - 1 ∈ 𝔫 := LD.mem ha𝔫 (this.mono (dvd_mul_of_dvd_left (dvd_mul_left a q) _))
    exact fun h => h𝔫.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔫.sub_mem h h1))
  have hc₁S : ∀ N ∈ S, N ≠ 𝔫₀ → N ≠ 𝔫 → LD N (c₀ ^ 2) c₁ := by
    intro N hN h0 h1
    have := hc₁ N (by simp [hN])
    rw [ite_eq_right h0, ite_eq_right h1, sub_zero] at this
    exact this.mono (dvd_mul_left _ _)
  -- the roots
  have h1 : 1 + c₁ + c₀ ∈ Q := by
    have := Q.add_mem hc₁Q hc₀Q
    rwa [show c₁ + 1 + c₀ = 1 + c₁ + c₀ by ring] at this
  have h2 : 1 - c₀ ∉ Q := fun h => hQp.ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using Q.add_mem h hc₀Q))
  obtain ⟨θ, θ', hθ1, hθs, hθp⟩ := exists_roots H h1 h2
  have hθJ : θ ∉ 𝔫₀ := fun h => h𝔫₀.ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using 𝔫₀.sub_mem h (hQ𝔫 hθ1)))
  have hθ0 : θ ≠ 0 := left_ne_zero_of_mul (hθp ▸ hc₀0)
  have hθ'0 : θ' ≠ 0 := right_ne_zero_of_mul (hθp ▸ hc₀0)
  have hloc : ∀ N : Ideal D, N.IsMaximal → N ≠ 𝔫₀ → N ≠ 𝔫 → c₀ ∈ N →
      LD N θ θ' ∧ LD N θ' θ := by
    intro N hN h0 h1 hcN
    have : N.IsPrime := hN.isPrime
    refine LD_root harith hθ0 hθ'0 ?_
    rw [hθp, hθs]
    exact (hc₁S N ((hS N).2 ⟨hN, hcN⟩) h0 h1).neg
  -- the local generator of `c₀` at `𝔫₀`
  obtain ⟨h, hh1, hh2, hh3⟩ := locGen_at_place harith hhl h𝔫₀ hQ𝔫 hQ0 H hc₀0 (hQ𝔫 hc₀Q)
  have hh𝔫 : h ∉ 𝔫 := hh3 𝔫 h𝔫 hne
  have hh0 : h ≠ 0 := fun h0 => hh𝔫 (h0 ▸ 𝔫.zero_mem)
  have hor : θ ∉ 𝔫 ∨ θ' ∉ 𝔫 := by
    by_contra hcon
    push Not at hcon
    have hc : c₁ = -(θ + θ') := by rw [hθs]; ring
    exact hc₁𝔫 (hc ▸ 𝔫.neg_mem (𝔫.add_mem hcon.1 hcon.2))
  rcases hor with hθ𝔫 | hθ'𝔫
  · -- `θ` is a unit at `𝔫`: `g = θ' / (θ h)`
    obtain ⟨g, hg⟩ : θ * h ∣ θ' := dvd_of_forall_LD fun N hN hN' => by
      have : N.IsPrime := hN.isPrime
      by_cases hN0 : N = 𝔫₀
      · subst hN0
        rw [← hθp] at hh1
        exact LD.mul_unit_left hθJ (LD.of_mul_unit hθJ hh1)
      · have hhN := hh3 N hN hN0
        have hθN : θ ∈ N := (this.mem_or_mem hN').resolve_right hhN
        have hN𝔫 : N ≠ 𝔫 := fun e => hθ𝔫 (e ▸ hθN)
        rw [mul_comm]
        exact LD.mul_unit_left hhN (hloc N hN hN0 hN𝔫 (hθp ▸ N.mul_mem_right _ hθN)).1
    refine ⟨g, ?_, ?_, ?_⟩
    · have h1 : LD 𝔫 g θ' := LD.of_dvd ⟨θ * h, by rw [hg]; ring⟩
      have h2 : LD 𝔫 θ' c₀ := LD.of_dvd ⟨θ, by rw [← hθp]; ring⟩
      exact (h1.trans h2).trans hA.2
    · have := hA.1
      rw [← hθp, hg, show θ * (θ * h * g) = (θ * θ * h) * g by ring] at this
      exact LD.of_mul_unit (mul_notMem (mul_notMem hθ𝔫 hθ𝔫) hh𝔫) this
    · intro N hN hN𝔫 hgN
      have : N.IsPrime := hN.isPrime
      have hcN : c₀ ∈ N := by
        rw [← hθp, hg]; exact N.mul_mem_left _ (N.mul_mem_left _ hgN)
      by_cases hN0 : N = 𝔫₀
      · subst hN0
        obtain ⟨s, hs, k, hk⟩ := hh2
        apply hs
        have : h * (s - θ * θ * g * k) = 0 := by
          rw [← hθp, hg] at hk; linear_combination hk
        rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hh0)]
        exact N.mul_mem_right _ (N.mul_mem_left _ hgN)
      · obtain ⟨t, ht, k, hk⟩ := (hloc N hN hN0 hN𝔫 hcN).2
        apply ht
        have : θ * (t - h * g * k) = 0 := by rw [hg] at hk; linear_combination hk
        rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hθ0)]
        exact N.mul_mem_right _ (N.mul_mem_left _ hgN)
  · -- `θ'` is a unit at `𝔫`: `g = θ h / θ'`
    obtain ⟨g, hg⟩ : θ' ∣ θ * h := dvd_of_forall_LD fun N hN hN' => by
      have : N.IsPrime := hN.isPrime
      by_cases hN0 : N = 𝔫₀
      · subst hN0
        rw [← hθp, mul_comm θ θ'] at hh2
        exact (hh2.mono (dvd_mul_right θ' θ)).mul_left θ
      · have hN𝔫 : N ≠ 𝔫 := fun e => hθ'𝔫 (e ▸ hN')
        exact (hloc N hN hN0 hN𝔫 (hθp ▸ N.mul_mem_left _ hN')).2.mul_right h
    refine ⟨g, ?_, ?_, ?_⟩
    · have h1 : LD 𝔫 g (h * θ) := LD.of_dvd ⟨θ', by rw [mul_comm h θ, hg]; ring⟩
      have h2 : LD 𝔫 θ c₀ := LD.of_dvd ⟨θ', hθp.symm⟩
      exact ((LD.of_mul_unit hh𝔫 h1).trans h2).trans hA.2
    · have := hA.1.mul_right h
      rw [show c₀ * h = (θ' * θ') * g by rw [← hθp]; linear_combination θ' * hg]
        at this
      exact LD.of_mul_unit (mul_notMem hθ'𝔫 hθ'𝔫) this
    · intro N hN hN𝔫 hgN
      have : N.IsPrime := hN.isPrime
      have hθhN : θ * h ∈ N := hg ▸ N.mul_mem_left _ hgN
      by_cases hN0 : N = 𝔫₀
      · subst hN0
        obtain ⟨s, hs, k, hk⟩ := hh1
        have heq0 : h * (s * θ ^ 2 - k * g) = 0 := by
          linear_combination s * θ * hg + g * s * hθp + g * hk
        apply mul_notMem hs (fun h' => hθJ (this.mem_of_pow_mem 2 h'))
        rw [sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hh0)]
        exact N.mul_mem_left _ hgN
      · have hhN := hh3 N hN hN0
        have hθN : θ ∈ N := (this.mem_or_mem hθhN).resolve_right hhN
        obtain ⟨t, ht, k, hk⟩ := (hloc N hN hN0 hN𝔫 (hθp ▸ N.mul_mem_right _ hθN)).1
        apply mul_notMem ht hhN
        have : θ' * (t * h - g * k) = 0 := by linear_combination h * hk + k * hg
        rw [sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hθ'0)]
        exact N.mul_mem_right _ hgN

/-- **Local generators exist at every maximal ideal.** -/
theorem locGen {𝔫 : Ideal D} (h𝔫 : 𝔫.IsMaximal) {a : D} (ha : a ≠ 0) : ∃ g, IsLocGen 𝔫 a g := by
  have : 𝔫.IsPrime := h𝔫.isPrime
  by_cases ha𝔫 : a ∈ 𝔫
  · by_cases hne : 𝔫 = 𝔫₀
    · subst hne
      exact locGen_at_place harith hhl h𝔫 hQ𝔫 hQ0 H ha ha𝔫
    · exact locGen_off_place harith hhl h𝔫₀ hQ𝔫 hQ0 H h𝔫 hne ha ha𝔫
  · refine ⟨1, LD.of_dvd (one_dvd a), LD_one_iff.2 ha𝔫, fun N hN _ h1 => hN.ne_top ?_⟩
    exact (Ideal.eq_top_iff_one _).2 h1

/-- **Theorem.** An `h`-local Prüfer domain henselian at a nonzero prime is Bézout. -/
theorem isBezout : IsBezout D := by
  classical
  refine IsBezout.iff_span_pair_isPrincipal.2 fun a b => ?_
  by_cases ha : a = 0
  · subst ha
    refine ⟨b, ?_⟩
    rw [Ideal.span_insert, Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq]
  obtain ⟨S, hS⟩ := exists_finset_max hhl ha
  have key : ∀ N : S, ∃ g c : D, (c = a ∨ c = b) ∧ LD (N : Ideal D) c a ∧
      LD (N : Ideal D) c b ∧ IsLocGen (N : Ideal D) c g := by
    rintro ⟨N, hN⟩
    have hNm := ((hS N).1 hN).1
    have : N.IsPrime := hNm.isPrime
    rcases HLocalPSR.LD_total harith N a b with h | h
    · obtain ⟨g, hg⟩ := locGen harith hhl h𝔫₀ hQ𝔫 hQ0 H hNm ha
      exact ⟨g, a, Or.inl rfl, LD.of_dvd dvd_rfl, h, hg⟩
    · have hb : b ≠ 0 := by
        rintro rfl
        obtain ⟨s, hs, k, hk⟩ := h
        rw [zero_mul] at hk
        exact hs (((mul_eq_zero.mp hk).resolve_right ha) ▸ N.zero_mem)
      obtain ⟨g, hg⟩ := locGen harith hhl h𝔫₀ hQ𝔫 hQ0 H hNm hb
      exact ⟨g, b, Or.inr rfl, h, LD.of_dvd dvd_rfl, hg⟩
  choose G C hC hCa hCb hG using key
  set g := ∏ N : S, G N with hgdef
  -- splitting off one factor
  have hsplit : ∀ M : S, g = G M * ∏ N ∈ Finset.univ.erase M, G N ∧
      ∏ N ∈ Finset.univ.erase M, G N ∉ (M : Ideal D) := by
    intro M
    refine ⟨(Finset.mul_prod_erase _ _ (Finset.mem_univ M)).symm, ?_⟩
    have : (M : Ideal D).IsPrime := ((hS M).1 M.property).1.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨N, hN, hGN⟩
    exact (hG N).2.2 M ((hS M).1 M.property).1
      (fun e => (Finset.mem_erase.1 hN).1 (Subtype.ext e.symm)) hGN
  have hmemS : ∀ N : Ideal D, N.IsMaximal → g ∈ N → N ∈ S := by
    intro N hN hgN
    have : N.IsPrime := hN.isPrime
    rw [hgdef, Ideal.IsPrime.prod_mem_iff] at hgN
    obtain ⟨M, -, hM⟩ := hgN
    by_contra hNS
    exact (hG M).2.2 N hN (fun e => hNS (e ▸ M.property)) hM
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    have hdvd : ∀ x, (∀ M : S, LD (M : Ideal D) (C M) x) → x ∈ Ideal.span {g} := by
      intro x hx
      refine Ideal.mem_span_singleton.2 (dvd_of_forall_LD fun N hN hgN => ?_)
      have : N.IsPrime := hN.isPrime
      let M : S := ⟨N, hmemS N hN hgN⟩
      obtain ⟨h1, h2⟩ := hsplit M
      rw [h1, mul_comm]
      exact LD.mul_unit_left h2 ((hG M).1.trans (hx M))
    intro x hx
    rcases hx with rfl | hx
    · exact hdvd _ hCa
    · rw [Set.mem_singleton_iff.1 hx]; exact hdvd _ hCb
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine mem_of_forall_mem_satAt fun m hm hle => ?_
    have : m.IsPrime := hm.isPrime
    have ham : a ∈ m := hle (Ideal.subset_span (Set.mem_insert a _))
    let M : S := ⟨m, (hS m).2 ⟨hm, ham⟩⟩
    obtain ⟨h1, -⟩ := hsplit M
    obtain ⟨s, hs, k, hk⟩ := (hG M).2.1.mul_right (∏ N ∈ Finset.univ.erase M, G N)
    refine ⟨s, hs, ?_⟩
    rw [h1, hk]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
    rcases hC M with h | h
    · rw [h]; exact Set.mem_insert a _
    · rw [h]; exact Set.mem_insert_of_mem a rfl

end Main

end HLocalPBez

end DartLean
