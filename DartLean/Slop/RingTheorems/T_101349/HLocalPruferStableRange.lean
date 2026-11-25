module

public import DartLean.Slop.RingTheorems.T_100533.HLocalStableRange
public import DartLean.Slop.Distributive.ArithmeticalCriterion

@[expose] public section

universe u

namespace DartLean

/-! # An `h`-local Prüfer domain henselian at a nonzero prime has stable range 1

Let `D` be an `h`-local arithmetical domain (= Prüfer domain), `Q ≠ 0` a prime
at which Hensel's lemma holds in the two forms `HLocalSR.HenselCubic Q` and
`HLocalSR.HenselQuad Q`, and `𝔫₀ ⊇ Q` maximal.  Then `D` has stable range 1.

This generalizes `HLocalSR.stableRangeOne` (Bézout, Hensel at the maximal `J₀`) in two ways:
* *Bézout → arithmetical.*  Bézout was only used for the valuation arithmetic `LD.of_mul`; the
  elementwise arithmetical criterion gives local comparability `LD N x y ∨ LD N y x` at every
  prime, which suffices (`LD.of_mul'`).
* *Hensel at a prime `Q ⊆ 𝔫₀`.*  All CRT and inverse congruences stay at `𝔫₀`, and Hensel is
  applied at `Q`.  The key fact (`LD_of_notMem`): for `q ∈ Q`, `t ∉ Q`, `t ∣_{𝔫₀} q`; hence a
  congruence modulo `g(r)` in `D_Q`, with `g(r) ≡ 0 mod bq` at `𝔫₀`, gives one modulo `b` at `𝔫₀`
  (`LD_combine`).
-/

namespace HLocalPSR

open Polynomial HLocalSR

variable {D : Type u} [CommRing D]

section LD

/-- Local comparability at a prime, from the arithmetical criterion. -/
theorem LD_total (harith : ArithCriterion D) (N : Ideal D) [hN : N.IsPrime] (x y : D) :
    LD N x y ∨ LD N y x := by
  obtain ⟨s, t, u, v, h1, h2, h3⟩ := harith x y
  by_cases hs : s ∈ N
  · have ht : t ∉ N := fun ht => hN.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ N.add_mem hs ht))
    exact Or.inr ⟨t, ht, v, by rw [h3]; ring⟩
  · exact Or.inl ⟨s, hs, u, by rw [h2]; ring⟩

variable [IsDomain D] (harith : ArithCriterion D) {N : Ideal D} [hN : N.IsPrime] {b c x y : D}
include harith

/-- **Valuation arithmetic in an arithmetical domain**: `bc ∣_N xy` forces `b ∣_N x` or
`c ∣_N y`. -/
theorem LD.of_mul' (hb : b ≠ 0) (hc : c ≠ 0) (h : LD N (b * c) (x * y)) :
    LD N b x ∨ LD N c y := by
  rcases LD_total harith N b x with h1 | ⟨s, hs, k, hk⟩
  · exact Or.inl h1
  rcases LD_total harith N c y with h2 | ⟨s', hs', k', hk'⟩
  · exact Or.inr h2
  obtain ⟨s₀, hs₀, m, hm⟩ := h
  -- `s b = x k`, `s' c = y k'`, `s₀ x y = b c m`
  have hkey : b * c * (s₀ * s * s' - m * k * k') = 0 := by
    linear_combination s₀ * s' * c * hk + s₀ * x * k * hk' + k * k' * hm
  have hb' : b * c ≠ 0 := mul_ne_zero hb hc
  have heq : s₀ * s * s' = m * k * k' := sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hb')
  have hkN : k ∉ N := fun hkN => mul_notMem (mul_notMem hs₀ hs) hs'
    (heq ▸ N.mul_mem_right _ (N.mul_mem_left _ hkN))
  exact Or.inl ⟨k, hkN, s, by linear_combination -hk⟩

theorem LD.of_sq' {b : D} (hb : b ≠ 0) (h : LD N (b ^ 2) (x ^ 2)) : LD N b x := by
  rw [sq, sq] at h
  exact (LD.of_mul' harith hb hb h).elim id id

theorem LD.of_cube' {b : D} (hb : b ≠ 0) (h : LD N (b ^ 3) (x ^ 3)) : LD N b x := by
  rw [show b ^ 3 = b * b ^ 2 by ring, show x ^ 3 = x * x ^ 2 by ring] at h
  exact (LD.of_mul' harith hb (pow_ne_zero 2 hb) h).elim id (LD.of_sq' harith hb)

omit [IsDomain D] in
/-- **Key fact (K)**: for `Q ⊆ 𝔫₀`, `q ∈ Q` and `t ∉ Q`, `t` divides `q` locally at `𝔫₀`. -/
theorem LD_of_notMem {Q 𝔫₀ : Ideal D} [Q.IsPrime] [𝔫₀.IsPrime] (hQ𝔫 : Q ≤ 𝔫₀) {q t : D}
    (hq : q ∈ Q) (ht : t ∉ Q) : LD 𝔫₀ t q := by
  rcases LD_total harith 𝔫₀ t q with h | ⟨s, hs, k, hk⟩
  · exact h
  · exfalso
    have : s * t ∈ Q := hk ▸ Q.mul_mem_right k hq
    rcases Ideal.IsPrime.mem_or_mem ‹_› this with h | h
    · exact hs (hQ𝔫 h)
    · exact ht h

/-- Combining a congruence modulo `g` in `D_Q` with `bq ∣_{𝔫₀} g` (`q ∈ Q`). -/
theorem LD_combine {Q 𝔫₀ : Ideal D} [Q.IsPrime] [𝔫₀.IsPrime] (hQ𝔫 : Q ≤ 𝔫₀) {q g : D}
    (hq : q ∈ Q) (h1 : LD 𝔫₀ (b * q) g) (h2 : LD Q g x) : LD 𝔫₀ b x := by
  obtain ⟨t, ht, m, hm⟩ := h2
  obtain ⟨s, hs, n, hn⟩ := h1
  obtain ⟨s'', hs'', k, hk⟩ := LD_of_notMem harith hQ𝔫 hq ht
  have ht0 : t ≠ 0 := fun h => ht (h ▸ Q.zero_mem)
  have : t * (s'' * s * x - b * (n * m * k)) = 0 := by
    linear_combination s'' * s * hm + s'' * m * hn + b * n * m * hk
  refine ⟨s'' * s, mul_notMem hs'' hs, n * m * k, ?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht0)

end LD

section Main

variable [IsDomain D] (harith : ArithCriterion D) (hhl : IsHLocal D) {𝔫₀ Q : Ideal D}
  (h𝔫₀ : 𝔫₀.IsMaximal) [hQp : Q.IsPrime] (hQ𝔫 : Q ≤ 𝔫₀)
include harith hhl h𝔫₀ hQ𝔫

/-- **The `𝔫₀`-coordinate** (cubic step, Hensel at `Q`). -/
theorem exists_unit_at_place (hQ0 : Q ≠ ⊥) (H : HenselCubic Q) {b : D} (hb : b ≠ 0)
    (hbJ : b ∈ 𝔫₀) (S : Finset (Ideal D)) (hS : ∀ N ∈ S, N.IsMaximal) (hJS : 𝔫₀ ∉ S) {r : D}
    (hr : r ∉ 𝔫₀) :
    ∃ u : D, IsUnit u ∧ LD 𝔫₀ b (u - r) ∧ ∀ N ∈ S, LD N b (u - 1) := by
  classical
  have : 𝔫₀.IsPrime := h𝔫₀.isPrime
  obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  set c := b * q with hcdef
  have hc : c ≠ 0 := mul_ne_zero hb hq0
  have hcQ : c ∈ Q := Q.mul_mem_left b hqQ
  have hcJ : c ∈ 𝔫₀ := hQ𝔫 hcQ
  have hr2 : r ^ 2 ∉ 𝔫₀ := fun h => hr (this.mem_of_pow_mem 2 h)
  obtain ⟨α, hα⟩ : ∃ α : D, 2 * r ^ 3 + α * r ^ 2 + 1 ∉ 𝔫₀ := by
    by_cases h : 2 * r ^ 3 + 1 ∈ 𝔫₀
    · refine ⟨1, fun h' => hr2 ?_⟩
      rw [show r ^ 2 = (2 * r ^ 3 + 1 * r ^ 2 + 1) - (2 * r ^ 3 + 1) by ring]
      exact sub_mem h' h
    · exact ⟨0, by simpa using h⟩
  obtain ⟨ρ, hρ⟩ := exists_LD_inv hhl hc h𝔫₀ hr
  set A := 1 - r ^ 3 - α * r ^ 2 with hA
  have hT : ∀ N ∈ insert 𝔫₀ S, N.IsMaximal := by
    intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact h𝔫₀
    · exact hS N hN
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  obtain ⟨a₂, ha₂⟩ := exists_LD_crt hhl hc3 (insert 𝔫₀ S) hT
    (fun N => if N = 𝔫₀ then α else -3)
  obtain ⟨a₁, ha₁⟩ := exists_LD_crt hhl hc3 (insert 𝔫₀ S) hT
    (fun N => if N = 𝔫₀ then A * ρ else 3)
  have hc_dvd : c ∣ c ^ 3 := dvd_pow_self c (by norm_num)
  have h₂J : LD 𝔫₀ c (a₂ - α) := by
    simpa using (ha₂ 𝔫₀ (Finset.mem_insert_self _ _)).mono hc_dvd
  have h₁J : LD 𝔫₀ c (a₁ - A * ρ) := by
    simpa using (ha₁ 𝔫₀ (Finset.mem_insert_self _ _)).mono hc_dvd
  let g : D[X] := X ^ 3 + (C a₂ * X ^ 2 + C a₁ * X - 1)
  have hg : g.Monic := monic_X_pow_add (by compute_degree!)
  have hgeval : ∀ x, g.eval x = x ^ 3 + a₂ * x ^ 2 + a₁ * x - 1 := fun x => by simp [g]; ring
  have hgder : ∀ x, g.derivative.eval x = 3 * x ^ 2 + 2 * a₂ * x + a₁ := fun x => by
    simp [g]; ring
  have hgr : LD 𝔫₀ c (g.eval r) := by
    rw [hgeval, show r ^ 3 + a₂ * r ^ 2 + a₁ * r - 1 =
      r ^ 2 * (a₂ - α) + r * (a₁ - A * ρ) + A * (r * ρ - 1) by rw [hA]; ring]
    exact ((h₂J.mul_left _).add (h₁J.mul_left _)).add (hρ.mul_left _)
  have hgrQ : g.eval r ∈ Q := by
    obtain ⟨s, hs, k, hk⟩ := hgr
    have : s * g.eval r ∈ Q := hk ▸ Q.mul_mem_right k hcQ
    exact (hQp.mem_or_mem this).resolve_left fun h => hs (hQ𝔫 h)
  have hgr' : g.derivative.eval r ∉ Q := by
    intro hd
    have hd' := hQ𝔫 hd
    have h1 : LD 𝔫₀ c (r * g.derivative.eval r - (2 * r ^ 3 + α * r ^ 2 + 1)) := by
      rw [hgder, show r * (3 * r ^ 2 + 2 * a₂ * r + a₁) - (2 * r ^ 3 + α * r ^ 2 + 1) =
        2 * r ^ 2 * (a₂ - α) + r * (a₁ - A * ρ) + A * (r * ρ - 1) by rw [hA]; ring]
      exact ((h₂J.mul_left _).add (h₁J.mul_left _)).add (hρ.mul_left _)
    exact hα (by simpa using sub_mem (𝔫₀.mul_mem_left r hd') (h1.mem hcJ))
  obtain ⟨u, hu, hur⟩ := H g hg r hgrQ hgr'
  rw [hgeval] at hu
  refine ⟨u, IsUnit.of_mul_eq_one (u ^ 2 + a₂ * u + a₁) (by linear_combination hu),
    LD_combine harith hQ𝔫 hqQ hgr hur, fun N hN => ?_⟩
  have : N.IsPrime := (hS N hN).isPrime
  have hNJ : N ≠ 𝔫₀ := fun h => hJS (h ▸ hN)
  have h₂ : LD N (c ^ 3) (a₂ + 3) := by
    simpa [hNJ] using ha₂ N (Finset.mem_insert_of_mem hN)
  have h₁ : LD N (c ^ 3) (a₁ - 3) := by
    simpa [hNJ] using ha₁ N (Finset.mem_insert_of_mem hN)
  refine (LD.of_cube' harith hc ?_).mono (dvd_mul_right b q)
  rw [show (u - 1) ^ 3 = -(u ^ 2 * (a₂ + 3)) - u * (a₁ - 3) by linear_combination hu]
  exact (h₂.mul_left _).neg.sub (h₁.mul_left _)

/-- **An off-place coordinate** (quadratic step, Newton at `Q`). -/
theorem exists_unit_off_place (hQ0 : Q ≠ ⊥) (H : HenselQuad Q) {b : D} (hb : b ≠ 0)
    {M : Ideal D} (hM : M.IsMaximal) (hMJ : M ≠ 𝔫₀) (S : Finset (Ideal D))
    (hS : ∀ N ∈ S, N.IsMaximal) {r : D} (hr : r ∉ M) :
    ∃ w : D, IsUnit w ∧ LD M b (w - r) ∧ ∀ N ∈ S, N ≠ M → N ≠ 𝔫₀ → LD N b (w - 1) := by
  classical
  have : 𝔫₀.IsPrime := h𝔫₀.isPrime
  have : M.IsPrime := hM.isPrime
  obtain ⟨m, hmQ, hq0⟩ := exists_mem_mul_ne_zero hQ0
  set l := 1 + m with hl
  set q := m * (m + 2) with hq
  have hlQ : l ∉ Q := fun h => DartLean.UCPrufer.one_notMem Q (by
    have := sub_mem h hmQ; rwa [hl, add_sub_cancel_right] at this)
  have hlJ : l ∉ 𝔫₀ := fun h => DartLean.UCPrufer.one_notMem 𝔫₀ (by
    have := sub_mem h (hQ𝔫 hmQ); rwa [hl, add_sub_cancel_right] at this)
  have hqQ : q ∈ Q := Q.mul_mem_right _ hmQ
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  obtain ⟨μ, hμ⟩ := exists_LD_inv hhl hq3 h𝔫₀ hlJ
  obtain ⟨ρ, hρ⟩ := exists_LD_inv hhl (pow_ne_zero 2 hb) hM hr
  have hc : b ^ 2 * q ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hq3
  have hT : ∀ N ∈ insert 𝔫₀ (insert M S), N.IsMaximal := by
    intro N hN
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact h𝔫₀
    rcases Finset.mem_insert.1 hN with rfl | hN
    · exact hM
    · exact hS N hN
  obtain ⟨t, ht⟩ := exists_LD_crt hhl hc (insert 𝔫₀ (insert M S)) hT
    (fun N => if N = 𝔫₀ then l + μ else if N = M then r + ρ else 2)
  have htJ : LD 𝔫₀ (q ^ 3) (t - (l + μ)) := by
    simpa using (ht 𝔫₀ (Finset.mem_insert_self _ _)).mono (dvd_mul_left _ _)
  have hgl : LD 𝔫₀ (q ^ 3) (l ^ 2 - t * l + 1) := by
    rw [show l ^ 2 - t * l + 1 = -(l * (t - (l + μ))) - (l * μ - 1) by ring]
    exact (htJ.mul_left l).neg.sub hμ
  obtain ⟨s₁, hs₁, k, hk⟩ := hgl
  have hs₁Q : s₁ ∉ Q := fun h => hs₁ (hQ𝔫 h)
  have hd : (2 * l - t) * l = q + (l ^ 2 - t * l + 1) := by rw [hl, hq]; ring
  have hglQ : l ^ 2 - t * l + 1 ∈ Q := by
    have : s₁ * (l ^ 2 - t * l + 1) ∈ Q :=
      hk ▸ Q.mul_mem_right k (Q.pow_mem_of_mem hqQ 3 (by norm_num))
    exact (hQp.mem_or_mem this).resolve_left hs₁Q
  have hdQ : 2 * l - t ∈ Q := by
    have : (2 * l - t) * l ∈ Q := hd ▸ Q.add_mem hqQ hglQ
    exact (hQp.mem_or_mem this).resolve_right hlQ
  set σ := s₁ + q ^ 2 * k with hσ
  have hσQ : σ ∉ Q := fun h => hs₁Q (by
    have := sub_mem h (Q.mul_mem_right k (Q.pow_mem_of_mem hqQ 2 (by norm_num)))
    rwa [hσ, add_sub_cancel_right] at this)
  have hqσ : q * σ = s₁ * l * (2 * l - t) := by
    rw [hσ]; linear_combination (-s₁) * hd - hk
  obtain ⟨u, hu⟩ := H t l (σ ^ 3 * s₁) (s₁ ^ 3 * l ^ 3 * (2 * l - t) * k)
    (mul_notMem (fun h => hσQ (hQp.mem_of_pow_mem 3 h)) hs₁Q)
    (Q.mul_mem_right _ (Q.mul_mem_left _ hdQ)) (by
      calc σ ^ 3 * s₁ * (l ^ 2 - t * l + 1) = σ ^ 3 * (q ^ 3 * k) := by rw [mul_assoc, hk]
        _ = (q * σ) ^ 3 * k := by ring
        _ = _ := by rw [hqσ]; ring)
  have hu1 : u * (t - u) = 1 := by linear_combination -hu
  have hMJ' : ¬ M = 𝔫₀ := hMJ
  have htM : LD M (b ^ 2) (t - (r + ρ)) := by
    simpa [hMJ'] using (ht M (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).mono
      (dvd_mul_right _ _)
  have hprod : LD M (b * b) ((r - u) * (r - (t - u))) := by
    rw [show (r - u) * (r - (t - u)) = -(r * (t - (r + ρ))) - (r * ρ - 1) by
      linear_combination hu1, ← sq]
    exact (htM.mul_left r).neg.sub hρ
  have hroot : ∀ w, w ^ 2 - t * w + 1 = 0 → IsUnit w ∧
      ∀ N ∈ S, N ≠ M → N ≠ 𝔫₀ → LD N b (w - 1) := by
    intro w hw
    refine ⟨IsUnit.of_mul_eq_one (t - w) (by linear_combination -hw), fun N hN hNM hNJ => ?_⟩
    have : N.IsPrime := (hS N hN).isPrime
    have htN : LD N (b ^ 2) (t - 2) := by
      simpa [hNM, hNJ] using
        (ht N (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hN))).mono (dvd_mul_right _ _)
    refine LD.of_sq' harith hb ?_
    rw [show (w - 1) ^ 2 = (t - 2) * w by linear_combination hw]
    exact htN.mul_right w
  rcases LD.of_mul' harith hb hb hprod with h | h
  · obtain ⟨hu', hS'⟩ := hroot u hu
    exact ⟨u, hu', by simpa using h.neg, hS'⟩
  · obtain ⟨hu', hS'⟩ := hroot (t - u) (by linear_combination hu)
    exact ⟨t - u, hu', by simpa using h.neg, hS'⟩

/-- An `h`-local arithmetical domain henselian at a nonzero prime `Q` has
stable range 1. -/
theorem stableRangeOne (hQ0 : Q ≠ ⊥) (H₁ : HenselCubic Q) (H₂ : HenselQuad Q) (a b x : D)
    (hx : x * a + b = 1) : ∃ y : D, IsUnit (a + y * b) := by
  classical
  suffices h : ∃ u : D, IsUnit u ∧ b ∣ u - a by
    obtain ⟨u, hu, k, hk⟩ := h
    exact ⟨k, by rw [show a + k * b = u by linear_combination -hk]; exact hu⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact ⟨a, IsUnit.of_mul_eq_one x (by linear_combination hx), by simp⟩
  by_cases hbu : IsUnit b
  · exact ⟨1, isUnit_one, hbu.dvd⟩
  have hspan : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hspan' : Ideal.span {b} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  have hfin := hhl.1 _ hspan hspan'
  set S := hfin.toFinset with hSdef
  have hmemS : ∀ N, N ∈ S ↔ N.IsMaximal ∧ b ∈ N := fun N => by
    rw [hSdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.span_singleton_le_iff_mem]
  have hSmax : ∀ N ∈ S, N.IsMaximal := fun N hN => ((hmemS N).1 hN).1
  have haN : ∀ N ∈ S, a ∉ N := fun N hN ha => ((hSmax N hN).ne_top) ((Ideal.eq_top_iff_one _).2
    (hx ▸ N.add_mem (N.mul_mem_left x ha) ((hmemS N).1 hN).2))
  have hcoord : ∀ N ∈ S, ∃ u : D, IsUnit u ∧ LD N b (u - a) ∧
      ∀ N' ∈ S, N' ≠ N → LD N' b (u - 1) := by
    intro N hN
    have hNm := hSmax N hN
    have hSe : ∀ N' ∈ S.erase 𝔫₀, N'.IsMaximal :=
      fun N' h => hSmax N' (Finset.mem_of_mem_erase h)
    by_cases hNJ : N = 𝔫₀
    · subst hNJ
      obtain ⟨u, hu, h1, h2⟩ := exists_unit_at_place harith hhl hNm hQ𝔫 hQ0 H₁ hb0
        ((hmemS N).1 hN).2 (S.erase N) hSe (Finset.notMem_erase _ _) (haN N hN)
      exact ⟨u, hu, h1, fun N' hN' hne => h2 N' (Finset.mem_erase.2 ⟨hne, hN'⟩)⟩
    obtain ⟨w, hw, hwN, hwS⟩ := exists_unit_off_place harith hhl h𝔫₀ hQ𝔫 hQ0 H₂ hb0 hNm hNJ S
      hSmax (haN N hN)
    by_cases hJS : 𝔫₀ ∈ S
    · obtain ⟨w', hw'⟩ := hw.exists_right_inv
      have hw'J : w' ∉ 𝔫₀ := fun h => (h𝔫₀.ne_top) ((Ideal.eq_top_iff_one _).2
        (hw' ▸ 𝔫₀.mul_mem_left w h))
      obtain ⟨u₃, hu₃, h3J, h3S⟩ := exists_unit_at_place harith hhl h𝔫₀ hQ𝔫 hQ0 H₁ hb0
        ((hmemS 𝔫₀).1 hJS).2 (S.erase 𝔫₀) hSe (Finset.notMem_erase _ _) hw'J
      refine ⟨w * u₃, hw.mul hu₃, ?_, fun N' hN' hne => ?_⟩
      · have : N.IsPrime := hNm.isPrime
        rw [show w * u₃ - a = (w - a) * u₃ + a * (u₃ - 1) by ring]
        exact (hwN.mul_right _).add ((h3S N (Finset.mem_erase.2 ⟨hNJ, hN⟩)).mul_left _)
      · have : N'.IsPrime := (hSmax N' hN').isPrime
        by_cases hN'J : N' = 𝔫₀
        · subst hN'J
          rw [show w * u₃ - 1 = w * (u₃ - w') by linear_combination hw']
          exact h3J.mul_left w
        · rw [show w * u₃ - 1 = (w - 1) * u₃ + (u₃ - 1) by ring]
          exact ((hwS N' hN' hne hN'J).mul_right _).add
            (h3S N' (Finset.mem_erase.2 ⟨hN'J, hN'⟩))
    · exact ⟨w, hw, hwN, fun N' hN' hne => hwS N' hN' hne (fun h => hJS (h ▸ hN'))⟩
  have hprod : ∀ T ⊆ S, ∃ u : D, IsUnit u ∧
      ∀ N ∈ S, LD N b (u - if N ∈ T then a else 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, isUnit_one, fun N hN => ?_⟩
      have : N.IsPrime := (hSmax N hN).isPrime
      simpa using (LD.zero (N := N) b)
    | insert N₀ T hN₀ ih =>
      intro hTS
      obtain ⟨u, hu, hu'⟩ := ih ((Finset.subset_insert _ _).trans hTS)
      obtain ⟨v, hv, hv0, hv'⟩ := hcoord N₀ (hTS (Finset.mem_insert_self _ _))
      refine ⟨u * v, hu.mul hv, fun N hN => ?_⟩
      have : N.IsPrime := (hSmax N hN).isPrime
      by_cases hNN : N = N₀
      · subst hNN
        have h1 := hu' N hN
        simp only [hN₀, ite_false] at h1
        simp only [Finset.mem_insert_self, ite_true]
        rw [show u * v - a = (u - 1) * v + (v - a) by ring]
        exact (h1.mul_right _).add hv0
      · have h1 := hu' N hN
        have h2 := hv' N hN hNN
        rw [show (u * v - if N ∈ insert N₀ T then a else 1) =
          (u - if N ∈ T then a else 1) * v + (if N ∈ T then a else 1) * (v - 1) by
          simp only [Finset.mem_insert, hNN, false_or]; ring]
        exact (h1.mul_right _).add (h2.mul_left _)
  obtain ⟨u, hu, hu'⟩ := hprod S subset_rfl
  refine ⟨u, hu, dvd_of_forall_LD fun N hNm hbN => ?_⟩
  have hN : N ∈ S := (hmemS N).2 ⟨hNm, hbN⟩
  simpa [hN] using hu' N hN

end Main

end HLocalPSR

end DartLean
