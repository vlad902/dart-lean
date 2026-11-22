module

public import DartLean.Slop.Distributive.DistributivePIOre
public import DartLean.Slop.RingTheorems.T_100482
public import DartLean.Slop.RingTheorems.T_227


@[expose] public section

universe u

namespace DartLean

/-! # Semiprime left distributive PI rings are right distributive

Helpers for `T_101191`.  Everything is left-handed: from left distributivity we prove
right distributivity.  `N = (d²)!` where `d` is the degree of a multilinear identity with a
coefficient `1`.

* `exists_pow_normalizes_rev`: the mirror inclusion of `DistributivePIOre.exists_pow_normalizes`
  (`V x^k ⊆ x^k V` in a left chain subring of a division ring, for `x` satisfying a central
  relation).  Both come from `x^k = u⁻¹ c` with `u` a unit of `V` and `c` central.
* `mul_pow_eq_pow_mul`: in a left distributive PI domain `D`, `D y^N ⊆ y^N D` for every `y`
  (Tuganbaev, *Semidistributive Modules and Rings* (1998) 9.44 and its globalization in a
  domain): `q = y^{-N} r y^N` lies in the local ring `A_M` at every maximal left ideal `M`, and
  `⋂ A_M = D`.
* `exists_mul_right_comparable`: in a reduced left distributive PI ring `R`, at a maximal left
  ideal `M`, for all `a b` some `β ∉ M` has `b β ∈ a R` or some `α ∉ M` has `a α ∈ b R`
  (worked out in the domain `R ⧸ H_M`, then lifted).
* `P_104_right`: semiprime ∧ PI ∧ left distributive ⟹ right distributive.  The ring is reduced
  (`T_100188`, `T_224`) and right quasi-duo (`T_100482`, Kaplansky), so a right ideal that meets
  the complement of every maximal left ideal is the whole ring; Stephenson's criterion
  (`T_227.distributive_of_criterion`, in `Rᵐᵒᵖ`) finishes.
-/

namespace DistributivePIRight

open DistributivePIOre DistributiveNoetherianDuo PIRowen P51 CentralPoly
open OreLocalization nonZeroDivisors MulOpposite

/-! ### The mirror normalizing power in a left chain subring -/

section Chain

variable {Q : Type*} [DivisionRing Q] (V : Subring Q)
  (hV : ∀ X ∈ V, ∀ Y ∈ V, (∃ c ∈ V, Y = c * X) ∨ (∃ c ∈ V, X = c * Y))
include hV

/-- **Tuganbaev 9.43–9.44, the mirror inclusion.**  If `0 ≠ x ∈ V` satisfies `∑_{j ≤ t} aⱼ xʲ = 0`
with central `aⱼ ∈ V`, not all zero, then `V x^k ⊆ x^k V` for some `1 ≤ k ≤ t`. -/
theorem exists_pow_normalizes_rev {t : ℕ} (a : Fin (t + 1) → Q) (ha : ∀ j q, a j * q = q * a j)
    (haV : ∀ j, a j ∈ V) (hne : ∃ j, a j ≠ 0) {x : Q} (hxV : x ∈ V) (hx : x ≠ 0)
    (hsum : ∑ j, a j * x ^ (j : ℕ) = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ t ∧ ∀ v ∈ V, ∃ v' ∈ V, v * x ^ k = x ^ k * v' := by
  classical
  set d : Fin (t + 1) → Q := fun j => a j * x ^ (j : ℕ) with hd
  have hdV : ∀ j, d j ∈ V := fun j => V.mul_mem (haV j) (V.pow_mem hxV _)
  have hd0 : ∀ j, d j = 0 ↔ a j = 0 := fun j => by
    simp [hd, mul_eq_zero, pow_ne_zero _ hx]
  set T := Finset.univ.filter fun j => a j ≠ 0
  obtain ⟨j₁, hj₁⟩ := hne
  obtain ⟨i₀, hi₀T, htop⟩ := exists_top V hV d hdV (s := T) ⟨j₁, by simp [T, hj₁]⟩
  have hi₀ : d i₀ ≠ 0 := fun h => (Finset.mem_filter.mp hi₀T).2 ((hd0 i₀).mp h)
  set b : Fin (t + 1) → Q := fun i => d i * (d i₀)⁻¹ with hb
  have hbd : ∀ i, d i = b i * d i₀ := fun i => by
    rw [hb, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
  have hbV : ∀ i, b i ∈ V := by
    intro i
    by_cases hi : a i = 0
    · rw [hb]; simp only; rw [(hd0 i).mpr hi, zero_mul]; exact V.zero_mem
    · obtain ⟨c, hc, hic⟩ := htop i (by simp [T, hi])
      rw [hb]; simp only; rw [hic, mul_assoc, mul_inv_cancel₀ hi₀, mul_one]; exact hc
  have hb1 : b i₀ = 1 := mul_inv_cancel₀ hi₀
  have hbsum : ∑ i, b i = 0 := by
    rw [hb]; simp only; rw [← Finset.sum_mul]; rw [show ∑ i, d i = 0 from hsum, zero_mul]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, b i = -1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hb1] at hbsum
    exact eq_neg_of_add_eq_zero_right hbsum
  -- some `b j`, `j ≠ i₀`, is a unit of `V`
  obtain ⟨j, hj, hj0, hjV⟩ : ∃ j ∈ Finset.univ.erase i₀, b j ≠ 0 ∧ (b j)⁻¹ ∈ V := by
    by_contra hcon
    push Not at hcon
    have hP : (∑ i ∈ Finset.univ.erase i₀, b i) ∈ V ∧
        ((∑ i ∈ Finset.univ.erase i₀, b i) ≠ 0 → (∑ i ∈ Finset.univ.erase i₀, b i)⁻¹ ∉ V) :=
      Finset.sum_induction _ (fun q => q ∈ V ∧ (q ≠ 0 → q⁻¹ ∉ V))
        (fun p q hp hq => nonunit_add V hV hp hq) ⟨V.zero_mem, fun h => absurd rfl h⟩
        (fun i hi => ⟨hbV i, hcon i hi⟩)
    rw [hrest] at hP
    exact hP.2 (neg_ne_zero.mpr one_ne_zero) (by rw [inv_neg, inv_one]; exact V.neg_mem V.one_mem)
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  -- the normalizing power from an associate pair `a_lo x^lo = u a_hi x^hi`, `lo < hi`
  have pair : ∀ lo hi : Fin (t + 1), lo < hi → ∀ u : Q, u ∈ V → u⁻¹ ∈ V → u ≠ 0 →
      a hi ≠ 0 → d lo = u * d hi →
      ∃ k, 1 ≤ k ∧ k ≤ t ∧ ∀ v ∈ V, ∃ v' ∈ V, v * x ^ k = x ^ k * v' := by
    intro lo hi hlt u hu hu' hu0 hhi hrel
    refine ⟨(hi : ℕ) - lo, by omega, by omega, fun v hv => ⟨u * v * u⁻¹,
      V.mul_mem (V.mul_mem hu hv) hu', ?_⟩⟩
    set k := (hi : ℕ) - lo
    have hx' : x ^ (lo : ℕ) ≠ 0 := pow_ne_zero _ hx
    -- `a_lo = u a_hi x^k`
    have hlo : a lo = u * a hi * x ^ k := by
      have : a lo * x ^ (lo : ℕ) = u * a hi * x ^ k * x ^ (lo : ℕ) := by
        have e : (hi : ℕ) = k + lo := by omega
        rw [show a lo * x ^ (lo : ℕ) = d lo from rfl, hrel, hd]
        simp only
        rw [e, pow_add]; noncomm_ring
      exact mul_right_cancel₀ hx' this
    have huah : u * a hi ≠ 0 := mul_ne_zero hu0 hhi
    apply mul_left_cancel₀ huah
    have e1 : u * a hi * (v * x ^ k) = u * v * u⁻¹ * a lo := by
      rw [hlo]
      calc u * a hi * (v * x ^ k) = u * (a hi * v) * x ^ k := by noncomm_ring
        _ = u * (v * a hi) * x ^ k := by rw [ha hi v]
        _ = u * v * (u⁻¹ * u) * a hi * x ^ k := by rw [inv_mul_cancel₀ hu0]; noncomm_ring
        _ = u * v * u⁻¹ * (u * a hi * x ^ k) := by noncomm_ring
    have e2 : u * a hi * (x ^ k * (u * v * u⁻¹)) = u * v * u⁻¹ * a lo := by
      rw [← mul_assoc, ← hlo, ha lo]
    rw [e1, e2]
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · exact pair j i₀ hlt (b j) (hbV j) hjV hj0 (fun h => hi₀ ((hd0 i₀).mpr h)) (hbd j)
  · refine pair i₀ j hlt (b j)⁻¹ hjV (by rw [inv_inv]; exact hbV j) (inv_ne_zero hj0) ?_ ?_
    · intro h
      exact hj0 (by rw [hb]; simp only; rw [(hd0 j).mpr h, zero_mul])
    · rw [hbd j, ← mul_assoc, inv_mul_cancel₀ hj0, one_mul]

omit hV in
/-- Mirror normalizing powers are closed under multiples of the exponent. -/
theorem pow_mul_normalizes_rev {x : Q} {k : ℕ} (hk : ∀ v ∈ V, ∃ v' ∈ V, v * x ^ k = x ^ k * v')
    (m : ℕ) : ∀ v ∈ V, ∃ v' ∈ V, v * x ^ (k * m) = x ^ (k * m) * v' := by
  induction m with
  | zero => exact fun v hv => ⟨v, hv, by simp⟩
  | succ m ih =>
    intro v hv
    obtain ⟨v₁, hv₁, h₁⟩ := ih v hv
    obtain ⟨v₂, hv₂, h₂⟩ := hk v₁ hv₁
    refine ⟨v₂, hv₂, ?_⟩
    rw [Nat.mul_succ, pow_add, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]

end Chain

/-! ### Left distributive PI domains -/

section Domain

variable {D : Type u} [Ring D] [IsDomain D] [OreSet D⁰]

/-- **`D y^N ⊆ y^N D` in a left distributive PI domain**, `N = (d²)!`. -/
theorem mul_pow_eq_pow_mul (hd : P_104.left D) (hpi : P_51 D) {d : ℕ} {f : FreeIntAlgebra d}
    (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1) (hid : ∀ r : Fin d → D, evalPI r f = 0)
    (y r : D) : ∃ r' : D, r * y ^ (d ^ 2).factorial = y ^ (d ^ 2).factorial * r' := by
  classical
  set N := (d ^ 2).factorial with hNdef
  have hN0 : N ≠ 0 := Nat.factorial_ne_zero _
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, zero_pow hN0, mul_zero, zero_mul]⟩
  have hY : (ι y : Qt D) ^ N ≠ 0 := pow_ne_zero _ (ι_ne_zero hy)
  set q : Qt D := ((ι y) ^ N)⁻¹ * ι r * (ι y) ^ N with hq
  -- `q` lies in every local ring `A_M`
  have hloc : ∀ M : Ideal D, M.IsMaximal → ∃ s x : D, s ∉ M ∧ ι s * q = ι x := by
    intro M hM
    have hG : Good M := good_of_distrib hd hM
    have hVc := fun X (hX : X ∈ loc hG) Y (hY : Y ∈ loc hG) => loc_comparable hd hG hX hY
    obtain ⟨t, ht, z, hzc, ⟨j₀, hj₀⟩, hzs⟩ := exists_central_relation hpi hf h1 hid y
    obtain ⟨k, hk1, hkt, hk⟩ := exists_pow_normalizes_rev (loc hG) hVc (fun j => ι (z j))
      (fun j q => ι_central (hzc j) q) (fun j => ι_mem_loc hG _) ⟨j₀, ι_ne_zero hj₀⟩
      (ι_mem_loc hG y) (ι_ne_zero hy)
      (by rw [← map_zero (ι : D →+* Qt D), ← hzs, map_sum]; simp [map_mul, map_pow])
    obtain ⟨m, hm⟩ : k ∣ N := Nat.dvd_factorial hk1 (ht.trans' hkt)
    obtain ⟨v', hv', hNv⟩ := pow_mul_normalizes_rev (loc hG) hk m (ι r) (ι_mem_loc hG _)
    rw [← hm] at hNv
    have hqv : q = v' := by
      rw [hq, mul_assoc, hNv, ← mul_assoc, inv_mul_cancel₀ hY, one_mul]
    exact hqv ▸ hv'
  -- `⋂ A_M = D`
  let L : Ideal D :=
    { carrier := {s | ∃ x : D, ι s * q = ι x}
      add_mem' := by
        rintro s s' ⟨x, hx⟩ ⟨x', hx'⟩
        exact ⟨x + x', by rw [map_add, add_mul, hx, hx', map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c s ⟨x, hx⟩
        exact ⟨c * x, by rw [smul_eq_mul, map_mul, mul_assoc, hx, map_mul]⟩ }
  have hL : L = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hne
    obtain ⟨s, x, hs, hsx⟩ := hloc M hM
    exact hs (hLM ⟨x, hsx⟩)
  obtain ⟨x, hx⟩ : (1 : D) ∈ L := hL ▸ Submodule.mem_top
  rw [map_one, one_mul] at hx
  refine ⟨x, ι_injective ?_⟩
  rw [map_mul, map_mul, map_pow, ← hx, hq, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hY, one_mul]

/-- The division-ring identity behind the local comparison: if `G A⁻¹ B = W` and
`W G^(n+1) = G^(n+1) W'`, then `B G^(n+1) = A G^n W'`. -/
theorem key {Q : Type*} [DivisionRing Q] {A B G W W' : Q} (hA : A ≠ 0) (hG : G ≠ 0) {n : ℕ}
    (h : G * A⁻¹ * B = W) (h3 : W * G ^ (n + 1) = G ^ (n + 1) * W') :
    B * G ^ (n + 1) = A * (G ^ n * W') := by
  have hB : B = A * G⁻¹ * W := by
    rw [← h, mul_assoc A, ← mul_assoc G⁻¹, ← mul_assoc G⁻¹, inv_mul_cancel₀ hG, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  rw [hB, mul_assoc, mul_assoc, h3, ← mul_assoc G⁻¹, pow_succ', ← mul_assoc G⁻¹,
    inv_mul_cancel₀ hG, one_mul]

/-- **Right comparability at a `Good` left ideal**, in a domain with `D y^(n+1) ⊆ y^(n+1) D`:
for all `a b`, some `β ∉ M` has `b β ∈ a D`, or some `α ∉ M` has `a α ∈ b D`. -/
theorem dom_comparable (hd : P_104.left D) {n : ℕ}
    (hnorm : ∀ y r : D, ∃ r' : D, r * y ^ (n + 1) = y ^ (n + 1) * r') {M : Ideal D} (hG : Good M)
    (a b : D) :
    (∃ β ∉ M, ∃ z, b * β = a * z) ∨ (∃ α ∉ M, ∃ z, a * α = b * z) := by
  have hpowM : ∀ g : D, g ∉ M → ∀ m : ℕ, g ^ (m + 1) ∉ M := fun g hg m => by
    induction m with
    | zero => rwa [pow_one]
    | succ m ih => rw [pow_succ]; exact hG.mul ih hg
  by_cases ha : a = 0
  · exact Or.inr ⟨1, hG.one, 0, by simp [ha]⟩
  by_cases hb : b = 0
  · exact Or.inl ⟨1, hG.one, 0, by simp [hb]⟩
  have hA : (ι a : Qt D) ≠ 0 := ι_ne_zero ha
  have hB : (ι b : Qt D) ≠ 0 := ι_ne_zero hb
  obtain ⟨b', hb'⟩ := hnorm a b
  -- `A^n B' = A⁻¹ B A^(n+1)`
  have e1 : (ι a : Qt D) ^ n * ι b' = (ι a)⁻¹ * ι b * (ι a) ^ (n + 1) := by
    have := congrArg ι hb'
    simp only [map_mul, map_pow] at this
    rw [mul_assoc, this, pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  have hAN : (ι a : Qt D) ^ (n + 1) ≠ 0 := pow_ne_zero _ hA
  obtain ⟨σ, c, e, hσ, h1σ⟩ := DistributiveHelpers.exists_stephenson hd (a ^ (n + 1)) (a ^ n * b')
  by_cases hσM : σ ∈ M
  · -- `β = (1 - σ)^(n+1)`
    have hg : 1 - σ ∉ M := fun h => hG.one (by simpa using M.add_mem h hσM)
    have hg0 : (1 - σ : D) ≠ 0 := fun h => hg (h ▸ M.zero_mem)
    obtain ⟨w, hw⟩ := hnorm (1 - σ) e
    refine Or.inl ⟨(1 - σ) ^ (n + 1), hpowM _ hg n, (1 - σ) ^ n * w, ι_injective ?_⟩
    have h := congrArg ι h1σ
    simp only [map_mul, map_pow] at h
    rw [e1, ← mul_assoc, ← mul_assoc] at h
    have h' : ι (1 - σ) * (ι a)⁻¹ * ι b = ι e := mul_right_cancel₀ hAN h
    have hw' := congrArg ι hw
    simp only [map_mul, map_pow] at hw' ⊢
    exact key hA (ι_ne_zero hg0) h' hw'
  · -- `α = σ^(n+1)`
    have hσ0 : σ ≠ 0 := fun h => hσM (h ▸ M.zero_mem)
    obtain ⟨w, hw⟩ := hnorm σ c
    refine Or.inr ⟨σ ^ (n + 1), hpowM _ hσM n, σ ^ n * w, ι_injective ?_⟩
    have h := congrArg ι hσ
    simp only [map_mul, map_pow] at h
    rw [e1, ← mul_assoc, ← mul_assoc] at h
    -- `σ = c A⁻¹ B`, so `σ B⁻¹ A = c`
    have h' : ι σ = ι c * (ι a)⁻¹ * ι b := mul_right_cancel₀ hAN h
    have h'' : ι σ * (ι b)⁻¹ * ι a = ι c := by
      rw [h', mul_assoc (ι c * (ι a)⁻¹), mul_inv_cancel₀ hB, mul_one, mul_assoc,
        inv_mul_cancel₀ hA, mul_one]
    have hw' := congrArg ι hw
    simp only [map_mul, map_pow] at hw' ⊢
    exact key hB (ι_ne_zero hσ0) h'' hw'

end Domain

/-! ### Reduced left distributive PI rings -/

section Ring

variable {R : Type u} [Ring R]

/-- **Right comparability at a maximal left ideal** of a reduced left distributive PI ring. -/
theorem exists_mul_right_comparable [IsReduced R] (hd : P_104.left R) (hpi : P_51 R) {d : ℕ}
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (h1 : f.coeff (stdWord d) = 1)
    (hid : ∀ r : Fin d → R, evalPI r f = 0) {M : Ideal R} (hM : M.IsMaximal) (a b : R) :
    (∃ β ∉ M, ∃ z, b * β = a * z) ∨ (∃ α ∉ M, ∃ z, a * α = b * z) := by
  classical
  have hG : Good M := good_of_distrib hd hM
  set I := H hG with hI
  set π : R →+* R ⧸ I := Ideal.Quotient.mk I with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsDomain (R ⧸ I) := isDomain_quot hd hG
  have hdD : P_104.left (R ⧸ I) := distrib_quot hd I
  have : OreSet (R ⧸ I)⁰ := (nonempty_oreSet_of_distrib hdD).some
  set M' : Ideal (R ⧸ I) := M.map π with hM'
  have hmem : ∀ y : R, π y ∈ M' ↔ y ∈ M := by
    intro y
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
    obtain ⟨x, hxM, hxy⟩ := (Ideal.mem_map_iff_of_surjective π hπs).mp h
    have hxyI : x - y ∈ I := by
      rw [← Ideal.Quotient.eq]; exact hxy
    have := M.sub_mem hxM (H_le hG hxyI)
    rwa [sub_sub_cancel] at this
  have hG' : Good M' := by
    refine ⟨fun h => hG.one ((hmem 1).mp (by rw [map_one]; exact h)), fun {x y} hx hy => ?_,
      fun p q hq => ?_⟩
    · obtain ⟨x, rfl⟩ := hπs x
      obtain ⟨y, rfl⟩ := hπs y
      rw [← map_mul, hmem]
      exact hG.mul (fun h => hx ((hmem x).mpr h)) (fun h => hy ((hmem y).mpr h))
    · obtain ⟨p, rfl⟩ := hπs p
      obtain ⟨q, rfl⟩ := hπs q
      obtain ⟨u, v, hu, huv⟩ := hG.ore p q (fun h => hq ((hmem q).mpr h))
      exact ⟨π u, π v, fun h => hu ((hmem u).mp h), by rw [← map_mul, ← map_mul, huv]⟩
  have h51D : P_51 (R ⧸ I) := P51.P_51_of_surjective π hπs hpi
  have hidD : ∀ r : Fin d → R ⧸ I, evalPI r f = 0 := fun r => by
    obtain ⟨r', hr'⟩ : ∃ r' : Fin d → R, (fun i => π (r' i)) = r :=
      ⟨fun i => (hπs (r i)).choose, funext fun i => (hπs (r i)).choose_spec⟩
    rw [← hr', ← evalPI_map, hid, map_zero]
  obtain ⟨n, hn⟩ : ∃ n, (d ^ 2).factorial = n + 1 :=
    ⟨(d ^ 2).factorial - 1, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
  have hnorm : ∀ y r : R ⧸ I, ∃ r', r * y ^ (n + 1) = y ^ (n + 1) * r' := fun y r => by
    rw [← hn]; exact mul_pow_eq_pow_mul hdD h51D hf h1 hidD y r
  -- lift a relation `π (x * g) = π (x' * z)` with `π g ∉ M'`
  have lift : ∀ x x' g z : R, π g ∉ M' → π x * π g = π x' * π z →
      ∃ g' ∉ M, ∃ z', x * g' = x' * z' := by
    intro x x' g z hg hxz
    have : x * g - x' * z ∈ H hG := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (x * g - x' * z) = 0
      rw [map_sub, map_mul, map_mul, hxz, sub_self]
    obtain ⟨t, ht, ht0⟩ := (mem_H hG).mp this
    have h0 : (x * g - x' * z) * t = 0 := ReducedAnn.mul_eq_zero_symm ht0
    refine ⟨g * t, hG.mul (fun h => hg ((hmem g).mpr h)) ht, z * t, ?_⟩
    rw [sub_mul, sub_eq_zero] at h0
    rw [← mul_assoc, h0, mul_assoc]
  rcases dom_comparable hdD hnorm hG' (π a) (π b) with ⟨β, hβ, z, hz⟩ | ⟨α, hα, z, hz⟩
  · obtain ⟨β, rfl⟩ := hπs β
    obtain ⟨z, rfl⟩ := hπs z
    exact Or.inl (lift b a β z hβ hz)
  · obtain ⟨α, rfl⟩ := hπs α
    obtain ⟨z, rfl⟩ := hπs z
    exact Or.inr (lift a b α z hα hz)

/-- **Semiprime ∧ PI ∧ left distributive ⟹ right distributive.** -/
theorem P_104_right (h11 : P_11 R) (hpi : P_51 R) (hd : P_104.left R) : P_104.right R := by
  have h10 : P_10 R := (T_224.mp ⟨hd, (T_100188_both h11 hpi).1⟩).2
  have : IsReduced R := h10
  have h96 : P_96.right R :=
    (T_100482 ⟨hpi, Or.inl (DistributiveQuasiDuo.P_96_left_of_P_104_left hd)⟩).2
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear hpi
  refine T_227.distributive_of_criterion (R := Rᵐᵒᵖ) fun x y => ?_
  let A : Ideal Rᵐᵒᵖ :=
    Submodule.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ x) (Ideal.span {y})
  let B : Ideal Rᵐᵒᵖ :=
    Submodule.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ y) (Ideal.span {x})
  have hAB : A ⊔ B = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    -- `P` is two-sided, so its preimage is a proper left ideal of `R`
    let M₀ : Ideal R :=
      { carrier := {z | op z ∈ P}
        add_mem' := fun {a b} ha hb => by simpa using P.add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c z hz => by
          change op (c * z) ∈ P
          rw [op_mul]
          exact h96 P hP _ hz (op c) }
    have hM₀ : M₀ ≠ ⊤ := fun h => by
      have : (1 : R) ∈ M₀ := h ▸ Submodule.mem_top
      exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by simpa [M₀] using this))
    obtain ⟨M, hM, hM₀M⟩ := Ideal.exists_le_maximal M₀ hM₀
    have hout : ∀ w : R, op w ∈ A ⊔ B → w ∉ M → False := fun w hw hwM =>
      hwM (hM₀M (hle hw))
    rcases exists_mul_right_comparable hd hpi hf h1 hid hM (unop x) (unop y) with
      ⟨β, hβ, z, hz⟩ | ⟨α, hα, z, hz⟩
    · refine hout β (Submodule.mem_sup_right ?_) hβ
      change op β • y ∈ Ideal.span {x}
      rw [smul_eq_mul, Ideal.mem_span_singleton']
      exact ⟨op z, by
        apply unop_injective; simp [hz]⟩
    · refine hout α (Submodule.mem_sup_left ?_) hα
      change op α • x ∈ Ideal.span {y}
      rw [smul_eq_mul, Ideal.mem_span_singleton']
      exact ⟨op z, by
        apply unop_injective; simp [hz]⟩
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : (1 : Rᵐᵒᵖ) ∈ A ⊔ B)
  refine ⟨s, ?_, ?_⟩
  · rw [show (1 : Rᵐᵒᵖ) - s = t by rw [← hst]; abel]
    simpa [B] using ht
  · simpa [A] using hs

end Ring

end DistributivePIRight

end DartLean
