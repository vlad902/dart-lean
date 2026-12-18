module

public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Distributive.DistribSI
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

universe u

namespace DartLean

/-! # Nil right ideals of a left self-injective ring

* `subset_of_injective`: in a left self-injective ring, every nil right ideal is contained in every
  prime ideal.
* `coset_compact_of_injective`: nested principal right cosets have a common point.

**Proof.**  Let `R` be left self-injective, `P` a prime ideal and `N` a nil right ideal
(closed under addition and right multiplication).  Suppose `x ∈ N` has nonzero image in
`A = R ⧸ P`.

* *Completeness.*  A nested sequence of cosets `Yₙ + BₙR` with `Bₙ₊₁ ∈ BₙR` has a common point.
  Extending compatible right multipliers on the ascending union of the left annihilators
  `ℓ(Bₙ)` by left self-injectivity and using the principal double annihilator identity
  `r(ℓ(b)) = bR` gives `X - Yₙ ∈ BₙR` for all `n` (`coset_compact_of_injective`).
* *Increasing the last nonzero power.*  In the prime quotient, if `y` has last nonzero power
  `b = yⁿ` (`n ≥ 1`), choose `t` with `w = btb ≠ 0`, then `d` with `dw = 0` and `db ≠ 0`
  (using nilpotence of right multiplication by `tb` on `Ab`), then `r` with `wrdb ≠ 0`.
  Setting `z = wrd` gives `yz = 0`, `z² = 0`, `zb ≠ 0`, so `(y+z)ᵏ = yᵏ + zyᵏ⁻¹` and
  `(y+z)ⁿ⁺¹ = zb ≠ 0`.  Lifting this repeatedly gives the nested cosets in `R`.
* *Contradiction.*  Completeness yields `X ∈ ⋂ₙ (Yₙ + BₙR) ⊆ N`.  Its image `x` is nilpotent,
  but for unbounded `n = nᵢ`, writing `x = yᵢ + bᵢh` gives `xⁿ = bᵢ(1 + hxⁿ⁻¹) ≠ 0` because
  `xⁿ⁻¹h` lies in the nil right ideal, so `hxⁿ⁻¹` is nilpotent and `1 + hxⁿ⁻¹` is a unit.

No published source is known; this is this project's own proof.
-/

namespace SelfInjectiveNil

private theorem mul_add_mul_pow {A : Type u} [Ring A] {y b h : A} (hyb : y * b = 0) :
    ∀ m : ℕ, y * (y + b * h) ^ m = y ^ (m + 1) := by
  have hyb_pow : ∀ j : ℕ, y ^ (j + 1) * b = 0 := by
    intro j
    rw [pow_succ, mul_assoc, hyb, mul_zero]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    calc y * (y + b * h) ^ (m + 1)
        = y * ((y + b * h) ^ m * (y + b * h)) := by rw [pow_succ]
      _ = (y * (y + b * h) ^ m) * (y + b * h) := by rw [mul_assoc]
      _ = y ^ (m + 1) * (y + b * h) := by rw [ih]
      _ = y ^ (m + 2) + y ^ (m + 1) * (b * h) := by rw [mul_add, ← pow_succ]
      _ = y ^ (m + 2) := by
        have hzero : y ^ (m + 1) * (b * h) = 0 := by
          rw [← mul_assoc, hyb_pow m, zero_mul]
        rw [hzero, add_zero]

private theorem add_pow_eq_of_mul_eq_zero {A : Type u} [Ring A] {y z : A}
    (hyz : y * z = 0) (hz2 : z * z = 0) :
    ∀ {k : ℕ}, 1 ≤ k → (y + z) ^ k = y ^ k + z * y ^ (k - 1) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have hyz_pow : ∀ j : ℕ, y ^ (j + 1) * z = 0 := by
      intro j
      rw [pow_succ, mul_assoc, hyz, mul_zero]
    have hzyz : z * y ^ m * z = 0 := by
      cases m with
      | zero => simpa using hz2
      | succ j =>
        rw [mul_assoc, hyz_pow j, mul_zero]
    have hy_step : (y + z) ^ (m + 1) = y ^ (m + 1) + z * y ^ m := ih (by omega)
    calc (y + z) ^ (m + 1 + 1)
        = (y + z) ^ (m + 1) * (y + z) := by rw [pow_succ]
      _ = (y ^ (m + 1) + z * y ^ m) * (y + z) := by rw [hy_step]
      _ = y ^ (m + 1) * y + y ^ (m + 1) * z + z * y ^ m * y + z * y ^ m * z := by
          noncomm_ring
      _ = y ^ (m + 2) + z * y ^ (m + 1) := by
          rw [hyz_pow m, hzyz, add_zero, add_zero]
          have h1 : y ^ (m + 1) * y = y ^ (m + 2) := by rw [← pow_succ]
          have h2 : z * y ^ m * y = z * y ^ (m + 1) := by
            rw [mul_assoc, ← pow_succ]
          rw [h1, h2]

/-- **Completeness of nested principal right cosets in a left self-injective ring.**
If `Yₙ₊₁ - Yₙ ∈ BₙR` and `Bₙ₊₁ ∈ BₙR`, then the decreasing cosets `Yₙ + BₙR` have a
common intersection point. -/
theorem coset_compact_of_injective {R : Type u} [Ring R]
    (hinj : Module.Injective R R) (Y B : ℕ → R)
    (hstep : ∀ i, ∃ r : R, Y (i + 1) - Y i = B i * r)
    (hdir : ∀ i, ∃ r : R, B (i + 1) = B i * r) :
    ∃ X : R, ∀ i, ∃ r : R, X - Y i = B i * r := by
  classical
  have hdir_le : ∀ {n m : ℕ}, n ≤ m → ∃ r : R, B m = B n * r := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨1, by simp⟩
    | succ k hnk ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨s, hs⟩ := hdir k
      exact ⟨r * s, by rw [hs, hr, mul_assoc]⟩
  have hstep_le : ∀ {n m : ℕ}, n ≤ m → ∃ r : R, Y m - Y n = B n * r := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨0, by simp⟩
    | succ k hnk ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨s, hs⟩ := hstep k
      obtain ⟨t, ht⟩ := hdir_le hnk
      refine ⟨t * s + r, ?_⟩
      rw [show Y (k + 1) - Y n = (Y (k + 1) - Y k) + (Y k - Y n) by abel]
      rw [hs, hr, ht, mul_add, mul_assoc]
  let κ := Σ i : ℕ, {m : R // m * B i = 0}
  let v : κ → R := fun p => p.2.val
  let w : κ → R := fun p => p.2.val * Y p.1
  obtain ⟨c, hc⟩ := DartLean.DistribSI.baer_mul hinj v w (by
    intro t ht
    let k : ℕ := t.support.sup (fun p : κ => p.1)
    have hk_le : ∀ p ∈ t.support, p.1 ≤ k := fun p hp =>
      Finset.le_sup (f := fun p : κ => p.1) hp
    have hterm : ∀ p ∈ t.support, t p * w p = (t p * v p) * Y k := by
      intro p hp
      obtain ⟨r, hr⟩ := hstep_le (hk_le p hp)
      have hwy : p.2.val * Y p.1 = p.2.val * Y k := by
        have h := congrArg (fun x : R => p.2.val * x) hr
        simp only [mul_sub, ← mul_assoc, p.2.property, zero_mul] at h
        exact (sub_eq_zero.mp h).symm
      simp only [w, v]
      rw [hwy, mul_assoc]
    calc
      ∑ p ∈ t.support, t p * w p
          = ∑ p ∈ t.support, (t p * v p) * Y k := Finset.sum_congr rfl hterm
      _ = (∑ p ∈ t.support, t p * v p) * Y k := by rw [Finset.sum_mul]
      _ = 0 := by rw [ht, zero_mul])
  refine ⟨c, fun i => ?_⟩
  obtain ⟨d, hd⟩ := DartLean.exists_eq_mul_of_leftAnn_le hinj (a := B i) (b := c - Y i)
    (fun m hm => by
      have h := hc ⟨i, ⟨m, hm⟩⟩
      simp only [v, w] at h
      rw [mul_sub, h, sub_self])
  exact ⟨d, hd⟩

private structure Stage {R A : Type u} [Ring R] [Ring A] (π : R →+* A) (N : Set R) where
  Y : R
  B : R
  n : ℕ
  hY : Y ∈ N
  hB : B ∈ N
  hn : 1 ≤ n
  hval : π B = (π Y) ^ n
  hBnz : π B ≠ 0
  hnext : (π Y) ^ (n + 1) = 0

private def IsNext {R A : Type u} [Ring R] [Ring A] {π : R →+* A} {N : Set R}
    (s t : Stage π N) : Prop :=
  (∃ r : R, t.Y - s.Y = s.B * r) ∧ (∃ r : R, t.B = s.B * r) ∧ t.n = s.n + 1

/-- **In a left self-injective ring, every nil right ideal `N` lies in every prime ideal.** -/
theorem subset_of_injective {R : Type u} [Ring R]
    (hinj : Module.Injective R R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {N : Set R} (hnil : ∀ x ∈ N, IsNilpotent x)
    (hNadd : ∀ x ∈ N, ∀ y ∈ N, x + y ∈ N)
    (hNright : ∀ x ∈ N, ∀ r : R, x * r ∈ N) :
    ∀ x ∈ N, x ∈ P := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀N, hx₀P⟩ := hcon
  let A := R ⧸ P.asIdeal
  let π : R →+* A := Ideal.Quotient.mk P.asIdeal
  have hπsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ0 : ∀ x : R, π x = 0 ↔ x ∈ P := by
    intro x
    change Ideal.Quotient.mk (P.asIdeal) x = 0 ↔ x ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have hAne : P.asIdeal ≠ ⊤ := (asIdeal_ne_top_iff P).mpr hP.1
  let _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hAne
  have primeA : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ r : A, a * r * b ≠ 0 := by
    intro a b ha hb
    obtain ⟨x, rfl⟩ := hπsurj a
    obtain ⟨y, rfl⟩ := hπsurj b
    have hxP : x ∉ P := fun h => ha ((hπ0 x).mpr h)
    have hyP : y ∉ P := fun h => hb ((hπ0 y).mpr h)
    by_contra hno
    push Not at hno
    rcases hP.2 x y (fun r => by
      have hr : π x * π r * π y = 0 := hno (π r)
      exact (hπ0 (x * r * y)).mp (by simpa [map_mul] using hr)) with h | h
    · exact hxP h
    · exact hyP h
  have pow_succ_mem : ∀ {a : R}, a ∈ N → ∀ j : ℕ, a ^ (j + 1) ∈ N := by
    intro a ha j
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [show a ^ (j + 1 + 1) = a ^ (j + 1) * a by rw [pow_succ]]
      exact hNright _ ih a
  -- Initial stage from the nonzero image of `x₀`.
  let y0 : A := π x₀
  have hy0nz : y0 ≠ 0 := fun h => hx₀P ((hπ0 x₀).mp h)
  obtain ⟨K, hK⟩ := hnil x₀ hx₀N
  have hex0 : ∃ k, y0 ^ k = 0 :=
    ⟨K, by simpa [y0, map_pow] using congrArg π hK⟩
  let k0 := Nat.find hex0
  have hk0spec : y0 ^ k0 = 0 := Nat.find_spec hex0
  have hk0ne0 : k0 ≠ 0 := by
    intro h
    have h1 : (1 : A) = 0 := by
      rw [h, pow_zero] at hk0spec
      exact hk0spec
    exact one_ne_zero h1
  have hk0ne1 : k0 ≠ 1 := by
    intro h
    have h1 : y0 = 0 := by simpa [h] using hk0spec
    exact hy0nz h1
  have hk0gt1 : 1 < k0 := by omega
  let n0 := k0 - 1
  have hn0 : 1 ≤ n0 := by omega
  have hn0_eq : n0 + 1 = k0 := by omega
  have hy0_last : y0 ^ n0 ≠ 0 := by
    have := Nat.find_min hex0 (show n0 < k0 by omega)
    simpa [n0] using this
  have hy0_next : y0 ^ (n0 + 1) = 0 := by
    rw [hn0_eq]; exact hk0spec
  have hB0mem : x₀ ^ n0 ∈ N := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n0 ≠ 0 by omega)
    rw [hj]
    exact pow_succ_mem hx₀N j
  let s0 : Stage π N :=
    { Y := x₀
      B := x₀ ^ n0
      n := n0
      hY := hx₀N
      hB := hB0mem
      hn := hn0
      hval := by simp [π, map_pow]
      hBnz := by simpa [π, y0, map_pow] using hy0_last
      hnext := by simpa [π, y0, map_pow] using hy0_next }
  have pow_succ_mem' : ∀ {a : R}, a ∈ N → ∀ j : ℕ, a ^ (j + 1) ∈ N := by
    intro a ha j
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [show a ^ (j + 1 + 1) = a ^ (j + 1) * a by rw [pow_succ]]
      exact hNright _ ih a
  have exists_next : ∀ s : Stage π N, ∃ t : Stage π N, IsNext s t := by
    intro s
    let y : A := π s.Y
    let b : A := π s.B
    have hbnz : b ≠ 0 := s.hBnz
    obtain ⟨tA, htA⟩ := primeA b b hbnz hbnz
    let w : A := b * tA * b
    have hwnz : w ≠ 0 := htA
    obtain ⟨T, hT⟩ := hπsurj tA
    obtain ⟨m, hm⟩ := hnil (s.B * T) (hNright s.B s.hB T)
    have hmA : (b * tA) ^ m = 0 := by
      have := congrArg π hm
      simpa [b, map_pow, map_mul, hT] using this
    have hmul : b * (tA * b) ^ (m + 1) = 0 := by
      rw [mul_pow_succ_eq_mul_pow_mul]
      simp [hmA]
    let hex : ∃ j, b * (tA * b) ^ j = 0 := ⟨m + 1, hmul⟩
    let k := Nat.find hex
    have hkspec : b * (tA * b) ^ k = 0 := Nat.find_spec hex
    have hkpos : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      have h1 : b = 0 := by simpa [hk0] using hkspec
      exact hbnz h1
    let u : A := b * (tA * b) ^ (k - 1)
    have hunz : u ≠ 0 := by
      have := Nat.find_min hex (show k - 1 < k by omega)
      simpa [u] using this
    have hutb : u * (tA * b) = 0 := by
      have hk_eq : k - 1 + 1 = k := by omega
      calc u * (tA * b)
          = b * ((tA * b) ^ (k - 1) * (tA * b)) := by simp [u, mul_assoc]
        _ = b * (tA * b) ^ (k - 1 + 1) := by rw [← pow_succ]
        _ = 0 := by rw [hk_eq, hkspec]
    have hd_exists : ∃ d : A, u = d * b := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      cases j with
      | zero =>
        refine ⟨1, ?_⟩
        have hk1 : k - 1 = 0 := by omega
        simp [u, hk1]
      | succ j =>
        refine ⟨b * tA * (b * tA) ^ j, ?_⟩
        have hpow : (tA * b) ^ (j + 1) = tA * (b * tA) ^ j * b :=
          mul_pow_succ_eq_mul_pow_mul tA b j
        have hk1 : k - 1 = j + 1 := by omega
        simp only [u, hk1]
        rw [hpow]
        noncomm_ring
    obtain ⟨dA, hdAeq⟩ := hd_exists
    have hdAb : dA * b = u := hdAeq.symm
    have hdAb_ne : dA * b ≠ 0 := by rw [hdAb]; exact hunz
    have hdAw : dA * w = 0 := by
      have : dA * w = (dA * b) * (tA * b) := by simp [w, mul_assoc]
      rw [this, hdAb, hutb]
    obtain ⟨rA, hrA⟩ := primeA w (dA * b) hwnz hdAb_ne
    let z : A := w * rA * dA
    have hz_b_ne : z * b ≠ 0 := by
      have : z * b = w * rA * (dA * b) := by simp [z, mul_assoc]
      rw [this]
      exact hrA
    have hyb : y * b = 0 := by
      change π s.Y * π s.B = 0
      rw [s.hval]
      rw [show π s.Y * π s.Y ^ s.n = π s.Y ^ (s.n + 1) by rw [pow_succ'], s.hnext]
    have hyz : y * z = 0 := by
      have : y * z = (y * w) * (rA * dA) := by simp [z, mul_assoc]
      rw [this]
      have hyw : y * w = 0 := by
        have : y * w = (y * b) * (tA * b) := by simp [w, mul_assoc]
        rw [this, hyb, zero_mul]
      rw [hyw, zero_mul]
    have hz2 : z * z = 0 := by
      have : z * z = (w * rA) * (dA * w) * (rA * dA) := by
        simp only [z]; noncomm_ring
      rw [this, hdAw, mul_zero, zero_mul]
    obtain ⟨H, hH⟩ := hπsurj rA
    obtain ⟨D, hD⟩ := hπsurj dA
    let Z : R := s.B * T * s.B * H * D
    let Y' : R := s.Y + Z
    let B' : R := Z * s.B
    let n' : ℕ := s.n + 1
    have hπZ : π Z = z := by
      simp only [Z, z, w, b, map_mul, hT, hH, hD]
    have hZmem : Z ∈ N := by
      have h1 := hNright s.B s.hB T
      have h2 := hNright (s.B * T) h1 s.B
      have h3 := hNright (s.B * T * s.B) h2 H
      exact hNright (s.B * T * s.B * H) h3 D
    have hY'mem : Y' ∈ N := hNadd s.Y s.hY Z hZmem
    have hB'mem : B' ∈ N := hNright Z hZmem s.B
    have hπY' : π Y' = y + z := by
      simp [Y', y, map_add, hπZ]
    have hπB' : π B' = z * b := by
      simp [B', b, map_mul, hπZ]
    have hpow1 := add_pow_eq_of_mul_eq_zero hyz hz2 (k := s.n + 1) (by omega)
    have hpow2 := add_pow_eq_of_mul_eq_zero hyz hz2 (k := s.n + 2) (by omega)
    have hval' : π B' = (π Y') ^ n' := by
      rw [hπB', hπY']
      rw [show n' = s.n + 1 from rfl, hpow1]
      have hsub : s.n + 1 - 1 = s.n := by omega
      rw [hsub, s.hnext, zero_add, ← s.hval]
    have hBnz' : π B' ≠ 0 := by
      rw [hπB']; exact hz_b_ne
    have hnext' : (π Y') ^ (n' + 1) = 0 := by
      rw [hπY']
      rw [show n' + 1 = s.n + 2 by omega, hpow2]
      have hy2 : y ^ (s.n + 2) = 0 := by
        rw [show s.n + 2 = (s.n + 1) + 1 by omega, pow_succ, s.hnext, zero_mul]
      have hzy : z * y ^ (s.n + 2 - 1) = 0 := by
        have hsub : s.n + 2 - 1 = s.n + 1 := by omega
        rw [hsub, s.hnext, mul_zero]
      rw [hy2, hzy, add_zero]
    refine ⟨{
      Y := Y'
      B := B'
      n := n'
      hY := hY'mem
      hB := hB'mem
      hn := by omega
      hval := hval'
      hBnz := hBnz'
      hnext := hnext' }, ?_, ?_, rfl⟩
    · refine ⟨T * s.B * H * D, ?_⟩
      simp only [Y', Z]
      noncomm_ring
    · refine ⟨T * s.B * H * D * s.B, ?_⟩
      simp only [B', Z]
      noncomm_ring
  let step : Stage π N → Stage π N := fun s => Classical.choose (exists_next s)
  have step_spec : ∀ s : Stage π N, IsNext s (step s) := fun s =>
    Classical.choose_spec (exists_next s)
  let seq : ℕ → Stage π N := Nat.rec s0 (fun _ s => step s)
  have hseq_next : ∀ i, IsNext (seq i) (seq (i + 1)) := fun i => step_spec (seq i)
  let Y : ℕ → R := fun i => (seq i).Y
  let B : ℕ → R := fun i => (seq i).B
  have hstep_coset : ∀ i, ∃ r : R, Y (i + 1) - Y i = B i * r := fun i =>
    (hseq_next i).1
  have hdir_coset : ∀ i, ∃ r : R, B (i + 1) = B i * r := fun i =>
    (hseq_next i).2.1
  have hnstep : ∀ i, (seq (i + 1)).n = (seq i).n + 1 := fun i =>
    (hseq_next i).2.2
  obtain ⟨X, hX⟩ := coset_compact_of_injective hinj Y B hstep_coset hdir_coset
  have hXN : X ∈ N := by
    obtain ⟨r, hr⟩ := hX 0
    have hBr : B 0 * r ∈ N := hNright (B 0) (seq 0).hB r
    have hXeq : X = Y 0 + B 0 * r := by
      calc X = (X - Y 0) + Y 0 := by abel
        _ = B 0 * r + Y 0 := by rw [hr]
        _ = Y 0 + B 0 * r := by rw [add_comm]
    rw [hXeq]
    exact hNadd (Y 0) (seq 0).hY (B 0 * r) hBr
  let x : A := π X
  obtain ⟨N0, hN0⟩ := hnil X hXN
  have hxN0 : x ^ N0 = 0 := by
    have := congrArg π hN0
    simpa [x, map_pow] using this
  have hnonzero_of_ge2 : ∀ i : ℕ, 2 ≤ (seq i).n → x ^ (seq i).n ≠ 0 := by
    intro i hn2
    let s := seq i
    have hns : 2 ≤ s.n := by simpa [s] using hn2
    let y : A := π s.Y
    let b : A := π s.B
    have hyb : y * b = 0 := by
      change π s.Y * π s.B = 0
      rw [s.hval]
      rw [show π s.Y * π s.Y ^ s.n = π s.Y ^ (s.n + 1) by rw [pow_succ'], s.hnext]
    obtain ⟨r, hr⟩ := hX i
    have hx_eq : x = y + b * π r := by
      have hrA : x - y = b * π r := by
        have := congrArg π hr
        simpa [x, y, b, Y, B, map_sub, map_mul] using this
      rw [← hrA]
      abel
    have hyx : y * x ^ (s.n - 1) = y ^ s.n := by
      rw [hx_eq]
      rw [mul_add_mul_pow hyb (b := b) (h := π r) (m := s.n - 1)]
      have hsub : s.n - 1 + 1 = s.n := by omega
      rw [hsub]
    have hpowN : X ^ (s.n - 1) ∈ N := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show s.n - 1 ≠ 0 by omega)
      rw [hj]
      exact pow_succ_mem' hXN j
    have hnil_xh : IsNilpotent (x ^ (s.n - 1) * π r) := by
      have hmem := hNright (X ^ (s.n - 1)) hpowN r
      obtain ⟨q, hq⟩ := hnil _ hmem
      refine ⟨q, ?_⟩
      have := congrArg π hq
      simpa [map_pow, map_mul, x] using this
    have hswap : IsNilpotent (π r * x ^ (s.n - 1)) :=
      NITwoPrimal.isNilpotent_mul_swap hnil_xh
    have hunit : IsUnit (1 + π r * x ^ (s.n - 1)) := hswap.isUnit_one_add
    have hne : b * (1 + π r * x ^ (s.n - 1)) ≠ 0 := by
      intro hzero
      exact s.hBnz (hunit.mul_left_eq_zero.mp hzero)
    have hxpow : x ^ s.n = b * (1 + π r * x ^ (s.n - 1)) := by
      have h1 : x ^ s.n = x * x ^ (s.n - 1) := by
        conv_lhs => rw [show s.n = (s.n - 1) + 1 by omega]
        rw [pow_succ']
      calc x ^ s.n
          = x * x ^ (s.n - 1) := h1
        _ = (y + b * π r) * x ^ (s.n - 1) := by rw [hx_eq]
        _ = y * x ^ (s.n - 1) + b * π r * x ^ (s.n - 1) := by rw [add_mul]
        _ = y ^ s.n + b * (π r * x ^ (s.n - 1)) := by
            rw [hyx, mul_assoc]
        _ = b * (1 + π r * x ^ (s.n - 1)) := by
            rw [← s.hval, mul_add, mul_one]
    rw [hxpow]
    exact hne
  have hn_ge : ∀ i : ℕ, i + 1 ≤ (seq i).n := by
    intro i
    induction i with
    | zero => simpa using (seq 0).hn
    | succ i ih =>
      have := hnstep i
      omega
  let i := N0 + 2
  have hn2 : 2 ≤ (seq i).n := le_trans (by omega) (hn_ge i)
  have hnN : N0 ≤ (seq i).n := le_trans (by omega) (hn_ge i)
  have hne := hnonzero_of_ge2 i hn2
  have hzero : x ^ (seq i).n = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnN
    rw [hd, pow_add, hxN0, zero_mul]
  exact hne hzero

end SelfInjectiveNil

end DartLean
