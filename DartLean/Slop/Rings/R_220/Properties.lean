module

public import DartLean.Slop.RingProperties.P_118.Def
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_220.Dimension
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.Data.Nat.Squarefree
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

/-! # `R_220`: ring-property facts

Proofs of `P_m` facts about `R_220` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000220`.** -/
@[dart_ring_property]
theorem P_1_R_220 : P_1 R_220 := by
  dsimp [P_1]
  infer_instance

end

section

open R_220

/-- **`RING_000220` is semiprimitive** (M. M. Parmenter, E. Spiegel, *Algebraic properties of
necklace rings*, Comm. Algebra 26 (1998) 1625–1632, Prop. 3.2). If `x ∈ J`, then `1 + 3x` is a
unit, so each ghost coordinate `1 + 3ψₙ(x)` is `±1`, forcing `ψₙ(x) = 0`. -/
@[dart_ring_property]
theorem P_6_R_220 : P_6 R_220 := by
  change Ring.jacobson R_220 = ⊥
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine eq_zero_of_ψ fun n ↦ ?_
  have h := Int.isUnit_iff.mp
    (((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) 3).map (ψ n))
  simp only [map_add, map_one, map_mul, map_ofNat] at h
  omega

end

section

open R_220

/-- The ghost coordinates of an idempotent are idempotents of `ℤ`, i.e. `0` or `1`. -/
theorem R_220.ψ_zero_or_one_of_isIdempotentElem {x : R_220} (hx : IsIdempotentElem x)
    (n : ℕ+) : ψ n x = 0 ∨ ψ n x = 1 := by
  have h : ψ n x * ψ n x = ψ n x := by rw [← map_mul, hx.eq]
  have h' : ψ n x * (ψ n x - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp h' with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- An idempotent of `R_220` has all ghost coordinates equal to `ψ 1 e`: each is `0` or `1`, and
`ψ n e ≡ ψ (n / p) e (mod p)` for a prime `p ∣ n` (`ψ_sub_ψ_div_dvd`). -/
theorem R_220.ψ_eq_ψ_one_of_isIdempotentElem {x : R_220} (hx : IsIdempotentElem x) (n : ℕ+) :
    ψ n x = ψ 1 x := by
  have h01 : ∀ m, ψ m x = 0 ∨ ψ m x = 1 := fun m ↦ ψ_zero_or_one_of_isIdempotentElem hx m
  induction hn : (n : ℕ) using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : n = 1 := PNat.coe_eq_one_iff.mp (by have := n.pos; omega)
      rw [this]
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      obtain ⟨m, rfl⟩ := hpk
      have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
      have hlt : m < p * m := lt_mul_left hm hp.one_lt
      rw [← ih m hlt ⟨m, hm⟩ rfl]
      have hd := ψ_sub_ψ_div_dvd x hp (m := ⟨m, hm⟩) hn
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      rcases h01 n with h1 | h1 <;> rcases h01 ⟨m, hm⟩ with h2 | h2 <;> rw [h1, h2] at hd ⊢ <;>
        · have h1' : (p : ℤ) ∣ 1 := by simpa using hd
          have := Int.eq_one_of_dvd_one (by omega) h1'
          omega

/-- **`RING_000220` is strongly connected** (Parmenter–Spiegel, Ex. 4.1): its only idempotents
are `0` and `1`, since an idempotent has constant ghost coordinates, all `0` or all `1`. -/
@[dart_ring_property]
theorem P_37_R_220 : P_37 R_220 := by
  intro x hx
  rcases ψ_zero_or_one_of_isIdempotentElem hx 1 with h | h
  · exact Or.inl (eq_of_ψ_eq fun n ↦ by rw [ψ_eq_ψ_one_of_isIdempotentElem hx, h, map_zero])
  · exact Or.inr (eq_of_ψ_eq fun n ↦ by rw [ψ_eq_ψ_one_of_isIdempotentElem hx, h, map_one])

end

section

open R_220

/-- **`RING_000220` is not co-Hopfian (left)**: `2` is regular but not invertible. Regular,
because `y · 2 = 0` gives `2 ψₙ(y) = 0` for every ghost coordinate; not a unit, because
`ψ 1 2 = 2` is not a unit of `ℤ`. -/
@[dart_ring_property]
theorem not_P_83_left_R_220 : ¬ P_83.left R_220 := by
  intro h
  have hu := (h : ∀ x : R_220, (∀ y : R_220, y * x = 0 → y = 0) → IsUnit x) 2
    (fun y hy ↦ eq_zero_of_ψ fun n ↦ by
      have := congrArg (ψ n) hy
      simp only [map_mul, map_ofNat, map_zero] at this
      omega)
  have := Int.isUnit_iff.mp (hu.map (ψ 1))
  simp only [map_ofNat] at this
  omega

/-- **`RING_000220` is not co-Hopfian (right)**, by commutativity. -/
@[dart_ring_property]
theorem not_P_83_right_R_220 : ¬ P_83.right R_220 := fun h ↦
  not_P_83_left_R_220 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_220).mpr h)

end

section

namespace R_220

/-! ### The chain `S_N` behind `¬ ACCP`

`S N` is the sum of the `e_d` over the squarefree `d` whose prime factors all exceed `N`, an
element of `R_220` because it is just a `0/1` sequence. Its ghost coordinate at `n` is the sum
of those `d` that divide `n`, and passing from `N = q - 1` to `N = q` for a prime `q` divides it
by `1 + q` exactly when `q ∣ n`: `S (q - 1) = S q · (1 + e q)` (`S_step`). This is the chain of
the necklace-ring report behind DaRT's `RING_000220` (GitHub issue #149 of `dart_data`), written
there as `S_k (1 + e_{p_k}) = S_{k-1}`. -/

/-- `d` is squarefree and all its prime factors exceed `N`. -/
def T (N d : ℕ) : Prop := Squarefree d ∧ ∀ p ∈ d.primeFactors, N < p

instance (N : ℕ) : DecidablePred (T N) := fun d ↦
  inferInstanceAs (Decidable (Squarefree d ∧ ∀ p ∈ d.primeFactors, N < p))

/-- `S N = ∑ {e_d | d squarefree, every prime factor of d exceeds N}`. -/
noncomputable def S (N : ℕ) : R_220 := fun m ↦ if T N m then 1 else 0

theorem ψ_S (N : ℕ) (n : ℕ+) : ψ n (S N) = ∑ d ∈ (n : ℕ).divisors with T N d, (d : ℤ) := by
  rw [ψ_apply, ghost_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have : coeff (S N) d = if T N d then 1 else 0 := by simp only [coeff, hd0, ↓reduceDIte]; rfl
  rw [this]
  split_ifs <;> simp

theorem not_dvd_of_T {q d : ℕ} (hq : q.Prime) (h : T q d) : ¬ q ∣ d := fun hqd ↦
  lt_irrefl q (h.2 q (Nat.mem_primeFactors.2 ⟨hq, hqd, h.1.ne_zero⟩))

theorem T_of_T {N d : ℕ} (h : T (N + 1) d) : T N d := ⟨h.1, fun p hp ↦ (h.2 p hp).trans' (by omega)⟩

/-- The ghost-coordinate form of `S_step`: for a prime `q`, the `d ∣ n` counted by `S (q - 1)`
are those counted by `S q`, together with `q` times them when `q ∣ n`. -/
theorem sum_T_step {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors with T (q - 1) d, (d : ℤ) =
      (if q ∣ n then 1 + (q : ℤ) else 1) * ∑ d ∈ n.divisors with T q d, (d : ℤ) := by
  have hq2 := hq.two_le
  set A := n.divisors.filter (T q)
  -- A divisor counted by `S (q - 1)` that is not a multiple of `q` is counted by `S q`.
  have hcop : ∀ d, T (q - 1) d → ¬ q ∣ d → T q d := fun d h hqd ↦
    ⟨h.1, fun p hp ↦ by
      have := h.2 p hp
      have hpq : p ≠ q := fun hpq ↦ hqd (hpq ▸ Nat.dvd_of_mem_primeFactors hp)
      omega⟩
  split_ifs with hqn
  · -- `q ∣ n`: the filter splits as `A ⊔ q·A`.
    have hsplit : n.divisors.filter (T (q - 1)) = A ∪ A.image (q * ·) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, A]
      constructor
      · rintro ⟨hd, hT⟩
        by_cases hqd : q ∣ d
        · obtain ⟨d', rfl⟩ := hqd
          refine Or.inr ⟨d', ⟨Nat.mem_divisors.2 ⟨(Dvd.intro_left _ rfl).trans
            (Nat.dvd_of_mem_divisors hd), hn⟩, hcop d' ⟨hT.1.of_mul_right, fun p hp ↦ hT.2 p ?_⟩
              fun hqd' ↦ ?_⟩, rfl⟩
          · exact Nat.primeFactors_mono (Dvd.intro_left _ rfl) hT.1.ne_zero hp
          · obtain ⟨d'', rfl⟩ := hqd'
            have := hT.1 q ⟨d'', by ring⟩
            exact hq.not_isUnit (Nat.isUnit_iff.mpr (Nat.isUnit_iff.mp this))
        · exact Or.inl ⟨hd, hcop d hT hqd⟩
      · rintro (⟨hd, hT⟩ | ⟨d', ⟨hd', hT'⟩, rfl⟩)
        · exact ⟨hd, T_of_T (by rwa [Nat.sub_add_cancel hq.one_le])⟩
        · have hqd' := not_dvd_of_T hq hT'
          have hc : q.Coprime d' := (Nat.Prime.coprime_iff_not_dvd hq).2 hqd'
          refine ⟨Nat.mem_divisors.2 ⟨hc.mul_dvd_of_dvd_of_dvd hqn (Nat.dvd_of_mem_divisors hd'),
            hn⟩, (Nat.squarefree_mul_iff.2 ⟨hc, hq.prime.squarefree, hT'.1⟩), fun p hp ↦ ?_⟩
          rw [Nat.primeFactors_mul hq.ne_zero hT'.1.ne_zero, hq.primeFactors,
            Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with rfl | hp
          · omega
          · have := hT'.2 p hp; omega
    have hdisj : Disjoint A (A.image (q * ·)) := by
      rw [Finset.disjoint_left]
      rintro d hdA hd
      obtain ⟨d', -, rfl⟩ := Finset.mem_image.1 hd
      exact not_dvd_of_T hq (Finset.mem_filter.1 hdA).2 (dvd_mul_right q d')
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h]
    push_cast
    rw [← Finset.mul_sum, add_mul, one_mul]
  · -- `q ∤ n`: no divisor of `n` involves `q`, so the two filters agree.
    rw [one_mul]
    refine Finset.sum_congr (Finset.filter_congr fun d hd ↦ ⟨fun h ↦ hcop d h fun hqd ↦
      hqn (hqd.trans (Nat.dvd_of_mem_divisors hd)), fun h ↦ T_of_T ?_⟩) fun _ _ ↦ rfl
    rwa [Nat.sub_add_cancel hq.one_le]

theorem S_step {q : ℕ} (hq : q.Prime) : S (q - 1) = S q * (1 + e q) := by
  refine eq_of_ψ_eq fun n ↦ ?_
  rw [map_mul, map_add, map_one, ψ_e n hq.pos, ψ_S, ψ_S, sum_T_step hq n.ne_zero]
  split_ifs <;> ring

theorem S_succ_dvd (N : ℕ) : S (N + 1) ∣ S N := by
  by_cases hq : (N + 1).Prime
  · exact ⟨1 + e (N + 1), by simpa using S_step hq⟩
  · refine ⟨1, ?_⟩
    rw [mul_one]
    funext m
    simp only [S, T]
    congr 1
    refine propext (and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_)
    have hpq : p ≠ N + 1 := fun h ↦ hq (h ▸ Nat.prime_of_mem_primeFactors hp)
    omega

/-- `ψ_q (S q) = 1` for a prime `q`: of the divisors `1, q` of `q`, only `1` is counted. -/
theorem ψ_S_self {q : ℕ+} (hq : (q : ℕ).Prime) : ψ q (S q) = 1 := by
  rw [ψ_S, hq.divisors, Finset.filter_insert,
    ite_eq_left (show T q 1 from ⟨squarefree_one, by simp⟩), Finset.filter_singleton,
    ite_eq_right (not_dvd_of_T hq · dvd_rfl)]
  simp

end R_220

open R_220

/-- **`RING_000220` fails ACC on principal ideals (left).** The principal ideals `(S N)` increase
with `N` (`S_succ_dvd`), and the inclusion `(S (q - 1)) ⊆ (S q)` is strict at every prime `q`:
`S q = r · S (q - 1) = r · S q · (1 + e q)` gives `1 = ψ_q(r)(1 + q)` at the ghost coordinate
`q` (`ψ_S_self`). There are infinitely many primes, so the chain never stabilizes. -/
@[dart_ring_property]
theorem not_P_88_left_R_220 : ¬ P_88.left R_220 := by
  intro h
  have hw : WellFoundedGT {I : Ideal R_220 // I.IsPrincipal} := h
  let f : ℕ →o {I : Ideal R_220 // I.IsPrincipal} :=
    ⟨fun N ↦ ⟨Ideal.span {S N}, ⟨⟨S N, rfl⟩⟩⟩, monotone_nat_of_le_succ fun N ↦
      Ideal.span_singleton_le_span_singleton.mpr (S_succ_dvd N)⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hw f
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (n + 1)
  lift q to ℕ+ using hq.pos
  have e1 : Ideal.span {S n} = Ideal.span {S q} := congrArg Subtype.val (hn q (by omega))
  have e2 : Ideal.span {S n} = Ideal.span {S (q - 1)} :=
    congrArg Subtype.val (hn (q - 1) (by omega))
  have hmem : S q ∈ Ideal.span {S (q - 1)} := by
    rw [← e2, e1]; exact Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have := congrArg (ψ q) hr
  rw [S_step hq, map_mul, map_mul, map_add, map_one, ψ_e _ hq.pos, ψ_S_self hq,
    ite_eq_left dvd_rfl] at this
  have hu := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one (ψ q r)
    (show (1 + ((q : ℕ) : ℤ)) * ψ q r = 1 by linear_combination this))
  have := hq.two_le
  omega

/-- **`RING_000220` fails ACC on principal ideals (right)**, by commutativity. -/
@[dart_ring_property]
theorem not_P_88_right_R_220 : ¬ P_88.right R_220 := fun h ↦
  not_P_88_left_R_220 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_220).mpr h)

end

section

open R_220

/-- `y · e m = 0` iff `ψ n y = 0` for every `n` divisible by `m`. -/
theorem R_220.mul_e_eq_zero_iff {m : ℕ} (hm : 0 < m) (y : R_220) :
    y * e m = 0 ↔ ∀ n : ℕ+, m ∣ (n : ℕ) → ψ n y = 0 := by
  constructor
  · intro h n hn
    have := congrArg (ψ n) h
    rw [map_mul, ψ_e n hm, ite_eq_left hn, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast hm.ne')
  · intro h
    refine eq_zero_of_ψ fun n ↦ ?_
    rw [map_mul, ψ_e n hm]
    split_ifs with hn
    · rw [h n hn, zero_mul]
    · rw [mul_zero]

/-- **`RING_000220` fails ACC on (left) annihilators.** The annihilators `ann(e_{2^k})` —
the `y` whose ghost coordinates vanish at every multiple of `2^k` (`mul_e_eq_zero_iff`) — increase
with `k`, strictly: `2e_{2^k} − e_{2^{k+1}}` has `ψ_{2^k} = 2^{k+1}` but vanishes at every multiple
of `2^{k+1}`. (DaRT's witness uses the primorials `∏_{i ≤ n} e_{p_i}` in place of `e_{2^k}`.) -/
@[dart_ring_property]
theorem not_P_89_left_R_220 : ¬ P_89.left R_220 := by
  intro h
  have hpos : ∀ k : ℕ, 0 < 2 ^ k := fun k ↦ pow_pos (by norm_num) k
  obtain ⟨n, hn⟩ := h (fun k ↦ {a : R_220 | ∀ x ∈ ({e (2 ^ k)} : Set R_220), a * x = 0})
    (fun k ↦ ⟨_, rfl⟩) (fun k a ha x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx, mul_e_eq_zero_iff (hpos _)]
      have := (mul_e_eq_zero_iff (hpos k) a).mp (ha _ rfl)
      exact fun m hm ↦ this m (dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hm))
  set y : R_220 := 2 * e (2 ^ n) - e (2 ^ (n + 1))
  have hψ : ∀ m : ℕ+, ψ m y = (if 2 ^ n ∣ (m : ℕ) then 2 * 2 ^ n else 0) -
      (if 2 ^ (n + 1) ∣ (m : ℕ) then 2 ^ (n + 1) else 0) := fun m ↦ by
    simp only [y, map_sub, map_mul, map_ofNat, ψ_e m (hpos _)]
    split_ifs <;> norm_num
  have hmem := hn (a := y) (fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx, mul_e_eq_zero_iff (hpos _)]
    intro m hm
    rw [hψ, ite_eq_left (dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) hm), ite_eq_left hm, pow_succ,
      mul_comm, sub_self])
  have h0 := (mul_e_eq_zero_iff (hpos n) y).mp (hmem _ rfl) ⟨2 ^ n, hpos n⟩ dvd_rfl
  have h1 := hψ ⟨2 ^ n, hpos n⟩
  simp only [PNat.mk_coe, dvd_refl, ↓reduceIte] at h1
  have hnd : ¬ 2 ^ (n + 1) ∣ 2 ^ n :=
    (Nat.pow_dvd_pow_iff_le_right (by norm_num)).not.mpr (by omega)
  rw [h0] at h1
  simp only [hnd, ↓reduceIte, sub_zero] at h1
  exact (mul_pos two_pos (pow_pos two_pos n)).ne h1

/-- **`RING_000220` fails ACC on right annihilators**, by commutativity. -/
@[dart_ring_property]
theorem not_P_89_right_R_220 : ¬ P_89.right R_220 := fun h ↦
  not_P_89_left_R_220 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_220).mpr h)

end

section

open R_220

/-- `R_220 → ℤ → 𝔽₂`, through the first ghost coordinate. -/
noncomputable def R_220.toF2 : R_220 →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp (ψ 1)

/-- `𝔪 = ker (R_220 → 𝔽₂)`. -/
noncomputable def R_220.m2 : Ideal R_220 := RingHom.ker R_220.toF2

theorem R_220.m2_isMaximal : R_220.m2.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective R_220.toF2 fun x ↦ by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(z : R_220), by simp [R_220.toF2]⟩

instance : R_220.m2.IsPrime := R_220.m2_isMaximal.isPrime

theorem R_220.mem_m2 {s : R_220} : s ∈ m2 ↔ (2 : ℤ) ∣ ψ 1 s := by
  rw [m2, RingHom.mem_ker, toF2, RingHom.comp_apply, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- **`RING_000220` is not normal**: `R_𝔪` is not a domain for `𝔪 = R_220.m2`. There
`e₂ (2 − e₂) = 0`, and neither factor dies: `s e₂ = 0` forces `ψ₂ s = 0`, hence `ψ₁ s` even
(`ψ₂ ≡ ψ₁ mod 2`); `s (2 − e₂) = 0` forces `ψ₁ s = 0`. Either way `s ∈ 𝔪`. -/
@[dart_ring_property]
theorem not_P_118_R_220 : ¬ P_118 R_220 := by
  rintro ⟨_, hnorm⟩
  obtain ⟨hdom, -⟩ := hnorm R_220.m2
  have he : ∀ n : ℕ+, ψ n (e 2) = if 2 ∣ (n : ℕ) then 2 else 0 := fun n ↦ by
    rw [ψ_e n (by norm_num)]; norm_num
  have hprod : e 2 * (2 - e 2) = 0 := eq_zero_of_ψ fun n ↦ by
    simp only [map_mul, map_sub, map_ofNat, he]
    split_ifs <;> norm_num
  have hnz : ∀ x : R_220, (∀ s : R_220, s * x = 0 → s ∈ R_220.m2) →
      algebraMap R_220 (Localization.AtPrime R_220.m2) x ≠ 0 := fun x hx hc ↦ by
    obtain ⟨⟨s, hs⟩, hsz⟩ :=
      (IsLocalization.map_eq_zero_iff R_220.m2.primeCompl (Localization.AtPrime R_220.m2) _).mp hc
    exact hs (hx s hsz)
  refine mul_ne_zero (hnz (e 2) fun s hs ↦ ?_) (hnz (2 - e 2) fun s hs ↦ ?_)
    (by rw [← map_mul, hprod, map_zero])
  · have h2 := congrArg (ψ 2) hs
    simp only [map_mul, map_zero, he] at h2
    norm_num at h2
    have hd := ψ_sub_ψ_div_dvd s Nat.prime_two (n := 2) (m := 1) rfl
    rw [h2] at hd
    exact R_220.mem_m2.mpr (by simpa using hd)
  · have h1 := congrArg (ψ 1) hs
    simp only [map_mul, map_sub, map_ofNat, map_zero, he] at h1
    norm_num at h1
    exact R_220.mem_m2.mpr (by rw [h1]; exact dvd_zero 2)

end

section

open R_220

/-- **`RING_000220` is not catenary.** There is no finite saturated chain of primes from `Qbot`
to `Qtop` (`R_220.Qbot_lt_Qtop`): its first step would be a prime covering `Qbot` inside
`[Qbot, Qtop]`, and there is none (`R_220.exists_between_Qbot`). -/
@[dart_ring_property]
theorem not_P_131_R_220 : ¬ P_131 R_220 := by
  rintro ⟨_, hex, -⟩
  obtain ⟨s, hhead, hlast, hcov⟩ := hex ⟨Qbot, inferInstance⟩ ⟨Qtop, inferInstance⟩
    (le_of_lt Qbot_lt_Qtop)
  have hlen : s.length ≠ 0 := fun h0 ↦ by
    have : s.head = s.last := congrArg s.toFun (Fin.ext (by simp [h0]))
    rw [hhead, hlast] at this
    exact Qbot_lt_Qtop.ne (congrArg PrimeSpectrum.asIdeal this)
  have hc := hcov ⟨0, Nat.pos_of_ne_zero hlen⟩
  have h0 : s (Fin.castSucc ⟨0, Nat.pos_of_ne_zero hlen⟩) = ⟨Qbot, inferInstance⟩ := hhead
  have hle : s (Fin.succ ⟨0, Nat.pos_of_ne_zero hlen⟩) ≤ ⟨Qtop, inferInstance⟩ :=
    hlast ▸ s.monotone (Fin.le_last _)
  rw [h0] at hc
  have hP := (s (Fin.succ ⟨0, Nat.pos_of_ne_zero hlen⟩)).isPrime
  obtain ⟨P', hP', hlt1, hlt2⟩ := exists_between_Qbot (P := (s _).asIdeal) hc.lt hle
  exact hc.2 (c := ⟨P', hP'⟩) hlt1 hlt2

end

section

open R_220

/-- At the maximal ideal `𝔪 = ker (ψ_n mod ℓ)`, for a prime `ℓ > n`, the localization of `R_220` is
not a domain: `a = ℓ − e_ℓ` (ghost `ℓ` off the multiples of `ℓ`) and `b = ℓ e_ℓ − e_{ℓ²}` (ghost
`ℓ²` where `v_ℓ = 1`) multiply to `0`, and neither dies in `R_𝔪`. If `s a = 0` then `ψ_n s = 0`;
if `s b = 0` then `ψ_{ℓn} s = 0`, so `ℓ ∣ ψ_n s` (`ψ_sub_ψ_div_dvd`). Either way `s ∈ 𝔪`. -/
theorem R_220.not_isDomain_localization {n : ℕ+} {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓn : (n : ℕ) < ℓ)
    [(RingHom.ker ((Int.castRingHom (ZMod ℓ)).comp (ψ n))).IsPrime] :
    ¬ IsDomain (Localization.AtPrime
      (RingHom.ker ((Int.castRingHom (ZMod ℓ)).comp (ψ n)))) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set f : R_220 →+* ZMod ℓ := (Int.castRingHom (ZMod ℓ)).comp (ψ n)
  set m := RingHom.ker f
  intro hdom
  have hmem : ∀ s : R_220, (ℓ : ℤ) ∣ ψ n s → s ∈ m := fun s h ↦ by
    simp only [m, f, RingHom.mem_ker, RingHom.comp_apply, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr h
  have hndvd : ¬ ℓ ∣ (n : ℕ) := Nat.not_dvd_of_pos_of_lt n.pos hℓn
  set L : ℕ+ := Nat.toPNat' ℓ
  have hL : (L : ℕ) = ℓ := by simp [L, Nat.toPNat'_coe, hℓ.pos]
  set nℓ : ℕ+ := L * n
  have hnℓ : (nℓ : ℕ) = ℓ * n := by simp [nℓ, hL]
  have hℓ2 : 0 < ℓ ^ 2 := pow_pos hℓ.pos 2
  have hψ : ∀ k : ℕ+, ψ k (ℓ - e ℓ) = if ℓ ∣ (k : ℕ) then 0 else (ℓ : ℤ) := fun k ↦ by
    rw [map_sub, map_natCast, ψ_e k hℓ.pos]; split_ifs <;> simp
  have hψb : ∀ k : ℕ+, ψ k (ℓ * e ℓ - e (ℓ ^ 2)) =
      (if ℓ ∣ (k : ℕ) then (ℓ : ℤ) * ℓ else 0) - (if ℓ ^ 2 ∣ (k : ℕ) then ((ℓ ^ 2 : ℕ) : ℤ) else 0) :=
    fun k ↦ by rw [map_sub, map_mul, map_natCast, ψ_e k hℓ.pos, ψ_e k hℓ2]; split_ifs <;> simp
  have hprod : (ℓ - e ℓ) * (ℓ * e ℓ - e (ℓ ^ 2)) = (0 : R_220) := eq_zero_of_ψ fun k ↦ by
    rw [map_mul, hψ, hψb]
    by_cases h1 : ℓ ∣ (k : ℕ)
    · simp [h1]
    · have h2 : ¬ ℓ ^ 2 ∣ (k : ℕ) := fun h ↦ h1 ((dvd_pow_self ℓ two_ne_zero).trans h)
      simp [h1, h2]
  have hnz : ∀ x : R_220, (∀ s : R_220, s * x = 0 → s ∈ m) →
      algebraMap R_220 (Localization.AtPrime m) x ≠ 0 := fun x hx hc ↦ by
    obtain ⟨⟨s, hs⟩, hsz⟩ :=
      (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) _).mp hc
    exact hs (hx s hsz)
  refine mul_ne_zero (hnz _ fun s hs ↦ hmem s ?_) (hnz _ fun s hs ↦ hmem s ?_)
    (by rw [← map_mul, hprod, map_zero])
  · have h := congrArg (ψ n) hs
    rw [map_mul, hψ, ite_eq_right hndvd, map_zero] at h
    rw [(mul_eq_zero.mp h).resolve_right (by exact_mod_cast hℓ.ne_zero)]
    exact dvd_zero _
  · have h := congrArg (ψ nℓ) hs
    have h1 : ℓ ∣ (nℓ : ℕ) := hnℓ ▸ dvd_mul_right ℓ n
    have h2 : ¬ ℓ ^ 2 ∣ (nℓ : ℕ) := by
      rw [hnℓ, pow_two]; exact fun h ↦ hndvd ((Nat.mul_dvd_mul_iff_left hℓ.pos).mp h)
    rw [map_mul, hψb, ite_eq_left h1, ite_eq_right h2, map_zero, sub_zero] at h
    have h0 : ψ nℓ s = 0 :=
      (mul_eq_zero.mp h).resolve_right (by have := hℓ.ne_zero; positivity)
    have hd := ψ_sub_ψ_div_dvd s hℓ hnℓ
    rw [h0, zero_sub, dvd_neg] at hd
    exact hd

/-- **`RING_000220` is not J-0**: no nonempty open subset of `Spec R_220` is regular. A nonempty
basic open `D(f)` has `ψ_n f ≠ 0` for some `n`; for a prime `ℓ > max(n, |ψ_n f|)`, the maximal ideal
`ker (ψ_n mod ℓ)` lies in `D(f)`, and the localization there is not a domain
(`R_220.not_isDomain_localization`), hence not a regular local ring. -/
@[dart_ring_property]
theorem not_P_142_R_220 : ¬ P_142 R_220 := by
  rintro ⟨_, U, hUo, ⟨P0, hP0⟩, hUreg⟩
  obtain ⟨_, ⟨f, rfl⟩, hP0f, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP0 hUo
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hP0f (Submodule.zero_mem _)
  obtain ⟨n, hn⟩ : ∃ n, ψ n f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (eq_zero_of_ψ h)
  obtain ⟨ℓ, hℓbig, hℓ⟩ := Nat.exists_infinite_primes ((n : ℕ) + (ψ n f).natAbs + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set m := RingHom.ker ((Int.castRingHom (ZMod ℓ)).comp (ψ n))
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hfm : f ∉ m := by
    simp only [m, RingHom.mem_ker, RingHom.comp_apply, eq_intCast]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have h1 := Int.natAbs_dvd_natAbs.mpr hd
    simp only [Int.natAbs_natCast] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h1
    omega
  have hreg : IsRegularLocalRing (Localization.AtPrime m) :=
    hUreg (hfU (show (⟨m, hm⟩ : PrimeSpectrum R_220) ∈ PrimeSpectrum.basicOpen f from hfm))
  exact R_220.not_isDomain_localization (n := n) hℓ (by omega) inferInstance

end

section

/-- **`RING_000220` is not countable**: its underlying set is `∏_{ℕ+} ℤ`, of cardinality `𝔠`. -/
@[dart_ring_property]
theorem not_P_149_R_220 : ¬ P_149 R_220 := by
  dsimp [P_149]
  intro h
  have hle : Cardinal.mk R_220 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_220_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

end

section

open R_220

/-- **`RING_000220` fails UGP (left).** Let `a = (e₃ + e₅)(15 − e₁₅)` and `r = 4 − e₃ − e₅`.
The ghost support of `a` is the multiples of `3` or `5` that are not multiples of `15`, and there
`ψ r` is `+1` on multiples of `3` and `−1` on multiples of `5`; so `r² a = a`, and `a`, `b = r a`
generate the same ideal. A unit `u` with `a = u b` would have `ψ₃ u = 1` and `ψ₅ u = −1`; but
`ψ₃ u ≡ ψ₁ u (mod 3)` and `ψ₅ u ≡ ψ₁ u (mod 5)` with all three in `{±1}` force them equal. -/
@[dart_ring_property]
theorem not_P_157_left_R_220 : ¬ P_157.left R_220 := by
  intro h
  have hψ : ∀ (n : ℕ+) (k : ℕ), 0 < k → ψ n (e k) = if k ∣ (n : ℕ) then (k : ℤ) else 0 :=
    fun n k hk ↦ ψ_e n hk
  set a : R_220 := (e 3 + e 5) * (15 - e 15)
  set r : R_220 := 4 - e 3 - e 5
  have hrr : r * (r * a) = a := eq_of_ψ_eq fun n ↦ by
    simp only [a, r, map_mul, map_add, map_sub, map_ofNat, hψ n 3 (by norm_num),
      hψ n 5 (by norm_num), hψ n 15 (by norm_num)]
    by_cases h3 : 3 ∣ (n : ℕ) <;> by_cases h5 : 5 ∣ (n : ℕ)
    · have : 15 ∣ (n : ℕ) := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5
      simp [h3, h5, this]
    all_goals
      have : ¬ 15 ∣ (n : ℕ) := fun h15 ↦ by omega
      simp only [h3, h5, this, ite_true, ite_false]
      norm_num
  obtain ⟨u, hu, hua⟩ := (h : ∀ a b : R_220, {x : R_220 | ∃ r : R_220, x = r * a} =
      {x : R_220 | ∃ r : R_220, x = r * b} → ∃ u : R_220, IsUnit u ∧ a = u * b) a (r * a) (by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨s * r, by rw [mul_assoc, hrr]⟩
    · rintro ⟨s, rfl⟩; exact ⟨s * r, by rw [mul_assoc]⟩)
  have h3 := congrArg (ψ 3) hua
  have h5 := congrArg (ψ 5) hua
  simp only [a, r, map_mul, map_add, map_sub, map_ofNat, hψ 3 3 (by norm_num),
    hψ 3 5 (by norm_num), hψ 3 15 (by norm_num), hψ 5 3 (by norm_num), hψ 5 5 (by norm_num),
    hψ 5 15 (by norm_num)] at h3 h5
  norm_num at h3 h5
  have hd3 := ψ_sub_ψ_div_dvd u Nat.prime_three (n := 3) (m := 1) rfl
  have hd5 := ψ_sub_ψ_div_dvd u Nat.prime_five (n := 5) (m := 1) rfl
  rcases Int.isUnit_iff.mp (hu.map (ψ 1)) with h1 | h1 <;> rw [h1] at hd3 hd5 <;> omega

/-- **`RING_000220` fails UGP (right)**, by commutativity. -/
@[dart_ring_property]
theorem not_P_157_right_R_220 : ¬ P_157.right R_220 := fun h ↦
  not_P_157_left_R_220 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_220).mpr h)

end

end DartLean
