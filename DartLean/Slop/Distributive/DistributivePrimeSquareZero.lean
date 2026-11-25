module

public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Radicals.JacobsonQuasiRegular

@[expose] public section

universe u

namespace DartLean

/-! # Prime distributive rings: square-zero elements are singular

**Main result** (`eq_zero_of_mul_self_eq_zero`, left-handed): let `R` be a prime ring whose left
ideals form a distributive lattice, `c ∈ R` with `c² = 0`, and `b ≠ 0` with `bR ∩ r(c) = 0`
(i.e. `c b y = 0 ⟹ b y = 0`).  Then `c = 0`.  Equivalently: in a prime left distributive ring every
square-zero element is right singular.  The right-handed form is
`eq_zero_of_mul_self_eq_zero_right`.

**Corollary** (`isDomain_of_P_104_right_of_P_73_left`): a nontrivial prime ring with
distributive right ideals that is left nonsingular is a domain.  (This prime case is subsumed by
`T_101341`: prime ⟹ semiprime and reduced prime ⟹ domain, so it is not a separate rule.)

No published source is known.  The proof runs a right-chain calculus inside
the ring, localised at one maximal left ideal.  Notation (left-handed): `S = R ∖ M`.

1. *Left uniform* (`exists_mul_eq_mul_ne_zero`): if `Rx ∩ Ry = 0` then `y r x = 0` for all `r`
   (Stephenson), so primeness gives `x = 0` or `y = 0`.
2. *The left annihilators `l(x)`, `x ≠ 0`, form a chain* (`leftAnn_chain`), so
   `N = {a | ∃ x ≠ 0, a x = 0}` is a proper left ideal; fix a maximal left ideal `M ⊇ N`.  It is
   two-sided, completely prime and `S` is left Ore (`DistributiveArmendariz.SatData`), and every
   `s ∈ S` is right regular.
3. *Saturated sets form a chain* (`IsSat.subset_of_mem_of_not_mem`): call `B` saturated if
   `R B ⊆ B` and `s x ∈ B, s ∈ S ⟹ x ∈ B`.  If `x ∈ B ∖ C` then `C ⊆ B` (Stephenson: one of `α`,
   `1 - α` lies in `S`).  Examples: `l(y)`, the `S`-closure `(R d)^S` of a principal left ideal,
   and `Z d = {z | ∃ r, d r ≠ 0 ∧ z d r = 0}` (`Setting.isSat_Z`), which is also additive since
   the `l(d r)` form a chain (`Setting.add_mem_Z`).
4. *Unit invariance* (`Setting.mul_unit_mem_Z`): for `d ∈ J(R)` with `d ∉ Z d` and a unit `w`,
   `Z d · w ⊆ Z d`.  First `z d ∈ Z d` for `z ∈ Z d` (`u = 1 - d` commutes with `d`, and
   `Z (d u) = Z d`, `z ∈ Z (u d) ↔ z u ∈ Z d`).  Then `Z d ⊆ (R d)^S` (they are comparable and
   `d ∈ (R d)^S ∖ Z d`), so `s z = t d` with `t ∈ Z d` (`Setting.exists_mul_eq_mul_of_mem_Z`).
   Finally `t w⁻¹ ∈ Z (w d)`, so `s z = (t w⁻¹)(w d) ∈ Z (w d)` and `z w ∈ Z d`.
   Hence `Z d · J ⊆ Z d`.
5. *The contradiction* (`Setting.eq_zero_of_setting`).  `c ∈ J` (it lies in every completely prime
   maximal left ideal).  `c ∈ (R c)^S ∖ Z b`, so `Z b ⊆ (R c)^S ⊆ l(c)`.  If `b J ⊆ Z b` then
   `b R (J c) = 0`, so `J c = 0`, so `c R c = 0` and `c = 0`.  Otherwise `d = b j ∉ Z b` for some
   `j ∈ J`; then `d ∉ Z d ⊆ Z b`, `d ≠ 0`.  Primeness and uniformity give `0 ≠ t ∈ Z d`, and step 4
   gives `t R (j c) ⊆ (Z d) c = 0` for all `j ∈ J`, so again `J c = 0` and `c = 0`.
-/

namespace DistributivePrimeSquareZero

open DistributiveHelpers

variable {R : Type u} [Ring R]

/-! ### Uniformity and the chain of left annihilators -/

/-- A prime left distributive ring is left uniform: nonzero `x`, `y` have a common nonzero left
multiple. -/
theorem exists_mul_eq_mul_ne_zero (hd : P_104.left R) (hp : P_9 R) {x y : R} (hx : x ≠ 0)
    (hy : y ≠ 0) : ∃ p q : R, p * x = q * y ∧ p * x ≠ 0 := by
  by_contra h
  push Not at h
  have hdisj : Disjoint (Ideal.span {y} : Ideal R) (Ideal.span {x}) := by
    rw [Submodule.disjoint_def]
    intro z hzy hzx
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hzx
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hzy
    exact h p q hq.symm
  have hyx : ∀ r : R, y * r * x = 0 := by
    intro r
    rw [mul_assoc]
    apply mul_eq_zero_of_disjoint_span_mul hd
    refine hdisj.mono_right ?_
    rw [Ideal.span_singleton_le_iff_mem, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)
  rcases hp y x hyx with h' | h'
  · exact hy h'
  · exact hx h'

/-- In a prime left distributive ring the left annihilators of nonzero elements form a chain. -/
theorem leftAnn_chain (hd : P_104.left R) (hp : P_9 R) {x y : R} :
    (∀ a : R, a * x = 0 → a * y = 0) ∨ (∀ a : R, a * y = 0 → a * x = 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, hax, hay⟩, ⟨b, hby, hbx⟩⟩ := h
  obtain ⟨p, q, hpq, hne⟩ := exists_mul_eq_mul_ne_zero hd hp hay hbx
  obtain ⟨α, c, d, h1, h2⟩ := exists_stephenson hd (p * a) (q * b)
  have e1 : α * (p * (a * y)) = 0 := by
    calc α * (p * (a * y)) = α * (p * a) * y := by noncomm_ring
      _ = c * q * (b * y) := by rw [h1]; noncomm_ring
      _ = 0 := by rw [hby, mul_zero]
  have e2 : (1 - α) * (q * (b * x)) = 0 := by
    calc (1 - α) * (q * (b * x)) = (1 - α) * (q * b) * x := by noncomm_ring
      _ = d * p * (a * x) := by rw [h2]; noncomm_ring
      _ = 0 := by rw [hax, mul_zero]
  apply hne
  calc p * (a * y) = α * (p * (a * y)) + (1 - α) * (p * (a * y)) := by noncomm_ring
    _ = 0 := by rw [e1, hpq, e2, add_zero]

/-- The left zero-divisors `{a | ∃ x ≠ 0, a x = 0}` of a nontrivial prime left distributive ring
form a left ideal. -/
def zeroDivisors (hd : P_104.left R) (hp : P_9 R) [Nontrivial R] : Ideal R where
  carrier := {a | ∃ x : R, x ≠ 0 ∧ a * x = 0}
  zero_mem' := ⟨1, one_ne_zero, zero_mul 1⟩
  add_mem' {a a'} ha ha' := by
    obtain ⟨x, hx, hax⟩ := ha
    obtain ⟨x', hx', hax'⟩ := ha'
    rcases leftAnn_chain hd hp (x := x) (y := x') with h | h
    · exact ⟨x', hx', by rw [add_mul, h a hax, hax', add_zero]⟩
    · exact ⟨x, hx, by rw [add_mul, hax, h a' hax', add_zero]⟩
  smul_mem' r a ha := by
    obtain ⟨x, hx, hax⟩ := ha
    exact ⟨x, hx, by rw [smul_eq_mul, mul_assoc, hax, mul_zero]⟩

theorem zeroDivisors_ne_top (hd : P_104.left R) (hp : P_9 R) [Nontrivial R] :
    zeroDivisors hd hp ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ zeroDivisors hd hp := h ▸ Submodule.mem_top
  obtain ⟨x, hx, h1x⟩ := h1
  exact hx (by simpa using h1x)

/-! ### Saturated sets -/

/-- A set `B` closed under left multiplication and saturated with respect to `R ∖ M`. -/
structure IsSat (M : Ideal R) (B : Set R) : Prop where
  mul_left : ∀ (r : R) {x : R}, x ∈ B → r * x ∈ B
  sat : ∀ {s x : R}, s ∉ M → s * x ∈ B → x ∈ B

/-- **Saturated sets form a chain**: if `x ∈ B ∖ C` then `C ⊆ B`. -/
theorem IsSat.subset_of_mem_of_not_mem (hd : P_104.left R) {M : Ideal R} (hM1 : (1 : R) ∉ M)
    {B C : Set R} (hB : IsSat M B) (hC : IsSat M C) {x : R} (hxB : x ∈ B) (hxC : x ∉ C) :
    C ⊆ B := by
  intro y hyC
  by_contra hyB
  obtain ⟨α, c, d, h1, h2⟩ := exists_stephenson hd y x
  by_cases hα : α ∈ M
  · have h1α : 1 - α ∉ M := fun h => hM1 (by simpa using M.add_mem h hα)
    exact hxC (hC.sat h1α (h2 ▸ hC.mul_left d hyC))
  · exact hyB (hB.sat hα (h1 ▸ hB.mul_left c hxB))

/-- The `S`-closure `{x | ∃ s ∉ M, s x ∈ B}` of a set closed under left multiplication is
saturated (left Ore condition of `R ∖ M`). -/
theorem IsSat.closure {M : Ideal R} (hM : DistributiveArmendariz.SatData M) {B : Set R}
    (hB : ∀ (r : R) {x : R}, x ∈ B → r * x ∈ B) : IsSat M {x | ∃ s ∉ M, s * x ∈ B} where
  mul_left r x := by
    rintro ⟨s, hs, hsx⟩
    obtain ⟨u, v, hu, huv⟩ := hM.ore r s hs
    refine ⟨u, hu, ?_⟩
    rw [← mul_assoc, huv, mul_assoc]
    exact hB v hsx
  sat {t x} ht := by
    rintro ⟨s, hs, hsx⟩
    exact ⟨s * t, hM.mul hs ht, by rwa [mul_assoc]⟩

/-! ### The sets `Z d` -/

/-- `Z d = {z | ∃ r, d r ≠ 0 ∧ z d r = 0}`: the elements killing some nonzero element of `d R`. -/
def Z (d : R) : Set R := {z | ∃ r : R, d * r ≠ 0 ∧ z * d * r = 0}

/-- `Z (d u) = Z d` for a unit `u`. -/
theorem mem_Z_mul_unit {d z : R} (u : Rˣ) : z ∈ Z (d * u) ↔ z ∈ Z d := by
  constructor
  · rintro ⟨r, hr, hzr⟩
    exact ⟨u * r, by rwa [← mul_assoc], by rw [← mul_assoc, ← hzr]; noncomm_ring⟩
  · rintro ⟨r, hr, hzr⟩
    refine ⟨↑u⁻¹ * r, ?_, ?_⟩
    · rwa [mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul, ← mul_assoc,
        hzr]

/-- `z ∈ Z (w d) ↔ z w ∈ Z d` for a unit `w`. -/
theorem mem_Z_unit_mul {d z : R} (w : Rˣ) : z ∈ Z ((w : R) * d) ↔ z * w ∈ Z d := by
  have hne : ∀ r : R, (w : R) * d * r ≠ 0 ↔ d * r ≠ 0 := by
    intro r
    constructor
    · intro h h0; exact h (by rw [mul_assoc, h0, mul_zero])
    · intro h h0
      apply h
      calc d * r = ↑w⁻¹ * ((w : R) * d * r) := by
            rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [h0, mul_zero]
  constructor
  · rintro ⟨r, hr, hzr⟩
    exact ⟨r, (hne r).mp hr, by rw [← hzr]; noncomm_ring⟩
  · rintro ⟨r, hr, hzr⟩
    exact ⟨r, (hne r).mpr hr, by rw [← hzr]; noncomm_ring⟩

/-! ### The setting: a maximal left ideal of right-regular complement -/

/-- The data used by the main argument: a left distributive ring with a maximal left ideal `M`
(two-sided, completely prime, left Ore complement) all of whose non-members are right regular. -/
structure Setting (R : Type u) [Ring R] where
  hd : P_104.left R
  M : Ideal R
  sat : DistributiveArmendariz.SatData M
  reg : ∀ {s x : R}, s ∉ M → s * x = 0 → x = 0

namespace Setting

variable (𝓢 : Setting R)
include 𝓢

theorem isSat_leftAnn (y : R) : IsSat 𝓢.M {z | z * y = 0} where
  mul_left r x hx := by
    change r * x * y = 0
    rw [mul_assoc, show x * y = 0 from hx, mul_zero]
  sat {s x} hs hx := 𝓢.reg hs (by rw [← mul_assoc]; exact hx)

theorem isSat_Z (d : R) : IsSat 𝓢.M (Z d) where
  mul_left r x := by
    rintro ⟨t, ht, hxt⟩
    exact ⟨t, ht, by rw [mul_assoc, mul_assoc, ← mul_assoc x, hxt, mul_zero]⟩
  sat {s x} hs := by
    rintro ⟨t, ht, hxt⟩
    exact ⟨t, ht, 𝓢.reg hs (by rw [← hxt]; noncomm_ring)⟩

/-- `Z d` is closed under addition: the left annihilators `l(d r)` form a chain. -/
theorem add_mem_Z {d z z' : R} (hz : z ∈ Z d) (hz' : z' ∈ Z d) : z + z' ∈ Z d := by
  obtain ⟨r, hr, hzr⟩ := hz
  obtain ⟨r', hr', hzr'⟩ := hz'
  by_cases h : z * (d * r') = 0
  · exact ⟨r', hr', by rw [add_mul, add_mul, mul_assoc z, h, hzr', add_zero]⟩
  · have hsub := IsSat.subset_of_mem_of_not_mem 𝓢.hd 𝓢.sat.one (𝓢.isSat_leftAnn (d * r))
      (𝓢.isSat_leftAnn (d * r')) (x := z)
      (show z * (d * r) = 0 by rw [← mul_assoc]; exact hzr) h
    have hz'r : z' * (d * r) = 0 := hsub (show z' * (d * r') = 0 by rw [← mul_assoc]; exact hzr')
    exact ⟨r, hr, by rw [add_mul, add_mul, hzr, mul_assoc z', hz'r, add_zero]⟩

theorem sub_mem_Z {d z z' : R} (hz : z ∈ Z d) (hz' : z' ∈ Z d) : z - z' ∈ Z d := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  exact 𝓢.add_mem_Z hz ((𝓢.isSat_Z d).mul_left (-1) hz')

/-- For `d ∈ J(R)`: `Z d · d ⊆ Z d`. -/
theorem mul_mem_Z_self {d z : R} (hdJ : d ∈ Ring.jacobson R) (hz : z ∈ Z d) : z * d ∈ Z d := by
  have hu : IsUnit (1 - d) := isUnit_one_sub_of_mem_jacobson hdJ
  obtain ⟨u, hu⟩ := hu
  have h1 : z ∈ Z (d * u) := (mem_Z_mul_unit u).mpr hz
  have hcomm : d * (u : R) = (u : R) * d := by rw [hu]; noncomm_ring
  rw [hcomm, mem_Z_unit_mul, hu] at h1
  have : z * d = z - z * (1 - d) := by noncomm_ring
  rw [this]
  exact 𝓢.sub_mem_Z hz h1

/-- If `d ∉ Z d` then every `z ∈ Z d` has `s z = t d` with `s ∉ M` and `t ∈ Z d`. -/
theorem exists_mul_eq_mul_of_mem_Z {d z : R} (hd : d ∉ Z d) (hz : z ∈ Z d) :
    ∃ s ∉ 𝓢.M, ∃ t ∈ Z d, s * z = t * d := by
  have hB := IsSat.closure 𝓢.sat (B := {x | ∃ a : R, x = a * d})
    (fun r x ⟨a, ha⟩ => ⟨r * a, by rw [ha, mul_assoc]⟩)
  have hsub := IsSat.subset_of_mem_of_not_mem 𝓢.hd 𝓢.sat.one hB (𝓢.isSat_Z d) (x := d)
    ⟨1, 𝓢.sat.one, 1, rfl⟩ hd
  obtain ⟨s, hs, a, ha⟩ := hsub hz
  obtain ⟨r, hr, hzr⟩ := hz
  refine ⟨s, hs, a, ⟨d * r, fun h0 => hd ⟨r, hr, by rw [mul_assoc, h0]⟩, ?_⟩, ha⟩
  calc a * d * (d * r) = (s * z) * d * r := by rw [ha]; noncomm_ring
    _ = s * (z * d * r) := by noncomm_ring
    _ = 0 := by rw [hzr, mul_zero]

/-- **Unit invariance.** For `d ∈ J(R)` with `d ∉ Z d` and a unit `w`, `Z d · w ⊆ Z d`. -/
theorem mul_unit_mem_Z {d z : R} (hdJ : d ∈ Ring.jacobson R) (hd : d ∉ Z d) (w : Rˣ)
    (hz : z ∈ Z d) : z * w ∈ Z d := by
  obtain ⟨s, hs, t, ht, hst⟩ := 𝓢.exists_mul_eq_mul_of_mem_Z hd hz
  have hwdJ : (w : R) * d ∈ Ring.jacobson R := Ideal.mul_mem_left _ _ hdJ
  have ht' : t * ↑w⁻¹ ∈ Z ((w : R) * d) := by
    rw [mem_Z_unit_mul, mul_assoc, Units.inv_mul, mul_one]; exact ht
  have h := 𝓢.mul_mem_Z_self hwdJ ht'
  have heq : t * ↑w⁻¹ * ((w : R) * d) = s * z := by
    rw [hst, mul_assoc, ← mul_assoc (↑w⁻¹ : R), Units.inv_mul, one_mul]
  rw [heq] at h
  exact (mem_Z_unit_mul w).mp ((𝓢.isSat_Z _).sat hs h)

/-- `Z d · J(R) ⊆ Z d` for `d ∈ J(R)` with `d ∉ Z d`. -/
theorem mul_mem_Z_of_mem_jacobson {d z j : R} (hdJ : d ∈ Ring.jacobson R) (hd : d ∉ Z d)
    (hj : j ∈ Ring.jacobson R) (hz : z ∈ Z d) : z * j ∈ Z d := by
  obtain ⟨w, hw⟩ : IsUnit (1 + j) := by
    simpa using isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).neg_mem hj)
  have h := 𝓢.mul_unit_mem_Z hdJ hd w hz
  rw [hw] at h
  have : z * j = z * (1 + j) - z := by noncomm_ring
  rw [this]
  exact 𝓢.sub_mem_Z h hz

/-- **The main argument** (prime case), inside a `Setting`. -/
theorem eq_zero_of_setting (hp : P_9 R) {b c : R} (hc : c * c = 0) (hb : b ≠ 0)
    (hbc : ∀ y : R, c * b * y = 0 → b * y = 0) (hcJ : c ∈ Ring.jacobson R) : c = 0 := by
  by_contra hc0
  -- `J c = 0` forces `c = 0`.
  have key : (∀ j ∈ Ring.jacobson R, j * c = 0) → False := by
    intro h
    rcases hp c c (fun a => h _ (Ideal.mul_mem_right a _ hcJ)) with h' | h' <;> exact hc0 h'
  -- `Z b ⊆ l(c)`.
  have hZb : ∀ z ∈ Z b, z * c = 0 := by
    have hB := IsSat.closure 𝓢.sat (B := {x | ∃ a : R, x = a * c})
      (fun r x ⟨a, ha⟩ => ⟨r * a, by rw [ha, mul_assoc]⟩)
    have hcZ : c ∉ Z b := by
      rintro ⟨r, hr, hcr⟩
      exact hr (hbc r hcr)
    have hsub := IsSat.subset_of_mem_of_not_mem 𝓢.hd 𝓢.sat.one hB (𝓢.isSat_Z b) (x := c)
      ⟨1, 𝓢.sat.one, 1, rfl⟩ hcZ
    intro z hz
    obtain ⟨s, hs, a, ha⟩ := hsub hz
    exact 𝓢.reg hs (by rw [← mul_assoc, ha, mul_assoc, hc, mul_zero])
  -- Some `j ∈ J` has `b j ∉ Z b`.
  obtain ⟨j, hj, hbj⟩ : ∃ j ∈ Ring.jacobson R, b * j ∉ Z b := by
    by_contra h
    push Not at h
    apply key
    intro j hj
    rcases hp b (j * c) (fun a => by
      have := hZb _ (h (a * j) (Ideal.mul_mem_left _ a hj))
      rw [← this]; noncomm_ring) with h' | h'
    · exact absurd h' hb
    · exact h'
  set d := b * j with hd_def
  have hdJ : d ∈ Ring.jacobson R := Ideal.mul_mem_left _ b hj
  have hZd : ∀ z ∈ Z d, z ∈ Z b := by
    rintro z ⟨r, hr, hzr⟩
    exact ⟨j * r, by rwa [← mul_assoc], by rw [← hzr, hd_def]; noncomm_ring⟩
  have hdd : d ∉ Z d := fun h => hbj (hZd d h)
  have hd0 : d ≠ 0 := by
    rintro h
    apply hbj
    rw [h]
    exact ⟨1, by rwa [mul_one], by rw [zero_mul, zero_mul]⟩
  -- A nonzero `t ∈ Z d`.
  obtain ⟨x, hx⟩ : ∃ x : R, d * x * c ≠ 0 := by
    by_contra h
    push Not at h
    rcases hp d c h with h' | h'
    · exact hd0 h'
    · exact hc0 h'
  have hdx : d * x ≠ 0 := fun h => hx (by rw [h, zero_mul])
  obtain ⟨p, q, hpq, hp0⟩ := exists_mul_eq_mul_ne_zero 𝓢.hd hp hdx hc0
  have ht : p ∈ Z d := ⟨x * c, by rwa [← mul_assoc], by
    rw [mul_assoc p, ← mul_assoc d, ← mul_assoc p, hpq, mul_assoc, hc, mul_zero]⟩
  have hpne : p ≠ 0 := fun h => hp0 (by rw [h, zero_mul])
  apply key
  intro j' hj'
  rcases hp p (j' * c) (fun a => by
    have := hZb _ (hZd _ (𝓢.mul_mem_Z_of_mem_jacobson hdJ hdd (Ideal.mul_mem_left _ a hj') ht))
    rw [← this]; noncomm_ring) with h' | h'
  · exact absurd h' hpne
  · exact h'

end Setting

/-! ### The theorems -/

/-- **Prime square-zero lemma (left-handed).** In a prime ring with distributive left ideals,
if `c² = 0` and `b ≠ 0` satisfies `c b y = 0 ⟹ b y = 0` (i.e. `bR ∩ r(c) = 0`), then `c = 0`. -/
theorem eq_zero_of_mul_self_eq_zero (hd : P_104.left R) (hp : P_9 R) {b c : R} (hc : c * c = 0)
    (hb : b ≠ 0) (hbc : ∀ y : R, c * b * y = 0 → b * y = 0) : c = 0 := by
  have : Nontrivial R := ⟨⟨b, 0, hb⟩⟩
  obtain ⟨M, hM, hNM⟩ := Ideal.exists_le_maximal _ (zeroDivisors_ne_top hd hp)
  have hsat := DistributiveArmendariz.satData hd hM
  let 𝓢 : Setting R := ⟨hd, M, hsat, fun {s x} hs hsx => by
    by_contra hx
    exact hs (hNM ⟨x, hx, hsx⟩)⟩
  have hcJ : c ∈ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro M' hM'
    by_contra h
    exact (DistributiveArmendariz.satData hd hM').mul h h (by rw [hc]; exact M'.zero_mem)
  exact 𝓢.eq_zero_of_setting hp hc hb hbc hcJ

/-- **Prime square-zero lemma (right-handed).** In a prime ring with distributive right ideals,
if `c² = 0` and `b ≠ 0` satisfies `y b c = 0 ⟹ y b = 0` (i.e. `Rb ∩ l(c) = 0`), then `c = 0`.
Equivalently, every square-zero element is left singular. -/
theorem eq_zero_of_mul_self_eq_zero_right (hd : P_104.right R) (hp : P_9 R) {b c : R}
    (hc : c * c = 0) (hb : b ≠ 0) (hbc : ∀ y : R, y * b * c = 0 → y * b = 0) : c = 0 := by
  have h := eq_zero_of_mul_self_eq_zero (R := Rᵐᵒᵖ) hd (P_9.symmetric hp)
    (b := MulOpposite.op b) (c := MulOpposite.op c)
    (by rw [← MulOpposite.op_mul, hc, MulOpposite.op_zero])
    (by simpa using hb)
    (fun y hy => by
      have := hbc y.unop (by
        have := congrArg MulOpposite.unop hy
        simpa [mul_assoc] using this)
      apply MulOpposite.unop_injective
      simpa using this)
  simpa using h

/-- A left nonsingular element: if `c ≠ 0`, some `b ≠ 0` has `Rb ∩ l(c) = 0`. -/
theorem exists_of_isLeftNonsingular (h73 : P_73.left R) {c : R} (hc : c ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∀ y : R, y * b * c = 0 → y * b = 0 := by
  have hne : ¬ IsEssential (leftAnnihilator {c}) := fun h => hc (h73 c h)
  simp only [IsEssential, not_forall, not_not, exists_prop] at hne
  obtain ⟨K, hK, hKc⟩ := hne
  obtain ⟨b, hbK, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨b, hb, fun y hy => ?_⟩
  have hmem : y * b ∈ leftAnnihilator {c} ⊓ K :=
    ⟨by simpa using hy, by simpa [smul_eq_mul] using K.smul_mem y hbK⟩
  rw [hKc] at hmem
  exact hmem

/-- **Prime case of `T_101341`**: a nontrivial prime ring with distributive right ideals that is
left nonsingular is a domain.  (Subsumed by `T_101341`, so not a separate rule.) -/
theorem isDomain_of_P_104_right_of_P_73_left [Nontrivial R] (hp : P_9 R) (hd : P_104.right R)
    (h73 : P_73.left R) : IsDomain R := by
  have : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    obtain ⟨x, hx⟩ : ∃ x : R, b * x * a ≠ 0 := by
      by_contra h'
      push Not at h'
      rcases hp b a h' with h'' | h''
      · exact hb h''
      · exact ha h''
    have hc : b * x * a * (b * x * a) = 0 := by
      rw [show b * x * a * (b * x * a) = b * x * (a * b) * x * a by noncomm_ring, hab]
      noncomm_ring
    obtain ⟨b', hb', hbc⟩ := exists_of_isLeftNonsingular h73 hx
    exact hx (eq_zero_of_mul_self_eq_zero_right hd hp hc hb' hbc)
  exact NoZeroDivisors.to_isDomain R

end DistributivePrimeSquareZero

end DartLean
