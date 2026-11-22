module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Radicals.CampsDicksWF
public import DartLean.Slop.ChainConditions.PFSymmetry

@[expose] public section

universe u

namespace DartLean

/-! # `T_100615` — commutative ∧ ACC on annihilators ∧ co-Hopfian ⟹ Kasch

**Strengthened.**  The hypotheses `commutative ∧ Noetherian ∧ co-Hopfian ⟹ Kasch` are weakened: the proof
only needs ACC on annihilators (`P_89`) in place of Noetherian; this is Faith's theorem as stated
in T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer 1999, Theorem (8.31)(2): for a
commutative ring `R` with ACC on annihilator ideals, the total ring of quotients `Q(R)` is a
(semilocal) Kasch ring.  A co-Hopfian commutative ring (every non-zero-divisor is a unit) is its
own total ring of quotients, so the rule is the case `Q(R) = R`.

**Proof** (Lam's argument, formalized directly on `R`).
1. Among the element annihilators `ann(b)`, `b ≠ 0`, every one lies below a maximal one
   (`CampsDicks.wellFounded_lAnn_gt`), and the maximal ones are prime.
2. There are only finitely many maximal ones: for distinct `P_k = ann(b_k)` the annihilators
   `ann(ann(b_0, …, b_{n-1}))` ascend, so for some `n` the ideal `ann(b_0, …, b_{n-1})` is
   contained in `P_n`; then `P_0 ⋯ P_{n-1} ⊆ P_n` and primality gives `P_k = P_n`, `k < n`.
3. If `𝔪` is maximal, every `x ∈ 𝔪` is a non-unit, hence (co-Hopfian) a zero-divisor, hence in
   one of the finitely many maximal `P`.  Prime avoidance gives `𝔪 ⊆ P = ann(b)`, so `𝔪 = ann(b)`,
   and `R ⧸ 𝔪 ≅ R b` is a minimal ideal (`p81_left_of_forall_isMaximal_ann`).

Since `R` is commutative the sides are immaterial: `T_100615` matches the LOG row (side `2`), and
`T_100615_right` is its mirror.
-/

namespace KaschCoHopfian

open CampsDicks

variable {R : Type u} [CommRing R]

/-- `b ≠ 0` has a maximal annihilator among the annihilators of nonzero elements. -/
def IsMaxAnn (b : R) : Prop := b ≠ 0 ∧ ∀ c : R, c ≠ 0 → ¬ lAnn b < lAnn c

/-- Under ACC on annihilators every `ann(a)`, `a ≠ 0`, lies below a maximal element annihilator. -/
theorem exists_isMaxAnn (h89 : P_89.left R) {a : R} (ha : a ≠ 0) :
    ∃ b, IsMaxAnn b ∧ lAnn a ≤ lAnn b := by
  obtain ⟨b, ⟨hb0, hab⟩, hmin⟩ := (wellFounded_lAnn_gt h89).has_min
    {b : R | b ≠ 0 ∧ lAnn a ≤ lAnn b} ⟨a, ha, le_rfl⟩
  exact ⟨b, ⟨hb0, fun c hc hlt => hmin c ⟨hc, hab.trans hlt.le⟩ hlt⟩, hab⟩

/-- A maximal element annihilator is prime. -/
theorem isPrime_of_isMaxAnn {b : R} (hb : IsMaxAnn b) : Ideal.IsPrime (lAnn b) := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop => hb.1 ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : R) ∈ lAnn b := htop ▸ Submodule.mem_top
    simpa using mem_lAnn.mp h1
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hxb : x * b ≠ 0 := fun h => hx (mem_lAnn.mpr (by rw [mul_comm] at h ⊢; exact h))
  have hle : lAnn b ≤ lAnn (x * b) := fun z hz => by
    rw [mem_lAnn] at hz ⊢
    rw [mul_left_comm, hz, mul_zero]
  have heq : lAnn b = lAnn (x * b) := hle.eq_of_not_lt (hb.2 _ hxb)
  apply hy
  rw [heq, mem_lAnn, ← mul_assoc, mul_comm y x]
  exact mem_lAnn.mp hxy

/-- The set of maximal element annihilators. -/
def maxAnnSet (R : Type u) [CommRing R] : Set (Ideal R) := {P | ∃ b, IsMaxAnn b ∧ P = lAnn b}

/-- Under ACC on annihilators there are only finitely many maximal element annihilators. -/
theorem maxAnnSet_finite (h89 : P_89.left R) : (maxAnnSet R).Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  have hex : ∀ n, ∃ b, IsMaxAnn b ∧ (e n : Ideal R) = lAnn b := fun n => (e n).property
  choose b hb hbe using hex
  -- `B n = {b_k | k < n}` and `I n = ann (B n)`.
  let B : ℕ → Set R := fun n => {x | ∃ k < n, x = b k}
  let I : ℕ → Ideal R := fun n => leftAnnihilator (B n)
  have hBmono : ∀ n, B n ⊆ B (n + 1) := fun n x ⟨k, hk, hx⟩ => ⟨k, by omega, hx⟩
  obtain ⟨n, hn⟩ := h89 (fun n => ((leftAnnihilator (I n : Set R) : Ideal R) : Set R))
    (fun n => ⟨I n, rfl⟩)
    (fun n => (leftAnnihilator_antitone (leftAnnihilator_antitone (hBmono n) :
      I (n + 1) ≤ I n) : _))
  -- `I n ≤ I (n + 1)`, since `B (n + 1) ⊆ ann (I (n + 1)) ⊆ ann (I n)`.
  have hI : I n ≤ lAnn (b n) := by
    intro r hr
    have hbmem : b n ∈ leftAnnihilator (I (n + 1) : Set R) := fun s hs => by
      rw [mul_comm]; exact hs _ ⟨n, Nat.lt_succ_self n, rfl⟩
    have := hn hbmem r hr
    rw [mem_lAnn, mul_comm]; exact this
  have hprod : (Finset.range n).prod (fun k => lAnn (b k)) ≤ lAnn (b n) := by
    refine le_trans (fun x hx => ?_) hI
    change ∀ y ∈ B n, x * y = 0
    rintro y ⟨k, hk, rfl⟩
    have hxk : x ∈ lAnn (b k) :=
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_range.mpr hk))) hx
    exact mem_lAnn.mp hxk
  obtain ⟨k, hk, hkn⟩ := ((isPrime_of_isMaxAnn (hb n)).prod_le).mp hprod
  have heq : lAnn (b k) = lAnn (b n) := hkn.eq_of_not_lt ((hb k).2 _ (hb n).1)
  have : e k = e n := Subtype.ext (by rw [hbe, hbe, heq])
  exact absurd (e.injective this) (by simp at hk; omega)

/-- **Core of T_100615.**  In a commutative ring with ACC on annihilators in which every
non-zero-divisor is a unit, every maximal ideal is the annihilator of a nonzero element. -/
theorem exists_ann_of_isMaximal (h89 : P_89.left R) (h83 : P_83.left R) {m : Ideal R}
    (hm : m.IsMaximal) : ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0 := by
  have hcover : (m : Set R) ⊆ ⋃ P ∈ maxAnnSet R, (id P : Set R) := by
    intro x hx
    have hnu : ¬ IsUnit x := fun hu => hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
    have hzd : ¬ ∀ y : R, y * x = 0 → y = 0 := fun h => hnu (h83 x h)
    push Not at hzd
    obtain ⟨y, hyx, hy0⟩ := hzd
    obtain ⟨b, hb, hle⟩ := exists_isMaxAnn h89 hy0
    refine Set.mem_biUnion (x := lAnn b) ⟨b, hb, rfl⟩ (hle (mem_lAnn.mpr ?_))
    rw [mul_comm]; exact hyx
  obtain ⟨P, ⟨b, hb, rfl⟩, hmP⟩ :=
    (Ideal.subset_union_prime_finite (maxAnnSet_finite h89) (f := id) ⊥ ⊥
      (fun P ⟨b, hb, hP⟩ _ _ => hP ▸ isPrime_of_isMaxAnn hb)).mp hcover
  refine ⟨b, hb.1, fun x hx => mem_lAnn.mp (hmP hx)⟩

end KaschCoHopfian

variable {R : Type u} [Ring R]

/-- **T_100615** (matching `T_100615/LOG.yaml`, side codes `0:1 ∧ 2:89 ∧ 2:83 ⟹ 2:81`):
*commutative ∧ ACC on annihilators ∧ co-Hopfian ⟹ Kasch.* -/
@[dart_ring_theorem]
theorem T_100615 : P_1 R ∧ P_89.left R ∧ P_83.left R → P_81.left R := by
  rintro ⟨h1, h89, h83⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact p81_left_of_forall_isMaximal_ann fun m hm =>
    KaschCoHopfian.exists_ann_of_isMaximal h89 h83 hm

/-- **T_100615, mirror** (side codes `0:1 ∧ 3:89 ∧ 3:83 ⟹ 3:81`). -/
theorem T_100615_right : P_1 R ∧ P_89.right R ∧ P_83.right R → P_81.right R := by
  rintro ⟨h1, h89, h83⟩
  exact T_100615 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_1).mp h1, h89, h83⟩

end DartLean
