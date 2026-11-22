module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.Divisibility.BeauregardPRI
public import DartLean.Slop.RingProperties.P_66.Meta
public import DartLean.Slop.Annihilators.PIRNilDomain

@[expose] public section

/-! # Left principal ideal rings with distributive right ideals (T_100829)

A left PIR `R` whose lattice of right ideals is distributive is a right PIR.  This is the general
form of T_100824 (the domain case); the route replaces Tuganbaev's structure theorem
(*Semidistributive Modules and Rings*, 1998, Thm 9.18(1)) by elementary arguments.

* `exists_stephenson_right`: Stephenson's criterion for right ideals,
  `u α = v c ∧ v (1 - α) = u d`.
* `P_104_left_of_surjective` / `P_104_right_of_surjective`: distributivity passes to factor rings.
* `noZeroDivisors_of_prime`: a prime left PIR with distributive right ideals is a domain.  It is
  right uniform (the largest right ideal disjoint from `yR` is two-sided), so the left zero-divisors
  `Z = {c | ∃ b ≠ 0, c b = 0}` form a two-sided ideal; `Z = R z` with `z b = 0` gives `z R b = 0`.
* `P_33_of`: such a ring is NI.  Its largest nilpotent ideal is a finite intersection of primes
  (`PIRSemiprimeSplit.exists_prime_split`), which are completely prime by the previous item.
* `isUnit_of_notMem`: in a factor `T` with a nonzero nilpotent completely prime ideal `N = T n`,
  every `a ∉ N` is a unit.  Stephenson's criterion and `PIRNilDomain.mem_of_mul_mem` give
  `s ∉ N ⟹ s n ∉ N²`, then that `n s = d n` forces `d` to be invertible modulo `N`, and finally a
  left inverse of `a` modulo `N`.
* `isPrincipalIdealRing_op_of_local`: a local ring with nilpotent maximal ideal and distributive
  right ideals is a right PIR (`x ∈ Nᵏ ∖ Nᵏ⁺¹` generates `Nᵏ` as a right ideal).
* `P_66_right_of_P_66_left_of_P_104_right`: the theorem, via the NI decomposition
  `PIRNIDecomposition.exists_decomposition`; factors with zero completely prime ideal are domains,
  handled by the mirrored Beauregard machinery of `BeauregardPRI` (T_100824).
-/

universe u

namespace DartLean.PIRDistributive

open _root_.Ideal

section General

variable {R : Type u} [Ring R]

/-- **Stephenson's criterion** for right ideals: in a ring with distributive right ideals, for all
`u v` there is `α` with `u α ∈ v R` and `v (1 - α) ∈ u R`. -/
theorem exists_stephenson_right (hd : P_104.right R) (u v : R) :
    ∃ α c d : R, u * α = v * c ∧ v * (1 - α) = u * d := by
  obtain ⟨α, c, d, h1, h2⟩ :=
    DistributiveHelpers.exists_stephenson (R := Rᵐᵒᵖ) hd (MulOpposite.op u) (MulOpposite.op v)
  refine ⟨α.unop, c.unop, d.unop, ?_, ?_⟩
  · simpa using congrArg MulOpposite.unop h1
  · simpa using congrArg MulOpposite.unop h2

/-- Left distributivity passes along a surjective ring homomorphism. -/
theorem P_104_left_of_surjective {T : Type u} [Ring T] (f : R →+* T)
    (hf : Function.Surjective f) (h : P_104.left R) : P_104.left T := by
  have hsup : ∀ J K : Ideal T, (J ⊔ K).comap f = J.comap f ⊔ K.comap f := by
    intro J K
    refine le_antisymm (fun x hx => ?_)
      (sup_le (Ideal.comap_mono le_sup_left) (Ideal.comap_mono le_sup_right))
    obtain ⟨j, hj, k, hk, hjk⟩ := Submodule.mem_sup.mp (Ideal.mem_comap.mp hx)
    obtain ⟨j', rfl⟩ := hf j
    have hk' : x - j' ∈ K.comap f := by
      rw [Ideal.mem_comap, map_sub, ← hjk, add_sub_cancel_left]
      exact hk
    have := Submodule.add_mem_sup (show j' ∈ J.comap f from hj) hk'
    rwa [add_sub_cancel] at this
  intro I J K
  apply Ideal.comap_injective_of_surjective f hf
  rw [Ideal.comap_inf, hsup, h (I.comap f) (J.comap f) (K.comap f), hsup, Ideal.comap_inf,
    Ideal.comap_inf]

/-- Right distributivity passes along a surjective ring homomorphism. -/
theorem P_104_right_of_surjective {T : Type u} [Ring T] (f : R →+* T)
    (hf : Function.Surjective f) (h : P_104.right R) : P_104.right T :=
  P_104_left_of_surjective (R := Rᵐᵒᵖ) (RingHom.op f)
    (fun y => ⟨MulOpposite.op (hf y.unop).choose, by
      apply MulOpposite.unop_injective
      simp [(hf y.unop).choose_spec]⟩) h

/-- **Prime case.**  A prime left principal ideal ring whose right ideals form a distributive
lattice is a domain. -/
theorem noZeroDivisors_of_prime [IsPrincipalIdealRing R] [Nontrivial R] (hd : P_104.right R)
    (hprime : ∀ x y : R, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0) :
    ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
  -- Right uniformity: nonzero principal right ideals meet.
  have huni : ∀ x y : R, x ≠ 0 → y ≠ 0 → ∃ s t : R, x * s = y * t ∧ x * s ≠ 0 := by
    intro x y hx hy
    by_contra hcon
    push Not at hcon
    let L : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op y}
    let C := DistributiveHelpers.disjointCompl hd L
    have := DistributiveHelpers.disjointCompl_isTwoSided hd L
    have hxC : MulOpposite.op x ∈ C := by
      rw [DistributiveHelpers.mem_disjointCompl, Submodule.disjoint_def]
      intro z hz hzL
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hzL
      have h1 : x * s.unop = y * t.unop := by
        have := congrArg MulOpposite.unop ht
        simp only [MulOpposite.unop_mul, MulOpposite.unop_op] at this
        exact this.symm
      apply MulOpposite.unop_injective
      simp [hcon _ _ h1]
    have hdis := Submodule.disjoint_def.mp (DistributiveHelpers.disjoint_disjointCompl hd L)
    have hyx : ∀ r, y * r * x = 0 := by
      intro r
      have hc : MulOpposite.op x * MulOpposite.op r ∈ C := C.mul_mem_right _ hxC
      have h0 := hdis _ (C.mul_mem_right (MulOpposite.op y) hc)
        (L.mul_mem_left _ (Ideal.subset_span rfl))
      have := congrArg MulOpposite.unop h0
      simpa [mul_assoc] using this
    rcases hprime y x hyx with h | h
    · exact hy h
    · exact hx h
  -- The left zero-divisors form a left ideal.
  let Z : Ideal R :=
    { carrier := {c | ∃ b, b ≠ 0 ∧ c * b = 0}
      zero_mem' := ⟨1, one_ne_zero, zero_mul 1⟩
      add_mem' := by
        rintro c d ⟨b, hb, hcb⟩ ⟨b', hb', hdb⟩
        obtain ⟨s, t, hst, hne⟩ := huni b b' hb hb'
        refine ⟨b * s, hne, ?_⟩
        have e1 : c * (b * s) = 0 := by rw [← mul_assoc, hcb, zero_mul]
        have e2 : d * (b * s) = 0 := by rw [hst, ← mul_assoc, hdb, zero_mul]
        rw [add_mul, e1, e2, add_zero]
      smul_mem' := by
        rintro r c ⟨b, hb, hcb⟩
        exact ⟨b, hb, by rw [smul_eq_mul, mul_assoc, hcb, mul_zero]⟩ }
  have hZmem : ∀ c, c ∈ Z ↔ ∃ b, b ≠ 0 ∧ c * b = 0 := fun c => Iff.rfl
  -- It is closed under right multiplication (uniformity).
  have hZr : ∀ c ∈ Z, ∀ s, c * s ∈ Z := by
    intro c hc s
    obtain ⟨b, hb, hcb⟩ := (hZmem c).mp hc
    by_cases hs : s = 0
    · rw [hs, mul_zero]; exact Z.zero_mem
    obtain ⟨p, q, hpq, hne⟩ := huni s b hs hb
    refine (hZmem _).mpr ⟨p, fun hp => hne (by rw [hp, mul_zero]), ?_⟩
    rw [mul_assoc, hpq, ← mul_assoc, hcb, zero_mul]
  -- `Z = R z` and `z b = 0` give `z R b = 0`, so `Z = 0`.
  obtain ⟨z, hz⟩ := (IsPrincipalIdealRing.principal Z).principal
  have hzZ : z ∈ Z := by rw [hz]; exact Submodule.mem_span_singleton_self z
  obtain ⟨b, hb, hzb⟩ := (hZmem z).mp hzZ
  have hz0 : z = 0 := by
    refine (hprime z b fun r => ?_).resolve_right hb
    have : z * r ∈ Z := hZr z hzZ r
    rw [hz] at this
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp this
    rw [← hw, mul_assoc, hzb, mul_zero]
  intro a c hac
  by_cases hc : c = 0
  · exact Or.inr hc
  left
  have : a ∈ Z := (hZmem a).mpr ⟨c, hc, hac⟩
  rw [hz, hz0] at this
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp this
  rw [← hw, mul_zero]

/-- **NI.**  A left principal ideal ring whose right ideals form a distributive lattice is NI:
each prime over the largest nilpotent ideal is completely prime (`noZeroDivisors_of_prime`). -/
theorem P_33_of [IsPrincipalIdealRing R] [Nontrivial R] (hd : P_104.right R) : P_33 R := by
  obtain ⟨W, hW2, ⟨k, hk⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := R)
  have := hW2
  have hWnil : ∀ a ∈ W, IsNilpotent a := fun a ha =>
    ⟨k, by have := Ideal.pow_mem_pow ha k; rwa [hk, Submodule.mem_bot] at this⟩
  have hWtop : W ≠ ⊤ := fun h => not_isNilpotent_one (hWnil 1 (h ▸ Submodule.mem_top))
  obtain ⟨m, P, hP2, -, hPtop, hPprime, -, hPinf⟩ :=
    PIRSemiprimeSplit.exists_prime_split W hWtop hsemi
  have hcp : ∀ i, ∀ a b, a * b ∈ P i → a ∈ P i ∨ b ∈ P i := by
    intro i a b hab
    have := hP2 i
    have : Nontrivial (R ⧸ P i) := Ideal.Quotient.nontrivial_iff.mpr (hPtop i)
    have := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (P i)) Ideal.Quotient.mk_surjective
    have hdq : P_104.right (R ⧸ P i) :=
      P_104_right_of_surjective (Ideal.Quotient.mk (P i)) Ideal.Quotient.mk_surjective hd
    have hpq : ∀ x y : R ⧸ P i, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
      intro x y h
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [Ideal.Quotient.eq_zero_iff_mem]
      refine hPprime i x y fun r => ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
      exact h _
    have := noZeroDivisors_of_prime hdq hpq (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b)
      (by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hab)
    simpa only [Ideal.Quotient.eq_zero_iff_mem] using this
  have hnilW : ∀ a, IsNilpotent a → a ∈ W := by
    rintro a ⟨n, hn⟩
    rw [← hPinf]
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    have key : ∀ n, a ^ n ∈ P i → a ∈ P i := by
      intro n
      induction n with
      | zero =>
        intro h
        rw [pow_zero] at h
        exact ((hPtop i) ((Ideal.eq_top_iff_one _).mpr h)).elim
      | succ n ih =>
        intro h
        rw [pow_succ] at h
        exact (hcp i _ _ h).elim ih id
    exact key n (hn ▸ (P i).zero_mem)
  exact ⟨fun a b ha hb => hWnil _ (W.add_mem (hnilW a ha) (hnilW b hb)),
    fun a r ha => hWnil _ (W.mul_mem_left r (hnilW a ha)),
    fun a r ha => hWnil _ (W.mul_mem_right r (hnilW a ha))⟩

end General

section Local

variable {T : Type u} [Ring T] (N : Ideal T) [N.IsTwoSided]

omit [N.IsTwoSided] in
/-- Modulo a completely prime ideal, a one-sided inverse is two-sided. -/
theorem mul_sub_one_mem_symm (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N)
    (hN1 : (1 : T) ∉ N) {x y : T} (h : x * y - 1 ∈ N) : y * x - 1 ∈ N := by
  have hy : y ∉ N := fun hy => hN1 (by
    have := sub_mem (N.mul_mem_left x hy) h
    rwa [sub_sub_cancel] at this)
  have : (y * x - 1) * y ∈ N := by
    have e : (y * x - 1) * y = y * (x * y - 1) := by noncomm_ring
    rw [e]
    exact N.mul_mem_left y h
  exact (hdom _ _ this).resolve_right hy

/-- **The local case.**  In a left principal ideal ring with distributive right ideals, a nonzero
nilpotent completely prime ideal `N` is the set of non-units. -/
theorem isUnit_of_notMem [IsPrincipalIdealRing T] (hd : P_104.right T)
    (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) {t : ℕ} (ht : N ^ t = ⊥) (hN : N ≠ ⊥)
    (hN1 : (1 : T) ∉ N) {a : T} (ha : a ∉ N) : IsUnit a := by
  have htop : N ^ (t + 1) = ⊥ := eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ t)).trans ht.le)
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal N).principal
  have hmemN : ∀ x, x ∈ N ↔ ∃ a, a * n = x := fun x => by
    rw [hn]; exact Ideal.mem_span_singleton'
  have hnN : n ∈ N := (hmemN n).mpr ⟨1, one_mul n⟩
  have S1 : ∀ s, s ∉ N → ∀ y ∈ N, y * s ∈ N ^ 2 → y ∈ N ^ 2 := fun s hs y hy h =>
    PIRNilDomain.mem_of_mul_mem N hdom 1 s hs y (by rwa [Submodule.pow_one]) h
  have hmul2 : ∀ x y, x ∈ N → y ∈ N → x * y ∈ N ^ 2 := fun x y hx hy =>
    PIRNilDomain.mul_mem_pow N (i := 1) (j := 1) (by rwa [Submodule.pow_one])
      (by rwa [Submodule.pow_one])
  -- `n ∉ N²`.
  have hn2 : n ∉ N ^ 2 := by
    intro h
    have hle : N ≤ N ^ 2 := fun x hx => by
      obtain ⟨a, rfl⟩ := (hmemN x).mp hx
      exact (N ^ 2).mul_mem_left a h
    have hall : ∀ j, N ≤ N ^ (j + 1) := by
      intro j
      induction j with
      | zero => rw [zero_add, Submodule.pow_one]
      | succ j ih =>
        calc N ≤ N ^ 2 := hle
          _ = N ^ 1 * N := Submodule.pow_succ (n := 1) N
          _ ≤ N ^ (j + 1) * N := Ideal.mul_mono_left (by rw [Submodule.pow_one]; exact ih)
          _ = N ^ (j + 1 + 1) := (Submodule.pow_succ (n := j + 1) N).symm
    exact hN (eq_bot_iff.mpr ((hall t).trans htop.le))
  have h1sub : ∀ α : T, α ∈ N → 1 - α ∉ N := fun α hα h =>
    hN1 (by have := add_mem h hα; rwa [sub_add_cancel] at this)
  -- **D1**: `s ∉ N ⟹ s n ∉ N²`.
  have D1 : ∀ s, s ∉ N → s * n ∉ N ^ 2 := by
    intro s hs hsn
    have hsN : ∀ u, s * (u * n) ∈ N ^ 2 := by
      intro u
      obtain ⟨α, c, d, h1, h2⟩ := exists_stephenson_right hd (u * n) n
      have hun : s * (u * n) ∈ N := N.mul_mem_left _ (N.mul_mem_left u hnN)
      by_cases hα : α ∈ N
      · have hdN : d ∉ N := by
          intro hdN
          have : n * (1 - α) ∈ N ^ 2 := h2 ▸ hmul2 _ _ (N.mul_mem_left u hnN) hdN
          exact hn2 (S1 _ (h1sub α hα) n hnN this)
        refine S1 d hdN _ hun ?_
        have e : s * (u * n) * d = s * n * (1 - α) := by
          rw [mul_assoc, ← h2, ← mul_assoc]
        rw [e]
        exact (N ^ 2).mul_mem_right _ hsn
      · refine S1 α hα _ hun ?_
        have e : s * (u * n) * α = s * n * c := by
          rw [mul_assoc, h1, ← mul_assoc]
        rw [e]
        exact (N ^ 2).mul_mem_right _ hsn
    obtain ⟨α, c, d, h1, h2⟩ := exists_stephenson_right hd n s
    by_cases hα : α ∈ N
    · have : s * (1 - α) ∈ N := h2 ▸ N.mul_mem_right d hnN
      rcases hdom _ _ this with h | h
      · exact hs h
      · exact h1sub α hα h
    · have hcN : c ∈ N := (hdom s c (h1 ▸ N.mul_mem_right α hnN)).resolve_left hs
      obtain ⟨u, rfl⟩ := (hmemN c).mp hcN
      have : n * α ∈ N ^ 2 := by rw [h1]; exact hsN u
      exact hn2 (S1 α hα n hnN this)
  -- **D2**: `s ∉ N`, `n s = d n` ⟹ `d` has a left inverse modulo `N`.
  have D2 : ∀ s, s ∉ N → ∀ d, n * s = d * n → ∃ c, c * d - 1 ∈ N := by
    intro s hs d hsd
    obtain ⟨y, hy, hny⟩ := PIRNilDomain.exists_eq_mul_right N hdom htop hs (k := 1) one_pos
      (c := n) (by rwa [Submodule.pow_one])
    rw [Submodule.pow_one] at hy
    obtain ⟨c, rfl⟩ := (hmemN y).mp hy
    refine ⟨c, ?_⟩
    by_contra hc
    have e : (c * d - 1) * n = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← hsd, ← mul_assoc, ← hny, sub_self]
    exact D1 _ hc (e ▸ (N ^ 2).zero_mem)
  have hσ : ∀ s, ∃ d', n * s = d' * n := fun s => by
    obtain ⟨d', h⟩ := (hmemN _).mp (N.mul_mem_right s hnN)
    exact ⟨d', h.symm⟩
  have hker : ∀ x, x * n = 0 → x ∈ N := fun x hx => by
    by_contra h
    exact D1 x h (hx ▸ (N ^ 2).zero_mem)
  -- **D**: every `a ∉ N` has a left inverse modulo `N`.
  have D : ∀ a, a ∉ N → ∃ b, b * a - 1 ∈ N := by
    intro a ha
    have han : a * n ∉ N ^ 2 := D1 a ha
    obtain ⟨α, c, d, h1, h2⟩ := exists_stephenson_right hd n (a * n)
    by_cases hα : α ∈ N
    · have hdN : d ∉ N := by
        intro hdN
        have : a * n * (1 - α) ∈ N ^ 2 := h2 ▸ hmul2 _ _ hnN hdN
        exact han (S1 _ (h1sub α hα) _ (N.mul_mem_left a hnN) this)
      obtain ⟨d₁, hd₁⟩ := hσ (1 - α)
      obtain ⟨d₂, hd₂⟩ := hσ d
      obtain ⟨c₂, hc₂⟩ := D2 d hdN d₂ hd₂
      have hmem : a * d₁ - d₂ ∈ N := hker _ (by
        rw [sub_mul, mul_assoc, ← hd₁, ← mul_assoc, h2, hd₂, sub_self])
      have h3 : c₂ * a * d₁ - 1 ∈ N := by
        have := add_mem (N.mul_mem_left c₂ hmem) hc₂
        convert this using 1
        noncomm_ring
      refine ⟨d₁ * c₂, ?_⟩
      have := mul_sub_one_mem_symm N hdom hN1 h3
      rwa [← mul_assoc] at this
    · have hcN : c ∉ N := by
        intro hcN
        have : n * α ∈ N ^ 2 := h1 ▸ hmul2 _ _ (N.mul_mem_left a hnN) hcN
        exact hn2 (S1 α hα n hnN this)
      obtain ⟨d₁, hd₁⟩ := hσ α
      obtain ⟨d₂, hd₂⟩ := hσ c
      obtain ⟨c₁, hc₁⟩ := D2 α hα d₁ hd₁
      have hmem : a * d₂ - d₁ ∈ N := hker _ (by
        rw [sub_mul, mul_assoc, ← hd₂, ← mul_assoc, ← hd₁, h1, sub_self])
      have h3 : c₁ * a * d₂ - 1 ∈ N := by
        have := add_mem (N.mul_mem_left c₁ hmem) hc₁
        convert this using 1
        noncomm_ring
      refine ⟨d₂ * c₁, ?_⟩
      have := mul_sub_one_mem_symm N hdom hN1 h3
      rwa [← mul_assoc] at this
  -- Left inverses in `T`, then units.
  have hleft : ∀ a, a ∉ N → ∃ b, b * a = 1 := by
    intro a ha
    obtain ⟨b, hb⟩ := D a ha
    have hnil : IsNilpotent (b * a - 1) :=
      ⟨t, by have := Ideal.pow_mem_pow hb t; rwa [ht, Submodule.mem_bot] at this⟩
    obtain ⟨u, hu⟩ : IsUnit (b * a) := by
      have := hnil.isUnit_add_one
      rwa [sub_add_cancel] at this
    exact ⟨↑u⁻¹ * b, by rw [mul_assoc, ← hu, Units.inv_mul]⟩
  obtain ⟨b, hba⟩ := hleft a ha
  have hb : b ∉ N := fun h => hN1 (hba ▸ N.mul_mem_right a h)
  obtain ⟨c, hcb⟩ := hleft b hb
  have hca : c = a := by
    calc c = c * (b * a) := by rw [hba, mul_one]
      _ = a := by rw [← mul_assoc, hcb, one_mul]
  exact ⟨⟨a, b, by rw [← hca, hcb], hba⟩, rfl⟩

/-- **Local rings.**  A ring whose non-units form a nilpotent ideal `N` and whose right ideals form a
distributive lattice is a right principal ideal ring: an element of `I` in `Nᵏ ∖ Nᵏ⁺¹`, `k` least,
generates the right ideal `I`. -/
theorem isPrincipalIdealRing_op_of_local (hd : P_104.right T)
    (hunit : ∀ a, a ∉ N → IsUnit a) (hN1 : (1 : T) ∉ N) {m : ℕ} (htop : N ^ (m + 1) = ⊥) :
    IsPrincipalIdealRing Tᵐᵒᵖ := by
  classical
  have E1 : ∀ {k : ℕ} {x y : T}, x ∈ N ^ k → x ∉ N ^ (k + 1) → y ∈ N ^ k → ∃ r, y = x * r := by
    intro k x y _ hx hy
    obtain ⟨α, c, d, h1, h2⟩ := exists_stephenson_right hd x y
    by_cases hα : 1 - α ∈ N
    · have hα' : α ∉ N := fun h => hN1 (by have := add_mem hα h; rwa [sub_add_cancel] at this)
      obtain ⟨u, hu⟩ := hunit α hα'
      by_cases hc : c ∈ N
      · exfalso
        apply hx
        have : x * α ∈ N ^ (k + 1) :=
          h1 ▸ PIRNilDomain.mul_mem_pow N hy (j := 1) (by rwa [Submodule.pow_one])
        have := (N ^ (k + 1)).mul_mem_right (↑u⁻¹ : T) this
        rwa [mul_assoc, ← hu, Units.mul_inv, mul_one] at this
      · obtain ⟨v, hv⟩ := hunit c hc
        refine ⟨α * ↑v⁻¹, ?_⟩
        rw [← mul_assoc, h1, mul_assoc, ← hv, Units.mul_inv, mul_one]
    · obtain ⟨u, hu⟩ := hunit _ hα
      refine ⟨d * ↑u⁻¹, ?_⟩
      rw [← mul_assoc, ← h2, mul_assoc, ← hu, Units.mul_inv, mul_one]
  refine ⟨fun I => ⟨?_⟩⟩
  by_cases hI : ∀ z ∈ I, z = 0
  · refine ⟨0, le_antisymm (fun z hz => ?_) ?_⟩
    · rw [hI z hz]; exact Submodule.zero_mem _
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact I.zero_mem
  push Not at hI
  obtain ⟨z0, hz0I, hz0⟩ := hI
  have hP : ∃ j, ∃ z ∈ I, z.unop ∉ N ^ (j + 1) := ⟨m, z0, hz0I, by
    rw [htop, Submodule.mem_bot]
    exact fun h => hz0 (MulOpposite.unop_injective h)⟩
  obtain ⟨x, hxI, hx⟩ := Nat.find_spec hP
  have hall : ∀ z ∈ I, z.unop ∈ N ^ Nat.find hP := by
    intro z hz
    rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
    · rw [h0]; exact PIRNilDomain.mem_pow_zero N _
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have := Nat.find_min hP (show j < Nat.find hP by omega)
      push Not at this
      rw [hj]
      exact this z hz
  refine ⟨x, le_antisymm (fun z hz => ?_) ?_⟩
  · obtain ⟨r, hr⟩ := E1 (hall x hxI) hx (hall z hz)
    refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op r, ?_⟩
    apply MulOpposite.unop_injective
    simp [hr]
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hxI

/-- A factor `T` (left PIR, distributive right ideals) with a nilpotent completely prime ideal is a
right PIR: a domain by T_100824's machinery, a local ring otherwise. -/
theorem P_66_right_of_factor [IsPrincipalIdealRing T] [Nontrivial T] (hd : P_104.right T)
    {t : ℕ} (ht : N ^ t = ⊥) (hdom : ∀ a b : T, a * b ∈ N → a ∈ N ∨ b ∈ N) :
    P_66.right T := by
  have hN1 : (1 : T) ∉ N := fun h => one_ne_zero (by
    have := Ideal.pow_mem_pow h t
    rwa [one_pow, ht, Submodule.mem_bot] at this)
  by_cases hN : N = ⊥
  · subst hN
    have : NoZeroDivisors T := ⟨fun {a b} h => by
      simpa using hdom a b (by rw [h]; exact Submodule.zero_mem _)⟩
    have : IsDomain T := NoZeroDivisors.to_isDomain T
    have hore := BeauregardPRI.rightOre_of_P_104_right hd
    have h96 : P_96.right T := DistributiveQuasiDuo.P_96_left_of_P_104_left (R := Tᵐᵒᵖ) hd
    exact BeauregardPRI.isPrincipalIdealRing_op_of_rightBounded hore
      (BeauregardPRI.rightBounded_of_atom fun p hp0 hp r =>
        BeauregardPRI.atom_dvd_of_P_96_right hore h96 p hp0 hp r)
  · have htop : N ^ (t + 1) = ⊥ :=
      eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ t)).trans ht.le)
    exact isPrincipalIdealRing_op_of_local N hd
      (fun a ha => isUnit_of_notMem N hd hdom ht hN hN1 ha) hN1 htop

end Local

variable {R : Type u} [Ring R]

/-- **T_100829.**  A left principal ideal ring whose right ideals form a distributive lattice is a right
principal ideal ring. -/
theorem P_66_right_of_P_66_left_of_P_104_right (h66 : P_66.left R) (hd : P_104.right R) :
    P_66.right R := by
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton Rᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact ⟨fun I => ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨k, I, hI2, hk, ⟨E⟩, hfac⟩ := PIRNIDecomposition.exists_decomposition (P_33_of hd)
  have := hk
  have hfac' : ∀ i, P_66.left ((R ⧸ I i)ᵐᵒᵖ) := by
    intro i
    have := hI2 i
    obtain ⟨hnt, Q, hQ2, ⟨t, ht⟩, hdom⟩ := hfac i
    have := hnt
    have := hQ2
    have := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (I i)) Ideal.Quotient.mk_surjective
    exact P_66_right_of_factor Q
      (P_104_right_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hd) ht hdom
  exact PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_66 (fun i => (R ⧸ I i)ᵐᵒᵖ)
    ((RingEquiv.op E).trans (RingEquiv.piMulOpposite _)) hfac'

end DartLean.PIRDistributive
