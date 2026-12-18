module

public import DartLean.Slop.Injectivity.FIInjectiveSemilocal
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # FI-injective rings with essential socle are semipotent

Engine of `T_100749` (a rule DaRT does not state).  Left-handed
throughout: `Ideal R` is the lattice of left ideals, `P_108.left R` is left FI-injectivity and
`P_101.left R` says the left socle is essential.

* `FISemilocal.isSemipotentRing_of_minimal` (in `FIInjectiveSemilocal.lean`): the semilocal FI
  argument (shift, mirror shift, `FISemilocal.exists_idem`, corner lift) only needs, for each
  `x ∉ J`, an element `a ∈ R x` whose class `ā` is a nonzero idempotent generating a minimal left
  ideal `R̄ ā` of `R̄ = R ⧸ J`.
* `exists_rankOne`: with an essential left socle such an `a` exists.  Pick `k` in a minimal left
  ideal with `k x ≠ 0`, put `m = k x` and let `K` be a complement of `R m`.  Left FI and left
  P-injectivity give `a = t x` with `K a = 0` and `m a = m` (a "rank-one projection" onto `R m`);
  every element of `R̄ ā` either lies in `J` or generates `ā`, because each `y ∉ J` is seen by
  some minimal left ideal, whose image under `ρ_{y a}` lands in `R m`.

`J = Z_l` (`mem_jacobson_of_isEssential_leftAnnihilator_pInjective`) turns "`l(z)` contains the
essential left ideal `R m ⊕ K`" into `z ∈ J`.
-/

namespace FISocle

variable {R : Type u} [Ring R]

/-! ## Rank-one projections from an essential socle -/

/-- `n` lies in a minimal left ideal (or is `0`): every nonzero left multiple of `n` generates
`n` again. -/
def IsMinElem (n : R) : Prop := ∀ r : R, r * n ≠ 0 → ∃ u : R, u * (r * n) = n

theorem IsMinElem.mul {n : R} (hn : IsMinElem n) (y : R) : IsMinElem (n * y) := by
  intro r hr
  have hrn : r * n ≠ 0 := fun h => hr (by rw [← mul_assoc, h, zero_mul])
  obtain ⟨u, hu⟩ := hn r hrn
  exact ⟨u, by rw [show u * (r * (n * y)) = u * (r * n) * y by noncomm_ring, hu]⟩

/-- `ρ_y` is injective on `R n` as soon as `n y ≠ 0`. -/
theorem IsMinElem.eq_zero {n y : R} (hn : IsMinElem n) (hny : n * y ≠ 0) {r : R}
    (hr : r * n * y = 0) : r * n = 0 := by
  by_contra h
  obtain ⟨u, hu⟩ := hn r h
  exact hny (by rw [← hu, show u * (r * n) * y = u * (r * n * y) by noncomm_ring, hr, mul_zero])

/-- A nonzero element of a minimal left ideal generates a simple left ideal. -/
theorem IsMinElem.isSimpleModule_span {q : R} (hq : IsMinElem q) (hq0 : q ≠ 0) :
    IsSimpleModule R (Ideal.span {q}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨by rwa [Ne, Ideal.span_singleton_eq_bot], fun N hN => ?_⟩
  by_contra hN0
  obtain ⟨z, hzN, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hN.le hzN)
  obtain ⟨u, hu⟩ := hq r hz0
  refine hN.ne (le_antisymm hN.le ?_)
  rw [Ideal.span_singleton_le_iff_mem, ← hu]
  exact N.smul_mem u hzN

/-- A nonzero element of a minimal left ideal lies in every essential left ideal. -/
theorem IsMinElem.mem {n : R} (hn : IsMinElem n) (hn0 : n ≠ 0) {E : Ideal R}
    (hE : IsEssential E) : n ∈ E := by
  have hne : (Ideal.span {n} : Ideal R) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hn0
  obtain ⟨w, ⟨hwE, hwn⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hE _ hne)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hwn
  obtain ⟨u, hu⟩ := hn r hw0
  rw [← hu]
  exact E.mul_mem_left u hwE

/-- **Every `z ∉ J` is seen by a minimal left ideal** when the left socle is essential (and
`J = Z_l`, from left P-injectivity). -/
theorem exists_minElem_mul_ne_zero_of_P_95 (hpi : P_95.left R) (hS : P_101.left R) {z : R}
    (hz : z ∉ Ring.jacobson R) : ∃ q : R, IsMinElem q ∧ q * z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hz
  refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi
    (IsEssential.mono ?_ hS)
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun T hT t htT => mem_leftAnnihilator_singleton.mpr ?_
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]
  refine hcon t fun r hr => ?_
  have hle : (Ideal.span {r * t} : Ideal R) ≤ T :=
    (Ideal.span_singleton_le_iff_mem _).mpr (T.smul_mem r htT)
  have hne : (Ideal.span {r * t} : Ideal R) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hr
  have heq := (hT.le_iff.mp hle).resolve_left hne
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (heq ▸ htT : t ∈ Ideal.span {r * t})
  exact ⟨u, hu⟩

/-- `exists_minElem_mul_ne_zero_of_P_95` for a left FI-injective ring. -/
theorem exists_minElem_mul_ne_zero (hL : P_108.left R) (hS : P_101.left R) {z : R}
    (hz : z ∉ Ring.jacobson R) : ∃ q : R, IsMinElem q ∧ q * z ≠ 0 :=
  exists_minElem_mul_ne_zero_of_P_95 (T_160 hL) hS hz

/-- **Rank-one projections.**  In a left FI-injective ring with essential left socle, every
`x ∉ J` has a left multiple `a = t x` with `ā` a nonzero idempotent of `R ⧸ J` generating a
minimal left ideal: every `y` with `y a ≡ y` and `y ∉ J` has `z y ≡ a (mod J)` for some `z`. -/
theorem exists_rankOne (hL : P_108.left R) (hS : P_101.left R) {x : R}
    (hx : x ∉ Ring.jacobson R) : ∃ a : R, (∃ s, a = s * x) ∧
      a * a - a ∈ Ring.jacobson R ∧ a ∉ Ring.jacobson R ∧
      ∀ y : R, y * a - y ∈ Ring.jacobson R → y ∉ Ring.jacobson R →
        ∃ z : R, z * y - a ∈ Ring.jacobson R := by
  have hpi := T_160 hL
  set J := Ring.jacobson R with hJdef
  obtain ⟨k, hk, hkx⟩ := exists_minElem_mul_ne_zero hL hS hx
  set m := k * x with hmdef
  have hm : IsMinElem m := hk.mul x
  -- a complement `K` of `R m`, and the projection `p` of `R m ⊕ K` onto `R m`
  set L : Ideal R := Ideal.span {m} with hLdef
  obtain ⟨K, hmax⟩ := exists_maximal_disjoint L
  have hess : IsEssential (L ⊔ K) := isEssential_sup_of_maximal_disjoint hmax
  obtain ⟨p, hpK, hpL⟩ :=
    FIInjective.exists_mul_of_disjoint hL hmax.1.symm (Submodule.fg_span_singleton m)
  have hmp : m * p = m := hpL m (Ideal.mem_span_singleton_self m)
  -- `z ∈ J` as soon as `K z = 0` and `m z = 0`
  have hJ : ∀ z : R, (∀ κ ∈ K, κ * z = 0) → m * z = 0 → z ∈ J := by
    intro z hKz hmz
    refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi
      (IsEssential.mono (sup_le ?_ fun κ hκ => mem_leftAnnihilator_singleton.mpr (hKz κ hκ)) hess)
    rw [hLdef, Ideal.span_singleton_le_iff_mem]
    exact mem_leftAnnihilator_singleton.mpr hmz
  -- extending a map out of `R m` (left P-injectivity), then precomposing with `p`
  have hext : ∀ n : R, (∀ v : R, v * m = 0 → v * n = 0) →
      ∃ w : R, (∀ κ ∈ K, κ * w = 0) ∧ m * w = n := by
    intro n hn
    obtain ⟨w', hw'⟩ := (P_95_iff R).mp hpi m n hn
    refine ⟨p * w', fun κ hκ => by rw [← mul_assoc, hpK κ hκ, zero_mul], ?_⟩
    rw [← mul_assoc, hmp, ← hw']
  -- `a = t x` with `K a = 0` and `m a = m`
  obtain ⟨t, htK, hmt⟩ := hext k fun v hv => hk.eq_zero hkx (by rw [mul_assoc, ← hmdef, hv])
  set a := t * x with hadef
  have haK : ∀ κ ∈ K, κ * a = 0 := fun κ hκ => by rw [hadef, ← mul_assoc, htK κ hκ, zero_mul]
  have hma : m * a = m := by rw [hadef, ← mul_assoc, hmt]
  refine ⟨a, ⟨t, rfl⟩, ?_, ?_, ?_⟩
  · refine hJ _ (fun κ hκ => ?_) ?_
    · rw [mul_sub, ← mul_assoc, haK κ hκ, zero_mul, sub_zero]
    · rw [mul_sub, ← mul_assoc, hma, hma, sub_self]
  · intro haJ
    obtain ⟨v, hv⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson haJ).exists_right_inv
    apply hkx
    calc m = m * ((1 - a) * v) := by rw [hv, mul_one]
      _ = (m - m * a) * v := by noncomm_ring
      _ = 0 := by rw [hma, sub_self, zero_mul]
  · intro y hya hy
    have hyaJ : y * a ∉ J := fun h => hy (by
      have := J.sub_mem h hya
      rwa [sub_sub_cancel] at this)
    obtain ⟨q, hq, hqya⟩ := exists_minElem_mul_ne_zero hL hS hyaJ
    -- `q y` lies in the essential left ideal `R m ⊕ K`, so `q y a ∈ R m`
    have hqy : IsMinElem (q * y) := hq.mul y
    have hqy0 : q * y ≠ 0 := fun h => hqya (by rw [← mul_assoc, h, zero_mul])
    obtain ⟨l, hl, κ, hκ, hlκ⟩ := Submodule.mem_sup.mp (hqy.mem hqy0 hess)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    have hrm : q * y * a = r * m := by
      rw [← hlκ, add_mul, haK κ hκ, add_zero, mul_assoc, hma]
    obtain ⟨u, hu⟩ := hm r (by rw [← hrm, mul_assoc]; exact hqya)
    -- `n = u q` satisfies `n y a = m`, and `l(m) ⊆ l(n)`
    have hnya : u * q * y * a = m := by
      rw [show u * q * y * a = u * (q * y * a) by noncomm_ring, hrm, hu]
    obtain ⟨w, hwK, hmw⟩ := hext (u * q) fun v hv => by
      have h1 : v * (u * q) * (y * a) = 0 := by
        rw [show v * (u * q) * (y * a) = v * (u * q * y * a) by noncomm_ring, hnya, hv]
      have := hq.eq_zero (y := y * a) hqya (r := v * u)
        (by rw [mul_assoc v u q]; exact h1)
      rwa [mul_assoc] at this
    refine ⟨w, ?_⟩
    -- `w y a - a ∈ J` (it kills `K` and `m`), and `w y - w y a ∈ J`
    have h1 : w * y * a - a ∈ J := by
      refine hJ _ (fun κ hκ => ?_) ?_
      · rw [show κ * (w * y * a - a) = κ * w * y * a - κ * a by noncomm_ring, hwK κ hκ, haK κ hκ]
        simp
      · rw [show m * (w * y * a - a) = m * w * y * a - m * a by noncomm_ring, hma, hmw, hnya,
          sub_self]
    have h2 : w * y - w * y * a ∈ J := by
      have := J.mul_mem_left w (J.neg_mem hya)
      rwa [show w * -(y * a - y) = w * y - w * y * a by noncomm_ring] at this
    have := J.add_mem h2 h1
    rwa [sub_add_sub_cancel] at this

/-- **T_100749, left-handed**: FI-injective on both sides ∧ essential left socle ⟹ semipotent. -/
theorem isSemipotentRing (hL : P_108.left R) (hR : P_108.right R) (hS : P_101.left R) :
    IsSemipotentRing R :=
  FISemilocal.isSemipotentRing_of_minimal hL hR fun _ hx => exists_rankOne hL hS hx

end FISocle

end DartLean
