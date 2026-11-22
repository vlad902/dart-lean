module

public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

universe u

namespace DartLean

/-! # A Goldie-type unit lemma for a semiprime subring of a regular Artinian ring

The local step of Burgess's proof that semiprime FPF rings are Ore (W. D. Burgess, *On
nonsingular right FPF rings*, Comm. Algebra 12 (1984), Thm 1.3), in a form that needs neither
Goldie's theorem nor a classical quotient ring.

Setting: `S` is a von Neumann regular ring which is left Artinian and left Noetherian (in the
application a Pierce stalk of the maximal quotient ring, which is semisimple), and `A ⊆ S` is a
**semiprime** subring over which `S` has **right denominators**: every finite family in `S` is
brought into `A` on the right by finitely many `aᵢ ∈ A` with `∑ aᵢ wᵢ = 1`.

* `LocalGoldie.exists_not_isNilpotent` — a nonzero right `A`-ideal inside `A` is not nil
  (Levitzki's argument, with the descending chain condition on the left ideals `S a`).
* `LocalGoldie.exists_good` — it even contains `b ≠ 0` with `b S ∩ r_S(b) = 0`.
* **`LocalGoldie.exists_left_inv`** — a right `A`-ideal `J ⊆ A` with `∑ jᵢ sᵢ = 1` (`jᵢ ∈ J`)
  contains an element with a left inverse in `S`.  This is Goldie's construction of a regular
  element in an essential right ideal: among the `c ∈ J` with `c S ∩ r_S(c) = 0`, take one with
  `S c` maximal; if `r_S(c) = (1 - w c) S ≠ 0`, the right denominators give a nonzero element of
  `J ∩ r_S(c)`, hence a `b` as above, and `c + b` is again such an element with `S c ⊊ S (c + b)`.
-/

namespace LocalGoldie

variable {S : Type u} [Ring S]

/-- `J` is a right ideal of the subring `A`, contained in `A`. -/
structure IsRightAIdeal (A : Subring S) (J : Set S) : Prop where
  subset : J ⊆ A
  zero_mem : (0 : S) ∈ J
  add_mem : ∀ {x y : S}, x ∈ J → y ∈ J → x + y ∈ J
  mul_mem : ∀ {x a : S}, x ∈ J → a ∈ A → x * a ∈ J

namespace IsRightAIdeal

variable {A : Subring S} {J : Set S}

theorem sum_mem (hJ : IsRightAIdeal A J) {ι : Type*} (s : Finset ι) {f : ι → S}
    (hf : ∀ i ∈ s, f i ∈ J) : ∑ i ∈ s, f i ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hJ.zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hJ.add_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The elements of `J` killed on the left by `c`. -/
theorem inter_rAnn (hJ : IsRightAIdeal A J) (c : S) :
    IsRightAIdeal A {x | x ∈ J ∧ c * x = 0} where
  subset _ hx := hJ.subset hx.1
  zero_mem := ⟨hJ.zero_mem, mul_zero c⟩
  add_mem hx hy := ⟨hJ.add_mem hx.1 hy.1, by rw [mul_add, hx.2, hy.2, add_zero]⟩
  mul_mem hx ha := ⟨hJ.mul_mem hx.1 ha, by rw [← mul_assoc, hx.2, zero_mul]⟩

end IsRightAIdeal

theorem mul_pow_mul (a x : S) : ∀ n : ℕ, (a * x) ^ n * a = a * (x * a) ^ n
  | 0 => by simp
  | n + 1 => by
    calc (a * x) ^ (n + 1) * a = (a * x) ^ n * a * (x * a) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = a * (x * a) ^ n * (x * a) := by rw [mul_pow_mul a x n]
      _ = a * (x * a) ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- **Levitzki, local form.**  A nonzero right `A`-ideal inside a semiprime subring `A` of a left
Artinian ring is not nil. -/
theorem exists_not_isNilpotent [IsArtinianRing S] {A : Subring S}
    (hsp : ∀ a ∈ A, (∀ y ∈ A, a * y * a = 0) → a = 0) {J : Set S} (hJ : IsRightAIdeal A J)
    {b : S} (hb : b ∈ J) (hb0 : b ≠ 0) : ∃ a ∈ J, ¬ IsNilpotent a := by
  by_contra! hnil
  obtain ⟨L, ⟨a, haJ, ha0, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule S S)).has_min
    {L | ∃ a ∈ J, a ≠ 0 ∧ L = Submodule.span S {a}} ⟨_, b, hb, hb0, rfl⟩
  refine ha0 (hsp a (hJ.subset haJ) fun x hx => ?_)
  obtain ⟨k, hk⟩ := hnil (a * x) (hJ.mul_mem haJ hx)
  have hex : ∃ m, a * (x * a) ^ (m + 1) = 0 :=
    ⟨k, by rw [pow_succ, ← mul_assoc, ← mul_pow_mul, hk, zero_mul, zero_mul]⟩
  classical
  obtain ⟨m, hm1, hmin'⟩ : ∃ m, a * (x * a) ^ (m + 1) = 0 ∧
      ∀ m' < m, a * (x * a) ^ (m' + 1) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
  rcases m with _ | m'
  · rw [zero_add, pow_one, ← mul_assoc] at hm1
    exact hm1
  · have hne : a * (x * a) ^ (m' + 1) ≠ 0 := hmin' m' (by omega)
    have hxaA : (x * a) ^ (m' + 1) ∈ A := A.pow_mem (A.mul_mem hx (hJ.subset haJ)) _
    have hbJ : a * (x * a) ^ (m' + 1) ∈ J := hJ.mul_mem haJ hxaA
    have hle : Submodule.span S {a * (x * a) ^ (m' + 1)} ≤ Submodule.span S {a} := by
      rw [Submodule.span_singleton_le_iff_mem, ← mul_pow_mul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have heq : Submodule.span S {a * (x * a) ^ (m' + 1)} = Submodule.span S {a} := by
      by_contra hne'
      exact hmin _ ⟨_, hbJ, hne, rfl⟩ (lt_of_le_of_ne hle hne')
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.mem_span_singleton_self a : a ∈ Submodule.span S {a * (x * a) ^ (m' + 1)})
    rw [smul_eq_mul] at hv
    calc a * x * a = a * (x * a) := mul_assoc _ _ _
      _ = v * (a * (x * a) ^ (m' + 1)) * (x * a) := by rw [hv]
      _ = v * (a * (x * a) ^ (m' + 1 + 1)) := by rw [pow_succ _ (m' + 1)]; noncomm_ring
      _ = 0 := by rw [hm1, mul_zero]

/-- A nonzero right `A`-ideal inside a semiprime subring `A` of a left Artinian ring contains
`b ≠ 0` with `b S ∩ r_S(b) = 0`. -/
theorem exists_good [IsArtinianRing S] {A : Subring S}
    (hsp : ∀ a ∈ A, (∀ y ∈ A, a * y * a = 0) → a = 0) {J : Set S} (hJ : IsRightAIdeal A J)
    {b : S} (hb : b ∈ J) (hb0 : b ≠ 0) :
    ∃ c ∈ J, c ≠ 0 ∧ ∀ z : S, c * (c * z) = 0 → c * z = 0 := by
  obtain ⟨a, haJ, hna⟩ := exists_not_isNilpotent hsp hJ hb hb0
  obtain ⟨L, ⟨k, rfl⟩, hmin⟩ := (wellFounded_lt (α := Submodule S S)).has_min
    (Set.range fun k : ℕ => Submodule.span S {a ^ (k + 1)}) ⟨_, 0, rfl⟩
  have hle : Submodule.span S {a ^ (k + 1 + k + 1)} ≤ Submodule.span S {a ^ (k + 1)} := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.mpr ⟨a ^ (k + 1), by rw [smul_eq_mul, ← pow_add]; ring_nf⟩
  have heq : Submodule.span S {a ^ (k + 1 + k + 1)} = Submodule.span S {a ^ (k + 1)} := by
    by_contra hne
    exact hmin _ ⟨k + 1 + k, rfl⟩ (lt_of_le_of_ne hle hne)
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
    (heq ▸ Submodule.mem_span_singleton_self _ : a ^ (k + 1) ∈ Submodule.span S {a ^ (k + 1 + k + 1)})
  rw [smul_eq_mul] at hv
  refine ⟨a ^ (k + 1), ?_, fun h => hna ⟨k + 1, h⟩, fun z hz => ?_⟩
  · rw [pow_succ']
    exact hJ.mul_mem haJ (A.pow_mem (hJ.subset haJ) k)
  · have : a ^ (k + 1 + k + 1) = a ^ (k + 1) * a ^ (k + 1) := by rw [← pow_add]; ring_nf
    rw [← hv, this, mul_assoc, mul_assoc, hz, mul_zero]

/-- **Goldie's regular element, local form.**  Let `S` be von Neumann regular, left Artinian and
left Noetherian, `A ⊆ S` a semiprime subring over which `S` has right denominators, and `J ⊆ A` a
right `A`-ideal with `∑ jᵢ sᵢ = 1` for some `jᵢ ∈ J`.  Then `J` contains an element with a left
inverse in `S`. -/
theorem exists_left_inv [IsArtinianRing S] [IsNoetherianRing S] (hreg : IsVonNeumannRegular S)
    {A : Subring S} (hsp : ∀ a ∈ A, (∀ y ∈ A, a * y * a = 0) → a = 0)
    (hden : ∀ (m : ℕ) (z : Fin m → S), ∃ (ι : Type) (_ : Fintype ι) (a : ι → S) (w : ι → S),
      (∀ i, a i ∈ A) ∧ (∀ j i, z j * a i ∈ A) ∧ ∑ i, a i * w i = 1)
    {J : Set S} (hJ : IsRightAIdeal A J) {k : ℕ} (j s : Fin k → S) (hj : ∀ i, j i ∈ J)
    (hjs : ∑ i, j i * s i = 1) :
    ∃ c ∈ J, ∃ w : S, w * c = 1 := by
  classical
  let Good : S → Prop := fun c => c ∈ J ∧ ∀ z : S, c * (c * z) = 0 → c * z = 0
  obtain ⟨L, ⟨c, ⟨hcJ, hcg⟩, rfl⟩, hmax⟩ := (wellFounded_gt (α := Submodule S S)).has_min
    {L | ∃ c, Good c ∧ L = Submodule.span S {c}}
    ⟨_, 0, ⟨hJ.zero_mem, fun z _ => by rw [zero_mul]⟩, rfl⟩
  obtain ⟨w, hw⟩ := hreg c
  refine ⟨c, hcJ, w, ?_⟩
  by_contra hf
  set f := 1 - w * c with hfdef
  have hf0 : f ≠ 0 := fun h => hf (by rw [hfdef, sub_eq_zero] at h; exact h.symm)
  have hcf : c * f = 0 := by rw [hfdef, mul_sub, mul_one, ← mul_assoc, ← hw, sub_self]
  -- a nonzero element of `J ∩ r_S(c)`
  obtain ⟨ι, _, a, w', haA, hza, hsum⟩ := hden k fun i => s i * f
  have hfa : ∀ l, f * a l ∈ J := by
    intro l
    have : f * a l = ∑ i, j i * (s i * f * a l) := by
      calc f * a l = (∑ i, j i * s i) * f * a l := by rw [hjs, one_mul]
        _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
    rw [this]
    exact hJ.sum_mem _ fun i _ => hJ.mul_mem (hj i) (hza i l)
  obtain ⟨l, hl⟩ : ∃ l, f * a l ≠ 0 := by
    by_contra! h0
    refine hf0 ?_
    rw [← mul_one f, ← hsum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [← mul_assoc, h0 l, zero_mul]
  have hJ' := hJ.inter_rAnn c
  obtain ⟨b, ⟨hbJ, hcb⟩, hb0, hbg⟩ := exists_good hsp hJ'
    ⟨hfa l, by rw [← mul_assoc, hcf, zero_mul]⟩ hl
  -- `c' = c + b`
  have hr : ∀ z, (c + b) * z = 0 → c * z = 0 := by
    intro z hz
    refine hcg z ?_
    have : c * z = -(b * z) := by rw [add_mul] at hz; exact eq_neg_of_add_eq_zero_left hz
    rw [this, mul_neg, ← mul_assoc, hcb, zero_mul, neg_zero]
  have hgood : Good (c + b) := by
    refine ⟨hJ.add_mem hcJ hbJ, fun z hz => ?_⟩
    have h1 : c * ((c + b) * z) = 0 := hr _ hz
    rw [add_mul, mul_add, ← mul_assoc c b, hcb, zero_mul, add_zero] at h1
    have hcz : c * z = 0 := hcg z h1
    have h2 : (c + b) * z = b * z := by rw [add_mul, hcz, zero_add]
    rw [h2] at hz ⊢
    refine hbg z ?_
    rw [add_mul, ← mul_assoc c b, hcb, zero_mul, zero_add] at hz
    exact hz
  refine hmax _ ⟨c + b, hgood, rfl⟩ (lt_of_le_of_ne ?_ fun heq => ?_)
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨w₂, hw₂⟩ := hreg (c + b)
    have : c * (1 - w₂ * (c + b)) = 0 :=
      hr _ (by rw [mul_sub, mul_one, ← mul_assoc, ← hw₂, sub_self])
    refine Submodule.mem_span_singleton.mpr ⟨c * w₂, ?_⟩
    rw [mul_sub, mul_one, sub_eq_zero] at this
    rw [smul_eq_mul, mul_assoc, ← this]
  · have hmem : c + b ∈ Submodule.span S {c} := heq ▸ Submodule.mem_span_singleton_self _
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hmem
    rw [smul_eq_mul] at hu
    have hbf : b * f = 0 := by
      have : (c + b) * f = 0 := by rw [← hu, mul_assoc, hcf, mul_zero]
      rwa [add_mul, hcf, zero_add] at this
    have hfb : f * b = b := by rw [hfdef, sub_mul, one_mul, mul_assoc, hcb, mul_zero, sub_zero]
    refine hb0 ?_
    have hbb : b * b = 0 := by
      calc b * b = b * (f * b) := by rw [hfb]
        _ = 0 := by rw [← mul_assoc, hbf, zero_mul]
    have := hbg 1 (by rw [mul_one, hbb])
    rwa [mul_one] at this

end LocalGoldie

end DartLean
