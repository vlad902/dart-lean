module

public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Injectivity.Essential
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

/-! # Johns' annihilator-chain argument, mirrored

Throughout, `R` is left Noetherian (`IsNoetherianRing R`, ACC on left ideals) and right
essentiality is expressed elementwise: a set `X ⊆ R` has *essential right annihilator* when every
`x ≠ 0` has a right multiple `x c ≠ 0` killed on the left by every element of `X`.

* `exists_mul_ne_zero_op_mem_of_isEssential` — an essential left ideal of `Rᵐᵒᵖ` (i.e. an
  essential right ideal of `R`) meets every `x R`, `x ≠ 0`, nontrivially.
* `exists_mul_forall_mul_eq_zero` — **the annihilator lemma**: if every element of `Z` has
  essential right annihilator, then so does `Z` as a whole (take a right annihilator `r(Y)`
  meeting `x R` whose `l(r(Y))` is maximal; it is contained in every `r(z)`, `z ∈ Z`).
* `isNilpotent_of_forall_exists_mul` — **Johns' argument mirrored** (W. K. Nicholson,
  M. F. Yousif, *Quasi-Frobenius Rings*, CUP 2003, Lemma 8.6(1) / Thm 1.50 Case 2, on the other
  side): a two-sided ideal `Z` of a left Noetherian ring with essential right annihilator is
  nilpotent.  The chain of two-sided ideals `r(Zⁿ)` stops at `N` (left Noetherian); if
  `Z^N ≠ 0`, pick `x` with `Z^N x ≠ 0` and `l(x)` maximal; `Z^{2N} x ≠ 0` gives `b ∈ Z^N` with
  `Z^N b x ≠ 0`; a right multiple `b x c ≠ 0` is killed by `Z`; then `l(x c) ⊋ l(x)` (it contains
  `Z^N b`), contradicting maximality.
-/

namespace DartLean

namespace JohnsChain

variable {R : Type*} [Ring R]

/-- An essential left ideal `I` of `Rᵐᵒᵖ` (an essential right ideal of `R`) meets `x R`
nontrivially for every `x ≠ 0`. -/
theorem exists_mul_ne_zero_op_mem_of_isEssential {I : Ideal Rᵐᵒᵖ} (hI : IsEssential I) {x : R}
    (hx : x ≠ 0) : ∃ c : R, x * c ≠ 0 ∧ MulOpposite.op (x * c) ∈ I := by
  have hK : (Ideal.span {MulOpposite.op x} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hx (MulOpposite.op_injective h)
  obtain ⟨y, hy, hy0⟩ := Submodule.ne_bot_iff _ |>.mp (hI _ hK)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy.2
  refine ⟨a.unop, fun h => hy0 ?_, ?_⟩
  · rw [← MulOpposite.op_unop a, ← MulOpposite.op_mul, h, MulOpposite.op_zero]
  · rw [MulOpposite.op_mul, MulOpposite.op_unop]; exact hy.1

variable [IsNoetherianRing R]

/-- **Essential right annihilators of elements give an essential right annihilator of the set**
(ACC on left annihilators).  If every `z ∈ Z` has `r(z)` essential as a right ideal, then so is
`r(Z)`: every `x ≠ 0` has a right multiple `x c ≠ 0` with `Z (x c) = 0`. -/
theorem exists_mul_forall_mul_eq_zero (Z : Set R)
    (hZ : ∀ z ∈ Z, ∀ x : R, x ≠ 0 → ∃ c : R, x * c ≠ 0 ∧ z * (x * c) = 0) {x : R}
    (hx : x ≠ 0) : ∃ c : R, x * c ≠ 0 ∧ ∀ z ∈ Z, z * (x * c) = 0 := by
  -- `lr Y = l(r(Y))`
  let lr : Set R → Ideal R := fun Y => leftAnnihilator {v | ∀ y ∈ Y, y * v = 0}
  let F : Set (Ideal R) :=
    {L | ∃ Y : Set R, L = lr Y ∧ ∃ c : R, x * c ≠ 0 ∧ ∀ y ∈ Y, y * (x * c) = 0}
  have hne : F.Nonempty := ⟨lr ∅, ∅, rfl, 1, by rwa [mul_one], by simp⟩
  obtain ⟨L, ⟨Y, rfl, c, hc, hY⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr inferInstance) F hne
  refine ⟨c, hc, fun z hz => ?_⟩
  obtain ⟨d, hd, hzd⟩ := hZ z hz (x * c) hc
  have hle : lr Y ≤ lr (insert z Y) := fun u hu v hv =>
    hu v fun y hy => hv y (Set.mem_insert_of_mem z hy)
  have hmem : lr (insert z Y) ∈ F := by
    refine ⟨insert z Y, rfl, c * d, by rwa [← mul_assoc], fun y hy => ?_⟩
    rcases hy with rfl | hy
    · rwa [← mul_assoc x c d]
    · rw [← mul_assoc, ← mul_assoc, mul_assoc y, hY y hy, zero_mul]
  have heq : lr Y = lr (insert z Y) := by
    by_contra hne'
    exact hmax _ hmem (lt_of_le_of_ne hle hne')
  have hz' : z ∈ lr Y := heq ▸ fun v hv => hv z (Set.mem_insert z Y)
  exact hz' (x * c) hY

/-- **Johns' argument, mirrored.**  In a left Noetherian ring, a two-sided ideal `Z` whose right
annihilator is essential (elementwise: every `x ≠ 0` has a right multiple `x c ≠ 0` with
`Z (x c) = 0`) is nilpotent. -/
theorem isNilpotent_of_forall_exists_mul (Z : Ideal R) [Z.IsTwoSided]
    (hess : ∀ x : R, x ≠ 0 → ∃ c : R, x * c ≠ 0 ∧ ∀ z ∈ Z, z * (x * c) = 0) :
    IsNilpotent Z := by
  -- the right annihilators `r(Zⁿ)`, as left ideals
  let rp : ℕ → Ideal R := fun n =>
    { carrier := {x | ∀ z ∈ Z ^ n, z * x = 0}
      zero_mem' := fun z _ => mul_zero z
      add_mem' := fun {a b} ha hb z hz => by rw [mul_add, ha z hz, hb z hz, add_zero]
      smul_mem' := fun a x hx z hz => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hx _ (Ideal.mul_mem_right a _ hz) }
  have hmono : Monotone rp := fun m n hmn x hx z hz => hx z (Ideal.pow_le_pow_right hmn hz)
  obtain ⟨N₀, hN₀⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨rp, hmono⟩
  set N := N₀ + 1 with hN
  have hN0 : N ≠ 0 := Nat.succ_ne_zero N₀
  have hstab : rp (N + N) = rp N := by
    have h1 := hN₀ N (by omega)
    have h2 := hN₀ (N + N) (by omega)
    exact h2.symm.trans h1
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot]
  by_contra hZN
  obtain ⟨z₀, hz₀, hz₀0⟩ := Submodule.ne_bot_iff _ |>.mp hZN
  let F : Set (Ideal R) :=
    {L | ∃ x : R, L = leftAnnihilator {x} ∧ ∃ z ∈ Z ^ N, z * x ≠ 0}
  have hne : F.Nonempty := ⟨_, 1, rfl, z₀, hz₀, by rwa [mul_one]⟩
  obtain ⟨L, ⟨x, rfl, z, hz, hzx⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr inferInstance) F hne
  -- `x ∉ r(Z^N) = r(Z^{2N})`
  have hx2 : x ∉ rp (N + N) := by
    rw [hstab]; exact fun h => hzx (h z hz)
  -- so some `a b` with `a, b ∈ Z^N` has `a b x ≠ 0`
  have hab : ∃ a ∈ Z ^ N, ∃ b ∈ Z ^ N, a * (b * x) ≠ 0 := by
    by_contra! hall
    apply hx2
    intro w hw
    rw [Ideal.IsTwoSided.pow_add] at hw
    refine Submodule.mul_induction_on hw (fun a ha b hb => ?_) (fun u v hu hv => ?_)
    · rw [mul_assoc]; exact hall a ha b hb
    · rw [add_mul, hu, hv, add_zero]
  obtain ⟨a, ha, b, hb, habx⟩ := hab
  have hbx : b * x ≠ 0 := fun h => habx (by rw [h, mul_zero])
  obtain ⟨c, hc, hZc⟩ := hess (b * x) hbx
  have hmem : leftAnnihilator {x * c} ∈ F := ⟨x * c, rfl, b, hb, by rwa [← mul_assoc]⟩
  have hle : leftAnnihilator {x} ≤ leftAnnihilator {x * c} := fun u hu => by
    rw [mem_leftAnnihilator_singleton] at hu ⊢
    rw [← mul_assoc, hu, zero_mul]
  have hlt : leftAnnihilator {x} < leftAnnihilator {x * c} := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 : a * b ∈ leftAnnihilator {x * c} := by
      rw [mem_leftAnnihilator_singleton, mul_assoc, ← mul_assoc b]
      exact hZc a (Ideal.pow_le_self hN0 ha)
    rw [← heq, mem_leftAnnihilator_singleton, mul_assoc] at h1
    exact habx h1
  exact hmax _ hmem hlt

end JohnsChain

end DartLean
