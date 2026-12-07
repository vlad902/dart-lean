module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Injectivity.PInjectiveArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100109` — right Noetherian + left P-injective ⟹ nilpotent radical

**Citation** (`T_100109/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Lemma 8.6(1), p. 204: if `R` is right Noetherian and left
P-injective then `J(R)` is nilpotent.  The theorem is exactly the entry (no generalization).

Proof (N&Y Lemma 8.6).  Right ideals are bundled as `Submodule Rᵐᵒᵖ R`, on which right
Noetherianity gives the ACC.
* (8.6(2), elementwise: `exists_mul_ne_zero_mul_jacobson`) for `x ≠ 0` pick `y` with `y x ≠ 0` and
  `r(y x)` maximal.  For `j ∈ J` with `y x j ≠ 0`, maximality gives `l(y x j) ⊆ l(y x)`, so left
  P-injectivity gives `y x = y x j c`; as `1 - j c` is a unit, `y x = 0`, a contradiction.  So
  `0 ≠ y x ∈ l(J)`.
* (8.6(1)) the chain `l(Jⁿ)` of right ideals stabilises at `n₀`; put `k = n₀ + 1`.  If `Jᵏ ≠ 0`
  choose `x` with `x Jᵏ ≠ 0` and `r(x)` maximal.  As `l(Jᵏ) = l(J²ᵏ)`, some `b, j ∈ Jᵏ` have
  `x b j ≠ 0`; 8.6(2) for `x b` gives `y` with `y x b ≠ 0 = y x b J`.  Then `r(x) ⊊ r(y x)`
  (witness `b j`) while `y x Jᵏ ≠ 0`, contradicting maximality. -/

namespace T_100109Aux

variable {R : Type u} [Ring R]

/-- The left annihilator `l(I)` of a left ideal, bundled as a **right** ideal. -/
def leftAnnRight (I : Ideal R) : Submodule Rᵐᵒᵖ R where
  carrier := {a : R | ∀ j ∈ I, a * j = 0}
  zero_mem' j _ := zero_mul j
  add_mem' {a b} ha hb j hj := by rw [add_mul, ha j hj, hb j hj, add_zero]
  smul_mem' c a ha j hj := by
    rw [MulOpposite.smul_eq_mul_unop, mul_assoc]
    exact ha _ (I.smul_mem _ hj)

@[simp] theorem mem_leftAnnRight {I : Ideal R} {a : R} :
    a ∈ leftAnnRight I ↔ ∀ j ∈ I, a * j = 0 := Iff.rfl

theorem wellFoundedGT_of_isNoetherianRing_op (hN : IsNoetherianRing Rᵐᵒᵖ) :
    WellFoundedGT (Submodule Rᵐᵒᵖ R) :=
  isNoetherian_iff.mp (isNoetherian_of_linearEquiv (opSelfEquiv R).symm)

/-- **N&Y Lemma 8.6(2), elementwise**: in a right Noetherian, left P-injective ring every
nonzero `x` has a left multiple `y x ≠ 0` killed on the right by `J(R)`; i.e. `l(J)` is an
essential left ideal. -/
theorem exists_mul_ne_zero_mul_jacobson (hN : IsNoetherianRing Rᵐᵒᵖ) (hpi : P_95.left R)
    {x : R} (hx : x ≠ 0) : ∃ y : R, y * x ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, y * x * j = 0 := by
  have hwf := wellFoundedGT_of_isNoetherianRing_op hN
  obtain ⟨M, ⟨y, hyx, rfl⟩, hmax⟩ := hwf.has_min
    {N : Submodule Rᵐᵒᵖ R | ∃ y : R, y * x ≠ 0 ∧ N = rightAnnihilator {y * x}}
    ⟨_, 1, by simpa using hx, rfl⟩
  refine ⟨y, hyx, fun j hj => ?_⟩
  by_contra hne
  have hle : ∀ s : R, s * (y * x * j) = 0 → s * (y * x) = 0 := by
    intro s hs
    by_contra hs'
    refine hmax (rightAnnihilator {s * y * x}) ⟨s * y, by rwa [mul_assoc s y x], rfl⟩
      (lt_of_le_of_ne (fun a ha => ?_) fun heq => ?_)
    · rw [mem_rightAnnihilator_singleton] at ha ⊢
      rw [mul_assoc s y x, mul_assoc, ha, mul_zero]
    · have hjm : j ∈ rightAnnihilator {s * y * x} := by
        rw [mem_rightAnnihilator_singleton, mul_assoc s y x, mul_assoc]
        exact hs
      rw [← heq, mem_rightAnnihilator_singleton] at hjm
      exact hne hjm
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hpi (y * x * j) (y * x) hle
  have hu : IsUnit (1 - j * c) :=
    TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (Ideal.mul_mem_right c _ hj)
  have h0 : y * x * (1 - j * c) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
  exact hyx (hu.mul_left_eq_zero.mp h0)

/-- **N&Y Lemma 8.6(1)**: a right Noetherian, left P-injective ring has nilpotent Jacobson
radical. -/
theorem isNilpotent_jacobson (hN : IsNoetherianRing Rᵐᵒᵖ) (hpi : P_95.left R) :
    IsNilpotent (Ring.jacobson R) := by
  have hwf := wellFoundedGT_of_isNoetherianRing_op hN
  set J : Ideal R := Ring.jacobson R with hJ
  let A : ℕ →o Submodule Rᵐᵒᵖ R :=
    ⟨fun n => leftAnnRight (J ^ n), fun n m hnm a ha j hj => ha j (Ideal.pow_le_pow_right hnm hj)⟩
  obtain ⟨n₀, hn₀⟩ := WellFoundedGT.monotone_chain_condition A
  set k := n₀ + 1 with hk
  have hstab : leftAnnRight (J ^ (k + k)) ≤ leftAnnRight (J ^ k) := by
    have h1 : A n₀ = A (k + k) := hn₀ _ (by omega)
    have h2 : A n₀ = A k := hn₀ _ (by omega)
    change A (k + k) ≤ A k
    rw [← h1, h2]
  have hJk : J ^ k ≤ J := Ideal.pow_le_self (by omega)
  refine ⟨k, ?_⟩
  rw [Ideal.zero_eq_bot]
  by_contra hne
  have h1 : (1 : R) ∉ leftAnnRight (J ^ k) := by
    intro h
    refine hne (le_bot_iff.mp fun j hj => ?_)
    rw [Submodule.mem_bot]
    simpa using h j hj
  obtain ⟨M, ⟨x, hx, rfl⟩, hmax⟩ := hwf.has_min
    {N : Submodule Rᵐᵒᵖ R | ∃ x : R, x ∉ leftAnnRight (J ^ k) ∧ N = rightAnnihilator {x}}
    ⟨_, 1, h1, rfl⟩
  have hx2 : x ∉ leftAnnRight (J ^ (k + k)) := fun h => hx (hstab h)
  have hbj : ∃ b ∈ J ^ k, ∃ j ∈ J ^ k, x * b * j ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hx2 fun w hw => ?_
    rw [show J ^ (k + k) = J ^ k * J ^ k from Submodule.pow_add _ (by omega)] at hw
    refine Submodule.mul_induction_on hw (fun b hb j hj => ?_) fun p q hp hq => ?_
    · rw [← mul_assoc]; exact hall b hb j hj
    · rw [mul_add, hp, hq, add_zero]
  obtain ⟨b, hb, j, hj, hxbj⟩ := hbj
  have hxb : x * b ≠ 0 := fun h => hxbj (by rw [h, zero_mul])
  obtain ⟨y, hyxb, hyJ⟩ := exists_mul_ne_zero_mul_jacobson hN hpi hxb
  refine hmax (rightAnnihilator {y * x}) ⟨y * x, fun h => ?_, rfl⟩
    (lt_of_le_of_ne (fun a ha => ?_) fun heq => ?_)
  · exact hyxb (by rw [← mul_assoc]; exact h b hb)
  · rw [mem_rightAnnihilator_singleton] at ha ⊢
    rw [mul_assoc, ha, mul_zero]
  · have hm : b * j ∈ rightAnnihilator {y * x} := by
      rw [mem_rightAnnihilator_singleton]
      simpa only [mul_assoc] using hyJ j (hJk hj)
    rw [← heq, mem_rightAnnihilator_singleton, ← mul_assoc] at hm
    exact hxbj hm

end T_100109Aux

variable {R : Type u} [Ring R]

/-- **T_100109** (not a DaRT `LOG` id; rule in `T_100109/LOG.yaml`): Nicholson–Yousif, *Quasi-Frobenius
Rings*, Lemma 8.6(1), p. 204 — a **right Noetherian, left P-injective** ring has nilpotent
Jacobson radical.  Stated exactly as the entry. -/
@[dart_ring_theorem]
theorem T_100109 : P_64.right R ∧ P_95.left R → P_21 R := fun ⟨hN, hpi⟩ =>
  T_100109Aux.isNilpotent_jacobson hN hpi

end DartLean
