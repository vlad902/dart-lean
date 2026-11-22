module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_104.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101206` — left distributive ∧ DCC on left annihilators ⟹ semicommutative

**Proof.**  Elementary; no published source is known (the shape is that of Tuganbaev,
*Semidistributive Modules and Rings* (1998), 9.5, "left Noetherian ∧ left distributive ⟹ left
invariant", with the chain condition taken on annihilators instead).

*Lemma DL* (no chain condition).  Let `R` be left distributive, `L` a left ideal and `c ∈ R` with
`y ∈ L, yc ∈ L ⟹ yc² ∈ L`.  Then `Lc ⊆ L`.  Put `W = {y ∈ L : yc ∈ L}` (so `Wc ⊆ W`),
`G = {y + yc : y ∈ L} + W` and `K = Lc + W`.  Then `L ⊆ G + K` (`y = (y + yc) + (-y)c`),
`L ∩ G ⊆ W` and `L ∩ K ⊆ W`, so distributivity gives `L = (L ∩ G) + (L ∩ K) ⊆ W`.

*Theorem.*  Fix `b, c`.  The left annihilators `W_k = l({cⁱb : i ≤ k})` descend, so by DCC
`W_n = W_{n+1}` for some `n`.  Then `W_n c ⊆ W_n`, and Lemma DL propagates `W_m c ⊆ W_m` down to
`m = 0`: for `y ∈ W_m` with `yc ∈ W_m` we get `y ∈ W_{m+1}`, hence `yc, yc² ∈ W_{m+1} ⊆ W_m`.
So `ab = 0 ⟹ acb = 0`.  Nontriviality is not used.  The mirror (right distributive ∧ DCC on right
annihilators) follows since semicommutativity is self-dual.
-/

namespace DistributiveDCCAnn

variable {R : Type u} [Ring R]

/-- In a left distributive ring, if `L` is a left ideal and `c ∈ R` with
`y ∈ L ∧ y c ∈ L ⟹ y c² ∈ L`, then `L c ⊆ L`. -/
theorem mul_mem_of_distrib (hD : P_104.toPred R) (L : Ideal R) (c : R)
    (h : ∀ y ∈ L, y * c ∈ L → y * c * c ∈ L) : ∀ y ∈ L, y * c ∈ L := by
  let ρ : R →ₗ[R] R := LinearMap.toSpanSingleton R R c
  have hρ : ∀ y, ρ y = y * c := fun y => rfl
  let W : Ideal R := L ⊓ Submodule.comap ρ L
  have hW : ∀ y, y ∈ W ↔ y ∈ L ∧ y * c ∈ L := fun y => by
    simp [W, hρ]
  have hWc : ∀ y ∈ W, y * c ∈ W := fun y hy => by
    rw [hW] at hy ⊢; exact ⟨hy.2, h y hy.1 hy.2⟩
  let σ : R →ₗ[R] R := LinearMap.id + ρ
  have hσ : ∀ y, σ y = y + y * c := fun y => rfl
  let G : Ideal R := Submodule.map σ L ⊔ W
  let K : Ideal R := Submodule.map ρ L ⊔ W
  have hLG : L ⊓ G ≤ W := by
    rintro g ⟨hgL, hgG⟩
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hgG
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp ha
    have hwL : w ∈ L := ((hW w).mp hw).1
    have hyc : y * c ∈ L := by
      have : y * c = (σ y + w) - y - w := by
        rw [hσ]; abel
      rw [this]; exact L.sub_mem (L.sub_mem hgL hy) hwL
    have hyW : y ∈ W := (hW y).mpr ⟨hy, hyc⟩
    rw [hσ]
    exact W.add_mem (W.add_mem hyW (hWc y hyW)) hw
  have hLK : L ⊓ K ≤ W := by
    rintro z ⟨hzL, hzK⟩
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hzK
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp ha
    have hwL : w ∈ L := ((hW w).mp hw).1
    have hyc : y * c ∈ L := by
      have : y * c = (ρ y + w) - w := by rw [hρ]; abel
      rw [this]; exact L.sub_mem hzL hwL
    have hyW : y ∈ W := (hW y).mpr ⟨hy, hyc⟩
    rw [hρ]
    exact W.add_mem (hWc y hyW) hw
  have hLGK : L ≤ G ⊔ K := by
    intro y hy
    have h1 : σ y ∈ G :=
      Submodule.mem_sup_left (Submodule.mem_map_of_mem hy)
    have h2 : ρ (-y) ∈ K := Submodule.mem_sup_left (Submodule.mem_map_of_mem (L.neg_mem hy))
    have : y = σ y + ρ (-y) := by rw [hσ, hρ, neg_mul]; abel
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  have hLW : L ≤ W := by
    have : L ≤ L ⊓ (G ⊔ K) := le_inf le_rfl hLGK
    rw [hD L G K] at this
    exact this.trans (sup_le hLG hLK)
  intro y hy
  exact ((hW y).mp (hLW hy)).2

/-- The left annihilator of `{cⁱ b : i ≤ m}`, as a left ideal. -/
def annPow (b c : R) (m : ℕ) : Ideal R where
  carrier := {y | ∀ i ≤ m, y * (c ^ i * b) = 0}
  add_mem' {x y} hx hy i hi := by simp [add_mul, hx i hi, hy i hi]
  zero_mem' i _ := zero_mul _
  smul_mem' r y hy i hi := by simp [smul_eq_mul, mul_assoc, hy i hi]

theorem mem_annPow {b c : R} {m : ℕ} {y : R} :
    y ∈ annPow b c m ↔ ∀ i ≤ m, y * (c ^ i * b) = 0 := Iff.rfl

/-- **Core of T_101206.** A left distributive ring with DCC on left annihilators is
semicommutative. -/
theorem semicommutative (hD : P_104.toPred R) (hA : P_90.toPred R) : P_32.toPred R := by
  intro a b hab c
  obtain ⟨n, hn⟩ := hA (fun k => (annPow b c k : Set R))
    (fun k => ⟨{x | ∃ i ≤ k, x = c ^ i * b}, by
      ext y
      simp only [SetLike.mem_coe, mem_annPow, Set.mem_ofPred_eq]
      constructor
      · rintro h x ⟨i, hi, rfl⟩; exact h i hi
      · intro h i hi; exact h _ ⟨i, hi, rfl⟩⟩)
    (fun k y hy i hi => hy i (hi.trans k.le_succ))
  -- `P m`: `annPow m` is closed under right multiplication by `c`.
  have hstep : ∀ m, annPow b c (m + 1) ≤ annPow b c m := fun m y hy i hi =>
    hy i (hi.trans m.le_succ)
  have hPn : ∀ y ∈ annPow b c n, y * c ∈ annPow b c n := by
    intro y hy i hi
    have := (hn hy : y ∈ annPow b c (n + 1)) (i + 1) (by omega)
    rw [pow_succ', mul_assoc] at this
    rwa [mul_assoc]
  have key : ∀ j m, m + j = n → ∀ y ∈ annPow b c m, y * c ∈ annPow b c m := by
    intro j
    induction j with
    | zero => intro m hm; simp only [add_zero] at hm; subst hm; exact hPn
    | succ j ih =>
      intro m hm
      have IH := ih (m + 1) (by omega)
      refine mul_mem_of_distrib hD _ c fun y hy hyc => ?_
      have hy1 : y ∈ annPow b c (m + 1) := by
        intro i hi
        rcases Nat.lt_or_ge i (m + 1) with h | h
        · exact hy i (by omega)
        · obtain rfl : i = m + 1 := by omega
          have := hyc m le_rfl
          rw [pow_succ', mul_assoc, ← mul_assoc y]
          exact this
      exact hstep m (IH _ (IH _ hy1))
  have h0 := key n 0 (by omega) a (fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using hab)
  simpa [mul_assoc] using h0 0 le_rfl

end DistributiveDCCAnn

variable {R : Type u} [Ring R]

/-- **T_101206** (matching `T_101206/LOG.yaml`, side codes `2:104 ∧ 2:90 ⟹ 0:32`):
*left distributive ∧ DCC on left annihilators ⟹ semicommutative.* -/
@[dart_ring_theorem]
theorem T_101206 : P_104.left R ∧ P_90.left R → P_32 R := fun ⟨hD, hA⟩ =>
  DistributiveDCCAnn.semicommutative hD hA

/-- Mirror of **T_101206**: *right distributive ∧ DCC on right annihilators ⟹ semicommutative.* -/
theorem T_101206_right : P_104.right R ∧ P_90.right R → P_32 R := fun ⟨hD, hA⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_32).mpr (DistributiveDCCAnn.semicommutative hD hA)

end DartLean
