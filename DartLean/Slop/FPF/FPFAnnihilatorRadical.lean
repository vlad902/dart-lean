module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_48.Def
import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

/-! # Right annihilators in the radical of a left FPF ring -/

namespace DartLean.FPFSASemilocal

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- In a left FPF ring with `I_0`, if `X` is closed under right multiplication and
meets every nonzero two-sided ideal, then its right annihilator `r(X)` lies in `J(R)`. -/
theorem rAnn_le_jacobson (hfpf : P_79.{u}.left R) (h48 : P_48 R) (X : Set R)
    (hXr : ∀ x ∈ X, ∀ r : R, x * r ∈ X)
    (hX : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → ∃ x ∈ I, x ∈ X ∧ x ≠ 0)
    {n : R} (hn : ∀ x ∈ X, x * n = 0) : n ∈ Ring.jacobson R := by
  classical
  -- Step 1: a maximal left ideal missing `X`.
  let 𝒮 : Set (Ideal R) := {L | ∀ x ∈ L, x ∈ X → x = 0}
  obtain ⟨L, -, hLmax⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hchain y hy => by
    refine ⟨sSup c, fun x hx hxX => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨L', hL'c, hxL'⟩ :=
      (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn).mp hx
    exact hc hL'c x hxL' hxX) ⊥ (fun x hx _ => (Submodule.mem_bot R).mp hx)
  have hL : L ∈ 𝒮 := hLmax.prop
  -- `L` is core-free.
  have hcore : ∀ x : R, (∀ s, x * s ∈ L) → x = 0 := by
    intro x hx
    let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {r | ∀ s, r * s ∈ L}
      (fun s => by rw [zero_mul]; exact L.zero_mem)
      (fun ha hb s => by rw [add_mul]; exact L.add_mem (ha s) (hb s))
      (fun ha s => by rw [neg_mul]; exact L.neg_mem (ha s))
      (fun {a b} hb s => by rw [mul_assoc]; exact L.smul_mem a (hb s))
      (fun {a b} ha s => by rw [mul_assoc]; exact ha (b * s))
    by_contra hx0
    have hI : I ≠ ⊥ := by
      intro h
      have hxI : x ∈ I := by
        rw [TwoSidedIdeal.mem_mk']
        · exact hx
      rw [h, TwoSidedIdeal.mem_bot] at hxI
      exact hx0 hxI
    obtain ⟨z, hzI, hzX, hz0⟩ := hX I hI
    have hzI' : ∀ s, z * s ∈ L := by
      rw [TwoSidedIdeal.mem_mk'] at hzI
      exact hzI
    exact hz0 (hL z (by simpa using hzI' 1) hzX)
  obtain ⟨m, a, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum hfpf L hcore
  -- Step 2: every `y k * n'` with `n' ∈ r(X)` lies in `J`.
  have key : ∀ k, ∀ n' : R, (∀ x ∈ X, x * n' = 0) → y k * n' ∈ Ring.jacobson R := by
    intro k n' hn'
    by_contra hJ
    -- the right ideal `y k · r(X)`, as a left ideal of `Rᵐᵒᵖ`
    let Y : Ideal Rᵐᵒᵖ :=
      { carrier := {w | ∃ t : R, (∀ x ∈ X, x * t = 0) ∧ unop w = y k * t}
        add_mem' := by
          rintro w₁ w₂ ⟨t₁, ht₁, e₁⟩ ⟨t₂, ht₂, e₂⟩
          refine ⟨t₁ + t₂, fun x hx => by rw [mul_add, ht₁ x hx, ht₂ x hx, add_zero], ?_⟩
          rw [unop_add, e₁, e₂, mul_add]
        zero_mem' := ⟨0, fun x _ => mul_zero x, by simp⟩
        smul_mem' := by
          rintro c w ⟨t, ht, e⟩
          refine ⟨t * unop c, fun x hx => by rw [← mul_assoc, ht x hx, zero_mul], ?_⟩
          rw [smul_eq_mul, unop_mul, e, mul_assoc] }
    have hY : ¬ Y ≤ Ring.jacobson Rᵐᵒᵖ := by
      intro hle
      refine hJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (hle ?_))
      exact ⟨n', hn', rfl⟩
    obtain ⟨e, ⟨t, ht, he⟩, hee, he0⟩ := P_48.symmetric h48 Y hY
    set u : R := unop e with hu
    have huu : u * u = u := by
      rw [hu, ← unop_mul, hee.eq]
    have hu0 : u ≠ 0 := by simpa [hu] using he0
    -- `u` is killed on the left by `L` and by `X`.
    have hLu : ∀ l ∈ L, l * u = 0 := fun l hl => by
      rw [he, ← mul_assoc, hy k l hl, zero_mul]
    have hXu : ∀ x ∈ X, x * u = 0 := fun x hx => by
      rw [he, ← mul_assoc]; exact ht _ (hXr x hx (y k))
    -- `L ⊔ R u` still misses `X`.
    have hL' : L ⊔ Ideal.span {u} ∈ 𝒮 := by
      intro x hx hxX
      obtain ⟨l, hl, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have h1 : (l + r * u) * u = r * u := by
        rw [add_mul, hLu l hl, zero_add, mul_assoc, huu]
      have hru : r * u = 0 := by rw [← h1]; exact hXu _ hxX
      rw [hru, add_zero] at hxX ⊢
      exact hL l hl hxX
    have huL : u ∈ L :=
      hLmax.eq_of_le hL' le_sup_left ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self u)
    exact hu0 (by rw [← huu]; exact hLu u huL)
  -- Step 3: `n = Σ a k (y k n) ∈ J`.
  have : n = ∑ k, a k * (y k * n) := by
    calc n = (∑ k, a k * y k) * n := by rw [hsum, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  rw [this]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (key k n hn)

end DartLean.FPFSASemilocal
