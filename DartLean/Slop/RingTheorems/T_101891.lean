module

public import DartLean.Slop.Injectivity.ReversibleMininjective
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

open RevMin

variable {R : Type u} [Ring R]

/-! # `T_101891`: a reversible left distributive ring is right mininjective

*"ring is reversible AND ring is distributive on the left ===> ring is mininjective on the
right"* (`T_101891/LOG.yaml`, side codes `0:35 ∧ 2:104 ⟹ 3:179`).

**Proof.** (no published source is known).  If `R` is not right
mininjective, `RevMin.exists_setup` gives `k, y` with `Rk ∩ Ry = 0` and `l(y) = l(k)`.  Let
`Δ = R(k + y) ⊆ Rk + Ry`.  If `r (k + y) = c k` then `r y = (c - r) k ∈ Rk ∩ Ry = 0`, so
`r ∈ l(y) = l(k)` and `r (k + y) = 0`: `Δ ∩ Rk = 0`, and symmetrically `Δ ∩ Ry = 0`.
Distributivity gives `Δ = Δ ∩ (Rk + Ry) = 0`, so `k = -y ∈ Rk ∩ Ry = 0`, a contradiction. -/

@[dart_ring_theorem]
theorem T_101891 : P_35 R ∧ P_104.left R → P_179.right R := by
  rintro ⟨h35, h104⟩
  by_contra hn
  obtain ⟨k, y, h⟩ := exists_setup h35 hn
  have hdist : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := h104
  have hbot := inf_eq_bot h
  set Δ : Ideal R := Ideal.span {k + y} with hΔ
  have hle : Δ ≤ Ideal.span ({k} : Set R) ⊔ Ideal.span ({y} : Set R) := by
    rw [hΔ, Ideal.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self k) (Ideal.mem_span_singleton_self y)
  have h1 : Δ ⊓ Ideal.span ({k} : Set R) = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz1, hz2⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz2
    have hry : r * y ∈ Ideal.span ({k} : Set R) ⊓ Ideal.span ({y} : Set R) := by
      refine ⟨Ideal.mem_span_singleton'.mpr ⟨c - r, ?_⟩, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
      rw [sub_mul, hc, mul_add]
      abel
    rw [hbot] at hry
    have hry0 : r * y = 0 := hry
    rw [mul_add, hry0, mul_k_eq_zero_of_mul_y h hry0, add_zero]
    exact Submodule.zero_mem _
  have h2 : Δ ⊓ Ideal.span ({y} : Set R) = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz1, hz2⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz2
    have hrk : r * k ∈ Ideal.span ({k} : Set R) ⊓ Ideal.span ({y} : Set R) := by
      refine ⟨Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩, Ideal.mem_span_singleton'.mpr ⟨c - r, ?_⟩⟩
      rw [sub_mul, hc, mul_add]
      abel
    rw [hbot] at hrk
    have hrk0 : r * k = 0 := hrk
    rw [mul_add, hrk0, mul_y_eq_zero_of_mul_k h hrk0, add_zero]
    exact Submodule.zero_mem _
  have hΔ0 : Δ = ⊥ := by
    have := hdist Δ (Ideal.span {k}) (Ideal.span {y})
    rwa [inf_eq_left.mpr hle, h1, h2, bot_sup_eq] at this
  have hky : k + y = 0 := by
    have : k + y ∈ Δ := Ideal.mem_span_singleton_self _
    rwa [hΔ0] at this
  apply h.y_nmem
  have : y = (-1 : R) * k := by
    rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_right hky
  rw [this]
  exact Ideal.mem_span_singleton'.mpr ⟨-1, rfl⟩

end DartLean
