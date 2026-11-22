module

public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_75.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Max rings and divisible modules

A divisible module over a commutative non-field has no maximal submodule, and max rings pass to
surjective images. -/

/-- **A divisible module over a commutative ring that is not a field has no maximal submodule.**

Let `x` be a nonunit and suppose every nonzero `a` acts surjectively on `M`.  If `N` were a coatom,
pick `k ∉ N`, so `N ⊔ A k = M`.  Write `k = x • k'` and `k' = n + r • k` (`n ∈ N`); then
`a := 1 - x r` satisfies `a • k = x • n ∈ N`, and `a ≠ 0` since `x` is not a unit.  As
`M = N + A k`, this gives `a • M ⊆ N`, while `a • M = M` by divisibility: `N = ⊤`. -/
theorem not_exists_isCoatom_of_divisible {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (x : A) (hx0 : x ≠ 0) (hx : ¬ IsUnit x)
    (hdiv : ∀ a : A, a ≠ 0 → ∀ m : M, ∃ m' : M, a • m' = m) :
    ¬ ∃ N : Submodule A M, IsCoatom N := by
  rintro ⟨N, hN⟩
  obtain ⟨k, hk⟩ : ∃ k, k ∉ N := by
    by_contra h
    push Not at h
    exact hN.1 (eq_top_iff.mpr fun m _ => h m)
  have hsup : N ⊔ Submodule.span A {k} = ⊤ := by
    refine hN.2 _ (lt_of_le_of_ne le_sup_left fun he => hk ?_)
    rw [he]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self k)
  have hspan : ∀ z : M, ∃ n ∈ N, ∃ r : A, z = n + r • k := by
    intro z
    have hz : z ∈ N ⊔ Submodule.span A {k} := hsup ▸ Submodule.mem_top
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨n, hn, r, rfl⟩
  obtain ⟨k', hk'⟩ := hdiv x hx0 k
  obtain ⟨n, hn, r, hnr⟩ := hspan k'
  have hak : (1 - x * r) • k ∈ N := by
    have : (1 - x * r) • k = x • n := by
      conv_lhs => rw [sub_smul, one_smul, mul_smul]
      conv_lhs => enter [1]; rw [← hk', hnr]
      rw [smul_add]; abel
    rw [this]; exact N.smul_mem x hn
  have ha0 : (1 - x * r) ≠ 0 := by
    intro h
    exact hx (isUnit_iff_exists_inv.mpr ⟨r, (sub_eq_zero.mp h).symm⟩)
  refine hN.1 (eq_top_iff.mpr fun z _ => ?_)
  obtain ⟨z', rfl⟩ := hdiv _ ha0 z
  obtain ⟨n', hn', s, rfl⟩ := hspan z'
  rw [smul_add, smul_comm]
  exact N.add_mem (N.smul_mem _ hn') (N.smul_mem _ hak)

/-- **Max rings pass to surjective images**, in contrapositive form: if `R ↠ S` and some nonzero
`S`-module has no maximal submodule, then `R` is not a (left) max ring. -/
theorem not_P_148_left_of_surjective {R S : Type u} [Ring R] [Ring S] (π : R →+* S)
    (hπ : Function.Surjective π) (M : Type u) [AddCommGroup M] [Module S M] [Nontrivial M]
    (hM : ¬ ∃ N : Submodule S M, IsCoatom N) : ¬ P_148.left R := by
  intro h
  let _ : Module R M := Module.compHom M π
  let e := compHomSubmoduleOrderIsoOfSurjective π hπ M
  obtain ⟨N, hN⟩ := h M inferInstance
  exact hM ⟨e N, (e.isCoatom_iff N).mpr hN⟩

end DartLean
