module

public import DartLean.Slop.Injectivity.FIInjective

@[expose] public section

namespace DartLean

universe u

/-! # FI-injectivity applied to a projection `K ⊕ L → L`

If `K, L` are disjoint left ideals with `L` finitely generated, the projection of `K ⊕ L` onto `L`
has finitely generated image `L`; so in a left FI-injective ring (`P_108`) it is right
multiplication by some `c`, i.e. `K c = 0` and `l c = l` on `L`. -/

namespace FIInjective

variable {R : Type u} [Ring R]

/-- **Projection onto a disjoint summand extends**, for any class of maps that extend as soon as
their image is `L` (FI-injectivity with `L` finitely generated, simple-injectivity with `L`
simple, …). -/
theorem exists_mul_of_disjoint_of_extends {K L : Ideal R} (hKL : Disjoint K L)
    (h : ∀ (T : Ideal R) (f : T →ₗ[R] R), LinearMap.range f = L → IdealHomExtension.Extends f) :
    ∃ c : R, (∀ k ∈ K, k * c = 0) ∧ ∀ l ∈ L, l * c = l := by
  let f0 : R →ₗ.[R] R := ⟨K, 0⟩
  let f1 : R →ₗ.[R] R := ⟨L, L.subtype⟩
  have H : ∀ (x : f0.domain) (y : f1.domain), (x : R) = y → f0 x = f1 y := by
    intro x y hxy
    have hx : (x : R) ∈ K := x.property
    have hy : (y : R) ∈ L := y.property
    rw [hxy] at hx
    have : (y : R) = 0 := Submodule.disjoint_def.mp hKL _ hx hy
    change (0 : R) = (y : R)
    rw [this]
  let F := f0.sup f1 H
  have hval : ∀ (k l : R) (hk : k ∈ K) (hl : l ∈ L) (z : F.domain), k + l = z → F z = l := by
    intro k l hk hl z hz
    refine (LinearPMap.sup_apply H ⟨k, hk⟩ ⟨l, hl⟩ z hz).trans ?_
    change (0 : R) + l = l
    rw [zero_add]
  have hrange : LinearMap.range F.toFun = L := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨k, hk, l, hl, hz⟩ := Submodule.mem_sup.mp z.property
      rw [LinearPMap.toFun_eq_coe, hval k l hk hl z hz]
      exact hl
    · intro l hl
      have hz : l ∈ F.domain := Submodule.mem_sup_right hl
      exact ⟨⟨l, hz⟩, by rw [LinearPMap.toFun_eq_coe, hval 0 l K.zero_mem hl _ (zero_add l)]⟩
  obtain ⟨c, hc⟩ := (extends_iff_exists_mul F.toFun).mp (h F.domain F.toFun hrange)
  refine ⟨c, fun k hk => ?_, fun l hl => ?_⟩
  · have hz : k ∈ F.domain := Submodule.mem_sup_left hk
    rw [← hc k hz, LinearPMap.toFun_eq_coe, hval k 0 hk L.zero_mem _ (add_zero k)]
  · have hz : l ∈ F.domain := Submodule.mem_sup_right hl
    rw [← hc l hz, LinearPMap.toFun_eq_coe, hval 0 l K.zero_mem hl _ (zero_add l)]

/-- **Projection onto a finitely generated disjoint summand extends.** -/
theorem exists_mul_of_disjoint (h : P_108.left R) {K L : Ideal R} (hKL : Disjoint K L)
    (hL : L.FG) : ∃ c : R, (∀ k ∈ K, k * c = 0) ∧ ∀ l ∈ L, l * c = l :=
  exists_mul_of_disjoint_of_extends hKL fun T f hf => h T f (hf ▸ hL)

end FIInjective

end DartLean
