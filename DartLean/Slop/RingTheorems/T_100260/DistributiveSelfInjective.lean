module

public import DartLean.Slop.Injectivity.SelfInjective
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Duo.YuQuasiDuo

/-! # Left distributive + left self-injective ⟹ right distributive

Tuganbaev, *Semidistributive Modules and Rings* (1998), Theorem 8.21(2) / Proposition 8.11 for
`M = ₐA`.  Tuganbaev goes through Hom-modules into injective hulls of simple subfactors; the proof
here is a short annihilator argument.

* `distrib_of_forall_mem_span`: a module `M` is distributive as soon as, for all `x y : M`,
  `x ∈ (Sx ⊓ Sy) ⊔ (Sx ⊓ S(x - y))` (the distributive law for the three cyclic submodules
  `Sx`, `Sy`, `S(x - y)`, which already gives the general law).
* `exists_add_of_P_104_left_of_injective`: the elementwise form of right distributivity.  Over a
  left self-injective ring, `r(l(a)) = aR`, so `xR ⊓ yR = r(l(x) ⊔ l(y))`.  With `z = x - y`,
  left distributivity gives `(l x ⊔ l y) ⊓ (l x ⊔ l z) = l x ⊔ (l y ⊓ l z) = l x`
  (as `l y ⊓ l z ⊆ l (y + z)`), so `x` right-annihilates that intersection, and the
  Ikeda–Nakayama identity (`exists_add_of_inf_rightAnn`) splits `x = u + v` with
  `u ∈ r(l x ⊔ l y) = xR ⊓ yR`, `v ∈ r(l x ⊔ l z) = xR ⊓ zR`.
* `P_104_right_of_P_104_left_of_P_80_left` and its mirror. -/

@[expose] public section

universe u v

namespace DartLean

namespace DistributiveSelfInjective

open MulOpposite

/-- The distributive law for a module reduces to the cyclic triples `Sx`, `Sy`, `S(x - y)`. -/
theorem distrib_of_forall_mem_span {S : Type u} [Ring S] {M : Type v} [AddCommGroup M]
    [Module S M]
    (h : ∀ x y : M, x ∈ (Submodule.span S {x} ⊓ Submodule.span S {y}) ⊔
      (Submodule.span S {x} ⊓ Submodule.span S {x - y}))
    (A B C : Submodule S M) : A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  refine le_antisymm ?_ (le_inf (sup_le inf_le_left inf_le_left)
    (sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)))
  rintro x ⟨hxA, hxBC⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hxBC
  have hx := h (b + c) b
  rw [add_sub_cancel_left] at hx
  have hsx : Submodule.span S {b + c} ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr hxA
  refine (sup_le_sup (inf_le_inf hsx ((Submodule.span_singleton_le_iff_mem _ _).mpr hb))
    (inf_le_inf hsx ((Submodule.span_singleton_le_iff_mem _ _).mpr hc))) hx

variable {R : Type u} [Ring R]

/-- **Right distributivity, elementwise**, for a left distributive left self-injective ring:
every `x` splits as `u + v` with `u ∈ xR ⊓ yR` and `v ∈ xR ⊓ (x - y)R`. -/
theorem exists_add_of_P_104_left_of_injective (hd : P_104.left R)
    (inj : Module.Injective R R) (x y : R) :
    ∃ u v : R, x = u + v ∧ (∃ a, u = x * a) ∧ (∃ b, u = y * b) ∧ (∃ c, v = x * c) ∧
      (∃ d, v = (x - y) * d) := by
  let _ : DistribLattice (Ideal R) := DistribLattice.ofInfSupLe fun a b c => (hd a b c).le
  set z := x - y with hz
  have hmeet : ∀ w ∈ (DartLean.YuQD.lann x ⊔ DartLean.YuQD.lann y) ⊓ (DartLean.YuQD.lann x ⊔ DartLean.YuQD.lann z), w * x = 0 := by
    intro w hw
    rw [← sup_inf_left] at hw
    obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := Submodule.mem_sup.mp hw
    have hy : w₂ * y = 0 := YuQD.mem_lann.mp h₂.1
    have hz' : w₂ * z = 0 := YuQD.mem_lann.mp h₂.2
    have hx : x = y + z := by rw [hz]; abel
    rw [add_mul, YuQD.mem_lann.mp h₁, hx, mul_add, hy, hz', add_zero, zero_add]
  obtain ⟨u, v, huv, hu, hv⟩ := exists_add_of_inf_rightAnn inj _ _ hmeet
  have key : ∀ (a b t : R), (∀ w ∈ DartLean.YuQD.lann a ⊔ DartLean.YuQD.lann b, w * t = 0) →
      (∃ c, t = a * c) ∧ (∃ d, t = b * d) := fun a b t ht =>
    ⟨exists_eq_mul_of_leftAnn_le inj fun w hw =>
      ht w (Submodule.mem_sup_left (YuQD.mem_lann.mpr hw)),
     exists_eq_mul_of_leftAnn_le inj fun w hw =>
      ht w (Submodule.mem_sup_right (YuQD.mem_lann.mpr hw))⟩
  obtain ⟨hu₁, hu₂⟩ := key x y u hu
  obtain ⟨hv₁, hv₂⟩ := key x z v hv
  exact ⟨u, v, huv, hu₁, hu₂, hv₁, hv₂⟩

/-- **Tuganbaev 8.21(2) / 8.11**: a left distributive left self-injective ring is right
distributive. -/
theorem P_104_right_of_P_104_left_of_P_80_left (hd : P_104.left R) (inj : P_80.left R) :
    P_104.right R := by
  intro I J K
  refine distrib_of_forall_mem_span (fun x y => ?_) I J K
  obtain ⟨u, v, huv, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩ :=
    exists_add_of_P_104_left_of_injective hd inj x.unop y.unop
  have hspan : ∀ (s : Rᵐᵒᵖ) (e : R), op (s.unop * e) ∈ Submodule.span Rᵐᵒᵖ {s} :=
    fun s e => Submodule.mem_span_singleton.mpr ⟨op e, rfl⟩
  have hx : x = op u + op v := by rw [← op_add, ← huv, op_unop]
  have hu : op u ∈ Submodule.span Rᵐᵒᵖ {x} ⊓ Submodule.span Rᵐᵒᵖ {y} :=
    ⟨ha ▸ hspan x a, hb ▸ hspan y b⟩
  have hv : op v ∈ Submodule.span Rᵐᵒᵖ {x} ⊓ Submodule.span Rᵐᵒᵖ {x - y} :=
    ⟨hc ▸ hspan x c, by rw [hd', ← unop_sub]; exact hspan (x - y) d⟩
  have h := Submodule.add_mem_sup hu hv
  rwa [← hx] at h

/-- Mirror: right distributive + right self-injective ⟹ left distributive. -/
theorem P_104_left_of_P_104_right_of_P_80_right (hd : P_104.right R) (inj : P_80.right R) :
    P_104.left R :=
  (RingProperty.left_iff_right_op R).mpr
    (P_104_right_of_P_104_left_of_P_80_left (R := Rᵐᵒᵖ) hd inj)

end DistributiveSelfInjective

end DartLean
