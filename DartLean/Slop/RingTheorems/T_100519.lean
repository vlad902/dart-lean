module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100519` — a Dedekind-finite continuous ring is co-Hopfian on the same side

**Citation:** W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings* (DaRT `PUB_000034`),
Proposition 1.46, p. 25 (`T_100519/CITE.yaml`): the proof of its second implication shows that in a
right C2 ring an element `x` with `r(x) = 0` satisfies `Rx = R` (`xR ≅ R` is a summand, so
`Rx = Rg` with `g² = g`, and `1 - g ∈ r(x) = 0`).  Dedekind finiteness then upgrades the one-sided
inverse to a unit.  This is the C2 analogue of Nicholson–Yousif Theorem 5.13 and generalizes DaRT's
`LOG_000203` (Dedekind finite ∧ right P-injective ⟹ right co-Hopfian), since right P-injective
rings are right C2.

**Proof** (left-handed, as `P_92`/`P_83` are stated).  Let `y x = 0 → y = 0`.  Then `r ↦ r x` is
an isomorphism `R ≅ R x`, so (C2) makes `R x` a summand: `1 = c x + v` with `v` in a complement.
Then `x v = x - x c x ∈ R x ∩ complement = 0`, so `(x c - 1) x = 0`, whence `x c = 1`; Dedekind
finiteness gives `c x = 1`.

**Strengthening.** Only condition (C2) of continuity is used (DaRT has no C2 column, so the row
keeps `PROP_000092`).  Dedekind finiteness cannot be dropped: `RING_000015` (`End(V_ℚ)`, `V` of
countable dimension) is right self-injective, hence right continuous, but the right shift has zero
right annihilator and is not a unit. -/

/-- **Core of T_100519.**  A Dedekind-finite ring satisfying (C2) on left ideals (in particular a left
continuous one, `P_92`) is left co-Hopfian (`P_83`): every element with zero left annihilator is
a unit. -/
theorem P_83_of_P_92_of_isDedekindFinite (S : Type u) [Ring S] (hc : P_92.left S)
    (hdf : IsDedekindFiniteMonoid S) : P_83.left S := by
  obtain ⟨-, hC2⟩ := hc
  intro x hx
  let f : S →ₗ[S] S := LinearMap.toSpanSingleton S S x
  have hf : Function.Injective f := fun a b hab => by
    have h' : a * x = b * x := hab
    exact sub_eq_zero.mp (hx _ (by rw [sub_mul, h', sub_self]))
  let e1 : S ≃ₗ[S] LinearMap.range f := LinearEquiv.ofInjective f hf
  let e2 : LinearMap.range f ≃ₗ[S] (S ∙ x) :=
    LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range S S x).symm
  let e3 : (⊤ : Submodule S S) ≃ₗ[S] S := LinearEquiv.ofTop ⊤ rfl
  obtain ⟨I', hI'⟩ := hC2 (S ∙ x) ⊤ ⟨⊥, isCompl_top_bot⟩
    ⟨(e1.trans e2).symm.trans e3.symm⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hI'.sup_eq_top ▸ Submodule.mem_top :
    (1 : S) ∈ (S ∙ x) ⊔ I')
  have hxv : x * v = 0 := by
    have h1 : x * v ∈ (S ∙ x) := by
      have : x * v = x - x * u := by
        rw [eq_sub_iff_add_eq, add_comm, ← mul_add, huv, mul_one]
      rw [this]
      exact sub_mem (Submodule.mem_span_singleton_self x) ((S ∙ x).smul_mem x hu)
    have h2 : x * v ∈ I' := I'.smul_mem x hv
    have := hI'.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩
    exact (Submodule.mem_bot S).mp this
  obtain ⟨c, hcu⟩ := Submodule.mem_span_singleton.mp hu
  have hxc : x * c = 1 := by
    have hxu : x * u = x := by
      rw [← add_zero (x * u), ← hxv, ← mul_add, huv, mul_one]
    have : (x * c - 1) * x = 0 := by
      rw [sub_mul, mul_assoc, ← smul_eq_mul c x, hcu, hxu, one_mul, sub_self]
    exact sub_eq_zero.mp (hx _ this)
  exact ⟨⟨x, c, hxc, mul_eq_one_comm.mp hxc⟩, rfl⟩

variable {R : Type u} [Ring R]

/-- **T_100519, mirror reading** (DaRT side codes `2 ∧ 0 ⟹ 2`): left continuous and Dedekind finite
imply left co-Hopfian.  The engine applies this mirror automatically (`symmetric: false`). -/
theorem T_100519_left : P_92.left R ∧ P_41 R → P_83.left R := fun ⟨hc, hdf⟩ =>
  P_83_of_P_92_of_isDedekindFinite R hc hdf

/-- **T_100519** (DaRT side codes `3 ∧ 0 ⟹ 3`, `symmetric: false`): a right continuous, Dedekind-finite
ring is right co-Hopfian. -/
@[dart_ring_theorem]
theorem T_100519 : P_92.right R ∧ P_41 R → P_83.right R := fun ⟨hc, hdf⟩ =>
  P_83_of_P_92_of_isDedekindFinite Rᵐᵒᵖ hc (P_41.symmetric hdf)

end DartLean
