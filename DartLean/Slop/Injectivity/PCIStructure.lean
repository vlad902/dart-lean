module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.Socle.SocleDomain
public import DartLean.Slop.RingTheorems.T_55
public import DartLean.Slop.RingTheorems.T_80
public import DartLean.Slop.RingTheorems.T_201
public import DartLean.Slop.RingTheorems.T_370
public import DartLean.Slop.RingTheorems.T_100011

@[expose] public section

universe u

namespace DartLean

/-! # Consequences of the PCI structure theorem

Faith (*When are proper cyclics injective?*, Pacific J. Math. **45** (1973), 97–112) and Damiano
(*A right PCI ring is right Noetherian*, Proc. AMS **77** (1979), 11–14): a PCI ring is
semisimple or a simple Noetherian Ore domain (`Damiano.thm1`, `T_100011`, left-handed here).
This file draws the consequences used by `T_100402` and `T_100418`:

* `p144_of_isLeftPCIRing` — a (left) PCI ring is compressible;
* `p106_left_of_isLeftPCIRing` — a left PCI ring is left Ikeda–Nakayama;
* `p107_left_of_isLeftPCIRing`, `p107_right_of_isLeftPCIRing` — a left PCI ring is simple-injective
  on both sides.
-/

variable {R : Type u} [Ring R]

/-- A domain has only the idempotents `0` and `1`, so it is Abelian (`P_40`). -/
theorem p40_of_isDomain [IsDomain R] : P_40 R := by
  intro e he x
  have h0 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp h0 with rfl | h1
  · simp
  · rw [sub_eq_zero.mp h1]; simp

/-- **A left PCI ring is compressible**: semisimple rings are principal ideal rings
(`p144_of_isPrincipalIdealRing`), and domains are Abelian (`T_370`). -/
theorem p144_of_isLeftPCIRing (h : P_147.left R) : P_144 R := by
  rcases Damiano.thm1 h with hss | ⟨hdom, -, -, -⟩
  · exact p144_of_isPrincipalIdealRing
  · exact T_370 p40_of_isDomain

/-- A semisimple ring is quasi-Frobenius (`P_19`). -/
theorem p19_of_isSemisimpleRing [IsSemisimpleRing R] : P_19 R :=
  ⟨(inferInstance : IsNoetherianRing R), Module.injective_of_isSemisimpleRing R R⟩

/-- A domain that is not semisimple (i.e. not a division ring) has zero left socle: an element
with a left inverse in a domain is a unit, so some nonzero element has no left inverse. -/
theorem socle_eq_bot_of_isDomain_of_not_isSemisimpleRing [IsDomain R]
    (hns : ¬ IsSemisimpleRing R) : Ring.socle R = ⊥ := by
  by_contra hne
  apply hns
  have hsimple : IsSimpleModule R R := by
    refine isSimpleModule_self_iff_isUnit.mpr ⟨inferInstance, fun x hx0 => ?_⟩
    by_contra hxu
    refine hne (socle_eq_bot_of_not_mul_eq_one hx0 fun r hr => hxu ?_)
    have hxr : x * r = 1 := by
      have h1 : (x * r - 1) * x = 0 := by rw [sub_mul, mul_assoc, hr, mul_one, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hx0)
    exact ⟨⟨x, r, hxr, hr⟩, rfl⟩
  exact (inferInstance : IsSemisimpleModule R R)

/-- **A left PCI ring is left Ikeda–Nakayama.**  Semisimple: QF ⟹ dual ⟹ IN (`T_80`, `T_201`).
Otherwise a left Ore domain (`T_100011`) ⟹ left IN (`T_55`). -/
theorem p106_left_of_isLeftPCIRing (h : P_147.left R) : P_106.left R := by
  by_cases hss : P_5 R
  · have : IsSemisimpleRing R := hss
    exact (T_201 ((T_80.mp p19_of_isSemisimpleRing).2)).1
  · exact T_55 (T_100011 ⟨h, hss⟩).2.2

/-- Over a semisimple ring or a non-semisimple domain, `R` is left simple-injective. -/
theorem p107_left_of_semisimple_or_domain (h : IsSemisimpleRing R ∨ IsDomain R) :
    P_107.left R := by
  by_cases hss : IsSemisimpleRing R
  · exact P_107_left_of_P_80_left (Module.injective_of_isSemisimpleRing R R)
  · have : IsDomain R := h.resolve_left hss
    exact P_107_left_of_socle_eq_bot (socle_eq_bot_of_isDomain_of_not_isSemisimpleRing hss)

/-- **A left PCI ring is left simple-injective.** -/
theorem p107_left_of_isLeftPCIRing (h : P_147.left R) : P_107.left R := by
  rcases Damiano.thm1 h with hss | ⟨hdom, -, -, -⟩
  · exact p107_left_of_semisimple_or_domain (Or.inl hss)
  · exact p107_left_of_semisimple_or_domain (Or.inr hdom)

/-- **A left PCI ring is right simple-injective.** -/
theorem p107_right_of_isLeftPCIRing (h : P_147.left R) : P_107.right R := by
  change P_107.left Rᵐᵒᵖ
  rcases Damiano.thm1 h with hss | ⟨hdom, -, -, -⟩
  · have : IsSemisimpleRing Rᵐᵒᵖ := P_5.symmetric hss
    exact p107_left_of_semisimple_or_domain (Or.inl this)
  · have : IsDomain Rᵐᵒᵖ := P_8.symmetric hdom
    exact p107_left_of_semisimple_or_domain (Or.inr this)

end DartLean
