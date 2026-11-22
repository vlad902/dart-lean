module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingTheorems.T_100118
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily

@[expose] public section

universe u

namespace DartLean

/-! # `T_100609` — an almost maximal ring with nonzero socle is a maximal ring

Commutativity (`0:1`) is listed because `P_174`/`P_171` are `commutative_only`; it is already
implied by `P_174`.

**Proof.**
* *`R` not a domain*: `R` is maximal by `T_100118_gen` (T_100118, Zelinsky's extension argument: for
  `xy = 0`, `x, y ≠ 0`, both `xR ≅ R ⧸ ann x` and `R ⧸ xR` are linearly compact).
* *`R` a domain*: a minimal ideal `T` exists (the socle is the supremum of the minimal ideals).
  Pick `a ∈ T`, `a ≠ 0`.  For `x ≠ 0`, `(a x) ⊆ T` is nonzero, so `(a x) = T ∋ a`: `a = r a x`,
  and cancelling `a` gives `r x = 1`.  So `R` is a field, hence (Artinian) linearly compact.

**Citation.**  None as stated (cf. Brandal LNM 723, Gill 1971, Vámos 1975, Faith *Rings and
Things*): Brandal's remark covers only the Noetherian / valuation non-domain case; the domain case
is elementary.  This project's own proof. -/

variable {R : Type u} [Ring R]

/-- A commutative domain with a minimal ideal is a field. -/
theorem isField_of_isDomain_of_socle_ne_bot {A : Type u} [CommRing A] [IsDomain A]
    (hs : Ring.socle A ≠ ⊥) : IsField A := by
  obtain ⟨T, hT⟩ : ∃ T : Ideal A, IsAtom T := by
    by_contra hno
    push Not at hno
    apply hs
    rw [socle_eq_sSup_atoms, sSup_eq_bot]
    exact fun T hT => absurd hT (hno T)
  obtain ⟨a, haT, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT.1
  refine ⟨exists_pair_ne A, mul_comm, fun {x} hx => ?_⟩
  have hle : Ideal.span {a * x} ≤ T := (Ideal.span_singleton_le_iff_mem _).2 (T.mul_mem_right x haT)
  have hne : Ideal.span {a * x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero ha hx
  have heq : Ideal.span {a * x} = T := (hT.le_iff.mp hle).resolve_left hne
  rw [← heq, Ideal.mem_span_singleton'] at haT
  obtain ⟨r, hr⟩ := haT
  refine ⟨r, mul_left_cancel₀ ha ?_⟩
  linear_combination hr

/-- **T_100609** (`0:1 ∧ 0:174 ∧ 2:100 ⟹ 0:171`): *an almost maximal ring with nonzero socle is a
maximal ring.* -/
@[dart_ring_theorem]
theorem T_100609 : P_1 R ∧ P_174 R ∧ P_100.left R → P_171 R := by
  rintro ⟨-, h174, hs⟩
  have hcomm : IsMulCommutative R := h174.fst
  by_cases hdom : P_8 R
  · let : CommRing R := IsMulCommutative.instCommRing
    have : IsDomain R := hdom
    exact P_171_of_isField (isField_of_isDomain_of_socle_ne_bot hs)
  · exact T_100118 ⟨h174, hdom⟩

/-- **T_100609, mirror** (`0:1 ∧ 0:174 ∧ 3:100 ⟹ 0:171`). -/
theorem T_100609_right : P_1 R ∧ P_174 R ∧ P_100.right R → P_171 R := by
  rintro ⟨h1, h174, hs⟩
  exact T_100609 ⟨h1, h174,
    (RingProperty.left_iff_right_of_isMulCommutative h174.fst).mpr hs⟩

end DartLean
