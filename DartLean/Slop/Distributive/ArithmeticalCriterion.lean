module

public import DartLean.Slop.RingProperties.P_159.Def
public import Mathlib.Tactic.LinearCombination

@[expose] public section

universe u

namespace DartLean

/-! # The elementwise criterion for an arithmetical ring

A commutative ring has a distributive ideal lattice (this repo's definition of DART's
`PROP_000159`, *arithmetical*) if and only if it satisfies a purely **elementwise `∀∃` criterion**:

> for all `a b : R` there are `s t u v : R` with `s + t = 1`, `s * b = u * a` and `t * a = v * b`.

In ideal-quotient language this is the classical statement
`1 ∈ ((a) : b) + ((b) : a)` for all `a, b ∈ R` — see C. U. Jensen, *Arithmetical rings*, Acta Math.
Acad. Sci. Hungar. **17** (1966), 115–123, and L. Fuchs, *Über die Ideale arithmetischer Ringe*,
Comment. Math. Helv. **23** (1949), 334–341.  (`s` is a witness that `s * b ∈ (a)`, `t = 1 - s` a
witness that `t * a ∈ (b)`.)

## Why this form is worth isolating

Both directions below are short and completely elementary — in particular **no localization**.
That matters for the products column:

* The criterion is a `∀ a b, ∃ …` statement in which every equation is checked coordinatewise, so
  it transfers to an **arbitrary** product `∏ᵢ Rᵢ` by classical choice (`arithCriterion_pi`), with
  no hypothesis on the index type at all.  This is what makes `MP_6_P_159` true.
* The ideal-lattice route does *not* do this: the decomposition
  `Ideal (∀ i, R i) ≃o ∀ i, Ideal (R i)` (`PiIdeal.piIdealOrderIso`,
  `DartLean/Slop/Products/PiIdealLattice.lean`) needs `Finite ι` — for an infinite index type the ideal
  lattice of the product is strictly larger than the product of the ideal lattices (the ideals
  supported on a non-principal filter of coordinates are not of the form `Ideal.pi`).

Together with `DartLean/Slop/Distributive/Arithmetical.lean` (`distrib_iff_forall_localization_total` /
`P_159_iff_commRing`, Jensen's theorem: distributive `↔` every localization at a maximal ideal is
uniserial) this gives a **third** equivalent form of arithmeticity; nothing here depends on that
file. -/

/-- **The elementwise criterion for arithmeticity**: `1 ∈ ((a) : b) + ((b) : a)` for all `a b : R`,
spelled out with explicit witnesses.

`s * b = u * a` says `s ∈ ((a) : b)`, `t * a = v * b` says `t ∈ ((b) : a)`, and `s + t = 1`.
See `distrib_iff_arithCriterion`. -/
def ArithCriterion (R : Type u) [CommRing R] : Prop :=
  ∀ a b : R, ∃ s t u v : R, s + t = 1 ∧ s * b = u * a ∧ t * a = v * b

/-- **Distributive ideal lattice ⟹ the elementwise criterion.**

Apply distributivity to `I = (a)`, `J = (a + b)`, `K = (b)`.  Since `a = (a + b) - b` we have
`a ∈ I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)`, so `a = p + q` with `p ∈ (a) ⊓ (a+b)` and `q ∈ (a) ⊓ (b)`.
Writing `p = r * (a + b)`, `p = r' * a` and `q = w * b`:

* `r * a + r * b = r' * a` gives `r * b = (r' - r) * a`, i.e. `r ∈ ((a) : b)`;
* `r * (a + b) + w * b = a` gives `(1 - r) * a = (r + w) * b`, i.e. `1 - r ∈ ((b) : a)`.

So `s = r`, `t = 1 - r` works. -/
theorem arithCriterion_of_distrib {R : Type u} [CommRing R]
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) : ArithCriterion R := by
  intro a b
  have ha : a ∈ Ideal.span {a} ⊓ (Ideal.span {a + b} ⊔ Ideal.span {b}) := by
    refine ⟨Ideal.mem_span_singleton_self a, ?_⟩
    have hab : (a + b) - b ∈ Ideal.span {a + b} ⊔ Ideal.span {b} :=
      sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    simpa using hab
  rw [h] at ha
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp ha
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hp.2
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hp.1
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hq.2
  refine ⟨r, 1 - r, r' - r, r + w, by ring, ?_, ?_⟩
  · linear_combination hr - hr'
  · linear_combination -hr - hw - hpq

/-- **The elementwise criterion ⟹ distributive ideal lattice.**

The inclusion `⊇` holds in any lattice.  For `⊆`, take `x ∈ I ⊓ (J ⊔ K)` and split `x = y + z`
with `y ∈ J`, `z ∈ K`.  Applying the criterion to the pair `(y, z)` gives `s + t = 1`,
`s * z = u * y` and `t * y = v * z`, whence

* `s * x = s * y + s * z = (s + u) * y ∈ J`, and `s * x ∈ I`, so `s * x ∈ I ⊓ J`;
* `t * x = t * y + t * z = (v + t) * z ∈ K`, and `t * x ∈ I`, so `t * x ∈ I ⊓ K`;
* `x = (s + t) * x = s * x + t * x ∈ (I ⊓ J) ⊔ (I ⊓ K)`. -/
theorem distrib_of_arithCriterion {R : Type u} [CommRing R] (h : ArithCriterion R)
    (I J K : Ideal R) : I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hxI, hxJK⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxJK
  obtain ⟨s, t, u, v, hst, hsz, hty⟩ := h y z
  have hsx : s * x ∈ I ⊓ J := by
    refine ⟨I.mul_mem_left _ hxI, ?_⟩
    have hval : s * x = (s + u) * y := by rw [← hyz, mul_add, hsz]; ring
    rw [hval]
    exact J.mul_mem_left _ hy
  have htx : t * x ∈ I ⊓ K := by
    refine ⟨I.mul_mem_left _ hxI, ?_⟩
    have hval : t * x = (v + t) * z := by rw [← hyz, mul_add, hty]; ring
    rw [hval]
    exact K.mul_mem_left _ hz
  have hx : x = s * x + t * x := by rw [← add_mul, hst, one_mul]
  rw [hx]
  exact Submodule.add_mem_sup hsx htx

/-- **Distributivity of the ideal lattice is an elementwise `∀∃` condition.**  Jensen's / Fuchs'
characterization of arithmetical rings, `1 ∈ ((a) : b) + ((b) : a)`. -/
theorem distrib_iff_arithCriterion (R : Type u) [CommRing R] :
    (∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) ↔ ArithCriterion R :=
  ⟨arithCriterion_of_distrib, fun h => distrib_of_arithCriterion h⟩

/-- `P_159` ("arithmetical") for a commutative ring is exactly `ArithCriterion`.  A third
equivalent form, alongside the distributive ideal lattice (`P_159`'s definition) and DART's own
"every localization at a maximal ideal is uniserial" (`P_159_iff_commRing`,
`DartLean/Slop/Distributive/Arithmetical.lean`). -/
theorem P_159_iff_arithCriterion (R : Type u) [CommRing R] :
    P_159 R ↔ ArithCriterion R := by
  constructor
  · rintro ⟨_, h⟩
    exact arithCriterion_of_distrib h
  · exact fun h => ⟨inferInstance, fun I J K => distrib_of_arithCriterion h I J K⟩

/-- **The criterion is coordinatewise, hence survives arbitrary products.**  Given `a b : ∀ i, R i`
choose witnesses in each factor and assemble them by `funext`; the index type is completely
unconstrained (no `Finite`, no `Nonempty`).

This is the whole content of `MP_6_P_159`, and the reason arithmeticity behaves better than the
ideal-lattice-decomposition properties, whose product proofs need `Finite ι`
(`PiIdeal.piIdealOrderIso`, `DartLean/Slop/Products/PiIdealLattice.lean`). -/
theorem arithCriterion_pi {ι : Type u} (R : ι → Type u) [∀ i, CommRing (R i)]
    (h : ∀ i, ArithCriterion (R i)) : ArithCriterion (∀ i, R i) := by
  classical
  intro a b
  choose s t u v hst hsb hta using fun i => h i (a i) (b i)
  exact ⟨s, t, u, v, funext hst, funext hsb, funext hta⟩

end DartLean
