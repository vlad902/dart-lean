module

public import DartLean.Slop.ChainConditions.LocalIdempotents

@[expose] public section

namespace DartLean

universe u v

/-! # Equivalent idempotents, lifting along `J(R)`, and Ehrlich's unit-regularity criterion

Two idempotents `e, f` of a ring `R` are *equivalent* (`IsoIdemElem e f`) when `Re ≅ Rf` as left
`R`-modules.  A left-module map `Re → Rf` is right multiplication by an element of `eRf`, so this
is the purely elementwise condition

> `∃ a b : R, a * b = e ∧ b * a = f`

which is what `IsoIdemElem` is defined to be (`DartLean/Slop/Regular/InternalCancellation.lean`'s
`exists_mul_eq_of_linearEquiv` produces exactly this data from a `LinearEquiv`).

Three facts are proved here, all by elementwise ring algebra:

* `IsoIdemElem.of_sub_mem_jacobson` — **equivalence of idempotents lifts along `J(R)`**: if
  `e, f` are idempotents of `R` and elements of the corners `eRf`, `fRe` multiply to `e`, `f`
  *modulo `J(R)`*, then `e` and `f` are genuinely equivalent in `R`.  This is Lam, *A First Course
  in Noncommutative Rings*, (21.21) / *Lectures on Modules and Rings* (21.21), the ingredient
  Khurana–Lam, *Rings with internal cancellation*, J. Algebra **284** (2005) 203–235, Prop. 5.2(1)
  runs on.  Only `J(R)` itself is used, so no nilpotence/completeness hypothesis appears: the
  corner units come from `exists_corner_inv_sub_of_mem_jacobson` (`DartLean/Slop/ChainConditions/LocalIdempotents.lean`).

* `isoIdemElem_one_sub_of_exists_unit` / `exists_unit_of_isoIdemElem_one_sub` — **Ehrlich's
  criterion**: for `a` von Neumann regular with reflexive inner inverse `x` (`axa = a`, `xax = x`),
  `a` is *unit*-regular iff the complementary idempotents `1 - ax` and `1 - xa` are equivalent.
  (Ehrlich, *Unit-regular rings*, Portugal. Math. 27 (1968) 209–212; Khurana–Lam (1.4).)

* `exists_unit_of_quotient` — the payoff: unit-regularity of a regular element **descends from a
  quotient by an ideal inside `J(R)`**.  Combining the three, if `π : R ↠ S` has
  `ker π ⊆ J(R)` and `π a` is unit-regular in `S`, then `a` is unit-regular in `R`.

The intended application is `MP_14` for `P_158` (IC rings pass to power series rings), where
`π` is `PowerSeries.constantCoeff : S⟦X⟧ →+* S`, whose kernel lies in `J(S⟦X⟧)`.
-/

section

variable {R : Type u} [Ring R]

/-- `e` and `f` are **equivalent idempotents**: `Re ≅ Rf` as left `R`-modules, spelled
elementwise as `∃ a b, a * b = e ∧ b * a = f`.  (The definition does not itself demand that
`e` and `f` be idempotent; the lemmas that need it take `IsIdempotentElem` hypotheses.) -/
def IsoIdemElem (e f : R) : Prop := ∃ a b : R, a * b = e ∧ b * a = f

namespace IsoIdemElem

theorem symm {e f : R} (h : IsoIdemElem e f) : IsoIdemElem f e := by
  obtain ⟨a, b, hab, hba⟩ := h
  exact ⟨b, a, hba, hab⟩

theorem refl {e : R} (he : IsIdempotentElem e) : IsoIdemElem e e := ⟨e, e, he.eq, he.eq⟩

/-- Equivalence of idempotents is transitive: compose `a * c` and `d * b`. -/
theorem trans {e f g : R} (he : IsIdempotentElem e) (hg : IsIdempotentElem g)
    (h₁ : IsoIdemElem e f) (h₂ : IsoIdemElem f g) : IsoIdemElem e g := by
  obtain ⟨a, b, hab, hba⟩ := h₁
  obtain ⟨c, d, hcd, hdc⟩ := h₂
  refine ⟨a * c, d * b, ?_, ?_⟩
  · calc a * c * (d * b) = a * (c * d) * b := by noncomm_ring
      _ = a * (b * a) * b := by rw [hcd, ← hba]
      _ = a * b * (a * b) := by noncomm_ring
      _ = e := by rw [hab, he.eq]
  · calc d * b * (a * c) = d * (b * a) * c := by noncomm_ring
      _ = d * (c * d) * c := by rw [hba, ← hcd]
      _ = d * c * (d * c) := by noncomm_ring
      _ = g := by rw [hdc, hg.eq]

/-- The witnesses of an equivalence of idempotents can always be **normalized into the corners**:
`a ∈ eRf` and `b ∈ fRe`.  Replace `a` by `ea` and `b` by `be`. -/
theorem exists_corner {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : IsoIdemElem e f) :
    ∃ a b : R, e * a = a ∧ a * f = a ∧ f * b = b ∧ b * e = b ∧ a * b = e ∧ b * a = f := by
  obtain ⟨a, b, hab, hba⟩ := h
  have haf : a * f = e * a := by rw [← hba, ← hab]; noncomm_ring
  have hfb : f * b = b * e := by rw [← hba, ← hab]; noncomm_ring
  refine ⟨e * a, b * e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, he.eq]
  · rw [mul_assoc, haf, ← mul_assoc, he.eq]
  · rw [← mul_assoc, hfb, mul_assoc, he.eq]
  · rw [mul_assoc, he.eq]
  · calc e * a * (b * e) = e * (a * b) * e := by noncomm_ring
      _ = e * e * e := by rw [hab]
      _ = e := by rw [he.eq, he.eq]
  · calc b * e * (e * a) = b * (e * e) * a := by noncomm_ring
      _ = b * e * a := by rw [he.eq]
      _ = b * (a * b) * a := by rw [← hab]
      _ = b * a * (b * a) := by noncomm_ring
      _ = f := by rw [hba, hf.eq]

/-- Equivalence of idempotents is additive on orthogonal pairs: `R e₁ ≅ R f₁` and `R e₂ ≅ R f₂`
give `R (e₁ + e₂) ≅ R (f₁ + f₂)`. -/
theorem add {e₁ e₂ f₁ f₂ : R} (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) (hf₁ : IsIdempotentElem f₁) (hf₂ : IsIdempotentElem f₂)
    (he12 : e₁ * e₂ = 0) (he21 : e₂ * e₁ = 0) (hf12 : f₁ * f₂ = 0) (hf21 : f₂ * f₁ = 0)
    (h₁ : IsoIdemElem e₁ f₁) (h₂ : IsoIdemElem e₂ f₂) : IsoIdemElem (e₁ + e₂) (f₁ + f₂) := by
  obtain ⟨a₁, b₁, ha₁, ha₁', hb₁, hb₁', hab₁, hba₁⟩ := exists_corner he₁ hf₁ h₁
  obtain ⟨a₂, b₂, ha₂, ha₂', hb₂, hb₂', hab₂, hba₂⟩ := exists_corner he₂ hf₂ h₂
  have x1 : a₁ * b₂ = 0 := by
    rw [← ha₁', ← hb₂, mul_assoc, ← mul_assoc f₁, hf12, zero_mul, mul_zero]
  have x2 : a₂ * b₁ = 0 := by
    rw [← ha₂', ← hb₁, mul_assoc, ← mul_assoc f₂, hf21, zero_mul, mul_zero]
  have x3 : b₁ * a₂ = 0 := by
    rw [← hb₁', ← ha₂, mul_assoc, ← mul_assoc e₁, he12, zero_mul, mul_zero]
  have x4 : b₂ * a₁ = 0 := by
    rw [← hb₂', ← ha₁, mul_assoc, ← mul_assoc e₂, he21, zero_mul, mul_zero]
  refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hab₁, hab₂, x1, x2]; abel
  · rw [add_mul, mul_add, mul_add, hba₁, hba₂, x3, x4]; abel

end IsoIdemElem

/-- **Equivalence of idempotents lifts along the Jacobson radical** (Lam, *A First Course in
Noncommutative Rings*, (21.21)).  If `a ∈ eRf`, `b ∈ fRe` satisfy `a * b ≡ e` and `b * a ≡ f`
modulo `J(R)`, then `e` and `f` are equivalent idempotents *on the nose*.

The proof is the classical corner-ring argument: `a * b` is congruent to `e` modulo `J(R)` inside
`eRe`, hence is a unit of `eRe` (`exists_corner_inv_sub_of_mem_jacobson`); rescaling `a` by that
inverse makes `a * b = e` exactly, and then `b * a` becomes an *idempotent* of `fRf` congruent to
`f` mod `J(R)`, so it is a unit of `fRf` as well — and a unit idempotent is the identity. -/
theorem IsoIdemElem.of_sub_mem_jacobson {e f a b : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hea : e * a = a) (haf : a * f = a) (hfb : f * b = b)
    (hbe : b * e = b) (hab : e - a * b ∈ Ring.jacobson R) (hba : f - b * a ∈ Ring.jacobson R) :
    IsoIdemElem e f := by
  -- `p = e - a * b` lies in the corner `eRe` and in `J(R)`, so `e - p = a * b` is a corner unit.
  have hep : e * (e - a * b) = e - a * b := by
    rw [mul_sub, he.eq, ← mul_assoc, hea]
  have hpe : (e - a * b) * e = e - a * b := by
    rw [sub_mul, he.eq, mul_assoc, hbe]
  obtain ⟨u, heu, hue, hu1, hu2⟩ := exists_corner_inv_sub_of_mem_jacobson he hep hpe hab
  have hsub : e - (e - a * b) = a * b := by abel
  rw [hsub] at hu1 hu2
  -- `hu1 : a * b * u = e`, `hu2 : u * (a * b) = e`
  refine ⟨u * a, b, ?_, ?_⟩
  · rw [mul_assoc]; exact hu2
  -- `g = b * (u * a)` is idempotent, lies in `fRf`, and is congruent to `f` mod `J(R)`.
  · set g : R := b * (u * a) with hg
    have hgidem : IsIdempotentElem g := by
      change g * g = g
      calc g * g = b * (u * (a * b)) * u * a := by rw [hg]; noncomm_ring
        _ = b * e * u * a := by rw [hu2]
        _ = b * (e * u) * a := by noncomm_ring
        _ = b * (u * a) := by rw [heu]; noncomm_ring
    have hfg : f * g = g := by rw [hg, ← mul_assoc, hfb]
    have hgf : g * f = g := by
      calc g * f = b * u * (a * f) := by rw [hg]; noncomm_ring
        _ = b * u * a := by rw [haf]
        _ = g := by rw [hg]; noncomm_ring
    -- `e - u ∈ J(R)`, because `u * (a * b) = e` and `a * b = e - p` with `p ∈ J(R)`.
    have heu' : e - u ∈ Ring.jacobson R := by
      have hkey : e - u = -(u * (e - a * b)) := by
        rw [mul_sub, hue, hu2]; abel
      rw [hkey]
      exact neg_mem (Ideal.mul_mem_left _ _ hab)
    have hfgJ : f - g ∈ Ring.jacobson R := by
      have hkey : f - g = (f - b * a) + b * (e - u) * a := by
        rw [hg, mul_sub, sub_mul, ← mul_assoc, hbe]
        noncomm_ring
      rw [hkey]
      exact add_mem hba (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ heu'))
    -- `f - g` sits in the corner `fRf` and in `J(R)`, so `g = f - (f - g)` is a corner unit.
    have hfq : f * (f - g) = f - g := by rw [mul_sub, hf.eq, hfg]
    have hqf : (f - g) * f = f - g := by rw [sub_mul, hf.eq, hgf]
    obtain ⟨c, -, -, hc1, -⟩ := exists_corner_inv_sub_of_mem_jacobson hf hfq hqf hfgJ
    have hsub' : f - (f - g) = g := by abel
    rw [hsub'] at hc1
    -- A unit idempotent of `fRf` is `f`.
    calc b * (u * a) = g := hg.symm
      _ = g * f := hgf.symm
      _ = g * (g * c) := by rw [hc1]
      _ = g * g * c := by noncomm_ring
      _ = g * c := by rw [hgidem.eq]
      _ = f := hc1

/-- **Ehrlich's criterion, one direction.**  If `a` is unit-regular (via the unit `w`) and `x` is a
reflexive inner inverse of `a`, then the complementary idempotents `1 - a * x` and `1 - x * a` are
equivalent.

The chain is `1 - ax ∼ 1 - aw ∼ 1 - wa ∼ 1 - xa`: the two outer steps are the "same kernel /
same image" absorption identities `(ax)(aw) = aw`, `(aw)(ax) = ax`, `(xa)(wa) = xa`,
`(wa)(xa) = wa`, and the middle step is conjugation by `w`, since `w (aw) w⁻¹ = wa`. -/
theorem isoIdemElem_one_sub_of_exists_unit {a x : R} (hax : a * x * a = a)
    (w : Rˣ) (hw : a * (w : R) * a = a) :
    IsoIdemElem (1 - a * x) (1 - x * a) := by
  set u : R := (w : R) with hu
  set v : R := ((w⁻¹ : Rˣ) : R) with hv
  have huv : u * v = 1 := w.mul_inv
  have hvu : v * u = 1 := w.inv_mul
  have hax2 : IsIdempotentElem (a * x) := by
    change a * x * (a * x) = a * x
    calc a * x * (a * x) = a * x * a * x := by noncomm_ring
      _ = a * x := by rw [hax]
  have hxa2 : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    calc x * a * (x * a) = x * (a * x * a) := by noncomm_ring
      _ = x * a := by rw [hax]
  have hau2 : IsIdempotentElem (a * u) := by
    change a * u * (a * u) = a * u
    calc a * u * (a * u) = a * u * a * u := by noncomm_ring
      _ = a * u := by rw [hw]
  have hua2 : IsIdempotentElem (u * a) := by
    change u * a * (u * a) = u * a
    calc u * a * (u * a) = u * (a * u * a) := by noncomm_ring
      _ = u * a := by rw [hw]
  -- Step 1: `1 - a * x ∼ 1 - a * u`.
  have step1 : IsoIdemElem (1 - a * x) (1 - a * u) := by
    have h1 : a * x * (a * u) = a * u := by
      calc a * x * (a * u) = a * x * a * u := by noncomm_ring
        _ = a * u := by rw [hax]
    have h2 : a * u * (a * x) = a * x := by
      calc a * u * (a * x) = a * u * a * x := by noncomm_ring
        _ = a * x := by rw [hw]
    refine ⟨1 - a * x, 1 - a * u, ?_, ?_⟩
    · calc (1 - a * x) * (1 - a * u) = 1 - a * u - a * x + a * x * (a * u) := by noncomm_ring
        _ = 1 - a * x := by rw [h1]; abel
    · calc (1 - a * u) * (1 - a * x) = 1 - a * x - a * u + a * u * (a * x) := by noncomm_ring
        _ = 1 - a * u := by rw [h2]; abel
  -- Step 2: `1 - a * u ∼ 1 - u * a`, by conjugation with `w`.
  have step2 : IsoIdemElem (1 - a * u) (1 - u * a) := by
    set P : R := 1 - a * u with hP
    set Q : R := 1 - u * a with hQ
    have hPP : P * P = P := hau2.one_sub
    have hQQ : Q * Q = Q := hua2.one_sub
    have key1 : v * Q * u = P := by
      have h : v * (1 - u * a) * u = v * u - v * u * a * u := by noncomm_ring
      rw [hQ, h, hvu, one_mul, hP]
    have key2 : u * P * v = Q := by
      have h : u * (1 - a * u) * v = u * v - u * a * (u * v) := by noncomm_ring
      rw [hP, h, huv, mul_one, hQ]
    refine ⟨P * v * Q, Q * u * P, ?_, ?_⟩
    · calc P * v * Q * (Q * u * P) = P * v * (Q * Q) * u * P := by noncomm_ring
        _ = P * (v * Q * u) * P := by rw [hQQ]; noncomm_ring
        _ = P * P * P := by rw [key1]
        _ = P := by rw [hPP, hPP]
    · calc Q * u * P * (P * v * Q) = Q * u * (P * P) * v * Q := by noncomm_ring
        _ = Q * (u * P * v) * Q := by rw [hPP]; noncomm_ring
        _ = Q * Q * Q := by rw [key2]
        _ = Q := by rw [hQQ, hQQ]
  -- Step 3: `1 - u * a ∼ 1 - x * a`.
  have step3 : IsoIdemElem (1 - u * a) (1 - x * a) := by
    have h1 : x * a * (u * a) = x * a := by
      calc x * a * (u * a) = x * (a * u * a) := by noncomm_ring
        _ = x * a := by rw [hw]
    have h2 : u * a * (x * a) = u * a := by
      calc u * a * (x * a) = u * (a * x * a) := by noncomm_ring
        _ = u * a := by rw [hax]
    refine ⟨1 - x * a, 1 - u * a, ?_, ?_⟩
    · calc (1 - x * a) * (1 - u * a) = 1 - u * a - x * a + x * a * (u * a) := by noncomm_ring
        _ = 1 - u * a := by rw [h1]; abel
    · calc (1 - u * a) * (1 - x * a) = 1 - x * a - u * a + u * a * (x * a) := by noncomm_ring
        _ = 1 - x * a := by rw [h2]; abel
  exact (step1.trans hax2.one_sub hua2.one_sub step2).trans hax2.one_sub hxa2.one_sub step3

/-- **Ehrlich's criterion, the converse.**  If `x` is a reflexive inner inverse of `a` and the
complementary idempotents `1 - a * x`, `1 - x * a` are equivalent, then `a` is unit-regular:
`w = x + d` is a unit (with inverse `a + c`) satisfying `a * w * a = a`, where `c, d` are the
equivalence witnesses normalized into the corners `(1-ax)R(1-xa)` and `(1-xa)R(1-ax)`. -/
theorem exists_unit_of_isoIdemElem_one_sub {a x : R} (hax : a * x * a = a) (hxa : x * a * x = x)
    (h : IsoIdemElem (1 - a * x) (1 - x * a)) :
    ∃ w : Rˣ, a * (w : R) * a = a := by
  have hax2 : IsIdempotentElem (a * x) := by
    change a * x * (a * x) = a * x
    calc a * x * (a * x) = a * x * a * x := by noncomm_ring
      _ = a * x := by rw [hax]
  have hxa2 : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    calc x * a * (x * a) = x * (a * x * a) := by noncomm_ring
      _ = x * a := by rw [hax]
  obtain ⟨c, d, hc1, hc2, hd1, hd2, hcd, hdc⟩ :=
    IsoIdemElem.exists_corner hax2.one_sub hxa2.one_sub h
  -- The four vanishing identities.
  have hxc : x * c = 0 := by
    have hxe : x * (1 - a * x) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hxa, sub_self]
    calc x * c = x * ((1 - a * x) * c) := by rw [hc1]
      _ = x * (1 - a * x) * c := by noncomm_ring
      _ = 0 := by rw [hxe, zero_mul]
  have hda : d * a = 0 := by
    have hea : (1 - a * x) * a = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← mul_assoc, hax, sub_self]
    calc d * a = d * (1 - a * x) * a := by rw [hd2]
      _ = d * ((1 - a * x) * a) := by noncomm_ring
      _ = 0 := by rw [hea, mul_zero]
  have had : a * d = 0 := by
    have haf : a * (1 - x * a) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hax, sub_self]
    calc a * d = a * ((1 - x * a) * d) := by rw [hd1]
      _ = a * (1 - x * a) * d := by noncomm_ring
      _ = 0 := by rw [haf, zero_mul]
  have hcx : c * x = 0 := by
    have hfx : (1 - x * a) * x = 0 := by
      rw [sub_mul, one_mul, hxa, sub_self]
    calc c * x = c * (1 - x * a) * x := by rw [hc2]
      _ = c * ((1 - x * a) * x) := by noncomm_ring
      _ = 0 := by rw [hfx, mul_zero]
  refine ⟨⟨x + d, a + c, ?_, ?_⟩, ?_⟩
  · calc (x + d) * (a + c) = x * a + x * c + d * a + d * c := by noncomm_ring
      _ = x * a + (1 - x * a) := by rw [hxc, hda, hdc]; abel
      _ = 1 := by abel
  · calc (a + c) * (x + d) = a * x + a * d + c * x + c * d := by noncomm_ring
      _ = a * x + (1 - a * x) := by rw [had, hcx, hcd]; abel
      _ = 1 := by abel
  · calc a * (x + d) * a = a * x * a + a * d * a := by noncomm_ring
      _ = a := by rw [hax, had, zero_mul, add_zero]

end

/-- **Unit-regularity of a regular element descends along a surjection with kernel in `J(R)`**
(Khurana–Lam, *Rings with internal cancellation*, Prop. 5.2(1)).

Given `π : R ↠ S` with `ker π ⊆ J(R)` and `a : R` von Neumann regular, if `π a` is unit-regular in
`S` then `a` is unit-regular in `R`.  The route is Ehrlich's criterion upstairs
(`isoIdemElem_one_sub_of_exists_unit`), lifting the resulting equivalence of complementary
idempotents through `π` (`IsoIdemElem.of_sub_mem_jacobson`, which needs exactly
`ker π ⊆ J(R)`), and Ehrlich's criterion downstairs
(`exists_unit_of_isoIdemElem_one_sub`).  Note that no idempotent has to be *lifted*: the
idempotents `a * x` and `x * a` already live in `R`; only their *equivalence* is transported. -/
theorem exists_unit_of_quotient {R : Type u} {S : Type v} [Ring R] [Ring S] (π : R →+* S)
    (hsurj : Function.Surjective π) (hker : ∀ r : R, π r = 0 → r ∈ Ring.jacobson R) {a x₀ : R}
    (hax₀ : a * x₀ * a = a) (hu : ∃ v : Sˣ, π a * (v : S) * π a = π a) :
    ∃ w : Rˣ, a * (w : R) * a = a := by
  -- Normalize the inner inverse so that it is reflexive.
  set x : R := x₀ * a * x₀ with hxdef
  have hax : a * x * a = a := by
    calc a * x * a = a * x₀ * a * (x₀ * a) := by rw [hxdef]; noncomm_ring
      _ = a * (x₀ * a) := by rw [hax₀]
      _ = a * x₀ * a := by noncomm_ring
      _ = a := hax₀
  have hxa : x * a * x = x := by
    calc x * a * x = x₀ * (a * x₀ * a) * (x₀ * a * x₀) := by rw [hxdef]; noncomm_ring
      _ = x₀ * a * (x₀ * a * x₀) := by rw [hax₀]
      _ = x₀ * (a * x₀ * a) * x₀ := by noncomm_ring
      _ = x := by rw [hax₀, hxdef]
  have hax2 : IsIdempotentElem (a * x) := by
    change a * x * (a * x) = a * x
    calc a * x * (a * x) = a * x * a * x := by noncomm_ring
      _ = a * x := by rw [hax]
  have hxa2 : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    calc x * a * (x * a) = x * (a * x * a) := by noncomm_ring
      _ = x * a := by rw [hax]
  -- Upstairs: Ehrlich's criterion for `π a`.
  obtain ⟨v, hv⟩ := hu
  have hSax : π a * π x * π a = π a := by rw [← map_mul, ← map_mul, hax]
  have hSxa : π x * π a * π x = π x := by rw [← map_mul, ← map_mul, hxa]
  have hSiso : IsoIdemElem (1 - π a * π x) (1 - π x * π a) :=
    isoIdemElem_one_sub_of_exists_unit hSax v hv
  have hSe : IsIdempotentElem (π a * π x) := by
    change π a * π x * (π a * π x) = π a * π x
    calc π a * π x * (π a * π x) = π a * π x * π a * π x := by noncomm_ring
      _ = π a * π x := by rw [hSax]
  have hSf : IsIdempotentElem (π x * π a) := by
    change π x * π a * (π x * π a) = π x * π a
    calc π x * π a * (π x * π a) = π x * (π a * π x * π a) := by noncomm_ring
      _ = π x * π a := by rw [hSax]
  obtain ⟨C, D, hC1, hC2, hD1, hD2, hCD, hDC⟩ :=
    IsoIdemElem.exists_corner hSe.one_sub hSf.one_sub hSiso
  obtain ⟨c₀, hc₀⟩ := hsurj C
  obtain ⟨d₀, hd₀⟩ := hsurj D
  -- Push the witnesses back into `R`, normalized into the corners.
  set c : R := (1 - a * x) * c₀ * (1 - x * a) with hcdef
  set d : R := (1 - x * a) * d₀ * (1 - a * x) with hddef
  have hπe : π (1 - a * x) = 1 - π a * π x := by rw [map_sub, map_one, map_mul]
  have hπf : π (1 - x * a) = 1 - π x * π a := by rw [map_sub, map_one, map_mul]
  have hπc : π c = C := by
    rw [hcdef, map_mul, map_mul, hπe, hπf, hc₀, hC1, hC2]
  have hπd : π d = D := by
    rw [hddef, map_mul, map_mul, hπf, hπe, hd₀, hD1, hD2]
  -- The corner conditions hold on the nose in `R`.
  have hc1 : (1 - a * x) * c = c := by
    rw [hcdef, ← mul_assoc, ← mul_assoc, hax2.one_sub.eq]
  have hc2 : c * (1 - x * a) = c := by
    rw [hcdef, mul_assoc, hxa2.one_sub.eq]
  have hd1 : (1 - x * a) * d = d := by
    rw [hddef, ← mul_assoc, ← mul_assoc, hxa2.one_sub.eq]
  have hd2 : d * (1 - a * x) = d := by
    rw [hddef, mul_assoc, hax2.one_sub.eq]
  -- The products agree with the idempotents modulo `ker π ⊆ J(R)`.
  have hJ1 : (1 - a * x) - c * d ∈ Ring.jacobson R := by
    refine hker _ ?_
    rw [map_sub, map_mul, hπc, hπd, hπe, hCD, sub_self]
  have hJ2 : (1 - x * a) - d * c ∈ Ring.jacobson R := by
    refine hker _ ?_
    rw [map_sub, map_mul, hπc, hπd, hπf, hDC, sub_self]
  have hiso : IsoIdemElem (1 - a * x) (1 - x * a) :=
    IsoIdemElem.of_sub_mem_jacobson hax2.one_sub hxa2.one_sub hc1 hc2 hd1 hd2 hJ1 hJ2
  exact exists_unit_of_isoIdemElem_one_sub hax hxa hiso

end DartLean
