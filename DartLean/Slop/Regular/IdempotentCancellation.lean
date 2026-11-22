module

public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.Regular.EquivalentIdempotents


@[expose] public section

namespace DartLean

/-!
# Murray–von Neumann equivalence of idempotents, and cancellation

This file develops — **entirely inside the ring, with no module categories** — the
cancellation theory that Goodearl, *Von Neumann Regular Rings*, 2nd ed. (Krieger, 1991),
Chapter 4 develops for finitely generated projective modules.

The translation is the classical dictionary "f.g. projective right `S`-modules ↔ idempotents of
matrix rings over `S`, isomorphism ↔ Murray–von Neumann equivalence":

* `IsoIdemElem e f` (`∃ x y, x * y = e ∧ y * x = f`) is `eS ≅ fS`.
* An orthogonal decomposition `1 = e + f` is `S = eS ⊕ fS`.

Under it, the results below are:

| here | Goodearl |
|---|---|
| `isUnitRegular_of_idemEquiv_compl` | 4.1, `(d) ⟹ (a)` |
| `IsoIdemElem.cancel_of_cornerSR1` | 4.13 (substitution: a module whose endomorphism ring has stable range 1 cancels) |
| `HasCancel1`, `hasCancel1_of_cornerSR1`, `HasCancel1.add` | 4.5 (cancellation of the free module, one summand at a time) |
| `isUnitRegular_of_isVonNeumannRegular_of_isStableRange1` | 4.12, the direction missing from `DartLean/Slop/Regular/StableRange.lean` |

`DartLean/Slop/Regular/MatrixUnitRegular.lean` assembles these into Goodearl's Corollary 4.7 for matrix
rings, i.e. `MP_2_P_13`.

Everything here is stated for a bare ring; the two "analytic" inputs (regularity and stable range
one) enter only through the explicit hypotheses `IsVonNeumannRegular` and `CornerSR1`.
-/

universe u v

variable {S : Type u} [Ring S]

/-! ## Murray–von Neumann equivalence -/


namespace IsoIdemElem

theorem of_mul {x y e f : S} (h₁ : x * y = e) (h₂ : y * x = f) : IsoIdemElem e f := ⟨x, y, h₁, h₂⟩

/-- **Complements of the same summand are isomorphic.** If `e` and `g` are idempotents below `P`
generating the same right ideal (`g * e = e` and `e * g = g`), then `P - e` and `P - g` are
equivalent. This is `M = X ⊕ Y = X ⊕ Z ⟹ Y ≅ Z`, and is *not* a cancellation statement. -/
theorem compl_of_same {P e g : S} (hP : IsIdempotentElem P) (hPe : P * e = e) (heP : e * P = e)
    (hPg : P * g = g) (hgP : g * P = g) (hge : g * e = e) (heg : e * g = g) :
    IsoIdemElem (P - g) (P - e) := by
  refine ⟨P - g, P - e, ?_, ?_⟩
  · calc (P - g) * (P - e) = P * P - P * e - g * P + g * e := by noncomm_ring
      _ = P - g := by rw [hP.eq, hPe, hgP, hge]; abel
  · calc (P - e) * (P - g) = P * P - P * g - e * P + e * g := by noncomm_ring
      _ = P - e := by rw [hP.eq, hPg, heP, heg]; abel

end IsoIdemElem

/-! ## Goodearl 4.1: von Neumann regular + internal cancellation ⟹ unit regular -/

/-- **Goodearl 4.1, `(d) ⟹ (a)`.** A von Neumann regular ring in which equivalent idempotents
have equivalent complements is unit regular.

Given `a` with a reflexive generalized inverse `b` (`a b a = a`, `b a b = b`), the idempotents
`e = a * b` and `f = b * a` are equivalent (via `a` and `b`), so the hypothesis provides
`d ∈ (1-e)S(1-f)` and `c ∈ (1-f)S(1-e)` with `d c = 1 - e` and `c d = 1 - f`.  Then `b + c` is a
unit with inverse `a + d` — all four cross terms `b d`, `c a`, `a c`, `d b` vanish for Peirce
reasons — and `a (b + c) a = a b a = a`. -/
theorem isUnitRegular_of_idemEquiv_compl (hreg : IsVonNeumannRegular S)
    (hic : ∀ e f : S, IsIdempotentElem e → IsIdempotentElem f → IsoIdemElem e f →
      IsoIdemElem (1 - e) (1 - f)) : IsUnitRegular S := by
  intro a
  obtain ⟨b₀, hb₀⟩ := hreg a
  obtain ⟨b, hbdef⟩ : ∃ b : S, b = b₀ * a * b₀ := ⟨_, rfl⟩
  have hb₀' : a * b₀ * a = a := hb₀.symm
  have hab : a * b * a = a := by
    rw [hbdef]
    calc a * (b₀ * a * b₀) * a = (a * b₀ * a) * b₀ * a := by noncomm_ring
      _ = a * b₀ * a := by conv_lhs => rw [hb₀']
      _ = a := hb₀'
  have hba : b * a * b = b := by
    rw [hbdef]
    calc b₀ * a * b₀ * a * (b₀ * a * b₀) = b₀ * (a * b₀ * a) * (b₀ * a * b₀) := by noncomm_ring
      _ = b₀ * a * (b₀ * a * b₀) := by conv_lhs => rw [hb₀']
      _ = b₀ * (a * b₀ * a) * b₀ := by noncomm_ring
      _ = b₀ * a * b₀ := by conv_lhs => rw [hb₀']
  have he : IsIdempotentElem (a * b) := by
    change a * b * (a * b) = a * b
    calc a * b * (a * b) = (a * b * a) * b := by noncomm_ring
      _ = a * b := by rw [hab]
  have hf : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = b * a
    calc b * a * (b * a) = (b * a * b) * a := by noncomm_ring
      _ = b * a := by rw [hba]
  obtain ⟨d, c, h1, h2, h3, h4, hdc, hcd⟩ :=
    IsoIdemElem.exists_corner he.one_sub hf.one_sub (hic _ _ he hf ⟨a, b, rfl, rfl⟩)
  -- `h1 : (1 - a*b) * d = d`, `h2 : d * (1 - b*a) = d`,
  -- `h3 : (1 - b*a) * c = c`, `h4 : c * (1 - a*b) = c`
  have hbd : b * d = 0 := by
    calc b * d = b * ((1 - a * b) * d) := by rw [h1]
      _ = (b - b * a * b) * d := by noncomm_ring
      _ = 0 := by rw [hba, sub_self, zero_mul]
  have hca : c * a = 0 := by
    calc c * a = (c * (1 - a * b)) * a := by rw [h4]
      _ = c * (a - a * b * a) := by noncomm_ring
      _ = 0 := by rw [hab, sub_self, mul_zero]
  have hac : a * c = 0 := by
    calc a * c = a * ((1 - b * a) * c) := by rw [h3]
      _ = (a - a * b * a) * c := by noncomm_ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  have hdb : d * b = 0 := by
    calc d * b = (d * (1 - b * a)) * b := by rw [h2]
      _ = d * (b - b * a * b) := by noncomm_ring
      _ = 0 := by rw [hba, sub_self, mul_zero]
  have huv : (b + c) * (a + d) = 1 := by
    calc (b + c) * (a + d) = b * a + b * d + c * a + c * d := by noncomm_ring
      _ = b * a + (1 - b * a) := by rw [hbd, hca, hcd]; abel
      _ = 1 := by abel
  have hvu : (a + d) * (b + c) = 1 := by
    calc (a + d) * (b + c) = a * b + a * c + d * b + d * c := by noncomm_ring
      _ = a * b + (1 - a * b) := by rw [hac, hdb, hdc]; abel
      _ = 1 := by abel
  refine ⟨⟨b + c, a + d, huv, hvu⟩, ?_⟩
  change a = a * (b + c) * a
  have haca : a * c * a = 0 := by rw [hac, zero_mul]
  calc a = a * b * a := hab.symm
    _ = a * b * a + a * c * a := by rw [haca, add_zero]
    _ = a * (b + c) * a := by noncomm_ring

/-! ## Stable range one on a corner, and Goodearl 4.13 -/

/-- **Stable range one for the corner ring `gSg`**, spelled without leaving `S`: whenever
`a`, `b`, `x` lie in `gSg` and `a * x + b = g` (the identity of `gSg`), there is a `y ∈ gSg`
making `a + b * y` invertible in `gSg`.

This is the right-handed form of stable range one, which is the one Goodearl 4.13 consumes. -/
def CornerSR1 (g : S) : Prop :=
  ∀ a b x : S, g * a * g = a → g * b * g = b → g * x * g = x → a * x + b = g →
    ∃ y w : S, g * y * g = y ∧ g * w * g = w ∧ (a + b * y) * w = g ∧ w * (a + b * y) = g

namespace IsoIdemElem

/-- **Goodearl 4.13 (substitution/cancellation), element-wise.**

Two orthogonal decompositions `g₁ + h₁ = g₂ + h₂` of the same idempotent, with `g₁ ≅ g₂` and
`End(g₁) = g₁ S g₁` of stable range one, force `h₁ ≅ h₂`.

Reading `g₁S ⊕ h₁S = PS = g₂S ⊕ h₂S` as `A ⊕ B ≅ A ⊕ C`, this is exactly "a module whose
endomorphism ring has stable range one cancels from direct sums". The proof follows Goodearl's:
stable range one applied to `a x + b = g₁` (`a = s g₁`, `x = g₁ t`, `b = s h₁ t`) yields `y` with
`u = s κ` a unit of the corner, where `κ = g₁ + h₁ t y`; then `κ` and `ρ = κ w s` are idempotents
generating the same right ideal, with `P - κ ≅ h₁` and `P - ρ ≅ h₂`, and complements of the *same*
summand are isomorphic (`IsoIdemElem.compl_of_same`) — no cancellation is needed for that last
step. -/
theorem cancel_of_cornerSR1 {g₁ h₁ g₂ h₂ : S}
    (hg₁ : IsIdempotentElem g₁) (hh₁ : IsIdempotentElem h₁)
    (ho₁ : g₁ * h₁ = 0) (ho₁' : h₁ * g₁ = 0)
    (hg₂ : IsIdempotentElem g₂) (hh₂ : IsIdempotentElem h₂)
    (ho₂ : g₂ * h₂ = 0) (ho₂' : h₂ * g₂ = 0)
    (hsum : g₁ + h₁ = g₂ + h₂)
    (heq : IsoIdemElem g₁ g₂) (hsr : CornerSR1 g₁) : IsoIdemElem h₁ h₂ := by
  obtain ⟨s, t, hg₁s, hsg₂, hg₂t, htg₁, hst, hts⟩ := IsoIdemElem.exists_corner hg₁ hg₂ heq
  have hg₁g₁ : g₁ * g₁ = g₁ := hg₁.eq
  have hh₁h₁ : h₁ * h₁ = h₁ := hh₁.eq
  have hh₂h₂ : h₂ * h₂ = h₂ := hh₂.eq
  obtain ⟨P, hPdef⟩ : ∃ P : S, P = g₁ + h₁ := ⟨_, rfl⟩
  have hP : IsIdempotentElem P := by
    change P * P = P
    rw [hPdef]
    calc (g₁ + h₁) * (g₁ + h₁) = g₁ * g₁ + g₁ * h₁ + (h₁ * g₁ + h₁ * h₁) := by noncomm_ring
      _ = g₁ + h₁ := by rw [hg₁g₁, hh₁h₁, ho₁, ho₁']; abel
  have hPh₁ : P * h₁ = h₁ := by rw [hPdef, add_mul, ho₁, hh₁h₁, zero_add]
  have hh₁P : h₁ * P = h₁ := by rw [hPdef, mul_add, ho₁', hh₁h₁, zero_add]
  have hPg₁ : P * g₁ = g₁ := by rw [hPdef, add_mul, ho₁', hg₁g₁, add_zero]
  have hg₁P : g₁ * P = g₁ := by rw [hPdef, mul_add, ho₁, hg₁g₁, add_zero]
  have hPh₂ : P * h₂ = h₂ := by rw [hPdef, hsum, add_mul, ho₂, hh₂h₂, zero_add]
  have hsh₂ : s * h₂ = 0 := by rw [← hsg₂, mul_assoc, ho₂, mul_zero]
  have hh₁s : h₁ * s = 0 := by rw [← hg₁s, ← mul_assoc, ho₁', zero_mul]
  have hth₁ : t * h₁ = 0 := by rw [← htg₁, mul_assoc, ho₁, mul_zero]
  have hh₂t : h₂ * t = 0 := by rw [← hg₂t, ← mul_assoc, ho₂', zero_mul]
  have hsP : s * P = s := by rw [hPdef, hsum, mul_add, hsg₂, hsh₂, add_zero]
  -- stable range one applied to `a * x + b = g₁`
  have ha_mem : g₁ * (s * g₁) * g₁ = s * g₁ := by
    calc g₁ * (s * g₁) * g₁ = (g₁ * s) * (g₁ * g₁) := by noncomm_ring
      _ = s * g₁ := by rw [hg₁s, hg₁g₁]
  have hx_mem : g₁ * (g₁ * t) * g₁ = g₁ * t := by
    calc g₁ * (g₁ * t) * g₁ = (g₁ * g₁) * (t * g₁) := by noncomm_ring
      _ = g₁ * t := by rw [hg₁g₁, htg₁]
  have hb_mem : g₁ * (s * h₁ * t) * g₁ = s * h₁ * t := by
    calc g₁ * (s * h₁ * t) * g₁ = (g₁ * s) * h₁ * (t * g₁) := by noncomm_ring
      _ = s * h₁ * t := by rw [hg₁s, htg₁]
  have hkey : s * g₁ * (g₁ * t) + s * h₁ * t = g₁ := by
    calc s * g₁ * (g₁ * t) + s * h₁ * t = s * (g₁ * g₁) * t + s * h₁ * t := by noncomm_ring
      _ = s * (g₁ + h₁) * t := by rw [hg₁g₁]; noncomm_ring
      _ = s * P * t := by rw [hPdef]
      _ = g₁ := by rw [hsP, hst]
  obtain ⟨y, w, hy_mem, hw_mem, huw, hwu⟩ :=
    hsr (s * g₁) (s * h₁ * t) (g₁ * t) ha_mem hb_mem hx_mem hkey
  have hg₁y : g₁ * y = y := by
    calc g₁ * y = g₁ * (g₁ * y * g₁) := by rw [hy_mem]
      _ = (g₁ * g₁) * y * g₁ := by noncomm_ring
      _ = g₁ * y * g₁ := by rw [hg₁g₁]
      _ = y := hy_mem
  have hyg₁ : y * g₁ = y := by
    calc y * g₁ = (g₁ * y * g₁) * g₁ := by rw [hy_mem]
      _ = g₁ * y * (g₁ * g₁) := by noncomm_ring
      _ = g₁ * y * g₁ := by rw [hg₁g₁]
      _ = y := hy_mem
  have hwg₁ : w * g₁ = w := by
    calc w * g₁ = (g₁ * w * g₁) * g₁ := by rw [hw_mem]
      _ = g₁ * w * (g₁ * g₁) := by noncomm_ring
      _ = g₁ * w * g₁ := by rw [hg₁g₁]
      _ = w := hw_mem
  -- the idempotent `κ`
  obtain ⟨κ, hκdef⟩ : ∃ κ : S, κ = g₁ + h₁ * t * y := ⟨_, rfl⟩
  have hκg₁ : κ * g₁ = κ := by
    rw [hκdef]
    calc (g₁ + h₁ * t * y) * g₁ = g₁ * g₁ + h₁ * t * (y * g₁) := by noncomm_ring
      _ = g₁ + h₁ * t * y := by rw [hg₁g₁, hyg₁]
  have hg₁κ : g₁ * κ = g₁ := by
    rw [hκdef]
    calc g₁ * (g₁ + h₁ * t * y) = g₁ * g₁ + (g₁ * h₁) * t * y := by noncomm_ring
      _ = g₁ := by rw [hg₁g₁, ho₁]; noncomm_ring
  have hκκ : κ * κ = κ := by
    calc κ * κ = (κ * g₁) * κ := by rw [hκg₁]
      _ = κ * (g₁ * κ) := by noncomm_ring
      _ = κ * g₁ := by rw [hg₁κ]
      _ = κ := hκg₁
  have hPκ : P * κ = κ := by
    rw [hκdef]
    calc P * (g₁ + h₁ * t * y) = P * g₁ + (P * h₁) * t * y := by noncomm_ring
      _ = g₁ + h₁ * t * y := by rw [hPg₁, hPh₁]
  have hyh₁ : y * h₁ = 0 := by
    calc y * h₁ = (y * g₁) * h₁ := by rw [hyg₁]
      _ = y * (g₁ * h₁) := by noncomm_ring
      _ = 0 := by rw [ho₁, mul_zero]
  have hyP : y * P = y := by rw [hPdef, mul_add, hyg₁, hyh₁, add_zero]
  have hκP : κ * P = κ := by
    rw [hκdef]
    calc (g₁ + h₁ * t * y) * P = g₁ * P + h₁ * t * (y * P) := by noncomm_ring
      _ = g₁ + h₁ * t * y := by rw [hg₁P, hyP]
  have hκh₁ : κ * h₁ = 0 := by
    calc κ * h₁ = (κ * g₁) * h₁ := by rw [hκg₁]
      _ = κ * (g₁ * h₁) := by noncomm_ring
      _ = 0 := by rw [ho₁, mul_zero]
  have hh₁κ : h₁ * κ = h₁ * t * y := by
    rw [hκdef]
    calc h₁ * (g₁ + h₁ * t * y) = h₁ * g₁ + (h₁ * h₁) * t * y := by noncomm_ring
      _ = h₁ * t * y := by rw [ho₁', hh₁h₁]; noncomm_ring
  -- `h₁ ≅ P - κ`
  have hstep3a : (P - κ) * h₁ = h₁ := by
    calc (P - κ) * h₁ = P * h₁ - κ * h₁ := by noncomm_ring
      _ = h₁ := by rw [hPh₁, hκh₁, sub_zero]
  have hstep3b : h₁ * (P - κ) = P - κ := by
    calc h₁ * (P - κ) = h₁ * P - h₁ * κ := by noncomm_ring
      _ = h₁ - h₁ * t * y := by rw [hh₁P, hh₁κ]
      _ = P - κ := by rw [hPdef, hκdef]; abel
  have heq₁ : IsoIdemElem h₁ (P - κ) := ⟨P - κ, h₁, hstep3a, hstep3b⟩
  -- the unit `s * κ` of the corner, and the idempotent `ρ`
  have hsκ : s * κ = s * g₁ + s * h₁ * t * y := by rw [hκdef]; noncomm_ring
  have hsκw : s * κ * w = g₁ := by rw [hsκ]; exact huw
  have hwsκ : w * (s * κ) = g₁ := by rw [hsκ]; exact hwu
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : S, ρ = κ * w * s := ⟨_, rfl⟩
  have hρκ : ρ * κ = κ := by
    calc ρ * κ = κ * (w * (s * κ)) := by rw [hρdef]; noncomm_ring
      _ = κ * g₁ := by rw [hwsκ]
      _ = κ := hκg₁
  have hκρ : κ * ρ = ρ := by
    calc κ * ρ = (κ * κ) * w * s := by rw [hρdef]; noncomm_ring
      _ = ρ := by rw [hκκ, hρdef]
  have hPρ : P * ρ = ρ := by
    rw [hρdef]
    calc P * (κ * w * s) = (P * κ) * w * s := by noncomm_ring
      _ = κ * w * s := by rw [hPκ]
  have hρP : ρ * P = ρ := by
    rw [hρdef]
    calc (κ * w * s) * P = κ * w * (s * P) := by noncomm_ring
      _ = κ * w * s := by rw [hsP]
  -- `h₂ ≅ P - ρ`
  have hρh₂ : ρ * h₂ = 0 := by
    rw [hρdef]
    calc (κ * w * s) * h₂ = κ * w * (s * h₂) := by noncomm_ring
      _ = 0 := by rw [hsh₂, mul_zero]
  have hstep6a : (P - ρ) * h₂ = h₂ := by
    calc (P - ρ) * h₂ = P * h₂ - ρ * h₂ := by noncomm_ring
      _ = h₂ := by rw [hPh₂, hρh₂, sub_zero]
  have hg₂ρ : g₂ * ρ = g₂ := by
    calc g₂ * ρ = t * (s * κ * w) * s := by rw [hρdef, ← hts]; noncomm_ring
      _ = t * g₁ * s := by rw [hsκw]
      _ = t * s := by rw [htg₁]
      _ = g₂ := hts
  have hg₂P : g₂ * P = g₂ := by rw [hPdef, hsum, mul_add, hg₂.eq, ho₂, add_zero]
  have hstep6b : h₂ * (P - ρ) = P - ρ := by
    have hg₂eq : h₂ = P - g₂ := by rw [hPdef, hsum]; abel
    calc h₂ * (P - ρ) = (P - g₂) * (P - ρ) := by rw [← hg₂eq]
      _ = P * P - P * ρ - g₂ * P + g₂ * ρ := by noncomm_ring
      _ = P - ρ - g₂ + g₂ := by rw [hP.eq, hPρ, hg₂P, hg₂ρ]
      _ = P - ρ := by abel
  have heq₃ : IsoIdemElem h₂ (P - ρ) := ⟨P - ρ, h₂, hstep6a, hstep6b⟩
  -- complements of the same summand
  have heq₂ : IsoIdemElem (P - ρ) (P - κ) := IsoIdemElem.compl_of_same hP hPκ hκP hPρ hρP hρκ hκρ
  have hρρ : ρ * ρ = ρ := by
    calc ρ * ρ = κ * w * ((s * κ * w) * s) := by rw [hρdef]; noncomm_ring
      _ = κ * w * (g₁ * s) := by rw [hsκw]
      _ = κ * w * s := by rw [hg₁s]
      _ = ρ := hρdef.symm
  have hPρidem : IsIdempotentElem (P - ρ) := by
    change (P - ρ) * (P - ρ) = P - ρ
    calc (P - ρ) * (P - ρ) = P * P - P * ρ - ρ * P + ρ * ρ := by noncomm_ring
      _ = P - ρ := by rw [hP.eq, hPρ, hρP, hρρ]; abel
  exact IsoIdemElem.trans hh₁ hh₂
    (IsoIdemElem.trans hh₁ hPρidem heq₁ heq₂.symm) heq₃.symm

end IsoIdemElem

/-! ## Goodearl 4.5: cancelling free summands one at a time -/

/-- `g` **cancels**: `g ⊕ p ≅ g ⊕ q` forces `p ≅ q`, for idempotents `p`, `q` orthogonal to `g`.

Module-theoretically: the f.g. projective module `gS` may be cancelled from direct sums of
f.g. projectives. -/
def HasCancel1 (g : S) : Prop :=
  ∀ p q : S, IsIdempotentElem p → IsIdempotentElem q →
    g * p = 0 → p * g = 0 → g * q = 0 → q * g = 0 →
    IsoIdemElem (g + p) (g + q) → IsoIdemElem p q

theorem hasCancel1_zero : HasCancel1 (0 : S) := by
  intro p q _ _ _ _ _ _ h
  simpa using h

/-- **A summand whose endomorphism ring has stable range one cancels** (Goodearl 4.5, via 4.13).

Given `ε ⊕ p ≅ ε ⊕ q`, transport the decomposition `ε ⊕ q` across the isomorphism `X`/`Y` to a
second decomposition `X ε Y ⊕ X q Y` of `ε + p`, whose first summand is again equivalent to `ε`;
`IsoIdemElem.cancel_of_cornerSR1` then gives `p ≅ X q Y ≅ q`. -/
theorem hasCancel1_of_cornerSR1 {ε : S} (hε : IsIdempotentElem ε) (hsr : CornerSR1 ε) :
    HasCancel1 ε := by
  intro p q hp hq hεp hpε hεq hqε hpq
  have hεε : ε * ε = ε := hε.eq
  have hP : IsIdempotentElem (ε + p) := by
    change (ε + p) * (ε + p) = ε + p
    calc (ε + p) * (ε + p) = ε * ε + ε * p + (p * ε + p * p) := by noncomm_ring
      _ = ε + p := by rw [hεε, hp.eq, hεp, hpε]; abel
  have hQ : IsIdempotentElem (ε + q) := by
    change (ε + q) * (ε + q) = ε + q
    calc (ε + q) * (ε + q) = ε * ε + ε * q + (q * ε + q * q) := by noncomm_ring
      _ = ε + q := by rw [hεε, hq.eq, hεq, hqε]; abel
  obtain ⟨X, Y, _hPX, hXQ, _hQY, _hYP, hXY, hYX⟩ := IsoIdemElem.exists_corner hP hQ hpq
  have hεQ : ε * (ε + q) = ε := by rw [mul_add, hεε, hεq, add_zero]
  have hqQ : q * (ε + q) = q := by rw [mul_add, hqε, hq.eq, zero_add]
  have hg₂ : IsIdempotentElem (X * ε * Y) := by
    change X * ε * Y * (X * ε * Y) = X * ε * Y
    calc X * ε * Y * (X * ε * Y) = X * (ε * (Y * X) * ε) * Y := by noncomm_ring
      _ = X * (ε * ε) * Y := by rw [hYX, hεQ]
      _ = X * ε * Y := by rw [hεε]
  have hh₂ : IsIdempotentElem (X * q * Y) := by
    change X * q * Y * (X * q * Y) = X * q * Y
    calc X * q * Y * (X * q * Y) = X * (q * (Y * X) * q) * Y := by noncomm_ring
      _ = X * (q * q) * Y := by rw [hYX, hqQ]
      _ = X * q * Y := by rw [hq.eq]
  have ho₂ : X * ε * Y * (X * q * Y) = 0 := by
    calc X * ε * Y * (X * q * Y) = X * (ε * (Y * X) * q) * Y := by noncomm_ring
      _ = X * (ε * q) * Y := by rw [hYX, hεQ]
      _ = 0 := by rw [hεq]; noncomm_ring
  have ho₂' : X * q * Y * (X * ε * Y) = 0 := by
    calc X * q * Y * (X * ε * Y) = X * (q * (Y * X) * ε) * Y := by noncomm_ring
      _ = X * (q * ε) * Y := by rw [hYX, hqQ]
      _ = 0 := by rw [hqε]; noncomm_ring
  have hsum : ε + p = X * ε * Y + X * q * Y := by
    calc ε + p = X * Y := hXY.symm
      _ = X * (ε + q) * Y := by rw [hXQ]
      _ = X * ε * Y + X * q * Y := by noncomm_ring
  have heqg : IsoIdemElem ε (X * ε * Y) := by
    refine ⟨ε * Y, X * ε, ?_, ?_⟩
    · calc ε * Y * (X * ε) = ε * (Y * X) * ε := by noncomm_ring
        _ = ε * ε := by rw [hYX, hεQ]
        _ = ε := hεε
    · calc X * ε * (ε * Y) = X * (ε * ε) * Y := by noncomm_ring
        _ = X * ε * Y := by rw [hεε]
  have hcancel := IsoIdemElem.cancel_of_cornerSR1 hε hp hεp hpε hg₂ hh₂ ho₂ ho₂' hsum heqg hsr
  have hback : IsoIdemElem (X * q * Y) q := by
    refine ⟨X * q, q * Y, ?_, ?_⟩
    · calc X * q * (q * Y) = X * (q * q) * Y := by noncomm_ring
        _ = X * q * Y := by rw [hq.eq]
    · calc q * Y * (X * q) = q * (Y * X) * q := by noncomm_ring
        _ = q * q := by rw [hYX, hqQ]
        _ = q := hq.eq
  exact IsoIdemElem.trans hp hq hcancel hback

/-- Cancellation is additive on orthogonal idempotents: if `g₁` and `g₂` each cancel, so does
`g₁ + g₂`. Iterating this is how `Rⁿ` is cancelled one free summand at a time. -/
theorem HasCancel1.add {g₁ g₂ : S} (hg₁ : IsIdempotentElem g₁) (hg₂ : IsIdempotentElem g₂)
    (ho : g₁ * g₂ = 0) (ho' : g₂ * g₁ = 0)
    (h₁ : HasCancel1 g₁) (h₂ : HasCancel1 g₂) : HasCancel1 (g₁ + g₂) := by
  intro p q hp hq hgp hpg hgq hqg hpq
  have split : ∀ r : S, (g₁ + g₂) * r = 0 → r * (g₁ + g₂) = 0 →
      g₁ * r = 0 ∧ r * g₁ = 0 ∧ g₂ * r = 0 ∧ r * g₂ = 0 := by
    intro r h h'
    have h1 : g₁ * r = 0 := by
      calc g₁ * r = g₁ * g₁ * r + g₁ * g₂ * r := by rw [hg₁.eq, ho]; noncomm_ring
        _ = g₁ * ((g₁ + g₂) * r) := by noncomm_ring
        _ = 0 := by rw [h, mul_zero]
    have h2 : r * g₁ = 0 := by
      calc r * g₁ = r * (g₁ * g₁) + r * (g₂ * g₁) := by rw [hg₁.eq, ho']; noncomm_ring
        _ = r * (g₁ + g₂) * g₁ := by noncomm_ring
        _ = 0 := by rw [h', zero_mul]
    have h3 : g₂ * r = 0 := by
      have hh : g₁ * r + g₂ * r = 0 := by rw [← add_mul]; exact h
      rw [h1, zero_add] at hh; exact hh
    have h4 : r * g₂ = 0 := by
      have hh : r * g₁ + r * g₂ = 0 := by rw [← mul_add]; exact h'
      rw [h2, zero_add] at hh; exact hh
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hg₁p, hpg₁, hg₂p, hpg₂⟩ := split p hgp hpg
  obtain ⟨hg₁q, hqg₁, hg₂q, hqg₂⟩ := split q hgq hqg
  have hp' : IsIdempotentElem (g₂ + p) := by
    change (g₂ + p) * (g₂ + p) = g₂ + p
    calc (g₂ + p) * (g₂ + p) = g₂ * g₂ + g₂ * p + (p * g₂ + p * p) := by noncomm_ring
      _ = g₂ + p := by rw [hg₂.eq, hp.eq, hg₂p, hpg₂]; abel
  have hq' : IsIdempotentElem (g₂ + q) := by
    change (g₂ + q) * (g₂ + q) = g₂ + q
    calc (g₂ + q) * (g₂ + q) = g₂ * g₂ + g₂ * q + (q * g₂ + q * q) := by noncomm_ring
      _ = g₂ + q := by rw [hg₂.eq, hq.eq, hg₂q, hqg₂]; abel
  have hstep : IsoIdemElem (g₂ + p) (g₂ + q) := by
    refine h₁ (g₂ + p) (g₂ + q) hp' hq' ?_ ?_ ?_ ?_ ?_
    · rw [mul_add, ho, hg₁p, add_zero]
    · rw [add_mul, ho', hpg₁, add_zero]
    · rw [mul_add, ho, hg₁q, add_zero]
    · rw [add_mul, ho', hqg₁, add_zero]
    · have e1 : g₁ + (g₂ + p) = g₁ + g₂ + p := by abel
      have e2 : g₁ + (g₂ + q) = g₁ + g₂ + q := by abel
      rw [e1, e2]; exact hpq
  exact h₂ p q hp hq hg₂p hpg₂ hg₂q hqg₂ hstep

/-! ## Feeding `CornerSR1` from stable range one -/

/-- The **right-handed** form of stable range one: `a * x + b = 1` gives `y` with `a + b * y` a
unit. (Left and right stable range one agree — Vaserstein; see `P_27.symmetric` — but the proof
below derives the right-handed form directly from unit regularity, mirroring
`isStableRange1_of_isUnitRegular`.) -/
def IsStableRange1' (R : Type v) [Ring R] : Prop :=
  ∀ a b x : R, a * x + b = 1 → ∃ y : R, IsUnit (a + b * y)

/-- **A unit-regular ring has right stable range one.** Mirror of
`isStableRange1_of_isUnitRegular`: write `a = e * w` with `e = a * u` idempotent and `w = u⁻¹`,
and take `y = (1 - e) * w`; then `a + b * y = (1 - e * w * x * (1 - e)) * w` with the subtracted
term square-zero. -/
theorem isStableRange1'_of_isUnitRegular {R : Type v} [Ring R] (h : IsUnitRegular R) :
    IsStableRange1' R := by
  intro a b x hx
  obtain ⟨u, hu⟩ := h a
  obtain ⟨e, hedef⟩ : ∃ e : R, e = a * (u : R) := ⟨_, rfl⟩
  have he : e * e = e := by
    rw [hedef]
    calc a * (u : R) * (a * (u : R)) = a * (u : R) * a * (u : R) := by noncomm_ring
      _ = a * (u : R) := by rw [← hu]
  have hae : a = e * ((u⁻¹ : Rˣ) : R) := by
    rw [hedef, mul_assoc, u.mul_inv, mul_one]
  have hb : b = 1 - a * x := by rw [← hx]; abel
  have hne : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  refine ⟨(1 - e) * ((u⁻¹ : Rˣ) : R), ?_⟩
  have key : a + b * ((1 - e) * ((u⁻¹ : Rˣ) : R))
      = (1 - e * ((u⁻¹ : Rˣ) : R) * x * (1 - e)) * ((u⁻¹ : Rˣ) : R) := by
    rw [hb, hae]; noncomm_ring
  rw [key]
  refine IsUnit.mul ?_ (Units.isUnit _)
  refine IsNilpotent.isUnit_one_sub ⟨2, ?_⟩
  rw [pow_two]
  calc e * ((u⁻¹ : Rˣ) : R) * x * (1 - e) * (e * ((u⁻¹ : Rˣ) : R) * x * (1 - e))
      = e * ((u⁻¹ : Rˣ) : R) * x * ((1 - e) * e) * ((u⁻¹ : Rˣ) : R) * x * (1 - e) := by
        noncomm_ring
    _ = 0 := by rw [hne]; noncomm_ring


/-- **Goodearl 4.12, converse direction: a von Neumann regular ring of stable range one is unit
regular.** (`isStableRange1_of_isUnitRegular` in `DartLean/Slop/Regular/StableRange.lean` is the forward
direction; together they give Goodearl's equivalence.)

If `a = a x a`, then `x a + (1 - x a) = 1`, so stable range one produces `y` with
`u = a + y (1 - x a)` a unit, and `u * (x a) = a` because `(1 - x a)(x a) = 0`. Thus `a` is a unit
times an idempotent. -/
theorem isUnitRegular_of_isVonNeumannRegular_of_isStableRange1
    (hreg : IsVonNeumannRegular S) (hsr : IsStableRange1 S) : IsUnitRegular S := by
  apply isUnitRegular_of_exists_unit_mul_isIdempotentElem
  intro a
  obtain ⟨x, hx⟩ := hreg a
  obtain ⟨y, hy⟩ := hsr a (1 - x * a) x (by noncomm_ring)
  obtain ⟨u, hu⟩ := hy
  have h0 : (1 - x * a) * (x * a) = 0 := by
    calc (1 - x * a) * (x * a) = x * a - x * (a * x * a) := by noncomm_ring
      _ = 0 := by rw [← hx]; abel
  refine ⟨x * a, u, ?_, ?_⟩
  · change x * a * (x * a) = x * a
    calc x * a * (x * a) = x * (a * x * a) := by noncomm_ring
      _ = x * a := by rw [← hx]
  · rw [hu]
    calc a = a * x * a := hx
      _ = (a + y * (1 - x * a)) * (x * a) := by
          rw [add_mul, mul_assoc y (1 - x * a) (x * a), h0, mul_zero, add_zero]
          noncomm_ring

/-- **Transport of stable range one into a corner.** If `ψ : R → S` is an injective non-unital
ring map with `ψ 1 = g` whose image is exactly the corner `gSg`, then `CornerSR1 g` follows from
right stable range one for `R`. -/
theorem cornerSR1_of_map {R : Type v} [Ring R] (hR : IsStableRange1' R)
    {g : S} (ψ : R → S) (hadd : ∀ r r' : R, ψ (r + r') = ψ r + ψ r')
    (hmul : ∀ r r' : R, ψ (r * r') = ψ r * ψ r') (hone : ψ 1 = g)
    (hinj : Function.Injective ψ) (hsurj : ∀ z : S, ∃ r : R, g * z * g = ψ r) :
    CornerSR1 g := by
  have hmem : ∀ r : R, g * ψ r * g = ψ r := by
    intro r
    rw [← hone, ← hmul, ← hmul, one_mul, mul_one]
  intro a b x ha hb hx hkey
  obtain ⟨a', ha'⟩ := hsurj a
  obtain ⟨b', hb'⟩ := hsurj b
  obtain ⟨x', hx'⟩ := hsurj x
  rw [ha] at ha'
  rw [hb] at hb'
  rw [hx] at hx'
  subst ha'
  subst hb'
  subst hx'
  have hkey' : a' * x' + b' = 1 := by
    apply hinj
    rw [hadd, hmul, hone]
    exact hkey
  obtain ⟨y', hy'⟩ := hR a' b' x' hkey'
  obtain ⟨U, hU⟩ := hy'
  have hUeq : ψ a' + ψ b' * ψ y' = ψ (U : R) := by rw [← hmul, ← hadd, hU]
  refine ⟨ψ y', ψ ((U⁻¹ : Rˣ) : R), hmem _, hmem _, ?_, ?_⟩
  · rw [hUeq, ← hmul, U.mul_inv, hone]
  · rw [hUeq, ← hmul, U.inv_mul, hone]

end DartLean
