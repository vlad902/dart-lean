module

public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.Rings.R_146.Vamos
public import DartLean.Slop.Rings.R_178.Def
public import DartLean.Slop.Rings.R_146.WittTorch
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

namespace DartLean

/-! # DART `RING_000146`: Facchini's torch ring

DaRT: *Let `W = RING_000178`.  The field `F` contains two maximal (linearly compact) valuation
domains `V₁` and `V₂` with fields of fractions equal to `F` and `V₁ + V₂ = F`.  Let
`S = V₁ ∩ V₂`, and `Mᵢ` be the maximal ideals of `Vᵢ`.  Set `T = {(x,y) ∈ W : x ∈ S}` and
`I = {(0,y) ∈ W : y ∈ M₁}`; then `I` is an ideal of `T`.  The ring is `T/I`.*

Source: Alberto Facchini, *On the structure of torch rings*, Rocky Mountain J. Math. **13**
(1983), no. 3, 423–428, §1, pp. 425–426.

`W = RING_000178 = W₂(F)` with `F = F₂tbar = AlgebraicClosure 𝔽₂((t))`
(`Slop/Rings/R_178/Def.lean`), so `p = 2` and the ring has characteristic `4`.  All of
Facchini's construction downstream of `(V₁, V₂)` is `DartLean/Slop/Rings/R_146/R_146.lean`, stated for an
arbitrary `S : Subring F` and `M : AddSubgroup F` with `S · M ⊆ M`: `R_146.T S` is DaRT's
`T` (a subring of `RING_000178`), `R_146.torchIdeal` is DaRT's `I` — *that `I` is an ideal of
`T`, which DaRT asserts, is verified there* — and `R_146.TorchRing` is `T ⧸ I`.

**Formalized as DaRT states it.**  `R_146.Param` carries DaRT's hypothesis
`V₁ + V₂ = F` (`add_eq`) and DaRT's maximality (`Torch.IsMaximalValuationRing`, Kaplansky's
congruence characterization of linear compactness, as in `P_167/Def.lean`), plus **properness**
`V₁ ≠ F`, `V₂ ≠ F` (`ne_top₁`, `ne_top₂`): "fields of fractions equal to `F`" is automatic for a
`ValuationSubring F` and so needs no field.

*Why properness is required.*  `F` itself is (trivially) a maximal valuation ring of `F`, and
`F + V = F` for every `V`, so without `ne_top₁`/`ne_top₂` the pair `(F, F)` — or `(F, V₂)` — would
be a member of the family.  For it `S = V₂` is local, hence so is `T ⧸ I`, and the ring is **not**
a torch ring (torch condition 1 is "not local").  Facchini and Vámos mean nontrivial valuations
(Vámos's Theorem A produces nontrivial ones); `Vamos.exists_pair` records that they are proper.
One might read Facchini's hypothesis as *independence* (no common
nonzero prime) rather than DaRT's `V₁ + V₂ = F`, but in Vámos's paper —
the source Facchini cites (P. Vámos, *Multiply maximally complete fields*, J. London Math. Soc. (2) **12** (1975) 103–111) — the two
are the *same* condition, by definition: *"Two valuations `v₁` and `v₂` on a field `K` are said
to be **independent** if `K_{v₁} + K_{v₂} = K` or, equivalently, if `K_{v₁}` and `K_{v₂}` have no
common non-zero prime ideal"* (§1, p. 103).  So DaRT's wording is faithful, and `add_eq` is
exactly Facchini's hypothesis.

**`R_146.Param.nonempty` is proved** in `DartLean/Slop/Rings/R_146/Vamos.lean`: it is Vámos's
Theorem A.  No concrete witness exists (a maximal valued field is complete, and `F` is not), so
the pair is built on the Hahn-series field `𝔽₂ᵃˡᵍ((ℚ))` — whose valuation subring is maximal by
Krull/Kaplansky and which is algebraically closed by
`KaplanskyAlgClosed.isAlgClosed_hahnSeries_rat` — and transported to `F` along the Steinitz
isomorphism. -/

/-- DaRT's free parameter for `RING_000146`: two maximal (linearly compact) valuation subrings of
`F = F₂tbar` with `V₁ + V₂ = F`. -/
structure R_146.Param where
  /-- The first maximal valuation subring. -/
  V₁ : ValuationSubring F₂tbar
  /-- The second maximal valuation subring. -/
  V₂ : ValuationSubring F₂tbar
  /-- `V₁` is a maximal (linearly compact) valuation ring. -/
  maximal₁ : Torch.IsMaximalValuationRing V₁
  /-- `V₂` is a maximal (linearly compact) valuation ring. -/
  maximal₂ : Torch.IsMaximalValuationRing V₂
  /-- `V₁` is a *proper* valuation subring (a valuation *domain* in Facchini's sense, not `F`). -/
  ne_top₁ : V₁ ≠ ⊤
  /-- `V₂` is a *proper* valuation subring. -/
  ne_top₂ : V₂ ≠ ⊤
  /-- DaRT's hypothesis `V₁ + V₂ = F`. -/
  add_eq : ∀ x : F₂tbar, ∃ a ∈ V₁, ∃ b ∈ V₂, x = a + b

/-- **Vacuity guard**: an empty `Param` would make every cell about `R_146` vacuously true.  This
holds by **Vámos's Theorem A** (*Multiply maximally complete fields*, J. London Math. Soc. (2)
**12** (1975), 103–111), which Facchini cites for the existence of the pair.

No explicit pair can be exhibited, since a maximal valued field is complete while
`F = AlgebraicClosure 𝔽₂((t))` is not; the witness is built on the Hahn-series field
`𝔽₂ᵃˡᵍ((ℚ))`, which has the same characteristic and cardinality, and transported to `F` along
Steinitz.  See `Vamos.exists_pair`. -/
instance R_146.Param.nonempty : Nonempty R_146.Param :=
  let ⟨V₁, V₂, h₁, h₂, ht₁, ht₂, hsum⟩ := Vamos.exists_pair
  ⟨⟨V₁, V₂, h₁, h₂, ht₁, ht₂, hsum⟩⟩

namespace R_146

/-- `S = V₁ ∩ V₂`. -/
noncomputable def S (prm : R_146.Param) : Subring F₂tbar := prm.V₁.toSubring ⊓ prm.V₂.toSubring

/-- `M₁`, the maximal ideal of `V₁`, as a subgroup of `F`. -/
noncomputable def M (prm : R_146.Param) : AddSubgroup F₂tbar := prm.V₁.nonunits.toAddSubgroup

theorem mem_S {prm : R_146.Param} {x : F₂tbar} : x ∈ S prm ↔ x ∈ prm.V₁ ∧ x ∈ prm.V₂ := Iff.rfl

theorem mem_M {prm : R_146.Param} {x : F₂tbar} : x ∈ M prm ↔ prm.V₁.valuation x < 1 := Iff.rfl

theorem mem_M_iff {prm : R_146.Param} {x : F₂tbar} : x ∈ M prm ↔ x = 0 ∨ x⁻¹ ∉ prm.V₁ :=
  ValuationSubring.mem_nonunits_iff_or prm.V₁

/-- `M₁` is stable under multiplication by `S`, which is what makes `I` an ideal of `T`. -/
theorem smul_mem (prm : R_146.Param) : ∀ s ∈ S prm, ∀ y ∈ M prm, s * y ∈ M prm := by
  intro s hs y hy
  have hs1 : s ∈ prm.V₁ := (mem_S.mp hs).1
  rw [mem_M_iff] at hy ⊢
  rcases eq_or_ne (s * y) 0 with h | h
  · exact Or.inl h
  refine Or.inr fun hinv => ?_
  have hs0 : s ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  refine (hy.resolve_left hy0) ?_
  have hyinv : y⁻¹ = s * (s * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  rw [hyinv]
  exact Subring.mul_mem _ hs1 hinv

end R_146

/-- **DART `RING_000146`**: Facchini's torch ring `T ⧸ I`, of characteristic `4`. -/
@[implicit_reducible]
noncomputable def R_146 (prm : R_146.Param) : Type :=
  R_146.TorchRing (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm)

noncomputable instance (prm : R_146.Param) : CommRing (R_146 prm) :=
  inferInstanceAs
    (CommRing (R_146.TorchRing (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm)))

instance (prm : R_146.Param) : Nontrivial (R_146 prm) :=
  inferInstanceAs
    (Nontrivial (R_146.TorchRing (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm)))

attribute [dart_ring] R_146

end DartLean
