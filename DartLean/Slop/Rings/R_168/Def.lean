module

public import DartLean.Slop.Products.EventuallyConstSubring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000168`: eventually constant sequences in `ℤ`

DART's description: *"The subring of `∏_{ℕ} ℤ` of elements which are 'eventually constant' in the
sense that there is some `n` after which all entries are equal for `N > n`."*

This is the `ℤ`-coefficient sibling of `RING_000209` (`DartLean/Slop/Rings/R_209/Def.lean`, the
same construction over `ℚ`), and it is exactly the `S = ⊤` case of the general
`DartLean.EvConst` subring from `DartLean/Slop/Products/EventuallyConstSubring.lean`:

`EvConst (S : Subring D) = {a : ℕ → D | ∃ b ∈ S, ∃ N, ∀ i ≥ N, a i = b}`,

so `EvConst (⊤ : Subring ℤ)` places no condition on the eventual value — precisely DART's
"eventually constant".

### DART's recorded data

`is_commutative: true`, `krull_dim: (unknown)`, and three subsets:

* Nilpotents `{0}` (`SUBSET_000003`) — `R_168_nilpotents_eq`, from reducedness.
* Right singular ideal `{0}` (`SUBSET_000005`) — `R_168_singularIdeal_op_eq`.
* Left singular ideal `{0}` (`SUBSET_000006`) — `R_168_singularIdeal_eq`.

(Both singular ideals come from reducedness via `isLeftNonsingular_of_isReduced`, per this
project's left-handed convention with the right-hand statement taken on `R_168ᵐᵒᵖ`.)

Note the contrast with `R_209`: over the *field* `ℚ` the ring is von Neumann regular with Krull
dimension `0`, while over `ℤ` it is not — `(2, 2, 2, …)` is a nonunit nonzerodivisor with no
quasi-inverse — which is why DART records no Krull dimension here.
-/

/-- DART's `RING_000168` as a `Subring` of `∏_{ℕ} ℤ`: the eventually constant sequences. -/
def evConstIntSubring : Subring (ℕ → ℤ) := EvConst (⊤ : Subring ℤ)

theorem mem_evConstIntSubring {a : ℕ → ℤ} :
    a ∈ evConstIntSubring ↔ ∃ (b : ℤ) (N : ℕ), ∀ i ≥ N, a i = b := by
  constructor
  · rintro ⟨b, -, N, hN⟩; exact ⟨b, N, hN⟩
  · rintro ⟨b, N, hN⟩; exact ⟨b, trivial, N, hN⟩

/-- DART `RING_000168`. -/
@[implicit_reducible]
def R_168 := ↥evConstIntSubring

instance : CommRing R_168 := inferInstanceAs (CommRing ↥(EvConst (⊤ : Subring ℤ)))

instance : Nontrivial R_168 := inferInstanceAs (Nontrivial ↥(EvConst (⊤ : Subring ℤ)))

theorem R_168_isCommutative : ∀ x y : R_168, x * y = y * x := mul_comm

instance : IsReduced R_168 := inferInstanceAs (IsReduced ↥(EvConst (⊤ : Subring ℤ)))

instance : Countable R_168 := inferInstanceAs (Countable ↥(EvConst (⊤ : Subring ℤ)))

instance : Infinite R_168 := inferInstanceAs (Infinite ↥(EvConst (⊤ : Subring ℤ)))

theorem R_168_isReduced : IsReduced R_168 := inferInstance

/-! ### The nilpotents (`SUBSET_000003`) -/

/-! ### The singular ideals (`SUBSET_000005` / `SUBSET_000006`) -/

theorem R_168_isLeftNonsingular : IsLeftNonsingular R_168 :=
  isLeftNonsingular_of_isReduced R_168_isReduced

attribute [dart_ring] R_168

end DartLean
