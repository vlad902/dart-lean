module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

/-! # The socle of a ring with a square-zero-like kernel over a socle-free base

Let `π : S →+* A` be surjective, with `Ring.socle A = ⊥`, and let `ι : M →+ S` be an injective
additive map onto `ker π` from an `A`-module `M`, compatible with the module structure
(`s * ι m = ι (π s • m)`).  Then **`Soc(S) = ι(Soc_A M)`**:

* a minimal left ideal `L` of `S` lies in `ker π`, since otherwise `L ⊓ ker π = ⊥` and
  `π(L)` would be a minimal left ideal of `A`;
* the left ideals of `S` inside `ker π` are exactly the `ι`-images of `A`-submodules of `M`, so the
  atoms correspond.

Typical use: `S = A ⋉ M` (`π = fst`, `ι = inr`), and its opposite `(A ⋉ M)ᵐᵒᵖ` over `Aᵐᵒᵖ`. -/

namespace DartLean

namespace R_196

variable {S A M : Type*} [Ring S] [Ring A] [AddCommGroup M] [Module A M]

/-- The data: `π : S ↠ A`, and `ι : M ≅ ker π` additively, `A`-compatible. -/
structure Data (S A M : Type*) [Ring S] [Ring A] [AddCommGroup M] [Module A M] where
  /-- The projection. -/
  π : S →+* A
  /-- The embedding of the kernel. -/
  ι : M →+ S
  π_surjective : Function.Surjective π
  ι_injective : Function.Injective ι
  mem_range : ∀ x, π x = 0 → ∃ m, ι m = x
  π_ι : ∀ m, π (ι m) = 0
  mul_ι : ∀ s m, s * ι m = ι (π s • m)

variable (d : Data S A M)

namespace Data

/-- `ι(N)` as a left ideal of `S`. -/
def toIdeal (N : Submodule A M) : Ideal S where
  carrier := {x | ∃ m ∈ N, d.ι m = x}
  add_mem' := by
    rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    exact ⟨m + n, N.add_mem hm hn, map_add _ _ _⟩
  zero_mem' := ⟨0, N.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro s _ ⟨m, hm, rfl⟩
    exact ⟨d.π s • m, N.smul_mem _ hm, (d.mul_ι s m).symm⟩

theorem mem_toIdeal {N : Submodule A M} {x : S} : x ∈ d.toIdeal N ↔ ∃ m ∈ N, d.ι m = x :=
  Iff.rfl

/-- The `A`-submodule of `M` cut out by a left ideal of `S`. -/
def ofIdeal (L : Ideal S) : Submodule A M where
  carrier := {m | d.ι m ∈ L}
  add_mem' {m n} hm hn := by
    change d.ι (m + n) ∈ L
    rw [map_add]
    exact L.add_mem hm hn
  zero_mem' := by
    change d.ι 0 ∈ L
    rw [map_zero]
    exact L.zero_mem
  smul_mem' a m hm := by
    obtain ⟨s, rfl⟩ := d.π_surjective a
    change d.ι (d.π s • m) ∈ L
    rw [← d.mul_ι]
    exact L.mul_mem_left s hm

theorem mem_ofIdeal {L : Ideal S} {m : M} : m ∈ d.ofIdeal L ↔ d.ι m ∈ L := Iff.rfl

theorem toIdeal_ofIdeal {L : Ideal S} (hL : ∀ x ∈ L, d.π x = 0) :
    d.toIdeal (d.ofIdeal L) = L := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · intro hx
    obtain ⟨m, rfl⟩ := d.mem_range x (hL x hx)
    exact ⟨m, hx, rfl⟩

theorem ofIdeal_toIdeal (N : Submodule A M) : d.ofIdeal (d.toIdeal N) = N := by
  ext m
  constructor
  · rintro ⟨n, hn, h⟩
    rwa [← d.ι_injective h]
  · intro hm
    exact ⟨m, hm, rfl⟩

theorem toIdeal_mono {N N' : Submodule A M} (h : N ≤ N') : d.toIdeal N ≤ d.toIdeal N' := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, h hm, rfl⟩

theorem π_eq_zero_of_mem_toIdeal {N : Submodule A M} {x : S} (hx : x ∈ d.toIdeal N) :
    d.π x = 0 := by
  obtain ⟨m, -, rfl⟩ := hx
  exact d.π_ι m

theorem isAtom_toIdeal {N : Submodule A M} (hN : IsAtom N) : IsAtom (d.toIdeal N) := by
  refine ⟨fun h => hN.1 ?_, fun L hL => ?_⟩
  · rw [← d.ofIdeal_toIdeal N, h]
    ext m
    simp only [mem_ofIdeal, Submodule.mem_bot]
    exact ⟨fun h0 => d.ι_injective (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩
  · have hπ : ∀ x ∈ L, d.π x = 0 := fun x hx => d.π_eq_zero_of_mem_toIdeal (hL.le hx)
    have hlt : d.ofIdeal L < N := by
      refine lt_of_le_of_ne ?_ fun h => hL.ne ?_
      · intro m hm
        rw [← d.ofIdeal_toIdeal N]
        exact hL.le hm
      · rw [← d.toIdeal_ofIdeal hπ, h]
    rw [← d.toIdeal_ofIdeal hπ, hN.2 _ hlt]
    ext x
    simp only [mem_toIdeal, Submodule.mem_bot, exists_eq_left, map_zero, eq_comm]

theorem isAtom_ofIdeal {L : Ideal S} (hL : IsAtom L) (hπ : ∀ x ∈ L, d.π x = 0) :
    IsAtom (d.ofIdeal L) := by
  refine ⟨fun h => hL.1 ?_, fun N hN => ?_⟩
  · rw [← d.toIdeal_ofIdeal hπ, h]
    ext x
    simp only [mem_toIdeal, Submodule.mem_bot, exists_eq_left, map_zero, eq_comm]
  · have hlt : d.toIdeal N < L := by
      refine lt_of_le_of_ne ?_ fun h => hN.ne ?_
      · rw [← d.toIdeal_ofIdeal hπ]
        exact d.toIdeal_mono hN.le
      · rw [← h, d.ofIdeal_toIdeal]
    have h0 := hL.2 _ hlt
    rw [← d.ofIdeal_toIdeal N, h0]
    ext m
    simp only [mem_ofIdeal, Submodule.mem_bot]
    exact ⟨fun h0 => d.ι_injective (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩

/-- **A minimal left ideal lies in `ker π`** when `A` has zero socle. -/
theorem π_eq_zero_of_isAtom (hA : Ring.socle A = ⊥) {L : Ideal S} (hL : IsAtom L) :
    ∀ x ∈ L, d.π x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x₀, hx₀, hπx₀⟩ := hne
  -- `L ⊓ ker π = ⊥`
  have hK : ∀ x ∈ L, d.π x = 0 → x = 0 := by
    intro x hx hπx
    by_contra hx0
    have hle : d.toIdeal (d.ofIdeal L) ≤ L := by
      rintro _ ⟨m, hm, rfl⟩
      exact hm
    have hne : d.toIdeal (d.ofIdeal L) ≠ ⊥ := by
      intro h
      obtain ⟨m, rfl⟩ := d.mem_range x hπx
      have : d.ι m ∈ d.toIdeal (d.ofIdeal L) := ⟨m, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hx0 this
    have heq := (hL.le_iff.mp hle).resolve_left hne
    have : x₀ ∈ d.toIdeal (d.ofIdeal L) := by rw [heq]; exact hx₀
    exact hπx₀ (d.π_eq_zero_of_mem_toIdeal this)
  -- `π(L)` is a minimal left ideal of `A`
  let I : Ideal A :=
    { carrier := d.π '' L
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, L.add_mem hx hy, map_add _ _ _⟩
      zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
      smul_mem' := by
        rintro a _ ⟨x, hx, rfl⟩
        obtain ⟨s, rfl⟩ := d.π_surjective a
        exact ⟨s * x, L.mul_mem_left s hx, map_mul _ _ _⟩ }
  have hI : IsAtom I := by
    refine ⟨fun h => hπx₀ ?_, fun J hJ => ?_⟩
    · have : d.π x₀ ∈ I := ⟨x₀, hx₀, rfl⟩
      rwa [h, Submodule.mem_bot] at this
    · let L' : Ideal S := L ⊓ J.comap d.π
      have hL' : L' ≤ L := inf_le_left
      rcases hL.le_iff.mp hL' with h | h
      · rw [eq_bot_iff]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := hJ.le hy
        have : x ∈ L' := ⟨hx, hy⟩
        rw [h, Submodule.mem_bot] at this
        rw [this, map_zero, Submodule.mem_bot]
      · exfalso
        refine hJ.not_ge fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := hy
        have : x ∈ L' := h ▸ hx
        exact this.2
  have := (socle_eq_sSup_atoms A).symm ▸ hA
  have hle : I ≤ sSup {p : Ideal A | IsAtom p} := le_sSup hI
  rw [this] at hle
  exact hI.1 (le_bot_iff.mp hle)

/-- **`Soc(S) = ι(Soc_A M)`.** -/
theorem mem_socle_iff (hA : Ring.socle A = ⊥) (x : S) :
    x ∈ Ring.socle S ↔ ∃ m ∈ TauCeti.socle A M, d.ι m = x := by
  constructor
  · intro hx
    have hle : Ring.socle S ≤ d.toIdeal (TauCeti.socle A M) := by
      rw [socle_eq_sSup_atoms]
      refine sSup_le fun L hL => ?_
      have hπ := d.π_eq_zero_of_isAtom hA hL
      rw [← d.toIdeal_ofIdeal hπ]
      refine d.toIdeal_mono ?_
      rw [socle_eq_sSup_isAtom]
      exact le_sSup (d.isAtom_ofIdeal hL hπ)
    exact hle hx
  · rintro ⟨m, hm, rfl⟩
    have hle : TauCeti.socle A M ≤ d.ofIdeal (Ring.socle S) := by
      rw [socle_eq_sSup_isAtom]
      refine sSup_le fun N hN => ?_
      intro n hn
      change d.ι n ∈ Ring.socle S
      rw [socle_eq_sSup_atoms]
      exact (le_sSup (d.isAtom_toIdeal hN) : d.toIdeal N ≤ _) ⟨n, hn, rfl⟩
    exact hle hm

end Data

end R_196

end DartLean
