module

public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

namespace DartLean

/-! # Semi-Artinian rings: lifting along a square-zero surjection

`SemiArtinianSqZero.P_177_left_of_sqZero`: if `f : R ↠ S` is a surjective ring map whose kernel
`K` satisfies `K · K = 0`, and `S` is left semi-Artinian (`P_177.left`), then so is `R`.

For a proper left ideal `N` of `R`:
* if `K ⊆ N`, the cyclic module `R/N` is an `S`-module and a minimal submodule over `N` comes from
  `S` (`exists_of_ker_le`);
* otherwise pick `i ∈ K \ N`; the colon ideal `C = (N : i) = {r | r i ∈ N}` contains `K` (as
  `K i ⊆ K² = 0`) and is proper, so has a minimal `M' ⊋ C`; then `N + M' i` is minimal over `N`,
  through the isomorphism `R/C ≅ (R i + N)/N`.

Also: division rings are left semi-Artinian (`P_177_left_of_divisionRing`), and the ring
isomorphism `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ` (`prodOpEquiv`) used to move product statements to the
right. -/

namespace SemiArtinianSqZero

universe u

open MulOpposite

/-- `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`. -/
def prodOpEquiv (A B : Type*) [Ring A] [Ring B] : (A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ where
  toFun x := (op x.unop.1, op x.unop.2)
  invFun p := op (p.1.unop, p.2.unop)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- A division ring is left semi-Artinian: its only proper left ideal is `⊥`, with `⊤` minimal
over it. -/
theorem P_177_left_of_divisionRing (D : Type u) [DivisionRing D] : P_177.left D := by
  intro N hN
  have hN0 : N = ⊥ := (Ideal.eq_bot_or_top N).resolve_right hN
  refine ⟨⊤, le_top, Ne.symm hN, fun M' _ _ => ?_⟩
  rcases Ideal.eq_bot_or_top M' with h | h
  · exact Or.inl (h.trans hN0.symm)
  · exact Or.inr h

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f)

/-- The image of a left ideal under a surjective ring map, as a left ideal. -/
def image (X : Ideal R) : Ideal S where
  carrier := f '' X
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, X.add_mem ha hb, map_add f a b⟩
  zero_mem' := ⟨0, X.zero_mem, map_zero f⟩
  smul_mem' := by
    rintro s _ ⟨a, ha, rfl⟩
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨r * a, X.mul_mem_left r ha, map_mul f r a⟩

theorem mem_image_iff {X : Ideal R} (hX : ∀ a, f a = 0 → a ∈ X) (x : R) :
    f x ∈ image f hf X ↔ x ∈ X := by
  refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
  have : x - y ∈ X := hX _ (by rw [map_sub, hyx, sub_self])
  simpa using X.add_mem this hy

theorem comap_image {X : Ideal R} (hX : ∀ a, f a = 0 → a ∈ X) :
    Ideal.comap f (image f hf X) = X :=
  Ideal.ext fun x => mem_image_iff f hf hX x

include hf in
/-- The case `ker f ⊆ N`. -/
theorem exists_of_ker_le (hS : P_177.left S) (N : Ideal R) (hN : N ≠ ⊤)
    (hker : ∀ a, f a = 0 → a ∈ N) :
    ∃ M : Ideal R, N ≤ M ∧ M ≠ N ∧ ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M := by
  have hN' : image f hf N ≠ ⊤ := by
    intro h
    apply hN
    rw [Ideal.eq_top_iff_one, ← mem_image_iff f hf hker, map_one, h]
    exact Submodule.mem_top
  obtain ⟨M₀, hNM₀, hM₀N, hmin⟩ := hS (image f hf N) hN'
  refine ⟨Ideal.comap f M₀, ?_, ?_, ?_⟩
  · intro x hx
    exact hNM₀ ⟨x, hx, rfl⟩
  · intro h
    apply hM₀N
    refine le_antisymm (fun s hs => ?_) hNM₀
    obtain ⟨r, rfl⟩ := hf s
    have hr : r ∈ Ideal.comap f M₀ := hs
    exact ⟨r, h ▸ hr, rfl⟩
  · intro X hNX hXM
    have hXker : ∀ a, f a = 0 → a ∈ X := fun a ha => hNX (hker a ha)
    have h1 : image f hf N ≤ image f hf X := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, hNX ha, rfl⟩
    have h2 : image f hf X ≤ M₀ := by
      rintro _ ⟨a, ha, rfl⟩
      exact hXM ha
    rcases hmin _ h1 h2 with h | h
    · left
      rw [← comap_image f hf hXker, h, comap_image f hf hker]
    · right
      rw [← comap_image f hf hXker, h]

include hf in
/-- **Semi-Artinian lifts along a surjection with square-zero kernel.** -/
theorem P_177_left_of_sqZero (hsq : ∀ a b, f a = 0 → f b = 0 → a * b = 0)
    (hS : P_177.left S) : P_177.left R := by
  intro N hN
  by_cases hker : ∀ a, f a = 0 → a ∈ N
  · exact exists_of_ker_le f hf hS N hN hker
  push Not at hker
  obtain ⟨i, hi, hiN⟩ := hker
  -- the colon ideal `C = {r | r i ∈ N}`
  set C : Ideal R := Submodule.comap (LinearMap.mulRight R i) N with hC
  have hmemC : ∀ r, r ∈ C ↔ r * i ∈ N := fun r => Iff.rfl
  have hCker : ∀ a, f a = 0 → a ∈ C := fun a ha => by
    rw [hmemC, hsq a i ha hi]
    exact N.zero_mem
  have hCtop : C ≠ ⊤ := by
    intro h
    apply hiN
    have : (1 : R) ∈ C := h ▸ Submodule.mem_top
    simpa [hmemC] using this
  obtain ⟨M', hCM', hM'C, hmin⟩ := exists_of_ker_le f hf hS C hCtop hCker
  set M : Ideal R := N ⊔ Submodule.map (LinearMap.mulRight R i) M' with hM
  have hmemM : ∀ z, z ∈ M ↔ ∃ n ∈ N, ∃ m ∈ M', n + m * i = z := by
    intro z
    rw [hM, Submodule.mem_sup]
    constructor
    · rintro ⟨n, hn, k, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨n, hn, m, hm, rfl⟩
    · rintro ⟨n, hn, m, hm, rfl⟩
      exact ⟨n, hn, m * i, ⟨m, hm, rfl⟩, rfl⟩
  refine ⟨M, le_sup_left, ?_, ?_⟩
  · intro h
    apply hM'C
    refine le_antisymm (fun m hm => ?_) hCM'
    rw [hmemC, ← h, hmemM]
    exact ⟨0, N.zero_mem, m, hm, zero_add _⟩
  · intro X hNX hXM
    set P : Ideal R := Submodule.comap (LinearMap.mulRight R i) X with hP
    have hmemP : ∀ r, r ∈ P ↔ r * i ∈ X := fun r => Iff.rfl
    have hCP : C ≤ P := fun r hr => hNX hr
    have hPM' : P ≤ M' := by
      intro r hr
      obtain ⟨n, hn, m, hm, hnm⟩ := (hmemM _).mp (hXM ((hmemP r).mp hr))
      have hrm : r - m ∈ C := by
        rw [hmemC, sub_mul, ← hnm, add_sub_cancel_right]
        exact hn
      simpa using M'.add_mem (hCM' hrm) hm
    rcases hmin P hCP hPM' with h | h
    · left
      refine le_antisymm (fun z hz => ?_) hNX
      obtain ⟨n, hn, m, hm, rfl⟩ := (hmemM z).mp (hXM hz)
      have hmX : m * i ∈ X := by
        have := X.sub_mem hz (hNX hn)
        simpa using this
      have hmC : m ∈ C := h ▸ (hmemP m).mpr hmX
      exact N.add_mem hn ((hmemC m).mp hmC)
    · right
      refine le_antisymm hXM (fun z hz => ?_)
      obtain ⟨n, hn, m, hm, rfl⟩ := (hmemM z).mp hz
      exact X.add_mem (hNX hn) ((hmemP m).mp (h ▸ hm))

include hf in
/-- Mirror: right semi-Artinian lifts along a surjection with square-zero kernel. -/
theorem P_177_right_of_sqZero (hsq : ∀ a b, f a = 0 → f b = 0 → a * b = 0)
    (hS : P_177.right S) : P_177.right R :=
  P_177_left_of_sqZero (RingHom.op f)
    (fun s => ⟨op (hf s.unop).choose, by simp [(hf s.unop).choose_spec]⟩)
    (fun a b ha hb => by
      have ha' : f a.unop = 0 := by simpa using congrArg unop ha
      have hb' : f b.unop = 0 := by simpa using congrArg unop hb
      exact unop_injective (by simp [hsq _ _ hb' ha'])) hS

end SemiArtinianSqZero

end DartLean
