module

public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

universe u v

namespace DartLean

/-! # Composition length of a finite ring whose simple modules have two elements

If every simple left `R`-module has at most `2` elements then a finite module `M` has
`|M| ≤ 2 ^ ℓ(M)`; combined with `length_le_of_card_lt_two_pow` this gives `ℓ(M) = n` whenever
`|M| = 2 ^ n`.  The hypothesis holds whenever `R / J(R)` is Boolean (`r² - r ∈ J(R)` for all
`r`): then `R / J(R)` is a commutative Boolean ring, i.e. a product of copies of `𝔽₂`. -/

section Simple

variable {R : Type u} [Ring R]

/-- **If `r² - r ∈ J(R)` for all `r`, every simple module has at most two elements.** -/
theorem simple_card_le_two_of_boolean (hB : ∀ r : R, r * r - r ∈ Ring.jacobson R)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] : Nat.card S ≤ 2 := by
  have hJ : ∀ j ∈ Ring.jacobson R, ∀ s : S, j • s = 0 := fun j hj s => by
    have := Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R S hj) s
    simpa using this
  have hid : ∀ (r : R) (s : S), r • r • s = r • s := fun r s => by
    have := hJ _ (hB r) s
    rw [sub_smul, mul_smul, sub_eq_zero] at this
    exact this
  have hadd : ∀ (r t : R) (s : S), r • t • s + t • r • s = 0 := fun r t s => by
    have h := hid (r + t) s
    simp only [add_smul, smul_add] at h
    rw [hid r s, hid t s] at h
    have : r • s + t • s + (t • r • s + r • t • s) = r • s + t • s + 0 :=
      calc r • s + t • s + (t • r • s + r • t • s)
          = r • s + t • r • s + (r • t • s + t • s) := by abel
        _ = r • s + t • s := h
        _ = r • s + t • s + 0 := (add_zero _).symm
    rw [add_comm]
    exact add_left_cancel this
  have h2 : ∀ (r : R) (s : S), r • s + r • s = 0 := fun r s => by
    have := hadd r r s
    rwa [hid] at this
  have hcomm : ∀ (r t : R) (s : S), r • t • s = t • r • s := fun r t s => by
    have h1 := hadd r t s
    have h3 := h2 t (r • s)
    have : r • t • s = - (t • r • s) := eq_neg_of_add_eq_zero_left h1
    rw [this, neg_eq_iff_add_eq_zero.mpr h3]
  -- each `r` acts as `0` or as the identity
  have hact : ∀ r : R, (∀ s : S, r • s = 0) ∨ (∀ s : S, r • s = s) := fun r => by
    let ρ : S →ₗ[R] S :=
      { toFun := fun s => r • s
        map_add' := fun a b => smul_add r a b
        map_smul' := fun c s => by simp only [RingHom.id_apply]; exact (hcomm r c s) }
    rcases eq_bot_or_eq_top (LinearMap.range ρ) with h | h
    · left
      intro s
      have : ρ s ∈ LinearMap.range ρ := ⟨s, rfl⟩
      rw [h] at this
      exact (Submodule.mem_bot R).1 this
    · right
      intro s
      have : s ∈ LinearMap.range ρ := by rw [h]; trivial
      obtain ⟨s', rfl⟩ := this
      exact hid r s'
  have := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have hsub : (Set.univ : Set S) ⊆ {0, x} := by
    intro s _
    have htop : Submodule.span R {x} = ⊤ := by
      rcases eq_bot_or_eq_top (Submodule.span R {x}) with h | h
      · exact absurd (by simpa using h) hx
      · exact h
    have : s ∈ Submodule.span R {x} := by rw [htop]; trivial
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
    rcases hact r with h | h
    · left; exact h x
    · right; exact h x
  calc Nat.card S = (Set.univ : Set S).ncard := (Set.ncard_univ S).symm
    _ ≤ ({0, x} : Set S).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)

end Simple

section Card

variable {R : Type u} [Ring R]

/-- If all simple `R`-modules have at most two elements then `|M| ≤ 2 ^ n` whenever
`ℓ(M) ≤ n` (for finite `M`). -/
theorem card_le_two_pow_of_length_le
    (hS : ∀ (S : Type v) [AddCommGroup S] [Module R S], IsSimpleModule R S → Nat.card S ≤ 2) :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M] [Finite M],
      Module.length R M ≤ n → Nat.card M ≤ 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ h
    have : Subsingleton M := by
      exact (Module.length_eq_zero_iff (R := R)).mp (by simpa using h)
    simp [Nat.card_unique]
  | succ n ih =>
    intro M _ _ _ h
    rcases subsingleton_or_nontrivial M with hM | hM
    · have : Nat.card M = 1 := Nat.card_unique
      rw [this]; exact Nat.one_le_two_pow
    · have : IsCoatomic (Submodule R M) := inferInstance
      obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left
        (bot_ne_top)
      have hsimple : IsSimpleModule R (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
      have hlen : Module.length R M = Module.length R N + 1 := by
        rw [length_eq_add_submodule N, Module.length_eq_one_iff.mpr hsimple]
      have hN' : Module.length R N ≤ n := by
        have : Module.length R N + 1 ≤ n + 1 := hlen ▸ h
        simpa using this
      have hcard := Submodule.card_eq_card_quotient_mul_card N
      have h1 : Nat.card N ≤ 2 ^ n := ih N hN'
      have h2 : Nat.card (M ⧸ N) ≤ 2 := hS (M ⧸ N) hsimple
      calc Nat.card M = Nat.card (M ⧸ N) * Nat.card N := by rw [hcard, mul_comm]
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul h2 h1
        _ = 2 ^ (n + 1) := by ring

/-- **A finite module of cardinality `2 ^ n` over a ring whose simple modules have at most two
elements has length `n`.** -/
theorem length_eq_of_card_eq_two_pow
    (hS : ∀ (S : Type v) [AddCommGroup S] [Module R S], IsSimpleModule R S → Nat.card S ≤ 2)
    {n : ℕ} {M : Type v} [AddCommGroup M] [Module R M] [Finite M]
    (hcard : Nat.card M = 2 ^ n) : Module.length R M = n := by
  have hle : Module.length R M ≤ n :=
    length_le_of_card_lt_two_pow (by rw [hcard]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine le_antisymm hle ?_
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
  have hmn : m ≤ n := by exact_mod_cast hm ▸ hle
  have := card_le_two_pow_of_length_le hS m M (le_of_eq hm.symm)
  rw [hcard] at this
  have : n ≤ m := (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  rw [← hm]; exact_mod_cast this

end Card

section Ring

variable {R : Type u} [Ring R]

/-- Left length of a finite ring with Boolean semisimple quotient and `2 ^ n` elements. -/
theorem length_self_eq_of_boolean (hB : ∀ r : R, r * r - r ∈ Ring.jacobson R) [Finite R] {n : ℕ}
    (hcard : Nat.card R = 2 ^ n) : Module.length R R = n :=
  length_eq_of_card_eq_two_pow
    (fun S _ _ _ => simple_card_le_two_of_boolean hB S) hcard

/-- Right length of a finite ring with Boolean semisimple quotient and `2 ^ n` elements. -/
theorem length_op_eq_of_boolean (hB : ∀ r : R, r * r - r ∈ Ring.jacobson R) [Finite R] {n : ℕ}
    (hcard : Nat.card R = 2 ^ n) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = n := by
  have hB' : ∀ r : Rᵐᵒᵖ, r * r - r ∈ Ring.jacobson Rᵐᵒᵖ := by
    intro r
    obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
    rw [← MulOpposite.op_mul, ← MulOpposite.op_sub, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    exact hB r
  exact length_eq_of_card_eq_two_pow (fun S _ _ _ => simple_card_le_two_of_boolean hB' S)
    (by rw [Nat.card_congr MulOpposite.opEquiv.symm]; exact hcard)

end Ring

end DartLean
