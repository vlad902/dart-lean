module

public import DartLean.Slop.ChainConditions.GoldieDimension
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Uniform dimension `2` for a commutative ring embedded in a product of two domains

If `ι : R ↪ A × B` is an injective ring hom into a product of two commutative domains, and the
image contains an element `(c, 0)` with `c ≠ 0` and an element `(0, d)` with `d ≠ 0`, then
`R = I ⊕ J`-essentially, with `I = {r | (ι r).2 = 0}` and `J = {r | (ι r).1 = 0}` uniform ideals,
so `udim R R = 2`. -/

namespace R_32

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  (ι : R →+* A × B)

/-- `{r | (ι r).2 = 0}`. -/
def Ifst : Ideal R := RingHom.ker ((RingHom.snd A B).comp ι)

/-- `{r | (ι r).1 = 0}`. -/
def Isnd : Ideal R := RingHom.ker ((RingHom.fst A B).comp ι)

variable {ι}

omit [IsDomain B] in
theorem isUniform_Ifst (hι : Function.Injective ι) (h : ∃ r, (ι r).1 ≠ 0 ∧ (ι r).2 = 0) :
    IsUniformSubmodule (Ifst ι) := by
  refine ⟨?_, fun K L hK hL hK0 hL0 => ?_⟩
  · obtain ⟨r, hr1, hr2⟩ := h
    intro hb
    have : r ∈ Ifst ι := by simp [Ifst, RingHom.mem_ker, hr2]
    rw [hb, Ideal.mem_bot] at this
    exact hr1 (by rw [this]; simp)
  · obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨b, hbL, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    have key : ∀ z ∈ Ifst ι, z ≠ 0 → (ι z).1 ≠ 0 := by
      intro z hz hz0 h1
      have h2 : (ι z).2 = 0 := hz
      exact hz0 (hι (Prod.ext (by simpa using h1) (by simpa using h2)))
    intro hbot
    have hab : a * b ∈ K ⊓ L := ⟨by rw [mul_comm]; exact K.smul_mem b haK, L.smul_mem a hbL⟩
    rw [hbot, Ideal.mem_bot] at hab
    have := congrArg (fun r => (ι r).1) hab
    simp only [map_mul, Prod.fst_mul, map_zero, Prod.fst_zero] at this
    exact mul_ne_zero (key a (hK haK) ha0) (key b (hL hbL) hb0) this

omit [IsDomain A] in
theorem isUniform_Isnd (hι : Function.Injective ι) (h : ∃ r, (ι r).2 ≠ 0 ∧ (ι r).1 = 0) :
    IsUniformSubmodule (Isnd ι) := by
  refine ⟨?_, fun K L hK hL hK0 hL0 => ?_⟩
  · obtain ⟨r, hr1, hr2⟩ := h
    intro hb
    have : r ∈ Isnd ι := by simp [Isnd, RingHom.mem_ker, hr2]
    rw [hb, Ideal.mem_bot] at this
    exact hr1 (by rw [this]; simp)
  · obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    obtain ⟨b, hbL, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    have key : ∀ z ∈ Isnd ι, z ≠ 0 → (ι z).2 ≠ 0 := by
      intro z hz hz0 h1
      have h2 : (ι z).1 = 0 := hz
      exact hz0 (hι (Prod.ext (by simpa using h2) (by simpa using h1)))
    intro hbot
    have hab : a * b ∈ K ⊓ L := ⟨by rw [mul_comm]; exact K.smul_mem b haK, L.smul_mem a hbL⟩
    rw [hbot, Ideal.mem_bot] at hab
    have := congrArg (fun r => (ι r).2) hab
    simp only [map_mul, Prod.snd_mul, map_zero, Prod.snd_zero] at this
    exact mul_ne_zero (key a (hK haK) ha0) (key b (hL hbL) hb0) this

theorem udim_eq_two (hι : Function.Injective ι) (h1 : ∃ r, (ι r).1 ≠ 0 ∧ (ι r).2 = 0)
    (h2 : ∃ r, (ι r).2 ≠ 0 ∧ (ι r).1 = 0) : udim R R = 2 := by
  have hdisj : Disjoint (Ifst ι) (Isnd ι) := by
    rw [Submodule.disjoint_def]
    intro z hz hz'
    have e1 : (ι z).2 = 0 := hz
    have e2 : (ι z).1 = 0 := hz'
    exact hι (Prod.ext (by simpa using e2) (by simpa using e1))
  refine udim_eq_of_isUniformSum
    (E := Ifst ι ⊔ Isnd ι)
    ⟨Ifst ι, Isnd ι, isUniform_Ifst hι h1,
      ⟨Isnd ι, ⊥, isUniform_Isnd hι h2, rfl, disjoint_bot_right, (sup_bot_eq _).symm⟩,
      hdisj, rfl⟩ ?_
  intro K hK
  obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hz' : ι z ≠ 0 := fun h => hz0 (hι (by rw [h, map_zero]))
  intro hbot
  by_cases ha : (ι z).1 = 0
  · have hb : (ι z).2 ≠ 0 := fun hb => hz' (Prod.ext ha hb)
    obtain ⟨r, hr1, hr2⟩ := h2
    have hm : z * r ∈ (Ifst ι ⊔ Isnd ι) ⊓ K :=
      ⟨Ideal.mem_sup_right (by
        change ((ι (z * r)).1) = 0
        simp [ha]), by rw [mul_comm]; exact K.smul_mem r hzK⟩
    rw [hbot, Ideal.mem_bot] at hm
    have := congrArg (fun w => (ι w).2) hm
    simp only [map_mul, Prod.snd_mul, map_zero, Prod.snd_zero] at this
    exact mul_ne_zero hb hr1 this
  · obtain ⟨r, hr1, hr2⟩ := h1
    have hm : z * r ∈ (Ifst ι ⊔ Isnd ι) ⊓ K :=
      ⟨Ideal.mem_sup_left (by
        change ((ι (z * r)).2) = 0
        simp [hr2]), by rw [mul_comm]; exact K.smul_mem r hzK⟩
    rw [hbot, Ideal.mem_bot] at hm
    have := congrArg (fun w => (ι w).1) hm
    simp only [map_mul, Prod.fst_mul, map_zero, Prod.fst_zero] at this
    exact mul_ne_zero ha hr1 this

end R_32

end DartLean
