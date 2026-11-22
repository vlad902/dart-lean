module

public import DartLean.Slop.Rings.R_157.IdempotentLength
public import DartLean.Slop.Rings.R_157.Radical

@[expose] public section

namespace DartLean

/-! # Composition length of `𝔽₂[S₄]`: `16`

`R = 𝔽₂[S₄]` has `R / J ≅ 𝔽₂ × M₂(𝔽₂)` (`R_157.Rad.rho`), and the idempotent `e = 1 + σ + σ²`
(`σ = (0 1 2)`) maps to `(1, 0)`.  So the simple modules are `𝔽₂` (`e` acts as `1`) and `𝔽₂²`
(`e` acts as `0`), and each satisfies `|S| · |e S| = 4`.  By `card_mul_card_fixSub_eq`,
`4 ^ ℓ(R) = |R| · |e R| = 2²⁴ · 2⁸`: here `e R = {x | σ x = x}` is the space of functions on
`S₄` constant on the `8` orbits of left multiplication by `⟨σ⟩`.  Hence `ℓ(R) = 16`, on both
sides (the right side by the anti-automorphism `g ↦ g⁻¹`).

(Equivalently, with Cartan matrix `[[4, 2], [2, 3]]`: `R = P(𝔽₂) ⊕ P(𝔽₂²)²` has `8 + 8` composition
factors.) -/

namespace R_157.Len

open Equiv MonoidAlgebra R_157.Rad R_157

/-! ### `e = 1 + σ + σ²` maps to `(1, 0)` -/

theorem psi_e3 : 1 + psiMat σ3 + psiMat σ3 * psiMat σ3 = 0 := by decide

theorem rho_e3 : rho e3 = ((1 : ZMod 2), (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  have hs : s3 = dg σ3 := rfl
  rw [e3, hs, map_add, map_add, map_pow, rho_dg, map_one, pow_two]
  ext
  · rfl
  · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one]
    rw [psi_e3]

theorem two_smul_eq_zero {M : Type*} [AddCommGroup M] [Module R_157 M] (s : M) : s + s = 0 := by
  have : (2 : R_157) • s = 0 := by rw [DartLean.R_157.two_eq_zero, zero_smul]
  rwa [two_smul] at this

/-! ### Simple modules -/

/-- Matrix units. -/
def E11 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
/-- Matrix units. -/
def E12 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
/-- Matrix units. -/
def E21 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 1, 0]
/-- Matrix units. -/
def E22 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 0, 1]

section Simple

variable (S : Type) [AddCommGroup S] [Module R_157 S] [IsSimpleModule R_157 S]

theorem jacobson_smul {j : R_157} (hj : j ∈ Ring.jacobson R_157) (s : S) : j • s = 0 := by
  have := Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator R_157 S hj) s
  simpa using this

variable {S}

theorem smul_eq_of_rho_eq {r r' : R_157} (h : rho r = rho r') (s : S) : r • s = r' • s := by
  have : r - r' ∈ Ring.jacobson R_157 := (mem_jacobson_iff _).mpr (by rw [map_sub, h, sub_self])
  have h2 := jacobson_smul S this s
  rwa [sub_smul, sub_eq_zero] at h2

theorem e3_smul_comm (r : R_157) (s : S) : e3 • r • s = r • e3 • s := by
  rw [smul_smul, smul_smul]
  refine smul_eq_of_rho_eq ?_ s
  rw [map_mul, map_mul, rho_e3]
  ext <;> simp [mul_comm]

/-- The fixed points of `e` form a submodule. -/
def fixMod : Submodule R_157 S where
  carrier := {s | e3 • s = s}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero e3
  smul_mem' r s hs := by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [e3_smul_comm, hs]

/-- `|S| · |e S| = 4` for every simple module. -/
theorem card_mul_card_fix : Nat.card S * Nat.card (fixSub e3 S) = 4 := by
  have : Nontrivial S := IsSimpleModule.nontrivial R_157 S
  have : Finite S := by
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have htop : Submodule.span R_157 {x} = ⊤ := by
      rcases eq_bot_or_eq_top (Submodule.span R_157 {x}) with h | h
      · exact absurd (by simpa using h) hx
      · exact h
    have hs : Function.Surjective fun r : R_157 => r • x := by
      intro s
      have : s ∈ Submodule.span R_157 {x} := by rw [htop]; trivial
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
      exact ⟨r, rfl⟩
    exact Finite.of_surjective _ hs
  rcases eq_bot_or_eq_top (fixMod (S := S)) with hF | hF
  · -- `e` acts as `0`: `S ≅ 𝔽₂²`
    have he0 : ∀ s : S, e3 • s = 0 := fun s => by
      have : e3 • s ∈ fixMod (S := S) := by
        change e3 • e3 • s = e3 • s
        rw [smul_smul, e3_isIdempotentElem.eq]
      rw [hF] at this
      exact this
    have hfix : Nat.card (fixSub e3 S) = 1 := by
      have : Subsingleton (fixSub e3 S) := ⟨fun a b => by
        apply Subtype.ext
        have ha : (a : S) = 0 := by rw [← a.property]; exact he0 a
        have hb : (b : S) = 0 := by rw [← b.property]; exact he0 b
        rw [ha, hb]⟩
      exact Nat.card_unique
    -- the action factors through `ψ`
    have hpsi : ∀ r r' : R_157, psiA r = psiA r' → ∀ s : S, r • s = r' • s := by
      intro r r' h s
      have hs : s = (1 - e3) • s := by rw [sub_smul, one_smul, he0, sub_zero]
      rw [hs, smul_smul, smul_smul]
      refine smul_eq_of_rho_eq ?_ s
      rw [map_mul, map_mul, map_sub, map_one, rho_e3]
      ext <;> simp [rho, h]
    choose m hm using fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => rho_surjective (0, A)
    have hmψ : ∀ A, psiA (m A) = A := fun A => congrArg Prod.snd (hm A)
    have hmul : ∀ (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) (s : S), m A • m B • s = m (A * B) • s :=
      fun A B s => by
      rw [smul_smul]; exact hpsi _ _ (by rw [map_mul, hmψ, hmψ, hmψ]) s
    have hone : ∀ s : S, m E11 • s + m E22 • s = s := fun s => by
      rw [← add_smul]
      conv_rhs => rw [← one_smul R_157 s]
      refine hpsi _ _ ?_ s
      rw [map_add, hmψ, hmψ, map_one]; decide
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    obtain ⟨t, ht0, ht⟩ : ∃ t : S, t ≠ 0 ∧ m E11 • t = t := by
      by_cases h1 : m E11 • x = 0
      · refine ⟨m E11 • m E12 • x, fun h0 => hx ?_, ?_⟩
        · have h22 : m E22 • x = m E21 • m E11 • m E12 • x := by
            rw [smul_smul, smul_smul]
            refine hpsi _ _ ?_ x
            simp only [map_mul, hmψ]; decide
          rw [← hone x, h1, zero_add, h22, h0, smul_zero]
        · simp only [smul_smul]
          refine hpsi _ _ ?_ x
          simp only [map_mul, hmψ]; decide
      · refine ⟨m E11 • x, h1, ?_⟩
        rw [smul_smul]
        refine hpsi _ _ ?_ x
        simp only [map_mul, hmψ]; decide
    set u := m E21 • t with hu
    have hu0 : u ≠ 0 := fun h0 => ht0 (by
      have : m E12 • u = t := by
        rw [hu, smul_smul]
        conv_rhs => rw [← ht]
        refine hpsi _ _ ?_ t
        simp only [map_mul, hmψ]; decide
      rw [← this, h0, smul_zero])
    have hut : u ≠ t := fun h0 => ht0 (by
      have : m E11 • u = 0 := by
        rw [hu, smul_smul]
        have : (m E11 * m E21) • t = (0 : R_157) • t := by
          refine hpsi _ _ ?_ t
          simp only [map_mul, hmψ, map_zero]; decide
        rw [this, zero_smul]
      rw [← ht, ← h0, this])
    have htop : Submodule.span R_157 {t} = ⊤ := by
      rcases eq_bot_or_eq_top (Submodule.span R_157 {t}) with h | h
      · exact absurd (by simpa using h) ht0
      · exact h
    have hcol : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
        M * E11 = 0 ∨ M * E11 = E11 ∨ M * E11 = E21 ∨ M * E11 = E11 + E21 := by decide
    have hall : ∀ s : S, s = 0 ∨ s = t ∨ s = u ∨ s = t + u := by
      intro s
      have : s ∈ Submodule.span R_157 {t} := by rw [htop]; trivial
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
      have hr : r • t = m (psiA r * E11) • t := by
        conv_lhs => rw [← ht, smul_smul]
        refine hpsi _ _ ?_ t
        rw [map_mul, hmψ, hmψ]
      rcases hcol (psiA r) with h | h | h | h <;> rw [hr, h]
      · left
        have : m 0 • t = (0 : R_157) • t := by
          refine hpsi _ _ ?_ t
          rw [hmψ, map_zero]
        rw [this, zero_smul]
      · right; left; exact ht
      · right; right; left; rfl
      · right; right; right
        conv_rhs => rw [hu]
        conv_rhs => rw [← ht]
        rw [smul_smul, ← add_smul]
        refine hpsi _ _ ?_ t
        rw [map_add, map_mul, hmψ, hmψ, hmψ]; decide
    have htu : t + u ≠ 0 := fun h => hut (by
      have := two_smul_eq_zero t
      rw [← this] at h
      exact add_left_cancel h)
    have hcard : Nat.card S = 4 := by
      classical
      have : Fintype S := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have huniv : (Finset.univ : Finset S) = {0, t, u, t + u} := by
        ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hall s
      rw [huniv]
      have h1 : t + u ≠ u := fun h => ht0 (by
        have := congrArg (· + u) h
        simpa [add_assoc, two_smul_eq_zero u] using this)
      have h2 : t + u ≠ t := fun h => hu0 (by
        have := congrArg (t + ·) h
        simpa [← add_assoc, two_smul_eq_zero t] using this)
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm ht0, Ne.symm hu0, Ne.symm htu]),
        Finset.card_insert_of_notMem (by simp [hut.symm, h2.symm]),
        Finset.card_insert_of_notMem (by simp [h1.symm]), Finset.card_singleton]
    rw [hcard, hfix]
  · -- `e` acts as `1`: `S ≅ 𝔽₂`
    have he1 : ∀ s : S, e3 • s = s := fun s => by
      have : s ∈ fixMod (S := S) := by rw [hF]; trivial
      exact this
    have hfix : Nat.card (fixSub e3 S) = Nat.card S := by
      have : fixSub e3 S = ⊤ := by ext s; simp [mem_fixSub, he1]
      rw [this, AddSubgroup.card_top]
    have hsc : ∀ (r : R_157) (s : S), r • s = 0 ∨ r • s = s := by
      intro r s
      rw [← he1 s, smul_smul]
      have hc : augA r = 0 ∨ augA r = 1 :=
        (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (augA r)
      rcases hc with hc | hc
      · left
        rw [smul_eq_of_rho_eq (r' := 0) (by
          rw [map_mul, rho_e3, map_zero]; ext <;> simp [rho, hc]) s, zero_smul]
      · right
        rw [smul_eq_of_rho_eq (r' := e3) (by
          rw [map_mul, rho_e3]; ext <;> simp [rho, hc]) s, he1]
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have htop : Submodule.span R_157 {x} = ⊤ := by
      rcases eq_bot_or_eq_top (Submodule.span R_157 {x}) with h | h
      · exact absurd (by simpa using h) hx
      · exact h
    have hcard : Nat.card S = 2 := by
      classical
      have : Fintype S := Fintype.ofFinite S
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have huniv : (Finset.univ : Finset S) = {0, x} := by
        ext s
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have : s ∈ Submodule.span R_157 {x} := by rw [htop]; trivial
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
        exact hsc r x
      rw [huniv, Finset.card_pair (Ne.symm hx)]
    rw [hfix, hcard]

end Simple

/-! ### `|e R| = 2⁸` -/

/-- Representatives of the `8` orbits of `S₄` under left multiplication by `⟨σ⟩`. -/
def reps : Fin 8 → S4 := ![1, swap 0 1, swap 0 3, swap 0 3 * swap 1 2, swap 1 3,
  swap 1 3 * swap 0 2, swap 2 3, swap 2 3 * swap 0 1]

/-- The orbit index. -/
def idx (g : S4) : Fin 8 :=
  ((List.finRange 8).find? fun i => decide (reps i = g ∨ σ3 * reps i = g ∨
    σ3 * σ3 * reps i = g)).getD 0

theorem idx_reps : ∀ i, idx (reps i) = i := by decide
theorem idx_inv_mul : ∀ g, idx (σ3⁻¹ * g) = idx g := by decide
theorem mem_orbit : ∀ g, g = reps (idx g) ∨ g = σ3 * reps (idx g) ∨
    g = σ3 * σ3 * reps (idx g) := by decide

theorem s3_mul_e3 : s3 * e3 = e3 := by
  have h3 := s3_pow_three
  rw [e3]
  calc s3 * (1 + s3 + s3 ^ 2) = s3 + s3 ^ 2 + s3 ^ 3 := by noncomm_ring
    _ = 1 + s3 + s3 ^ 2 := by rw [h3]; abel

theorem e3_fix_iff (x : R_157) : e3 * x = x ↔ s3 * x = x := by
  constructor
  · intro h
    rw [← h, ← mul_assoc, s3_mul_e3]
  · intro h
    have h2 : s3 ^ 2 * x = x := by rw [pow_two, mul_assoc, h, h]
    rw [e3, add_mul, add_mul, one_mul, h, h2]
    have := two_smul_eq_zero (M := R_157) x
    rw [this, zero_add]

theorem coeff_s3_mul (x : R_157) (g : S4) : (s3 * x).coeff g = x.coeff (σ3⁻¹ * g) := by
  rw [s3, coeff_single_mul_apply, one_mul]

theorem natCard_fix_self : Nat.card (fixSub e3 R_157) = 2 ^ 8 := by
  classical
  have hfix : ∀ x : R_157, x ∈ fixSub e3 R_157 ↔ ∀ g, x.coeff (σ3⁻¹ * g) = x.coeff g := by
    intro x
    rw [mem_fixSub, smul_eq_mul, e3_fix_iff]
    constructor
    · intro h g; rw [← coeff_s3_mul, h]
    · intro h; exact GroupAlgebraFun.ext_coeff fun g => by rw [coeff_s3_mul, h]
  have hinv : ∀ x : R_157, x ∈ fixSub e3 R_157 → ∀ g, x.coeff g = x.coeff (reps (idx g)) := by
    intro x hx g
    have h := (hfix x).mp hx
    have h' : ∀ g, x.coeff (σ3 * g) = x.coeff g := fun g => by
      rw [← h (σ3 * g), inv_mul_cancel_left]
    rcases mem_orbit g with hg | hg | hg <;> conv_lhs => rw [hg]
    · rw [h']
    · rw [mul_assoc, h', h']
  let F : fixSub e3 R_157 ≃ (Fin 8 → ZMod 2) :=
    { toFun := fun x i => x.val.coeff (reps i)
      invFun := fun φ => ⟨GroupAlgebraFun.ofFun fun g => φ (idx g), (hfix _).mpr fun g => by
        simp [GroupAlgebraFun.coeff_ofFun, idx_inv_mul]⟩
      left_inv := fun x => Subtype.ext (GroupAlgebraFun.ext_coeff fun g => by
        simp only [GroupAlgebraFun.coeff_ofFun]
        exact (hinv x.val x.property g).symm)
      right_inv := fun φ => funext fun i => by simp [GroupAlgebraFun.coeff_ofFun, idx_reps] }
  rw [Nat.card_congr F, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem natCard_self : Nat.card R_157 = 2 ^ 24 := by
  classical
  rw [Nat.card_congr (R_157.coeffEquiv.trans Finsupp.equivFunOnFinite), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_perm, ZMod.card]
  rfl

end R_157.Len

end DartLean
