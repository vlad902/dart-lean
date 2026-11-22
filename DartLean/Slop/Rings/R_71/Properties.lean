module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_71.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Rings.R_71.Structure
public import DartLean.RingProperties.P_37.Def
public import TauCeti.RingTheory.LocalRing.Basic
public import DartLean.Slop.Rings.R_71.Local

@[expose] public section

/-! # `R_71`: ring-property facts

Proofs of `P_m` facts about `R_71` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000001` (commutative) as **true** for `RING_000071`: it is a quotient of
`𝔽₂[x₁, x₂, …]`. -/
@[dart_ring_property]
theorem P_1_R_71 : P_1 R_71 := by
  dsimp [P_1, R_71]
  infer_instance

end

section

/-! ### `RING_000071` is principally injective

By `P_95_iff` this is the double-annihilator identity: whenever `ann(a) ⊆ ann(b)`, `b ∈ (a)`.
Read off the normal form `c·1 + Σ vᵢxᵢ + d·m`:

* if `a` has scalar part `1` it is a unit and there is nothing to prove;
* otherwise `m ∈ ann(a)`, so `m·b = 0` forces `b` to have scalar part `0` as well;
* if moreover every `vᵢ = 0`, then `a ∈ {0, m}`; for `a = 0` the hypothesis gives `b = 0`, and for
  `a = m` each `xⱼ` lies in `ann(m)`, forcing every `wⱼ = 0`, so `b = d_b·m ∈ (m)`;
* if some `vᵢ = 1`, then `xⱼ ∈ ann(a)` whenever `vⱼ = 0` and `xⱼ + xᵢ ∈ ann(a)` whenever
  `vⱼ = 1` (the two `m`'s cancel in characteristic `2`).  Hence `wⱼ = wᵢ·vⱼ` for every `j`,
  i.e. `w = wᵢ·v`, and since `a·xᵢ = m` one gets `b = a·(wᵢ·1 + (d_b − wᵢd_a)·xᵢ)`.

This is the `(v ≠ 0)` case where DART's `𝔽₂`-orthogonality `(v^⊥)^⊥ = 𝔽₂v` is used; it is exactly
the statement that a linear functional on `V = ℕ →₀ 𝔽₂` vanishing on the hyperplane `v^⊥` is a
multiple of `B(v, ·)`, and it is finite support that makes it true. -/

@[dart_ring_property]
theorem P_95_left_R_71 : P_95.left R_71 := by
  rw [P_95_iff]
  intro a b hab
  obtain ⟨ca, da, v, rfl⟩ := nf71 a
  obtain ⟨cb, db, w, rfl⟩ := nf71 b
  rcases DartLean.SemiArtinianCompletion.zmod2_cases ca with rfl | rfl
  · -- `a` has scalar part `0`
    have hmA : m71 * ((0 : ZMod 2) • (1 : R_71) + lin71 v + da • m71) = 0 := by
      rw [mul_comm, nf_mul_m71, zero_smul]
    have hmb := hab m71 hmA
    rw [mul_comm, nf_mul_m71] at hmb
    have hcb : cb = 0 := by
      rcases DartLean.SemiArtinianCompletion.zmod2_cases cb with h | h
      · exact h
      · rw [h, one_smul] at hmb; exact absurd hmb R_71_m_ne_zero
    subst hcb
    by_cases hv : ∀ i, v i = 0
    · have hv0 : v = 0 := Finsupp.ext fun i => by rw [hv i, Finsupp.zero_apply]
      subst hv0
      rcases DartLean.SemiArtinianCompletion.zmod2_cases da with rfl | rfl
      · have ha0 : (0 : ZMod 2) • (1 : R_71) + lin71 0 + (0 : ZMod 2) • m71 = 0 := by simp
        have hb0 := hab 1 (by rw [one_mul, ha0])
        rw [one_mul] at hb0
        exact ⟨0, by rw [hb0, mul_zero]⟩
      · have ham : (0 : ZMod 2) • (1 : R_71) + lin71 0 + (1 : ZMod 2) • m71 = m71 := by simp
        have hw0 : ∀ j, w j = 0 := by
          intro j
          have hxa : x71 j * ((0 : ZMod 2) • (1 : R_71) + lin71 0 + (1 : ZMod 2) • m71) = 0 := by
            rw [ham, mul_comm, m71_mul_x71]
          have hxb := hab (x71 j) hxa
          rw [mul_comm, nf_mul_x71, zero_smul, zero_add] at hxb
          rcases DartLean.SemiArtinianCompletion.zmod2_cases (w j) with h | h
          · exact h
          · rw [h, one_smul] at hxb; exact absurd hxb R_71_m_ne_zero
        have hwz : w = 0 := Finsupp.ext fun j => by rw [hw0 j, Finsupp.zero_apply]
        subst hwz
        refine ⟨db • 1, ?_⟩
        rw [ham, mul_smul_comm, mul_one]
        simp
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      have hvi : v i = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases (v i)).resolve_left hi
      have hwj : ∀ j, w j = w i * v j := by
        intro j
        rcases DartLean.SemiArtinianCompletion.zmod2_cases (v j) with hvj | hvj
        · have hxa : x71 j * ((0 : ZMod 2) • (1 : R_71) + lin71 v + da • m71) = 0 := by
            rw [mul_comm, nf_mul_x71, zero_smul, zero_add, hvj, zero_smul]
          have hxb := hab (x71 j) hxa
          rw [mul_comm, nf_mul_x71, zero_smul, zero_add] at hxb
          rw [hvj, mul_zero]
          rcases DartLean.SemiArtinianCompletion.zmod2_cases (w j) with h | h
          · exact h
          · rw [h, one_smul] at hxb; exact absurd hxb R_71_m_ne_zero
        · rw [hvj, mul_one]
          have hxa : (x71 j + x71 i) * ((0 : ZMod 2) • (1 : R_71) + lin71 v + da • m71) = 0 := by
            rw [add_mul, mul_comm (x71 j), mul_comm (x71 i), nf_mul_x71, nf_mul_x71, zero_smul,
              zero_smul, zero_add, zero_add, hvj, hvi, ← add_smul,
              show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]
          have hxb := hab _ hxa
          rw [add_mul, mul_comm (x71 j), mul_comm (x71 i), nf_mul_x71, nf_mul_x71, zero_smul,
            zero_smul, zero_add, zero_add, ← add_smul] at hxb
          rcases DartLean.SemiArtinianCompletion.zmod2_cases (w j + w i) with h | h
          · exact zmod2_add_eq_zero h
          · rw [h, one_smul] at hxb; exact absurd hxb R_71_m_ne_zero
      have hweq : w = w i • v :=
        Finsupp.ext fun j => by rw [Finsupp.smul_apply, smul_eq_mul, hwj j]
      have hax : ((0 : ZMod 2) • (1 : R_71) + lin71 v + da • m71) * x71 i = m71 := by
        rw [nf_mul_x71, zero_smul, zero_add, hvi, one_smul]
      refine ⟨w i • 1 + (db - w i * da) • x71 i, ?_⟩
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, hax, hweq, lin71_smul]
      simp only [smul_add, smul_smul, zero_smul, zero_add, sub_smul]
      rw [Finsupp.smul_apply, smul_eq_mul, hvi, mul_one]
      abel
  · -- `a` has scalar part `1`: it is a unit
    obtain ⟨r, hr⟩ := (isUnit_of_scalar_one da v).exists_right_inv
    exact ⟨r * (cb • (1 : R_71) + lin71 w + db • m71), by
      rw [← mul_assoc, hr, one_mul]⟩

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000071`: `𝔽₂[x₁, x₂, …]` is
countable and `R_71` is a quotient of it. -/
@[dart_ring_property]
theorem P_149_R_71 : P_149 R_71 := inferInstanceAs (Countable R_71)

end

/-- **`PROP_000037` (strongly connected) for `RING_000071`**. -/
@[dart_ring_property]
theorem P_37_R_71 : P_37 R_71 :=
  fun _ he => IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he

end DartLean
