module

public import DartLean.Slop.Rings.R_71.Def
public import DartLean.Slop.Socle.Socle
public import Mathlib.Tactic.LinearCombination
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # The normal form of `RING_000071`, and everything that follows from it

As an `𝔽₂`-vector space `R_71 = 𝔽₂·1 ⊕ (⨁ᵢ 𝔽₂·xᵢ) ⊕ 𝔽₂·m`.  Only the *spanning* half of that
statement is proved here (`nf71`) — it is all that the three DART cells need — together with
`R_71_m_ne_zero` from `Def.lean`.  From the pair one reads off:

* `m ≠ 0` lies in **every** nonzero ideal (`m71_mem_span_of_ne_zero`): so `R_71` is uniform, its
  socle is `𝔽₂·m`, and that socle is simple (`PROP_000098`);
* an element with scalar part `1` is a unit (`isUnit_of_scalar_one`), one with scalar part `0`
  kills `m` (`mul_m71_eq_zero_of_scalar_zero`): so the only direct summands are `⊥` and `⊤`, and
  a left ideal isomorphic to one of them *is* one of them (`PROP_000092`);
* the double-annihilator identity `ann(ann a) = (a)` (`PROP_000095`).
-/

noncomputable instance : Algebra (ZMod 2) R_71 :=
  inferInstanceAs (Algebra (ZMod 2) (MvPolynomial ℕ (ZMod 2) ⧸ I_71))

/-! ### The linear part -/

/-- `Σᵢ vᵢ·xᵢ`, the "degree-one part" of an element in normal form. -/
noncomputable def lin71 (v : ℕ →₀ ZMod 2) : R_71 := v.sum fun i a => a • x71 i

theorem lin71_def (v : ℕ →₀ ZMod 2) : lin71 v = v.sum fun i a => a • x71 i := rfl

@[simp] theorem lin71_zero : lin71 0 = 0 := Finsupp.sum_zero_index

theorem lin71_add (v w : ℕ →₀ ZMod 2) : lin71 (v + w) = lin71 v + lin71 w :=
  Finsupp.sum_add_index' (fun i => by simp) fun i a b => by simp [add_smul]

theorem lin71_single (i : ℕ) (a : ZMod 2) : lin71 (Finsupp.single i a) = a • x71 i :=
  Finsupp.sum_single_index (by simp)

theorem m71_mul_x71 (i : ℕ) : m71 * x71 i = 0 := by
  rw [← x71_sq i, ← pow_succ, x71_pow_three]

@[simp] theorem m71_mul_m71 : m71 * m71 = 0 := by
  rw [← x71_sq 0, ← pow_add]
  calc x71 0 ^ (2 + 2) = x71 0 ^ 3 * x71 0 := by ring
    _ = 0 := by rw [x71_pow_three, zero_mul]

theorem lin71_mul_x71 (v : ℕ →₀ ZMod 2) (i : ℕ) : lin71 v * x71 i = v i • m71 := by
  rw [lin71_def, Finsupp.sum_mul]
  refine (Finsupp.sum_eq_single i (fun j _ hj => ?_) (fun _ => by simp)).trans ?_
  · change v j • x71 j * x71 i = 0
    rw [smul_mul_assoc, x71_mul hj, smul_zero]
  · change v i • x71 i * x71 i = v i • m71
    rw [smul_mul_assoc, ← pow_two, x71_sq]

theorem lin71_mul_m71 (v : ℕ →₀ ZMod 2) : lin71 v * m71 = 0 := by
  rw [lin71_def, Finsupp.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  change v j • x71 j * m71 = 0
  rw [smul_mul_assoc, mul_comm, m71_mul_x71, smul_zero]

theorem m71_mul_lin71 (v : ℕ →₀ ZMod 2) : m71 * lin71 v = 0 := by
  rw [mul_comm]; exact lin71_mul_m71 v

theorem lin71_mul_lin71 (v w : ℕ →₀ ZMod 2) :
    ∃ e : ZMod 2, lin71 v * lin71 w = e • m71 := by
  refine ⟨w.sum fun j a => a * v j, ?_⟩
  conv_lhs => rw [lin71_def w]
  rw [Finsupp.mul_sum, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change lin71 v * (w j • x71 j) = (w j * v j) • m71
  rw [mul_smul_comm, lin71_mul_x71, smul_smul]

/-! ### The normal form -/

/-- Every element of `R_71` is `c·1 + Σ vᵢxᵢ + d·m`. -/
theorem nf71 (z : R_71) :
    ∃ (c d : ZMod 2) (v : ℕ →₀ ZMod 2), z = c • 1 + lin71 v + d • m71 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_71) z
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨a, 0, 0, ?_⟩
      rw [lin71_zero, zero_smul, add_zero, add_zero, ← Algebra.algebraMap_eq_smul_one]
      rfl
  | add p q hp hq =>
      obtain ⟨c, d, v, hpv⟩ := hp
      obtain ⟨c', d', v', hqv⟩ := hq
      refine ⟨c + c', d + d', v + v', ?_⟩
      rw [map_add, hpv, hqv, lin71_add, add_smul, add_smul]
      abel
  | mul_X p i hp =>
      obtain ⟨c, d, v, hpv⟩ := hp
      refine ⟨0, v i, Finsupp.single i c, ?_⟩
      rw [map_mul, hpv, show (Ideal.Quotient.mk I_71) (X i) = x71 i from rfl, lin71_single,
        zero_smul, zero_add, add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        m71_mul_x71, smul_zero, add_zero, lin71_mul_x71]

/-! ### Units and nilpotents -/

theorem scalar_zero_mul_m71 (d : ZMod 2) (v : ℕ →₀ ZMod 2) :
    (lin71 v + d • m71) * m71 = 0 := by
  rw [add_mul, lin71_mul_m71, smul_mul_assoc, m71_mul_m71, smul_zero, add_zero]

theorem scalar_zero_pow_three (d : ZMod 2) (v : ℕ →₀ ZMod 2) :
    (lin71 v + d • m71) ^ 3 = 0 := by
  set n : R_71 := lin71 v + d • m71 with hn
  obtain ⟨e, he⟩ := lin71_mul_lin71 v v
  have hnm : n * m71 = 0 := scalar_zero_mul_m71 d v
  have hstep : n * lin71 v = e • m71 := by
    rw [hn, add_mul, he, smul_mul_assoc, m71_mul_lin71, smul_zero, add_zero]
  have hn2 : n * n = e • m71 := by
    conv_lhs => rw [hn]
    rw [mul_add, mul_smul_comm, hnm, smul_zero, add_zero, hstep]
  have hn3 : n * n * n = 0 := by
    rw [hn2, smul_mul_assoc, mul_comm m71 n, hnm, smul_zero]
  calc n ^ 3 = n * n * n := by ring
    _ = 0 := hn3

theorem isUnit_of_scalar_one (d : ZMod 2) (v : ℕ →₀ ZMod 2) :
    IsUnit ((1 : ZMod 2) • (1 : R_71) + lin71 v + d • m71) := by
  have hn3 : (lin71 v + d • m71) ^ 3 = 0 := scalar_zero_pow_three d v
  have hz : (1 : ZMod 2) • (1 : R_71) + lin71 v + d • m71 = 1 + (lin71 v + d • m71) := by
    rw [one_smul]; abel
  rw [hz]
  exact IsUnit.of_mul_eq_one (b := 1 - (lin71 v + d • m71) + (lin71 v + d • m71) ^ 2)
    (by linear_combination hn3)

/-! ### `m` lies in every nonzero ideal -/

/-- **The key fact**: every nonzero element of `R_71` generates an ideal containing `m`. -/
theorem m71_mem_span_of_ne_zero {z : R_71} (hz : z ≠ 0) : m71 ∈ Ideal.span ({z} : Set R_71) := by
  obtain ⟨c, d, v, rfl⟩ := nf71 z
  rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
  · by_cases hv : ∀ i, v i = 0
    · have hv0 : v = 0 := Finsupp.ext fun i => by rw [hv i, Finsupp.zero_apply]
      subst hv0
      rcases DartLean.SemiArtinianCompletion.zmod2_cases d with rfl | rfl
      · exact absurd (by simp) hz
      · rw [show (0 : ZMod 2) • (1 : R_71) + lin71 0 + (1 : ZMod 2) • m71 = m71 by simp]
        exact Ideal.mem_span_singleton_self _
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      have hvi : v i = 1 := (DartLean.SemiArtinianCompletion.zmod2_cases (v i)).resolve_left hi
      refine Ideal.mem_span_singleton'.mpr ⟨x71 i, ?_⟩
      rw [mul_comm, zero_smul, zero_add, add_mul, lin71_mul_x71, smul_mul_assoc, m71_mul_x71,
        smul_zero, add_zero, hvi, one_smul]
  · rw [Ideal.span_singleton_eq_top.mpr (isUnit_of_scalar_one d v)]
    trivial

/-- Every nonzero ideal contains `m`. -/
theorem m71_mem_of_ne_bot {I : Ideal R_71} (hI : I ≠ ⊥) : m71 ∈ I := by
  obtain ⟨z, hzI, hz0⟩ := (Submodule.ne_bot_iff _).mp hI
  exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzI)) (m71_mem_span_of_ne_zero hz0)

/-- **`R_71` is uniform.** -/
theorem R_71_uniform {I J : Ideal R_71} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  intro hbot
  have hmem : m71 ∈ I ⊓ J := ⟨m71_mem_of_ne_bot hI, m71_mem_of_ne_bot hJ⟩
  rw [hbot] at hmem
  exact R_71_m_ne_zero ((Submodule.mem_bot _).mp hmem)

theorem lin71_smul (r : ZMod 2) (v : ℕ →₀ ZMod 2) : lin71 (r • v) = r • lin71 v := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases r with rfl | rfl <;> simp

theorem zmod2_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert h; revert x y; decide

/-! ### The socle -/

/-- The product of a normal form with `m` reads off the scalar part. -/
theorem nf_mul_m71 (c d : ZMod 2) (v : ℕ →₀ ZMod 2) :
    ((c • (1 : R_71)) + lin71 v + d • m71) * m71 = c • m71 := by
  simp only [add_mul, smul_mul_assoc, one_mul, lin71_mul_m71, m71_mul_m71, smul_zero, add_zero]

/-- The product of a normal form with `xᵢ`. -/
theorem nf_mul_x71 (c d : ZMod 2) (v : ℕ →₀ ZMod 2) (i : ℕ) :
    ((c • (1 : R_71)) + lin71 v + d • m71) * x71 i = c • x71 i + v i • m71 := by
  simp only [add_mul, smul_mul_assoc, one_mul, lin71_mul_x71, m71_mul_x71, smul_zero, add_zero]

/-- Multiples of `m` are `0` or `m`. -/
theorem mul_m71_cases (r : R_71) : r * m71 = 0 ∨ r * m71 = m71 := by
  obtain ⟨c, d, v, rfl⟩ := nf71 r
  have hkey := nf_mul_m71 c d v
  rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
  · exact Or.inl (by rw [hkey, zero_smul])
  · exact Or.inr (by rw [hkey, one_smul])

theorem span_m71_isAtom : IsAtom (Ideal.span ({m71} : Set R_71)) := by
  constructor
  · intro hbot
    refine R_71_m_ne_zero ((Submodule.mem_bot R_71).mp ?_)
    rw [← hbot]
    exact Ideal.mem_span_singleton_self m71
  · intro I hI
    by_contra hIbot
    obtain ⟨z, hzI, hz0⟩ := (Submodule.ne_bot_iff _).mp hIbot
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hI.le hzI)
    rcases mul_m71_cases r with h | h
    · exact hz0 (by rw [← hr, h])
    · have hzm : z = m71 := by rw [← hr, h]
      have hm : m71 ∈ I := hzm ▸ hzI
      exact hI.ne (le_antisymm hI.le
        (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hm))

/-- **`socle R_71 = 𝔽₂·m`.** -/
theorem socle_R_71 : Ring.socle R_71 = Ideal.span ({m71} : Set R_71) := by
  rw [socle_eq_sSup_atoms]
  refine le_antisymm (sSup_le fun A hA => ?_) (le_sSup span_m71_isAtom)
  obtain ⟨z, hzA, hz0⟩ := (Submodule.ne_bot_iff _).mp hA.1
  have hle : Ideal.span ({m71} : Set R_71) ≤ A := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzA)) (m71_mem_span_of_ne_zero hz0)
  exact le_of_eq ((hA.le_iff.mp hle).resolve_left span_m71_isAtom.1).symm

end DartLean
