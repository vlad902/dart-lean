module

public import DartLean.Slop.Rings.R_148.Monomial
public import DartLean.Slop.Rings.R_148.Base

@[expose] public section

namespace DartLean

open MvPolynomial

namespace R_148

/-! # `T = R_158` is `σ`-prime

The engine behind DART's `PROP_000009` (prime) for `RING_000148`.  For nonzero `u, v ∈ T` we
produce arbitrarily large `n` with `u · σⁿ(v) ≠ 0`, where `σ` is the shift `xᵢ ↦ x_{i+1}`.

The proof reuses `R_158`'s own `killOutside` machinery.  Pick monomials `m` of a lift `f` of `u`
and `m'` of a lift `g` of `v` whose index sets `A`, `B` are progression-free (possible exactly
because `f, g ∉ I`).  Shifting `B` by a large `n` puts it far to the right of `A`, and the union
`A ∪ (B + n)` is then *still* progression-free: a mixed progression would need its middle term to
be the average of the outer two, which the gap forbids.  Since `killOutside` of a
progression-free set kills `I` and is a ring map into the **domain** `ℚ[xᵢ : i ∈ ℤ]`, and it
leaves the coefficients at `m` and at `m' + n` untouched, the product `f · σⁿ(g)` survives it and
so is not in `I`. -/

/-- `σⁿ` on lifts is `rename (· + n)`. -/
theorem shift_iterate_mk (n : ℕ) (f : MvPolynomial ℤ ℚ) :
    ((R_158Shift : R_158 → R_158))^[n] (R_158.mk f) = R_158.mk (rename (· + (n : ℤ)) f) := by
  induction n with
  | zero =>
      change R_158.mk f = R_158.mk (rename (fun i : ℤ => i + ((0 : ℕ) : ℤ)) f)
      congr 1
      rw [show (fun i : ℤ => i + ((0 : ℕ) : ℤ)) = id from by funext i; simp, rename_id]
      rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, R_158Shift_mk, shiftEquiv]
      congr 1
      change rename (fun i : ℤ => i + 1) (rename (fun i : ℤ => i + (k : ℤ)) f) = _
      rw [rename_rename,
        show ((fun i : ℤ => i + 1) ∘ fun i : ℤ => i + (k : ℤ))
          = (fun i : ℤ => i + ((k + 1 : ℕ) : ℤ)) from by
            funext i; simp only [Function.comp_apply]; push_cast; ring]

theorem phi_iterate_mk (n : ℕ) (f : MvPolynomial ℤ ℚ) :
    ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] (R_158.mk f)
      = R_158.mk (rename (· + (n : ℤ)) f) := by
  rw [show (((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)) = (R_158Shift : R_158 → R_158)
    from funext phi_apply]
  exact shift_iterate_mk n f

/-- A progression-free set, shifted, is progression-free. -/
theorem progressionFree_shift {B : Finset ℤ} {n : ℤ}
    (hB : ProgressionFree (↑B : Set ℤ)) :
    ProgressionFree (↑(B.image (fun i => i + n)) : Set ℤ) := by
  rintro z a ha ⟨h1, h2, h3⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h1 h2 h3
  obtain ⟨b1, hb1, e1⟩ := h1
  obtain ⟨b2, hb2, e2⟩ := h2
  obtain ⟨b3, hb3, e3⟩ := h3
  refine hB b1 a ha ⟨hb1, ?_, ?_⟩
  · have : b2 = b1 + a := by omega
    exact this ▸ hb2
  · have : b3 = b1 + 2 * a := by omega
    exact this ▸ hb3

/-- **The gap lemma.**  If `A` and `B` both sit in `[-N, N]` and are progression-free, and
`n ≥ 6N + 1`, then `A ∪ (B + n)` is progression-free. -/
theorem progressionFree_union {A B : Finset ℤ} {N : ℕ} {n : ℤ}
    (hA : ProgressionFree (↑A : Set ℤ)) (hB : ProgressionFree (↑B : Set ℤ))
    (hAb : ∀ i ∈ A, i.natAbs ≤ N) (hBb : ∀ i ∈ B, i.natAbs ≤ N)
    (hn : (6 * N + 1 : ℤ) ≤ n) :
    ProgressionFree (↑(A ∪ B.image (fun i => i + n)) : Set ℤ) := by
  have hB' := progressionFree_shift (B := B) (n := n) hB
  have hbnd : ∀ u : ℤ, u ∈ (↑(A ∪ B.image (fun i => i + n)) : Set ℤ) →
      (-(N : ℤ) ≤ u ∧ u ≤ N ∧ u ∈ (↑A : Set ℤ)) ∨
      (n - N ≤ u ∧ u ≤ n + N ∧ u ∈ (↑(B.image (fun i => i + n)) : Set ℤ)) := by
    intro u hu
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu
    rcases hu with hu | hu
    · have h := hAb u hu
      exact Or.inl ⟨by omega, by omega, by simpa using hu⟩
    · have hu' : u ∈ B.image (fun i => i + n) := by simpa using hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu'
      have h := hBb b hb
      exact Or.inr ⟨by omega, by omega, by simpa using hu'⟩
  rintro z a ha ⟨h1, h2, h3⟩
  rcases hbnd _ h1 with ⟨hz1, hz2, hzA⟩ | ⟨hz1, hz2, hzB⟩ <;>
    rcases hbnd _ h2 with ⟨hy1, hy2, hyA⟩ | ⟨hy1, hy2, hyB⟩ <;>
      rcases hbnd _ h3 with ⟨hw1, hw2, hwA⟩ | ⟨hw1, hw2, hwB⟩ <;>
        first
          | omega
          | exact hA z a ha ⟨hzA, hyA, hwA⟩
          | exact hB' z a ha ⟨hzB, hyB, hwB⟩

/-- **`T` is `σ`-prime**, with `n` arbitrarily large: for nonzero `u, v` and any `n₀` there is
`n ≥ n₀` with `u · σⁿ(v) ≠ 0`. -/
theorem sigma_prime (u v : R_158) (hu : u ≠ 0) (hv : v ≠ 0) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧
      u * (((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] v) ≠ 0 := by
  classical
  obtain ⟨f, rfl⟩ := R_158.mk_surjective u
  obtain ⟨g, rfl⟩ := R_158.mk_surjective v
  rw [R_158.mk, Ne, Ideal.Quotient.eq_zero_iff_mem] at hu hv
  obtain ⟨m, hm, hmpf⟩ := notMem_iff.mp hu
  obtain ⟨m', hm', hm'pf⟩ := notMem_iff.mp hv
  rw [MvPolynomial.mem_support_iff] at hm hm'
  set A : Finset ℤ := m.support with hAdef
  set B : Finset ℤ := m'.support with hBdef
  set N : ℕ := (A ∪ B).sup (fun i => i.natAbs) with hNdef
  refine ⟨max n₀ (6 * N + 1), le_max_left _ _, ?_⟩
  set n : ℕ := max n₀ (6 * N + 1) with hndef
  have hnge : (6 * N + 1 : ℤ) ≤ (n : ℤ) := by
    have : 6 * N + 1 ≤ n := le_max_right _ _
    exact_mod_cast this
  -- the two progression-free index sets
  have hApf : ProgressionFree (↑A : Set ℤ) := by
    rintro z a ha ⟨h1, h2, h3⟩
    simp only [hAdef, Finset.mem_coe, Finsupp.mem_support_iff] at h1 h2 h3
    rcases hmpf z a ha with h | h | h
    exacts [h1 h, h2 h, h3 h]
  have hBpf : ProgressionFree (↑B : Set ℤ) := by
    rintro z a ha ⟨h1, h2, h3⟩
    simp only [hBdef, Finset.mem_coe, Finsupp.mem_support_iff] at h1 h2 h3
    rcases hm'pf z a ha with h | h | h
    exacts [h1 h, h2 h, h3 h]
  set U : Finset ℤ := A ∪ B.image (fun i => i + (n : ℤ)) with hUdef
  have hUpf : ProgressionFree (↑U : Set ℤ) :=
    progressionFree_union hApf hBpf
      (fun i hi => Finset.le_sup (f := fun i : ℤ => i.natAbs) (Finset.mem_union_left _ hi))
      (fun i hi => Finset.le_sup (f := fun i : ℤ => i.natAbs) (Finset.mem_union_right _ hi))
      hnge
  -- neither factor is killed
  have hAsub : ∀ i ∈ m.support, i ∈ (↑U : Set ℤ) := fun i hi => by
    simp only [hUdef, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inl hi
  have hf1 : killOutside (↑U : Set ℤ) f ≠ 0 := by
    intro h0
    rw [← coeff_killOutside (↑U : Set ℤ) f m hAsub, h0, AddMonoidAlgebra.coeff_zero] at hm
    exact hm rfl
  have hinj : Function.Injective (fun i : ℤ => i + (n : ℤ)) := fun a b hab => by
    simpa using hab
  have hmd : ∀ i ∈ (Finsupp.mapDomain (fun i : ℤ => i + (n : ℤ)) m').support,
      i ∈ (↑U : Set ℤ) := by
    intro i hi
    have := Finsupp.mapDomain_support hi
    simp only [hUdef, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inr (by simpa [hBdef] using this)
  have hg1 : killOutside (↑U : Set ℤ) (rename (fun i : ℤ => i + (n : ℤ)) g) ≠ 0 := by
    intro h0
    have hco := coeff_killOutside (↑U : Set ℤ) (rename (fun i : ℤ => i + (n : ℤ)) g)
      (Finsupp.mapDomain (fun i : ℤ => i + (n : ℤ)) m') hmd
    rw [h0, AddMonoidAlgebra.coeff_zero] at hco
    rw [coeff_rename_mapDomain _ hinj] at hco
    exact hm' hco.symm
  -- the product survives
  have hprod : f * rename (fun i : ℤ => i + (n : ℤ)) g ∉ R_158Ideal := by
    intro hmem
    have hker := R_158Ideal_le_ker_killOutside hUpf hmem
    have : killOutside (↑U : Set ℤ) f * killOutside (↑U : Set ℤ)
        (rename (fun i : ℤ => i + (n : ℤ)) g) = 0 := by
      rw [← map_mul]
      exact RingHom.mem_ker.mp hker
    rcases mul_eq_zero.mp this with h | h
    exacts [hf1 h, hg1 h]
  rw [phi_iterate_mk, R_158.mk, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact hprod

end R_148

end DartLean
