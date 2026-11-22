module

public import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.Rings.R_176.P_176
public import DartLean.Slop.Rings.R_176.Jacobson
public import DartLean.Slop.Rings.R_176.MatrixUnits

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `T_ω(ℚ)` is compressible (`PROP_000144`)

The proof of `R_16` (finite `T_m(K)`) carries over:

1. *Diagonalisation.*  For an idempotent `E` with `0/1` diagonal `D = diag(E)`, the element
   `u = E D + (1-E)(1-D)` has diagonal `1`, so `u - 1` is strictly upper triangular and `u` is a
   unit of `T_ω(ℚ)` (`R_176.isUnit_one_add_mul_of_mem_ker`; no nilpotency needed), and
   `u D = E u`.
2. *Diagonal corners.*  An element `Z = D Z D` commuting with all of `D T D` is `q · D`:
   commuting with `E_pp` (`p ∈ supp D`) kills row/column `p` off the diagonal, and with `E_pq`
   (`p < q` in the support) gives `Z_pp = Z_qq`.

Conjugating back, `Z(E T E) = ℚ·E = E Z(T) E`. -/

namespace R_176.P144

open R_176 R_176

/-- Conjugation by a unit, as a ring automorphism. -/
def conjEquiv {R : Type*} [Ring R] (u : Rˣ) : R ≃+* R where
  toFun x := (↑u⁻¹ : R) * x * (u : R)
  invFun x := (u : R) * x * (↑u⁻¹ : R)
  left_inv x := by
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  right_inv x := by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  map_mul' x y := by
    simp only [mul_assoc]
    congr 1
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := by rw [mul_add, add_mul]

theorem entry_diagElt (d : ℕ → ℚ) (i j : ℕ) :
    entry (toEnd (diagElt d)) i j = if i = j then d j else 0 := by
  rw [toEnd_diagElt, entry_diagEnd]

theorem entry_diag_mul (d : ℕ → ℚ) (A : R_176) (i j : ℕ) :
    entry (toEnd (diagElt d * A)) i j = d i * entry (toEnd A) i j := by
  rw [map_mul, entry_mul_single_term _ _ (k := i) fun m hm => Or.inl ?_, entry_diagElt,
    ite_eq_left rfl]
  rw [entry_diagElt, ite_eq_right (Ne.symm hm)]

theorem entry_mul_diag (d : ℕ → ℚ) (A : R_176) (i j : ℕ) :
    entry (toEnd (A * diagElt d)) i j = entry (toEnd A) i j * d j := by
  rw [map_mul, entry_mul_single_term _ _ (k := j) fun m hm => Or.inr ?_, entry_diagElt,
    ite_eq_left rfl]
  rw [entry_diagElt, ite_eq_right hm]

theorem ext_entry {x y : R_176} (h : ∀ i j, entry (toEnd x) i j = entry (toEnd y) i j) : x = y := by
  refine toEnd_injective (Finsupp.lhom_ext fun j c => ?_)
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  exact Finsupp.ext fun i => h i j

theorem entry_algebraMap_mul (q : ℚ) (A : R_176) (i j : ℕ) :
    entry (toEnd (algebraMap ℚ R_176 q * A)) i j = q * entry (toEnd A) i j := by
  rw [map_mul]
  change ((algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q * toEnd A) (Finsupp.single j 1)) i = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem entry_matrixUnit {p q : ℕ} (h : p ≤ q) (i j : ℕ) :
    entry (toEnd (R_176.matrixUnit p q)) i j = if j = q then (if i = p then 1 else 0) else 0 := by
  classical
  rw [R_176.toEnd_matrixUnit h]
  by_cases hj : j = q
  · subst hj
    rw [MatrixUnits.mu, entry_rankOne_self, ite_eq_left rfl, Finsupp.single_apply]
    by_cases hi : i = p
    · subst hi; simp
    · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]
  · rw [MatrixUnits.mu, entry_rankOne_of_ne hj, ite_eq_right hj]

/-- **Diagonal corners have scalar centre.** -/
theorem exists_smul_diag {d : ℕ → ℚ} (hd : ∀ i, d i = 0 ∨ d i = 1) {Z : R_176}
    (hZ : Z = diagElt d * Z * diagElt d)
    (hcomm : ∀ A : R_176, Z * (diagElt d * A * diagElt d) = (diagElt d * A * diagElt d) * Z) :
    ∃ q : ℚ, Z = algebraMap ℚ R_176 q * diagElt d := by
  classical
  set z : ℕ → ℕ → ℚ := fun i j => entry (toEnd Z) i j with hzdef
  have hentry : ∀ i j, z i j = d i * z i j * d j := by
    intro i j
    change entry (toEnd Z) i j = _
    conv_lhs => rw [hZ]
    rw [entry_mul_diag, entry_diag_mul]
  have hsupp : ∀ i j, d i = 0 ∨ d j = 0 → z i j = 0 := by
    intro i j h
    rw [hentry i j]
    rcases h with h | h <;> rw [h] <;> ring
  have hdd : ∀ s : ℕ → ℚ, (∀ i, s i ≠ 0 → d i = 1) →
      diagElt d * diagElt s * diagElt d = diagElt s := by
    intro s hs
    rw [diagElt_mul, diagElt_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply]
    by_cases h : s i = 0
    · rw [h]; ring
    · rw [hs i h]; ring
  have hoff : ∀ p, d p = 1 → ∀ t, t ≠ p → z p t = 0 ∧ z t p = 0 := by
    intro p hp t htp
    have hc := hcomm (diagElt (Pi.single p 1))
    rw [hdd _ (fun i hi => by
      by_cases h : i = p
      · subst h; exact hp
      · exact absurd (Pi.single_eq_of_ne h _) hi)] at hc
    have h1 := congrArg (fun x : R_176 => entry (toEnd x) p t) hc
    have h2 := congrArg (fun x : R_176 => entry (toEnd x) t p) hc
    simp only [entry_mul_diag, entry_diag_mul, Pi.single_eq_same, Pi.single_eq_of_ne htp,
      mul_zero, zero_mul, mul_one, one_mul] at h1 h2
    exact ⟨h1.symm, h2⟩
  have heq : ∀ p q, d p = 1 → d q = 1 → p < q → z p p = z q q := by
    intro p q hp hq hpq
    have hA : diagElt d * R_176.matrixUnit p q * diagElt d = R_176.matrixUnit p q := by
      refine ext_entry fun i j => ?_
      rw [entry_mul_diag, entry_diag_mul, entry_matrixUnit hpq.le]
      by_cases hj : j = q
      · subst hj
        by_cases hi : i = p
        · subst hi; simp [hp, hq]
        · simp [hi]
      · simp [hj]
    have hc := hcomm (R_176.matrixUnit p q)
    rw [hA] at hc
    have h1 := congrArg (fun x : R_176 => entry (toEnd x) p q) hc
    rw [map_mul, entry_mul_single_term _ _ (k := p) fun m hm => Or.inr ?_, map_mul,
      entry_mul_single_term _ (toEnd Z) (k := q) fun m hm => Or.inl ?_] at h1
    · rw [entry_matrixUnit hpq.le, ite_eq_left rfl, ite_eq_left rfl, mul_one, one_mul] at h1
      exact h1
    · rw [entry_matrixUnit hpq.le, ite_eq_right hm]
    · rw [entry_matrixUnit hpq.le, ite_eq_left rfl, ite_eq_right hm]
  by_cases hall : ∀ i, d i = 0
  · refine ⟨0, ext_entry fun i j => ?_⟩
    rw [entry_algebraMap_mul, zero_mul]
    exact hsupp i j (Or.inl (hall i))
  · push Not at hall
    obtain ⟨p₀, hp₀⟩ := hall
    have hp₀1 : d p₀ = 1 := (hd p₀).resolve_left hp₀
    refine ⟨z p₀ p₀, ext_entry fun i j => ?_⟩
    rw [entry_algebraMap_mul, entry_diagElt]
    change z i j = _
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      rcases hd i with h0 | h1
      · rw [hsupp i i (Or.inl h0), h0, mul_zero]
      · rw [h1, mul_one]
        rcases lt_trichotomy i p₀ with hlt | rfl | hgt
        · exact heq i p₀ h1 hp₀1 hlt
        · rfl
        · exact (heq p₀ i hp₀1 h1 hgt).symm
    · rw [ite_eq_right hij, mul_zero]
      rcases hd i with h0 | h1
      · exact hsupp i j (Or.inl h0)
      · exact (hoff i h1 j (Ne.symm hij)).1

theorem diag_idem {E : R_176} (hE : IsIdempotentElem E) (i : ℕ) :
    diagHom E i * diagHom E i = diagHom E i :=
  congrFun (show diagHom E * diagHom E = diagHom E by rw [← map_mul, hE.eq]) i

/-- The diagonal part `D = diag(E)`. -/
noncomputable def diagPart (E : R_176) : R_176 := diagElt (diagHom E)

theorem diagPart_idem {E : R_176} (hE : IsIdempotentElem E) :
    diagPart E * diagPart E = diagPart E := by
  rw [diagPart, diagElt_mul]
  congr 1
  funext i
  exact diag_idem hE i

/-- `u = E D + (1-E)(1-D)`. -/
noncomputable def conjElem (E : R_176) : R_176 := E * diagPart E + (1 - E) * (1 - diagPart E)

theorem isUnit_conjElem {E : R_176} (hE : IsIdempotentElem E) : IsUnit (conjElem E) := by
  have hker : conjElem E - 1 ∈ RingHom.ker diagHom := by
    rw [RingHom.mem_ker]
    simp only [conjElem, diagPart, map_add, map_mul, map_sub, map_one, diagHom_diagElt]
    funext i
    have h := diag_idem hE i
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply]
    linear_combination 2 * h
  have := isUnit_one_add_mul_of_mem_ker hker 1
  rwa [one_mul, add_sub_cancel] at this

theorem conjElem_mul_diag {E : R_176} (hE : IsIdempotentElem E) :
    conjElem E * diagPart E = E * conjElem E := by
  have hDD := diagPart_idem hE
  have h1 : conjElem E * diagPart E
      = E * (diagPart E * diagPart E) + (1 - E) * ((1 - diagPart E) * diagPart E) := by
    simp only [conjElem]; noncomm_ring
  have hz : (1 - diagPart E) * diagPart E = 0 := by rw [sub_mul, one_mul, hDD, sub_self]
  have h2 : E * conjElem E
      = (E * E) * diagPart E + (E * (1 - E)) * (1 - diagPart E) := by
    simp only [conjElem]; noncomm_ring
  have hz2 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
  rw [h1, hDD, hz, mul_zero, add_zero, h2, hE.eq, hz2, zero_mul, add_zero]

end R_176.P144

open R_176 R_176.P144 in
/-- **`T_ω(ℚ)` is compressible.** -/
@[dart_ring_property]
theorem P_144_R_176 : P_144 R_176 := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  rintro z ⟨⟨r, rfl⟩, hcomm⟩
  obtain ⟨u, hu⟩ := isUnit_conjElem he
  set c := conjEquiv u
  have hDE : c e = diagPart e := by
    change (↑u⁻¹ : R_176) * e * (u : R_176) = diagPart e
    rw [mul_assoc, hu, ← conjElem_mul_diag he, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have hY : c (e * r * e) = diagPart e * c (e * r * e) * diagPart e := by
    rw [← hDE, ← map_mul, ← map_mul]
    congr 1
    have h : e * (e * r * e) * e = (e * e) * r * (e * e) := by noncomm_ring
    rw [h, he.eq]
  have hcomm' : ∀ A : R_176, c (e * r * e) * (diagPart e * A * diagPart e)
      = (diagPart e * A * diagPart e) * c (e * r * e) := by
    intro A
    have hA : diagPart e * A * diagPart e = c (e * (c.symm A) * e) := by
      rw [map_mul, map_mul, hDE, RingEquiv.apply_symm_apply]
    rw [hA, ← map_mul, ← map_mul, hcomm _ ⟨c.symm A, rfl⟩]
  have hd : ∀ i, diagHom e i = 0 ∨ diagHom e i = 1 := fun i =>
    IsIdempotentElem.iff_eq_zero_or_one.mp (diag_idem he i)
  obtain ⟨q, hq⟩ := exists_smul_diag hd hY hcomm'
  have hcent : algebraMap ℚ R_176 q ∈ Set.center R_176 :=
    Semigroup.mem_center_iff.mpr fun g => (Algebra.commutes q g).symm
  have hcq : c.symm (algebraMap ℚ R_176 q) = algebraMap ℚ R_176 q := by
    change (u : R_176) * algebraMap ℚ R_176 q * (↑u⁻¹ : R_176) = _
    rw [← Algebra.commutes q (u : R_176), mul_assoc, Units.mul_inv, mul_one]
  have hz : e * r * e = algebraMap ℚ R_176 q * e := by
    have h1 : e * r * e = c.symm (c (e * r * e)) := (RingEquiv.symm_apply_apply _ _).symm
    rw [h1, hq, map_mul, hcq, show diagElt (diagHom e) = c e from hDE.symm,
      RingEquiv.symm_apply_apply]
  refine ⟨algebraMap ℚ R_176 q, hcent, ?_⟩
  simp only
  rw [hz, ← Algebra.commutes, mul_assoc, he.eq]

end DartLean
