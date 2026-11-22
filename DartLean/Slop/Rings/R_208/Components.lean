module

public import DartLean.Slop.Rings.R_208.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # The two irreducible components of `Rₙ = ℚ[x, y₁, …, yₙ]/(xy₁, …, xyₙ)`

`Spec Rₙ = V(x) ∪ V(y₁, …, yₙ)`.  We package the two component maps
`φA : Rₙ → ℚ[y₁, …, yₙ]` (`x ↦ 0`) and `φB : Rₙ → ℚ[x]` (`yᵢ ↦ 0`), which are jointly
injective (`(x) ∩ (y) = (xy₁, …, xyₙ)`), and agree after evaluating at the origin.
Consequences: every factor is connected, and a `ℚ`-scalar check of units. -/

namespace R_208

variable {n : ℕ}

theorem mem_A_208_iff {f : Poly208 n} :
    f ∈ A_208 n ↔ MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ)) f = 0 := by
  rw [← RingHom.mem_ker, MvPolynomial.ker_map, Polynomial.ker_evalRingHom, Ideal.map_span,
    Set.image_singleton, map_zero, sub_zero, A_208, x208]

/-- The component `V(y₁, …, yₙ) ≅ 𝔸¹`: kill every `yᵢ`. -/
noncomputable def phiB (n : ℕ) : Factor208 n →+* Polynomial ℚ :=
  Ideal.Quotient.lift (I_208 n) (constantCoeff : Poly208 n →+* Polynomial ℚ) (fun a ha => by
    rw [I_208_eq_inf] at ha
    exact mem_B_208_iff.mp ha.2)

/-- The component `V(x) ≅ 𝔸ⁿ`: kill `x`. -/
noncomputable def phiA (n : ℕ) : Factor208 n →+* MvPolynomial (Fin n) ℚ :=
  Ideal.Quotient.lift (I_208 n) (MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ))) (fun a ha => by
    rw [I_208_eq_inf] at ha
    exact mem_A_208_iff.mp ha.1)

@[simp] theorem phiB_mk (f : Poly208 n) :
    phiB n (Ideal.Quotient.mk _ f) = constantCoeff f := rfl

@[simp] theorem phiA_mk (f : Poly208 n) :
    phiA n (Ideal.Quotient.mk _ f) = MvPolynomial.map (Polynomial.evalRingHom (0 : ℚ)) f := rfl

theorem eq_zero_of_phi {a : Factor208 n} (hA : phiA n a = 0) (hB : phiB n a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem, I_208_eq_inf]
  exact ⟨mem_A_208_iff.mpr hA, mem_B_208_iff.mpr hB⟩

theorem eq_of_phi {a b : Factor208 n} (hA : phiA n a = phiA n b) (hB : phiB n a = phiB n b) :
    a = b :=
  sub_eq_zero.mp (eq_zero_of_phi (by rw [map_sub, hA, sub_self]) (by rw [map_sub, hB, sub_self]))

/-- Evaluation at the origin. -/
noncomputable def ev0 (n : ℕ) : Factor208 n →+* ℚ :=
  (Polynomial.evalRingHom (0 : ℚ)).comp (phiB n)

theorem constantCoeff_phiA (a : Factor208 n) : constantCoeff (phiA n a) = ev0 n a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [phiA_mk, ev0, RingHom.comp_apply, phiB_mk, Polynomial.coe_evalRingHom]
  rw [MvPolynomial.constantCoeff_map]
  rfl

/-- The scalars `ℚ → Rₙ`. -/
noncomputable def κ (n : ℕ) : ℚ →+* Factor208 n :=
  (Ideal.Quotient.mk (I_208 n)).comp (MvPolynomial.C.comp Polynomial.C)

@[simp] theorem phiB_κ (c : ℚ) : phiB n (κ n c) = Polynomial.C c := by
  simp [κ]

@[simp] theorem phiA_κ (c : ℚ) : phiA n (κ n c) = MvPolynomial.C c := by
  simp [κ]

@[simp] theorem ev0_κ (c : ℚ) : ev0 n (κ n c) = c := by
  simp [ev0]

/-- The image of `x`. -/
noncomputable def xx (n : ℕ) : Factor208 n := Ideal.Quotient.mk _ (x208 n)

/-- The image of `yᵢ`. -/
noncomputable def yy (i : Fin n) : Factor208 n := Ideal.Quotient.mk _ (X i)

@[simp] theorem phiA_xx : phiA n (xx n) = 0 := by simp [xx, x208]
@[simp] theorem phiB_xx : phiB n (xx n) = Polynomial.X := by simp [xx, x208]
@[simp] theorem phiA_yy (i : Fin n) : phiA n (yy i) = X i := by simp [yy]
@[simp] theorem phiB_yy (i : Fin n) : phiB n (yy i) = 0 := by simp [yy]

theorem xx_mul_yy (i : Fin n) : xx n * yy i = 0 :=
  eq_zero_of_phi (by simp) (by simp)

/-- `ℚ[x]` has only the idempotents `0, 1`. -/
theorem idem_domain {D : Type*} [CommRing D] [IsDomain D] {e : D} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp he

/-- Every factor `Rₙ` is connected: its only idempotents are `0` and `1`. -/
theorem idem_eq_zero_or_one {e : Factor208 n} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hA := idem_domain (he.map (phiA n))
  have hB := idem_domain (he.map (phiB n))
  have hc := constantCoeff_phiA e
  have hev : ev0 n e = Polynomial.eval 0 (phiB n e) := rfl
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact Or.inl (eq_zero_of_phi hA hB)
  · rw [hA, hev, hB] at hc; simp at hc
  · rw [hA, hev, hB] at hc; simp at hc
  · exact Or.inr (eq_of_phi (by rw [hA, map_one]) (by rw [hB, map_one]))

/-- If both component images of `r` are constant, `r` is a scalar. -/
theorem eq_κ_of {r : Factor208 n} {c : ℚ} (hA : phiA n r = MvPolynomial.C c)
    (hB : phiB n r = Polynomial.C c) : r = κ n c :=
  eq_of_phi (by rw [hA, phiA_κ]) (by rw [hB, phiB_κ])

/-- `w = x + y₁ ∈ R_{n+1}`: a non-zero-divisor vanishing at the origin. -/
noncomputable def ww (n : ℕ) : Factor208 (n + 1) := xx (n + 1) + yy 0

@[simp] theorem phiA_ww : phiA (n + 1) (ww n) = X 0 := by simp [ww]
@[simp] theorem phiB_ww : phiB (n + 1) (ww n) = Polynomial.X := by simp [ww]
@[simp] theorem ev0_ww : ev0 (n + 1) (ww n) = 0 := by simp [ev0]

theorem eq_zero_of_mul_ww {f : Factor208 (n + 1)} (h : f * ww n = 0) : f = 0 := by
  refine eq_zero_of_phi ?_ ?_
  · have := congrArg (phiA (n + 1)) h
    rw [map_mul, phiA_ww, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (MvPolynomial.X_ne_zero _)
  · have := congrArg (phiB (n + 1)) h
    rw [map_mul, phiB_ww, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right Polynomial.X_ne_zero

theorem not_isUnit_ww : ¬ IsUnit (ww n) := fun h => by
  have := h.map (ev0 (n + 1))
  rw [ev0_ww] at this
  exact not_isUnit_zero this

/-- `a = r·w·a` forces `a = 0`: `1 - r w` is nonzero on both (domain) components. -/
theorem eq_zero_of_eq_mul_ww_mul {a r : Factor208 (n + 1)} (h : a = r * (ww n * a)) : a = 0 := by
  have h' : (1 - r * ww n) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, ← h, sub_self]
  refine eq_zero_of_phi ?_ ?_
  · have := congrArg (phiA (n + 1)) h'
    rw [map_mul, map_zero, map_sub, map_one, map_mul, phiA_ww] at this
    refine (mul_eq_zero.mp this).resolve_left fun h0 => ?_
    have := congrArg MvPolynomial.constantCoeff h0
    simp at this
  · have := congrArg (phiB (n + 1)) h'
    rw [map_mul, map_zero, map_sub, map_one, map_mul, phiB_ww] at this
    refine (mul_eq_zero.mp this).resolve_left fun h0 => ?_
    have := congrArg (Polynomial.eval 0) h0
    simp at this

/-- `Rₙ` has no minimal ideals: `soc(Rₙ) = 0`. -/
theorem not_isAtom (p : Ideal (Factor208 (n + 1))) : ¬ IsAtom p := by
  intro hp
  obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
  have hle : Ideal.span {ww n * a} ≤ p :=
    (Ideal.span_singleton_le_iff_mem _).mpr (p.mul_mem_left _ hap)
  have hne : Ideal.span {ww n * a} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h0
    exact ha0 (eq_zero_of_mul_ww (by linear_combination h0))
  have heq := (hp.le_iff.mp hle).resolve_left hne
  rw [← heq] at hap
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hap
  exact ha0 (eq_zero_of_eq_mul_ww_mul hr.symm)

end R_208

end DartLean
