module

public import DartLean.Slop.Rings.R_148.SigmaPrime

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # Monomial coefficients on `T = R_158`

`T = ℚ[xᵢ : i ∈ ℤ] / I` with `I` a monomial ideal, so `T` has the `ℚ`-basis of monomials `x^α`
with `α` progression-free, and the coefficient `cT α t` of such a monomial is well defined (the
coefficient of any lift: two lifts differ by an element of `I`, all of whose monomials contain a
progression).  For `α` not progression-free we put `cT α t = 0`.

* `cT_mk`, `cT_add`, … : `cT α` is additive and computed on lifts.
* `eq_zero_of_forall_cT` : an element is determined by its progression-free coefficients.
* `cT_mul` : the product formula `cT γ (s t) = Σ_{α+β=γ} cT α s · cT β t` (for progression-free
  `γ`, all `α, β ≤ γ` are progression-free too).
* `cT_phi_iterate` : the shift `σⁿ` just moves exponent vectors by `n`.
* `cT_mul_of_low_left/right` : if one factor has no monomials of degree `< |α|`, only its
  degree-`|α|` part and the constant term of the other factor contribute. -/

namespace R_148

local notation "φ" => ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)

theorem ProgFree.mono {m m' : ℤ →₀ ℕ} (h : m ≤ m') (hm' : ProgFree m') : ProgFree m := by
  intro z a ha
  have h1 := h z
  have h2 := h (z + a)
  have h3 := h (z + 2 * a)
  rcases hm' z a ha with e | e | e <;> omega

theorem progFree_zero : ProgFree 0 := fun _ _ _ => Or.inl rfl

/-- Progression-freeness of the index set. -/
theorem progFree_of_support {m : ℤ →₀ ℕ} (S : Set ℤ) (hsupp : ∀ i, m i ≠ 0 → i ∈ S)
    (hS : ∀ z a : ℤ, 0 < a → ¬(z ∈ S ∧ z + a ∈ S ∧ z + 2 * a ∈ S)) : ProgFree m := by
  intro z a ha
  by_contra hcon
  push Not at hcon
  exact hS z a ha ⟨hsupp _ hcon.1, hsupp _ hcon.2.1, hsupp _ hcon.2.2⟩

open Classical in
/-- The coefficient of the monomial `x^α` in `t ∈ T` (`0` unless `α` is progression-free). -/
noncomputable def cT (α : ℤ →₀ ℕ) (t : R_158) : ℚ :=
  if ProgFree α then (R_158.mk_surjective t).choose.coeff α else 0

theorem coeff_eq_zero_of_mem {f : MvPolynomial ℤ ℚ} (hf : f ∈ R_158Ideal) {α : ℤ →₀ ℕ}
    (hα : ProgFree α) : f.coeff α = 0 := by
  by_contra h
  exact notMem_iff.mpr ⟨α, MvPolynomial.mem_support_iff.mpr h, hα⟩ hf

theorem cT_mk {α : ℤ →₀ ℕ} (hα : ProgFree α) (f : MvPolynomial ℤ ℚ) :
    cT α (R_158.mk f) = f.coeff α := by
  have h := (R_158.mk_surjective (R_158.mk f)).choose_spec
  simp only [cT, hα, ite_true]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at h
  rw [Ideal.Quotient.eq] at h
  have := coeff_eq_zero_of_mem h hα
  rwa [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at this

theorem cT_of_not {α : ℤ →₀ ℕ} (hα : ¬ ProgFree α) (t : R_158) : cT α t = 0 := by
  simp only [cT, hα, ite_false]

@[simp] theorem cT_zero (α : ℤ →₀ ℕ) : cT α 0 = 0 := by
  by_cases hα : ProgFree α
  · rw [← map_zero R_158.mk, cT_mk hα]
    simp
  · exact cT_of_not hα 0

theorem cT_add (α : ℤ →₀ ℕ) (s t : R_158) : cT α (s + t) = cT α s + cT α t := by
  by_cases hα : ProgFree α
  · obtain ⟨f, rfl⟩ := R_158.mk_surjective s
    obtain ⟨g, rfl⟩ := R_158.mk_surjective t
    rw [← map_add, cT_mk hα, cT_mk hα, cT_mk hα]
    simp
  · rw [cT_of_not hα, cT_of_not hα, cT_of_not hα, add_zero]

/-- `cT α` as an additive map. -/
noncomputable def cTHom (α : ℤ →₀ ℕ) : R_158 →+ ℚ where
  toFun := cT α
  map_zero' := cT_zero α
  map_add' := cT_add α

theorem cTHom_apply (α : ℤ →₀ ℕ) (t : R_158) : cTHom α t = cT α t := rfl

theorem cT_neg (α : ℤ →₀ ℕ) (t : R_158) : cT α (-t) = -cT α t := map_neg (cTHom α) t

theorem cT_sub (α : ℤ →₀ ℕ) (s t : R_158) : cT α (s - t) = cT α s - cT α t :=
  map_sub (cTHom α) s t

theorem cT_sum {ι : Type*} (α : ℤ →₀ ℕ) (s : Finset ι) (g : ι → R_158) :
    cT α (∑ i ∈ s, g i) = ∑ i ∈ s, cT α (g i) := map_sum (cTHom α) g s

/-- The constant coefficient. -/
theorem cT_zero_eq (t : R_158) : cT 0 t = constantCoeffQuot t := by
  obtain ⟨f, rfl⟩ := R_158.mk_surjective t
  rw [cT_mk progFree_zero, constantCoeffQuot_mk]
  rfl

theorem eq_zero_of_forall_cT {t : R_158} (h : ∀ α, ProgFree α → cT α t = 0) : t = 0 := by
  obtain ⟨f, rfl⟩ := R_158.mk_surjective t
  by_contra hne
  have hf : f ∉ R_158Ideal := fun hf => hne (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  obtain ⟨m, hm, hpf⟩ := notMem_iff.mp hf
  exact MvPolynomial.mem_support_iff.mp hm (by rw [← cT_mk hpf]; exact h m hpf)

theorem exists_cT_ne_zero {t : R_158} (ht : t ≠ 0) : ∃ α, ProgFree α ∧ cT α t ≠ 0 := by
  by_contra h
  push Not at h
  exact ht (eq_zero_of_forall_cT h)

/-- **The product formula.** -/
theorem cT_mul {γ : ℤ →₀ ℕ} (hγ : ProgFree γ) (s t : R_158) :
    cT γ (s * t) = ∑ p ∈ Finset.antidiagonal γ, cT p.1 s * cT p.2 t := by
  obtain ⟨f, rfl⟩ := R_158.mk_surjective s
  obtain ⟨g, rfl⟩ := R_158.mk_surjective t
  rw [← map_mul, cT_mk hγ, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [cT_mk (hγ.mono (hp ▸ le_self_add)), cT_mk (hγ.mono (hp ▸ le_add_self))]

/-! ### Monomials -/

/-- The monomial `x^α` in `T`. -/
noncomputable def monoT (α : ℤ →₀ ℕ) : R_158 := R_158.mk (monomial α 1)

theorem monoT_add (α β : ℤ →₀ ℕ) : monoT (α + β) = monoT α * monoT β := by
  rw [monoT, monoT, monoT, ← map_mul, monomial_mul_monomial, one_mul]

theorem x_eq_monoT (i : ℤ) : R_158.x i = monoT (Finsupp.single i 1) := rfl

theorem cT_monoT {α β : ℤ →₀ ℕ} (hβ : ProgFree β) :
    cT β (monoT α) = if α = β then 1 else 0 := by
  rw [monoT, cT_mk hβ, coeff_monomial]
  by_cases h : α = β
  · simp [h]
  · simp [h, Ne.symm h]

theorem cT_mul_monoT {γ : ℤ →₀ ℕ} (hγ : ProgFree γ) (e : ℤ →₀ ℕ) (t : R_158) :
    cT γ (t * monoT e) = if e ≤ γ then cT (γ - e) t else 0 := by
  obtain ⟨f, rfl⟩ := R_158.mk_surjective t
  rw [monoT, ← map_mul, cT_mk hγ, coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one, cT_mk (hγ.mono tsub_le_self)]
  · rfl

theorem monoT_ne_zero {α : ℤ →₀ ℕ} (hα : ProgFree α) : monoT α ≠ 0 := by
  intro h
  have := congrArg (cT α) h
  rw [cT_monoT hα, cT_zero] at this
  simp at this

/-! ### The shift -/

theorem shift_apply (β : ℤ →₀ ℕ) (k z : ℤ) : β.mapDomain (· + k) z = β (z - k) := by
  have : z = (z - k) + k := by ring
  conv_lhs => rw [this]
  exact Finsupp.mapDomain_apply_of_injective (add_left_injective k) β (z - k)

theorem ProgFree.shift {β : ℤ →₀ ℕ} (hβ : ProgFree β) (k : ℤ) :
    ProgFree (β.mapDomain (· + k)) := by
  intro z a ha
  rw [shift_apply, shift_apply, shift_apply, show z + a - k = z - k + a by ring,
    show z + 2 * a - k = z - k + 2 * a by ring]
  exact hβ (z - k) a ha

theorem mapDomain_shift_shift (β : ℤ →₀ ℕ) (k l : ℤ) :
    (β.mapDomain (· + k)).mapDomain (· + l) = β.mapDomain (· + (k + l)) := by
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext i
  simp only [Function.comp_apply]
  ring

theorem mapDomain_shift_zero (β : ℤ →₀ ℕ) : β.mapDomain (· + (0 : ℤ)) = β := by
  rw [show (fun i : ℤ => i + 0) = id from funext fun i => add_zero i, Finsupp.mapDomain_id]

theorem progFree_shift_iff {β : ℤ →₀ ℕ} (k : ℤ) :
    ProgFree (β.mapDomain (· + k)) ↔ ProgFree β := by
  refine ⟨fun h => ?_, fun h => h.shift k⟩
  have := h.shift (-k)
  rwa [mapDomain_shift_shift, add_neg_cancel, mapDomain_shift_zero] at this

theorem degree_shift (β : ℤ →₀ ℕ) (k : ℤ) : (β.mapDomain (· + k)).degree = β.degree :=
  Finsupp.degree_mapDomain _ _

theorem cT_phi_iterate_shift (β : ℤ →₀ ℕ) (n : ℕ) (t : R_158) :
    cT (β.mapDomain (· + (n : ℤ))) (φ^[n] t) = cT β t := by
  by_cases hβ : ProgFree β
  · obtain ⟨f, rfl⟩ := R_158.mk_surjective t
    rw [phi_iterate_mk, cT_mk (hβ.shift _), cT_mk hβ,
      coeff_rename_mapDomain _ (add_left_injective _)]
  · rw [cT_of_not hβ, cT_of_not (fun h => hβ ((progFree_shift_iff _).mp h))]

theorem cT_phi_iterate (γ : ℤ →₀ ℕ) (n : ℕ) (t : R_158) :
    cT γ (φ^[n] t) = cT (γ.mapDomain (· + (-(n : ℤ)))) t := by
  conv_lhs => rw [show γ = (γ.mapDomain (· + (-(n : ℤ)))).mapDomain (· + (n : ℤ)) by
    rw [mapDomain_shift_shift, neg_add_cancel, mapDomain_shift_zero]]
  exact cT_phi_iterate_shift _ n t

/-! ### Shifted variables and a coefficient formula in `R = T[Y; σ]` -/

theorem phi_iter_x (n : ℕ) (i : ℤ) : φ^[n] (R_158.x i) = R_158.x (i + n) := by
  rw [R_158.x, phi_iterate_mk, rename_X, R_158.x]

theorem phi_iter_xx (n : ℕ) (i j : ℤ) :
    φ^[n] (R_158.x i * R_158.x j) = R_158.x (i + n) * R_158.x (j + n) := by
  rw [← RingHom.coe_pow, map_mul, RingHom.coe_pow, phi_iter_x, phi_iter_x]

theorem coeff_mul_monomial_add (f : SkewPolynomial R_158) (k : ℕ) (c : R_158) (n : ℕ) :
    (f * SkewPolynomial.monomial k c).coeff (n + k) = f.coeff n * φ^[n] c := by
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (n, k)]
  · simp [SkewPolynomial.coeff_monomial]
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    have hj : j ≠ k := by
      rintro rfl
      exact hne (by rw [show i = n by omega])
    simp [SkewPolynomial.coeff_monomial, hj]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : n + k = n + k)) hmem

/-! ### Products with a factor of high order -/

theorem cT_mul_of_low_right {α : ℤ →₀ ℕ} (hα : ProgFree α) (a b : R_158)
    (hb : ∀ γ : ℤ →₀ ℕ, γ.degree < α.degree → cT γ b = 0) :
    cT α (a * b) = cT 0 a * cT α b := by
  rw [cT_mul hα, Finset.sum_eq_single (0, α)]
  · rintro ⟨β, γ⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    simp only at hp hne
    have hβ : β ≠ 0 := by
      rintro rfl
      exact hne (by rw [← hp, zero_add])
    have hlt : γ.degree < α.degree := by
      rw [← hp, map_add]
      have := (Finsupp.degree_eq_zero_iff β).not.mpr hβ
      omega
    rw [hb γ hlt, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add α)) h

theorem cT_mul_of_low_left {α : ℤ →₀ ℕ} (hα : ProgFree α) (a b : R_158)
    (ha : ∀ β : ℤ →₀ ℕ, β.degree < α.degree → cT β a = 0) :
    cT α (a * b) = cT α a * cT 0 b := by
  rw [mul_comm, cT_mul_of_low_right hα b a ha, mul_comm]

end R_148

end DartLean
