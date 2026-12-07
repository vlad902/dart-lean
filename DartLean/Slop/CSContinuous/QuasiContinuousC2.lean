module

public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

universe u

namespace DartLean

/-!
# Quasi-continuous rings with left co-Hopfian property are continuous

Mohamed–Müller, *Continuous and Discrete Modules* (LMS Lecture Notes 147, 1990), Lemma 3.14 says
a quasi-continuous module `M` is continuous as soon as every monomorphism `M → M` with essential
image is an isomorphism.  Their proof goes through Corollary 2.32 (isomorphic submodules of a
quasi-continuous module have isomorphic closures), which in general needs the directly-finite /
purely-infinite type decomposition of injective modules.  When every monomorphism `M → M` is onto,
`M` is directly finite and the type theory is not needed: the internal-cancellation argument of
`QuasiContinuousIC.lean` (Mohamed–Müller Theorem 2.33) runs with *essential submodules* of the two
summands in place of the summands themselves (`nonempty_equiv_compl_of_essential`).

* `QuasiContIC.nonempty_equiv_compl_of_essential` (in `QuasiContinuousIC.lean`) — in a directly
  finite quasi-continuous module, `M = A₁ ⊕ B₁ = A₂ ⊕ B₂` together with isomorphic essential
  submodules `N₁ ≤ₑ A₁`, `N₂ ≤ₑ A₂` give `B₁ ≅ B₂`.
* `QCC2.isC2Ring_of_P_109_of_P_83` — the ring case of Lemma 3.14 for `M = _R R` with the
  hypothesis strengthened to "every monomorphism is onto" (`P_83.left`, left co-Hopfian):
  a left quasi-continuous, left co-Hopfian ring satisfies left C2.
-/

namespace QCC2

open QuasiContIC InternalCancellation

section Ring

variable {R : Type u} [Ring R]

/-- A left co-Hopfian ring is Dedekind-finite: `x * y = 1` makes `l(x) = 0`, so `x` is a unit. -/
theorem isDedekindFiniteMonoid_of_P_83_left (h : P_83.left R) : IsDedekindFiniteMonoid R where
  mul_eq_one_symm {x y} hxy := by
    have hx : IsUnit x := h x fun t ht => by rw [← mul_one t, ← hxy, ← mul_assoc, ht, zero_mul]
    obtain ⟨u, rfl⟩ := hx
    calc y * u = (u⁻¹ : Rˣ) * (u * y) * u := by simp
      _ = 1 := by rw [hxy, mul_one, Units.inv_mul]

/-- **Core of Mohamed–Müller Lemma 3.14 for `_R R`.**  Let `R` be left quasi-continuous and
Dedekind-finite, and let `ψ : R e ≃ I` be an isomorphism from a summand onto a left ideal `I`.
Then there is `c = a + a₂` with `a = ψ e ∈ I`, `a₂ ∈ (1 - e) R (1 - f)` (where `R f` is a closure
of `I`, i.e. `I ≤ₑ R f`), such that `l(c) = 0` and `R c ⊇ I + R (1 - f)` is essential; and if `c`
has a left inverse then `I = R f` is a summand.  This is the monomorphism `R = R(1-e) ⊕ R e → R(1-f) ⊕ R f` built from the
cancellation isomorphism `R(1-e) ≅ R(1-f)` and `ψ`. -/
theorem exists_mono_of_equiv (h109 : P_109.left R) (hdf : IsDedekindFiniteMonoid R) {e : R}
    (he : IsIdempotentElem e) {I : Ideal R} (ψ : (Ideal.span {e} : Ideal R) ≃ₗ[R] I) :
    ∃ c : R, (∀ y : R, y * c = 0 → y = 0) ∧ IsEssential (Ideal.span {c} : Ideal R) ∧
      ((∃ v : R, v * c = 1) → ∃ I' : Ideal R, IsCompl I I') := by
  -- the closure `R f` of `I`
  obtain ⟨S, ⟨S', hS⟩, hIS⟩ := h109.1 I
  obtain ⟨f, hf, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hS
  have hf' : IsIdempotentElem (1 - f) := hf.one_sub
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  -- cancellation: `R (1 - e) ≅ R (1 - f)`
  have hess : IsEssentialIn (Ideal.span {e} : Ideal R) (Ideal.span {e}) :=
    ⟨le_rfl, fun K hK hK0 => by rwa [inf_eq_right.mpr hK]⟩
  obtain ⟨χ⟩ := nonempty_equiv_compl_of_essential (isQC_of_P_109 h109)
    (modDF_of_isDedekindFiniteMonoid hdf) (IsIdempotentElem.isCompl_span_singleton_one_sub he)
    (IsIdempotentElem.isCompl_span_singleton_one_sub hf) hess hIS ψ
  obtain ⟨a', b', hab, hba⟩ := exists_mul_eq_of_linearEquiv he' hf' χ
  -- `a = ψ e`, so `ψ x = x * a` on `R e`
  have hem : e ∈ (Ideal.span {e} : Ideal R) := Ideal.mem_span_singleton_self e
  set a : R := (ψ ⟨e, hem⟩ : R) with ha
  have hψ : ∀ x (hx : x ∈ (Ideal.span {e} : Ideal R)), (ψ ⟨x, hx⟩ : R) = x * a := by
    intro x hx
    have hxe : (⟨x, hx⟩ : (Ideal.span {e} : Ideal R)) = x • (⟨e, hem⟩ : (Ideal.span {e} : Ideal R)) := by
      ext; simpa [smul_eq_mul] using ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx).symm
    rw [hxe, map_smul]
    simp [ha, smul_eq_mul]
  have haI : a ∈ I := (ψ ⟨e, hem⟩).property
  have haf : a * f = a := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp (hIS.le haI)
  -- `a₂ = (1 - e) a' (1 - f)`
  set a₂ : R := (1 - e) * a' * (1 - f) with ha₂
  have ha₂f : a₂ * f = 0 := by
    rw [ha₂, mul_assoc ((1 - e) * a'), sub_mul (1 : R) f f, one_mul, hf.eq, sub_self, mul_zero]
  have ha₂b : a₂ * b' = 1 - e := by
    -- `a' (1 - f) b' = a' b' a' b' = (1 - e)²`
    have : a' * (1 - f) * b' = 1 - e := by
      rw [← hba, ← mul_assoc, hab, mul_assoc, hab, he'.eq]
    rw [ha₂, mul_assoc, mul_assoc, ← mul_assoc a', this, he'.eq]
  have hea : e * a = a := (hψ e hem).symm
  refine ⟨a + a₂, fun y hy => ?_, ?_, fun ⟨v, hv⟩ => ?_⟩
  · -- `y a ∈ R f`, `y a₂ ∈ R (1 - f)`
    have hya : y * a = 0 := by
      have := congrArg (· * f) hy
      simp only [add_mul, mul_add, zero_mul, mul_assoc, haf, ha₂f, mul_zero, add_zero] at this
      exact this
    have hya₂ : y * a₂ = 0 := by
      rw [mul_add, hya, zero_add] at hy; exact hy
    have h1 : y * (1 - e) = 0 := by rw [← ha₂b, ← mul_assoc, hya₂, zero_mul]
    have hye : y * e ∈ (Ideal.span {e} : Ideal R) := Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩
    have h2 : y * e = 0 := by
      have hψ0 : ψ ⟨y * e, hye⟩ = 0 :=
        Subtype.ext (by rw [hψ, mul_assoc, hea, hya]; rfl)
      exact congrArg Subtype.val (ψ.injective (hψ0.trans (map_zero ψ).symm))
    calc y = y * e + y * (1 - e) := by rw [← mul_add]; simp
      _ = 0 := by rw [h1, h2, add_zero]
  · -- `R (1 - f) ⊆ R c` (via `b₂ = (1 - f) b' (1 - e)`) and `I ⊆ R a ⊆ R c` (via `e c = a`)
    have hb₂c : (1 - f) * b' * (1 - e) * (a + a₂) = 1 - f := by
      have hb'a' : b' * (1 - e) * a' = 1 - f := by
        rw [← hab, ← mul_assoc, hba, mul_assoc, hba, hf'.eq]
      calc (1 - f) * b' * (1 - e) * (a + a₂)
          = (1 - f) * b' * ((1 - e) * e) * a
            + (1 - f) * (b' * ((1 - e) * (1 - e)) * a') * (1 - f) := by
            rw [ha₂]; nth_rw 1 [← hea]; noncomm_ring
        _ = 1 - f := by
            rw [he'.eq, hb'a', show (1 - e) * e = 0 by rw [sub_mul, one_mul, he.eq, sub_self],
              hf'.eq, hf'.eq]; noncomm_ring
    have hec : e * (a + a₂) = a := by
      have he0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      calc e * (a + a₂) = e * a + e * (1 - e) * a' * (1 - f) := by rw [ha₂]; noncomm_ring
        _ = a := by rw [hea, he0]; noncomm_ring
    have hIc : ∀ z ∈ I, z ∈ (Ideal.span {a + a₂} : Ideal R) := by
      intro z hz
      have hz' : (ψ.symm ⟨z, hz⟩ : R) * a = z := by
        rw [← hψ _ (ψ.symm ⟨z, hz⟩).property]; simp
      exact Ideal.mem_span_singleton'.mpr ⟨(ψ.symm ⟨z, hz⟩ : R) * e, by rw [mul_assoc, hec, hz']⟩
    refine isEssential_of_forall_exists_mul fun x hx => ?_
    by_cases hxf : x * f = 0
    · refine ⟨1, by rwa [one_mul], Ideal.mem_span_singleton'.mpr ⟨x * ((1 - f) * b' * (1 - e)), ?_⟩⟩
      rw [mul_assoc, hb₂c, one_mul, mul_sub, mul_one, hxf, sub_zero]
    · obtain ⟨r, hr0, hrI⟩ := exists_smul_mem_of_isEssentialIn hIS
        (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩) hxf
      simp only [smul_eq_mul] at hr0 hrI
      refine ⟨r, fun h => hr0 (by rw [← mul_assoc, h, zero_mul]), ?_⟩
      have hsplit : r * x = r * (x * f) + r * x * (1 - f) := by noncomm_ring
      rw [hsplit]
      refine Ideal.add_mem _ (hIc _ hrI) (Ideal.mem_span_singleton'.mpr ⟨r * x * ((1 - f) * b' * (1 - e)), ?_⟩)
      rw [mul_assoc, hb₂c]
  · -- `f = (f v) (a + a₂)`, and multiplying by `f` kills the `a₂` part
    have hfI : f ∈ I := by
      have h1 : f = f * v * a := by
        calc f = f * (v * (a + a₂)) * f := by rw [hv, mul_one, hf.eq]
          _ = f * v * (a * f) + f * v * (a₂ * f) := by noncomm_ring
          _ = f * v * a := by rw [haf, ha₂f, mul_zero, add_zero]
      rw [h1]
      simpa [smul_eq_mul] using I.smul_mem (f * v) haI
    have hIeq : I = Ideal.span {f} := le_antisymm hIS.le (by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfI)
    exact ⟨Ideal.span {1 - f}, hIeq ▸ IsIdempotentElem.isCompl_span_singleton_one_sub hf⟩

/-- **Mohamed–Müller Lemma 3.14, ring case under left co-Hopfian.**  A left quasi-continuous,
left co-Hopfian ring satisfies left C2. -/
theorem isC2Ring_of_P_109_of_P_83 (h109 : P_109.left R) (h83 : P_83.left R) : IsC2Ring R := by
  intro I D ⟨D', hD⟩ ⟨φ⟩
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  obtain ⟨c, hc, -, hsum⟩ := exists_mono_of_equiv h109 (isDedekindFiniteMonoid_of_P_83_left h83) he
    φ.symm
  obtain ⟨u, rfl⟩ := h83 c hc
  exact hsum ⟨(u⁻¹ : Rˣ), u.inv_mul⟩

/-- **Left quasi-continuous ∧ left co-Hopfian ⟹ left continuous.** -/
theorem P_92_left_of_P_109_of_P_83 (h109 : P_109.left R) (h83 : P_83.left R) : P_92.left R :=
  ⟨h109.1, isC2Ring_of_P_109_of_P_83 h109 h83⟩

end Ring

end QCC2

end DartLean
