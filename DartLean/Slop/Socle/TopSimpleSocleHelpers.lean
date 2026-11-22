module

public import DartLean.Slop.RingTheorems.T_100611
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.Radicals.SimpleRing
public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.RingProperties.P_37.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # Top simple rings, simple left socles and full idempotents

* `exists_sum_mul_mul_eq_one_of_P_29`: in a top simple ring (`R ⧸ J(R)` simple) every `x ∉ J(R)`
  generates `R` as a two-sided ideal, `1 = ∑ sᵢ x tᵢ`.  In particular every nontrivial idempotent
  is full.
* `not_P_156_left_of_full`: a ring with a nontrivial full idempotent is not left McCoy
  (Camillo–Nielsen, *McCoy rings and zero-divisors*, JPAA 212 (2008), Thm. 10.1).
* `TopSimpleSocle.ker_ρ_le_jacobson`: if `R` is top simple and the left socle `S` is nonzero, the
  right annihilator `K = r(S)` of `S` lies in `J(R)`; when `S` is a simple module `R ⧸ K` embeds in
  the division ring `End(_R S)ᵐᵒᵖ`.
* `TopSimpleSocle.le_jacobson_of_kasch`: in a left Kasch ring with simple left socle every proper
  two-sided ideal lies in `J(R)`.
-/

open Polynomial MulOpposite

variable {R : Type u} [Ring R]

/-- **In a top simple ring, an element outside `J(R)` generates `R` as a two-sided ideal.**
Lift `1 = ∑ s̄ᵢ x̄ t̄ᵢ` from the simple ring `R ⧸ J(R)`: then `u = ∑ sᵢ x tᵢ ∈ 1 + J(R)` is a unit
and `1 = ∑ (u⁻¹ sᵢ) x tᵢ`. -/
theorem exists_sum_mul_mul_eq_one_of_P_29 (h29 : P_29 R) {x : R} (hx : x ∉ Ring.jacobson R) :
    ∃ (n : ℕ) (s t : Fin n → R), ∑ i, s i * x * t i = 1 := by
  have : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hx0 : π x ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨n, s', t', hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hx0
  choose s hs using fun i => Ideal.Quotient.mk_surjective (s' i)
  choose t ht using fun i => Ideal.Quotient.mk_surjective (t' i)
  set u := ∑ i, s i * x * t i with hu
  have huJ : u - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hu, map_sum]
    simp only [map_mul, hs, ht]
    rw [hst, sub_self]
  obtain ⟨v, hv⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp huJ 1
  have hvu : (v : R) = u := by rw [hv]; noncomm_ring
  refine ⟨n, fun i => ((v⁻¹ : Rˣ) : R) * s i, t, ?_⟩
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  simp only [← mul_assoc]
  rw [← hu, ← hvu, Units.inv_mul]

/-- **A nontrivial full idempotent rules out left McCoy.**  Camillo–Nielsen, *McCoy rings and
zero-divisors*, J. Pure Appl. Algebra 212 (2008) 599–615, Theorem 10.1 (stated there for the
right-hand condition; this is the left-handed `P_156` sentence).  With `1 = ∑ sᵢ e tᵢ`, put
`vᵢ = (1-e) sᵢ e`, `M = ∑ vᵢ Xⁱ⁺¹`, `f = (1-e) - M`, `g = e + M`: then `f g = 0`, and `r g = 0`
forces `r e = 0`, `r vᵢ = 0`, hence `r = r e + ∑ r vᵢ (e tᵢ (1-e)) = 0`.  This is the body of
`T_569_core` with the simplicity of the ring replaced by fullness of `e`. -/
theorem not_P_156_left_of_full {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    {n : ℕ} (s t : Fin n → R) (hst : ∑ i, s i * e * t i = 1) : ¬ P_156.left R := by
  intro hMc
  have hee : e * e = e := he
  have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hz' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have hidem' : (1 - e) * (1 - e) = 1 - e := by
    rw [sub_mul, one_mul, hz, sub_zero]
  obtain ⟨v, hv⟩ : ∃ v : Fin n → R, v = fun i => (1 - e) * s i * e := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin n → R, u = fun i => e * t i * (1 - e) := ⟨_, rfl⟩
  have hvu : ∑ i, v i * u i = 1 - e := by
    have key : ∀ i, v i * u i = (1 - e) * (s i * e * t i) * (1 - e) := by
      intro i
      simp only [hv, hu]
      rw [show ((1 - e) * s i * e) * (e * t i * (1 - e))
            = (1 - e) * s i * (e * e) * t i * (1 - e) by simp [mul_assoc], hee]
      simp [mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_mul, ← Finset.mul_sum, hst,
      mul_one, hidem']
  have h1v : ∀ i, (1 - e) * v i = v i := by
    intro i; simp only [hv]; rw [← mul_assoc, ← mul_assoc, hidem']
  have hve : ∀ i, v i * e = v i := by
    intro i; simp only [hv]; rw [mul_assoc, hee]
  obtain ⟨M, hM⟩ : ∃ M : R[X], M = ∑ i, monomial (i.val + 1) (v i) := ⟨_, rfl⟩
  have hCM : ∀ c : R, C c * M = ∑ i, monomial (i.val + 1) (c * v i) := by
    intro c
    rw [hM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => C_mul_monomial
  have hMC : ∀ c : R, M * C c = ∑ i, monomial (i.val + 1) (v i * c) := by
    intro c
    rw [hM, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => monomial_mul_C
  have hMl : C (1 - e) * M = M := by
    rw [hCM, hM]; exact Finset.sum_congr rfl fun i _ => by rw [h1v]
  have hMr : M * C e = M := by
    rw [hMC, hM]; exact Finset.sum_congr rfl fun i _ => by rw [hve]
  have hMM : M * M = 0 := by
    calc M * M = (M * C e) * (C (1 - e) * M) := by rw [hMr, hMl]
      _ = M * (C (e * (1 - e)) * M) := by rw [C_mul]; simp [mul_assoc]
      _ = 0 := by rw [hz, C_0, zero_mul, mul_zero]
  have hfg : (C (1 - e) - M) * (C e + M) = 0 := by
    have hce : C (1 - e) * C e = 0 := by rw [← C_mul, hz', C_0]
    rw [sub_mul, mul_add, mul_add, hce, hMl, hMr, hMM, zero_add, add_zero, sub_self]
  have hMcoeff0 : M.coeff 0 = 0 := by
    rw [hM, finsetSum_coeff]
    simp [coeff_monomial]
  have hMcoeff : ∀ j : Fin n, M.coeff (j.val + 1) = v j := by
    intro j
    rw [hM, finsetSum_coeff]
    simp [coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  have hfne : C (1 - e) - M ≠ 0 := by
    intro hc
    have h0 : (C (1 - e) - M).coeff 0 = 0 := by rw [hc]; simp
    rw [coeff_sub, coeff_C_zero, hMcoeff0, sub_zero] at h0
    exact he1 (sub_eq_zero.mp h0).symm
  have hgne : C e + M ≠ 0 := by
    intro hc
    have h0 : (C e + M).coeff 0 = 0 := by rw [hc]; simp
    rw [coeff_add, coeff_C_zero, hMcoeff0, add_zero] at h0
    exact he0 h0
  obtain ⟨r, hr0, hrg⟩ := hMc _ _ hfne hgne hfg
  apply hr0
  have hre : r * e = 0 := by
    have h0 := congrArg (fun p : R[X] => p.coeff 0) hrg
    simpa [coeff_C_mul, hMcoeff0] using h0
  have hrv : ∀ j : Fin n, r * v j = 0 := by
    intro j
    have h0 := congrArg (fun p : R[X] => p.coeff (j.val + 1)) hrg
    simpa [coeff_C_mul, hMcoeff j, coeff_C] using h0
  calc r = r * (e + (1 - e)) := by rw [add_sub_cancel]; rw [mul_one]
    _ = r * e + r * ∑ i, v i * u i := by rw [mul_add, hvu]
    _ = ∑ i, r * v i * u i := by
        rw [hre, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = 0 := by simp [hrv]

/-- **Top simple ∧ left McCoy ⟹ strongly connected.**  A nontrivial idempotent `e` is not in
`J(R)`, so it is full (`exists_sum_mul_mul_eq_one_of_P_29`), which rules out left McCoy
(`not_P_156_left_of_full`). -/
theorem P_37_of_P_29_of_P_156_left (h29 : P_29 R) (h156 : P_156.left R) : P_37 R := by
  intro e he
  by_contra hne
  push Not at hne
  obtain ⟨he0, he1⟩ := hne
  have heJ : e ∉ Ring.jacobson R := fun hJ =>
    he0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he hJ)
  obtain ⟨n, s, t, hst⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 heJ
  exact not_P_156_left_of_full he he0 he1 s t hst h156

namespace TopSimpleSocle

open KaschSISocle

/-- Membership in the kernel of `ρ : R → End(_R S)ᵐᵒᵖ`: `r` right-annihilates the left socle. -/
theorem mem_ker_ρ {r : R} : r ∈ RingHom.ker (ρ (R := R)) ↔ ∀ s ∈ Ring.socle R, s * r = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h s hs
    have h1 : rmul r = 0 := by simpa [ρ] using congrArg MulOpposite.unop h
    simpa using congrArg Subtype.val (LinearMap.congr_fun h1 ⟨s, hs⟩)
  · intro h
    change op (rmul r) = 0
    rw [op_eq_zero_iff]
    ext s
    simp [h s s.property]

/-- **`r(S) ⊆ J(R)` in a top simple ring with nonzero left socle.**  For `k ∈ r(S) ∖ J(R)` write
`1 = ∑ sᵢ k tᵢ`; then `s = ∑ (s sᵢ) k tᵢ = 0` for every `s ∈ S` (`S` is two-sided). -/
theorem ker_ρ_le_jacobson (h29 : P_29 R) (hS : Ring.socle R ≠ ⊥) :
    RingHom.ker (ρ (R := R)) ≤ Ring.jacobson R := by
  intro k hk
  by_contra hkJ
  obtain ⟨n, s, t, hst⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 hkJ
  apply hS
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  calc x = ∑ i, (x * s i) * k * t i := by
        conv_lhs => rw [← mul_one x, ← hst, Finset.mul_sum]
        simp only [mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [mem_ker_ρ.mp hk _ (Ideal.mul_mem_right _ _ hx), zero_mul]

/-- An idempotent `e` with `S` simple has `ρ e ∈ {0, 1}`: either `S e = 0` or `S (1 - e) = 0`. -/
theorem mem_ker_or_one_sub_mem_ker [IsSimpleModule R (Ring.socle R)] {e : R}
    (he : IsIdempotentElem e) :
    e ∈ RingHom.ker (ρ (R := R)) ∨ 1 - e ∈ RingHom.ker (ρ (R := R)) := by
  classical
  let : DivisionRing (Module.End R (Ring.socle R)) := Module.End.instDivisionRing
  have hidem : IsIdempotentElem (ρ e) := he.map ρ
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem with h | h
  · exact Or.inl (RingHom.mem_ker.mpr h)
  · exact Or.inr (RingHom.mem_ker.mpr (by rw [map_sub, map_one, h, sub_self]))

/-- **Top simple ∧ simple left socle ⟹ strongly connected.** -/
theorem P_37_of_P_29_of_P_98_left (h29 : P_29 R) (h98 : P_98.left R) : P_37 R := by
  have : IsSimpleModule R (Ring.socle R) := h98
  have hS : Ring.socle R ≠ ⊥ := (isSimpleModule_iff_isAtom.mp h98).1
  have hK := ker_ρ_le_jacobson h29 hS
  intro e he
  rcases mem_ker_or_one_sub_mem_ker he with h | h
  · exact Or.inl (eq_zero_of_isIdempotentElem_of_mem_jacobson he (hK h))
  · exact Or.inr (sub_eq_zero.mp (eq_zero_of_isIdempotentElem_of_mem_jacobson he.one_sub (hK h))).symm

/-- **Top simple ∧ simple left socle ⟹ stably finite.**  `R ⧸ r(S)` embeds in the division ring
`End(_R S)ᵐᵒᵖ`, hence is stably finite, and `r(S) ⊆ J(R)` lies in every maximal left ideal
(`isStablyFiniteRing_of_forall_isMaximal`). -/
theorem P_42_of_P_29_of_P_98_left (h29 : P_29 R) (h98 : P_98.left R) : P_42 R := by
  have : IsSimpleModule R (Ring.socle R) := h98
  have hS : Ring.socle R ≠ ⊥ := (isSimpleModule_iff_isAtom.mp h98).1
  have hK := ker_ρ_le_jacobson h29 hS
  classical
  let : DivisionRing (Module.End R (Ring.socle R)) := Module.End.instDivisionRing
  have hsf : IsStablyFiniteRing (R ⧸ RingHom.ker (ρ (R := R))) :=
    IsStablyFiniteRing.of_injective (RingHom.kerLift (ρ (R := R))) (RingHom.kerLift_injective _)
  exact isStablyFiniteRing_of_forall_isMaximal fun M hM =>
    ⟨RingHom.ker ρ, inferInstance, hK.trans (Ring.jacobson_le_of_isMaximal M), hsf⟩

/-! ### Left Kasch with simple left socle -/

/-- **Left Kasch ∧ simple left socle: every proper two-sided ideal lies in `J(R)`.**  Let `x ∈ I`
and `M'` maximal.  `I ⊆ M` for a maximal `M`; the Kasch elements `a`, `a'` of `M`, `M'`
(`M a = 0 = M' a'`, `a, a' ≠ 0`) span minimal left ideals inside the simple socle, so
`R a = S = R a'` and `a' = c a`.  Then `x a' = (x c) a = 0` (`x c ∈ I ⊆ M`), and `x ∉ M'` would
give `1 = m + r x` and `a' = 0`. -/
theorem le_jacobson_of_kasch (h81 : P_81.left R) (h98 : P_98.left R) (I : Ideal R)
    [I.IsTwoSided] (hI : I ≠ ⊤) : I ≤ Ring.jacobson R := by
  have hat := isSimpleModule_iff_isAtom.mp h98
  -- the Kasch element of a maximal left ideal generates the socle
  have hgen : ∀ m : Ideal R, m.IsMaximal → ∃ a : R, a ≠ 0 ∧ (∀ x ∈ m, x * a = 0) ∧
      Ideal.span {a} = Ring.socle R := by
    intro m hm
    obtain ⟨a, ha0, hann⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hm
    have hmin := ContKasch.isMinElt_of_ann hm ha0 hann
    have hle : Ideal.span {a} ≤ Ring.socle R := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmin.mem_socle
    refine ⟨a, ha0, hann, (hat.le_iff.mp hle).resolve_left fun h => ha0 ?_⟩
    exact Ideal.span_singleton_eq_bot.mp h
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨a, -, hann, hspa⟩ := hgen M hM
  intro x hx
  rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
  intro M' hM'
  have hM'' : Ideal.IsMaximal (M' : Ideal R) := ⟨hM'⟩
  obtain ⟨a', ha'0, hann', hspa'⟩ := hgen M' hM''
  have ha'mem : a' ∈ Ideal.span {a} := hspa ▸ hspa' ▸ Ideal.mem_span_singleton_self a'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'mem
  have hxa' : x * a' = 0 := by
    rw [← hc, ← mul_assoc]
    exact hann _ (hIM (Ideal.mul_mem_right _ _ hx))
  by_contra hxM'
  have htop : M' ⊔ Ideal.span {x} = ⊤ :=
    hM''.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hxM' (h ▸ Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _)))
  have h1 : (1 : R) ∈ M' ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  apply ha'0
  calc a' = (y + r * x) * a' := by rw [hyz, one_mul]
    _ = 0 := by rw [add_mul, hann' y hy, mul_assoc, hxa', mul_zero, zero_add]

/-- **A ring whose proper two-sided ideals all lie in `J(R)` is top simple** (given `J(R) ≠ R`). -/
theorem P_29_of_forall_le_jacobson (hJ : Ring.jacobson R ≠ ⊤)
    (h : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊤ → I ≤ Ring.jacobson R) : P_29 R := by
  have : Nontrivial (R ⧸ Ring.jacobson R) := Ideal.Quotient.nontrivial_iff.mpr hJ
  change IsSimpleRing (R ⧸ Ring.jacobson R)
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => ?_⟩
  by_cases hItop : I = ⊤
  · exact Or.inr hItop
  left
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hne : I.comap π ≠ ⊤ := fun hc => hItop <| (Ideal.eq_top_iff_one _).mpr <| by
    have : (1 : R) ∈ I.comap π := hc ▸ Submodule.mem_top
    simpa using this
  have hle := h (I.comap π) inferInstance hne
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Submodule.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hy)

/-- **Left Kasch ∧ simple left socle ⟹ top simple.** -/
theorem P_29_of_P_81_left_of_P_98_left (h81 : P_81.left R) (h98 : P_98.left R) : P_29 R := by
  have hS : Ring.socle R ≠ ⊥ := (isSimpleModule_iff_isAtom.mp h98).1
  have : Nontrivial R := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact hS (Subsingleton.elim _ _)
  exact P_29_of_forall_le_jacobson (Ring.jacobson_lt_top R).ne
    fun I _ hI => le_jacobson_of_kasch h81 h98 I hI

end TopSimpleSocle

end DartLean
