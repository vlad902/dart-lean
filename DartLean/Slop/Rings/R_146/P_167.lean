module

public import DartLean.Slop.Rings.R_146.Def
public import DartLean.Slop.Rings.R_146.Pair
public import DartLean.Slop.Rings.R_146.Maximal

@[expose] public section

/-!
# `RING_000146` is a torch ring (`PROP_000167`)

A. Facchini, *On the structure of torch rings*, Rocky Mountain J. Math. **13** (1983), no. 3,
423–428, §1 (the Lemma, p. 424–425, and the example, p. 425–426).  With `S = V₁ ∩ V₂`,
`R = T ⧸ I` is an extension `0 → F ⧸ M₁ → R → S → 0`, and the five torch conditions are:

1. **not local** — `S` is not (`R_146.Pair.not_isLocalRing`);
2. **`P = ker(R → S)`** is the unique minimal prime, nonzero, and its ideals form a chain
   (`R_146.Torch.le_total_of_le_P`, from the `v₁`-adic density of `S` in `V₁`,
   `R_146.Pair.exists_approx`); `R ⧸ P ≅ S` is an `h`-local domain (`R_146.Pair.isHLocal`);
3. **Bézout** — `S` is Bézout (`R_146.Pair.isBezout`) and `P` is divisible (`R_146.Torch.isBezout`);
4. **localizations** — at the maximal ideal over `M₂ ∩ S` the localization is `V₂` (the
   nilradical dies: `R_146.Pair.exists_kill`), and at the one over `M₁ ∩ S` it is
   `T_{V₁} = {(x, y) : x ∈ V₁} ⧸ {(0, y) : y ∈ M₁}`, a maximal valuation ring
   (`R_146.Torch.isMaximalValuationRing_TV`).

`p`-th roots (`F` is algebraically closed) are what lets the Frobenius-twisted action of `S` on
`F ⧸ M₁` be replaced by the plain one; Facchini uses the same fact (p. 426).
-/

namespace DartLean

namespace R_146

open R_146 R_146.Torch R_146.Pair

variable (prm : R_146.Param)

theorem hroot : ∀ x : F₂tbar, ∃ r : F₂tbar, r ^ 2 = x :=
  fun x => IsAlgClosed.exists_pow_nat_eq x two_pos

/-- The underlying ring. -/
abbrev TR : Type :=
  TorchRing (p := 2) (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm)

theorem sumTop : SumTop prm.V₁ prm.V₂ := prm.add_eq

/-- Cyclic comparability, one direction. -/
theorem cyc_aux {y y' : F₂tbar} (hy : y ≠ 0) (hr : prm.V₁.valuation (y' / y) ≤ 1) :
    ∃ s ∈ R_146.S prm, s ^ 2 * y - y' ∈ R_146.M prm := by
  have hy' : y' = y' / y * y := (div_mul_cancel₀ _ hy).symm
  by_cases hyv : prm.V₁.valuation y < 1
  · refine ⟨0, (R_146.S prm).zero_mem, ?_⟩
    rw [R_146.mem_M, zero_pow two_ne_zero, zero_mul, zero_sub, Valuation.map_neg, hy', map_mul]
    calc prm.V₁.valuation (y' / y) * prm.V₁.valuation y ≤ 1 * prm.V₁.valuation y :=
          mul_le_mul_left hr _
      _ < 1 := by rwa [one_mul]
  push Not at hyv
  obtain ⟨m, hm0, hm⟩ := exists_lt_one prm.ne_top₁
  have hyv0 : prm.V₁.valuation y ≠ 0 := by rwa [Valuation.ne_zero_iff]
  have hδ : prm.V₁.valuation (m / y) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hm.le.trans hyv) zero_le
  obtain ⟨c, hcV, hcW, hc⟩ := exists_approx prm.ne_top₁ prm.ne_top₂ (sumTop prm) hr
    (div_ne_zero hm0 hy) hδ
  have hcS : c ∈ R_146.S prm :=
    ⟨(prm.V₁.valuation_le_one_iff c).1 hcV, (prm.V₂.valuation_le_one_iff c).1 hcW.le⟩
  obtain ⟨t, ht⟩ := exists_pow_eq (V := prm.V₁) (W := prm.V₂) two_ne_zero hroot ⟨c, hcS⟩
  refine ⟨t, t.property, ?_⟩
  have htc : (t : F₂tbar) ^ 2 = c := congrArg Subtype.val ht
  rw [R_146.mem_M, htc]
  have : c * y - y' = -((y' / y - c) * y) := by rw [sub_mul, div_mul_cancel₀ _ hy]; ring
  rw [this, Valuation.map_neg, map_mul]
  calc prm.V₁.valuation (y' / y - c) * prm.V₁.valuation y
      ≤ prm.V₁.valuation (m / y) * prm.V₁.valuation y := mul_le_mul_left hc _
    _ = prm.V₁.valuation m := by rw [map_div₀, div_mul_cancel₀ _ hyv0]
    _ < 1 := hm

theorem cycComparable : CycComparable (p := 2) (R_146.S prm) (R_146.M prm) := by
  intro y y'
  rcases eq_or_ne y 0 with rfl | hy
  · right
    refine ⟨0, (R_146.S prm).zero_mem, ?_⟩
    rw [zero_pow two_ne_zero, zero_mul, sub_zero]; exact zero_mem _
  by_cases hr : prm.V₁.valuation (y' / y) ≤ 1
  · exact Or.inl (cyc_aux prm hy hr)
  · push Not at hr
    have hy' : y' ≠ 0 := by rintro rfl; simp at hr
    refine Or.inr (cyc_aux prm hy' ?_)
    rw [← inv_div, map_inv₀]
    exact (inv_lt_one_of_one_lt₀ hr).le

instance : IsBezout (R_146.S prm) := isBezout prm.ne_top₁ prm.ne_top₂ (sumTop prm)

/-! ### The localizations -/

section Localization

/-- The maximal ideal of `R` over `M₂ ∩ S`. -/
noncomputable abbrev QW : Ideal (TR prm) :=
  (mW prm.V₁ prm.V₂).comap (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2))

/-- The maximal ideal of `R` over `M₁ ∩ S`. -/
noncomputable abbrev QV : Ideal (TR prm) :=
  (mV prm.V₁ prm.V₂).comap (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2))

theorem isMaximal_eq_QV_or_QW (Q : Ideal (TR prm)) (hQ : Q.IsMaximal) : Q = QV prm ∨ Q = QW prm := by
  set π := piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)
  have hker : Ideal.comap π ⊥ ≤ Q := P_le_of_isPrime Q hQ.isPrime
  have hcm : (Q.map π).comap π = Q := by
    rw [Ideal.comap_map_of_surjective _ piS_surjective]; exact sup_eq_left.2 hker
  have hne : Q.map π ≠ ⊤ := by
    intro htop; rw [htop, Ideal.comap_top] at hcm; exact hQ.ne_top hcm.symm
  rcases le_mV_or_le_mW prm.ne_top₁ prm.ne_top₂ (sumTop prm) _ hne with h | h
  · left
    refine hQ.eq_of_le (fun h1 => ?_) (hcm ▸ Ideal.comap_mono h)
    have h1' : π 1 ∈ mV prm.V₁ prm.V₂ := (Ideal.eq_top_iff_one _).1 h1
    rw [map_one] at h1'
    exact mOf_ne_top ((Ideal.eq_top_iff_one _).2 h1')
  · right
    refine hQ.eq_of_le (fun h1 => ?_) (hcm ▸ Ideal.comap_mono h)
    have h1' : π 1 ∈ mW prm.V₁ prm.V₂ := (Ideal.eq_top_iff_one _).1 h1
    rw [map_one] at h1'
    exact mOf_ne_top ((Ideal.eq_top_iff_one _).2 h1')

instance QV_isPrime : (QV prm).IsPrime :=
  Ideal.comap_isPrime (R := TR prm) (S := R_146.S prm)
    (mV prm.V₁ prm.V₂) (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2))
    (H := (mV_isMaximal prm.ne_top₁ prm.ne_top₂ (sumTop prm)).isPrime)

instance QW_isPrime : (QW prm).IsPrime :=
  Ideal.comap_isPrime (R := TR prm) (S := R_146.S prm)
    (mW prm.V₁ prm.V₂) (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2))
    (H := (mW_isMaximal prm.ne_top₁ prm.ne_top₂ (sumTop prm)).isPrime)

/-- `R → V₂` (through `S`). -/
noncomputable def toV₂ : TR prm →+* prm.V₂.toSubring :=
  (Subring.inclusion (inf_le_right : R_146.S prm ≤ prm.V₂.toSubring)).comp
    (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2))

theorem coe_toV₂ (x : TR prm) :
    (toV₂ prm x : F₂tbar) = (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) x : F₂tbar) :=
  rfl

/-- **The localization at `QW` is `V₂`.** -/
theorem isLocalization_QW :
    letI := (toV₂ prm).toAlgebra
    IsLocalization (QW prm).primeCompl prm.V₂.toSubring := by
  let := (toV₂ prm).toAlgebra
  set π := piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)
  have hV := prm.ne_top₁
  have hW := prm.ne_top₂
  have h := sumTop prm
  -- membership in the complement of `QW`
  have hcompl : ∀ x : TR prm, x ∈ (QW prm).primeCompl ↔ prm.V₂.valuation (π x : F₂tbar) = 1 := by
    intro x
    change ¬ (prm.V₂.valuation (π x : F₂tbar) < 1) ↔ _
    rw [not_lt]
    exact ⟨fun h1 => le_antisymm ((prm.V₂.valuation_le_one_iff _).2 (π x).property.2) h1,
      fun h1 => h1.ge⟩
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · exact isUnit_of_valuation_eq_one ((hcompl y).1 y.property)
  · have hz : prm.V₂.valuation (z : F₂tbar) ≤ 1 := (prm.V₂.valuation_le_one_iff _).2 z.property
    obtain ⟨s, hsW, hsV, hszV⟩ := exists_denom hW hV h.symm hz
    have hsS : s ∈ R_146.S prm :=
      ⟨(prm.V₁.valuation_le_one_iff _).1 hsV, (prm.V₂.valuation_le_one_iff _).1 hsW.le⟩
    have hszS : s * z ∈ R_146.S prm :=
      ⟨(prm.V₁.valuation_le_one_iff _).1 hszV, (prm.V₂.valuation_le_one_iff _).1
        (by rw [map_mul, hsW, one_mul]; exact hz)⟩
    have hmem : tau _ _ (R_146.smul_mem prm) ⟨s, hsS⟩ ∈ (QW prm).primeCompl := by
      rw [hcompl, piS_tau]; exact hsW
    refine ⟨⟨tau _ _ (R_146.smul_mem prm) ⟨s * z, hszS⟩, ⟨_, hmem⟩⟩, Subtype.ext ?_⟩
    change (z : F₂tbar) * (toV₂ prm (tau _ _ _ ⟨s, hsS⟩) : F₂tbar) =
      (toV₂ prm (tau _ _ _ ⟨s * z, hszS⟩) : F₂tbar)
    rw [coe_toV₂, coe_toV₂, piS_tau, piS_tau, mul_comm]
  · have hπ : π (x - y) = 0 := by
      apply Subtype.ext
      have := congrArg Subtype.val hxy
      change (π x : F₂tbar) = π y at this
      rw [map_sub]; push_cast; rw [this, sub_self]
    obtain ⟨y₀, hy₀⟩ := exists_nu_of_piS_eq_zero hπ
    obtain ⟨t, htV, htW, hty⟩ := exists_kill hV hW h y₀
    have htS : t ∈ R_146.S prm :=
      ⟨(prm.V₁.valuation_le_one_iff _).1 htV, (prm.V₂.valuation_le_one_iff _).1 htW.le⟩
    obtain ⟨t', ht'⟩ := exists_pow_eq (V := prm.V₁) (W := prm.V₂) two_ne_zero hroot ⟨t, htS⟩
    have ht'c : (t' : F₂tbar) ^ 2 = t := congrArg Subtype.val ht'
    have hmem : tau _ _ (R_146.smul_mem prm) ⟨(t' : F₂tbar), t'.property⟩ ∈ (QW prm).primeCompl := by
      rw [hcompl, piS_tau]
      refine le_antisymm (val_le_one_right _ _ _) ?_
      by_contra hlt
      push Not at hlt
      have : prm.V₂.valuation (t : F₂tbar) < 1 := by
        rw [← ht'c, map_pow]
        exact pow_lt_one₀ zero_le hlt two_ne_zero
      rw [htW] at this; exact lt_irrefl _ this
    refine ⟨⟨_, hmem⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, hy₀]
    change tau _ _ (R_146.smul_mem prm) ⟨(t' : F₂tbar), t'.property⟩ * nu _ _ _ y₀ = 0
    rw [tau_mul_nu, ht'c, nu_eq_zero_iff, R_146.mem_M]
    exact hty

/-- `R → T_{V₁}`: the inclusion `{(x, y) : x ∈ S} ⊆ {(x, y) : x ∈ V₁}`, modulo `I`. -/
noncomputable def toTV : TR prm →+* TV (p := 2) prm.V₁ :=
  Ideal.quotientMap _
    (Subring.inclusion (show T (p := 2) (R_146.S prm) ≤ T (p := 2) prm.V₁.toSubring from
      fun _ hw => (inf_le_left : R_146.S prm ≤ prm.V₁.toSubring) hw))
    (fun _ hw => hw)

theorem toTV_mk (w : T (p := 2) (R_146.S prm)) :
    toTV prm (Ideal.Quotient.mk _ w) =
      Ideal.Quotient.mk _ ⟨(w : TruncatedWittVector 2 2 F₂tbar),
        (inf_le_left : R_146.S prm ≤ prm.V₁.toSubring) w.property⟩ := rfl

theorem coe_piS_toTV (x : TR prm) :
    (piS _ _ _ (toTV prm x) : F₂tbar) =
      (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) x : F₂tbar) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem toTV_injective : Function.Injective (toTV prm) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [toTV_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact hx

/-- **The localization at `QV` is `T_{V₁}`.** -/
theorem isLocalization_QV :
    letI := (toTV prm).toAlgebra
    IsLocalization (QV prm).primeCompl (TV (p := 2) prm.V₁) := by
  let := (toTV prm).toAlgebra
  set π := piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)
  have hV := prm.ne_top₁
  have hW := prm.ne_top₂
  have h := sumTop prm
  have hcompl : ∀ x : TR prm, x ∈ (QV prm).primeCompl ↔ prm.V₁.valuation (π x : F₂tbar) = 1 := by
    intro x
    change ¬ (prm.V₁.valuation (π x : F₂tbar) < 1) ↔ _
    rw [not_lt]
    exact ⟨fun h1 => le_antisymm ((prm.V₁.valuation_le_one_iff _).2 (π x).property.1) h1,
      fun h1 => h1.ge⟩
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · refine isUnit_of_isUnit_piS (isUnit_of_valuation_eq_one ?_)
    change prm.V₁.valuation (piS _ _ _ (toTV prm y) : F₂tbar) = 1
    rw [coe_piS_toTV]; exact (hcompl y).1 y.property
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    set x₀ := (w : TruncatedWittVector 2 2 F₂tbar).coeff 0 with hx₀
    have hx₀V : prm.V₁.valuation x₀ ≤ 1 := (prm.V₁.valuation_le_one_iff _).2 w.property
    obtain ⟨s, hsV, hsW, hsx⟩ := exists_denom hV hW h hx₀V
    have hsS : s ∈ R_146.S prm :=
      ⟨(prm.V₁.valuation_le_one_iff _).1 hsV.le, (prm.V₂.valuation_le_one_iff _).1 hsW⟩
    have hmem : tau _ _ (R_146.smul_mem prm) ⟨s, hsS⟩ ∈ (QV prm).primeCompl := by
      rw [hcompl, piS_tau]; exact hsV
    have hwS : (w : TruncatedWittVector 2 2 F₂tbar) * tw s ∈ T (p := 2) (R_146.S prm) := by
      rw [mem_T, coeff_zero_mul, tw_coeff_zero, ← hx₀]
      refine ⟨(prm.V₁.valuation_le_one_iff _).1 ?_, (prm.V₂.valuation_le_one_iff _).1 ?_⟩
      · rw [map_mul, hsV, mul_one]; exact hx₀V
      · rw [mul_comm]; exact hsx
    refine ⟨⟨Ideal.Quotient.mk _ ⟨_, hwS⟩, ⟨_, hmem⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ w * toTV prm (tau _ _ _ ⟨s, hsS⟩) =
      toTV prm (Ideal.Quotient.mk _ ⟨_, hwS⟩)
    rw [tau, toTV_mk, toTV_mk, ← map_mul]
    rfl
  · exact ⟨1, by rw [toTV_injective prm hxy]⟩

end Localization

/-- **`RING_000146` is a torch ring**, for every admissible pair `(V₁, V₂)`. -/
theorem isTorch : Torch.IsTorch (TR prm) := by
  have hV := prm.ne_top₁
  have hW := prm.ne_top₂
  have h := sumTop prm
  have hroot2 := hroot
  set π := piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)
  refine ⟨?_, ⟨P (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2), P_isPrime,
    P_le_of_isPrime, P_ne_bot (y := 1) ?_, le_total_of_le_P (cycComparable prm), ?_⟩,
    isBezout (cycComparable prm), fun Q hQ => ?_⟩
  · intro hloc
    exact not_isLocalRing hV hW h (IsLocalRing.of_surjective' π piS_surjective)
  · rw [R_146.mem_M, map_one]; exact lt_irrefl 1
  · exact DartLean.Torch.IsHLocalDomain.of_ringEquiv' quotPEquiv.symm
      ⟨inferInstance, R_146.Pair.isHLocal hV hW h⟩
  · rcases isMaximal_eq_QV_or_QW prm Q hQ with rfl | rfl
    · let := (toTV prm).toAlgebra
      have := isLocalization_QV prm
      exact DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv'
        (IsLocalization.algEquiv (QV prm).primeCompl (Localization.AtPrime (QV prm))
          (TV (p := 2) prm.V₁)).symm.toRingEquiv
        (isAlmostMaximalValuationRing_TV hroot prm.maximal₁)
    · let := (toV₂ prm).toAlgebra
      have := isLocalization_QW prm
      exact DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv'
        (IsLocalization.algEquiv (QW prm).primeCompl (Localization.AtPrime (QW prm))
          prm.V₂.toSubring).symm.toRingEquiv
        (DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv' (subringEquiv prm.V₂)
          (Torch.IsMaximalValuationRing.isAlmostMaximal prm.maximal₂))

end R_146

/-- **`PROP_000167` ("torch") holds for `RING_000146`**, Facchini's torch ring of characteristic
`4` — A. Facchini, *On the structure of torch rings*, Rocky Mountain J. Math. **13** (1983),
no. 3, 423–428, §1, p. 425–426.  See `R_146.isTorch` for the five conditions. -/
@[dart_ring_property]
theorem P_167_R_146 (prm : R_146.Param) : P_167 (R_146 prm) :=
  ⟨CommMagma.to_isCommutative, R_146.isTorch prm⟩

end DartLean
