module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Annihilators.ArmendarizAbelian
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
public import DartLean.Slop.RingProperties.P_19.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100893` — quasi-Frobenius ∧ Armendariz ⟹ serial, PIR and distributive on both sides

**Proof.**  This project's own argument; no source states it.  Let `R` be quasi-Frobenius (`P_19`) and Armendariz (`P_155`).

1. `R` is semiprimary (Faith), so `1 = ∑ eᵢ` for a complete family of orthogonal primitive
   idempotents.  Armendariz rings are abelian (`P155.commute_of_P_155`), so every `eᵢ` is central
   and `Reᵢ = eᵢR`.
2. *Key step.*  Let `a, b ∈ Re` (`e` one of the `eᵢ`).  Then `a ∈ Rb` or `b ∈ Ra`.  Otherwise the
   double-annihilator property of a QF ring (`l(r(L)) = L`, `P_91_left_of_P_19`) gives `c₀, d₀` with
   `b c₀ = 0 ≠ a c₀` and `a d₀ = 0 ≠ b d₀`.  The right ideals `a c₀ R` and `b d₀ R` are nonzero and
   lie in `eR`, which is an indecomposable injective right module (`R` is right self-injective,
   `P_19.symmetric`), hence uniform.  So they share some `s ≠ 0`: `s = a c₀ r = b d₀ r'`.  Then
   `(a + b t)(-d₀ r' + c₀ r t) = 0` while `a · c₀ r = s ≠ 0`, contradicting Armendariz
   (`P155.not_P_155_of_linearWitness`).
3. Hence the left ideals contained in each `Reᵢ` form a chain, and every left ideal `I` is
   `∑ᵢ (I ∩ Reᵢ)` because the `eᵢ` are central.  This gives:
   * left serial: `R = ⊕ Reᵢ` with uniserial summands;
   * left distributive: the left ideal lattice is a product of chains;
   * left PIR: each `I ∩ Reᵢ` is finitely generated (`R` is left Noetherian) inside a chain, hence
     principal, `= R aᵢ`, and then `I = R (∑ aᵢ)` since `aᵢ = eᵢ ∑ aₖ`.
4. The right-hand statements are the left-hand ones for `Rᵐᵒᵖ`, which is again QF and Armendariz.

No locality, product decomposition, or simple-socle argument is needed: uniformity of `eR` is
enough.
-/

namespace QFArmendariz

variable {R : Type u} [Ring R]

/-- Primitivity of an idempotent passes to the opposite ring. -/
theorem isPrimitiveIdempotent_op {e : R} (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) where
  isIdempotentElem := by
    change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
    rw [← MulOpposite.op_mul, he.isIdempotentElem.eq]
  ne_zero := by simpa using he.ne_zero
  eq_zero_or_eq_zero_of_add {e₁ e₂} h₁ h₂ h₁₂ h₂₁ hsum := by
    have k₁ : IsIdempotentElem e₁.unop := by
      change e₁.unop * e₁.unop = e₁.unop
      rw [← MulOpposite.unop_mul, h₁.eq]
    have k₂ : IsIdempotentElem e₂.unop := by
      change e₂.unop * e₂.unop = e₂.unop
      rw [← MulOpposite.unop_mul, h₂.eq]
    have k₁₂ : e₁.unop * e₂.unop = 0 := by rw [← MulOpposite.unop_mul, h₂₁, MulOpposite.unop_zero]
    have k₂₁ : e₂.unop * e₁.unop = 0 := by rw [← MulOpposite.unop_mul, h₁₂, MulOpposite.unop_zero]
    have ks : e₁.unop + e₂.unop = e := by rw [← MulOpposite.unop_add, hsum, MulOpposite.unop_op]
    rcases he.eq_zero_or_eq_zero_of_add k₁ k₂ k₁₂ k₂₁ ks with h | h
    · left; simpa using congrArg MulOpposite.op h
    · right; simpa using congrArg MulOpposite.op h

/-- **Key step.**  In a QF Armendariz ring, two elements of `Re`, for `e` a central primitive
idempotent, generate comparable principal left ideals. -/
theorem mem_or_mem (hqf : P_19 R) (harm : P_155 R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) (hc : ∀ r, e * r = r * e)
    {a b : R} (ha : a * e = a) (hb : b * e = b) :
    a ∈ Ideal.span {b} ∨ b ∈ Ideal.span {a} := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hab, hba⟩ := hcon
  have hdual := P_91_left_of_P_19 hqf
  -- `b ∉ Ra` gives `d₀` with `a d₀ = 0 ≠ b d₀`.
  have hd : ∃ d₀ : R, a * d₀ = 0 ∧ b * d₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hba
    have : b ∈ {x : R | ∀ y : R, (∀ z ∈ Ideal.span {a}, z * y = 0) → x * y = 0} := by
      intro y hy
      exact hn y (hy a (Ideal.mem_span_singleton_self a))
    rw [hdual (Ideal.span {a})] at this
    exact this
  have hc' : ∃ c₀ : R, b * c₀ = 0 ∧ a * c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hab
    have : a ∈ {x : R | ∀ y : R, (∀ z ∈ Ideal.span {b}, z * y = 0) → x * y = 0} := by
      intro y hy
      exact hn y (hy b (Ideal.mem_span_singleton_self b))
    rw [hdual (Ideal.span {b})] at this
    exact this
  obtain ⟨d₀, had, hbd⟩ := hd
  obtain ⟨c₀, hbc, hac⟩ := hc'
  -- Uniformity of `eR` as a right module, i.e. of `Rᵐᵒᵖ (op e)`.
  have hinj : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := (P_19.symmetric hqf).2
  have he' := isPrimitiveIdempotent_op he
  have hUinj : Module.Injective Rᵐᵒᵖ ↥(Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) :=
    injective_of_isCompl hinj (DartLean.isCompl_span_singleton_idempotent he'.isIdempotentElem)
  have huni : IsUniformModule Rᵐᵒᵖ ↥(Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) :=
    isUniformModule_of_isIndecomposableModule hUinj he'.isIndecomposableModule
  have hmemU : ∀ x : R, e * x = x →
      MulOpposite.op x ∈ (Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) := by
    intro x hx
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he'.isIdempotentElem, ← MulOpposite.op_mul, hx]
  have hea : e * a = a := by rw [hc, ha]
  have heb : e * b = b := by rw [hc, hb]
  set X : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op (a * c₀)} with hX
  set Y : Ideal Rᵐᵒᵖ := Ideal.span {MulOpposite.op (b * d₀)} with hY
  have hXU : X ≤ Ideal.span {MulOpposite.op e} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (hmemU _ (by rw [← mul_assoc, hea]))
  have hYU : Y ≤ Ideal.span {MulOpposite.op e} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (hmemU _ (by rw [← mul_assoc, heb]))
  have hX0 : X ≠ ⊥ := by
    rw [hX, Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
    exact hac
  have hY0 : Y ≠ ⊥ := by
    rw [hY, Ne, Ideal.span_singleton_eq_bot, MulOpposite.op_eq_zero_iff]
    exact hbd
  have hess := isEssentialIn_of_isUniformModule huni hXU hX0
  have hXY := hess.2 Y hYU hY0
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXY
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hz).1
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hz).2
  have hzr : z.unop = a * c₀ * r.unop := by
    rw [← hr, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
  have hzr' : z.unop = b * d₀ * r'.unop := by
    rw [← hr', smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
  refine P155.not_P_155_of_linearWitness a b (-(d₀ * r'.unop)) (c₀ * r.unop) ?_ ?_ ?_ ?_ harm
  · rw [mul_neg, ← mul_assoc, had, zero_mul, neg_zero]
  · rw [mul_neg, ← mul_assoc, ← mul_assoc, ← hzr, ← hzr', add_neg_cancel]
  · rw [← mul_assoc, hbc, zero_mul]
  · rw [← mul_assoc, ← hzr]
    intro h
    exact hz0 (MulOpposite.unop_injective (by rw [h, MulOpposite.unop_zero]))

/-- The left ideals inside `Re` form a chain. -/
theorem le_or_le (hqf : P_19 R) (harm : P_155 R) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) (hc : ∀ r, e * r = r * e)
    {J K : Ideal R} (hJ : J ≤ Ideal.span {e}) (hK : K ≤ Ideal.span {e}) : J ≤ K ∨ K ≤ J := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨a, haJ, haK⟩ := Set.not_subset.mp h1
  obtain ⟨b, hbK, hbJ⟩ := Set.not_subset.mp h2
  have ha := (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp (hJ haJ)
  have hb := (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp (hK hbK)
  rcases mem_or_mem hqf harm he hc ha hb with h | h
  · exact haK ((Ideal.span_singleton_le_iff_mem K).mpr hbK h)
  · exact hbJ ((Ideal.span_singleton_le_iff_mem J).mpr haJ h)

/-- A finitely generated left ideal inside a chain of left ideals is principal. -/
theorem exists_eq_span_of_fg {L : Ideal R} (hL : ∀ J K : Ideal R, J ≤ L → K ≤ L → J ≤ K ∨ K ≤ J)
    {I : Ideal R} (hI : I.FG) (hIL : I ≤ L) : ∃ a : R, I = Ideal.span {a} := by
  revert hIL
  induction I, hI using Submodule.fg_induction with
  | singleton x => exact fun _ => ⟨x, rfl⟩
  | sup M₁ M₂ _ _ h₁ h₂ =>
    intro hle
    obtain ⟨a₁, rfl⟩ := h₁ (le_trans le_sup_left hle)
    obtain ⟨a₂, rfl⟩ := h₂ (le_trans le_sup_right hle)
    rcases hL _ _ (le_trans le_sup_left hle) (le_trans le_sup_right hle) with h | h
    · exact ⟨a₂, sup_eq_right.mpr h⟩
    · exact ⟨a₁, sup_eq_left.mpr h⟩

/-- **Left half of T_100893.**  A QF Armendariz ring is left serial, a left principal ideal ring, and
left distributive. -/
theorem left (hqf : P_19 R) (harm : P_155 R) :
    P_77.left R ∧ P_66.left R ∧ P_104.left R := by
  classical
  have hnoeth : IsNoetherianRing R := hqf.1
  have hinj : Module.Injective R R := hqf.2
  have : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth hinj
  obtain ⟨n, e, hcomp, hmaxi⟩ := exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  have hprim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i) := fun i =>
    isPrimitiveIdempotent_of_isMaximal_topKernel (hcomp.idem i) (hmaxi i)
  have hcen : ∀ i r, e i * r = r * e i := fun i r => P155.commute_of_P_155 harm (hcomp.idem i) r
  have hchain : ∀ i (J K : Ideal R), J ≤ Ideal.span {e i} → K ≤ Ideal.span {e i} →
      J ≤ K ∨ K ≤ J := fun i J K hJ hK => le_or_le hqf harm (hprim i) (hcen i) hJ hK
  have hmemS : ∀ i (x : R), x * e i ∈ (Ideal.span {e i} : Ideal R) := fun i x =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self (hcomp.idem i)).mpr
      (by rw [mul_assoc, (hcomp.idem i).eq])
  have hmemI : ∀ (I : Ideal R) i {x : R}, x ∈ I → x * e i ∈ I := fun I i x hx => by
    rw [← hcen]; exact I.mul_mem_left _ hx
  have hsum : ∀ x : R, x = ∑ i, x * e i := fun x => by
    rw [← Finset.mul_sum, hcomp.complete, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · -- left serial
    refine ⟨ULift.{u} (Fin n), fun i => Ideal.span {e i.down}, ?_, ?_, ?_⟩
    · have h := (hcomp.isInternal_span_singleton).submodule_iSupIndep
      exact h.comp ULift.down_injective
    · refine (Ideal.eq_top_iff_one _).mpr ?_
      rw [← hcomp.complete]
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.mem_iSup_of_mem (ULift.up i) (Ideal.mem_span_singleton_self _)
    · intro i J K hJ hK
      exact hchain i.down J K hJ hK
  · -- left principal ideal ring
    refine ⟨fun I => ?_⟩
    have hex : ∀ i, ∃ a : R, I ⊓ Ideal.span {e i} = Ideal.span {a} := fun i =>
      exists_eq_span_of_fg (hchain i) (IsNoetherian.noetherian _) inf_le_right
    choose a ha using hex
    have haI : ∀ i, a i ∈ I ⊓ Ideal.span {e i} := fun i => by
      rw [ha i]; exact Ideal.mem_span_singleton_self _
    have hae : ∀ i, a i * e i = a i := fun i =>
      (TauCeti.mem_span_singleton_iff_mul_eq_self (hcomp.idem i)).mp
        (Submodule.mem_inf.mp (haI i)).2
    refine ⟨∑ i, a i, ?_⟩
    apply le_antisymm
    · intro x hx
      rw [hsum x]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hxi : x * e i ∈ I ⊓ Ideal.span {e i} := Submodule.mem_inf.mpr ⟨hmemI I i hx, hmemS i x⟩
      rw [ha i] at hxi
      have hai : a i = e i * ∑ k, a k := by
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [hcen, hae]
        · intro k _ hki
          rw [hcen, ← hae k, mul_assoc, hcomp.ortho hki, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have : a i ∈ Ideal.span {∑ k, a k} := by
        rw [hai]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      exact (Ideal.span_singleton_le_iff_mem _).mpr this hxi
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Submodule.sum_mem _ fun i _ => (Submodule.mem_inf.mp (haI i)).1)
  · -- left distributive
    intro I J K
    apply le_antisymm
    · intro x hx
      obtain ⟨hxI, hxJK⟩ := Submodule.mem_inf.mp hx
      rw [hsum x]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hxJK
      have hjS : j * e i ∈ J ⊓ Ideal.span {e i} :=
        Submodule.mem_inf.mpr ⟨hmemI J i hj, hmemS i j⟩
      have hkS : k * e i ∈ K ⊓ Ideal.span {e i} :=
        Submodule.mem_inf.mpr ⟨hmemI K i hk, hmemS i k⟩
      have hxIi : (j + k) * e i ∈ I := hmemI I i hxI
      rw [add_mul] at hxIi ⊢
      rcases hchain i _ _ inf_le_right inf_le_right with h | h
      · refine Submodule.mem_sup_right (Submodule.mem_inf.mpr ⟨hxIi, ?_⟩)
        exact K.add_mem (Submodule.mem_inf.mp (h hjS)).1 (Submodule.mem_inf.mp hkS).1
      · refine Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨hxIi, ?_⟩)
        exact J.add_mem (Submodule.mem_inf.mp hjS).1 (Submodule.mem_inf.mp (h hkS)).1
    · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

end QFArmendariz

variable {R : Type u} [Ring R]

/-- **T_100893** (matching `T_100893/LOG.yaml`): *quasi-Frobenius ∧ Armendariz ⟹ left and right
serial, left and right principal ideal ring, left and right distributive.* -/
@[dart_ring_theorem]
theorem T_100893 : P_19 R ∧ P_155 R →
    P_77.left R ∧ P_77.right R ∧ P_66.left R ∧ P_66.right R ∧ P_104.left R ∧ P_104.right R := by
  rintro ⟨hqf, harm⟩
  obtain ⟨l77, l66, l104⟩ := QFArmendariz.left hqf harm
  obtain ⟨r77, r66, r104⟩ := QFArmendariz.left (P_19.symmetric hqf) (P_155.symmetric harm)
  exact ⟨l77, r77, l66, r66, l104, r104⟩

end DartLean
