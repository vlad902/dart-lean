module

public import DartLean.Slop.QuasiFrobenius.FinitePInjQF
public import DartLean.Slop.Injectivity.SemiperfectMininjective
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.RingProperties.P_179.Meta
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

universe u

/-! # `T_101895` — finite ∧ right mininjective ⟹ quasi-Frobenius

**Proof** (stated left-handedly, `P_179.left`; the DaRT row, with right mininjectivity, is the
statement for `Rᵐᵒᵖ`).  Let `R` be finite and left mininjective.

1. *Reduction to a basic ring.*  `R` has a full idempotent `e` such that every commutator of
   `B = eRe` lies in `J(B)` (`FinitePInjQF.exists_basic_idempotent`).  Left mininjectivity passes
   to the full corner `B` (`MP_8_P_179`), and left self-injectivity comes back along the Morita
   equivalence (`MP_1_P_80`).  In `B` every maximal left ideal is two-sided
   (`FinitePInjQF.quasiDuo_left_of_comm`), and so is every maximal right ideal.
2. *Right Kasch.*  `B` is finite, hence semiperfect with essential left socle, so every maximal
   right ideal is `r(k)` for a minimal left ideal `Bk` (`MinInjKasch.exists_isAtom_rightAnn_eq`).
   For a maximal left ideal `I` (two-sided, hence also a maximal right ideal) pick such a `k_I`
   with `r(k_I) = I`, and put `τ(I) = l(k_I)`, again a maximal left ideal.
3. *`τ` is injective*: if `l(k_I) = l(k_I')` then mininjectivity gives `k_I' = k_I c`, so
   `I ⊆ r(k_I')= I'`, and `I = I'`.  The set of maximal left ideals is finite, so `τ` is a
   bijection.
4. *Counting.*  `|B/τ(I)| = |B k_I| ≤ |k_I B| = |B/I|`: `B k_I ⊆ r(l(k_I)) = k_I B` since
   `l(k_I)` is two-sided (mininjectivity again).  Summing over the bijection `τ` forces equality
   everywhere.  So for every maximal left ideal `I = τ(I')`,
   `|r(I)| = |k_{I'} B| = |B/I'| = |B/I|` (mininjectivity: `r(l(k)) = kB`).
5. *Baer by counting* (`FinitePInjQF.baer`): `|r(𝔪)| ≤ |B/𝔪|` for every maximal left ideal `𝔪`
   makes `B` left self-injective.  A finite ring is Noetherian, so `R` is quasi-Frobenius.

Finiteness is essential: Björk's example (Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
Example 2.5) is two-sided Artinian, local and mininjective on one side but not quasi-Frobenius.
With mininjectivity on both sides, two-sided Artinian suffices (Ikeda; N–Y Theorem 2.30,
`MinInjArtinian.P_19_of_P_179_of_isArtinianRing`).  No published source is known for the
one-sided finite version; the proof is this project's own, closely following `T_100844`.
-/

namespace DartLean

namespace FiniteMinInjQF

open MulOpposite
open FinitePInjQF (baer quasiDuo_left_of_comm)

variable {B : Type u} [Ring B]

/-- In a ring whose commutators lie in `J`, a maximal left ideal, viewed as a right ideal. -/
def opIdeal (hcomm : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B) (I : Ideal B)
    (hI : I.IsMaximal) : Ideal Bᵐᵒᵖ where
  carrier := {x | x.unop ∈ I}
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' c x hx := by
    change (c * x).unop ∈ I
    rw [unop_mul]
    exact quasiDuo_left_of_comm hcomm I hI _ hx _

theorem opIdeal_isMaximal (hcomm : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B) (I : Ideal B)
    (hI : I.IsMaximal) : (opIdeal hcomm I hI).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => hI.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
  intro T x hle hx hxT
  have hx' : x.unop ∉ I := hx
  obtain ⟨u, m, hm, hum⟩ := hI.exists_inv hx'
  have hJ : Ring.jacobson B ≤ I := Ring.jacobson_le_of_isMaximal I
  -- `1 = x u + (m + (u x - x u))`
  have h1 : (1 : B) = x.unop * u + (m + (u * x.unop - x.unop * u)) := by
    rw [← hum]; abel
  have hxu : op (x.unop * u) ∈ T := by
    have := T.smul_mem (op u) hxT
    simpa [smul_eq_mul] using this
  have hrest : op (m + (u * x.unop - x.unop * u)) ∈ T :=
    hle (show m + (u * x.unop - x.unop * u) ∈ I from I.add_mem hm (hJ (hcomm _ _)))
  have := T.add_mem hxu hrest
  rwa [← op_add, ← h1, op_one] at this

variable [Finite B] (hcomm : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B)
  (hmi : P_179.left B)
include hcomm hmi

/-- Right Kasch for the maximal left ideals: every maximal left ideal `I` is `r(k)` for some
minimal left ideal `B k`. -/
theorem exists_kasch (I : Ideal B) (hI : I.IsMaximal) :
    ∃ k : B, IsAtom (Ideal.span ({k} : Set B)) ∧ ∀ y : B, k * y = 0 ↔ y ∈ I := by
  have hR : IsSemiperfectRing B := IsSemiprimaryRing.isSemiperfectRing
  have h25 : P_25 B := ⟨by
      have := hR.1
      change IsArtinianRing (B ⧸ Ring.jacobson B)
      infer_instance, P25.liftRad_iff.mpr fun x hx => by
    obtain ⟨e, he, hex⟩ := hR.2 x hx
    exact ⟨e, he, hex⟩⟩
  have h101 : P_101.left B := NY422.isEssential_socle (R := B)
  obtain ⟨k, hk, hkT⟩ :=
    MinInjKasch.exists_isAtom_rightAnn_eq h25 hmi h101 (opIdeal_isMaximal hcomm I hI)
  exact ⟨k, hk, fun y => hkT y⟩

/-- The chosen minimal-left-ideal generator `k_I` with `r(k_I) = I`. -/
noncomputable def kOf (I : {I : Ideal B // I.IsMaximal}) : B :=
  (exists_kasch hcomm hmi I.val I.property).choose

theorem kOf_isAtom (I : {I : Ideal B // I.IsMaximal}) :
    IsAtom (Ideal.span ({kOf hcomm hmi I} : Set B)) :=
  (exists_kasch hcomm hmi I.val I.property).choose_spec.1

theorem kOf_mul_eq_zero (I : {I : Ideal B // I.IsMaximal}) (y : B) :
    kOf hcomm hmi I * y = 0 ↔ y ∈ I.val :=
  (exists_kasch hcomm hmi I.val I.property).choose_spec.2 y

/-- `τ(I) = l(k_I)`. -/
noncomputable def tau (I : {I : Ideal B // I.IsMaximal}) : {I : Ideal B // I.IsMaximal} :=
  ⟨leftAnnihilator {kOf hcomm hmi I},
    MinInjKasch.isMaximal_leftAnnihilator_of_isAtom (kOf_isAtom hcomm hmi I)⟩

theorem tau_injective : Function.Injective (tau hcomm hmi) := by
  intro I I' h
  have hl : leftAnnihilator ({kOf hcomm hmi I} : Set B) = leftAnnihilator {kOf hcomm hmi I'} :=
    congrArg Subtype.val h
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (kOf hcomm hmi I) (kOf hcomm hmi I')
    (kOf_isAtom hcomm hmi I) fun x hx => by
      have : x ∈ leftAnnihilator ({kOf hcomm hmi I'} : Set B) := by
        rw [← hl]; simpa using hx
      simpa using this
  have hle : I.val ≤ I'.val := fun y hy => by
    rw [← kOf_mul_eq_zero hcomm hmi I', hc, mul_assoc]
    exact (kOf_mul_eq_zero hcomm hmi I _).mpr (I.val.mul_mem_left c hy)
  exact Subtype.ext (I.property.eq_of_le I'.property.ne_top hle)

omit [Finite B] hcomm hmi in
/-- `|B / l(k)| = |B k|`. -/
theorem index_lAnn (k : B) :
    (leftAnnihilator ({k} : Set B)).toAddSubgroup.index =
      Nat.card (AddMonoidHom.mulRight k).range := by
  have hker : (AddMonoidHom.mulRight k).ker = (leftAnnihilator ({k} : Set B)).toAddSubgroup := by
    ext b
    simp
  rw [← hker, AddSubgroup.index_ker]

/-- `|B / I| = |k_I B|`. -/
theorem index_eq (I : {I : Ideal B // I.IsMaximal}) :
    I.val.toAddSubgroup.index = Nat.card (AddMonoidHom.mulLeft (kOf hcomm hmi I)).range := by
  have hker : (AddMonoidHom.mulLeft (kOf hcomm hmi I)).ker = I.val.toAddSubgroup := by
    ext b
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← kOf_mul_eq_zero hcomm hmi I]
    rfl
  rw [← hker, AddSubgroup.index_ker]

/-- `|B/τ(I)| ≤ |B/I|`, from `B k ⊆ k B`. -/
theorem index_tau_le (I : {I : Ideal B // I.IsMaximal}) :
    (tau hcomm hmi I).val.toAddSubgroup.index ≤ I.val.toAddSubgroup.index := by
  rw [index_eq hcomm hmi I]
  change (leftAnnihilator ({kOf hcomm hmi I} : Set B)).toAddSubgroup.index ≤ _
  rw [index_lAnn]
  refine AddSubgroup.card_le_of_le ?_
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (kOf hcomm hmi I) (b * kOf hcomm hmi I)
    (kOf_isAtom hcomm hmi I) fun x hx => by
      have hx' : x ∈ (tau hcomm hmi I).val := by simpa [tau] using hx
      have := quasiDuo_left_of_comm hcomm _ (tau hcomm hmi I).property x hx' b
      simpa [tau, mul_assoc] using this
  exact ⟨c, by simpa using hc.symm⟩

theorem index_tau_eq (I : {I : Ideal B // I.IsMaximal}) :
    (tau hcomm hmi I).val.toAddSubgroup.index = I.val.toAddSubgroup.index := by
  classical
  have : Finite (Ideal B) := FinitePInjQF.finite_ideal
  have : Fintype {I : Ideal B // I.IsMaximal} := Fintype.ofFinite _
  have hbij : Function.Bijective (tau hcomm hmi) :=
    (Finite.injective_iff_bijective).mp (tau_injective hcomm hmi)
  have hsum : ∑ I' : {I : Ideal B // I.IsMaximal}, (tau hcomm hmi I').val.toAddSubgroup.index =
      ∑ I' : {I : Ideal B // I.IsMaximal}, I'.val.toAddSubgroup.index :=
    Function.Bijective.sum_comp hbij
      (fun I' : {I : Ideal B // I.IsMaximal} => I'.val.toAddSubgroup.index)
  exact (Finset.sum_eq_sum_iff_of_le fun I' _ => index_tau_le hcomm hmi I').mp hsum I
    (Finset.mem_univ _)

/-- **The socle count**: `|r(𝔪)| ≤ |B/𝔪|` for every maximal left ideal `𝔪`. -/
theorem card_rAnn_le (I : Ideal B) (hI : I.IsMaximal) :
    Nat.card (FinitePInjQF.rAnn I) ≤ I.toAddSubgroup.index := by
  have : Finite (Ideal B) := FinitePInjQF.finite_ideal
  obtain ⟨I', hI'⟩ := ((Finite.injective_iff_surjective).mp (tau_injective hcomm hmi)) ⟨I, hI⟩
  have hτ : (tau hcomm hmi I').val = I := congrArg Subtype.val hI'
  have hle : FinitePInjQF.rAnn I ≤ (AddMonoidHom.mulLeft (kOf hcomm hmi I')).range := by
    intro y hy
    obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi (kOf hcomm hmi I') y
      (kOf_isAtom hcomm hmi I') fun x hx => by
        have : x ∈ (tau hcomm hmi I').val := by simpa [tau] using hx
        rw [hτ] at this
        exact hy x this
    exact ⟨c, by simpa using hc.symm⟩
  calc Nat.card (FinitePInjQF.rAnn I) ≤ Nat.card (AddMonoidHom.mulLeft (kOf hcomm hmi I')).range :=
        AddSubgroup.card_le_of_le hle
    _ = I'.val.toAddSubgroup.index := (index_eq hcomm hmi I').symm
    _ = I.toAddSubgroup.index := by rw [← index_tau_eq hcomm hmi I', hτ]

/-- A finite basic left mininjective ring is left self-injective. -/
theorem injective : Module.Injective B B :=
  Module.Baer.injective (baer fun I hI => card_rAnn_le hcomm hmi I hI)

end FiniteMinInjQF

variable {R : Type u} [Ring R]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **Finite ∧ left mininjective ⟹ quasi-Frobenius.** -/
theorem FiniteMinInjQF.P_19_of_finite_of_P_179 [Finite R] (hmi : P_179.left R) : P_19 R := by
  obtain ⟨e, he, hfull, hcomm⟩ := FinitePInjQF.exists_basic_idempotent (R := R)
  have hmiB : P_179.left he.Corner := MP_8_P_179 he hfull hmi
  have : Finite he.Corner := inferInstanceAs (Finite (Subsemigroup.corner e))
  have hinjR : P_80.left R :=
    MP_1_P_80 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent he hfull))
      (FiniteMinInjQF.injective hcomm hmiB)
  exact ⟨(inferInstance : IsNoetherianRing R), hinjR⟩

/-- **T_101895** (matching `T_101895/LOG.yaml`, side codes `0:43 ∧ 3:179 ⟹ 0:19`):
*a finite right mininjective ring is quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_101895 : P_43 R ∧ P_179.right R → P_19 R := fun ⟨h43, h179⟩ => by
  have : Finite Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_43).mp h43
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (FiniteMinInjQF.P_19_of_finite_of_P_179 (R := Rᵐᵒᵖ) h179)

/-- **T_101895, mirror** (`0:43 ∧ 2:179 ⟹ 0:19`): *a finite left mininjective ring is
quasi-Frobenius.* -/
theorem T_101895_left : P_43 R ∧ P_179.left R → P_19 R := fun ⟨h43, h179⟩ =>
  haveI : Finite R := h43
  FiniteMinInjQF.P_19_of_finite_of_P_179 h179

end DartLean
