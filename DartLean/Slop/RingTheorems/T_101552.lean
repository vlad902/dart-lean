module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.ChainConditions.BjorkFGChain
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.RingTheorems.T_100706
public import DartLean.Slop.RingTheorems.T_11
public import DartLean.Slop.RingTheorems.T_256
public import DartLean.Slop.RingTheorems.T_77
public import DartLean.Slop.RingTheorems.T_85
public import DartLean.Slop.RingTheorems.T_88
public import DartLean.Slop.RingTheorems.T_90
public import DartLean.Slop.Socle.LoewyLength
public import DartLean.Slop.Socle.SocleSingularConstructions

@[expose] public section

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

/-! # Semicommutative PF rings with nil radical and one-sided coherence

The Jacobson radical is both annihilators of the finitely generated left socle. Utumi's
singular-ideal theorem gives the right annihilator identity, and left duality
gives the left annihilator identity. Coherence makes the corresponding
annihilator of a finite generating set finitely generated. In a duo ring, a
finite span of nilpotents is nilpotent. Semiprimary rings with finitely
generated radical are Noetherian on the corresponding side.

No published statement of this equivalence is known.
-/

private theorem leftDuo_of_leftDual (h32 : P_32 R) (hd : IsLeftDualRing R) :
    P_84.left R := by
  intro I
  refine ⟨fun {x} r hx => ?_⟩
  rw [← hd I] at hx ⊢
  exact mem_lAnn.mpr fun t ht => h32 x t (mem_lAnn.mp hx t ht) r

private theorem nilpotent_span_of_duo (hduo : P_84.left R) (s : Finset R)
    (hs : ∀ x ∈ s, IsNilpotent x) : IsNilpotent (Ideal.span (s : Set R)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s _ ih =>
    let K : Ideal R := Ideal.span (s : Set R)
    let L : Ideal R := Ideal.span ((↑(insert x s) : Set R))
    let : K.IsTwoSided := hduo K
    let : L.IsTwoSided := hduo L
    let q := Ideal.Quotient.mk K
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    let : (L.map q).IsTwoSided := Ideal.instIsTwoSidedMapRingHomOfRingHomSurjective q L
    obtain ⟨m, hm⟩ := hs x (Finset.mem_insert_self _ _)
    obtain ⟨n, hn⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    have hmap : L.map q = Ideal.span ({q x} : Set _) := by
      change Ideal.map q (Ideal.span (↑(insert x s) : Set R)) = _
      rw [Finset.coe_insert, Ideal.span_insert, Ideal.map_sup, Ideal.map_span,
        Set.image_singleton, Ideal.map_quotient_self K, sup_bot_eq]
    have : (Ideal.span ({q x} : Set _)).IsTwoSided := hmap ▸ inferInstance
    have hpow : L ^ m ≤ K := by
      rw [← Ideal.mk_ker (I := K), ← Ideal.map_eq_bot_iff_le_ker q,
        Ideal.map_pow_of_surjective q hq, hmap, Ideal.span_singleton_pow,
        ← map_pow, hm, map_zero, Ideal.span_singleton_zero]
    have hle (k : ℕ) : L ^ (m * k) ≤ K ^ k := by
      induction k with
      | zero => simp [Submodule.pow_zero]
      | succ k ih =>
        rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add, Submodule.pow_succ]
        exact Ideal.mul_mono ih hpow
    refine ⟨m * n, ?_⟩
    change L ^ (m * n) = 0
    exact le_antisymm ((show K ^ n = 0 from hn) ▸ hle n) bot_le

private theorem noetherian_of_duo_of_jacobson_fg (hduo : P_84.left R) (h24 : P_24 R)
    (hnil : P_22 R) (hfg : (Ring.jacobson R).FG) : IsNoetherianRing R := by
  have ⟨s, hs⟩ := hfg
  have hnilpot : IsNilpotent (Ring.jacobson R) :=
    hs ▸ nilpotent_span_of_duo hduo s fun x hx => hnil x (hs ▸ Ideal.subset_span hx)
  let : IsSemiprimaryRing R := ⟨isSemisimpleRing_quotient_jacobson_of_P_24 h24, hnilpot⟩
  exact IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg.mpr hfg

private theorem jacobsons_fg_of_pf (h32 : P_32 R) (hpf : P_78.left R) :
    (P_87.left R → (Ring.jacobson R).FG) ∧
      (P_87.right R → (Ring.jacobson Rᵐᵒᵖ).FG) := by
  classical
  obtain ⟨s, hs⟩ := fg_socle_of_P_103 hpf.2
  have hgen : ∀ x : R, (∀ a ∈ s, a * x = 0) ↔ ∀ a ∈ Ring.socle R, a * x = 0 := by
    intro x
    rw [← hs]
    simp only [← mem_leftAnnihilator_singleton]
    change (↑s : Set R) ⊆ leftAnnihilator {x} ↔ Ideal.span ↑s ≤ leftAnnihilator {x}
    exact Ideal.span_le.symm
  constructor
  · intro hcoh
    let : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
      isSemisimpleRing_quotient_jacobson_of_P_24 (T_88 hpf).1
    have hd := isLeftDualRing_iff.mp (T_85.mp hpf).1
    have heq : leftAnnihilator (s : Set R) = Ring.jacobson R := by
      rw [← hd (Ring.jacobson R)]
      ext x
      rw [mem_leftAnnihilator, mem_lAnn]
      have hS (t : R) : t ∈ Ring.socle R ↔ t ∈ rAnn (Ring.jacobson R) := by
        rw [socle_eq_rightAnnihilatorIdeal_jacobson R, mem_rightAnnihilatorIdeal, mem_rAnn]
      constructor
      · intro hx t ht
        have htS := (hS t).mpr ht
        clear ht
        rw [← hs] at htS
        induction htS using Submodule.span_induction with
        | mem a ha => exact hx a ha
        | zero => exact mul_zero x
        | add a b _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
        | smul r a _ ha =>
          rw [smul_eq_mul, ← mul_assoc]
          exact h32 x a ha r
      · intro hx t ht
        exact hx t ((hS t).mp (hs ▸ Ideal.subset_span ht))
    exact heq ▸ Bjork.fg_leftAnnihilator_finset hcoh s
  · intro hcoh
    have heq : leftAnnihilator (↑(s.image op) : Set Rᵐᵒᵖ) = Ring.jacobson Rᵐᵒᵖ := by
      ext x
      have hxJ : x ∈ Ring.jacobson Rᵐᵒᵖ ↔ x.unop ∈ singularIdeal R := by
        change op x.unop ∈ Ring.jacobson Rᵐᵒᵖ ↔ x.unop ∈ (singularIdeal R : Set R)
        rw [TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, singularIdeal_eq_jacobson hpf.1]
        rfl
      rw [hxJ, mem_singularIdeal_iff_of_isEssential_socle (essSocle_of_finitelyCogenerated hpf.2),
        ← hgen, mem_leftAnnihilator]
      constructor
      · intro hx a ha
        exact (by simpa using congrArg unop (hx (op a) (Finset.mem_image_of_mem op ha)))
      · intro hx b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        apply unop_injective
        simpa using hx a ha
    exact heq ▸ Bjork.fg_leftAnnihilator_finset hcoh (s.image op)

private theorem qf_of_left_pf (h32 : P_32 R) (hpf : P_78.left R) (hnil : P_22 R)
    (hcoh : P_87.left R ∨ P_87.right R) : P_19 R := by
  have h24 : P_24 R := (T_88 hpf).1
  obtain ⟨hfgL, hfgR⟩ := jacobsons_fg_of_pf h32 hpf
  rcases hcoh with hc | hc
  · have hduo := leftDuo_of_leftDual h32 (isLeftDualRing_iff.mp (T_85.mp hpf).1)
    exact T_77_left.mpr ⟨noetherian_of_duo_of_jacobson_fg hduo h24 hnil (hfgL hc), hpf.1⟩
  · have hduo := T_100706_mirror ⟨h32, T_90_mirror hpf.1⟩
    have hnoeth : P_64.right R :=
      noetherian_of_duo_of_jacobson_fg hduo (P_24.symmetric h24) (P_22.symmetric hnil) (hfgR hc)
    exact T_78.mpr ⟨hnoeth, hpf.1⟩

/-- A semicommutative ring with nil radical that is PF on either side and coherent on either
side is QF. Conversely a semicommutative QF ring has all these properties. -/
@[dart_ring_theorem]
theorem T_101552 :
    (P_32 R ∧ (P_78.left R ∨ P_78.right R) ∧ P_22 R ∧ (P_87.left R ∨ P_87.right R)) ↔
      P_32 R ∧ P_19 R := by
  constructor
  · rintro ⟨h32, hpf, hnil, hcoh⟩
    refine ⟨h32, ?_⟩
    rcases hpf with hpf | hpf
    · exact qf_of_left_pf h32 hpf hnil hcoh
    · have hcoh_op : P_87.left Rᵐᵒᵖ ∨ P_87.right Rᵐᵒᵖ :=
        hcoh.symm.imp (RingProperty.right_iff_left_op R).mp (RingProperty.left_iff_right_op R).mp
      exact (SymmetricRingProperty.symmetric_iff R P_19).mpr
        (qf_of_left_pf (P_32.symmetric h32) hpf (P_22.symmetric hnil) hcoh_op)
  · rintro ⟨h32, hqf⟩
    exact ⟨h32, Or.inl (T_81 hqf).1, T256.p22_of_isArtinianRing (isArtinianRing_of_P_19 hqf),
      Or.inl (T_11 (T_78_mirror.mp hqf).1)⟩

end DartLean
