module

public import DartLean.Slop.FPF.FPFKaschHelpers
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingTheorems.T_156
public import DartLean.Slop.RingTheorems.T_212
public import DartLean.Slop.RingTheorems.T_100845

@[expose] public section

universe u

namespace DartLean

/-! # A left FPF ring with simple top and nonzero left socle is subdirectly irreducible

The FPF condition first rules out disjoint nonzero two-sided ideals. A left ideal maximal among those
disjoint from a given nonzero two-sided ideal then has zero core. The FPF generator identity for this
core-free ideal puts every minimal left ideal in the given two-sided ideal. Thus any minimal
left ideal generates the monolith. Conversely, subdirect irreducibility and left FPF imply
finite cogeneration, which supplies a nonzero left socle.

No published source for this implication is known.
-/

variable {R : Type u} [Ring R]

private theorem rightAnnihilator_le_jacobson (htop : P_29 R) {I : Ideal R} [I.IsTwoSided]
    (hI : I ≠ ⊥) : rightAnnihilatorIdeal I ≤ Ring.jacobson R := by
  have hproper : rightAnnihilatorIdeal I ≠ ⊤ := by
    intro ht
    have h1 : (1 : R) ∈ rightAnnihilatorIdeal I := ht ▸ Submodule.mem_top
    exact hI (le_bot_iff.mp fun x hx => by
      simpa using mem_rightAnnihilatorIdeal.mp h1 x hx)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
  intro a ha
  apply (FPFKasch.forall_mul_mem_iff htop hm a).mp
  intro r
  exact hle (mem_rightAnnihilatorIdeal.mpr fun x hx => by
    rw [← mul_assoc, mem_rightAnnihilatorIdeal.mp ha x hx, zero_mul])

private theorem not_disjoint_of_fpf_of_simpleTop (hfpf : P_79.left R) (htop : P_29 R)
    {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided] (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ¬ Disjoint I J := by
  intro hd
  let : FaithfulSMul R ((R ⧸ I) × (R ⧸ J)) := ⟨fun {a b} h => by
    have h1 := h (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    simp only [Prod.smul_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Prod.mk.injEq, Submodule.Quotient.eq] at h1
    exact sub_eq_zero.mp (hd.le_bot h1)⟩
  have h1 := FPFKasch.one_mem_of_trace hfpf (Ring.jacobson R)
    (FPFKasch.apply_mem_of_prod
      (fun a ha => rightAnnihilator_le_jacobson htop hI (mem_rightAnnihilatorIdeal.mpr ha))
      (fun a ha => rightAnnihilator_le_jacobson htop hJ (mem_rightAnnihilatorIdeal.mpr ha)))
  let : IsSimpleRing (R ⧸ Ring.jacobson R) := htop
  let : Nontrivial R := (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)).nontrivial
  exact (Ring.jacobson_lt_top R).ne ((Ideal.eq_top_iff_one _).mpr h1)

private theorem atom_le_of_fpf_of_simpleTop (hfpf : P_79.left R) (htop : P_29 R)
    {U K : Ideal R} [K.IsTwoSided] (hU : IsAtom U) (hK : K ≠ ⊥) : U ≤ K := by
  classical
  obtain ⟨L, hL⟩ := exists_maximal_disjoint K
  let C := FPFSocle.core L
  let : C.IsTwoSided := ⟨fun r hx => FPFSocle.rightClosed_core L _ hx r⟩
  have hcore : C = ⊥ := by
    by_contra hc
    exact not_disjoint_of_fpf_of_simpleTop hfpf htop hK hc
      (hL.1.mono_right (FPFSocle.core_le L))
  obtain ⟨n, x, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum hfpf L
    (fun a ha => show a ∈ (⊥ : Ideal R) from hcore ▸ (show a ∈ C from ha))
  have hmul (r : R) : ∀ a ∈ U, a * r ∈ K ⊔ L := by
    let f := LinearMap.toSpanSingleton R R r
    suffices h : U ≤ Submodule.comap f (K ⊔ L) from h
    by_contra h
    have hdis := hU.not_le_iff_disjoint.mp h
    have hKL : Disjoint K (L ⊔ Submodule.map f U) := by
      rw [disjoint_iff_inf_le]
      rintro z ⟨hzK, hz⟩
      obtain ⟨l, hl, w, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      have hfa : f a ∈ K ⊔ L := by
        simpa using sub_mem (le_sup_left (b := L) hzK) (le_sup_right (a := K) hl)
      have ha0 : a = 0 := hdis.le_bot ⟨ha, hfa⟩
      have hzL : l + f a ∈ L := by simpa [ha0] using hl
      exact hL.1.le_bot ⟨hzK, hzL⟩
    have hmap : Submodule.map f U ≤ L :=
      le_sup_right.trans (hL.le_of_ge hKL le_sup_left)
    exact h (fun a ha => (le_sup_right : L ≤ K ⊔ L) (hmap (Submodule.mem_map_of_mem ha)))
  intro a ha
  have ha' : a = ∑ i, (a * x i) * y i := by
    calc
      a = a * 1 := (mul_one a).symm
      _ = ∑ i, (a * x i) * y i := by
        rw [← hsum, Finset.mul_sum]
        simp only [mul_assoc]
  rw [ha']
  apply K.sum_mem
  intro i _
  obtain ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.mp (hmul (x i) a ha)
  rw [← hkl, add_mul, hy i l hl, add_zero]
  exact K.mul_mem_right _ hk

/-- Left FPF, a simple top and a nonzero left socle give a monolith. -/
theorem subdirectlyIrreducible_of_fpf_of_simpleTop_of_socle
    (hfpf : P_79.left R) (htop : P_29 R) (hsoc : P_100.left R) : P_178 R := by
  obtain ⟨U, hU⟩ : ∃ U : Ideal R, IsAtom U := by
    by_contra! h
    apply hsoc
    rw [socle_eq_sSup_atoms]
    exact sSup_eq_bot.mpr fun U hU => (h U hU).elim
  refine ⟨TwoSidedIdeal.span (U : Set R), ?_, fun K hK => ?_⟩
  · intro h
    apply hU.ne_bot (le_bot_iff.mp fun a ha => ?_)
    have hm : a ∈ TwoSidedIdeal.span (U : Set R) := TwoSidedIdeal.subset_span ha
    rwa [h, TwoSidedIdeal.mem_bot, ← Submodule.mem_bot R] at hm
  · apply TwoSidedIdeal.span_le.mpr
    have hne : K.asIdeal ≠ ⊥ := fun h =>
      hK (TwoSidedIdeal.orderIsoIsTwoSided.injective (Subtype.ext h))
    exact atom_le_of_fpf_of_simpleTop hfpf htop hU hne

/-- A nonzero left socle characterizes subdirect irreducibility among left FPF rings with
simple top. -/
@[dart_ring_theorem]
theorem T_101587 :
    P_79.left R ∧ P_29 R ∧ P_100.left R ↔ P_79.left R ∧ P_29 R ∧ P_178 R := by
  constructor
  · rintro ⟨hfpf, htop, hsoc⟩
    exact ⟨hfpf, htop, subdirectlyIrreducible_of_fpf_of_simpleTop_of_socle hfpf htop hsoc⟩
  · rintro ⟨hfpf, htop, hsi⟩
    let : IsSimpleRing (R ⧸ Ring.jacobson R) := htop
    let : Nontrivial R := (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)).nontrivial
    exact ⟨hfpf, htop, T_156 ((T_212.mp (T_100845 ⟨hsi, hfpf⟩)).1)⟩

/-- The opposite-ring form of `T_101587`. -/
theorem T_101587_right :
    P_79.right R ∧ P_29 R ∧ P_100.right R ↔ P_79.right R ∧ P_29 R ∧ P_178 R := by
  constructor
  · rintro ⟨hfpf, htop, hsoc⟩
    exact ⟨hfpf, htop, (P_178.symmetric_iff R).mpr
      ((T_101587 (R := Rᵐᵒᵖ)).mp ⟨hfpf, P_29.symmetric htop, hsoc⟩).2.2⟩
  · rintro ⟨hfpf, htop, hsi⟩
    exact ⟨hfpf, htop, ((T_101587 (R := Rᵐᵒᵖ)).mpr
      ⟨hfpf, P_29.symmetric htop, P_178.symmetric hsi⟩).2.2⟩

end DartLean
