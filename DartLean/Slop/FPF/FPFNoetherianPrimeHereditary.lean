module

public import DartLean.Slop.FPF.FPFAdicLayers
public import DartLean.Slop.FPF.FPFOneSidedHereditary

/-! # One-sided FPF for two-sided Noetherian prime rings

The proof obtains simple Artinian maximal residues from the associated graded
layers. It uses fractions with controlled leading terms in the classical
quotient ring to show that every nonzero prime ideal is maximal.
The hereditary conclusion then gives FPF on the opposite side.
-/

@[expose] public section

namespace DartLean

open MulOpposite OreLocalization FPFAdicLeading FPFAdicLayers FPFNoetherianPrime

universe u

/-! ## Prime factors from separated ideal filtrations -/

namespace FPFNoetherianPrime

variable {R : Type u} [Ring R]

theorem quotient_prime (P : Ideal R) [P.IsTwoSided] (hP : Lenagan.IsPrimeTS P) :
    P_9 (R ⧸ P) := by
  intro a b h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := P) a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := P) b
  simpa only [Ideal.Quotient.eq_zero_iff_mem] using hP a b (fun r => by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_mul]
    exact h (Ideal.Quotient.mk P r))

theorem quotient_simple_of_max (M : Ideal R) [M.IsTwoSided] (hM : M ≠ ⊤)
    (hmax : ∀ I : Ideal R, I.IsTwoSided → M < I → I = ⊤) :
    IsSimpleRing (R ⧸ M) := by
  have : Nontrivial (R ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => ?_⟩
  let f := Ideal.Quotient.mk M
  have := hI
  have hker : RingHom.ker f = M := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hle : M ≤ I.comap f := fun x hx => by
    change f x ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact I.zero_mem
  rcases eq_or_lt_of_le hle with e | h
  · left
    apply Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
    exact e.symm.trans hker.symm
  · right
    apply Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
    rw [Ideal.comap_top]
    exact hmax _ inferInstance h

theorem le_of_pow_le_prime (M P : Ideal R) [M.IsTwoSided]
    (hP : Lenagan.IsPrimeTS P) (n : ℕ) (h : M ^ n ≤ P) : M ≤ P := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at h
    exact le_top.trans h
  | succ n ih =>
    by_contra hle
    obtain ⟨a, ha, hpa⟩ := Set.not_subset.mp hle
    apply hle (ih fun b hb => ?_)
    exact (hP a b fun r => h (by
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (M.mul_mem_right r ha) hb)).resolve_left hpa

/-- If the maximal ideal has simple leading layers and simple Artinian residue,
every nonzero prime ideal contained in it is maximal. -/
theorem eq_max_of_le [Nontrivial R] [OreSet (nonZeroDivisors R)]
    (hfpf : P_79.{u}.left R) {M P : Ideal R} [M.IsTwoSided] [P.IsTwoSided]
    [IsSimpleRing (R ⧸ M)] [IsSemisimpleRing (R ⧸ M)]
    [IsNoetherianRing (R ⧸ P)]
    (hM : M ≠ ⊤) (hPM : P ≤ M) (hP0 : P ≠ ⊥) (hP : Lenagan.IsPrimeTS P)
    (hsep : (⨅ n : ℕ, M ^ n) = ⊥)
    (hfull : ∀ (B : Ideal R), B.IsTwoSided → ∀ n,
      B ≤ M ^ n → ¬ B ≤ M ^ (n + 1) → M ^ n ≤ B ⊔ M ^ (n + 1))
    (hbound : ∀ c ∈ nonZeroDivisors R, ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧
      ∀ b ∈ B, ∃ r : R, r * c = b) {x : R} (hx : Good M 1 x) : M = P := by
  have cover (r : R) (hr : r ∈ nonZeroDivisors R) : ∃ a, a * r ∈ denominators M := by
    obtain ⟨B, hB, hB0, hb⟩ := hbound r hr
    obtain ⟨b, hbB, hbS⟩ := exists_mem_denominators_of_initial_simple hsep hfull hx B hB hB0
    obtain ⟨a, rfl⟩ := hb b hbB
    exact ⟨a, hbS⟩
  let d := localizationData hM hsep cover
  have hk : RingHom.ker d.residue = M := by
    simpa only [FPFFilteredLocalization.Data.residue, d, localizationData, Submodule.pow_one]
      using d.ker_residue_lift
  let e := (Ideal.quotEquivOfEq hk.symm).trans
    (d.residue.quotientKerEquivOfSurjective d.surjective_residue_lift)
  have e_mk (c : R) : e (Ideal.Quotient.mk M c) = d.residue c := rfl
  have : Nontrivial (d.overring ⧸ d.positive) := e.injective.nontrivial
  have : IsSimpleRing (d.overring ⧸ d.positive)ᵐᵒᵖ := IsSimpleRing.of_ringEquiv e.op inferInstance
  have : IsArtinianRing (d.overring ⧸ d.positive)ᵐᵒᵖ := e.op.isArtinianRing
  have hlift (c : R) (hc : IsUnit (d.residue c)) :
      ∃ t : denominators M, (t : R) = c ∧ d.degree t = 0 := by
    have hcu : IsUnit (Ideal.Quotient.mk M c) := by
      rw [← e_mk] at hc
      simpa only [e.symm_apply_apply] using hc.map e.symm
    have hg := good_zero_of_isUnit M hsep hcu
    let t : denominators M := ⟨c, ⟨0, hg⟩⟩
    exact ⟨t, rfl, (degree_good M t).degree_unique hM hg⟩
  obtain ⟨p, hpP, hpS⟩ := exists_mem_denominators_of_initial_simple hsep hfull hx P inferInstance hP0
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ RingHom.ker d.residue := by
    rw [hk]
    exact fun _ h => hPM (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh := d.filtration_le_ker hfpf hlift (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (quotient_prime P hP) hker (p := ⟨p, hpS⟩) (Ideal.Quotient.eq_zero_iff_mem.mpr hpP)
  exact le_antisymm (le_of_pow_le_prime M P hP (d.degree ⟨p, hpS⟩)
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mp (hh h)) hPM

end FPFNoetherianPrime

private theorem primeFactor_of_rightFPF {R : Type u} [Ring R] [Nontrivial R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hprime : P_9 R) (hfpf : P_79.{u}.right R)
    (P : Ideal Rᵐᵒᵖ) [P.IsTwoSided] (hP : Lenagan.IsPrimeTS P)
    (hP0 : P ≠ ⊥) (hPtop : P ≠ ⊤) : IsSemisimpleRing (Rᵐᵒᵖ ⧸ P) := by
  have hprimeOp := (P_9.symmetric_iff R).mp hprime
  have hsemi := Goldie.semiprime_of_prime hprime
  have hsemiOp := Goldie.semiprime_of_prime hprimeOp
  let : OreSet (nonZeroDivisors R) := GoldieQuotient.oreSet hsemi
  let : OreSet (nonZeroDivisors Rᵐᵒᵖ) := GoldieQuotient.oreSet hsemiOp
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.opOp R)
  have : IsNoetherianRing (Rᵐᵒᵖ ⧸ P) :=
    isNoetherianRing_of_surjective Rᵐᵒᵖ _ _ Ideal.Quotient.mk_surjective
  obtain ⟨M, hM2, hPM, hMtop, hmax⟩ := Lenagan.exists_max hPtop
  have : M.IsTwoSided := hM2
  have : Nontrivial (Residue M) := Ideal.Quotient.nontrivial_iff.mpr hMtop
  have : IsSimpleRing (Residue M) := quotient_simple_of_max M hMtop hmax
  have : IsNoetherianRing (Residue M) :=
    isNoetherianRing_of_surjective Rᵐᵒᵖ _ _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (Residue M)ᵐᵒᵖ :=
    isNoetherianRing_of_surjective Rᵐᵒᵖᵐᵒᵖ _ (Ideal.Quotient.mk M).op
      (fun x => by obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.unop; exact ⟨op y, by simp [hy]⟩)
  have hAsemi := Goldie.semiprime_of_prime (quotient_prime M (Lenagan.isPrimeTS_of_max hMtop hmax))
  let : OreSet (nonZeroDivisors (Residue M)) := GoldieQuotient.oreSet hAsemi
  let : OreSet (nonZeroDivisors (Residue M)ᵐᵒᵖ) :=
    GoldieQuotient.oreSet (SemiprimePIRBaer.semiprime_op hAsemi)
  have hM0 : M ≠ ⊥ := fun e => hP0 (le_bot_iff.mp (e ▸ hPM))
  obtain ⟨c, hcM, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    hsemiOp inferInstance (Goldie.isEssential_of_prime hprimeOp (fun _ ha b => M.mul_mem_right b ha) hM0)
  have hc' := DartLean.unop_mem_nonZeroDivisors hc
  have hsep := iInf_pow_eq_bot_of_rightFPF hfpf hprime M hMtop (c := c.unop) (by simpa using hcM) hc'
  have hproj (n : ℕ) : Module.Projective Rᵐᵒᵖ (M ^ n : Ideal Rᵐᵒᵖ) := by
    apply rightProjective_of_rightFPF hfpf hsemi _ (c := c.unop ^ n)
    · simpa only [op_pow, op_unop] using (Ideal.pow_mem_pow hcM n)
    · exact Submonoid.pow_mem _ hc' n
  have hnontriv := nontrivial_layer M hsep hcM hc
  obtain ⟨hfull, hbase⟩ := initial_simple_and_right_regular_basis M hAsemi hsep hproj hnontriv
  have hbound (d : Rᵐᵒᵖ) (hd : d ∈ nonZeroDivisors Rᵐᵒᵖ) :
      ∃ B : Ideal Rᵐᵒᵖ, B.IsTwoSided ∧ B ≠ ⊥ ∧
        ∀ b ∈ B, ∃ r : Rᵐᵒᵖ, r * d = b := by
    have hdim : HasFiniteUniformDimension Rᵐᵒᵖ Rᵐᵒᵖ :=
      hasFiniteUniformDimension_of_wellFoundedGT
        (Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance)
    obtain ⟨B, hB2, hB0, hB⟩ := isLeftBounded_of_leftFPF hfpf hprimeOp _
      (Goldie.isEssential_range_mulRight hdim (mem_nonZeroDivisors_iff.mp hd).2)
    exact ⟨B, hB2, hB0, fun _ hb => hB hb⟩
  have : IsSemisimpleRing (Residue M) := isSemisimpleRing_residue_of_leftBounds M hAsemi hsep
    (fun n a ha x hx => (left_regular_injective M hAsemi n a ha) (hx.trans (smul_zero a).symm))
    (fun n a ha x hx => (right_regular_injective M hAsemi n a ha) (hx.trans (smul_zero (op a)).symm))
    hfull hbase hbound
  obtain ⟨hl, hr⟩ := rank_one_of_artinian_residue M hAsemi hsep hproj hnontriv
  obtain ⟨x, hx⟩ := exists_good_of_rank_one M hl hr
  have he := eq_max_of_le hfpf hMtop hPM hP0 hP hsep hfull hbound hx
  subst P
  infer_instance

/-- A prime two-sided Noetherian right FPF ring is hereditary on both sides
and is left FPF. -/
theorem noetherianPrime_hereditary_leftFPF {R : Type u} [Ring R] :
    P_64.left R ∧ P_64.right R ∧ P_9 R ∧ P_79.{u}.right R →
      P_70.left R ∧ P_70.right R ∧ P_79.{u}.left R := by
  rintro ⟨hNl, hNr, hprime, hfpf⟩
  have : IsNoetherianRing R := hNl
  have : IsNoetherianRing Rᵐᵒᵖ := hNr
  rcases subsingleton_or_nontrivial R with htriv | hR
  · refine ⟨projective_of_subsingleton, projective_of_subsingleton, ?_⟩
    intro M _ _ _ _
    exact ⟨0, 0, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨hl, hr⟩ := hereditary_of_rightFPF_of_semisimple_primeFactors hNl hNr hprime hfpf
    (primeFactor_of_rightFPF hprime hfpf)
  let : OreSet (nonZeroDivisors R) := GoldieQuotient.oreSet (Goldie.semiprime_of_prime hprime)
  exact ⟨hl, hr, FPFHereditaryTrace.leftFPF_of_rightFPF_of_hereditary hprime hfpf hl⟩

/-- The left-handed form of `noetherianPrime_hereditary_leftFPF`. -/
theorem noetherianPrime_hereditary_rightFPF {R : Type u} [Ring R] :
    P_64.left R ∧ P_64.right R ∧ P_9 R ∧ P_79.{u}.left R →
      P_70.left R ∧ P_70.right R ∧ P_79.{u}.right R := by
  rintro ⟨hl, hr, hp, hf⟩
  obtain ⟨hl', hr', hf'⟩ := noetherianPrime_hereditary_leftFPF (R := Rᵐᵒᵖ)
    ⟨(RingProperty.right_iff_left_op R).mp hr, (RingProperty.left_iff_right_op R).mp hl,
      (P_9.symmetric_iff R).mp hp, (RingProperty.left_iff_right_op R).mp hf⟩
  exact ⟨(RingProperty.left_iff_right_op R).mpr hr', (RingProperty.right_iff_left_op R).mpr hl',
    (RingProperty.right_iff_left_op R).mpr hf'⟩

/-- The one-sided FPF hypothesis also gives invertibility of every nonzero two-sided
ideal in the classical quotient, the ideal-theoretic conclusion in Faith–Page 4.6. -/
theorem nonzero_ideal_invertible_of_noetherian_prime_rightFPF {R : Type u} [Ring R]
    [Nontrivial R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [OreSet (nonZeroDivisors R)] (hprime : P_9 R) (hfpf : P_79.{u}.right R)
    (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊥) :
    Lenagan.IsInvertibleIn (GoldieQuotient.ι : R →+* OreLocalization (nonZeroDivisors R) R) I := by
  have hleft := (noetherianPrime_hereditary_leftFPF (R := R) ⟨(inferInstance : IsNoetherianRing R),
    (inferInstance : IsNoetherianRing Rᵐᵒᵖ), hprime, hfpf⟩).2.2
  exact isInvertibleIn_of_rightFPF hfpf hprime (isLeftBounded_of_leftFPF hleft hprime) I hI

end DartLean
