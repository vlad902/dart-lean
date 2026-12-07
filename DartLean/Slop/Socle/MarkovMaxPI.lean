module

public import DartLean.Slop.RingTheorems.T_388
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.RingProperties.P_75.Meta
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

universe u

namespace DartLean

/-! # Markov 1981, Theorem 1.4 (Koifman): `R` max ⟺ `R ⧸ J` max ∧ `J` T-nilpotent

V. T. Markov, *On B-rings with a polynomial identity*, Trudy Sem. Petrovsk. **7** (1981)
232–238; Engl. transl. J. Soviet Math. **31** (1985) 3238–3242, **Theorem 1.4** (attributed there
to L. A. Koifman, *Rings over which each module has a maximal submodule*, Mat. Zametki **7**
(1970) 359–368).  "B-ring" = max ring (`P_148`).

Both directions are elementary:

* `⟹`: a max ring's quotients are max (`P_148_left_of_surjective`), and `J` is T-nilpotent by
  Hamsher's theorem (`T_388_mirror`);
* `⟸`: for `M ≠ 0`, `J • M ≠ M` by T-nilpotent Nakayama (`smul_top_ne_top_of_isLeftTNilpotent`),
  `M ⧸ J M` is a nonzero `R ⧸ J`-module, and a maximal `R ⧸ J`-submodule of it pulls back.

No polynomial identity is involved.  This is the reduction step of Markov's Corollaries 1.6/1.8. -/

namespace MarkovMaxPI

variable {R : Type u} [Ring R]

/-- A max ring's surjective images are max rings (`MP_4_P_148` for an arbitrary surjection). -/
theorem P_148_left_of_surjective {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_148.left R) : P_148.left S := by
  dsimp only [P_148, RingProperty.left] at h ⊢
  intro M _ _ hnt
  let _ : Module R M := Module.compHom M f
  let e := compHomSubmoduleOrderIsoOfSurjective f hf M
  obtain ⟨N, hN⟩ := h M hnt
  exact ⟨e N, (e.isCoatom_iff N).mpr hN⟩

/-- Right-handed version of `P_148_left_of_surjective`. -/
theorem P_148_right_of_surjective {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (h : P_148.right R) : P_148.right S :=
  P_148_left_of_surjective (S := Sᵐᵒᵖ) (RingHom.op f)
    (fun s => ⟨MulOpposite.op (hf s.unop).choose, by
      simp [(hf s.unop).choose_spec]⟩) h

/-- **Markov Thm 1.4, `⟸`, for any T-nilpotent two-sided ideal** (used in Markov's Lemma 2.5 with
`I` the nilpotent prime radical of a localization): if `I` is left T-nilpotent and `R ⧸ I` is a
left max ring, then so is `R`. -/
theorem P_148_left_of_quotient_of_isLeftTNilpotent (I : Ideal R) [I.IsTwoSided]
    (hq : P_148.left (R ⧸ I)) (hT : IsLeftTNilpotent I) : P_148.left R := by
  dsimp only [P_148, RingProperty.left] at hq ⊢
  intro M _ _ hnt
  set N : Submodule R M := I • (⊤ : Submodule R M) with hN
  have hNtop : N ≠ ⊤ := smul_top_ne_top_of_isLeftTNilpotent hT
  have hnt' : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hNtop
  have htors : Module.IsTorsionBySet R (M ⧸ N) (I : Set R) := by
    rw [Module.isTorsionBySet_quotient_iff]
    intro y r hr
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let _ := htors.module
  obtain ⟨P, hP⟩ := hq (M ⧸ N) hnt'
  let e := Submodule.orderIsoMapComapOfBijective htors.semilinearMap Function.bijective_id
  have hQ : IsCoatom (e.symm P) := (e.symm.isCoatom_iff P).mpr hP
  have : IsSimpleModule R ((M ⧸ N) ⧸ e.symm P) := isSimpleModule_iff_isCoatom.mpr hQ
  exact ⟨LinearMap.ker ((e.symm P).mkQ ∘ₗ N.mkQ),
    LinearMap.isCoatom_ker_of_surjective ((e.symm P).mkQ_surjective.comp N.mkQ_surjective)⟩

/-- **Markov Thm 1.4, `⟸` (left modules).**  If `R ⧸ J(R)` is a left max ring and `J(R)` is
left T-nilpotent, then `R` is a left max ring. -/
theorem P_148_left_of_quotient_jacobson
    (hq : P_148.left (R ⧸ Ring.jacobson R)) (hT : P_97.left R) : P_148.left R :=
  P_148_left_of_quotient_of_isLeftTNilpotent _ hq (isLeftTNilpotent_iff_old.mpr hT)

/-- **Markov Thm 1.4 (Koifman), left modules:** `R` is a left max ring iff `R ⧸ J(R)` is a left
max ring and `J(R)` is left T-nilpotent. -/
theorem P_148_left_iff :
    P_148.left R ↔ P_148.left (R ⧸ Ring.jacobson R) ∧ P_97.left R :=
  ⟨fun h => ⟨P_148_left_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h,
      T_388_mirror h⟩,
    fun h => P_148_left_of_quotient_jacobson h.1 h.2⟩

end MarkovMaxPI

end DartLean
