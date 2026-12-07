module

public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Injectivity.SocleTopDecomposition

@[expose] public section

universe u

namespace DartLean

/-! # `T_100932` — quasi-Frobenius ∧ left quasi-duo ⟹ Frobenius

**Source.**  T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Corollary (16.18): a QF ring
with `R ⧸ J ≅ M_n(D₁) × ⋯ × M_n(D_s)` (all sizes equal) is Frobenius.  For a quasi-duo ring every
maximal left ideal is two-sided, so the simple left modules `R ⧸ m` are pairwise distinguished by
their annihilators `m`, i.e. `R` is *basic* (`n = 1`).

**Proof formalized.**  Let `R` be QF (`P_19`) and left quasi-duo (`P_96.left`: maximal left ideals
are two-sided).  `P_18` asks for `soc(_R R) ≅ R ⧸ J` as left modules.

1. `exists_socle_equiv_pi_of_injective`: `1 = ∑ eᵢ` with simple tops `R ⧸ topKernel eᵢ`,
   `R ⧸ J ≅ ∏ᵢ R ⧸ topKernel eᵢ`, and `soc(R) ≅ ∏ᵢ Wᵢ` with `Wᵢ` the simple essential socle of
   the injective module `Reᵢ`.
2. *Tops are pairwise non-isomorphic* (`eq_of_nonempty_linearEquiv`).  `mᵢ = topKernel eᵢ` is a
   two-sided maximal left ideal, so it annihilates `R ⧸ mᵢ`; an isomorphism
   `R ⧸ mᵢ ≅ R ⧸ mⱼ` gives `mᵢ ≤ mⱼ`.  For `i ≠ j`, `eⱼ eᵢ = 0` puts `eⱼ ∈ mᵢ ≤ mⱼ`, i.e.
   `eⱼ ∈ J`, which is absurd.
3. *Nakayama permutation.*  Each `Wᵢ` is isomorphic to some top `ν i`.  If `ν i = ν j` then
   `Wᵢ ≅ Wⱼ`, so the injective hulls `Reᵢ ≅ Reⱼ` (Eckmann–Schopf), so their tops agree and `i = j`
   by step 2.  So `ν` is a permutation of the finite index set and
   `soc(R) ≅ ∏ᵢ top(ν i) ≅ ∏ₖ top k ≅ R ⧸ J`.

Since `P_18` and `P_19` are two-sided, the mirror (right quasi-duo) follows by passing to `Rᵐᵒᵖ`.
-/

namespace BasicQF

variable {R : Type u} [Ring R]

/-- **Tops of a quasi-duo ring are pairwise non-isomorphic.** -/
theorem eq_of_nonempty_linearEquiv (hqd : P_96.left R) {n : ℕ} {e : Fin n → R}
    (hcomp : CompleteOrthogonalIdempotents e) (hmaxi : ∀ i, (topKernel R (e i)).IsMaximal)
    {i j : Fin n} (h : Nonempty ((R ⧸ topKernel R (e i)) ≃ₗ[R] (R ⧸ topKernel R (e j)))) :
    i = j := by
  obtain ⟨f⟩ := h
  have hle : topKernel R (e i) ≤ topKernel R (e j) := by
    intro x hx
    have hann : ∀ y : R ⧸ topKernel R (e i), x • y = 0 := by
      intro y
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact hqd _ (hmaxi i) x hx y'
    have h1 := congrArg f (hann (f.symm (Submodule.Quotient.mk 1)))
    rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  by_contra hij
  have hj : e j ∈ topKernel R (e i) := by
    rw [mem_topKernel, hcomp.ortho (Ne.symm hij)]
    exact zero_mem _
  have := hle hj
  rw [mem_topKernel, (hcomp.idem j).eq] at this
  exact (hmaxi j).ne_top ((Ideal.eq_top_iff_one _).mpr (mem_topKernel.mpr (by rwa [one_mul])))

/-- **Main lemma.**  A left quasi-duo quasi-Frobenius ring has `soc(_R R) ≅ R ⧸ J(R)`. -/
theorem nonempty_socle_equiv (hqf : P_19 R) (hqd : P_96.left R) :
    Nonempty (↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R)) := by
  have hinj : Module.Injective R R := hqf.2
  have : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hqf.1 hinj
  obtain ⟨n, e, hcomp, hmaxi, S, hSsimple, hSess, ⟨G⟩, ⟨F⟩⟩ :=
    exists_socle_equiv_pi_of_injective hinj
  -- The Nakayama permutation: `S i ≅ top (ν i)`, and `ν` is a bijection since tops are distinct.
  have hex : ∀ i, ∃ k, Nonempty ((R ⧸ topKernel R (e k)) ≃ₗ[R] ↥(S i)) := fun i => by
    have := hSsimple i
    exact exists_linearEquiv_quotient_topKernel hcomp hmaxi ↥(S i)
  choose ν hν using hex
  have hspanInj : ∀ i, Module.Injective R ↥(Ideal.span {e i} : Ideal R) := fun i =>
    injective_of_isCompl hinj (IsIdempotentElem.isCompl_span_singleton_one_sub (hcomp.idem i))
  have hνinj : Function.Injective ν := by
    intro i j hij
    obtain ⟨φi⟩ := hν i
    rw [hij] at φi
    obtain ⟨φj⟩ := hν j
    have σ : ↥(S i) ≃ₗ[R] ↥(S j) := φi.symm.trans φj
    obtain ⟨f⟩ := nonempty_linearEquiv_of_linearEquiv_of_isEssentialIn (hSess i) (hSess j)
      (hspanInj i) (hspanInj j) σ
    obtain ⟨t⟩ := nonempty_quotSmulTop_equiv_of_linearEquiv f
    obtain ⟨ti⟩ := nonempty_quotTopKernel_equiv (hcomp.idem i)
    obtain ⟨tj⟩ := nonempty_quotTopKernel_equiv (hcomp.idem j)
    exact eq_of_nonempty_linearEquiv hqd hcomp hmaxi ⟨(ti.trans t).trans tj.symm⟩
  have hνbij : Function.Bijective ν := Finite.injective_iff_bijective.mp hνinj
  let πν : Fin n ≃ Fin n := Equiv.ofBijective ν hνbij
  let H : ∀ i, ↥(S i) ≃ₗ[R] (R ⧸ topKernel R (e (πν i))) := fun i => (hν i).some.symm
  exact ⟨((G.trans (LinearEquiv.piCongrRight H)).trans
    (LinearEquiv.piCongrLeft R (fun k => R ⧸ topKernel R (e k)) πν)).trans F.symm⟩

end BasicQF

variable {R : Type u} [Ring R]

/-- **T_100932** (matching `T_100932/LOG.yaml`, side codes `0:19 ∧ 2:96 ⟹ 0:18`): *a quasi-Frobenius,
left quasi-duo ring is Frobenius.* -/
@[dart_ring_theorem]
theorem T_100932 : P_19 R ∧ P_96.left R → P_18 R := by
  rintro ⟨hqf, hqd⟩
  exact ⟨hqf, BasicQF.nonempty_socle_equiv hqf hqd⟩

/-- **T_100932, mirror** (side codes `0:19 ∧ 3:96 ⟹ 0:18`): `T_100932` at `Rᵐᵒᵖ`. -/
theorem T_100932_right : P_19 R ∧ P_96.right R → P_18 R := fun ⟨hqf, hqd⟩ =>
  (P_18.symmetric_iff R).mpr (T_100932 (R := Rᵐᵒᵖ) ⟨(P_19.symmetric_iff R).mp hqf, hqd⟩)

end DartLean
