module

public import DartLean.Slop.BaerStar.LPRP
public import DartLean.Slop.Annihilators.AWStarBaer
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

/-! # AW\*-algebras as Baer \*-rings: (SR), (EP), GC and `LP ~* RP`

Sources: I. Kaplansky, *Projections in Banach algebras*, Ann. of Math. (2) **53** (1951)
235–249 (definitions p. 236, Lemma 2.1 and Thm 2.3 p. 237, equivalence p. 239, abelian p. 241);
S. K. Berberian, *Baer Rings and Baer \*-Rings* (typescript, 1988), **1.38** (AW\* = C\* + Baer),
**§10** (SR, EP), **13.12**, **14.31 (i)**.

* `isBaerStarRing_of_isAWStarAlgebra` — Kaplansky Thm 2.3 (`Kaplansky.exists_rightAnnihilator_eq`).
* `sEquiv_iff_projEquiv` — Kaplansky's `~` (p. 239) is literally \*-equivalence.
* `srAxiom_of_cstarAlgebra` — every C\*-algebra satisfies **(SR)**: `r = √(x* x)` (continuous
  functional calculus) lies in `{x* x}''`.
* `weakEPAxiom_of_isAWStarAlgebra` — the (weak) **EP-axiom** from Kaplansky's Lemma 2.1
  (`Kaplansky.exists_projection_eq_mul`): with `f = y z = z y` (`y = x* x`), `c = f z` is the
  inverse of `y f` in `fSf`, `c = (xc)*(xc) ≥ 0`, and `s = √c` works.  (Only `s ∈ {x*x}'` is
  obtained; see `LPRP.lean` for why that suffices.)
* `noAbelianProj_of_isAWStarAlgebra` — axiom (B) turns Kaplansky's "no abelian projection"
  (`eSe` commutative) into Berberian's (`eSe` has a non-central projection): if every
  subprojection `g ≤ e` has `g S (e - g) = 0`, the closed subalgebra `T` of elements `c`
  commuting with `e` with `e c` central in `eSe` contains the projections of a maximal
  commutative `C ∋ k, e`, hence `C`, hence every self-adjoint `k ∈ eSe`.
* `hasGC_of_isAWStarAlgebra`, `axiomH_of_isAWStarAlgebra` — Berberian 12.13, 13.12 for AW\*.
* `sequiv_lp_rp_of_isAWStarAlgebra` — Berberian 14.31 (i) for AW\*-algebras **without abelian
  projections** (e.g. type II): `LP(x) ~* RP(x)`.
* `sle_or_sle_of_isFactor` — in an AW\*-factor any two projections are comparable.
-/

namespace DartLean

namespace BaerStar

open Kaplansky

open scoped ComplexStarModule

variable {S : Type*} [CStarAlgebra S]

theorem isBaerStarRing_of_isAWStarAlgebra (hS : IsAWStarAlgebra S) : IsBaerStarRing S :=
  exists_rightAnnihilator_eq hS

/-- Kaplansky's equivalence of projections (p. 239) is \*-equivalence. -/
theorem sEquiv_iff_projEquiv {e f : S} : SEquiv e f ↔ ProjEquiv e f := Iff.rfl

/-- Every C\*-algebra satisfies Berberian's square-root axiom (SR): `r = √(x* x)`. -/
theorem srAxiom_of_cstarAlgebra : SRAxiom S := fun x => by
  let _ := CStarAlgebra.spectralOrder S
  let _ := CStarAlgebra.spectralOrderedRing S
  refine ⟨CFC.sqrt (star x * x), (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
    CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x), fun b hb => ?_⟩
  rw [CFC.sqrt_eq_cfc]
  exact (Commute.cfc_nnreal hb.symm _).symm

/-- An AW\*-algebra satisfies the weak EP-axiom (Kaplansky Lemma 2.1 + CFC square root). -/
theorem weakEPAxiom_of_isAWStarAlgebra (hS : IsAWStarAlgebra S) : WeakEPAxiom S := by
  intro x hx
  let _ := CStarAlgebra.spectralOrder S
  let _ := CStarAlgebra.spectralOrderedRing S
  set y := star x * x with hy
  have hy0 : y ≠ 0 := fun h => hx (star_mul_self_eq_zero.1 h)
  have hysa : IsSelfAdjoint y := IsSelfAdjoint.star_mul_self x
  have hys : star y = y := hysa.star_eq
  obtain ⟨C, hC, hyC, -⟩ := exists_isMaxCommutative_of_selfAdjoint hysa hysa (Commute.refl y)
  obtain ⟨f, z, hf, hf0, hfC, hfyz, hfzy⟩ := exists_projection_eq_mul hS hC hyC hy0
  have ff := proj_mul_self hf
  have hfy : f * y = y * f := hC.1 f hfC y hyC
  have hyz : y * z = z * y := hfyz.symm.trans hfzy
  have hfz : f * z = z * f := by
    calc f * z = y * z * z := by rw [← hfyz]
      _ = z * (y * z) := by rw [← mul_assoc, ← hyz]
      _ = z * f := by rw [← hfyz]
  set c := f * z with hc
  have hyc : y * c = f := by rw [hc, ← mul_assoc, ← hfy, mul_assoc, ← hfyz, ff]
  have hcy : c * y = f := by rw [hc, mul_assoc, ← hfzy, ff]
  have hcf : c * f = c := by rw [hc, mul_assoc, ← hfz, ← mul_assoc, ff]
  have hfc : f * c = c := by rw [hc, ← mul_assoc, ff]
  have hcs : star c = c := by
    have h1 : star c * f = star c := by
      simpa [star_mul, proj_star hf] using congrArg star hfc
    have h2 : star c * y = f := by
      simpa [star_mul, hys, proj_star hf] using congrArg star hyc
    calc star c = star c * (y * c) := by rw [hyc, h1]
      _ = f * c := by rw [← mul_assoc, h2]
      _ = c := hfc
  have hcpos : 0 ≤ c := by
    have : star (x * c) * (x * c) = c := by
      calc star (x * c) * (x * c) = star c * (star x * x) * c := by
            rw [star_mul]; simp only [mul_assoc]
        _ = c := by rw [hcs, ← hy, hcy, hfc]
    rw [← this]; exact star_mul_self_nonneg _
  have hcomm : Commute c y := hcy.trans hyc.symm
  refine ⟨CFC.sqrt c, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq, ?_, ?_, ?_⟩
  · rw [CFC.sqrt_eq_cfc]; exact Commute.cfc_nnreal hcomm _
  · rw [CFC.sqrt_mul_sqrt_self c hcpos, hyc]; exact hf
  · rw [CFC.sqrt_mul_sqrt_self c hcpos, hyc]; exact hf0

/-- **Axiom (B) bridges the two notions of abelian projection**: in an AW\*-algebra, if every
subprojection `g ≤ e` has `g S (e - g) = 0`, then `eSe` is commutative (Kaplansky's abelian). -/
theorem commute_of_forall_mul_mul_eq_zero (hS : IsAWStarAlgebra S) {e : S}
    (he : IsStarProjection e)
    (h : ∀ g : S, IsStarProjection g → g ≤ₚ e → ∀ a : S, g * a * (e - g) = 0) (x y : S) :
    e * x * e * (e * y * e) = e * y * e * (e * x * e) := by
  have ee := proj_mul_self he
  -- `T`: elements commuting with `e` whose compression `e c` is central in `eSe`
  let T : NonUnitalSubalgebra ℂ S :=
    { carrier := {c | c * e = e * c ∧ ∀ b, e * c * (e * b * e) = e * b * e * (e * c)}
      add_mem' := fun {a b} ha hb => ⟨by rw [add_mul, mul_add, ha.1, hb.1], fun c => by
        rw [mul_add, add_mul, ha.2 c, hb.2 c, mul_add]⟩
      zero_mem' := ⟨by rw [zero_mul, mul_zero], fun c => by simp⟩
      mul_mem' := fun {a b} ha hb => by
        have hab : e * (a * b) = e * a * (e * b) := by
          rw [show e * a * (e * b) = e * (a * e) * b by simp only [mul_assoc], ha.1,
            ← mul_assoc e e, ee, mul_assoc]
        refine ⟨by rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc], fun c => ?_⟩
        rw [hab, mul_assoc, hb.2 c, ← mul_assoc, ha.2 c, mul_assoc]
      smul_mem' := fun r a ha => ⟨by rw [smul_mul_assoc, ha.1, mul_smul_comm], fun c => by
        rw [mul_smul_comm, smul_mul_assoc, ha.2 c, mul_smul_comm]⟩ }
  have hTclosed : IsClosed (T : Set S) := by
    have : (T : Set S) = {c : S | c * e = e * c} ∩
        ⋂ b : S, {c : S | e * c * (e * b * e) = e * b * e * (e * c)} := by
      ext c; simp only [Set.mem_inter_iff, Set.mem_iInter]; exact Iff.rfl
    rw [this]
    refine (isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id)).inter (isClosed_iInter fun b => isClosed_eq ?_ ?_)
    · exact (continuous_const.mul continuous_id).mul continuous_const
    · exact continuous_const.mul (continuous_const.mul continuous_id)
  -- self-adjoint elements of `eSe` commute with `eSe`
  have key : ∀ k : S, IsSelfAdjoint k → e * k * e = k → ∀ b, k * (e * b * e) = e * b * e * k := by
    intro k hk hke b
    have hek : e * k = k := by rw [← hke, ← mul_assoc, ← mul_assoc, ee]
    have hke' : k * e = k := by rw [← hke, mul_assoc, ee]
    obtain ⟨C, hC, hkC, heC⟩ := exists_isMaxCommutative_of_selfAdjoint hk he.isSelfAdjoint
      (show k * e = e * k by rw [hek, hke'])
    have hPT : {p | p ∈ C ∧ IsStarProjection p} ⊆ (T : Set S) := by
      rintro p ⟨hpC, hp⟩
      have hpe : p * e = e * p := hC.1 p hpC e heC
      have hep : IsStarProjection (e * p) := he.mul hp hpe.symm
      set q := e * p with hq
      have hle : q ≤ₚ e := by change e * (e * p) = e * p; rw [← mul_assoc, ee]
      have hqe : q * e = q := PLE.mul_left hep he hle
      have h1 := h q hep hle
      have h2 : ∀ a, (e - q) * a * q = 0 := fun a => by
        have := congrArg star (h1 (star a))
        rw [star_mul, star_mul, star_star, star_sub, proj_star he, proj_star hep, star_zero]
          at this
        rw [mul_assoc]; exact this
      refine ⟨hpe, fun b => ?_⟩
      have hb1 : q * b * e = q * b * q := by
        have := h1 b; rwa [mul_sub, sub_eq_zero] at this
      have hb2 : e * b * q = q * b * q := by
        have := h2 b; rwa [sub_mul, sub_mul, sub_eq_zero] at this
      calc q * (e * b * e) = q * e * b * e := by simp only [mul_assoc]
        _ = q * b * q := by rw [hqe, hb1]
        _ = e * b * (e * q) := by rw [hle, hb2]
        _ = e * b * e * q := by simp only [mul_assoc]
    have hle : NonUnitalAlgebra.adjoin ℂ {p | p ∈ C ∧ IsStarProjection p} ≤ T :=
      NonUnitalAlgebra.adjoin_le hPT
    have hcl := NonUnitalSubalgebra.topologicalClosure_minimal hle hTclosed
    have hkT : k ∈ T := by
      have : k ∈ ((NonUnitalAlgebra.adjoin ℂ {p | p ∈ C ∧ IsStarProjection p}).topologicalClosure :
          Set S) := by rw [← hS.genByProj C hC]; exact hkC
      exact hcl this
    have := hkT.2 b
    rwa [hek] at this
  -- decompose `x` into real and imaginary parts
  have hsa : ∀ h : S, IsSelfAdjoint h → IsSelfAdjoint (e * h * e) := fun h hh => by
    simp [IsSelfAdjoint, star_mul, proj_star he, hh.star_eq, mul_assoc]
  have hcomp : ∀ h : S, e * (e * h * e) * e = e * h * e := fun h => by
    simp only [← mul_assoc, ee]; rw [mul_assoc (e * h) e e, ee]
  have hdec : e * x * e = e * (ℜ x : S) * e + Complex.I • (e * (ℑ x : S) * e) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have k1 := key _ (hsa _ (ℜ x).property) (hcomp _) y
  have k2 := key _ (hsa _ (ℑ x).property) (hcomp _) y
  rw [hdec, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k1, k2]

/-- In an AW\*-algebra with no abelian projection in Kaplansky's sense (e.g. of type II), no
nonzero projection is abelian in Berberian's sense (`NoAbelianProj`). -/
theorem noAbelianProj_of_isAWStarAlgebra (hS : IsAWStarAlgebra S)
    (hA : ∀ e : S, ¬ IsAbelianProjection e) : NoAbelianProj S := by
  intro e he he0
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  exact hA e ⟨he, he0, commute_of_forall_mul_mul_eq_zero hS he hcon⟩

theorem axiomH_of_isAWStarAlgebra (hS : IsAWStarAlgebra S) : AxiomH S :=
  axiomH_of_srAxiom (isBaerStarRing_of_isAWStarAlgebra hS) srAxiom_of_cstarAlgebra

/-- **Berberian 13.12** for AW\*-algebras: generalized comparability for `~*`. -/
theorem hasGC_of_isAWStarAlgebra (hS : IsAWStarAlgebra S) : HasGC S :=
  hasGC_of_srAxiom (isBaerStarRing_of_isAWStarAlgebra hS) srAxiom_of_cstarAlgebra

/-- **Berberian 14.31 (i)**, for AW\*-algebras without abelian projections (e.g. type II):
`LP(x) ~* RP(x)`. -/
theorem sequiv_lp_rp_of_isAWStarAlgebra (hS : IsAWStarAlgebra S)
    (hA : ∀ e : S, ¬ IsAbelianProjection e) {x p q : S} (hp : IsLP x p) (hq : IsRP x q) :
    SEquiv p q :=
  sequiv_lp_rp (isBaerStarRing_of_isAWStarAlgebra hS) (weakEPAxiom_of_isAWStarAlgebra hS)
    (hasGC_of_isAWStarAlgebra hS) (noAbelianProj_of_isAWStarAlgebra hS hA) hp hq

/-- In a factor the only central projections are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_isFactor (hF : IsFactor S) {u : S} (hu : IsStarProjection u)
    (huc : IsCentral u) : u = 0 ∨ u = 1 := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Or.inl (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := hF u fun x => huc x
  have hcc : c * c = c :=
    (algebraMap ℂ S).injective (by rw [map_mul, ← hc, proj_mul_self hu])
  rcases mul_eq_zero.1 (show c * (c - 1) = 0 by rw [mul_sub, hcc, mul_one, sub_self]) with h | h
  · left; rw [hc, h, map_zero]
  · right; rw [hc, sub_eq_zero.1 h, map_one]

/-- **Comparability in an AW\*-factor**: for any projections `e, f`, `e ≾ f` or `f ≾ e`
(Berberian 13.12 with the only central projections `0, 1`; cf. Kaplansky Thm 5.6). -/
theorem sle_or_sle_of_isFactor (hS : IsAWStarAlgebra S) (hF : IsFactor S) {e f : S}
    (he : IsStarProjection e) (hf : IsStarProjection f) : SLE e f ∨ SLE f e := by
  obtain ⟨u, hu, huc, h1, h2⟩ := hasGC_of_isAWStarAlgebra hS e f he hf
  rcases eq_zero_or_eq_one_of_isFactor hF hu huc with rfl | rfl
  · right; simpa using h2
  · left; simpa using h1

end BaerStar

end DartLean
