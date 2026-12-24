module

public import DartLean.Slop.RingTheorems.T_102367.Patch
public import DartLean.Slop.RingTheorems.T_102367.Corners
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.Localization.OreStructureTheorems

@[expose] public section

/-! # Left FPF and right quasi-continuous imply right Ore

DaRT orientation: `P_79.left ∧ P_109.right → P_94.right`. We prove the mirror
`P_79.right ∧ P_109.left → P_94.left` and pass to `Rᵐᵒᵖ`.

Proof sketch (mirror). Let `s` be regular and `C = {c | c b ∈ R s}`; we need a regular `c ∈ C`.

1. The right hull `H` detects zero right annihilators (`exists_rightHull_ker`). In particular `R` is
   Dedekind finite, and `ker H` contains no nonzero idempotent.
2. Write `R = D ⊕ P` as left modules with `D` square free, `P` quasi-injective and `D`, `P`
   orthogonal (`QCTypes.exists_decomp`). This gives ring maps `g : R → S` (at `D`) and `p` (at `P`),
   with `S` strongly regular, which together detect zero left annihilators
   (`T_102367/Corners.lean`).
3. Let `P = R e`. Right multiplication by `s` is an automorphism of the left hull of `R`, and `R` is
   `P`-injective, so `e b ∈ R s`. Thus `e ∈ C`, and `p e = 1`, `g e = 0`.
4. The FPF trace of the Ore graph gives an element of `C` that is a unit in `S`. Patching over the
   central idempotents of `H` gives `c ∈ C` with `H c`, `g c` units and `p c = 1`
   (`T_102367/Patch.lean`). This uses that `p` kills `ker H`.

No published source is known; the proof is this project's own. The decomposition in step 2 is
Mohamed–Müller, *Continuous and Discrete Modules* (LMS Lecture Notes 147, 1990), Prop. 2.35 and
Thm 2.37.
-/

namespace DartLean

open QCCrossedOre CrossedFPFOre QuasiContIC QCTypes

universe u

variable {R : Type u} [Ring R]

/-- **Mirror form.** A right FPF, left quasi-continuous ring is left Ore. -/
theorem T_102367_mirror : P_79.right R ∧ P_109.left R → P_94.left R := by
  rintro ⟨h79, h109⟩
  apply PIROre.P_94_left_of_forall_exists
  intro b s hs
  have hsL := (mem_nonZeroDivisors_iff.mp hs).2
  have hQC : IsQC R R := isQC_of_P_109 h109
  obtain ⟨H, hcl, hH, -⟩ := BilateralFPF.exists_rightHull_ker h79
  have hN (h : R) (hh : H.hom h = 0) (hi : IsIdempotentElem h) : h = 0 :=
    (hH (1 - h)).mp (by rw [map_sub, map_one, hh, sub_zero]; exact isUnit_one) h
      (by rw [sub_mul, one_mul, hi.eq, sub_self])
  have hdf : IsDedekindFiniteMonoid R := ⟨fun {x y} hxy => by
    have hu : IsUnit (H.hom y) := (hH y).mpr fun z hz => by
      rw [← one_mul z, ← hxy, mul_assoc, hz, mul_zero]
    have h1 : H.hom (y * x) = 1 := hu.mul_left_inj.mp (by
      rw [← map_mul, mul_assoc, hxy, mul_one, one_mul])
    refine (sub_eq_zero.mp (hN (1 - y * x) (by rw [map_sub, map_one, h1, sub_self]) ?_)).symm
    exact IsIdempotentElem.one_sub (by
      change y * x * (y * x) = y * x
      rw [mul_assoc, ← mul_assoc x, hxy, one_mul])⟩
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) D
  obtain ⟨E', _, _, ι', hι'⟩ := exists_isInjectiveHull (R := R) P
  let g := QCNonIBN.ψ hd.compl hι hd.orth
  let p := QCNonIBN.ψ hd.compl.symm hι' (orth_symm hd.orth)
  obtain ⟨e, heP, he1, he, he0⟩ := exists_projection hd.compl
  have hge : g e = 0 := by
    have h : QCNonIBN.g hd.compl e = QCNonIBN.g hd.compl 0 := LinearMap.ext fun x => by
      change D.projectionOnto P hd.compl ((x : R) * e) = D.projectionOnto P hd.compl ((x : R) * 0)
      rw [he0 x x.property, mul_zero]
    calc g e = g 0 := by
          change MulOpposite.op _ = MulOpposite.op _
          rw [h]
      _ = 0 := map_zero g
  have hpe : p e = 1 := by
    have h : QCNonIBN.g hd.compl.symm e = QCNonIBN.g hd.compl.symm 1 := LinearMap.ext fun x => by
      change P.projectionOnto D hd.compl.symm ((x : R) * e) =
        P.projectionOnto D hd.compl.symm ((x : R) * 1)
      rw [he x x.property, mul_one]
    calc p e = p 1 := by
          change MulOpposite.op _ = MulOpposite.op _
          rw [h]
      _ = 1 := map_one p
  obtain ⟨c, hcC, hcH, hcg, hcp⟩ := exists_colon_units h79 H hcl hH (P_12_target hι hd.sqFree) g
    (exists_lift_idem hd.compl hι hd.orth hQC) p
    (fun z hz => ψ_eq_zero hd.compl.symm hι' (orth_symm hd.orth) hd.qi (TwoSidedIdeal.ker H.hom)
      (fun h hh => hN h ((TwoSidedIdeal.mem_ker _).mp hh)) ((TwoSidedIdeal.mem_ker _).mpr hz))
    hs (isUnit_ψ hd.compl hι hd.orth hd.sqFree hsL)
    (mem_colon.mpr (exists_mul_eq hQC hd hdf hsL b heP)) hge hpe
  refine ⟨c, mem_nonZeroDivisors_iff.mpr ⟨(hH c).mp hcH, fun x hx => ?_⟩, mem_colon.mp hcC⟩
  by_contra hx0
  rcases hd.inf_ne_bot (Z := Submodule.span R {x})
    (fun h => hx0 (Submodule.span_singleton_eq_bot.mp h)) with h | h
  all_goals
    obtain ⟨y, ⟨hy, hyS⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hrx : r * x * c = 0 := by rw [mul_assoc, hx, mul_zero]
  · exact hy0 (eq_zero_of_isUnit_ψ hd.compl hι hd.orth hcg hyS hrx)
  · exact hy0 (eq_zero_of_isUnit_ψ hd.compl.symm hι' (orth_symm hd.orth)
      (show IsUnit (p c) from hcp ▸ isUnit_one) hyS hrx)

/-- **DaRT orientation.** A left FPF, right quasi-continuous ring is right Ore. -/
@[dart_ring_theorem]
theorem T_102367 : P_79.left R ∧ P_109.right R → P_94.right R :=
  fun ⟨hl, hr⟩ => T_102367_mirror (R := Rᵐᵒᵖ) ⟨P_79.well_defined (RingEquiv.opOp R) hl, hr⟩

end DartLean
