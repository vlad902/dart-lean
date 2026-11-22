module

public import DartLean.Slop.Rings.R_35.Degree

@[expose] public section

namespace DartLean

/-! # Multiplying normal forms of `RING_000035` by words at a safe junction

The reduced words (no factor `sw, sx, uw, ux`) are a `ℚ`-basis of `R_35` (`R_35.Norm.psi`,
`R_35.Norm.phi`).  A product `U · W` of reduced words is reduced unless `U` ends in `s`/`u` and `W`
starts with `w`/`x`.  So multiplying an arbitrary `p` on the left by a reduced word `U` that does
not end in `s, u` just prefixes `U` to every word of the normal form of `p` (`psi_wd_mul`), and
symmetrically on the right (`psi_mul_wd`). -/

namespace R_35.Norm

open Finsupp

/-- The image in `R_35` of the word `W`. -/
noncomputable def wd (W : List (Fin 8)) : R_35 := R_35.mk (fw W)

@[simp] theorem wd_nil : wd [] = 1 := by simp [wd]

theorem fw_append (A B : List (Fin 8)) : fw (A ++ B) = fw A * fw B := by
  simp [fw, List.map_append, List.prod_append]

theorem wd_append (A B : List (Fin 8)) : wd (A ++ B) = wd A * wd B := by
  rw [wd, fw_append, map_mul]; rfl

theorem wd_cons (l : Fin 8) (W : List (Fin 8)) :
    wd (l :: W) = R_35.mk (R_35Free.g l) * wd W := by
  rw [wd, fw_cons, map_mul]; rfl

theorem psi_wd {W : List (Fin 8)} (h : Red W) : psi (wd W) = single W 1 := psi_fw h

theorem red_of_mem_support {p : R_35} {W : List (Fin 8)} (h : W ∈ (psi p).support) : Red W := by
  have hV := psi_mem_Vred p
  rw [Vred, Finsupp.mem_supported] at hV
  exact hV h

/-- The normal form, as a finite sum. -/
theorem eq_sum (p : R_35) : p = ∑ W ∈ (psi p).support, psi p W • wd W := by
  conv_lhs => rw [← phi_psi p]
  rw [phi, Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

theorem length_le_deg {p : R_35} {W : List (Fin 8)} (h : W ∈ (psi p).support) :
    W.length ≤ deg p := le_degM h

theorem mapDomain_eq_sum (f : List (Fin 8) → List (Fin 8)) (m : NM) :
    mapDomain f m = ∑ W ∈ m.support, m W • single (f W) 1 := by
  rw [mapDomain, Finsupp.sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [smul_single_one]

/-- Left multiplication by a reduced word `U` not ending in `s` or `u`. -/
theorem psi_wd_mul {U : List (Fin 8)} (hU : Red U) (hl : isL (lastLtr U) = false) (p : R_35) :
    psi (wd U * p) = mapDomain (U ++ ·) (psi p) := by
  conv_lhs => rw [eq_sum p]
  rw [Finset.mul_sum, map_sum, mapDomain_eq_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [mul_smul_comm, ← wd_append, map_smul, psi_wd]
  exact (Red_append U W).2 ⟨hU, red_of_mem_support hW, by simp [badPair, hl]⟩

/-- Right multiplication by a reduced word `V` not starting with `w` or `x`. -/
theorem psi_mul_wd {V : List (Fin 8)} (hV : Red V) (hr : isR (headLtr V) = false) (p : R_35) :
    psi (p * wd V) = mapDomain (· ++ V) (psi p) := by
  conv_lhs => rw [eq_sum p]
  rw [Finset.sum_mul, map_sum, mapDomain_eq_sum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [smul_mul_assoc, ← wd_append, map_smul, psi_wd]
  exact (Red_append W V).2 ⟨red_of_mem_support hW, hV, by simp [badPair, hr]⟩

theorem support_mapDomain_subset {f : List (Fin 8) → List (Fin 8)} {m : NM}
    {Z : List (Fin 8)} (hZ : Z ∈ (mapDomain f m).support) : ∃ W ∈ m.support, Z = f W := by
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hZ)
  exact ⟨W, hW, rfl⟩

/-- The words of `q · M · r` (with `M` reduced, not starting with `w, x` and not ending in
`s, u`) are concatenations `P ++ M ++ W` of words of `q` and of `r`. -/
theorem support_mul_wd_mul {M : List (Fin 8)} (hM0 : M ≠ []) (hM : Red M)
    (hh : isR (headLtr M) = false)
    (hl : isL (lastLtr M) = false) (q r : R_35) {Z : List (Fin 8)}
    (hZ : Z ∈ (psi (q * wd M * r)).support) :
    ∃ P ∈ (psi q).support, ∃ W ∈ (psi r).support, Z = P ++ M ++ W := by
  have hq : q * wd M * r = ∑ P ∈ (psi q).support, psi q P • (wd (P ++ M) * r) := by
    conv_lhs => rw [eq_sum q]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, wd_append, mul_assoc]
  rw [hq, map_sum] at hZ
  have hZ' := Finsupp.mem_support_iff.1 hZ
  rw [Finsupp.finsetSum_apply] at hZ'
  obtain ⟨P, hP, hZP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ'
  rw [map_smul, Finsupp.smul_apply] at hZP
  have hZP' : Z ∈ (psi (wd (P ++ M) * r)).support :=
    Finsupp.mem_support_iff.2 fun h0 => hZP (by rw [h0, smul_zero])
  have hPM : Red (P ++ M) :=
    (Red_append P M).2 ⟨red_of_mem_support hP, hM, by simp [badPair, hh]⟩
  have hlast : isL (lastLtr (P ++ M)) = false := by
    rcases List.eq_nil_or_concat M with rfl | ⟨L, b, rfl⟩
    · exact absurd rfl hM0
    · rw [List.concat_eq_append] at hl ⊢
      rw [← List.append_assoc]
      have h1 : ∀ A : List (Fin 8), lastLtr (A ++ [b]) = b := by
        intro A
        induction A with
        | nil => rfl
        | cons a A ih => rw [List.cons_append, lastLtr_cons (by simp), ih]
      rw [h1]
      rw [h1] at hl
      exact hl
  rw [psi_wd_mul hPM hlast] at hZP'
  obtain ⟨W, hW, rfl⟩ := support_mapDomain_subset hZP'
  exact ⟨P, hP, W, hW, rfl⟩

end R_35.Norm

end DartLean
