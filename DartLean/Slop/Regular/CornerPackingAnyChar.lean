module

public import DartLean.Slop.Regular.CentralRankPacking
public import DartLean.Slop.RingProperties.P_14.Meta
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleRing.Field

/-! # Characteristic-uniform corner rank packing

This file generalizes corner rank packing (`DartLean.Slop.Regular.CentralRankPacking`) from rings
over a central characteristic-zero field to **any simple von Neumann regular ring `R`** with a
pseudo-rank function `N`, handling both characteristic `0` and prime characteristic `p > 0`
(characteristic-uniform corner packing via matrix pencil tests).

## Overview

1. **Matrix extension of a pseudo-rank function (`matrixRank`)**:
   Any pseudo-rank function `N` on a von Neumann regular ring `R` extends to a normalized
   pseudo-rank function `ρ_k` on `Matrix (Fin k) (Fin k) R` (`0 < k`) satisfying
   `ρ_k (Matrix.single i j x) = N x / k` and `ρ_k (Matrix.diagonal fun _ => x) = N x`.
   We construct this first for `2 × 2` matrices via the canonical left-submodule dimension
   `dim2 P = idealRank (P.map π₀) + idealRank (P.comap ι₁)` on `Fin 2 → R`, iterate to
   `2^k × 2^k` matrices, and take the `k × k` top-left corner.

2. **Characteristic `0` (`ringChar (Subring.center R) = 0`)**:
   The center `Z(R)` of a simple ring is a field (`IsSimpleRing.isField_center`), which acts
   centrally on the corner `g R g`. `CentralRankPacking.exists_packing_in_matrix_base` applies
   directly with `k = 1`.

3. **Prime characteristic `p > 0` (`Nat.Prime (ringChar (Subring.center R))`)**:
   Given `r`-separated infinite `E ⊆ R` and an `m`-fold matrix-unit decomposition for `g ≤ h` with
   `N g = 1 / m`, set `L = ⌈4 * m / r⌉₊ + 1` and `k = Nat.log 2 (L + 1) + 1` so `L ≤ p^k - 1`.
   Inside `D = G_k.Corner ⊆ Matrix (Fin k) (Fin k) R` (with `G_k = diag(g)`), embed
   `F = GaloisField p k` over `ZMod p` via `Algebra.leftMulMatrix`, and pass to the centralizer
   `D' = Subring.centralizer (Set.range ι_F)`. Then `F` is central in `D'`, `D'` is von Neumann
   regular (by averaging inner inverses over `Fˣ`, whose cardinality `p^k - 1 ≡ -1 (mod p)`), and
   diagonal matrices `diag(b i * X * a j)` lie in `D'`. Applying `CentralRankPacking`'s pencil
   residual bound in `(D', ρ_D', F)` and matrix cuts in `Matrix (Fin k) (Fin k) R`, then extracting
   a `g R g`-entry via subadditivity over the `k²` matrix units, yields a packing in `g R g` (hence
   in `h R h`) of the same cardinality `#E` and separation `(r / (8 * k)) * (1 / (m * N h))`.
-/

@[expose] public section

namespace DartLean.CornerPacking

universe u

/-! ## Section 1: Matrix extension of a pseudo-rank function on a regular ring -/

section MatrixExtension

open scoped Matrix

variable {S : Type u} [Ring S]

/-- Rank of a finitely generated left ideal in a von Neumann regular ring, defined via any
idempotent generator. -/
private noncomputable def idealRank (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (I : Ideal S) (hI : I.FG) : ℝ :=
  M (exists_isIdempotentElem_span_eq_of_fg hreg I hI).choose

private theorem idealRank_span_singleton (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (a : S) (hfg : (Ideal.span ({a} : Set S)).FG) :
    idealRank hreg M (Ideal.span {a}) hfg = M a := by
  unfold idealRank
  set f := (exists_isIdempotentElem_span_eq_of_fg hreg (Ideal.span {a}) hfg).choose
  have hf_eq : (Ideal.span ({a} : Set S) : Ideal S) = Ideal.span {f} :=
    (exists_isIdempotentElem_span_eq_of_fg hreg (Ideal.span {a}) hfg).choose_spec.2
  have ha_mem : a ∈ (Ideal.span ({f} : Set S) : Ideal S) := by
    rw [← hf_eq]; exact Ideal.subset_span rfl
  have hf_mem : f ∈ (Ideal.span ({a} : Set S) : Ideal S) := by
    rw [hf_eq]; exact Ideal.subset_span rfl
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ha_mem
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hf_mem
  exact le_antisymm (ht ▸ M.mul_le_right t a) (hr ▸ M.mul_le_right r f)

private theorem idealRank_nonneg (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (I : Ideal S) (hI : I.FG) : 0 ≤ idealRank hreg M I hI :=
  M.nonneg _

private theorem idealRank_bot (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (hfg : (⊥ : Ideal S).FG) : idealRank hreg M ⊥ hfg = 0 := by
  have hbot : (⊥ : Ideal S) = Ideal.span ({(0 : S)} : Set S) := by simp
  have hfg' : (Ideal.span ({(0 : S)} : Set S)).FG := hbot ▸ hfg
  have hc : idealRank hreg M ⊥ hfg = idealRank hreg M (Ideal.span {0}) hfg' := by congr 1
  rw [hc, idealRank_span_singleton hreg M 0 hfg', M.map_zero]

private theorem idealRank_top (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (hfg : (⊤ : Ideal S).FG) : idealRank hreg M ⊤ hfg = 1 := by
  have htop : (⊤ : Ideal S) = Ideal.span ({(1 : S)} : Set S) := by simp
  have hfg' : (Ideal.span ({(1 : S)} : Set S)).FG := htop ▸ hfg
  have hc : idealRank hreg M ⊤ hfg = idealRank hreg M (Ideal.span {1}) hfg' := by congr 1
  rw [hc, idealRank_span_singleton hreg M 1 hfg', M.map_one]

private theorem idealRank_mono (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {I J : Ideal S} (hI : I.FG) (hJ : J.FG) (hIJ : I ≤ J) :
    idealRank hreg M I hI ≤ idealRank hreg M J hJ := by
  unfold idealRank
  set e := (exists_isIdempotentElem_span_eq_of_fg hreg I hI).choose
  set f := (exists_isIdempotentElem_span_eq_of_fg hreg J hJ).choose
  have hIe : I = Ideal.span {e} := (exists_isIdempotentElem_span_eq_of_fg hreg I hI).choose_spec.2
  have hJf : J = Ideal.span {f} := (exists_isIdempotentElem_span_eq_of_fg hreg J hJ).choose_spec.2
  have heJ : e ∈ (Ideal.span ({f} : Set S) : Ideal S) := by
    rw [← hJf]; exact hIJ (by rw [hIe]; exact Ideal.subset_span rfl)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp heJ
  exact hr ▸ M.mul_le_right r f

private theorem idealRank_le_of_surjective (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {I J : Ideal S} (hI : I.FG) (hJ : J.FG) (f : I →ₗ[S] J) (hf : Function.Surjective f) :
    idealRank hreg M J hJ ≤ idealRank hreg M I hI := by
  unfold idealRank
  set e := (exists_isIdempotentElem_span_eq_of_fg hreg I hI).choose
  set d := (exists_isIdempotentElem_span_eq_of_fg hreg J hJ).choose
  have he_spec := (exists_isIdempotentElem_span_eq_of_fg hreg I hI).choose_spec
  have hd_spec := (exists_isIdempotentElem_span_eq_of_fg hreg J hJ).choose_spec
  have heI : e ∈ I := by rw [he_spec.2]; exact Ideal.subset_span rfl
  have hdJ : d ∈ J := by rw [hd_spec.2]; exact Ideal.subset_span rfl
  obtain ⟨x, hx⟩ := hf ⟨d, hdJ⟩
  have hx_mem : x.val ∈ (Ideal.span ({e} : Set S) : Ideal S) := he_spec.2 ▸ x.property
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx_mem
  have hx_eq : x = r • (⟨e, heI⟩ : I) := Subtype.ext hr.symm
  have he_smul : e • (⟨e, heI⟩ : I) = ⟨e, heI⟩ := Subtype.ext he_spec.1.eq
  have hfe : (f ⟨e, heI⟩).val = e * (f ⟨e, heI⟩).val := by
    have h1 := congrArg f he_smul
    rw [LinearMap.map_smul] at h1
    exact (congrArg Subtype.val h1).symm
  have hd_eq : d = r * (e * (f ⟨e, heI⟩).val) := by
    have h1 := congrArg Subtype.val hx
    rw [hx_eq, LinearMap.map_smul] at h1
    change r * (f ⟨e, heI⟩).val = d at h1
    rw [← h1, ← hfe]
  rw [hd_eq]
  exact (M.mul_le_right r _).trans (M.mul_le_left e _)

/-- Modular inclusion-exclusion for finitely generated left ideals in a von Neumann regular ring. -/
private theorem idealRank_sup_add_inf (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {I J : Ideal S} (hI : I.FG) (hJ : J.FG) :
    ∃ hinf : (I ⊓ J).FG,
      idealRank hreg M (I ⊔ J) (Submodule.FG.sup hI hJ) + idealRank hreg M (I ⊓ J) hinf =
        idealRank hreg M I hI + idealRank hreg M J hJ := by
  obtain ⟨e, he, hIe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg I hI
  obtain ⟨f, hf, hJf⟩ := exists_isIdempotentElem_span_eq_of_fg hreg J hJ
  let u := f * (1 - e)
  obtain ⟨w₀, hw₀⟩ := hreg u
  let w := (1 - e) * w₀ * f
  have h1e : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
  have huw : u * w * u = u := by
    calc
      u * w * u = (f * ((1 - e) * (1 - e))) * w₀ * ((f * f) * (1 - e)) := by
        dsimp only [u, w]; noncomm_ring
      _ = u * w₀ * u := by rw [h1e, hf.eq]
      _ = u := hw₀.symm
  have hwu_idem : IsIdempotentElem (w * u) := by
    change w * u * (w * u) = w * u
    rw [show w * u * (w * u) = w * (u * w * u) by noncomm_ring, huw]
  have h1e_wu : (1 - e) * (w * u) = w * u := by
    calc
      (1 - e) * (w * u) = ((1 - e) * (1 - e)) * (w₀ * f * u) := by dsimp only [w]; noncomm_ring
      _ = w * u := by rw [h1e]; dsimp only [w]; noncomm_ring
  have hwu_1e : (w * u) * (1 - e) = w * u := by
    calc
      w * u * (1 - e) = w * f * ((1 - e) * (1 - e)) := by dsimp only [u]; noncomm_ring
      _ = w * u := by rw [h1e]; dsimp only [u]; noncomm_ring
  have he_wu : e * (w * u) = 0 := by
    rw [← h1e_wu, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
  have hwu_e : (w * u) * e = 0 := by
    rw [← hwu_1e, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  let g := e + w * u
  have hg : IsIdempotentElem g :=
    he.add hwu_idem (by rw [he_wu, hwu_e, add_zero])
  have hsup : I ⊔ J = Ideal.span {g} := by
    rw [hIe, hJf]
    apply le_antisymm
    · rw [sup_le_iff, Ideal.span_le, Ideal.span_le, Set.singleton_subset_iff,
        Set.singleton_subset_iff]
      refine ⟨Ideal.mem_span_singleton'.mpr ⟨e, ?_⟩, Ideal.mem_span_singleton'.mpr ⟨f, ?_⟩⟩
      · change e * (e + w * u) = e
        rw [mul_add, he.eq, he_wu, add_zero]
      · change f * (e + w * u) = f
        have hfwu : f * (w * u) = u := by
          calc
            f * (w * u) = (f * (1 - e)) * w₀ * ((f * f) * (1 - e)) := by
              dsimp only [w, u]; noncomm_ring
            _ = u * w₀ * u := by rw [hf.eq]
            _ = u := hw₀.symm
        rw [mul_add, hfwu]
        dsimp only [u]
        rw [mul_sub, mul_one]
        abel
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have heS : e ∈ Ideal.span ({e} : Set S) ⊔ Ideal.span ({f} : Set S) :=
        Submodule.mem_sup_left (Ideal.subset_span rfl)
      have hfS : f ∈ Ideal.span ({e} : Set S) ⊔ Ideal.span ({f} : Set S) :=
        Submodule.mem_sup_right (Ideal.subset_span rfl)
      have huS : u ∈ Ideal.span ({e} : Set S) ⊔ Ideal.span ({f} : Set S) := by
        dsimp only [u]
        rw [mul_sub, mul_one]
        exact Submodule.sub_mem _ hfS (Submodule.smul_mem _ f heS)
      exact Submodule.add_mem _ heS (Submodule.smul_mem _ w huS)
  let p := u * w
  have hp : IsIdempotentElem p := by
    change u * w * (u * w) = u * w
    rw [← mul_assoc, huw]
  have hfp : f * p = p := by
    calc
      f * p = (f * f) * ((1 - e) * w) := by dsimp only [p, u]; noncomm_ring
      _ = p := by rw [hf.eq]; dsimp only [p, u]; noncomm_ring
  have hpf : p * f = p := by
    calc
      p * f = u * (1 - e) * w₀ * (f * f) := by dsimp only [p, w]; noncomm_ring
      _ = p := by rw [hf.eq]; dsimp only [p, w]; noncomm_ring
  let q := f - p
  have hq : IsIdempotentElem q := by
    change (f - p) * (f - p) = f - p
    rw [mul_sub, sub_mul, sub_mul, hf.eq, hp.eq, hfp, hpf]
    abel
  have hqe : q * e = q := by
    have hq1e : q * (1 - e) = 0 := by
      calc
        q * (1 - e) = u - (f * ((1 - e) * (1 - e))) * w₀ * (f * (1 - e)) := by
          dsimp only [q, p, u, w]; noncomm_ring
        _ = u - u * w₀ * u := by rw [h1e]
        _ = 0 := by rw [← hw₀, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at hq1e
    exact hq1e.symm
  have hqf : q * f = q := by dsimp only [q]; rw [sub_mul, hf.eq, hpf]
  have hinf : I ⊓ J = Ideal.span {q} := by
    rw [hIe, hJf]
    apply le_antisymm
    · intro x ⟨hxI, hxJ⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxI
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hxJ
      have hxf : r * e * f = r * e := by rw [← ht, mul_assoc, hf.eq]
      have hxp : r * e * p = 0 := by
        calc
          r * e * p = (r * e * f) * (1 - e) * w := by dsimp only [p, u]; noncomm_ring
          _ = r * (e * (1 - e)) * w := by rw [hxf]; noncomm_ring
          _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨r * e, by
        dsimp only [q]; rw [mul_sub, hxf, hxp, sub_zero]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton'.mpr ⟨q, hqe⟩, Ideal.mem_span_singleton'.mpr ⟨q, hqf⟩⟩
  have hinf_fg : (I ⊓ J).FG := by rw [hinf]; exact Submodule.fg_span_singleton q
  refine ⟨hinf_fg, ?_⟩
  have hMI : idealRank hreg M I hI = M e := by
    have hc : idealRank hreg M I hI = idealRank hreg M (Ideal.span {e}) (hIe ▸ hI) := by congr 1
    rw [hc, idealRank_span_singleton]
  have hMJ : idealRank hreg M J hJ = M f := by
    have hc : idealRank hreg M J hJ = idealRank hreg M (Ideal.span {f}) (hJf ▸ hJ) := by congr 1
    rw [hc, idealRank_span_singleton]
  have hMsup : idealRank hreg M (I ⊔ J) (Submodule.FG.sup hI hJ) = M g := by
    have hc : idealRank hreg M (I ⊔ J) (Submodule.FG.sup hI hJ) =
        idealRank hreg M (Ideal.span {g}) (hsup ▸ Submodule.FG.sup hI hJ) := by congr 1
    rw [hc, idealRank_span_singleton]
  have hMinf : idealRank hreg M (I ⊓ J) hinf_fg = M q := by
    have hc : idealRank hreg M (I ⊓ J) hinf_fg =
        idealRank hreg M (Ideal.span {q}) (hinf ▸ hinf_fg) := by congr 1
    rw [hc, idealRank_span_singleton]
  have hMg : M g = M e + M (w * u) := M.add_of_orthogonal he hwu_idem he_wu hwu_e
  have hMq : M q = M f - M p := M.sub_of_le hp hf hpf hfp
  have hMwu : M (w * u) = M u :=
    le_antisymm (M.mul_le_right w u) (by
      have h : u = u * (w * u) := by rw [← mul_assoc]; exact huw.symm
      calc M u = M (u * (w * u)) := congrArg M h
        _ ≤ M (w * u) := M.mul_le_right u (w * u))
  have hMp : M p = M u :=
    le_antisymm (M.mul_le_left u w) (huw ▸ M.mul_le_left (u * w) u)
  rw [hMI, hMJ, hMsup, hMinf, hMg, hMq, hMwu, hMp]
  linarith

/-- Left `S`-linear projection onto coordinate `0` of `Fin 2 → S`. -/
private def proj0 : (Fin 2 → S) →ₗ[S] S := LinearMap.proj 0

/-- Left `S`-linear inclusion into coordinate `1` of `Fin 2 → S`. -/
private def incl1 : S →ₗ[S] (Fin 2 → S) := LinearMap.single S (fun _ : Fin 2 => S) 1

private theorem comap_incl1_fg (hreg : IsVonNeumannRegular S) (P : Submodule S (Fin 2 → S))
    (hP : P.FG) : (P.comap (incl1 (S := S))).FG := by
  obtain ⟨e, he, hPe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (P.map proj0) (hP.map proj0)
  have he_mem : e ∈ P.map proj0 := by rw [hPe]; exact Ideal.subset_span rfl
  obtain ⟨v₀, hv₀P, hv₀0⟩ := Submodule.mem_map.mp he_mem
  let v : Fin 2 → S := e • v₀
  have hvP : v ∈ P := P.smul_mem e hv₀P
  have hv0 : v 0 = e := by change e * v₀ 0 = e; rw [show v₀ 0 = e from hv₀0, he.eq]
  let ψ : (Fin 2 → S) →ₗ[S] S :=
    { toFun := fun w => w 1 - w 0 * v 1
      map_add' := fun x y => by simp only [Pi.add_apply, add_mul]; abel
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_assoc] }
  have hker_eq : P.comap (incl1 (S := S)) = P.map ψ := by
    apply le_antisymm
    · intro s hs
      refine Submodule.mem_map.mpr ⟨incl1 s, hs, ?_⟩
      change (incl1 s) 1 - (incl1 s) 0 * v 1 = s
      simp [incl1]
    · intro s hs
      obtain ⟨w, hwP, rfl⟩ := Submodule.mem_map.mp hs
      have hw0_mem : w 0 ∈ (Ideal.span ({e} : Set S) : Ideal S) := by
        rw [← hPe]; exact Submodule.mem_map.mpr ⟨w, hwP, rfl⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hw0_mem
      have hw0e : w 0 * e = w 0 := by rw [← hr, mul_assoc, he.eq]
      have hdiff : w - w 0 • v = incl1 (ψ w) := by
        ext i
        fin_cases i
        · change w 0 - w 0 * v 0 = (incl1 (ψ w)) 0
          rw [hv0, hw0e, sub_self]; simp [incl1]
        · change w 1 - w 0 * v 1 = (incl1 (ψ w)) 1
          simp [incl1, ψ]
      change incl1 (ψ w) ∈ P
      rw [← hdiff]
      exact P.sub_mem hwP (P.smul_mem (w 0) hvP)
  rw [hker_eq]
  exact hP.map ψ

/-- Canonical dimension of a finitely generated left `S`-submodule of `Fin 2 → S`. -/
private noncomputable def dim2 (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (P : Submodule S (Fin 2 → S)) (hP : P.FG) : ℝ :=
  idealRank hreg M (P.map proj0) (hP.map proj0) +
    idealRank hreg M (P.comap incl1) (comap_incl1_fg hreg P hP)

private theorem dim2_nonneg (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (P : Submodule S (Fin 2 → S)) (hP : P.FG) : 0 ≤ dim2 hreg M P hP :=
  add_nonneg (idealRank_nonneg _ _ _ _) (idealRank_nonneg _ _ _ _)

private theorem dim2_mono (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {P Q : Submodule S (Fin 2 → S)} (hP : P.FG) (hQ : Q.FG) (hPQ : P ≤ Q) :
    dim2 hreg M P hP ≤ dim2 hreg M Q hQ :=
  add_le_add (idealRank_mono _ _ _ _ (Submodule.map_mono hPQ))
    (idealRank_mono _ _ _ _ (Submodule.comap_mono hPQ))

private theorem dim2_top (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (htop : (⊤ : Submodule S (Fin 2 → S)).FG) : dim2 hreg M ⊤ htop = 2 := by
  unfold dim2
  have h1 : (⊤ : Submodule S (Fin 2 → S)).map proj0 = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    intro s; exact ⟨![s, 0], rfl⟩
  have h2 : (⊤ : Submodule S (Fin 2 → S)).comap incl1 = ⊤ := by simp
  have hc1 : idealRank hreg M ((⊤ : Submodule S (Fin 2 → S)).map proj0) (htop.map proj0) =
      idealRank hreg M ⊤ (h1 ▸ htop.map proj0) := by congr 1
  have hc2 : idealRank hreg M ((⊤ : Submodule S (Fin 2 → S)).comap incl1)
      (comap_incl1_fg hreg ⊤ htop) =
      idealRank hreg M ⊤ (h2 ▸ comap_incl1_fg hreg ⊤ htop) := by congr 1
  rw [hc1, hc2, idealRank_top]
  norm_num

/-- Additivity of `dim2` on internal direct sums in `Fin 2 → S`. -/
private theorem dim2_sup_of_disjoint (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {P Q : Submodule S (Fin 2 → S)} (hP : P.FG) (hQ : Q.FG) (hd : P ⊓ Q = ⊥) :
    dim2 hreg M (P ⊔ Q) (Submodule.FG.sup hP hQ) = dim2 hreg M P hP + dim2 hreg M Q hQ := by
  unfold dim2
  set IP := P.map proj0
  set IQ := Q.map proj0
  set KP := P.comap incl1
  set KQ := Q.comap incl1
  set KPQ := (P ⊔ Q).comap incl1
  have hIP : IP.FG := hP.map proj0
  have hIQ : IQ.FG := hQ.map proj0
  have hKP : KP.FG := comap_incl1_fg hreg P hP
  have hKQ : KQ.FG := comap_incl1_fg hreg Q hQ
  have hKPQ : KPQ.FG := comap_incl1_fg hreg (P ⊔ Q) (Submodule.FG.sup hP hQ)
  have hmap_sup : (P ⊔ Q).map proj0 = IP ⊔ IQ := Submodule.map_sup _ _ _
  have hc_sup : idealRank hreg M ((P ⊔ Q).map proj0) ((Submodule.FG.sup hP hQ).map proj0) =
      idealRank hreg M (IP ⊔ IQ) (Submodule.FG.sup hIP hIQ) := by congr 1
  obtain ⟨hIinf_fg, hIie⟩ := idealRank_sup_add_inf hreg M hIP hIQ
  have hKdisj : KP ⊓ KQ = ⊥ := by
    rw [eq_bot_iff]
    intro s ⟨hsP, hsQ⟩
    have hmem : incl1 s ∈ P ⊓ Q := ⟨hsP, hsQ⟩
    rw [hd, Submodule.mem_bot] at hmem
    have := congrFun hmem 1
    simpa [incl1] using this
  obtain ⟨hKinf_fg, hKie⟩ := idealRank_sup_add_inf hreg M hKP hKQ
  have hKinf_zero : idealRank hreg M (KP ⊓ KQ) hKinf_fg = 0 := by
    have hc : idealRank hreg M (KP ⊓ KQ) hKinf_fg =
        idealRank hreg M ⊥ (hKdisj ▸ hKinf_fg) := by congr 1
    rw [hc, idealRank_bot]
  have hKsup_le : KP ⊔ KQ ≤ KPQ :=
    sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)
  -- Split `KP ⊔ KQ ≤ KPQ` as `(KP ⊔ KQ) ⊕ B = KPQ` via idempotent generators
  obtain ⟨e, he, hKPQe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg KPQ hKPQ
  obtain ⟨f₀, hf₀, hKsupf₀⟩ :=
    exists_isIdempotentElem_span_eq_of_fg hreg (KP ⊔ KQ) (Submodule.FG.sup hKP hKQ)
  have hf₀_mem : f₀ ∈ (Ideal.span ({e} : Set S) : Ideal S) := by
    rw [← hKPQe]; exact hKsup_le (by rw [hKsupf₀]; exact Ideal.subset_span rfl)
  obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton'.mp hf₀_mem
  have hf₀e : f₀ * e = f₀ := by rw [← hr₀, mul_assoc, he.eq]
  let f := e * f₀
  have hf : IsIdempotentElem f := by
    change e * f₀ * (e * f₀) = e * f₀
    rw [mul_assoc e f₀, ← mul_assoc f₀ e, hf₀e, hf₀.eq]
  have hef : e * f = f := by dsimp only [f]; rw [← mul_assoc, he.eq]
  have hfe : f * e = f := by dsimp only [f]; rw [mul_assoc, hf₀e]
  have hKsupf : KP ⊔ KQ = Ideal.span {f} := by
    rw [hKsupf₀]
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨f₀, by
        dsimp only [f]; rw [← mul_assoc, hf₀e, hf₀.eq]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨e, rfl⟩
  let b := e - f
  have hb : IsIdempotentElem b := by
    change (e - f) * (e - f) = e - f
    rw [mul_sub, sub_mul, sub_mul, he.eq, hf.eq, hef, hfe]
    abel
  let B : Ideal S := Ideal.span {b}
  have hB_fg : B.FG := Submodule.fg_span_singleton b
  have hM_KPQ : idealRank hreg M KPQ hKPQ =
      idealRank hreg M (KP ⊔ KQ) (Submodule.FG.sup hKP hKQ) + idealRank hreg M B hB_fg := by
    have hc1 : idealRank hreg M KPQ hKPQ =
        idealRank hreg M (Ideal.span {e}) (hKPQe ▸ hKPQ) := by congr 1
    have hc2 : idealRank hreg M (KP ⊔ KQ) (Submodule.FG.sup hKP hKQ) =
        idealRank hreg M (Ideal.span {f}) (hKsupf ▸ Submodule.FG.sup hKP hKQ) := by congr 1
    rw [hc1, hc2, idealRank_span_singleton, idealRank_span_singleton, idealRank_span_singleton]
    have hbf : b * f = 0 := by dsimp only [b]; rw [sub_mul, hef, hf.eq, sub_self]
    have hfb : f * b = 0 := by dsimp only [b]; rw [mul_sub, hfe, hf.eq, sub_self]
    have := M.add_of_orthogonal hf hb hfb hbf
    rw [show f + b = e by dsimp only [b]; abel] at this
    exact this
  -- Build the linear equivalence `P × Q ≃ₗ[S] ↥(P ⊔ Q)`
  let addMap : (P × Q) →ₗ[S] ↥(P ⊔ Q) :=
    { toFun := fun pq => ⟨pq.1.val + pq.2.val, Submodule.add_mem _ (Submodule.mem_sup_left pq.1.property)
        (Submodule.mem_sup_right pq.2.property)⟩
      map_add' := fun x y => Subtype.ext (by
        change (x.1.val + y.1.val) + (x.2.val + y.2.val) = (x.1.val + x.2.val) + (y.1.val + y.2.val)
        abel)
      map_smul' := fun r x => Subtype.ext (by
        change r • x.1.val + r • x.2.val = r • (x.1.val + x.2.val)
        rw [smul_add]) }
  have hadd_inj : Function.Injective addMap := by
    intro x y hxy
    have hval : x.1.val + x.2.val = y.1.val + y.2.val := congrArg Subtype.val hxy
    have hdiff : x.1.val - y.1.val = y.2.val - x.2.val := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm y.2.val]; exact hval
    have hmem : x.1.val - y.1.val ∈ P ⊓ Q :=
      ⟨P.sub_mem x.1.property y.1.property, hdiff ▸ Q.sub_mem y.2.property x.2.property⟩
    rw [hd, Submodule.mem_bot, sub_eq_zero] at hmem
    have hmem2 : y.2.val - x.2.val = 0 := by rw [← hdiff, hmem, sub_self]
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext (sub_eq_zero.mp hmem2).symm)
  have hadd_surj : Function.Surjective addMap := by
    intro ⟨w, hw⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hw
    exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
  let splitEquiv : (P × Q) ≃ₗ[S] ↥(P ⊔ Q) :=
    LinearEquiv.ofBijective addMap ⟨hadd_inj, hadd_surj⟩
  -- Map `φ : KPQ →ₗ[S] ↥(IP ⊓ IQ)` sending `s` (with `incl1 s = p + q`) to `p 0`
  have hφ_mem : ∀ s : KPQ, ((splitEquiv.symm ⟨incl1 s.val, s.property⟩).1.val) 0 ∈ IP ⊓ IQ := by
    intro s
    set pq := splitEquiv.symm ⟨incl1 s.val, s.property⟩
    have hsum : pq.1.val + pq.2.val = incl1 s.val :=
      congrArg Subtype.val (splitEquiv.apply_symm_apply ⟨incl1 s.val, s.property⟩)
    have h0 : pq.1.val 0 + pq.2.val 0 = 0 := by
      have := congrFun hsum 0
      simpa [incl1] using this
    have hp0 : pq.1.val 0 ∈ IP := Submodule.mem_map.mpr ⟨pq.1.val, pq.1.property, rfl⟩
    have hq0 : pq.1.val 0 ∈ IQ := by
      have hneg : pq.1.val 0 = (-pq.2.val) 0 := by
        simp [eq_neg_of_add_eq_zero_left h0]
      rw [hneg]
      exact Submodule.mem_map.mpr ⟨-pq.2.val, Q.neg_mem pq.2.property, rfl⟩
    exact ⟨hp0, hq0⟩
  let φ : KPQ →ₗ[S] ↥(IP ⊓ IQ) :=
    { toFun := fun s => ⟨((splitEquiv.symm ⟨incl1 s.val, s.property⟩).1.val) 0, hφ_mem s⟩
      map_add' := fun x y => Subtype.ext (by
        have h1 : (⟨incl1 (x.val + y.val), (KPQ.add_mem x.property y.property)⟩ : ↥(P ⊔ Q)) =
            ⟨incl1 x.val, x.property⟩ + ⟨incl1 y.val, y.property⟩ := Subtype.ext (map_add incl1 _ _)
        change ((splitEquiv.symm ⟨incl1 (x.val + y.val), _⟩).1.val) 0 = _
        rw [h1, map_add]
        rfl)
      map_smul' := fun r x => Subtype.ext (by
        have h1 : (⟨incl1 (r • x.val), KPQ.smul_mem r x.property⟩ : ↥(P ⊔ Q)) =
            r • (⟨incl1 x.val, x.property⟩ : ↥(P ⊔ Q)) := Subtype.ext (map_smul incl1 _ _)
        change ((splitEquiv.symm ⟨incl1 (r • x.val), _⟩).1.val) 0 = _
        rw [h1, map_smul]
        rfl) }
  have hB_le : B ≤ KPQ := by
    rw [hKPQe]; dsimp only [B]; rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨b, by dsimp only [b]; rw [sub_mul, he.eq, hfe]⟩
  let φB : B →ₗ[S] ↥(IP ⊓ IQ) := φ.comp (Submodule.inclusion hB_le)
  have hφ_vanish : ∀ s : KPQ, s.val ∈ KP ⊔ KQ → φ s = 0 := by
    intro s hs
    obtain ⟨s₁, hs₁, s₂, hs₂, hsum⟩ := Submodule.mem_sup.mp hs
    have hsplit : splitEquiv (⟨incl1 s₁, hs₁⟩, ⟨incl1 s₂, hs₂⟩) = ⟨incl1 s.val, s.property⟩ :=
      Subtype.ext (by change incl1 s₁ + incl1 s₂ = incl1 s.val; rw [← map_add, hsum])
    have hsymm : splitEquiv.symm ⟨incl1 s.val, s.property⟩ = (⟨incl1 s₁, hs₁⟩, ⟨incl1 s₂, hs₂⟩) :=
      (splitEquiv.symm_apply_eq).mpr hsplit.symm
    apply Subtype.ext
    change (splitEquiv.symm ⟨incl1 s.val, s.property⟩).1.val 0 = 0
    rw [hsymm]
    simp [incl1]
  have hφB_surj : Function.Surjective φB := by
    intro ⟨a, haP, haQ⟩
    obtain ⟨p, hpP, hp0⟩ := Submodule.mem_map.mp haP
    obtain ⟨q, hqQ, hq0⟩ := Submodule.mem_map.mp haQ
    have h0 : (p - q) 0 = 0 := by change p 0 - q 0 = 0; rw [show p 0 = a from hp0,
      show q 0 = a from hq0, sub_self]
    have hpq_eq : p - q = incl1 ((p - q) 1) := by
      ext i; fin_cases i
      · simp [incl1, h0]
      · simp [incl1]
    have hs_mem : (p - q) 1 ∈ KPQ := by
      change incl1 ((p - q) 1) ∈ P ⊔ Q
      rw [← hpq_eq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hpP) (Submodule.mem_sup_right hqQ)
    set s := (p - q) 1
    have hse : s * e = s := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hKPQe ▸ hs_mem)
      rw [← hr, mul_assoc, he.eq]
    have hsb_mem : s * b ∈ B := Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩
    have hsf_mem : s * f ∈ KP ⊔ KQ := by rw [hKsupf]; exact Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩
    have hs_decomp : s = s * b + s * f := by
      dsimp only [b]; rw [mul_sub, hse]; abel
    have hφs : φ ⟨s, hs_mem⟩ = ⟨a, haP, haQ⟩ := by
      have hsp : splitEquiv (⟨p, hpP⟩, ⟨-q, Q.neg_mem hqQ⟩) = ⟨incl1 s, hs_mem⟩ :=
        Subtype.ext (by change p + -q = incl1 s; rw [← sub_eq_add_neg, hpq_eq])
      have hsymm := (splitEquiv.symm_apply_eq).mpr hsp.symm
      apply Subtype.ext
      change (splitEquiv.symm ⟨incl1 s, hs_mem⟩).1.val 0 = a
      rw [hsymm]; exact hp0
    refine ⟨⟨s * b, hsb_mem⟩, ?_⟩
    have hs_sub : (⟨s, hs_mem⟩ : KPQ) = ⟨s * b, hB_le hsb_mem⟩ + ⟨s * f, hKsup_le hsf_mem⟩ :=
      Subtype.ext hs_decomp
    have := congrArg φ hs_sub
    rw [hφs, map_add, hφ_vanish ⟨s * f, hKsup_le hsf_mem⟩ hsf_mem, add_zero] at this
    exact this.symm
  have hφB_inj : Function.Injective φB := by
    intro ⟨x, hxB⟩ ⟨y, hyB⟩ hxy
    have hsub : φB ⟨x - y, B.sub_mem hxB hyB⟩ = 0 := by
      have h1 : (⟨x - y, B.sub_mem hxB hyB⟩ : B) = ⟨x, hxB⟩ - ⟨y, hyB⟩ := rfl
      rw [h1, map_sub, hxy, sub_self]
    set z := x - y
    have hzB : z ∈ B := B.sub_mem hxB hyB
    have hzK : z ∈ KPQ := hB_le hzB
    set pq := splitEquiv.symm ⟨incl1 z, hzK⟩
    have hsum : pq.1.val + pq.2.val = incl1 z :=
      congrArg Subtype.val (splitEquiv.apply_symm_apply ⟨incl1 z, hzK⟩)
    have hp0 : pq.1.val 0 = 0 := congrArg Subtype.val hsub
    have hq0 : pq.2.val 0 = 0 := by
      have := congrFun hsum 0
      simp only [Pi.add_apply, hp0, zero_add] at this
      simpa [incl1] using this
    have hp_eq : pq.1.val = incl1 (pq.1.val 1) := by
      ext i; fin_cases i
      · simp [incl1, hp0]
      · simp [incl1]
    have hq_eq : pq.2.val = incl1 (pq.2.val 1) := by
      ext i; fin_cases i
      · simp [incl1, hq0]
      · simp [incl1]
    have hp1 : pq.1.val 1 ∈ KP := by change incl1 (pq.1.val 1) ∈ P; rw [← hp_eq]; exact pq.1.property
    have hq1 : pq.2.val 1 ∈ KQ := by change incl1 (pq.2.val 1) ∈ Q; rw [← hq_eq]; exact pq.2.property
    have hz_eq : z = pq.1.val 1 + pq.2.val 1 := by
      have := congrFun hsum 1
      simpa [incl1] using this.symm
    have hz_in_sup : z ∈ KP ⊔ KQ := by
      rw [hz_eq]; exact Submodule.add_mem _ (Submodule.mem_sup_left hp1) (Submodule.mem_sup_right hq1)
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton'.mp hzB
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp (hKsupf ▸ hz_in_sup)
    have hz0 : z = 0 := by
      have hbf : b * f = 0 := by dsimp only [b]; rw [sub_mul, hef, hf.eq, sub_self]
      have hzf : z * f = z := by rw [← hr₂, mul_assoc, hf.eq]
      rw [← hzf, ← hr₁, mul_assoc, hbf, mul_zero]
    exact Subtype.ext (sub_eq_zero.mp hz0)
  let eqBI : B ≃ₗ[S] ↥(IP ⊓ IQ) := LinearEquiv.ofBijective φB ⟨hφB_inj, hφB_surj⟩
  have hMB_eq : idealRank hreg M B hB_fg = idealRank hreg M (IP ⊓ IQ) hIinf_fg :=
    le_antisymm (idealRank_le_of_surjective hreg M hIinf_fg hB_fg eqBI.symm.toLinearMap
        eqBI.symm.surjective)
      (idealRank_le_of_surjective hreg M hB_fg hIinf_fg eqBI.toLinearMap eqBI.surjective)
  rw [hc_sup, hM_KPQ, hMB_eq]
  linarith

/-- Left `S`-linear action of a `2 × 2` matrix on row vectors `Fin 2 → S` via `vecMul`. -/
private def vecMulLin (A : Matrix (Fin 2) (Fin 2) S) : (Fin 2 → S) →ₗ[S] (Fin 2 → S) where
  toFun v := v ᵥ* A
  map_add' _ _ := Matrix.add_vecMul _ _ _
  map_smul' _ _ := Matrix.smul_vecMul _ _ _

private theorem range_vecMulLin_fg (A : Matrix (Fin 2) (Fin 2) S) :
    (LinearMap.range (vecMulLin A)).FG := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin 2 => A i), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro w hw
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
    obtain ⟨i, rfl⟩ := hw
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    fin_cases i <;> fin_cases j <;> simp [vecMulLin, Matrix.vecMul, dotProduct]
  · rintro _ ⟨v, rfl⟩
    have hv : v ᵥ* A = ∑ i : Fin 2, v i • A i := by
      ext j
      simp [Matrix.vecMul, dotProduct, smul_eq_mul]
    rw [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk, hv]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (v i) (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem range_vecMulLin_mul (A B : Matrix (Fin 2) (Fin 2) S) :
    LinearMap.range (vecMulLin (A * B)) = (LinearMap.range (vecMulLin A)).map (vecMulLin B) := by
  ext w
  simp only [LinearMap.mem_range, Submodule.mem_map, vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v ᵥ* A, ⟨v, rfl⟩, Matrix.vecMul_vecMul v A B⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, (Matrix.vecMul_vecMul v A B).symm⟩

private theorem range_vecMulLin_le_of_mul_right (A B : Matrix (Fin 2) (Fin 2) S) :
    LinearMap.range (vecMulLin (A * B)) ≤ LinearMap.range (vecMulLin B) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨v ᵥ* A, Matrix.vecMul_vecMul v A B⟩

/-- Every finitely generated submodule of `Fin 2 → S` is the row-space of an idempotent `2 × 2`
matrix over `S`. -/
private theorem exists_idem_matrix_range (hreg : IsVonNeumannRegular S)
    (P : Submodule S (Fin 2 → S)) (hP : P.FG) :
    ∃ E : Matrix (Fin 2) (Fin 2) S, IsIdempotentElem E ∧ LinearMap.range (vecMulLin E) = P := by
  obtain ⟨e, he, hPe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (P.map proj0) (hP.map proj0)
  have he_mem : e ∈ P.map proj0 := by rw [hPe]; exact Ideal.subset_span rfl
  obtain ⟨v₀, hv₀P, hv₀0⟩ := Submodule.mem_map.mp he_mem
  let v : Fin 2 → S := e • v₀
  have hvP : v ∈ P := P.smul_mem e hv₀P
  have hv0 : v 0 = e := by change e * v₀ 0 = e; rw [show v₀ 0 = e from hv₀0, he.eq]
  obtain ⟨f, hf, hKf⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (P.comap incl1)
    (comap_incl1_fg hreg P hP)
  have hfP : incl1 f ∈ P := by
    change f ∈ P.comap incl1; rw [hKf]; exact Ideal.subset_span rfl
  let A : Matrix (Fin 2) (Fin 2) S := Matrix.of ![v, incl1 f]
  have hrangeA : LinearMap.range (vecMulLin A) = P := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have hu : u ᵥ* A = u 0 • v + u 1 • incl1 f := by
        ext j
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, A]
      change u ᵥ* A ∈ P
      rw [hu]
      exact P.add_mem (P.smul_mem _ hvP) (P.smul_mem _ hfP)
    · intro w hwP
      have hw0_mem : w 0 ∈ (Ideal.span ({e} : Set S) : Ideal S) := by
        rw [← hPe]; exact Submodule.mem_map.mpr ⟨w, hwP, rfl⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hw0_mem
      have hw0e : w 0 * e = w 0 := by rw [← hr, mul_assoc, he.eq]
      have hrem : w - w 0 • v = incl1 (w 1 - w 0 * v 1) := by
        ext i; fin_cases i
        · change w 0 - w 0 * v 0 = (incl1 _) 0
          rw [hv0, hw0e, sub_self]; simp [incl1]
        · simp [incl1]
      have hremK : w 1 - w 0 * v 1 ∈ (Ideal.span ({f} : Set S) : Ideal S) := by
        rw [← hKf]; change incl1 (w 1 - w 0 * v 1) ∈ P
        rw [← hrem]; exact P.sub_mem hwP (P.smul_mem _ hvP)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hremK
      refine ⟨![w 0, t], ?_⟩
      ext j
      change (![w 0, t] ᵥ* A) j = w j
      have hcalc : (![w 0, t] ᵥ* A) = w 0 • v + t • incl1 f := by
        ext k; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, A]
      rw [hcalc]
      have htf : t • incl1 f = incl1 (w 1 - w 0 * v 1) := by
        rw [← map_smul, smul_eq_mul, ht]
      rw [htf, ← hrem, add_sub_cancel]
  have hreg2 : IsVonNeumannRegular (Matrix (Fin 2) (Fin 2) S) := MP_2_P_14 2 two_pos hreg
  obtain ⟨B, hB⟩ := hreg2 A
  let E := B * A
  have hE : IsIdempotentElem E := by
    change B * A * (B * A) = B * A
    rw [show B * A * (B * A) = B * (A * B * A) by noncomm_ring, ← hB]
  have hAE : A * E = A := by dsimp only [E]; rw [← mul_assoc]; exact hB.symm
  refine ⟨E, hE, ?_⟩
  rw [← hrangeA]
  apply le_antisymm
  · exact range_vecMulLin_le_of_mul_right B A
  · rw [← hAE]; exact range_vecMulLin_le_of_mul_right A E

/-- Subadditivity of `dim2` on finitely generated submodules of `Fin 2 → S`. -/
private theorem dim2_sup_le (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {P Q : Submodule S (Fin 2 → S)} (hP : P.FG) (hQ : Q.FG) :
    dim2 hreg M (P ⊔ Q) (Submodule.FG.sup hP hQ) ≤ dim2 hreg M P hP + dim2 hreg M Q hQ := by
  obtain ⟨E, hE, hPE⟩ := exists_idem_matrix_range hreg P hP
  obtain ⟨F, hF, hQF⟩ := exists_idem_matrix_range hreg Q hQ
  have hreg2 : IsVonNeumannRegular (Matrix (Fin 2) (Fin 2) S) := MP_2_P_14 2 two_pos hreg
  obtain ⟨Z, hZ⟩ := hreg2 (F * (1 - E))
  let H := F * (1 - E) * Z * F
  have hHF : H * F = H := by dsimp only [H]; rw [mul_assoc, hF.eq]
  have hH : IsIdempotentElem H := by
    change H * H = H
    calc
      H * H = (F * (1 - E) * Z * (F * F * (1 - E))) * Z * F := by dsimp only [H]; noncomm_ring
      _ = (F * (1 - E) * Z * (F * (1 - E))) * Z * F := by rw [hF.eq]
      _ = H := by rw [← hZ]
  have hrange_idem : ∀ {U : Matrix (Fin 2) (Fin 2) S}, IsIdempotentElem U →
      ∀ w, w ∈ LinearMap.range (vecMulLin U) ↔ w ᵥ* U = w := by
    intro U hU w
    constructor
    · rintro ⟨v, rfl⟩
      change (v ᵥ* U) ᵥ* U = v ᵥ* U
      rw [Matrix.vecMul_vecMul, hU.eq]
    · intro hw; exact ⟨w, hw⟩
  set R_H := LinearMap.range (vecMulLin H)
  have hRH_fg : R_H.FG := range_vecMulLin_fg H
  have hRH_le : R_H ≤ Q := by
    dsimp only [R_H]
    rw [← hQF, ← hHF]
    exact range_vecMulLin_le_of_mul_right H F
  have hdisj : P ⊓ R_H = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwP, hwH⟩
    have hwE : w ᵥ* E = w := (hrange_idem hE w).mp (hPE.symm ▸ hwP)
    have hwH' : w ᵥ* H = w := (hrange_idem hH w).mp hwH
    have hwF : w ᵥ* F = w := (hrange_idem hF w).mp (hQF.symm ▸ hRH_le hwH)
    have hw1E : w ᵥ* (1 - E) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, hwE, sub_self]
    have : w = 0 := by
      rw [← hwH']
      dsimp only [H]
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hwF, hw1E,
        Matrix.zero_vecMul, Matrix.zero_vecMul]
    exact this
  have hsup_eq : P ⊔ Q = P ⊔ R_H := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      intro w hwQ
      have hwF : w ᵥ* F = w := (hrange_idem hF w).mp (hQF.symm ▸ hwQ)
      have hdecomp : w = w ᵥ* (F - H) + w ᵥ* H := by
        rw [Matrix.vecMul_sub, sub_add_cancel, hwF]
      have hFH_1E : (F - H) * (1 - E) = 0 := by
        rw [sub_mul]
        dsimp only [H]
        rw [show F * (1 - E) * Z * F * (1 - E) = F * (1 - E) * Z * (F * (1 - E)) by noncomm_ring,
          ← hZ, sub_self]
      have hw1 : w ᵥ* (F - H) ∈ P := by
        rw [← hPE, hrange_idem hE]
        have h0 : (w ᵥ* (F - H)) ᵥ* (1 - E) = 0 := by
          rw [Matrix.vecMul_vecMul, hFH_1E, Matrix.vecMul_zero]
        rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at h0
        exact h0.symm
      have hw2 : w ᵥ* H ∈ R_H := ⟨w, rfl⟩
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hw1) (Submodule.mem_sup_right hw2)
    · exact sup_le le_sup_left (hRH_le.trans le_sup_right)
  have hc : dim2 hreg M (P ⊔ Q) (Submodule.FG.sup hP hQ) =
      dim2 hreg M (P ⊔ R_H) (Submodule.FG.sup hP hRH_fg) := by congr 1
  rw [hc, dim2_sup_of_disjoint hreg M hP hRH_fg hdisj]
  exact add_le_add le_rfl (dim2_mono hreg M hRH_fg hQ hRH_le)

/-- Cyclic dimension bound: if `e` is idempotent and `e • w = w`, then `dim2 (S • w) ≤ M e`. -/
private theorem dim2_span_singleton_le (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    {e : S} (he : IsIdempotentElem e) {w : Fin 2 → S} (hew : e • w = w)
    (hfg : (Submodule.span S ({w} : Set (Fin 2 → S))).FG) :
    dim2 hreg M (Submodule.span S {w}) hfg ≤ M e := by
  unfold dim2
  set a := w 0
  set b := w 1
  have hea : e * a = a := congrFun hew 0
  have heb : e * b = b := congrFun hew 1
  obtain ⟨u, hu⟩ := hreg a
  let p := a * u * e
  have hpa : p * a = a := by
    dsimp only [p]; rw [mul_assoc (a * u), hea]; exact hu.symm
  have hp : IsIdempotentElem p := by
    change a * u * e * (a * u * e) = a * u * e
    rw [show a * u * e * (a * u * e) = (a * u * (e * a)) * u * e by noncomm_ring, hea, ← hu]
  have hep : e * p = p := by dsimp only [p]; rw [← mul_assoc, ← mul_assoc, hea]
  have hpe : p * e = p := by dsimp only [p]; rw [mul_assoc, he.eq]
  have hMp : M p = M a :=
    le_antisymm (by dsimp only [p]; rw [mul_assoc]; exact M.mul_le_left a (u * e))
      (hpa ▸ M.mul_le_left p a)
  have hmap : (Submodule.span S ({w} : Set (Fin 2 → S))).map proj0 = Ideal.span {a} := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have hc1 : idealRank hreg M ((Submodule.span S {w}).map proj0) (hfg.map proj0) = M a := by
    have hc : idealRank hreg M ((Submodule.span S {w}).map proj0) (hfg.map proj0) =
        idealRank hreg M (Ideal.span {a}) (hmap ▸ hfg.map proj0) := by congr 1
    rw [hc, idealRank_span_singleton]
  have hcomap_le : (Submodule.span S ({w} : Set (Fin 2 → S))).comap incl1 ≤
      Ideal.span {(e - p) * b} := by
    intro s hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hs
    have hra : r * a = 0 := by
      have := congrFun hr 0
      simpa [incl1] using this
    have hrb : r * b = s := by
      have := congrFun hr 1
      simpa [incl1] using this
    have hrp : r * p = 0 := by
      dsimp only [p]; rw [← mul_assoc, ← mul_assoc, hra, zero_mul, zero_mul]
    refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
    calc
      r * ((e - p) * b) = r * (e * b) - (r * p) * b := by noncomm_ring
      _ = s := by rw [heb, hrp, zero_mul, sub_zero, hrb]
  have h2 : idealRank hreg M ((Submodule.span S {w}).comap incl1)
      (comap_incl1_fg hreg _ hfg) ≤ M e - M a := by
    calc
      idealRank hreg M ((Submodule.span S {w}).comap incl1) (comap_incl1_fg hreg _ hfg)
          ≤ idealRank hreg M (Ideal.span {(e - p) * b}) (Submodule.fg_span_singleton _) :=
            idealRank_mono hreg M _ _ hcomap_le
      _ = M ((e - p) * b) := idealRank_span_singleton hreg M _ _
      _ ≤ M (e - p) := M.mul_le_left _ _
      _ = M e - M p := M.sub_of_le hp he hpe hep
      _ = M e - M a := by rw [hMp]
  rw [hc1]
  linarith

/-- Extension of a pseudo-rank function `M` on a von Neumann regular ring `S` to `2 × 2` matrices
over `S`. -/
private noncomputable def matrixTwo (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S) :
    PseudoRankFunction (Matrix (Fin 2) (Fin 2) S) :=
  PseudoRankFunction.ofRegular (MP_2_P_14 2 two_pos hreg)
    (fun A => dim2 hreg M (LinearMap.range (vecMulLin A)) (range_vecMulLin_fg A) / 2)
    (fun A => div_nonneg (dim2_nonneg hreg M _ _) (by norm_num))
    (by
      have h1 : LinearMap.range (vecMulLin (1 : Matrix (Fin 2) (Fin 2) S)) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro v; exact ⟨v, by change v ᵥ* 1 = v; exact Matrix.vecMul_one v⟩
      have hc : dim2 hreg M (LinearMap.range (vecMulLin (1 : Matrix (Fin 2) (Fin 2) S)))
          (range_vecMulLin_fg 1) = dim2 hreg M ⊤ (h1 ▸ range_vecMulLin_fg 1) := by congr 1
      rw [hc, dim2_top]
      norm_num)
    (fun A B => by
      apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      set P := LinearMap.range (vecMulLin A)
      have hP : P.FG := range_vecMulLin_fg A
      obtain ⟨e, he, hPe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (P.map proj0) (hP.map proj0)
      have he_mem : e ∈ P.map proj0 := by rw [hPe]; exact Ideal.subset_span rfl
      obtain ⟨v₀, hv₀P, hv₀0⟩ := Submodule.mem_map.mp he_mem
      let v : Fin 2 → S := e • v₀
      have hvP : v ∈ P := P.smul_mem e hv₀P
      have hv0 : v 0 = e := by change e * v₀ 0 = e; rw [show v₀ 0 = e from hv₀0, he.eq]
      have hev : e • v = v := by dsimp only [v]; rw [smul_smul, he.eq]
      obtain ⟨f, hf, hKf⟩ := exists_isIdempotentElem_span_eq_of_fg hreg (P.comap incl1)
        (comap_incl1_fg hreg P hP)
      have hP_le : P ≤ Submodule.span S {v} ⊔ Submodule.span S {incl1 f} := by
        intro w hwP
        have hw0_mem : w 0 ∈ (Ideal.span ({e} : Set S) : Ideal S) := by
          rw [← hPe]; exact Submodule.mem_map.mpr ⟨w, hwP, rfl⟩
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hw0_mem
        have hw0e : w 0 * e = w 0 := by rw [← hr, mul_assoc, he.eq]
        have hrem : w - w 0 • v = incl1 (w 1 - w 0 * v 1) := by
          ext i; fin_cases i
          · change w 0 - w 0 * v 0 = (incl1 _) 0
            rw [hv0, hw0e, sub_self]; simp [incl1]
          · simp [incl1]
        have hremK : w 1 - w 0 * v 1 ∈ (Ideal.span ({f} : Set S) : Ideal S) := by
          rw [← hKf]; change incl1 (w 1 - w 0 * v 1) ∈ P
          rw [← hrem]; exact P.sub_mem hwP (P.smul_mem _ hvP)
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hremK
        have hw_eq : w = w 0 • v + t • incl1 f := by
          have htf : t • incl1 f = incl1 (w 1 - w 0 * v 1) := by
            rw [← map_smul, smul_eq_mul, ht]
          rw [htf, ← hrem, add_sub_cancel]
        rw [hw_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      have hmap_le : LinearMap.range (vecMulLin (A * B)) ≤
          Submodule.span S {v ᵥ* B} ⊔ Submodule.span S {incl1 f ᵥ* B} := by
        rw [range_vecMulLin_mul]
        refine (Submodule.map_mono hP_le).trans ?_
        rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span, Set.image_singleton,
          Set.image_singleton]
        exact le_rfl
      have hfg1 : (Submodule.span S ({v ᵥ* B} : Set (Fin 2 → S))).FG := Submodule.fg_span_singleton _
      have hfg2 : (Submodule.span S ({incl1 f ᵥ* B} : Set (Fin 2 → S))).FG :=
        Submodule.fg_span_singleton _
      have h1 : dim2 hreg M (Submodule.span S {v ᵥ* B}) hfg1 ≤ M e :=
        dim2_span_singleton_le hreg M he (by rw [← Matrix.smul_vecMul, hev]) hfg1
      have h2 : dim2 hreg M (Submodule.span S {incl1 f ᵥ* B}) hfg2 ≤ M f :=
        dim2_span_singleton_le hreg M hf
          (by rw [← Matrix.smul_vecMul, ← map_smul, smul_eq_mul, hf.eq]) hfg2
      have hMe : idealRank hreg M (P.map proj0) (hP.map proj0) = M e := by
        have hc : idealRank hreg M (P.map proj0) (hP.map proj0) =
            idealRank hreg M (Ideal.span {e}) (hPe ▸ hP.map proj0) := by congr 1
        rw [hc, idealRank_span_singleton]
      have hMf : idealRank hreg M (P.comap incl1) (comap_incl1_fg hreg P hP) = M f := by
        have hc : idealRank hreg M (P.comap incl1) (comap_incl1_fg hreg P hP) =
            idealRank hreg M (Ideal.span {f}) (hKf ▸ comap_incl1_fg hreg P hP) := by congr 1
        rw [hc, idealRank_span_singleton]
      have hdimP : dim2 hreg M P hP = M e + M f := by unfold dim2; rw [hMe, hMf]
      calc
        dim2 hreg M (LinearMap.range (vecMulLin (A * B))) (range_vecMulLin_fg (A * B))
            ≤ dim2 hreg M (Submodule.span S {v ᵥ* B} ⊔ Submodule.span S {incl1 f ᵥ* B})
                (Submodule.FG.sup hfg1 hfg2) := dim2_mono hreg M _ _ hmap_le
        _ ≤ dim2 hreg M (Submodule.span S {v ᵥ* B}) hfg1 +
              dim2 hreg M (Submodule.span S {incl1 f ᵥ* B}) hfg2 :=
            dim2_sup_le hreg M hfg1 hfg2
        _ ≤ M e + M f := add_le_add h1 h2
        _ = dim2 hreg M P hP := hdimP.symm)
    (fun A B => div_le_div_of_nonneg_right
      (dim2_mono hreg M _ _ (range_vecMulLin_le_of_mul_right A B)) (by norm_num : (0 : ℝ) ≤ 2))
    (fun {E F} hE hF hEF hFE => by
      rw [← add_div]
      congr 1
      have hsup : LinearMap.range (vecMulLin (E + F)) =
          LinearMap.range (vecMulLin E) ⊔ LinearMap.range (vecMulLin F) := by
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          change v ᵥ* (E + F) ∈ _
          rw [Matrix.vecMul_add]
          exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
            (Submodule.mem_sup_right ⟨v, rfl⟩)
        · refine sup_le ?_ ?_
          · rintro _ ⟨v, rfl⟩
            refine ⟨v ᵥ* E, ?_⟩
            change (v ᵥ* E) ᵥ* (E + F) = v ᵥ* E
            rw [Matrix.vecMul_vecMul, mul_add, hE.eq, hEF, add_zero]
          · rintro _ ⟨v, rfl⟩
            refine ⟨v ᵥ* F, ?_⟩
            change (v ᵥ* F) ᵥ* (E + F) = v ᵥ* F
            rw [Matrix.vecMul_vecMul, mul_add, hFE, hF.eq, zero_add]
      have hdisj : LinearMap.range (vecMulLin E) ⊓ LinearMap.range (vecMulLin F) = ⊥ := by
        rw [eq_bot_iff]
        rintro w ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
        change u ᵥ* E = 0
        change v ᵥ* F = u ᵥ* E at hv
        have h1 : (u ᵥ* E) ᵥ* E = u ᵥ* E := by rw [Matrix.vecMul_vecMul, hE.eq]
        have h2 : (v ᵥ* F) ᵥ* E = 0 := by rw [Matrix.vecMul_vecMul, hFE, Matrix.vecMul_zero]
        rw [← h1, ← hv, h2]
      have hc : dim2 hreg M (LinearMap.range (vecMulLin (E + F))) (range_vecMulLin_fg (E + F)) =
          dim2 hreg M (LinearMap.range (vecMulLin E) ⊔ LinearMap.range (vecMulLin F))
            (Submodule.FG.sup (range_vecMulLin_fg E) (range_vecMulLin_fg F)) := by congr 1
      rw [hc, dim2_sup_of_disjoint hreg M _ _ hdisj])

private theorem matrixTwo_single (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (i j : Fin 2) (x : S) :
    matrixTwo hreg M (Matrix.single i j x) = M x / 2 := by
  change dim2 hreg M (LinearMap.range (vecMulLin (Matrix.single i j x))) _ / 2 = M x / 2
  congr 1
  unfold dim2
  have hrange : ∀ j' : Fin 2, LinearMap.range (vecMulLin (Matrix.single i j' x)) =
      Submodule.span S {Pi.single j' x} := by
    intro j'
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v ᵥ* Matrix.single i j' x = v i • Pi.single j' x := by
        ext k
        fin_cases i <;> fin_cases j' <;> fin_cases k <;>
          simp [Matrix.vecMul, dotProduct, Matrix.single]
      change v ᵥ* Matrix.single i j' x ∈ _
      rw [hv]
      exact Submodule.smul_mem _ (v i) (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨Pi.single i 1, ?_⟩
      ext k
      fin_cases i <;> fin_cases j' <;> fin_cases k <;>
        simp [vecMulLin, Matrix.vecMul, dotProduct, Matrix.single, Pi.single_apply]
  fin_cases j
  · dsimp only
    change idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 0 x))).map proj0)
        ((range_vecMulLin_fg _).map proj0) +
      idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 0 x))).comap incl1)
        (comap_incl1_fg hreg _ (range_vecMulLin_fg _)) = M x
    have hmap : (LinearMap.range (vecMulLin (Matrix.single i 0 x))).map proj0 = Ideal.span {x} := by
      rw [hrange 0, Submodule.map_span, Set.image_singleton]
      simp [proj0]
    have hcomap : (LinearMap.range (vecMulLin (Matrix.single i 0 x))).comap incl1 = ⊥ := by
      rw [hrange 0, eq_bot_iff]
      intro s hs
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hs
      have := congrFun hr 1
      simpa [incl1] using this.symm
    have hc1 : idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 0 x))).map proj0)
        ((range_vecMulLin_fg _).map proj0) =
        idealRank hreg M (Ideal.span {x}) (hmap ▸ (range_vecMulLin_fg _).map proj0) := by congr 1
    have hc2 : idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 0 x))).comap incl1)
        (comap_incl1_fg hreg _ (range_vecMulLin_fg _)) =
        idealRank hreg M ⊥ (hcomap ▸ comap_incl1_fg hreg _ (range_vecMulLin_fg _)) := by congr 1
    rw [hc1, hc2, idealRank_span_singleton, idealRank_bot, add_zero]
  · dsimp only
    change idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 1 x))).map proj0)
        ((range_vecMulLin_fg _).map proj0) +
      idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 1 x))).comap incl1)
        (comap_incl1_fg hreg _ (range_vecMulLin_fg _)) = M x
    have hmap : (LinearMap.range (vecMulLin (Matrix.single i 1 x))).map proj0 = ⊥ := by
      rw [hrange 1, Submodule.map_span, Set.image_singleton]
      simp [proj0]
    have hcomap : (LinearMap.range (vecMulLin (Matrix.single i 1 x))).comap incl1 =
        Ideal.span {x} := by
      rw [hrange 1]
      ext s
      simp only [Submodule.mem_comap, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        have := congrFun hr 1
        simpa [incl1] using this
      · rintro ⟨r, rfl⟩
        refine ⟨r, ?_⟩
        ext k; fin_cases k <;> simp [incl1]
    have hc1 : idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 1 x))).map proj0)
        ((range_vecMulLin_fg _).map proj0) =
        idealRank hreg M ⊥ (hmap ▸ (range_vecMulLin_fg _).map proj0) := by congr 1
    have hc2 : idealRank hreg M ((LinearMap.range (vecMulLin (Matrix.single i 1 x))).comap incl1)
        (comap_incl1_fg hreg _ (range_vecMulLin_fg _)) =
        idealRank hreg M (Ideal.span {x}) (hcomap ▸ comap_incl1_fg hreg _ (range_vecMulLin_fg _)) := by
      congr 1
    rw [hc1, hc2, idealRank_bot, idealRank_span_singleton, zero_add]

/-- Pull back a pseudo-rank function along a ring equivalence. -/
private def pullbackRank {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B)
    (N : PseudoRankFunction B) : PseudoRankFunction A where
  toFun x := N (e x)
  nonneg' x := N.nonneg (e x)
  map_one' := by rw [map_one, N.map_one]
  mul_le_left' x y := by rw [map_mul]; exact N.mul_le_left _ _
  mul_le_right' x y := by rw [map_mul]; exact N.mul_le_right _ _
  add_of_orthogonal' hx hy hxy hyx := by
    rw [map_add]
    exact N.add_of_orthogonal (hx.map e) (hy.map e)
      (by rw [← map_mul, hxy, map_zero]) (by rw [← map_mul, hyx, map_zero])
  add_le' x y := by rw [map_add]; exact N.add_le _ _

/-- Ring isomorphism `Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) S ≃+* Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) S)`. -/
private def blockTwoEquiv (n : ℕ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) S ≃+*
      Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) S) where
  toFun A i j k l := A (i, k) (j, l)
  invFun B ik jl := B ik.1 jl.1 ik.2 jl.2
  left_inv A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl
  right_inv B := by ext i j k l; rfl
  map_add' _ _ := by ext i j k l; rfl
  map_mul' A B := by
    ext i j k l
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl

private theorem blockTwoEquiv_single (n : ℕ) (i j : Fin 2) (k l : Fin n) (x : S) :
    blockTwoEquiv n (Matrix.single (i, k) (j, l) x) =
      Matrix.single i j (Matrix.single k l x) := by
  ext i' j' k' l'
  change (Matrix.single (i, k) (j, l) x) (i', k') (j', l') =
    (Matrix.single i j (Matrix.single k l x)) i' j' k' l'
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;> by_cases hl : l = l'
  · subst hi hj hk hl; simp [Matrix.single]
  · subst hi hj hk; simp [Matrix.single, hl]
  · subst hi hj hl; simp [Matrix.single, hk]
  · subst hi hj; simp [Matrix.single, hk, hl]
  · subst hi hk hl; simp [Matrix.single, hj]
  · subst hi hk; simp [Matrix.single, hj, hl]
  · subst hi hl; simp [Matrix.single, hj, hk]
  · subst hi; simp [Matrix.single, hj, hk, hl]
  · subst hj hk hl; simp [Matrix.single, hi]
  · subst hj hk; simp [Matrix.single, hi, hl]
  · subst hj hl; simp [Matrix.single, hi, hk]
  · subst hj; simp [Matrix.single, hi, hk, hl]
  · subst hk hl; simp [Matrix.single, hi, hj]
  · subst hk; simp [Matrix.single, hi, hj, hl]
  · subst hl; simp [Matrix.single, hi, hj, hk]
  · simp [Matrix.single, hi, hj, hk, hl]

/-- Extension of `M` to `Matrix (Fin (2^d)) (Fin (2^d)) S` by iterating `matrixTwo`. -/
private noncomputable def matrixPowTwo (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S) :
    (d : ℕ) → { ρ : PseudoRankFunction (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) S) //
      ∀ i j x, ρ (Matrix.single i j x) = M x / ((2 ^ d : ℕ) : ℝ) }
  | 0 =>
    let e : Matrix (Fin 1) (Fin 1) S ≃+* S :=
      { toFun := fun A => A 0 0
        invFun := fun x => Matrix.of (fun _ _ => x)
        left_inv := fun A => by ext i j; fin_cases i; fin_cases j; rfl
        right_inv := fun _ => rfl
        map_mul' := fun A B => by simp [Matrix.mul_apply]
        map_add' := fun _ _ => rfl }
    ⟨pullbackRank e M, fun i j x => by
      fin_cases i; fin_cases j
      change M ((Matrix.single (0 : Fin 1) (0 : Fin 1) x) 0 0) = M x / ((2 ^ 0 : ℕ) : ℝ)
      simp⟩
  | d + 1 =>
    let prev := matrixPowTwo hreg M d
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    let eqIdx : Fin (2 ^ (d + 1)) ≃ Fin 2 × Fin (2 ^ d) :=
      (finCongr hpow).trans finProdFinEquiv.symm
    let eqRing : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) S ≃+*
        Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) S) :=
      (Matrix.reindexRingEquiv S eqIdx).trans (blockTwoEquiv (2 ^ d))
    have hreg_d : IsVonNeumannRegular (Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) S) :=
      MP_2_P_14 (2 ^ d) (by positivity) hreg
    ⟨pullbackRank eqRing (matrixTwo hreg_d prev.val), fun i j x => by
      change matrixTwo hreg_d prev.val (eqRing (Matrix.single i j x)) = _
      have hsingle : eqRing (Matrix.single i j x) =
          Matrix.single (eqIdx i).1 (eqIdx j).1 (Matrix.single (eqIdx i).2 (eqIdx j).2 x) := by
        have hre : Matrix.reindex eqIdx eqIdx (Matrix.single i j x) =
            Matrix.single (eqIdx i) (eqIdx j) x := by
          ext a b
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single, Matrix.of_apply]
          by_cases ha : eqIdx i = a <;> by_cases hb : eqIdx j = b
          · subst ha hb; simp
          · have hb' : j ≠ eqIdx.symm b := fun h => hb (by rw [h, eqIdx.apply_symm_apply])
            simp [hb, hb']
          · have ha' : i ≠ eqIdx.symm a := fun h => ha (by rw [h, eqIdx.apply_symm_apply])
            simp [ha, ha']
          · have ha' : i ≠ eqIdx.symm a := fun h => ha (by rw [h, eqIdx.apply_symm_apply])
            simp [ha, ha']
        change blockTwoEquiv (2 ^ d) (Matrix.reindex eqIdx eqIdx (Matrix.single i j x)) = _
        rw [hre]
        exact blockTwoEquiv_single (2 ^ d) (eqIdx i).1 (eqIdx j).1 (eqIdx i).2 (eqIdx j).2 x
      rw [hsingle, matrixTwo_single, prev.property]
      push_cast
      ring⟩

/-- Helper lemma: rank of the `k`-truncated identity inside `Matrix (Fin (2^k)) (Fin (2^k)) S`. -/
private theorem matrixPowTwo_truncId (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (k : ℕ) :
    (matrixPowTwo hreg M k).val
      (Matrix.diagonal fun a : Fin (2 ^ k) => if a.val < k then (1 : S) else 0) =
      (k : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have he_sum : (Matrix.diagonal fun a : Fin (2 ^ k) => if a.val < k then (1 : S) else 0) =
      ∑ l : Fin k, Matrix.single (⟨l.val, l.isLt.trans hlt⟩ : Fin (2 ^ k))
        ⟨l.val, l.isLt.trans hlt⟩ (1 : S) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a.val < k
      · simp only [↓reduceIte, ha]
        rw [Finset.sum_eq_single (⟨a.val, ha⟩ : Fin k)]
        · simp
        · intro l _ hl
          have hne : (⟨l.val, l.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ a :=
            fun h => hl (Fin.ext (by exact congrArg (fun y : Fin (2 ^ k) => y.val) h))
          simp [hne]
        · simp
      · simp only [↓reduceIte, ha]
        exact (Finset.sum_eq_zero fun l _ => by
          have hne : (⟨l.val, l.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ a :=
            fun h => ha (congrArg (fun y : Fin (2 ^ k) => y.val) h ▸ l.isLt)
          simp [hne]).symm
    · simp only [hab, ↓reduceIte]
      exact (Finset.sum_eq_zero fun l _ => by
        by_cases h : (⟨l.val, l.isLt.trans hlt⟩ : Fin (2 ^ k)) = a
        · have h' : (⟨l.val, l.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ b := h ▸ hab
          simp [h']
        · simp [h]).symm
  rw [he_sum, ((matrixPowTwo hreg M k).val.rank_sum_orthogonal Finset.univ
    (fun l : Fin k => Matrix.single (⟨l.val, l.isLt.trans hlt⟩ : Fin (2 ^ k))
      ⟨l.val, l.isLt.trans hlt⟩ (1 : S))
    (fun l _ => by change Matrix.single _ _ _ * _ = _; rw [Matrix.single_mul_single_same, mul_one])
    (fun l _ l' _ hne =>
      Matrix.single_mul_single_of_ne (1 : S) _ _ _
        (fun h => hne (Fin.ext (by exact congrArg (fun y : Fin (2 ^ k) => y.val) h))) (1 : S))).2]
  simp_rw [(matrixPowTwo hreg M k).property, M.map_one]
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Extension of a pseudo-rank function `M` on a von Neumann regular ring `S` to
`Matrix (Fin k) (Fin k) S` (`0 < k`). -/
private noncomputable def matrixRank (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (k : ℕ) (hk : 0 < k) : PseudoRankFunction (Matrix (Fin k) (Fin k) S) :=
  let big := matrixPowTwo hreg M k
  let e : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) S :=
    Matrix.diagonal fun i => if i.val < k then (1 : S) else 0
  have he : IsIdempotentElem e := by
    change e * e = e
    dsimp only [e]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hρe : big.val e = (k : ℝ) / ((2 ^ k : ℕ) : ℝ) := matrixPowTwo_truncId hreg M k
  have hρe_pos : 0 < big.val e := by rw [hρe]; positivity
  let embMat (A : Matrix (Fin k) (Fin k) S) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) S :=
    fun i j => if hi : i.val < k then if hj : j.val < k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  let emb : Matrix (Fin k) (Fin k) S → he.Corner := fun A =>
    ⟨embMat A, (Subsemigroup.mem_corner_iff he).mpr ⟨by
        ext i j
        change (e * embMat A) i j = embMat A i j
        rw [Matrix.diagonal_mul]
        by_cases hi : i.val < k <;> simp [embMat, hi],
      by
        ext i j
        change (embMat A * e) i j = embMat A i j
        rw [Matrix.mul_diagonal]
        by_cases hj : j.val < k <;> simp [embMat, hj]⟩⟩
  let eqCorner : Matrix (Fin k) (Fin k) S ≃+* he.Corner :=
    { toFun := emb
      invFun := fun B i j => B.val ⟨i.val, i.isLt.trans hlt⟩ ⟨j.val, j.isLt.trans hlt⟩
      left_inv := fun A => by ext i j; simp [emb, embMat, i.isLt, j.isLt]
      right_inv := fun B => by
        apply Subtype.ext
        ext i j
        have hB1 : e * B.val = B.val := Corner.mul_val he B
        have hB2 : B.val * e = B.val := Corner.val_mul he B
        by_cases hi : i.val < k
        · by_cases hj : j.val < k
          · simp [emb, embMat, hi, hj]
          · simp only [emb, embMat, hi, hj, ↓reduceDIte]
            have := congrArg (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) S => X i j) hB2
            simpa [e, Matrix.mul_diagonal, hj] using this
        · simp only [emb, embMat, hi, ↓reduceDIte]
          have := congrArg (fun X : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) S => X i j) hB1
          simpa [e, Matrix.diagonal_mul, hi] using this
      map_add' := fun A B => Subtype.ext (by
        ext i j
        change embMat (A + B) i j = embMat A i j + embMat B i j
        dsimp only [embMat]
        split_ifs <;> simp)
      map_mul' := fun A B => Subtype.ext (by
        ext i j
        change embMat (A * B) i j = (embMat A * embMat B) i j
        rw [Matrix.mul_apply]
        by_cases hi : i.val < k
        · by_cases hj : j.val < k
          · simp only [embMat, hi, hj, ↓reduceDIte, Matrix.mul_apply]
            let idx : Fin k → Fin (2 ^ k) := fun l => ⟨l.val, l.isLt.trans hlt⟩
            have hidx_inj : Set.InjOn idx (Finset.univ : Finset (Fin k)) :=
              fun a _ b _ h => Fin.ext (congrArg (fun y : Fin (2 ^ k) => y.val) h)
            have hsum_eq : ∑ l : Fin (2 ^ k),
                (if hl : l.val < k then A ⟨i.val, hi⟩ ⟨l.val, hl⟩ else 0) *
                (if hl : l.val < k then B ⟨l.val, hl⟩ ⟨j.val, hj⟩ else 0) =
                ∑ l : Fin k, A ⟨i.val, hi⟩ l * B l ⟨j.val, hj⟩ := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
              · rw [Finset.sum_image hidx_inj]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp [idx, l.isLt]
              · intro l _ hl
                have hnot : ¬ l.val < k := fun h => hl (Finset.mem_image.mpr
                  ⟨⟨l.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp [hnot]
            exact hsum_eq.symm
          · simp only [embMat, hi, hj, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun l _ => by split_ifs <;> simp).symm
        · simp only [embMat, hi, ↓reduceDIte]
          exact (Finset.sum_eq_zero fun l _ => by split_ifs <;> simp).symm) }
  pullbackRank eqCorner (big.val.corner he hρe_pos)

private theorem matrixRank_single (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (k : ℕ) (hk : 0 < k) (i j : Fin k) (x : S) :
    matrixRank hreg M k hk (Matrix.single i j x) = M x / (k : ℝ) := by
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hbig_single :
      (fun a b : Fin (2 ^ k) =>
        if ha : a.val < k then if hb : b.val < k then
          Matrix.single i j x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0 else 0) =
      Matrix.single (⟨i.val, i.isLt.trans hlt⟩ : Fin (2 ^ k)) ⟨j.val, j.isLt.trans hlt⟩ x := by
    ext a b
    by_cases ha : a.val < k
    · by_cases hb : b.val < k
      · simp only [ha, hb, ↓reduceDIte, Matrix.single, Matrix.of_apply]
        by_cases hia : i = ⟨a.val, ha⟩ <;> by_cases hjb : j = ⟨b.val, hb⟩
        · have h1 : (⟨i.val, i.isLt.trans hlt⟩ : Fin (2 ^ k)) = a :=
            Fin.ext (congrArg (fun y : Fin k => y.val) hia)
          have h2 : (⟨j.val, j.isLt.trans hlt⟩ : Fin (2 ^ k)) = b :=
            Fin.ext (congrArg (fun y : Fin k => y.val) hjb)
          rw [ite_eq_left ⟨hia, hjb⟩, ite_eq_left ⟨h1, h2⟩]
        · have h2 : (⟨j.val, j.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ b :=
            fun h => hjb (Fin.ext (congrArg (fun y : Fin (2 ^ k) => y.val) h))
          simp [hjb, h2]
        · have h1 : (⟨i.val, i.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ a :=
            fun h => hia (Fin.ext (congrArg (fun y : Fin (2 ^ k) => y.val) h))
          simp [hia, h1]
        · have h1 : (⟨i.val, i.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ a :=
            fun h => hia (Fin.ext (congrArg (fun y : Fin (2 ^ k) => y.val) h))
          simp [hia, h1]
      · simp only [ha, hb, ↓reduceDIte, Matrix.single, Matrix.of_apply]
        have h2 : (⟨j.val, j.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ b :=
          fun h => hb (congrArg (fun y : Fin (2 ^ k) => y.val) h ▸ j.isLt)
        simp [h2]
    · simp only [ha, ↓reduceDIte, Matrix.single, Matrix.of_apply]
      have h1 : (⟨i.val, i.isLt.trans hlt⟩ : Fin (2 ^ k)) ≠ a :=
        fun h => ha (congrArg (fun y : Fin (2 ^ k) => y.val) h ▸ i.isLt)
      simp [h1]
  have h1 : (matrixPowTwo hreg M k).val
      (fun a b : Fin (2 ^ k) =>
        if ha : a.val < k then if hb : b.val < k then
          Matrix.single i j x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0 else 0) =
      M x / ((2 ^ k : ℕ) : ℝ) := by
    rw [hbig_single, (matrixPowTwo hreg M k).property]
  have h2 := matrixPowTwo_truncId hreg M k
  unfold matrixRank
  change (matrixPowTwo hreg M k).val
      (fun a b : Fin (2 ^ k) =>
        if ha : a.val < k then if hb : b.val < k then
          Matrix.single i j x ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0 else 0) /
      (matrixPowTwo hreg M k).val
      (Matrix.diagonal fun a : Fin (2 ^ k) => if a.val < k then (1 : S) else 0) = M x / (k : ℝ)
  rw [h1, h2]
  have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

private theorem matrixRank_diagonal_const (hreg : IsVonNeumannRegular S) (M : PseudoRankFunction S)
    (k : ℕ) (hk : 0 < k) (x : S) :
    matrixRank hreg M k hk (Matrix.diagonal fun _ => x) = M x := by
  let ρ := matrixRank hreg M k hk
  obtain ⟨u, hu⟩ := hreg x
  let f := x * u
  have hf : IsIdempotentElem f := by
    change x * u * (x * u) = x * u; rw [← mul_assoc, ← hu]
  have hfx : f * x = x := hu.symm
  have hMf : M f = M x := le_antisymm (M.mul_le_left x u) (hfx ▸ M.mul_le_left f x)
  have hρ_eq : ρ (Matrix.diagonal fun _ => x) = ρ (Matrix.diagonal fun _ => f) := by
    apply le_antisymm
    · have h : (Matrix.diagonal fun _ : Fin k => f) * (Matrix.diagonal fun _ => x) =
          Matrix.diagonal fun _ => x := by
        rw [Matrix.diagonal_mul_diagonal]; simp [hfx]
      exact h ▸ ρ.mul_le_left _ _
    · have h : (Matrix.diagonal fun _ : Fin k => x) * (Matrix.diagonal fun _ => u) =
          Matrix.diagonal fun _ => f := by
        rw [Matrix.diagonal_mul_diagonal]
      exact h ▸ ρ.mul_le_left _ _
  have hsum : (Matrix.diagonal fun _ : Fin k => f) = ∑ i : Fin k, Matrix.single i i f := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    · simp only [hab, ↓reduceIte]
      exact (Finset.sum_eq_zero fun i _ => by
        by_cases h : i = a
        · subst h; simp [hab]
        · simp [h]).symm
  rw [hρ_eq, hsum, (ρ.rank_sum_orthogonal Finset.univ (fun i : Fin k => Matrix.single i i f)
    (fun i _ => by change Matrix.single i i f * _ = _; rw [Matrix.single_mul_single_same, hf.eq])
    (fun i _ j _ hij => Matrix.single_mul_single_of_ne f i i j hij f)).2]
  dsimp only [ρ]
  simp_rw [matrixRank_single hreg M k hk]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    mul_div_cancel₀ _ hk', hMf]

end MatrixExtension

/-! ## Section 2: Characteristic-uniform corner packing -/

section CornerPackingAnyChar

variable {R : Type u} [Ring R]

/-- Central ring homomorphism from the center of `R` into a corner `g R g`. -/
private def centerToCorner {g : R} (hg : IsIdempotentElem g) :
    Subring.center R →+* hg.Corner where
  toFun z := ⟨z.val * g, (Subsemigroup.mem_corner_iff hg).mpr
    ⟨by rw [← mul_assoc, Subring.mem_center_iff.mp z.property g, mul_assoc, hg.eq],
     by rw [mul_assoc, hg.eq]⟩⟩
  map_one' := Subtype.ext (one_mul g)
  map_mul' z w := Subtype.ext (by
    change z.val * w.val * g = (z.val * g) * (w.val * g)
    rw [mul_assoc z.val g, ← mul_assoc g w.val, Subring.mem_center_iff.mp w.property g,
      mul_assoc, mul_assoc, hg.eq, ← mul_assoc])
  map_zero' := Subtype.ext (zero_mul g)
  map_add' z w := Subtype.ext (add_mul z.val w.val g)

private theorem centerToCorner_comm {g : R} (hg : IsIdempotentElem g)
    (z : Subring.center R) (x : hg.Corner) :
    centerToCorner hg z * x = x * centerToCorner hg z := by
  apply Subtype.ext
  change (z.val * g) * x.val = x.val * (z.val * g)
  calc
    (z.val * g) * x.val = z.val * (g * x.val) := mul_assoc _ _ _
    _ = z.val * x.val := by rw [Corner.mul_val hg x]
    _ = x.val * z.val := (Subring.mem_center_iff.mp z.property x.val).symm
    _ = (x.val * g) * z.val := by rw [Corner.val_mul hg x]
    _ = x.val * (g * z.val) := mul_assoc _ _ _
    _ = x.val * (z.val * g) := by rw [Subring.mem_center_iff.mp z.property g]

/-- Prime-characteristic corner packing: transfers an infinite `r`-separated set in `R` into the
base corner `g R g` by embedding `GaloisField p k` into `Matrix (Fin k) (Fin k) (g R g)` and
running central pencil tests inside its von Neumann regular centralizer. -/
private theorem exists_packing_in_base_char_pos (hreg : IsVonNeumannRegular R)
    (N : PseudoRankFunction R) {g : R} (hg : IsIdempotentElem g) (hNg_pos : 0 < N g)
    {m : ℕ} (hm_pos : 0 < m) (hNg : N g = 1 / (m : ℝ))
    (a b : Fin m → R) (hag : ∀ i, a i * g = a i) (hgb : ∀ i, g * b i = b i)
    (hunit : ∑ i, a i * b i = 1)
    (p : ℕ) (hp : Nat.Prime p) (hchar : CharP (Subring.center R) p)
    (E : Set R) {r : ℝ} (hr : 0 < r)
    (hE : E.Pairwise (fun x y => r ≤ N (x - y))) (hcard : Cardinal.aleph0 ≤ Cardinal.mk E) :
    let k := Nat.log 2 (⌈4 * (m : ℝ) / r⌉₊ + 2) + 1
    ∃ Q : Set hg.Corner,
      Q.Pairwise (fun x y => r / (8 * (k : ℝ)) ≤ N.corner hg hNg_pos (x - y)) ∧
      Cardinal.mk Q = Cardinal.mk E := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : CharP (Subring.center R) p := hchar
  let L := ⌈4 * (m : ℝ) / r⌉₊ + 1
  let k := Nat.log 2 (L + 1) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_gt : 4 * (m : ℝ) / r < (L : ℝ) := by
    have hceil : 4 * (m : ℝ) / r ≤ (⌈4 * (m : ℝ) / r⌉₊ : ℝ) := Nat.le_ceil _
    have hsucc : ((⌈4 * (m : ℝ) / r⌉₊ : ℝ)) < (L : ℝ) := by
      dsimp only [L]; push_cast; linarith
    exact hceil.trans_lt hsucc
  have hL' : 4 * (m : ℝ) < (L : ℝ) * r := (div_lt_iff₀ hr).mp hL_gt
  -- Setup `GaloisField p k` and verify it has at least `L` nonzero elements
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk.ne'
  have hcardFu : Fintype.card Fˣ = p ^ k - 1 := by
    rw [Fintype.card_units, hcardF]
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hL_lt_pk : L + 1 < p ^ k := by
    calc
      L + 1 < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two (L + 1)
      _ ≤ p ^ k := Nat.pow_le_pow_left hp_ge2 k
  have hL_le_Fu : L ≤ Fintype.card Fˣ := by omega
  let t : Fin L → F := fun i => ((Fintype.equivFin Fˣ).symm (Fin.castLE hL_le_Fu i) : F)
  have ht : Function.Injective t := fun i j h => by
    have h1 := Units.val_injective h
    have h2 := (Fintype.equivFin Fˣ).symm.injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have ht₀ : ∀ i, t i ≠ 0 := fun i => Units.ne_zero _
  have : Nonempty (Fin L) := ⟨⟨0, hL_pos⟩⟩
  -- Matrix ring `R_k = M_k(R)` with `ρ_R = matrixRank hreg N k hk` and corner `D = G_k.Corner`
  let R_k := Matrix (Fin k) (Fin k) R
  let ρ_R : PseudoRankFunction R_k := matrixRank hreg N k hk
  let G_k : R_k := Matrix.diagonal fun _ => g
  have hGk : IsIdempotentElem G_k := by
    change G_k * G_k = G_k
    dsimp only [G_k]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext _; exact hg.eq
  have hρGk : ρ_R G_k = N g := matrixRank_diagonal_const hreg N k hk g
  have hρGk_pos : 0 < ρ_R G_k := hρGk ▸ hNg_pos
  let D := hGk.Corner
  let ρ_D : PseudoRankFunction D := ρ_R.corner hGk hρGk_pos
  have hreg_Rk : IsVonNeumannRegular R_k := MP_2_P_14 k hk hreg
  have hreg_D : IsVonNeumannRegular D := Corner.isVonNeumannRegular hGk hreg_Rk
  -- Characteristic `p` maps into `Z(R)` and `hg.Corner`
  let zmodToCenter : ZMod p →+* Subring.center R := ZMod.castHom (dvd_refl p) (Subring.center R)
  let zmodToCorner : ZMod p →+* hg.Corner := (centerToCorner hg).comp zmodToCenter
  have hp_smul_R : ∀ x : R, p • x = 0 := by
    intro x
    have hpZ : ((p : ℕ) : Subring.center R) = 0 := CharP.cast_eq_zero (Subring.center R) p
    have hpR : ((p : ℕ) : R) = 0 := congrArg Subtype.val hpZ
    rw [nsmul_eq_mul, hpR, zero_mul]
  have hpk_smul_D : ∀ x : D, (p ^ k) • x = 0 := by
    intro x
    have hdiv : p ∣ p ^ k := dvd_pow_self p hk.ne'
    obtain ⟨q, hq⟩ := hdiv
    apply Subtype.ext
    ext i j
    change ((p ^ k) • x.val) i j = 0
    rw [hq, mul_comm, mul_nsmul, Matrix.smul_apply, hp_smul_R]
  -- Canonical ring hom `Matrix (Fin k) (Fin k) hg.Corner →+* D`
  let liftMat (A : Matrix (Fin k) (Fin k) hg.Corner) : R_k := fun i j => (A i j).val
  let toD : Matrix (Fin k) (Fin k) hg.Corner →+* D :=
    { toFun := fun A => ⟨liftMat A, (Subsemigroup.mem_corner_iff hGk).mpr
        ⟨by
          ext i j
          change (G_k * liftMat A) i j = liftMat A i j
          rw [Matrix.diagonal_mul]
          exact Corner.mul_val hg (A i j),
         by
          ext i j
          change (liftMat A * G_k) i j = liftMat A i j
          rw [Matrix.mul_diagonal]
          exact Corner.val_mul hg (A i j)⟩⟩
      map_one' := Subtype.ext (by
        ext i j
        change ((1 : Matrix (Fin k) (Fin k) hg.Corner) i j).val = G_k i j
        by_cases hij : i = j
        · subst hij; simp [G_k]; rfl
        · simp [G_k, hij]; rfl)
      map_mul' := fun A B => Subtype.ext (by
        ext i j
        change ((A * B) i j).val = ∑ l : Fin k, (A i l).val * (B l j).val
        rw [Matrix.mul_apply]
        let valAdd : hg.Corner →+ R := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
        exact map_sum valAdd _ _)
      map_zero' := Subtype.ext (by ext i j; rfl)
      map_add' := fun A B => Subtype.ext (by ext i j; rfl) }
  -- Embed `F = GaloisField p k` into `D` via `Algebra.leftMulMatrix` over `ZMod p`
  let bF : Module.Basis (Fin k) (ZMod p) F :=
    Module.finBasisOfFinrankEq (ZMod p) F (GaloisField.finrank p hk.ne')
  let ι_F : F →+* D := toD.comp (zmodToCorner.mapMatrix.comp (Algebra.leftMulMatrix bF).toRingHom)
  -- Centralizer `D' = Subring.centralizer (Set.range ι_F)`
  let D' : Subring D := Subring.centralizer (Set.range ι_F)
  have hι_mem : ∀ x : F, ι_F x ∈ D' := by
    intro x
    rw [Subring.mem_centralizer_iff]
    rintro _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  let ι_F' : F →+* D' := ι_F.codRestrict D' hι_mem
  let : Algebra F D' := ι_F'.toAlgebra' fun x d =>
    Subtype.ext (Subring.mem_centralizer_iff.mp d.property (ι_F x) ⟨x, rfl⟩)
  -- `D'` is von Neumann regular by averaging inner inverses over `Fˣ`
  have hreg_D' : IsVonNeumannRegular D' := by
    intro x
    obtain ⟨y, hy⟩ := hreg_D x.val
    let ybar : D := -(∑ u : Fˣ, ι_F (u : F) * y * ι_F ((u⁻¹ : Fˣ) : F))
    have hybar_mem : ybar ∈ D' := by
      rw [Subring.mem_centralizer_iff]
      rintro _ ⟨a, rfl⟩
      by_cases ha : a = 0
      · subst ha; simp
      · let v : Fˣ := Units.mk0 a ha
        have hconj : ι_F (v : F) * ybar * ι_F ((v⁻¹ : Fˣ) : F) = ybar := by
          have hneg : ∀ p q r : D, p * (-q) * r = -(p * q * r) := fun p q r => Subtype.ext (by
            change p.val * (-q.val) * r.val = -(p.val * q.val * r.val)
            rw [mul_neg, neg_mul])
          dsimp only [ybar]
          rw [hneg]
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u => ?_
          change ι_F (v : F) * (ι_F (u : F) * y * ι_F ((u⁻¹ : Fˣ) : F)) * ι_F ((v⁻¹ : Fˣ) : F) =
            ι_F ((v * u : Fˣ) : F) * y * ι_F (((v * u)⁻¹ : Fˣ) : F)
          simp only [Units.val_mul, mul_inv_rev, map_mul]
          noncomm_ring
        have hv_inv : ι_F ((v⁻¹ : Fˣ) : F) * ι_F (v : F) = 1 := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        calc
          ι_F a * ybar = (ι_F (v : F) * ybar * ι_F ((v⁻¹ : Fˣ) : F)) * ι_F (v : F) := by
            rw [mul_assoc, hv_inv, mul_one]; rfl
          _ = ybar * ι_F a := by rw [hconj]; rfl
    refine ⟨⟨ybar, hybar_mem⟩, Subtype.ext ?_⟩
    change x.val = x.val * ybar * x.val
    have hcomm : ∀ u : Fˣ, ι_F (u : F) * x.val = x.val * ι_F (u : F) := fun u =>
      Subring.mem_centralizer_iff.mp x.property (ι_F (u : F)) ⟨(u : F), rfl⟩
    have hprod : x.val * ybar * x.val = -((Fintype.card Fˣ) • x.val) := by
      have hneg : ∀ p q r : D, p * (-q) * r = -(p * q * r) := fun p q r => Subtype.ext (by
        change p.val * (-q.val) * r.val = -(p.val * q.val * r.val)
        rw [mul_neg, neg_mul])
      dsimp only [ybar]
      rw [hneg]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ u : Fˣ, x.val * (ι_F (u : F) * y * ι_F ((u⁻¹ : Fˣ) : F)) * x.val
            = ∑ u : Fˣ, ι_F (u : F) * (x.val * y * x.val) * ι_F ((u⁻¹ : Fˣ) : F) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [show x.val * (ι_F (u : F) * y * ι_F ((u⁻¹ : Fˣ) : F)) * x.val =
                (x.val * ι_F (u : F)) * y * (ι_F ((u⁻¹ : Fˣ) : F) * x.val) by noncomm_ring,
                ← hcomm u, hcomm u⁻¹]
              noncomm_ring
        _ = ∑ u : Fˣ, x.val := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← hy, mul_assoc, ← hcomm u⁻¹, ← mul_assoc, ← map_mul, ← Units.val_mul,
                mul_inv_cancel, Units.val_one, map_one, one_mul]
        _ = (Fintype.card Fˣ) • x.val := by simp [Finset.sum_const]
    rw [hprod]
    have hcard_add : Fintype.card Fˣ + 1 = p ^ k := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      omega
    have hsum0 : (Fintype.card Fˣ) • x.val + x.val = 0 := by
      calc
        (Fintype.card Fˣ) • x.val + x.val = (Fintype.card Fˣ + 1) • x.val := by
          rw [add_nsmul, one_nsmul]
        _ = (p ^ k) • x.val := by rw [hcard_add]
        _ = 0 := hpk_smul_D x.val
    exact eq_neg_of_add_eq_zero_right hsum0
  -- Restrict `ρ_D` to `D'`
  let ρ_D' : PseudoRankFunction D' :=
    { toFun := fun x => ρ_D x.val
      nonneg' := fun x => ρ_D.nonneg x.val
      map_one' := ρ_D.map_one
      mul_le_left' := fun x y => ρ_D.mul_le_left x.val y.val
      mul_le_right' := fun x y => ρ_D.mul_le_right x.val y.val
      add_of_orthogonal' := fun hx hy hxy hyx =>
        ρ_D.add_of_orthogonal (congrArg Subtype.val hx.eq) (congrArg Subtype.val hy.eq)
          (congrArg Subtype.val hxy) (congrArg Subtype.val hyx)
      add_le' := fun x y => ρ_D.add_le x.val y.val }
  -- Diagonal scalar embedding `diag_C' : hg.Corner →+* D'`
  have htoD_diag : ∀ c : hg.Corner,
      (toD (Matrix.diagonal fun _ => c)).val = Matrix.diagonal fun _ => c.val := by
    intro c
    ext i j
    change ((Matrix.diagonal fun _ : Fin k => c) i j).val = (Matrix.diagonal fun _ => c.val) i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]; rfl
  have hdiag_mem : ∀ c : hg.Corner, toD (Matrix.diagonal fun _ => c) ∈ D' := by
    intro c
    rw [Subring.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    apply Subtype.ext
    ext u v
    change ((ι_F x).val * (toD (Matrix.diagonal fun _ => c)).val) u v =
      ((toD (Matrix.diagonal fun _ => c)).val * (ι_F x).val) u v
    rw [htoD_diag c, Matrix.mul_diagonal, Matrix.diagonal_mul]
    set z := zmodToCenter (Algebra.leftMulMatrix bF x u v)
    change (centerToCorner hg z * c).val = (c * centerToCorner hg z).val
    exact congrArg Subtype.val (centerToCorner_comm hg z c)
  let diag_C' : hg.Corner →+* D' :=
    { toFun := fun c => ⟨toD (Matrix.diagonal fun _ => c), hdiag_mem c⟩
      map_one' := Subtype.ext (by
        change toD (Matrix.diagonal fun _ : Fin k => (1 : hg.Corner)) = 1
        rw [Matrix.diagonal_one, map_one])
      map_mul' := fun c₁ c₂ => Subtype.ext (by
        change toD (Matrix.diagonal fun _ => c₁ * c₂) =
          toD (Matrix.diagonal fun _ => c₁) * toD (Matrix.diagonal fun _ => c₂)
        rw [← map_mul, Matrix.diagonal_mul_diagonal])
      map_zero' := Subtype.ext (by
        change toD (Matrix.diagonal fun _ : Fin k => (0 : hg.Corner)) = 0
        rw [Matrix.diagonal_zero, map_zero])
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change toD (Matrix.diagonal fun _ => c₁ + c₂) =
          toD (Matrix.diagonal fun _ => c₁) + toD (Matrix.diagonal fun _ => c₂)
        rw [← map_add, Matrix.diagonal_add]) }
  -- Additive entry maps `R →+ hg.Corner`, `R →+ D'`, and entry projections `D' →+ hg.Corner`
  let entry (i j : Fin m) : R →+ hg.Corner :=
    { toFun := fun X => ⟨b i * X * a j, (Subsemigroup.mem_corner_iff hg).mpr
        ⟨by rw [← mul_assoc, ← mul_assoc, hgb], by rw [mul_assoc, hag]⟩⟩
      map_zero' := Subtype.ext (by change b i * 0 * a j = 0; simp)
      map_add' := fun X Y => Subtype.ext (by
        change b i * (X + Y) * a j = b i * X * a j + b i * Y * a j
        rw [mul_add, add_mul]) }
  let entry_D' (i j : Fin m) : R →+ D' := diag_C'.toAddMonoidHom.comp (entry i j)
  let entry_C (u v : Fin k) : D' →+ hg.Corner :=
    { toFun := fun A => ⟨A.val.val u v, (Subsemigroup.mem_corner_iff hg).mpr
        ⟨by
          have h1 := congrArg (fun X : R_k => X u v) (Corner.mul_val hGk A.val)
          change (G_k * A.val.val) u v = A.val.val u v at h1
          rw [Matrix.diagonal_mul] at h1
          exact h1,
         by
          have h2 := congrArg (fun X : R_k => X u v) (Corner.val_mul hGk A.val)
          change (A.val.val * G_k) u v = A.val.val u v at h2
          rw [Matrix.mul_diagonal] at h2
          exact h2⟩⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  -- Finite family of pencil-word tests followed by `(u, v)`-entry extraction into `hg.Corner`
  let T := Fin m × Fin m × Fin L
  let test (i : T) : R →+ D' :=
    ((LinearMap.lsmul F D' (t i.2.2)).toAddMonoidHom).comp (entry_D' i.1 i.2.1)
  let I := {l : List T // l.length ≤ L}
  have : Finite I := Finite.of_injective (fun l : I => fun idx : Fin L => l.val[idx.val]?) (by
    intro l l' h
    apply Subtype.ext
    apply List.ext_getElem?
    intro idx
    by_cases hidx : idx < L
    · exact congrFun h (⟨idx, hidx⟩ : Fin L)
    · rw [List.getElem?_eq_none (l.property.trans (Nat.le_of_not_gt hidx)),
        List.getElem?_eq_none (l'.property.trans (Nat.le_of_not_gt hidx))])
  let J := ULift.{u} (I × Fin k × Fin k)
  let word (l : I) : R →+ D' :=
    { toFun := fun X => (l.val.map (fun j => test j X)).sum
      map_zero' := by simp
      map_add' := fun X Y => by simp only [map_add, List.sum_map_add] }
  let f (idx : J) : R →+ hg.Corner :=
    (entry_C idx.down.2.1 idx.down.2.2).comp (word idx.down.1)
  let M_C := N.corner hg hNg_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine N.exists_packing_of_finite_tests M_C f E (by positivity : 0 < r / (8 * (k : ℝ))) hE hcard ?_
  intro X hX
  obtain ⟨l, hl, hgood⟩ := ρ_D'.exists_greedy_rank_word (fun i => test i X)
    (by positivity : 0 ≤ 1 / (L : ℝ)) (L := L) (by rw [mul_one_div_cancel (ne_of_gt hL_real)])
  let c : D' := word ⟨l, hl⟩ X
  have htest (i j : Fin m) (s : Fin L) :
      ρ_D' (c + t s • entry_D' i j X) ≤ ρ_D' c + 1 / (L : ℝ) := hgood (i, j, s)
  obtain ⟨z, hz⟩ := hreg_D' c
  have hres (i j : Fin m) :
      ρ_R ((G_k - c.val.val * z.val.val) * (Matrix.diagonal fun _ => b i) *
        (Matrix.diagonal fun _ => X) * (Matrix.diagonal fun _ => a j) *
        (G_k - z.val.val * c.val.val)) ≤ (1 / (L : ℝ) + 1 / (L : ℝ)) * N g := by
    have hh' := ρ_D'.rank_residual_le_of_pencil_tests hreg_D' t ht ht₀ hz.symm (htest i j)
    rw [Fintype.card_fin] at hh'
    have hdiag_entry : (entry_D' i j X).val.val =
        (Matrix.diagonal fun _ : Fin k => b i) * (Matrix.diagonal fun _ => X) *
          (Matrix.diagonal fun _ => a j) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      exact htoD_diag (entry i j X)
    change ρ_R ((G_k - c.val.val * z.val.val) * (entry_D' i j X).val.val *
      (G_k - z.val.val * c.val.val)) / ρ_R G_k ≤ _ at hh'
    rw [hρGk, hdiag_entry] at hh'
    simpa only [mul_assoc] using (div_le_iff₀ hNg_pos).mp hh'
  have hz' : c.val.val * z.val.val * c.val.val = c.val.val :=
    congrArg (fun d : D' => d.val.val) hz.symm
  have hlr : ρ_R (z.val.val * c.val.val) = ρ_R c.val.val :=
    ρ_R.rank_eq_of_left_factors (by rwa [← mul_assoc]) rfl
  have hrr : ρ_R (c.val.val * z.val.val) = ρ_R c.val.val :=
    le_antisymm (ρ_R.mul_le_left _ _)
      (by calc ρ_R c.val.val = ρ_R (c.val.val * z.val.val * c.val.val) := congrArg ρ_R hz'.symm
            _ ≤ ρ_R (c.val.val * z.val.val) := ρ_R.mul_le_left _ _)
  let A_leg (i : Fin m) : R_k := Matrix.diagonal fun _ => a i
  let B_leg (i : Fin m) : R_k := Matrix.diagonal fun _ => b i
  have hAg : ∀ i, A_leg i * G_k = A_leg i := fun i => by
    dsimp only [A_leg, G_k]; rw [Matrix.diagonal_mul_diagonal]; simp [hag]
  have hunit_k : ∑ i : Fin m, A_leg i * B_leg i = 1 := by
    ext u v
    rw [Matrix.sum_apply]
    change (∑ i : Fin m, (Matrix.diagonal (fun _ : Fin k => a i) *
      Matrix.diagonal (fun _ : Fin k => b i)) u v) = (1 : Matrix (Fin k) (Fin k) R) u v
    simp_rw [Matrix.diagonal_mul_diagonal]
    by_cases huv : u = v
    · subst huv; simp [hunit]
    · simp [huv]
  have hdecomp := ρ_R.rank_le_matrix_cuts A_leg B_leg hAg hunit_k
    (p := c.val.val * z.val.val) (k := G_k - z.val.val * c.val.val)
    (Matrix.diagonal fun _ => X)
  rw [sub_sub_cancel, hlr, hrr, matrixRank_diagonal_const hreg N k hk X] at hdecomp
  have hm_eq : (m : ℝ) * N g = 1 := by
    rw [hNg, mul_one_div_cancel (by exact_mod_cast hm_pos.ne')]
  have hscale : (m : ℝ) * ρ_R c.val.val = ρ_D' c := by
    change (m : ℝ) * ρ_R c.val.val = ρ_R c.val.val / ρ_R G_k
    rw [hρGk]
    apply (eq_div_iff hNg_pos.ne').mpr
    rw [mul_right_comm, hm_eq, one_mul]
  have hsum : (∑ i : Fin m, ∑ j : Fin m,
      ρ_R ((G_k - c.val.val * z.val.val) * B_leg i * (Matrix.diagonal fun _ => X) *
        A_leg j * (G_k - z.val.val * c.val.val))) ≤
      (m : ℝ) * ((m : ℝ) * ((1 / (L : ℝ) + 1 / (L : ℝ)) * N g)) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hres i j).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hrest : (m : ℝ) * ((m : ℝ) * ((1 / (L : ℝ) + 1 / (L : ℝ)) * N g)) ≤ r / 2 := by
    calc
      (m : ℝ) * ((m : ℝ) * ((1 / (L : ℝ) + 1 / (L : ℝ)) * N g))
          = ((m : ℝ) * N g) * (2 * (m : ℝ) / (L : ℝ)) := by ring
      _ = 2 * (m : ℝ) / (L : ℝ) := by rw [hm_eq, one_mul]
      _ ≤ r / 2 := (div_le_iff₀ hL_real).mpr (by linarith)
  rw [Fintype.card_fin, hscale] at hdecomp
  have hρc_ge : r / 4 ≤ ρ_D' c := by linarith [hsum.trans hrest]
  -- Extract a `(u, v)`-entry of `c` with large `M_C`-rank via subadditivity over `k²` matrix units
  have hc_sum : c.val.val = ∑ u : Fin k, ∑ v : Fin k, Matrix.single u v (c.val.val u v) := by
    ext a' b'
    simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single b']
      · simp
      · intro v _ hv; simp [hv]
      · simp
    · intro u _ hu
      exact Finset.sum_eq_zero fun v _ => by simp [hu]
    · simp
  have hρc_le : ρ_D' c ≤ ∑ u : Fin k, ∑ v : Fin k, M_C (entry_C u v c) / (k : ℝ) := by
    have h1 : ρ_R c.val.val ≤ ∑ u : Fin k, ∑ v : Fin k, N (c.val.val u v) / (k : ℝ) := by
      conv_lhs => rw [hc_sum]
      refine (ρ_R.rank_sum_le Finset.univ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (ρ_R.rank_sum_le Finset.univ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [matrixRank_single hreg N k hk]
    change ρ_R c.val.val / ρ_R G_k ≤ _
    rw [hρGk]
    calc
      ρ_R c.val.val / N g ≤ (∑ u : Fin k, ∑ v : Fin k, N (c.val.val u v) / (k : ℝ)) / N g :=
        div_le_div_of_nonneg_right h1 hNg_pos.le
      _ = ∑ u : Fin k, ∑ v : Fin k, M_C (entry_C u v c) / (k : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        change N (c.val.val u v) / (k : ℝ) * (N g)⁻¹ = N (c.val.val u v) / N g / (k : ℝ)
        rw [← div_eq_mul_inv, div_right_comm]
  have hex_uv : ∃ u v : Fin k, 2 * (r / (8 * (k : ℝ))) ≤ M_C (entry_C u v c) := by
    by_contra! hsmall
    have hsum_lt : (∑ u : Fin k, ∑ v : Fin k, M_C (entry_C u v c) / (k : ℝ)) <
        ∑ _u : Fin k, ∑ _v : Fin k, (2 * (r / (8 * (k : ℝ)))) / (k : ℝ) := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ =>
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ =>
          div_lt_div_of_pos_right (hsmall u v) hk_real
    have hrhs : (∑ _u : Fin k, ∑ _v : Fin k, (2 * (r / (8 * (k : ℝ)))) / (k : ℝ)) = r / 4 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      field_simp
      ring
    linarith [hρc_ge.trans hρc_le, hrhs ▸ hsum_lt]
  obtain ⟨u, v, huv⟩ := hex_uv
  exact ⟨⟨(⟨l, hl⟩, u, v)⟩, huv⟩

/-- **Characteristic-uniform corner packing**:
In any simple von Neumann regular ring `R` with a pseudo-rank function `N`, given idempotents
`g ≤ h` with `0 < N h`, `N g = 1 / m` (`0 < m`), matrix-unit legs `a, b : Fin m → R` for `g`,
and an infinite `r`-separated set `E ⊆ R` (`0 < r`), there exist `k` with
`1 ≤ k ≤ Nat.log 2 (⌈4 * m / r⌉₊ + 2) + 2` and a subset `E' ⊆ hh.Corner` of the same cardinality
`#E' = #E` that is `(r / (8 * k) * (1 / (m * N h)))`-separated for `N.corner hh hNh`. -/
theorem exists_corner_packing_any_char
    (hsim : IsSimpleRing R) (hreg : IsVonNeumannRegular R) (N : PseudoRankFunction R)
    {h g : R} (hh : IsIdempotentElem h) (hg : IsIdempotentElem g)
    (hhg : h * g = g) (hgh : g * h = g) (hNh : 0 < N h)
    {m : ℕ} (hm : 0 < m) (hNg : N g = 1 / (m : ℝ))
    (a b : Fin m → R) (hag : ∀ i, a i * g = a i) (hgb : ∀ i, g * b i = b i)
    (hunit : ∑ i, a i * b i = 1)
    (E : Set R) {r : ℝ} (hr : 0 < r)
    (hE : E.Pairwise (fun x y => r ≤ N (x - y))) (hcard : Cardinal.aleph0 ≤ Cardinal.mk E) :
    ∃ (k : ℕ) (E' : Set hh.Corner),
      1 ≤ k ∧ k ≤ Nat.log 2 (⌈4 * (m : ℝ) / r⌉₊ + 2) + 2 ∧
      Cardinal.mk E' = Cardinal.mk E ∧
      E'.Pairwise (fun x y =>
        r / (8 * (k : ℝ)) * (1 / ((m : ℝ) * N h)) ≤ N.corner hh hNh (x - y)) := by
  have hNg_pos : 0 < N g := by rw [hNg]; positivity
  -- First obtain a packing in `hg.Corner` (splitting on `ringChar (Subring.center R)`)
  have hbase : ∃ (k : ℕ) (Q : Set hg.Corner),
      1 ≤ k ∧ k ≤ Nat.log 2 (⌈4 * (m : ℝ) / r⌉₊ + 2) + 2 ∧
      Cardinal.mk Q = Cardinal.mk E ∧
      Q.Pairwise (fun x y => r / (8 * (k : ℝ)) ≤ N.corner hg hNg_pos (x - y)) := by
    let : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
    rcases CharP.char_is_prime_or_zero (Subring.center R) (ringChar (Subring.center R)) with
      hp | hzero
    · have hchar : CharP (Subring.center R) (ringChar (Subring.center R)) :=
        ringChar.charP (Subring.center R)
      obtain ⟨Q, hQsep, hQcard⟩ := exists_packing_in_base_char_pos hreg N hg hNg_pos hm hNg
        a b hag hgb hunit (ringChar (Subring.center R)) hp hchar E hr hE hcard
      refine ⟨Nat.log 2 (⌈4 * (m : ℝ) / r⌉₊ + 2) + 1, Q, Nat.succ_le_succ (Nat.zero_le _),
        Nat.le_succ _, hQcard, hQsep⟩
    · have hchar0 : CharP (Subring.center R) 0 := hzero ▸ ringChar.charP (Subring.center R)
      have : CharZero (Subring.center R) := CharP.charP_to_charZero (Subring.center R)
      let : Algebra (Subring.center R) hg.Corner :=
        (centerToCorner hg).toAlgebra' (centerToCorner_comm hg)
      have hm_eq : (m : ℝ) * N g = 1 := by
        rw [hNg, mul_one_div_cancel (by exact_mod_cast hm.ne')]
      obtain ⟨Q, hQsep, hQcard⟩ :=
        N.exists_packing_in_matrix_base hg hNg_pos hreg (K := Subring.center R)
          a b hag hgb hunit hm_eq E hr hE hcard
      refine ⟨1, Q, le_rfl, by omega, hQcard, ?_⟩
      simpa using hQsep
  obtain ⟨k, Q, hk1, hk_le, hQcard, hQsep⟩ := hbase
  -- Push the packing from `hg.Corner` into `hh.Corner` via `g ≤ h`
  let incl : hg.Corner → hh.Corner := fun x =>
    ⟨x.val, (Subsemigroup.mem_corner_iff hh).mpr
      ⟨by rw [← Corner.mul_val hg x, ← mul_assoc, hhg],
       by rw [← Corner.val_mul hg x, mul_assoc, hgh]⟩⟩
  have hincl_inj : Function.Injective incl := fun x y hxy =>
    Subtype.ext (congrArg (fun z : hh.Corner => z.val) hxy)
  refine ⟨k, incl '' Q, hk1, hk_le, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq hincl_inj, hQcard]
  · rintro _ ⟨x, hxQ, rfl⟩ _ ⟨y, hyQ, rfl⟩ hne
    have hxy : x ≠ y := fun h => hne (congrArg incl h)
    have hsep := hQsep hxQ hyQ hxy
    have hscale : N.corner hh hNh (incl x - incl y) =
        N.corner hg hNg_pos (x - y) * (1 / ((m : ℝ) * N h)) := by
      change N (x.val - y.val) / N h = N (x.val - y.val) / N g * (1 / ((m : ℝ) * N h))
      rw [hNg]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hNh_ne : N h ≠ 0 := hNh.ne'
      field_simp
    rw [hscale]
    exact mul_le_mul_of_nonneg_right hsep (by positivity)

end CornerPackingAnyChar

end DartLean.CornerPacking
