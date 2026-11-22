module

public import DartLean.Slop.Rings.R_208.Def
public import DartLean.Slop.Rings.R_208.PiCuspNotJapaneseQ
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000208` is not universally Japanese (`PROP_000139`, **lacks**)

The factor `R_N = ℚ[x, y₁, …, y_N]/(xyᵢ)` maps onto the multiplicity-`m` cusp
`ℚ[t^m, …, t^{2m-1}] = ℚ + t^m ℚ[t]` for every `m ≤ N` (`x ↦ 0`, `y_{j+1} ↦ t^{m+j}` for `j < m`,
the other `yᵢ ↦ 0`).  Taking `m = 2^{⌊log₂ N⌋}` in the `N`-th factor, `R_208` surjects onto the
cusp product `∏ᵢ Sᵢ` of `PiCuspNotJapaneseQ` and hence onto its ultraproduct `A`, a finite-type
domain `R_208`-algebra that is not even N-1 (`R_208.cuspDatum.not_isJapanese_Aq`: the char-`0`
version of the `MP_6` refutation, with linear algebra over `ℚ` replacing the `𝔽₂` pigeonhole).

This replaces the write-up's multi-variable family `ℚ[s_j², s_j³]` by one-variable cusps of
growing multiplicity; the mechanism (unbounded normalization complexity seen by the ultraproduct)
is the same. -/

namespace R_208.UJ

open Polynomial in
/-- The images of the variables: `y_{j+1} ↦ t^{m+j}` for `j < m`, else `0`. -/
noncomputable def gv (N m : ℕ) (j : Fin N) : ℚ[X] := if (j : ℕ) < m then Polynomial.X ^ (m + j) else 0

open Polynomial in
/-- `ℚ[x, y₁, …, y_N] → ℚ[t]`. -/
noncomputable def Φ0 (N m : ℕ) : Poly208 N →+* ℚ[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.evalRingHom 0)) (gv N m)

noncomputable def Φ (N m : ℕ) : Factor208 N →+* Polynomial ℚ :=
  Ideal.Quotient.lift _ (Φ0 N m) (fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        simp [Φ0, x208]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero])

theorem gv_mem {N m : ℕ} (j : Fin N) : gv N m j ∈ Cusp.cusp ℚ m := by
  unfold gv
  split_ifs with h
  · exact Algebra.subset_adjoin (Cusp.mem_cuspGens ℚ (i := m) (m := m + j) (by omega) (by omega))
  · exact zero_mem _

theorem Φ_mem {N m : ℕ} (a : Factor208 N) : Φ N m a ∈ Cusp.cusp ℚ m := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Φ0 N m p ∈ _
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp only [Φ0, eval₂Hom_C, RingHom.coe_comp, Function.comp_apply]
      exact Subalgebra.algebraMap_mem _ (Polynomial.eval 0 c)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      simp only [Φ0, eval₂Hom_X']
      exact gv_mem j

/-- Corestricted to the cusp. -/
noncomputable def θ (N m : ℕ) : Factor208 N →+* Cusp.cusp ℚ m :=
  (Φ N m).codRestrict (Cusp.cusp ℚ m) Φ_mem

theorem θ_surjective {N m : ℕ} (hm : m ≤ N) : Function.Surjective (θ N m) := by
  rintro ⟨z, hz⟩
  have key : ∃ a, Φ N m a = z := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
        obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
        refine ⟨Ideal.Quotient.mk _ (X ⟨k - m, by omega⟩), ?_⟩
        change Φ0 N m (X _) = _
        have hk : k - m < m := by omega
        simp only [Φ0, eval₂Hom_X', gv, hk, ↓reduceIte]
        rw [show m + (k - m) = k by omega]
    | algebraMap r =>
        refine ⟨Ideal.Quotient.mk _ (C (Polynomial.C r)), ?_⟩
        change Φ0 N m (C _) = _
        simp [Φ0]
    | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | mul x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a * b, by rw [map_mul, ha, hb]⟩
  obtain ⟨a, ha⟩ := key
  exact ⟨a, Subtype.ext ha⟩

theorem mlt_le (n : ℕ) : PiConductor.mlt n ≤ n + 1 :=
  Nat.pow_log_le_self 2 (by omega)

/-- `R_208 ↠ ∏ᵢ Sᵢ`. -/
noncomputable def Ψ : R_208 →+* R_208.cuspDatum.Pr :=
  RingHom.pi fun n => (θ (n + 1) (PiConductor.mlt n)).comp
    (Pi.evalRingHom (fun n : ℕ => Factor208 (n + 1)) n)

theorem Ψ_surjective : Function.Surjective Ψ := by
  intro b
  choose a ha using fun n => θ_surjective (mlt_le n) (b n)
  exact ⟨a, funext fun n => ha n⟩

/-- `R_208 ↠ A`. -/
noncomputable def toAq : R_208 →+* R_208.cuspDatum.Aq := R_208.cuspDatum.qk.comp Ψ

theorem toAq_surjective : Function.Surjective toAq :=
  Ideal.Quotient.mk_surjective.comp Ψ_surjective

end R_208.UJ

open R_208.UJ in
/-- **`RING_000208` is not universally Japanese.** -/
@[dart_ring_property]
theorem not_P_139_R_208 : ¬ P_139 R_208 := by
  rintro ⟨_, hJ⟩
  let _ : Algebra R_208 R_208.cuspDatum.Aq := toAq.toAlgebra
  have hft : Algebra.FiniteType R_208 R_208.cuspDatum.Aq :=
    RingHom.FiniteType.of_surjective toAq toAq_surjective
  exact R_208.cuspDatum.not_isJapanese_Aq (hJ R_208.cuspDatum.Aq hft inferInstance)

end DartLean
