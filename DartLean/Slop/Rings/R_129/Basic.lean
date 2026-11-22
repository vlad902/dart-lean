module

public import DartLean.Slop.Valuation.CoeffFiniteSubringDVR
public import DartLean.Slop.Rings.R_129.Def

@[expose] public section

namespace DartLean

open PowerSeries

universe u

/-! # `RING_000129` is a discrete valuation ring with uniformizer `x`

Everything DaRT records about `RING_000129` on the "positive" side — principal ideal domain,
Dedekind domain, regular local, Krull dimension `1` — is a consequence of the single structural
fact proved in `DartLean/Slop/Valuation/CoeffFiniteSubringDVR.lean`: for *any* field extension `K / F`, the
subring `coeffFiniteSubring F ⊆ K⟦X⟧` is a discrete valuation ring with uniformizer `X`.

For `RING_000129`, `F = kᵖ` and `K = k`; the DVR structure does not use `[k : kᵖ] = ∞` at all
(that hypothesis is what makes the ring fail to be Grothendieck, Nagata and complete). -/

/-- **`RING_000129` is a discrete valuation ring**, with uniformizer `x`. -/
instance (prm : R_129.Param.{u}) : IsDiscreteValuationRing (R_129 prm) :=
  inferInstanceAs
    (IsDiscreteValuationRing ↥(coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)))

/-- `R_129 ⊆ k⟦x⟧`, as a ring homomorphism. -/
noncomputable def R_129.emb (prm : R_129.Param.{u}) : R_129 prm →+* R_129A prm :=
  (coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)).subtype

theorem R_129.emb_injective (prm : R_129.Param.{u}) : Function.Injective (R_129.emb prm) :=
  Subtype.val_injective

@[simp] theorem R_129.emb_mk (prm : R_129.Param.{u}) (f : R_129A prm)
    (hf : f ∈ coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)) :
    R_129.emb prm ⟨f, hf⟩ = f := rfl

theorem R_129.coeffFinite_emb (prm : R_129.Param.{u}) (r : R_129 prm) :
    CoeffFinite ↥(R_129Pth prm) (R_129.emb prm r) := r.property

/-- The uniformizer `x ∈ R_129`. -/
noncomputable def R_129.X (prm : R_129.Param.{u}) : R_129 prm :=
  subX (K := R_129K prm) ↥(R_129Pth prm)

@[simp] theorem R_129.emb_X (prm : R_129.Param.{u}) :
    R_129.emb prm (R_129.X prm) = PowerSeries.X := rfl

/-- Every element of `k` is integral over `kᵖ`: `c` is a root of `Xᵖ − cᵖ`. -/
theorem R_129_isIntegral (prm : R_129.Param.{u}) (c : R_129K prm) :
    IsIntegral ↥(R_129Pth prm) c := by
  have hc : c ^ prm.p ∈ R_129Pth prm := ⟨c, by simp [frobenius_def]⟩
  refine ⟨Polynomial.X ^ prm.p - Polynomial.C ⟨c ^ prm.p, hc⟩, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ prm.pp.out.ne_zero
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [show (algebraMap ↥(R_129Pth prm) (R_129K prm)) ⟨c ^ prm.p, hc⟩ = c ^ prm.p from rfl,
      sub_self]

/-- Constants lie in `R_129`: `k ⊆ R_129`. -/
theorem R_129_C_mem (prm : R_129.Param.{u}) (c : R_129K prm) :
    (PowerSeries.C c : R_129A prm) ∈ coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm) :=
  C_mem_coeffFiniteSubring (R_129_isIntegral prm c)

/-- `kᵖ ⊆ kᵖ`: every `p`-th power in `k` lies in `⊥ : IntermediateField kᵖ k`. -/
theorem R_129.pow_mem_bot (prm : R_129.Param.{u}) (c : R_129K prm) :
    c ^ prm.p ∈ (⊥ : IntermediateField ↥(R_129Pth prm) (R_129K prm)) :=
  (IntermediateField.mem_bot).mpr ⟨⟨c ^ prm.p, ⟨c, by simp [frobenius_def]⟩⟩, rfl⟩

/-- **`R_129 ≠ k⟦x⟧`**: because `[k : kᵖ] = ∞`, some power series has coefficients generating an
infinite extension of `kᵖ`. -/
theorem exists_not_coeffFinite_R_129 (prm : R_129.Param.{u}) :
    ∃ a : R_129A prm, ¬ CoeffFinite ↥(R_129Pth prm) a :=
  exists_not_coeffFinite prm.infinite_index

end DartLean
