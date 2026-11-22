module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

universe u

namespace DartLean

/-! # `T_100684` — ¬IBN ∧ nonzero socle (right) ⟹ ¬ACC principal (right)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Stated for left ideals (the theorem applies it to `Rᵐᵒᵖ`).  Let `W` be a minimal left ideal of a
ring `R` without IBN and `H` the isotypic component of type `W` of `_R R` (a two-sided ideal).
1. *`H` is not finitely generated*: otherwise `End_R(H)` is semisimple Artinian, so has IBN, and
   right multiplication gives a ring map `R → End_R(H)ᵒᵖ`, along which IBN pulls back.  So `H`
   contains an independent sequence of copies of `W`: an injective `ψ : W^(ℕ) → R`.
2. *A sequence in `W`* (`NonIBNSocle.exists_seq`, from the shared lemma
   `NonIBNSocle.invariantBasisNumber_of_ann`): `0 ≠ w_k ∈ W` and `a_k` with `a_k w_k = w_k`,
   `a_k w_j = 0` for `j < k`.
3. *The chain*: `x_k = ψ(w₀, …, w_{k-1}, 0, …)`.  Then `(1 - a_k) x_{k+1} = x_k`, so
   `R x_k ⊆ R x_{k+1}`, and `x_{k+1} ∉ R x_k` because the `k`-th coordinate of anything in
   `R x_k` is `0`.  This strictly ascending chain of principal left ideals contradicts ACC
   principal; in `Rᵐᵒᵖ` it is DaRT's side-3 statement.
The proof needs neither the density theorem nor a dimension count `dim_D W = ∞`; steps 1–2
suffice.
-/

namespace T100684

variable {R : Type u} [Ring R]

open NonIBNSocle

/-- Right multiplication on a two-sided ideal, as a ring map to the opposite endomorphism ring. -/
def rightMul (H : Ideal R) [H.IsTwoSided] : R →+* (Module.End R H)ᵐᵒᵖ where
  toFun r := MulOpposite.op ((LinearMap.toSpanSingleton R R r).restrict (p := H) (q := H)
    fun x hx => by simpa [toSpanSingleton_apply_mul] using Ideal.mul_mem_right r H hx)
  map_one' := MulOpposite.unop_injective (LinearMap.ext fun x => Subtype.ext (by simp))
  map_mul' r s := MulOpposite.unop_injective (LinearMap.ext fun x => Subtype.ext (by
    simp [mul_assoc]))
  map_zero' := MulOpposite.unop_injective (LinearMap.ext fun x => Subtype.ext (by simp))
  map_add' r s := MulOpposite.unop_injective (LinearMap.ext fun x => Subtype.ext (by
    simp [mul_add]))

theorem core (hsoc : Ring.socle R ≠ ⊥) (hnot : ¬ InvariantBasisNumber R) :
    ¬ P_88.toPred R := by
  classical
  obtain ⟨W, hW⟩ := exists_isAtom hsoc
  have : IsSimpleModule R W := isSimpleModule_iff_isAtom.mpr hW
  set H : Ideal R := isotypicComponent R R W with hH
  have hWH : W ≤ H := Submodule.le_isotypicComponent W
  -- Step 1: `H` is not finitely generated.
  have hnf : ¬ Module.Finite R H := by
    intro hfin
    have : H.IsTwoSided :=
      isFullyInvariant_iff_isTwoSided.mp (Submodule.IsFullyInvariant.isotypicComponent R R W)
    have : IsSemisimpleRing (Module.End R H) := IsSemisimpleRing.moduleEnd R H
    have : Nontrivial H := by
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).mp hW.1
      exact ⟨⟨⟨w, hWH hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
    have : InvariantBasisNumber (Module.End R H)ᵐᵒᵖ :=
      MulOpposite.invariantBasisNumber_iff.mpr inferInstance
    exact hnot (invariantBasisNumber_of_ringHom (rightMul H))
  obtain ⟨ι, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent R R W).linearEquiv_finsupp
  have hinf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hnf (Module.Finite.equiv e.symm)
  let emb := Infinite.natEmbedding ι
  let ψ : (ℕ →₀ W) →ₗ[R] R :=
    H.subtype ∘ₗ e.symm.toLinearMap ∘ₗ Finsupp.lmapDomain W R emb
  have hψ : Function.Injective ψ :=
    Subtype.val_injective.comp (e.symm.injective.comp (Finsupp.mapDomain_injective emb.injective))
  -- Step 2: the sequence in `W`.
  obtain ⟨w, a, hwW, hw0, haw, hann⟩ := exists_seq hW hnot
  let v : ℕ → (ℕ →₀ W) := fun k =>
    ∑ j ∈ Finset.range k, Finsupp.single j (⟨w j, hwW j⟩ : W)
  have hvk : ∀ k, v k k = 0 := by
    intro k
    simp only [v, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp [show j ≠ k by omega]
  have hvs : ∀ k, v (k + 1) = v k + Finsupp.single k (⟨w k, hwW k⟩ : W) := fun k =>
    Finset.sum_range_succ _ _
  have hproj : ∀ k, (1 - a k) • v (k + 1) = v k := by
    intro k
    rw [hvs, smul_add, Finsupp.smul_single]
    have h0 : ((1 - a k) • (⟨w k, hwW k⟩ : W)) = 0 :=
      Subtype.ext (by simp [sub_mul, haw k])
    rw [h0, Finsupp.single_zero, add_zero]
    simp only [v, Finset.smul_sum, Finsupp.smul_single]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    exact Subtype.ext (by simp [sub_mul, hann j k (Finset.mem_range.mp hj)])
  -- Step 3: the chain.
  intro h88
  let f : ℕ → {I : Ideal R // I.IsPrincipal} := fun k => ⟨Ideal.span {ψ (v k)}, ⟨⟨_, rfl⟩⟩⟩
  refine @not_strictMono_of_wellFoundedGT _ _ _ h88 _ _ _ f (strictMono_nat_of_lt_succ fun k => ?_)
  change Ideal.span {ψ (v k)} < Ideal.span {ψ (v (k + 1))}
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨1 - a k, by rw [← smul_eq_mul, ← ψ.map_smul, hproj]⟩
  · have hmem : ψ (v (k + 1)) ∈ Ideal.span {ψ (v k)} := heq ▸ Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← smul_eq_mul, ← ψ.map_smul] at hc
    have hv := congrArg (fun g : ℕ →₀ W => (g k : R)) (hψ hc)
    simp only [Finsupp.smul_apply, hvk, smul_zero, hvs, Finsupp.add_apply,
      Finsupp.single_eq_same, ZeroMemClass.coe_zero, zero_add] at hv
    exact hw0 k hv.symm

end T100684

/-- **T_100684**: a ring without IBN and with nonzero right socle fails ACC on principal right
ideals. -/
@[dart_ring_theorem]
theorem T_100684 {R : Type u} [Ring R] :
    ¬ P_44 R ∧ P_100.right R → ¬ P_88.right R :=
  fun ⟨h44, h100⟩ => T100684.core h100 fun h => h44 (MulOpposite.invariantBasisNumber_iff.mp h)

/-- **T_100684, mirror**: no IBN ∧ nonzero left socle ⟹ no ACC on principal left ideals. -/
theorem T_100684_left {R : Type u} [Ring R] (h44 : ¬ P_44 R) (h100 : P_100.left R) :
    ¬ P_88.left R :=
  T100684.core h100 h44

end DartLean
