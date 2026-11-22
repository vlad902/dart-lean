module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.Slop.RingProperties.P_74.Def
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DartLean

/-! # Rings of `ω × ω` matrices are left primitive

If a subring `S` of the column-finite matrix ring `Module.End K (ι →₀ K)` contains **every**
rank-one map `rankOne i w : v ↦ v i • w`, then the standard module `V = ι →₀ K` is a *faithful
simple* left `S`-module, so `S` is left primitive (`PROP_000074`).

Simplicity: if `0 ≠ v ∈ N` for a submodule `N`, pick `i` with `v i ≠ 0`; then for any `w`,
`rankOne i ((v i)⁻¹ • w) · v = w`, so `N = ⊤`.  Faithfulness is immediate from injectivity of the
representation.

This is DART's reason for both `RING_000173` (*"ring contains a copy of a standard module, which
remains faithful"*) and `RING_000174` (*"`⊕ℚ` remains a faithful simple module"*). -/

namespace EndFinsupp

section Primitive

universe u

variable {K ι S : Type u} [DivisionRing K] [Ring S] (φ : S →+* Module.End K (ι →₀ K))

/-- The standard module `ι →₀ K` viewed as an `S`-module along `φ`. -/
@[instance_reducible]
noncomputable def stdModule : Module S (ι →₀ K) :=
  Module.compHom (ι →₀ K) φ

theorem stdModule_smul (s : S) (v : ι →₀ K) :
    letI := stdModule φ
    s • v = φ s v := rfl

/-- **A subring of `CFM_ι(K)` containing all rank-one maps is left primitive.** -/
theorem P_74_left_of_rankOne [Nonempty ι] (hinj : Function.Injective φ)
    (hmem : ∀ (i : ι) (w : ι →₀ K), rankOne i w ∈ Set.range φ) : P_74.left S := by
  let : Module S (ι →₀ K) := stdModule φ
  have hsmul : ∀ (s : S) (v : ι →₀ K), s • v = φ s v := fun _ _ => rfl
  have hnt : Nontrivial (ι →₀ K) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨⟨Finsupp.single i 1, 0, Finsupp.single_ne_zero.mpr one_ne_zero⟩⟩
  refine ⟨ι →₀ K, inferInstance, inferInstance, ?_, ?_⟩
  · -- simple
    have htop : ∀ N : Submodule S (ι →₀ K), N ≠ ⊥ → N = ⊤ := by
      intro N hN
      obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra hc
        exact hv0 (Finsupp.ext fun i => not_not.mp fun h => hc ⟨i, h⟩)
      refine eq_top_iff.mpr fun w _ => ?_
      obtain ⟨s, hs⟩ := hmem i ((v i)⁻¹ • w)
      have : s • v = w := by
        rw [hsmul, hs, rankOne_apply, smul_smul, mul_inv_cancel₀ hi, one_smul]
      exact this ▸ N.smul_mem s hvN
    have : Nontrivial (Submodule S (ι →₀ K)) := ⟨⊥, ⊤, bot_ne_top⟩
    have : IsSimpleOrder (Submodule S (ι →₀ K)) :=
      ⟨fun N => or_iff_not_imp_left.mpr (htop N)⟩
    exact ⟨⟩
  · refine ⟨fun {s t} h => hinj (LinearMap.ext fun v => ?_)⟩
    have := h v
    rwa [hsmul, hsmul] at this

end Primitive

end EndFinsupp

/-! ### The opposite of a full linear ring is left primitive

The section above shows that a subring of `CFM_ι(K)` containing all rank-one maps is **left**
primitive, via the standard module `V`.  This section supplies the missing *right*-hand half for the
**full** endomorphism ring: `Module.End K V` is right primitive, i.e. `(Module.End K V)ᵐᵒᵖ` is
left primitive, with faithful simple module the **dual space** `V* = Module.Dual K V` under

`(op f) • λ = λ ∘ f`.

*Simplicity.*  Given `0 ≠ λ ∈ V*` pick `v₀` with `λ v₀ = 1`.  For an arbitrary `μ ∈ V*` the
endomorphism `f = (w ↦ μ w • v₀)` (`LinearMap.smulRight μ v₀`) satisfies `λ ∘ f = μ`, so every
nonzero `Endᵐᵒᵖ`-submodule of `V*` is everything.  (This is the point where *fullness* of the
endomorphism ring is used — `smulRight μ v₀` is a rank-one map, but its "column" `μ` is an
arbitrary functional, not a coordinate functional, so this argument does **not** apply verbatim to
a proper subring of `CFM_ι(K)` such as the column-finite matrices with only finitely-supported
rows.)

*Faithfulness.*  Functionals separate points of a projective module
(`Module.forall_dual_apply_eq_zero_iff`).

Note `V*` is enormous (`dim V* = 𝔠` for `dim V = ℵ₀`), which is why the two sides of primitivity
for a full linear ring use genuinely different modules, even though both hold. -/

namespace EndDual

universe u

variable (K V : Type u) [Field K] [AddCommGroup V] [Module K V]

/-- Precomposition, as a ring hom out of the opposite endomorphism ring: `op f ↦ (λ ↦ λ ∘ f)`. -/
def dualOpHom : (Module.End K V)ᵐᵒᵖ →+* Module.End K (Module.Dual K V) where
  toFun f := f.unop.dualMap
  map_one' := LinearMap.dualMap_id
  map_mul' _ _ := rfl
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The dual space as a left `(Module.End K V)ᵐᵒᵖ`-module. -/
@[instance_reducible]
def dualModule : Module (Module.End K V)ᵐᵒᵖ (Module.Dual K V) :=
  Module.compHom _ (dualOpHom K V)

theorem dualModule_smul (f : (Module.End K V)ᵐᵒᵖ) (l : Module.Dual K V) :
    letI := dualModule K V
    f • l = l.comp f.unop := rfl

/-- **A full linear ring over a field is right primitive**: `(Module.End K V)ᵐᵒᵖ` has the faithful
simple left module `Module.Dual K V`. -/
theorem P_74_left_endOp [Nontrivial V] : P_74.left (Module.End K V)ᵐᵒᵖ := by
  let : Module (Module.End K V)ᵐᵒᵖ (Module.Dual K V) := dualModule K V
  have hsmul : ∀ (f : (Module.End K V)ᵐᵒᵖ) (l : Module.Dual K V), f • l = l.comp f.unop :=
    fun _ _ => rfl
  have hsep : ∀ v : V, (∀ l : Module.Dual K V, l v = 0) → v = 0 :=
    fun v => (Module.forall_dual_apply_eq_zero_iff K v).mp
  have hnt : Nontrivial (Module.Dual K V) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ : ∃ l : Module.Dual K V, l v ≠ 0 := by
      by_contra hc
      exact hv (hsep v (by simpa using hc))
    exact ⟨0, l, fun h => hl (by rw [← h]; rfl)⟩
  refine ⟨Module.Dual K V, inferInstance, inferInstance, ?_, ?_⟩
  · have htop : ∀ N : Submodule (Module.End K V)ᵐᵒᵖ (Module.Dual K V), N ≠ ⊥ → N = ⊤ := by
      intro N hN
      obtain ⟨l, hlN, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
        by_contra hc
        exact hl0 (LinearMap.ext fun v => not_not.mp fun h => hc ⟨v, h⟩)
      set v₀ : V := (l v)⁻¹ • v with hv₀
      have hlv₀ : l v₀ = 1 := by
        rw [hv₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
      refine eq_top_iff.mpr fun μ _ => ?_
      have hmul : (MulOpposite.op (LinearMap.smulRight μ v₀)) • l = μ := by
        rw [hsmul]
        refine LinearMap.ext fun w => ?_
        change l (μ w • v₀) = μ w
        rw [map_smul, smul_eq_mul, hlv₀, mul_one]
      exact hmul ▸ N.smul_mem _ hlN
    have : Nontrivial (Submodule (Module.End K V)ᵐᵒᵖ (Module.Dual K V)) := ⟨⊥, ⊤, bot_ne_top⟩
    have : IsSimpleOrder (Submodule (Module.End K V)ᵐᵒᵖ (Module.Dual K V)) :=
      ⟨fun N => or_iff_not_imp_left.mpr (htop N)⟩
    exact ⟨⟩
  · refine ⟨fun {f g} h => MulOpposite.unop_injective (LinearMap.ext fun v => ?_)⟩
    have hz : ∀ l : Module.Dual K V, l (f.unop v - g.unop v) = 0 := by
      intro l
      have := congrArg (fun m : Module.Dual K V => m v) (h l)
      simp only [hsmul, LinearMap.comp_apply] at this
      rw [map_sub, this, sub_self]
    exact sub_eq_zero.mp (hsep _ hz)

end EndDual

end DartLean
