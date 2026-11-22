module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

namespace DartLean

universe u

open TrivSqZeroExt

/-! # Faith's lemma: a self-injective trivial extension forces the bimodule to be injective

C. Faith, *Self-injective rings*, Proc. Amer. Math. Soc. **77** (1979), no. 2, 157–164, studies the **split-null** (or
trivial, or semidirect-product) extension `R = (B, E)` of a `B`-bimodule `E`, which is Mathlib's
`TrivSqZeroExt B E`:

> **(2.2)** `R` is right self-injective iff `E` is injective in `mod-B`, and `B = End E_B`
> canonically.

Only the **forward** half of (2.2) is formalized here — "`R` right self-injective ⟹ `E_B`
injective" — because that is what refutes a one-sided PF cell; the `End`-canonicity condition is
not needed for it.  Faith proves this half as the converse part of his Lemma 1 (p. 157), by citing
the general fact that `⊥A` is an injective right `R/A`-module for every ideal `A` of a right
self-injective `R`.  The direct argument below avoids that machinery entirely.

**The argument.**  Work with left modules over the opposite rings, so "right `B`-module `E`" is
`Module Bᵐᵒᵖ E` and "`R` right self-injective" is `Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`.  Given a left
ideal `I` of `Bᵐᵒᵖ` and `g : I →ₗ[Bᵐᵒᵖ] E`, lift them to `Rᵐᵒᵖ`:

* `bigIdeal I = {r : Rᵐᵒᵖ | op (r.unop.fst) ∈ I}` — the preimage of `I` under `fst`, a left ideal
  of `Rᵐᵒᵖ` because `fst` is a ring hom;
* `bigMap g : bigIdeal I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ`, `r ↦ op (inr (g (op r.unop.fst)))`, which is `Rᵐᵒᵖ`-linear
  precisely because `inr e * (b, y) = inr (e <• b)` — the square-zero ideal `inr E` is, as a right
  `R`-module, just `E` with `R` acting through `B`.

Self-injectivity extends `bigMap g` along `bigIdeal I ↪ Rᵐᵒᵖ` to some `H`, and `H` is right
multiplication by `r₀ = H 1`.  Reading off the second component of `r₀ ·ᵣ inl a` for `a ∈ I` gives
`g a = a • e₀` with `e₀ = r₀.unop.snd`, i.e. `g` extends to all of `Bᵐᵒᵖ` as
`LinearMap.toSpanSingleton _ _ e₀`.  That is Baer's criterion for `E`, hence `E_B` is injective. -/

namespace TrivSqZeroExt

variable {B : Type u} [Ring B] {E : Type u} [AddCommGroup E]
  [Module B E] [Module Bᵐᵒᵖ E] [SMulCommClass B Bᵐᵒᵖ E]

/-- The preimage of a left ideal `I ⊴ Bᵐᵒᵖ` under `fst`: a left ideal of `Rᵐᵒᵖ`. -/
def bigIdeal (I : Ideal Bᵐᵒᵖ) : Ideal (TrivSqZeroExt B E)ᵐᵒᵖ where
  carrier := {r | MulOpposite.op (MulOpposite.unop r).fst ∈ I}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simpa [MulOpposite.op_add] using I.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    have h : MulOpposite.op (MulOpposite.unop (c • x) : TrivSqZeroExt B E).fst
        = MulOpposite.op (MulOpposite.unop c : TrivSqZeroExt B E).fst
          * MulOpposite.op (MulOpposite.unop x : TrivSqZeroExt B E).fst := by
      change MulOpposite.op ((MulOpposite.unop x * MulOpposite.unop c : TrivSqZeroExt B E)).fst = _
      rw [fst_mul]
      rfl
    rw [Set.mem_ofPred_eq, h]
    exact I.smul_mem _ hx

theorem mem_bigIdeal_iff {I : Ideal Bᵐᵒᵖ} {r : (TrivSqZeroExt B E)ᵐᵒᵖ} :
    r ∈ bigIdeal I ↔ MulOpposite.op (MulOpposite.unop r).fst ∈ I := Iff.rfl

/-- `op (inl a)` lies in `bigIdeal I` whenever `op a ∈ I`. -/
theorem op_inl_mem_bigIdeal {I : Ideal Bᵐᵒᵖ} {a : B} (ha : MulOpposite.op a ∈ I) :
    MulOpposite.op (inl a : TrivSqZeroExt B E) ∈ bigIdeal I := by
  rw [mem_bigIdeal_iff]
  simpa using ha

/-- The lift of `g : I →ₗ[Bᵐᵒᵖ] E` to an `Rᵐᵒᵖ`-linear map `bigIdeal I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ`, landing in
the square-zero ideal `inr E`. -/
def bigMap {I : Ideal Bᵐᵒᵖ} (g : I →ₗ[Bᵐᵒᵖ] E) :
    bigIdeal (E := E) I →ₗ[(TrivSqZeroExt B E)ᵐᵒᵖ] (TrivSqZeroExt B E)ᵐᵒᵖ where
  toFun r := MulOpposite.op (inr (g ⟨MulOpposite.op (MulOpposite.unop r.val).fst, r.property⟩))
  map_add' r s := by
    have hg : (⟨MulOpposite.op (MulOpposite.unop (r + s).val : TrivSqZeroExt B E).fst,
          (r + s).property⟩ : I)
        = ⟨MulOpposite.op (MulOpposite.unop r.val : TrivSqZeroExt B E).fst, r.property⟩
          + ⟨MulOpposite.op (MulOpposite.unop s.val : TrivSqZeroExt B E).fst, s.property⟩ := by
      refine Subtype.ext ?_
      change MulOpposite.op (MulOpposite.unop r.val + MulOpposite.unop s.val :
        TrivSqZeroExt B E).fst = _
      rw [fst_add, MulOpposite.op_add]
      rfl
    rw [hg, map_add, inr_add, MulOpposite.op_add]
  map_smul' c r := by
    have hg : (⟨MulOpposite.op (MulOpposite.unop (c • r).val : TrivSqZeroExt B E).fst,
          (c • r).property⟩ : I)
        = MulOpposite.op (MulOpposite.unop c : TrivSqZeroExt B E).fst
          • ⟨MulOpposite.op (MulOpposite.unop r.val : TrivSqZeroExt B E).fst, r.property⟩ := by
      refine Subtype.ext ?_
      change MulOpposite.op (MulOpposite.unop r.val * MulOpposite.unop c :
        TrivSqZeroExt B E).fst = _
      rw [fst_mul]
      rfl
    rw [hg, map_smul]
    refine MulOpposite.unop_injective ?_
    change (inr ((MulOpposite.op (MulOpposite.unop c : TrivSqZeroExt B E).fst)
        • g ⟨_, r.property⟩) : TrivSqZeroExt B E)
      = inr (g ⟨_, r.property⟩) * MulOpposite.unop c
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp

/-- **Faith (2.2), forward half** (*Self-injective rings*, Proc. Amer. Math. Soc. **77** (1979),
157–164, Lemma 1 and (2.2), pp. 157–158): if the trivial extension `R = (B, E)` is **right
self-injective**, then `E` is **injective as a right `B`-module**.

Stated over the opposite rings: `Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ → Module.Injective Bᵐᵒᵖ E`. -/
theorem injective_op_of_injective_trivSqZeroExt_op
    (h : Module.Injective (TrivSqZeroExt B E)ᵐᵒᵖ (TrivSqZeroExt B E)ᵐᵒᵖ) :
    Module.Injective Bᵐᵒᵖ E := by
  refine Module.Baer.injective ?_
  intro I g
  obtain ⟨H, hH⟩ := h.out (bigIdeal (E := E) I).subtype Subtype.coe_injective (bigMap g)
  refine ⟨LinearMap.toSpanSingleton Bᵐᵒᵖ E (MulOpposite.unop (H 1) : TrivSqZeroExt B E).snd,
    fun x hx => ?_⟩
  set a : B := MulOpposite.unop x with ha
  have hmem : MulOpposite.op (inl a : TrivSqZeroExt B E) ∈ bigIdeal (E := E) I := by
    refine op_inl_mem_bigIdeal ?_
    rw [ha, MulOpposite.op_unop]
    exact hx
  have hHx := hH ⟨MulOpposite.op (inl a : TrivSqZeroExt B E), hmem⟩
  rw [Submodule.subtype_apply] at hHx
  have hsmul : H (MulOpposite.op (inl a : TrivSqZeroExt B E))
      = MulOpposite.op (inl a : TrivSqZeroExt B E) • H 1 := by
    rw [← map_smul]
    congr 1
    exact (mul_one _).symm
  rw [hsmul] at hHx
  simp only [LinearMap.toSpanSingleton_apply]
  calc x • (MulOpposite.unop (H 1) : TrivSqZeroExt B E).snd
      = (MulOpposite.unop
          (MulOpposite.op (inl a : TrivSqZeroExt B E) • H 1) : TrivSqZeroExt B E).snd := by
        change _ = ((MulOpposite.unop (H 1) : TrivSqZeroExt B E) * inl a).snd
        rw [snd_mul, snd_inl, smul_zero, zero_add, fst_inl, ha, MulOpposite.op_unop]
    _ = g ⟨x, hx⟩ := by
        rw [hHx]
        have hval : (MulOpposite.unop
            ((bigMap g) ⟨MulOpposite.op (inl a : TrivSqZeroExt B E), hmem⟩)
              : TrivSqZeroExt B E).snd
            = g ⟨MulOpposite.op (inl a : TrivSqZeroExt B E).fst, hmem⟩ := rfl
        rw [hval]
        congr 1

end TrivSqZeroExt

end DartLean
