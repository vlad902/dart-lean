module

public import DartLean.Slop.Triangular.DecidedLeftovers
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric

@[expose] public section

universe u

namespace DartLean

open CategoryTheory ModuleCat

/-! # Global dimension of triangular rings `T = [[A, N], [0, B]]`: more tools

Complements `TriGlDim` (`DecidedLeftovers.lean`).

* `TriangularOp.opEquiv` : `Tᵐᵒᵖ ≅ [[Bᵐᵒᵖ, N], [0, Aᵐᵒᵖ]]` (in a form taking any rings `A' ≅ Bᵐᵒᵖ`,
  `B' ≅ Aᵐᵒᵖ` acting compatibly on `N`), so right global dimensions of triangular rings are left
  global dimensions of triangular rings.
* `TriGlDim.three_le_globalDimension_of_not_projective` : `3 ≤ l.gl.dim T` as soon as some
  right regular `β ∈ B` has a kernel `V = {n | n β = 0}` on `N` that is not `A`-projective.  (No
  divisibility of `N` by `β` is needed: `P = T e₂₂`, `Q = P (0, β)`, `0 → F_A(V) → P → Q → 0`.)
* `TriGlDim.two_le_globalDimension_of_not_projective` : `2 ≤ l.gl.dim T` when `N` is not a
  projective `A`-module (the left ideal `[[0, N], [0, 0]] ≅ F_A(N)` is not projective).
* `TriGlDim.globalDimension_le_of_principal` : if every left ideal of `B` is principal, `B` has no
  zero divisors, `N` is torsion-free as a right `B`-module, `l.gl.dim A ≤ m + 1`, and every
  `N / N β` has `pd_A ≤ m`, then `l.gl.dim T ≤ m + 1`.  For a left ideal `L` with `π_B(L) = B β`
  the sequence `0 → T (0, β) → L → F_A(X) → 0`, `X ≤ A × N / N β`, has `T (0, β) ≅ T e₂₂`
  projective (torsion-freeness).  This is the "`N_B` flat" case of the classical bound (cf.
  Palmér–Roos, *Explicit formulae for the global homological dimensions of trivial extensions of
  rings*, J. Algebra 27 (1973) 380–413; Fossum–Griffith–Reiten, *Trivial extensions of abelian
  categories*, LNM 456 (1975), Cor. 4.21).
-/

namespace TriangularOp

variable {A B N A' B' : Type*} [Ring A] [Ring B] [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N]
  [SMulCommClass A Bᵐᵒᵖ N] [Ring A'] [Ring B'] [Module A' N] [Module B'ᵐᵒᵖ N]
  [SMulCommClass A' B'ᵐᵒᵖ N]

/-- **`[[A, N], [0, B]]ᵐᵒᵖ ≅ [[A', N], [0, B']]`** for rings `A' ≅ Bᵐᵒᵖ` and `B' ≅ Aᵐᵒᵖ` whose
actions on `N` are the transported ones: `op [[a, n], [0, b]] ↦ [[op b, n], [0, op a]]`. -/
noncomputable def opEquiv (f : A' ≃+* Bᵐᵒᵖ) (g : B' ≃+* Aᵐᵒᵖ)
    (hf : ∀ (a : A') (n : N), a • n = f a • n)
    (hg : ∀ (b : B') (n : N), MulOpposite.op b • n = (g b).unop • n) :
    (Triangular A B N)ᵐᵒᵖ ≃+* Triangular A' B' N where
  toFun x := Triangular.mk (f.symm (MulOpposite.op x.unop.fst.2))
    (g.symm (MulOpposite.op x.unop.fst.1)) x.unop.snd.val
  invFun y := MulOpposite.op (Triangular.mk (g y.fst.2).unop (f y.fst.1).unop y.snd.val)
  left_inv x := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, Triangular.fst_mk, Triangular.snd_mk, TriBimod.val_of,
      RingEquiv.apply_symm_apply, MulOpposite.unop_op]
    exact Triangular.mk_fst_snd _
  right_inv y := by
    simp only [MulOpposite.unop_op, Triangular.fst_mk, Triangular.snd_mk, TriBimod.val_of,
      MulOpposite.op_unop, RingEquiv.symm_apply_apply]
    exact Triangular.mk_fst_snd _
  map_mul' x y := by
    induction x using MulOpposite.rec' with | _ x => ?_
    induction y using MulOpposite.rec' with | _ y => ?_
    rw [← Triangular.mk_fst_snd x, ← Triangular.mk_fst_snd y]
    generalize x.fst.1 = a, x.fst.2 = b, x.snd.val = n, y.fst.1 = a', y.fst.2 = b',
      y.snd.val = n'
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op, Triangular.mk_mul_mk,
      Triangular.fst_mk, Triangular.snd_mk, TriBimod.val_of]
    rw [Triangular.mk_eq_mk_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_mul, MulOpposite.op_mul]
    · rw [← map_mul, MulOpposite.op_mul]
    · rw [hf, hg, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, MulOpposite.unop_op,
        add_comm]
  map_add' x y := by
    induction x using MulOpposite.rec' with | _ x => ?_
    induction y using MulOpposite.rec' with | _ y => ?_
    rw [← Triangular.mk_fst_snd x, ← Triangular.mk_fst_snd y]
    generalize x.fst.1 = a, x.fst.2 = b, x.snd.val = n, y.fst.1 = a', y.fst.2 = b',
      y.snd.val = n'
    simp only [MulOpposite.unop_add, MulOpposite.unop_op, Triangular.mk_add_mk,
      Triangular.fst_mk, Triangular.snd_mk, TriBimod.val_of, MulOpposite.op_add, map_add]

end TriangularOp

namespace TriGlDim

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N] [Module A N] [Module Bᵐᵒᵖ N]
  [SMulCommClass A Bᵐᵒᵖ N]

variable (A B N) in
/-- `V = {n | n β = 0}` as an `A`-submodule of the off-diagonal entries. -/
def killed (β : B) : Submodule A (TriBimod A B N) where
  carrier := {n | (MulOpposite.op β : Bᵐᵒᵖ) • n = 0}
  add_mem' := fun {m n} hm hn => by
    change (MulOpposite.op β : Bᵐᵒᵖ) • (m + n) = 0
    rw [smul_add, hm, hn, add_zero]
  zero_mem' := smul_zero _
  smul_mem' := fun c n hn => by
    change (MulOpposite.op β : Bᵐᵒᵖ) • (c • n) = 0
    rw [← smul_comm c (MulOpposite.op β : Bᵐᵒᵖ) n, hn, smul_zero]

/-- **`3 ≤ l.gl.dim [[A, N], [0, B]]`** when some right regular `β ∈ B` has a kernel
`V = {n | n β = 0}` on `N` that is not a projective `A`-module. -/
theorem three_le_globalDimension_of_not_projective {β : B}
    (hβ : ∀ b : B, b * β = 0 → b = 0) (hV : ¬ Module.Projective A (killed A B N β)) :
    (3 : WithBot ℕ∞) ≤ globalDimension.{u} (Triangular A B N) := by
  let T := Triangular A B N
  let P := colTwo A B N
  let z : T := TrivSqZeroExt.inl ((0 : A), β)
  have hxz : ∀ x : T, (x * z).fst = (x.fst.1 * 0, x.fst.2 * β) ∧
      (x * z).snd = (MulOpposite.op β : Bᵐᵒᵖ) • x.snd := fun x => by
    refine ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, zero_add,
        TriBimod.op_smul_def]
      rfl
  let Q : Submodule T P :=
    { carrier := {x | (∃ b : B, x.val.fst.2 = b * β) ∧
        ∃ m : TriBimod A B N, (MulOpposite.op β : Bᵐᵒᵖ) • m = x.val.snd}
      add_mem' := fun {x y} ⟨⟨b, hb⟩, ⟨m, hm⟩⟩ ⟨⟨c, hc⟩, ⟨m', hm'⟩⟩ => ⟨⟨b + c, by
        change (x.val + y.val).fst.2 = _
        rw [TrivSqZeroExt.fst_add, Prod.snd_add, hb, hc, add_mul]⟩, ⟨m + m', by
        change _ = (x.val + y.val).snd
        rw [TrivSqZeroExt.snd_add, smul_add, hm, hm']⟩⟩
      zero_mem' := ⟨⟨0, by change (0 : T).fst.2 = _; simp⟩, ⟨0, by
        change _ = (0 : T).snd; simp⟩⟩
      smul_mem' := fun t x ⟨⟨b, hb⟩, ⟨m, hm⟩⟩ => ⟨⟨t.fst.2 * b, by
        change (t * x.val).fst.2 = _
        rw [TrivSqZeroExt.fst_mul, Prod.snd_mul, hb, mul_assoc]⟩,
        ⟨t.fst.1 • m + (MulOpposite.op b : Bᵐᵒᵖ) • t.snd, by
        change _ = (t * x.val).snd
        rw [TrivSqZeroExt.snd_mul, smul_add, ← smul_comm t.fst.1 (MulOpposite.op β : Bᵐᵒᵖ) m,
          hm, smul_smul, ← MulOpposite.op_mul, ← hb, TriBimod.smul_def, TriBimod.op_smul_def]
        rfl⟩⟩ }
  let V := killed A B N β
  have hinrP : ∀ n : TriBimod A B N, (TrivSqZeroExt.inr n : T) ∈ P := fun n => by
    change (TrivSqZeroExt.inr n : T).fst.1 = 0
    simp
  -- `0 → F_A(V) → P → Q → 0`
  let C₁ : ShortComplex (ModuleCat.{u} T) :=
    { X₁ := (restrictScalars (piA A B N)).obj (ModuleCat.of A V)
      X₂ := ModuleCat.of T P
      X₃ := ModuleCat.of T Q
      f := ModuleCat.ofHom (X := (restrictScalars (piA A B N)).obj (ModuleCat.of A V))
        { toFun := fun n => ⟨TrivSqZeroExt.inr (show V from n).val, hinrP _⟩
          map_add' := fun n m => Subtype.ext (TrivSqZeroExt.inr_add _ _ _)
          map_smul' := fun t n => Subtype.ext (by
            change TrivSqZeroExt.inr (piA A B N t • ((show V from n) : TriBimod A B N)) =
              t * TrivSqZeroExt.inr ((show V from n) : TriBimod A B N)
            rw [mul_inr]) }
      g := ModuleCat.ofHom
        { toFun := fun x => ⟨⟨x.val * z, by
              change (x.val * z).fst.1 = 0
              rw [(hxz x.val).1, mul_zero]⟩, ⟨⟨x.val.fst.2, by
                change (x.val * z).fst.2 = _
                rw [(hxz x.val).1]⟩, ⟨x.val.snd, (hxz x.val).2.symm⟩⟩⟩
          map_add' := fun x y => Subtype.ext (Subtype.ext (add_mul x.val y.val z))
          map_smul' := fun t x => Subtype.ext (Subtype.ext (mul_assoc t x.val z)) }
      zero := ModuleCat.hom_ext (LinearMap.ext fun n => Subtype.ext (Subtype.ext (by
        change (TrivSqZeroExt.inr ((show V from n) : TriBimod A B N) : T) * z = 0
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [(hxz _).1]; simp
        · rw [(hxz _).2]; exact (show V from n).property))) }
  have hC₁ : C₁.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C₁ ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        have hx' : x.val * z = 0 := congrArg (fun y : Q => y.val.val) hx
        have h2 : x.val.fst.2 = 0 := hβ _ (by
          have := congrArg (fun y : T => y.fst.2) hx'
          simpa [(hxz x.val).1] using this)
        have h3 : (MulOpposite.op β : Bᵐᵒᵖ) • x.val.snd = 0 := by
          have := congrArg TrivSqZeroExt.snd hx'
          rwa [(hxz x.val).2] at this
        have h1 : x.val.fst.1 = 0 := x.property
        refine ⟨(⟨x.val.snd, h3⟩ : V), Subtype.ext ?_⟩
        change (TrivSqZeroExt.inr x.val.snd : T) = x.val
        exact TrivSqZeroExt.ext (Prod.ext (by simp [h1]) (by simp [h2])) (by simp)
      · rintro ⟨n, rfl⟩
        exact congrArg (fun h => h n) (congrArg (fun h => ConcreteCategory.hom h) C₁.zero)
    · intro n m h
      exact Subtype.ext (TrivSqZeroExt.inr_injective (congrArg (fun y : P => y.val) h :))
    · rintro ⟨⟨y, hyP⟩, ⟨b, hb⟩, ⟨m', hm'⟩⟩
      refine ⟨⟨TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr m', ?_⟩, ?_⟩
      · change (TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr m' :
          Triangular A B N).fst.1 = 0
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      · refine Subtype.ext (Subtype.ext ?_)
        change (TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr m' :
          Triangular A B N) * z = y
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [(hxz _).1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero]
          refine Prod.ext ?_ ?_
          · exact (mul_zero _).trans (show y.fst.1 = 0 from hyP).symm
          · exact hb.symm
        · rw [(hxz _).2, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add]
          exact hm'
  -- `0 → Q → P → P ⧸ Q → 0`
  let C₂ : ShortComplex (ModuleCat.{u} T) :=
    { X₁ := ModuleCat.of T Q
      X₂ := ModuleCat.of T P
      X₃ := ModuleCat.of T (P ⧸ Q)
      f := ModuleCat.ofHom Q.subtype
      g := ModuleCat.ofHom Q.mkQ
      zero := by ext x; simp [x.property] }
  have hC₂ : C₂.ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ Q)
      Subtype.val_injective Q.mkQ_surjective
  by_contra hcon
  have hle : globalDimension.{u} T ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    have hlt := not_le.mp hcon
    induction h : globalDimension.{u} T with
    | bot => exact bot_le
    | coe y =>
      rw [h] at hlt
      induction y with
      | top => exact absurd hlt (not_lt.mpr le_top)
      | coe k =>
        have h1 : (k : ℕ∞) < 3 := WithBot.coe_lt_coe.mp hlt
        have : k < 3 := by exact_mod_cast h1
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast (show k ≤ 2 by omega))
  have hpd := (globalDimension_le_iff T 2).mp hle (ModuleCat.of T (P ⧸ Q))
  have hP1 : HasProjectiveDimensionLT C₁.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := T) _).mp projective_colTwo)
  have hP2 : HasProjectiveDimensionLT C₂.X₂ 2 := hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have hQ : HasProjectiveDimensionLT C₂.X₁ 2 := hC₂.hasProjectiveDimensionLT_X₁ 2 hP2 hpd
  have hV1 : HasProjectiveDimensionLT C₁.X₁ 1 := hC₁.hasProjectiveDimensionLT_X₁ 1 hP1 hQ
  have hVproj : Projective (ModuleCat.of A V) :=
    projective_of_restrictScalars piA_surjective
      (projective_iff_hasProjectiveDimensionLT_one.mpr hV1)
  exact hV ((IsProjective.iff_projective (R := A) _).mpr hVproj)

variable (A B N) in
/-- The left ideal `[[0, N], [0, 0]]`. -/
def offIdeal : Ideal (Triangular A B N) where
  carrier := {x | x.fst = 0}
  add_mem' := fun {x y} hx hy => by
    change (x + y).fst = 0
    rw [TrivSqZeroExt.fst_add, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun t x hx => by
    change (t * x).fst = 0
    rw [TrivSqZeroExt.fst_mul, hx, mul_zero]

/-- **`2 ≤ l.gl.dim [[A, N], [0, B]]`** when `N` is not a projective `A`-module: the left ideal
`[[0, N], [0, 0]] ≅ F_A(N)` is then not projective. -/
theorem two_le_globalDimension_of_not_projective (hN : ¬ Module.Projective A N) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (Triangular A B N) := by
  refine two_le_globalDimension_of_not_projective_ideal _ (I := offIdeal A B N) fun hI => hN ?_
  let e : (restrictScalars (piA A B N)).obj (ModuleCat.of A (TriBimod A B N)) ≅
      ModuleCat.of (Triangular A B N) (offIdeal A B N) :=
    LinearEquiv.toModuleIso (show (restrictScalars (piA A B N)).obj (ModuleCat.of A (TriBimod A B N))
        ≃ₗ[Triangular A B N] offIdeal A B N from
      { toFun := fun n => ⟨TrivSqZeroExt.inr (show TriBimod A B N from n), by
          exact TrivSqZeroExt.fst_inr _ _⟩
        map_add' := fun n m => Subtype.ext (TrivSqZeroExt.inr_add _ _ _)
        map_smul' := fun t n => Subtype.ext (by
          change TrivSqZeroExt.inr (piA A B N t • (show TriBimod A B N from n)) =
            t * TrivSqZeroExt.inr (show TriBimod A B N from n)
          rw [mul_inr])
        invFun := fun x => (show TriBimod A B N from x.val.snd)
        left_inv := fun n => TrivSqZeroExt.snd_inr _ _
        right_inv := fun x => Subtype.ext (TrivSqZeroExt.ext (by
          change (0 : A × B) = x.val.fst; exact x.property.symm) (by simp)) })
  have h1 : Projective (ModuleCat.of (Triangular A B N) (offIdeal A B N)) :=
    (IsProjective.iff_projective (R := Triangular A B N) _).mp hI
  have h2 : Projective ((restrictScalars (piA A B N)).obj (ModuleCat.of A (TriBimod A B N))) :=
    Projective.of_iso e.symm h1
  have h3 := projective_of_restrictScalars piA_surjective h2
  exact (IsProjective.iff_projective (R := A) (TriBimod A B N)).mpr h3

variable (A B N) in
/-- `N β` as an `A`-submodule of the off-diagonal entries. -/
def rangeR (β : B) : Submodule A (TriBimod A B N) where
  carrier := {n | ∃ m, (MulOpposite.op β : Bᵐᵒᵖ) • m = n}
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', smul_add _ _ _⟩
  zero_mem' := ⟨0, smul_zero _⟩
  smul_mem' := by
    rintro c _ ⟨m, rfl⟩
    exact ⟨c • m, (smul_comm c _ m).symm⟩

/-- **Every left ideal of `[[A, N], [0, B]]` has `pd ≤ m`** when every left ideal of `B` is
principal, `B` has no zero divisors, `N` is torsion-free on the right, `l.gl.dim A ≤ m + 1`, and
every `N / N β` has `pd_A ≤ m` (`m ≥ 0`). -/
theorem hasPDLT_ideal_of_principal (m : ℕ)
    (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X (m + 2))
    (hQ : ∀ β : B,
      HasProjectiveDimensionLT (ModuleCat.of A (TriBimod A B N ⧸ rangeR A B N β)) (m + 1))
    (hB : ∀ Y : Ideal B, Y.IsPrincipal)
    (hβ : ∀ β : B, β ≠ 0 → ∀ b : B, b * β = 0 → b = 0)
    (hN : ∀ β : B, β ≠ 0 → ∀ n : TriBimod A B N, (MulOpposite.op β : Bᵐᵒᵖ) • n = 0 → n = 0)
    (L : Ideal (Triangular A B N)) :
    HasProjectiveDimensionLT (ModuleCat.of (Triangular A B N) L) (m + 1) := by
  let T := Triangular A B N
  let piB : T →+* B := (RingHom.snd A B).comp (piD A B N)
  have hpiB : Function.Surjective piB := fun b => ⟨TrivSqZeroExt.inl ((0 : A), b), rfl⟩
  obtain ⟨β, hY⟩ := (hB (L.map piB)).principal
  let z : T := TrivSqZeroExt.inl ((0 : A), β)
  have hzL : z ∈ L := by
    have : β ∈ L.map piB := hY ▸ Submodule.mem_span_singleton_self β
    obtain ⟨x, hx, hxβ⟩ := (Ideal.mem_map_iff_of_surjective piB hpiB).mp this
    have : (TrivSqZeroExt.inl ((0 : A), (1 : B)) : T) * x = z := by
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
        change ((0 : A) * x.fst.1, (1 : B) * x.fst.2) = ((0 : A), β)
        rw [zero_mul, one_mul]
        exact Prod.ext rfl hxβ
      · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, add_zero,
          TrivSqZeroExt.fst_inl, TriBimod.smul_def, zero_smul]
        rfl
    rw [← this]; exact L.mul_mem_left _ hx
  have hdiv : ∀ x ∈ L, ∃ c : B, x.fst.2 = c * β := fun x hx => by
    have h : piB x ∈ L.map piB := Ideal.mem_map_of_mem piB hx
    rw [hY] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨c, hc.symm⟩
  have hxz : ∀ x : T, (x * z).fst = (x.fst.1 * 0, x.fst.2 * β) ∧
      (x * z).snd = (MulOpposite.op β : Bᵐᵒᵖ) • x.snd := fun x => by
    refine ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, zero_add,
        TriBimod.op_smul_def]
      rfl
  let Nq := TriBimod A B N ⧸ rangeR A B N β
  let φ : T → A × Nq := fun x => (x.fst.1, Submodule.Quotient.mk x.snd)
  have hφmul : ∀ t x : T, x ∈ L → φ (t * x) = (t.fst.1 • φ x : A × Nq) := fun t x hx => by
    obtain ⟨c, hc⟩ := hdiv x hx
    refine Prod.ext ?_ ?_
    · change (t * x).fst.1 = t.fst.1 * x.fst.1
      rw [TrivSqZeroExt.fst_mul, Prod.fst_mul]
    · change Submodule.Quotient.mk (t * x).snd = t.fst.1 • Submodule.Quotient.mk x.snd
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, TrivSqZeroExt.snd_mul,
        TriBimod.smul_def, add_sub_cancel_left, TriBimod.op_smul_def]
      refine ⟨(MulOpposite.op c : Bᵐᵒᵖ) • t.snd, ?_⟩
      change _ = (MulOpposite.op x.fst.2 : Bᵐᵒᵖ) • t.snd
      rw [hc, MulOpposite.op_mul, mul_smul]
  let X : Submodule A (A × Nq) :=
    { carrier := {y | ∃ x ∈ L, φ x = y}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y, L.add_mem hx hy, Prod.ext ?_ ?_⟩
        · change (x + y).fst.1 = x.fst.1 + y.fst.1
          rw [TrivSqZeroExt.fst_add, Prod.fst_add]
        · change Submodule.Quotient.mk (x + y).snd = _
          rw [TrivSqZeroExt.snd_add, Submodule.Quotient.mk_add]
          rfl
      zero_mem' := ⟨0, L.zero_mem, Prod.ext rfl (by
        change Submodule.Quotient.mk (0 : T).snd = 0
        rw [TrivSqZeroExt.snd_zero, Submodule.Quotient.mk_zero])⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        refine ⟨TrivSqZeroExt.inl (c, (0 : B)) * x, L.mul_mem_left _ hx, ?_⟩
        rw [hφmul _ _ hx]
        rfl }
  let L₂ : Submodule T L :=
    { carrier := {x | ∃ p : T, p * z = x.val}
      add_mem' := by
        rintro x y ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, by rw [add_mul, hp, hq]; rfl⟩
      zero_mem' := ⟨0, by rw [zero_mul]; rfl⟩
      smul_mem' := by
        rintro t x ⟨p, hp⟩
        exact ⟨t * p, by rw [mul_assoc, hp]; rfl⟩ }
  let C : ShortComplex (ModuleCat.{u} T) :=
    { X₁ := ModuleCat.of T L₂
      X₂ := ModuleCat.of T L
      X₃ := (restrictScalars (piA A B N)).obj (ModuleCat.of A X)
      f := ModuleCat.ofHom L₂.subtype
      g := ModuleCat.ofHom (Y := (restrictScalars (piA A B N)).obj (ModuleCat.of A X))
        { toFun := fun x => (⟨φ x.val, x.val, x.property, rfl⟩ : X)
          map_add' := fun x y => Subtype.ext (Prod.ext
            (by change (x.val + y.val).fst.1 = x.val.fst.1 + y.val.fst.1
                rw [TrivSqZeroExt.fst_add, Prod.fst_add])
            (by change Submodule.Quotient.mk (x.val + y.val).snd = _
                rw [TrivSqZeroExt.snd_add, Submodule.Quotient.mk_add]
                rfl))
          map_smul' := fun t x => Subtype.ext (hφmul t x.val x.property) }
      zero := by
        ext ⟨x, p, hp⟩
        refine Subtype.ext (Prod.ext ?_ ?_)
        · change x.val.fst.1 = 0
          rw [← hp, (hxz p).1, mul_zero]
        · change Submodule.Quotient.mk x.val.snd = 0
          rw [← hp, (hxz p).2, Submodule.Quotient.mk_eq_zero]
          exact ⟨p.snd, rfl⟩ }
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro x
      constructor
      · intro hx
        have h1 : x.val.fst.1 = 0 := congrArg (fun y : X => y.val.1) hx
        have h2 : Submodule.Quotient.mk (p := rangeR A B N β) x.val.snd = 0 :=
          congrArg (fun y : X => y.val.2) hx
        rw [Submodule.Quotient.mk_eq_zero] at h2
        obtain ⟨n, hn⟩ := h2
        obtain ⟨c, hc⟩ := hdiv x.val x.property
        refine ⟨⟨x, TrivSqZeroExt.inl ((0 : A), c) + TrivSqZeroExt.inr n, ?_⟩, rfl⟩
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [(hxz _).1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero, mul_zero]
          exact Prod.ext h1.symm hc.symm
        · rw [(hxz _).2, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add]
          exact hn
      · rintro ⟨y, rfl⟩
        exact congrArg (fun h => h y) (congrArg (fun h => ConcreteCategory.hom h) C.zero)
    · intro a b h
      exact Subtype.val_injective h
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have h₁ : HasProjectiveDimensionLT C.X₁ (m + 1) := by
    by_cases hβ0 : β = 0
    · have hz : z = 0 := by
        change TrivSqZeroExt.inl ((0 : A), β) = 0
        rw [hβ0]; exact TrivSqZeroExt.inl_zero _
      have : Subsingleton L₂ := ⟨fun ⟨x, p, hp⟩ ⟨y, q, hq⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        change x.val = y.val
        rw [← hp, ← hq, hz, mul_zero, mul_zero]⟩
      have h0 : HasProjectiveDimensionLT C.X₁ 0 := by
        rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton]
        exact this
      exact hasProjectiveDimensionLT_of_ge _ 0 (m + 1) (by omega)
    · let e : colTwo A B N ≃ₗ[T] L₂ := LinearEquiv.ofBijective
        (show colTwo A B N →ₗ[T] L₂ from
        { toFun := fun p => ⟨⟨p.val * z, L.mul_mem_left _ hzL⟩, p.val, rfl⟩
          map_add' := fun p q => Subtype.ext (Subtype.ext (add_mul p.val q.val z))
          map_smul' := fun t p => Subtype.ext (Subtype.ext (mul_assoc t p.val z)) })
        ⟨fun p q h => by
          have h' : (p.val - q.val) * z = 0 := by
            rw [sub_mul]; exact sub_eq_zero.mpr (congrArg (fun y : L₂ => y.val.val) h)
          have hd : (p.val - q.val).fst.1 = 0 := by
            have hp : p.val.fst.1 = 0 := p.property
            have hq : q.val.fst.1 = 0 := q.property
            rw [TrivSqZeroExt.fst_sub, Prod.fst_sub, hp, hq, sub_zero]
          have h2 : (p.val - q.val).fst.2 = 0 := hβ β hβ0 _ (by
            have := congrArg (fun y : T => y.fst.2) h'
            simpa [(hxz (p.val - q.val)).1] using this)
          have h3 : (p.val - q.val).snd = 0 := hN β hβ0 _ (by
            have := congrArg TrivSqZeroExt.snd h'
            rwa [(hxz _).2] at this)
          exact Subtype.ext (sub_eq_zero.mp (TrivSqZeroExt.ext (Prod.ext hd h2) h3)),
         fun ⟨⟨x, hxL⟩, p, hp⟩ => by
          refine ⟨⟨p - TrivSqZeroExt.inl (p.fst.1, (0 : B)), ?_⟩, ?_⟩
          · change (p - TrivSqZeroExt.inl (p.fst.1, (0 : B)) : Triangular A B N).fst.1 = 0
            rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, Prod.fst_sub, sub_self]
          · refine Subtype.ext (Subtype.ext ?_)
            change (p - TrivSqZeroExt.inl (p.fst.1, (0 : B))) * z = x
            rw [sub_mul, show p * z = x from hp, sub_eq_self]
            refine TrivSqZeroExt.ext ?_ ?_
            · rw [(hxz _).1]; simp
            · rw [(hxz _).2]; simp⟩
      have : Module.Projective T (colTwo A B N) := projective_colTwo
      have hproj : Module.Projective T L₂ := Module.Projective.of_equiv e
      have : Projective C.X₁ := (IsProjective.iff_projective (R := T) _).mp hproj
      exact hasProjectiveDimensionLT_of_ge _ 1 (m + 1) (by omega)
  -- `pd_A X ≤ m`: `X ≤ A × N / N β`
  have hM : HasProjectiveDimensionLT (ModuleCat.of A (A × Nq)) (m + 1) := by
    let E : ShortComplex (ModuleCat.{u} A) :=
      { X₁ := ModuleCat.of A Nq
        X₂ := ModuleCat.of A (A × Nq)
        X₃ := ModuleCat.of A A
        f := ModuleCat.ofHom (LinearMap.inr A A Nq)
        g := ModuleCat.ofHom (LinearMap.fst A A Nq)
        zero := by ext x; rfl }
    have hE : E.ShortExact := by
      refine ModuleCat.shortComplex_shortExact E ?_ LinearMap.inr_injective ?_
      · intro x
        refine ⟨fun hx => ⟨x.2, Prod.ext hx.symm rfl⟩, ?_⟩
        rintro ⟨y, rfl⟩; rfl
      · intro a; exact ⟨(a, 0), rfl⟩
    have hA1 : HasProjectiveDimensionLT E.X₃ 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective (R := A) _).mp inferInstance)
    exact hE.hasProjectiveDimensionLT_X₂ (m + 1) (hQ β)
      (hasProjectiveDimensionLT_of_ge _ 1 (m + 1) (by omega))
  have hX : HasProjectiveDimensionLT (ModuleCat.of A X) (m + 1) := by
    let D : ShortComplex (ModuleCat.{u} A) :=
      { X₁ := ModuleCat.of A X
        X₂ := ModuleCat.of A (A × Nq)
        X₃ := ModuleCat.of A ((A × Nq) ⧸ X)
        f := ModuleCat.ofHom X.subtype
        g := ModuleCat.ofHom X.mkQ
        zero := by ext x; simp [x.property] }
    have hD : D.ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ X)
        Subtype.val_injective X.mkQ_surjective
    exact hD.hasProjectiveDimensionLT_X₁ (m + 1) hM (hA _)
  have h₃ : HasProjectiveDimensionLT C.X₃ (m + 1) :=
    hasProjectiveDimensionLT_restrictScalars_of_surjective projective_restrictScalars_piA
      (m + 1) _ hX
  exact hC.hasProjectiveDimensionLT_X₂ (m + 1) h₁ h₃

/-- **`l.gl.dim [[A, N], [0, B]] ≤ m + 1`** under the hypotheses of
`hasPDLT_ideal_of_principal`. -/
theorem globalDimension_le_of_principal (m : ℕ)
    (hA : ∀ X : ModuleCat.{u} A, HasProjectiveDimensionLT X (m + 2))
    (hQ : ∀ β : B,
      HasProjectiveDimensionLT (ModuleCat.of A (TriBimod A B N ⧸ rangeR A B N β)) (m + 1))
    (hB : ∀ Y : Ideal B, Y.IsPrincipal)
    (hβ : ∀ β : B, β ≠ 0 → ∀ b : B, b * β = 0 → b = 0)
    (hN : ∀ β : B, β ≠ 0 → ∀ n : TriBimod A B N, (MulOpposite.op β : Bᵐᵒᵖ) • n = 0 → n = 0) :
    globalDimension.{u} (Triangular A B N) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) :=
  globalDimension_le_succ_of_forall_ideal _ m
    (hasPDLT_ideal_of_principal m hA hQ hB hβ hN)

/-- **`3 ≤ w.gl.dim [[A, N], [0, B]]`** when `A` is a domain, `β ∈ B` is right regular, and the
kernel `V = {n | n β = 0}` is cyclic, `V = A v₀ ≅ A / A α` with `α ≠ 0`.

Same sequences as `three_le_globalDimension_of_not_projective` (`P = T e₂₂`, `Q = P (0, β)`),
dualized into character modules: `fd(P/Q) ≤ 2` gives `id (P/Q)⁺ ≤ 2`, then `id Q⁺ ≤ 1` and
`F_A(V)⁺` injective; `F_A(V) = T / (T (α, 0) + T e₂₂)` is finitely presented, so it is projective
(Lambek + f.p. flat ⟹ projective, `projective_of_baer_rightDual`), hence `V` is a projective
`A`-module killed by `α ≠ 0`: absurd. -/
theorem three_le_weakGlobalDim [IsDomain A] {α : A} (hα : α ≠ 0) {β : B}
    (hβ : ∀ b : B, b * β = 0 → b = 0) {v₀ : N}
    (hv₀ : (MulOpposite.op β : Bᵐᵒᵖ) • v₀ = 0) (hv₀ne : v₀ ≠ 0)
    (hgen : ∀ n : N, (MulOpposite.op β : Bᵐᵒᵖ) • n = 0 → ∃ a : A, a • v₀ = n)
    (hann : ∀ a : A, a • v₀ = 0 ↔ ∃ c : A, a = c * α) :
    (3 : WithBot ℕ∞) ≤ weakGlobalDim (Triangular A B N) := by
  let T := Triangular A B N
  let P := colTwo A B N
  let z : T := TrivSqZeroExt.inl ((0 : A), β)
  have hxz : ∀ x : T, (x * z).fst = (x.fst.1 * 0, x.fst.2 * β) ∧
      (x * z).snd = (MulOpposite.op β : Bᵐᵒᵖ) • x.snd := fun x => by
    refine ⟨?_, ?_⟩
    · rw [TrivSqZeroExt.fst_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, zero_add,
        TriBimod.op_smul_def]
      rfl
  let Q : Submodule T P :=
    { carrier := {x | (∃ b : B, x.val.fst.2 = b * β) ∧
        ∃ m : TriBimod A B N, (MulOpposite.op β : Bᵐᵒᵖ) • m = x.val.snd}
      add_mem' := fun {x y} ⟨⟨b, hb⟩, ⟨m, hm⟩⟩ ⟨⟨c, hc⟩, ⟨m', hm'⟩⟩ => ⟨⟨b + c, by
        change (x.val + y.val).fst.2 = _
        rw [TrivSqZeroExt.fst_add, Prod.snd_add, hb, hc, add_mul]⟩, ⟨m + m', by
        change _ = (x.val + y.val).snd
        rw [TrivSqZeroExt.snd_add, smul_add, hm, hm']⟩⟩
      zero_mem' := ⟨⟨0, by change (0 : T).fst.2 = _; simp⟩, ⟨0, by
        change _ = (0 : T).snd; simp⟩⟩
      smul_mem' := fun t x ⟨⟨b, hb⟩, ⟨m, hm⟩⟩ => ⟨⟨t.fst.2 * b, by
        change (t * x.val).fst.2 = _
        rw [TrivSqZeroExt.fst_mul, Prod.snd_mul, hb, mul_assoc]⟩,
        ⟨t.fst.1 • m + (MulOpposite.op b : Bᵐᵒᵖ) • t.snd, by
        change _ = (t * x.val).snd
        rw [TrivSqZeroExt.snd_mul, smul_add, ← smul_comm t.fst.1 (MulOpposite.op β : Bᵐᵒᵖ) m,
          hm, smul_smul, ← MulOpposite.op_mul, ← hb, TriBimod.smul_def, TriBimod.op_smul_def]
        rfl⟩⟩ }
  let V := killed A B N β
  let K := (restrictScalars (piA A B N)).obj (ModuleCat.of A V)
  have hinrP : ∀ n : TriBimod A B N, (TrivSqZeroExt.inr n : T) ∈ P := fun n => by
    change (TrivSqZeroExt.inr n : T).fst.1 = 0
    simp
  let i₁ : K →ₗ[T] P :=
    { toFun := fun n => ⟨TrivSqZeroExt.inr (show V from n).val, hinrP _⟩
      map_add' := fun n m => Subtype.ext (TrivSqZeroExt.inr_add _ _ _)
      map_smul' := fun t n => Subtype.ext (by
        change TrivSqZeroExt.inr (piA A B N t • ((show V from n) : TriBimod A B N)) =
          t * TrivSqZeroExt.inr ((show V from n) : TriBimod A B N)
        rw [mul_inr]) }
  let p₁ : P →ₗ[T] Q :=
    { toFun := fun x => ⟨⟨x.val * z, by
          change (x.val * z).fst.1 = 0
          rw [(hxz x.val).1, mul_zero]⟩, ⟨⟨x.val.fst.2, by
            change (x.val * z).fst.2 = _
            rw [(hxz x.val).1]⟩, ⟨x.val.snd, (hxz x.val).2.symm⟩⟩⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (add_mul x.val y.val z))
      map_smul' := fun t x => Subtype.ext (Subtype.ext (mul_assoc t x.val z)) }
  have h₁ : ∀ k, p₁ (i₁ k) = 0 := fun n => Subtype.ext (Subtype.ext (by
    change (TrivSqZeroExt.inr ((show V from n) : TriBimod A B N) : T) * z = 0
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [(hxz _).1]; simp
    · rw [(hxz _).2]; exact (show V from n).property))
  have hi₁ : Function.Injective i₁ := fun n m h =>
    Subtype.ext (TrivSqZeroExt.inr_injective (congrArg (fun y : P => y.val) h :))
  have hex₁ : Function.Exact i₁ p₁ := by
    intro x
    constructor
    · intro hx
      have hx' : x.val * z = 0 := congrArg (fun y : Q => y.val.val) hx
      have h2 : x.val.fst.2 = 0 := hβ _ (by
        have := congrArg (fun y : T => y.fst.2) hx'
        simpa [(hxz x.val).1] using this)
      have h3 : (MulOpposite.op β : Bᵐᵒᵖ) • x.val.snd = 0 := by
        have := congrArg TrivSqZeroExt.snd hx'
        rwa [(hxz x.val).2] at this
      have h1 : x.val.fst.1 = 0 := x.property
      refine ⟨(⟨x.val.snd, h3⟩ : V), Subtype.ext ?_⟩
      change (TrivSqZeroExt.inr x.val.snd : T) = x.val
      exact TrivSqZeroExt.ext (Prod.ext (by simp [h1]) (by simp [h2])) (by simp)
    · rintro ⟨n, rfl⟩
      exact h₁ n
  have hp₁ : Function.Surjective p₁ := by
    rintro ⟨⟨y, hyP⟩, ⟨b, hb⟩, ⟨m', hm'⟩⟩
    refine ⟨⟨TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr m', ?_⟩, ?_⟩
    · change (TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr m' :
        Triangular A B N).fst.1 = 0
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · refine Subtype.ext (Subtype.ext ?_)
      change (TrivSqZeroExt.inl ((0 : A), b) + TrivSqZeroExt.inr m' :
        Triangular A B N) * z = y
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [(hxz _).1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero]
        refine Prod.ext ?_ ?_
        · exact (mul_zero _).trans (show y.fst.1 = 0 from hyP).symm
        · exact hb.symm
      · rw [(hxz _).2, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add]
        exact hm'
  -- assume `w.gl.dim T ≤ 2`
  by_contra hcon
  have hle : weakGlobalDim T ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    have hlt := not_le.mp hcon
    induction h : weakGlobalDim T with
    | bot => exact bot_le
    | coe y =>
      rw [h] at hlt
      induction y with
      | top => exact absurd hlt (not_lt.mpr le_top)
      | coe k =>
        have h1 : (k : ℕ∞) < 3 := WithBot.coe_lt_coe.mp hlt
        have : k < 3 := by exact_mod_cast h1
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast (show k ≤ 2 by omega))
  have hfd := (weakGlobalDim_le_natCast_iff T 2).mp hle (ModuleCat.of T (P ⧸ Q))
  have hM : HasInjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (RightDual T (P ⧸ Q))) 3 :=
    hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT 3 _ hfd
  have : Module.Projective T P := projective_colTwo
  have hPinj : Injective (ModuleCat.of Tᵐᵒᵖ (RightDual T P)) :=
    Module.injective_object_of_injective_module _ _
      (inj := (baer_rightDual_of_isFlat (isFlat_of_projective (R := T) P)).injective)
  have hP1 : HasInjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (RightDual T P)) 1 :=
    injective_iff_hasInjectiveDimensionLT_one.mp hPinj
  have hP2 : HasInjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (RightDual T P)) 2 :=
    hasInjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  have hS₂ := dualShortComplex_shortExact (R := T) (K := Q) (F := P) (X := P ⧸ Q)
    (Submodule.subtype Q) (Submodule.mkQ Q)
    (fun x => (Submodule.Quotient.mk_eq_zero Q).mpr x.property)
    Subtype.val_injective (LinearMap.exact_subtype_mkQ Q) Q.mkQ_surjective
  have hQ : HasInjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (RightDual T Q)) 2 :=
    hS₂.hasInjectiveDimensionLT_X₃ 2 hP2 hM
  have hS₁ := dualShortComplex_shortExact (R := T) (K := K) (F := P) (X := Q) i₁ p₁ h₁ hi₁
    hex₁ hp₁
  have hK : HasInjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (RightDual T K)) 1 :=
    hS₁.hasInjectiveDimensionLT_X₃ 1 hP1 hQ
  have hKinj : Module.Injective Tᵐᵒᵖ (RightDual T K) :=
    Module.injective_module_of_injective_object _ _
      (inj := injective_iff_hasInjectiveDimensionLT_one.mpr hK)
  -- `K = F_A(V)` is finitely presented
  let vK : K := (⟨TriBimod.of v₀, hv₀⟩ : V)
  let e₂₂ : T := TrivSqZeroExt.inl ((0 : A), (1 : B))
  let tα : T := TrivSqZeroExt.inl (α, (0 : B))
  let π : (Fin 1 → T) →ₗ[T] K := (LinearMap.toSpanSingleton T K vK).comp (LinearMap.proj 0)
  let αm : (Fin 2 → T) →ₗ[T] (Fin 1 → T) :=
    LinearMap.pi fun _ => (LinearMap.proj 0).smulRight tα + (LinearMap.proj 1).smulRight e₂₂
  have hπapp : ∀ f : Fin 1 → T, (π f : V).val = piA A B N (f 0) • TriBimod.of v₀ := fun f => rfl
  have hπ : Function.Surjective π := by
    intro k
    obtain ⟨a, ha⟩ := hgen (show V from k).val.val (show V from k).property
    refine ⟨fun _ => TrivSqZeroExt.inl (a, (0 : B)), Subtype.ext ?_⟩
    rw [hπapp]
    change a • TriBimod.of v₀ = (show V from k).val
    exact ha
  have hrange : LinearMap.range αm = LinearMap.ker π := by
    ext f
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨g, rfl⟩
      refine Subtype.ext ?_
      rw [hπapp]
      change piA A B N (g 0 * tα + g 1 * e₂₂) • TriBimod.of v₀ = 0
      rw [map_add, map_mul, map_mul]
      change ((g 0).fst.1 * α + (g 1).fst.1 * 0) • v₀ = 0
      rw [mul_zero, add_zero]
      exact (hann _).mpr ⟨_, rfl⟩
    · intro hf
      have h0 : piA A B N (f 0) • v₀ = 0 := congrArg (fun k : V => k.val.val) hf
      obtain ⟨c, hc⟩ := (hann _).mp h0
      refine ⟨![TrivSqZeroExt.inl (c, (0 : B)), f 0 - TrivSqZeroExt.inl ((f 0).fst.1, (0 : B))],
        funext fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      change TrivSqZeroExt.inl (c, (0 : B)) * tα +
        (f 0 - TrivSqZeroExt.inl ((f 0).fst.1, (0 : B))) * e₂₂ = f 0
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.fst_sub]
        refine Prod.ext ?_ ?_
        · change c * α + ((f 0).fst.1 - (f 0).fst.1) * 0 = (f 0).fst.1
          rw [mul_zero, add_zero]; exact hc.symm
        · change 0 * 0 + ((f 0).fst.2 - 0) * 1 = (f 0).fst.2
          simp
      · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.snd_sub]
        simp only [tα, e₂₂, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero, add_zero,
          sub_zero, zero_add]
        rw [TriBimod.op_smul_def]
        change (MulOpposite.op (1 : B) : Bᵐᵒᵖ) • (f 0).snd = (f 0).snd
        rw [MulOpposite.op_one, one_smul]
  have hKproj : Module.Projective T K :=
    projective_of_baer_rightDual π hπ αm hrange (Module.Baer.of_injective hKinj)
  have hKP : Projective K := (IsProjective.iff_projective (R := T) K).mp hKproj
  have hVproj : Projective (ModuleCat.of A V) := projective_of_restrictScalars piA_surjective hKP
  have : Module.Projective A V := (IsProjective.iff_projective (R := A) _).mpr hVproj
  have h0 := eq_zero_of_smul_eq_zero_of_projective hα (v := (⟨TriBimod.of v₀, hv₀⟩ : V))
    (Subtype.ext ((hann α).mpr ⟨1, (one_mul α).symm⟩))
  exact hv₀ne (congrArg (fun w : V => TriBimod.val w.val) h0)

end TriGlDim

end DartLean
