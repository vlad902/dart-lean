module

public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

universe u

namespace DartLean

open _root_.DartLean.TrivSqZeroExt

/-!
# Composition length of a product ring, of a square-zero extension, and of a triangular ring

Three additivity formulas for DART's `DIM_000002`, all obtained from the general toolkit at the
bottom of `DartLean/Slop/ChainConditions/CompositionLength.lean` (`length_eq_of_semilinear`,
`length_eq_add_submodule`, `length_eq_add_of_isCompl`).

* `length_prod_ring` / `length_prod_ring_op` — `ℓ(A × B) = ℓ(A) + ℓ(B)`.
* `length_trivSqZeroExt` / `length_trivSqZeroExt_op` — for `T = R ⋉ W`,
  `ℓ(T) = ℓ_R(W) + ℓ(R)` on the left and `ℓ(Tᵐᵒᵖ) = ℓ_{Rᵐᵒᵖ}(W) + ℓ(Rᵐᵒᵖ)` on the right.
* `length_triangular` / `length_triangular_op` — for `T = [[A, N], [0, B]]`,
  `ℓ(T) = ℓ_A(N) + ℓ(A) + ℓ(B)` on the left and `ℓ(Tᵐᵒᵖ) = ℓ_{Bᵐᵒᵖ}(N) + ℓ(Aᵐᵒᵖ) + ℓ(Bᵐᵒᵖ)` on
  the right.

The triangular formulas are exactly where DART's left/right asymmetry in this column lives:
`RING_000087 = [[ℂ, ℍ], [0, ℍ]]` has `ℓ = 2 + 1 + 1 = 4` on the left (`ℍ` has `ℂ`-dimension `2`)
and `1 + 1 + 1 = 3` on the right (`ℍ` is simple as a right `ℍ`-module), and `RING_000020 =
[[ℚ, k], [0, k]]` has `∞` on the left and `3` on the right for the same reason.
-/

/-! ### Product rings -/

section Prod

variable (A B : Type*) [Ring A] [Ring B]

/-- The left ideal `A × 0` of `A × B`. -/
def prodFstIdeal : Submodule (A × B) (A × B) where
  carrier := {x | x.2 = 0}
  add_mem' {a b} ha hb := show a.2 + b.2 = 0 by rw [show a.2 = 0 from ha, show b.2 = 0 from hb,
    add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := show c.2 * x.2 = 0 by rw [show x.2 = 0 from hx, mul_zero]

/-- The left ideal `0 × B` of `A × B`. -/
def prodSndIdeal : Submodule (A × B) (A × B) where
  carrier := {x | x.1 = 0}
  add_mem' {a b} ha hb := show a.1 + b.1 = 0 by rw [show a.1 = 0 from ha, show b.1 = 0 from hb,
    add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := show c.1 * x.1 = 0 by rw [show x.1 = 0 from hx, mul_zero]

theorem prodIsCompl : IsCompl (prodFstIdeal A B) (prodSndIdeal A B) := by
  constructor
  · refine disjoint_iff.mpr (le_antisymm (fun x hx => ?_) bot_le)
    have h2 : x.2 = 0 := hx.1
    have h1 : x.1 = 0 := hx.2
    exact (Submodule.mem_bot _).mpr (Prod.ext h1 h2)
  · refine codisjoint_iff.mpr (le_antisymm le_top fun x _ => ?_)
    have : x = (x.1, 0) + (0, x.2) := by simp
    rw [this]
    exact Submodule.add_mem_sup (show ((x.1, 0) : A × B).2 = 0 from rfl)
      (show ((0, x.2) : A × B).1 = 0 from rfl)

/-- `A × 0`, as an `A × B`-module, is `A` with the action through the first projection. -/
def prodFstLin : (prodFstIdeal A B) →ₛₗ[RingHom.fst A B] A where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `0 × B`, as an `A × B`-module, is `B` with the action through the second projection. -/
def prodSndLin : (prodSndIdeal A B) →ₛₗ[RingHom.snd A B] B where
  toFun x := x.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prodFstLin_bijective : Function.Bijective (prodFstLin A B) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    exact Subtype.ext (Prod.ext h (by rw [show x.2 = 0 from hx, show y.2 = 0 from hy]))
  · exact fun a => ⟨⟨(a, 0), rfl⟩, rfl⟩

theorem prodSndLin_bijective : Function.Bijective (prodSndLin A B) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    exact Subtype.ext (Prod.ext (by rw [show x.1 = 0 from hx, show y.1 = 0 from hy]) h)
  · exact fun b => ⟨⟨(0, b), rfl⟩, rfl⟩

/-- **`ℓ(A × B) = ℓ(A) + ℓ(B)`.** -/
theorem length_prod_ring :
    Module.length (A × B) (A × B) = Module.length A A + Module.length B B := by
  have : RingHomSurjective (RingHom.fst A B) := ⟨fun a => ⟨(a, 0), rfl⟩⟩
  have : RingHomSurjective (RingHom.snd A B) := ⟨fun b => ⟨(0, b), rfl⟩⟩
  rw [length_eq_add_of_isCompl (prodIsCompl A B),
    length_eq_of_semilinear (prodFstLin A B) (prodFstLin_bijective A B),
    length_eq_of_semilinear (prodSndLin A B) (prodSndLin_bijective A B)]

/-- `(A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ`. -/
def prodOpRingEquiv : (A × B)ᵐᵒᵖ ≃+* Aᵐᵒᵖ × Bᵐᵒᵖ where
  toFun x := (MulOpposite.op x.unop.1, MulOpposite.op x.unop.2)
  invFun p := MulOpposite.op (p.1.unop, p.2.unop)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **`ℓ((A × B)ᵐᵒᵖ) = ℓ(Aᵐᵒᵖ) + ℓ(Bᵐᵒᵖ)`.** -/
theorem length_prod_ring_op :
    Module.length (A × B)ᵐᵒᵖ (A × B)ᵐᵒᵖ
      = Module.length Aᵐᵒᵖ Aᵐᵒᵖ + Module.length Bᵐᵒᵖ Bᵐᵒᵖ := by
  rw [length_eq_of_ringEquiv (prodOpRingEquiv A B), length_prod_ring]

end Prod

/-! ### Finite products of rings, `n`-ary

Mathlib's `Module.length_pi_of_fintype` sums length over a **fixed** ring's `Fintype`-indexed
family of modules; this is the missing self-length analogue for a `Fintype`-indexed family of
**rings**, each acting on itself.  Proved by the identical `Fintype.induction_empty_option`
argument, using `RingEquiv.piCongrLeft`/`RingEquiv.piOptionEquivProd` in place of the `LinearEquiv`
versions and `length_prod_ring` in place of `Module.length_prod`. -/

section PiRing

/-- **`ℓ(∏ i, R i) = ∑ i, ℓ(R i)`** for a `Fintype`-indexed family of rings, each as a module over
itself. -/
theorem length_pi_ring_of_fintype : ∀ {ι : Type*} [Fintype ι]
    (R : ι → Type*) [∀ i, Ring (R i)],
    Module.length (Π i, R i) (Π i, R i) = ∑ i, Module.length (R i) (R i) := by
  apply Fintype.induction_empty_option
  · intro α β _ e IH R _
    let _ : Fintype α := .ofEquiv β e.symm
    rw [← length_eq_of_ringEquiv (RingEquiv.piCongrLeft R e), IH,
      e.sum_comp (fun i => Module.length (R i) (R i))]
  · intro R _
    simp [Module.length_eq_zero]
  · intro ι _ IH R _
    rw [length_eq_of_ringEquiv (RingEquiv.piOptionEquivProd (R := R)), length_prod_ring, IH,
      add_comm, Fintype.sum_option, add_comm]

end PiRing

/-! ### Square-zero extensions -/

section TrivSqZero

variable (R W : Type u) [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

/-- The square-zero ideal `inr W` of `T(R, W)`, as a **left** submodule. -/
def sqZeroLeft : Submodule (TrivSqZeroExt R W) (TrivSqZeroExt R W) where
  carrier := {x | x.fst = 0}
  add_mem' {a b} ha hb := show (a + b).fst = 0 by
    rw [TrivSqZeroExt.fst_add, show a.fst = 0 from ha, show b.fst = 0 from hb, add_zero]
  zero_mem' := TrivSqZeroExt.fst_zero
  smul_mem' c x hx := show (c * x).fst = 0 by
    rw [TrivSqZeroExt.fst_mul, show x.fst = 0 from hx, mul_zero]

/-- The square-zero ideal, as a left `T(R, W)`-module, is `W` with the action through `fst`. -/
def sqZeroLeftLin : (sqZeroLeft R W) →ₛₗ[fstRingHom R W] W where
  toFun x := x.val.snd
  map_add' _ _ := rfl
  map_smul' c x := by
    change (c * x.val).snd = c.fst • x.val.snd
    rw [TrivSqZeroExt.snd_mul, show x.val.fst = 0 from x.property, MulOpposite.op_zero, zero_smul,
      add_zero]

theorem sqZeroLeftLin_bijective : Function.Bijective (sqZeroLeftLin R W) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    refine Subtype.ext (TrivSqZeroExt.ext ?_ h)
    rw [show x.fst = 0 from hx, show y.fst = 0 from hy]
  · exact fun w => ⟨⟨TrivSqZeroExt.inr w, TrivSqZeroExt.fst_inr R w⟩, TrivSqZeroExt.snd_inr R w⟩

/-- The projection `T(R, W) → R`, as a semilinear map over itself. -/
def fstSemilin : TrivSqZeroExt R W →ₛₗ[fstRingHom R W] R where
  toFun x := x.fst
  map_add' _ _ := TrivSqZeroExt.fst_add _ _
  map_smul' _ _ := TrivSqZeroExt.fst_mul _ _

theorem sqZeroLeft_le_ker : sqZeroLeft R W ≤ LinearMap.ker (fstSemilin R W) :=
  fun _ hx => hx

theorem liftQ_fst_bijective :
    Function.Bijective ((sqZeroLeft R W).liftQ (fstSemilin R W) (sqZeroLeft_le_ker R W)) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        refine (Submodule.Quotient.eq _).mpr ?_
        change (a - b).fst = 0
        rw [TrivSqZeroExt.fst_sub, show a.fst = b.fst from h, sub_self]
  · intro r
    exact ⟨Submodule.Quotient.mk (TrivSqZeroExt.inl r), TrivSqZeroExt.fst_inl R r⟩

/-- **`ℓ(R ⋉ W) = ℓ_R(W) + ℓ(R)` on the left.** -/
theorem length_trivSqZeroExt :
    Module.length (TrivSqZeroExt R W) (TrivSqZeroExt R W)
      = Module.length R W + Module.length R R := by
  have : RingHomSurjective (fstRingHom R W) :=
    ⟨fun r => ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.fst_inl R r⟩⟩
  rw [length_eq_add_submodule (sqZeroLeft R W),
    length_eq_of_semilinear (sqZeroLeftLin R W) (sqZeroLeftLin_bijective R W),
    length_eq_of_semilinear _ (liftQ_fst_bijective R W)]

/-! #### The right-hand mirror -/

/-- The square-zero ideal `inr W`, as a **right** submodule (i.e. a submodule of `Tᵐᵒᵖ`). -/
def sqZeroRight : Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W)ᵐᵒᵖ where
  carrier := {x | x.unop.fst = 0}
  add_mem' {a b} ha hb := show (a.unop + b.unop).fst = 0 by
    rw [TrivSqZeroExt.fst_add, show a.unop.fst = 0 from ha, show b.unop.fst = 0 from hb, add_zero]
  zero_mem' := TrivSqZeroExt.fst_zero
  smul_mem' c x hx := show (x.unop * c.unop).fst = 0 by
    rw [TrivSqZeroExt.fst_mul, show x.unop.fst = 0 from hx, zero_mul]

/-- The right square-zero ideal is `W` with the right `R`-action. -/
def sqZeroRightLin : (sqZeroRight R W) →ₛₗ[RingHom.op (fstRingHom R W)] W where
  toFun x := x.val.unop.snd
  map_add' _ _ := rfl
  map_smul' c x := by
    change (x.val.unop * c.unop).snd = (MulOpposite.op c.unop.fst : Rᵐᵒᵖ) • x.val.unop.snd
    rw [TrivSqZeroExt.snd_mul, show x.val.unop.fst = 0 from x.property, zero_smul, zero_add]

theorem sqZeroRightLin_bijective : Function.Bijective (sqZeroRightLin R W) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    refine Subtype.ext (MulOpposite.unop_injective (TrivSqZeroExt.ext ?_ h))
    rw [show x.unop.fst = 0 from hx, show y.unop.fst = 0 from hy]
  · exact fun w => ⟨⟨MulOpposite.op (TrivSqZeroExt.inr w), TrivSqZeroExt.fst_inr R w⟩,
      TrivSqZeroExt.snd_inr R w⟩

/-- The projection `Tᵐᵒᵖ → Rᵐᵒᵖ`, as a semilinear map. -/
def fstSemilinOp :
    (TrivSqZeroExt R W)ᵐᵒᵖ →ₛₗ[RingHom.op (fstRingHom R W)] Rᵐᵒᵖ where
  toFun x := MulOpposite.op x.unop.fst
  map_add' x y := by
    change MulOpposite.op ((x.unop + y.unop).fst)
      = MulOpposite.op x.unop.fst + MulOpposite.op y.unop.fst
    rw [TrivSqZeroExt.fst_add, MulOpposite.op_add]
  map_smul' c x := by
    change MulOpposite.op ((x.unop * c.unop).fst)
      = MulOpposite.op c.unop.fst * MulOpposite.op x.unop.fst
    rw [TrivSqZeroExt.fst_mul, ← MulOpposite.op_mul]

theorem sqZeroRight_le_ker : sqZeroRight R W ≤ LinearMap.ker (fstSemilinOp R W) := by
  intro x hx
  simp only [LinearMap.mem_ker]
  change MulOpposite.op x.unop.fst = 0
  rw [show x.unop.fst = 0 from hx, MulOpposite.op_zero]

theorem liftQ_fstOp_bijective :
    Function.Bijective
      ((sqZeroRight R W).liftQ (fstSemilinOp R W) (sqZeroRight_le_ker R W)) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        have h' : MulOpposite.op a.unop.fst = MulOpposite.op b.unop.fst := h
        refine (Submodule.Quotient.eq _).mpr ?_
        change (a.unop - b.unop).fst = 0
        rw [TrivSqZeroExt.fst_sub,
          show a.unop.fst = b.unop.fst from MulOpposite.op_injective h', sub_self]
  · intro r
    refine ⟨Submodule.Quotient.mk (MulOpposite.op (TrivSqZeroExt.inl r.unop)), ?_⟩
    change MulOpposite.op (TrivSqZeroExt.inl r.unop : TrivSqZeroExt R W).fst = r
    rw [TrivSqZeroExt.fst_inl, MulOpposite.op_unop]

/-- **`ℓ((R ⋉ W)ᵐᵒᵖ) = ℓ_{Rᵐᵒᵖ}(W) + ℓ(Rᵐᵒᵖ)` on the right.** -/
theorem length_trivSqZeroExt_op :
    Module.length (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W)ᵐᵒᵖ
      = Module.length Rᵐᵒᵖ W + Module.length Rᵐᵒᵖ Rᵐᵒᵖ := by
  have : RingHomSurjective (RingHom.op (fstRingHom R W)) :=
    ⟨fun r => ⟨MulOpposite.op (TrivSqZeroExt.inl r.unop), by
      change MulOpposite.op (TrivSqZeroExt.inl r.unop : TrivSqZeroExt R W).fst = r
      rw [TrivSqZeroExt.fst_inl, MulOpposite.op_unop]⟩⟩
  rw [length_eq_add_submodule (sqZeroRight R W),
    length_eq_of_semilinear (sqZeroRightLin R W) (sqZeroRightLin_bijective R W),
    length_eq_of_semilinear _ (liftQ_fstOp_bijective R W)]

end TrivSqZero

/-! ### Triangular rings -/

section Triangular

variable (A B N : Type u) [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

omit [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] in
/-- The off-diagonal bimodule over the diagonal `A × B` has the same length as over `A`: the
diagonal acts through its first projection. -/
theorem length_triBimod_diag :
    Module.length (A × B) (TriBimod A B N) = Module.length A (TriBimod A B N) := by
  have : RingHomSurjective (RingHom.fst A B) := ⟨fun a => ⟨(a, 0), rfl⟩⟩
  exact length_eq_of_semilinear (σ := RingHom.fst A B)
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    Function.bijective_id

omit [Module A N] [SMulCommClass A Bᵐᵒᵖ N] in
/-- The off-diagonal bimodule over `(A × B)ᵐᵒᵖ` has the same length as over `Bᵐᵒᵖ`. -/
theorem length_triBimod_diagOp :
    Module.length (A × B)ᵐᵒᵖ (TriBimod A B N) = Module.length Bᵐᵒᵖ (TriBimod A B N) := by
  have : RingHomSurjective (RingHom.op (RingHom.snd A B)) :=
    ⟨fun b => ⟨MulOpposite.op (0, b.unop), rfl⟩⟩
  exact length_eq_of_semilinear (σ := RingHom.op (RingHom.snd A B))
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    Function.bijective_id

/-- **`ℓ([[A, N], [0, B]]) = ℓ_A(N) + ℓ(A) + ℓ(B)` on the left.** -/
theorem length_triangular :
    Module.length (Triangular A B N) (Triangular A B N)
      = Module.length A (TriBimod A B N) + (Module.length A A + Module.length B B) := by
  rw [length_trivSqZeroExt (A × B) (TriBimod A B N), length_triBimod_diag, length_prod_ring]

/-- **`ℓ([[A, N], [0, B]]ᵐᵒᵖ) = ℓ_{Bᵐᵒᵖ}(N) + ℓ(Aᵐᵒᵖ) + ℓ(Bᵐᵒᵖ)` on the right.** -/
theorem length_triangular_op :
    Module.length (Triangular A B N)ᵐᵒᵖ (Triangular A B N)ᵐᵒᵖ
      = Module.length Bᵐᵒᵖ (TriBimod A B N)
        + (Module.length Aᵐᵒᵖ Aᵐᵒᵖ + Module.length Bᵐᵒᵖ Bᵐᵒᵖ) := by
  rw [length_trivSqZeroExt_op (A × B) (TriBimod A B N), length_triBimod_diagOp,
    length_prod_ring_op]

end Triangular

/-! ### Idempotent splitting -/

section Idem

variable {R : Type*} [Ring R]

private theorem mem_span_idem {e : R} (he : IsIdempotentElem e) {x : R} :
    x ∈ (Ideal.span {e} : Ideal R) ↔ x * e = x := by
  constructor
  · rintro hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, he.eq]
  · intro hx
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩

/-- **Idempotent splitting of the length**: `ℓ(R) = ℓ(Re) + ℓ(R(1 - e))`. -/
theorem length_eq_add_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) :
    Module.length R R = Module.length R (Ideal.span {e} : Ideal R)
      + Module.length R (Ideal.span {1 - e} : Ideal R) := by
  have hf : IsIdempotentElem (1 - e) := he.one_sub
  refine length_eq_add_of_isCompl ⟨?_, ?_⟩
  · refine disjoint_iff.mpr (le_antisymm (fun x hx => ?_) bot_le)
    have h1 : x * e = x := (mem_span_idem he).mp hx.1
    have h2 : x * (1 - e) = x := (mem_span_idem hf).mp hx.2
    rw [mul_sub, mul_one, h1, sub_self] at h2
    exact (Submodule.mem_bot _).mpr h2.symm
  · refine codisjoint_iff.mpr (le_antisymm le_top fun x _ => ?_)
    have hx : x = x * e + x * (1 - e) := by rw [mul_sub, mul_one]; abel
    rw [hx]
    exact Submodule.add_mem_sup ((mem_span_idem he).mpr (by rw [mul_assoc, he.eq]))
      ((mem_span_idem hf).mpr (by rw [mul_assoc, hf.eq]))

end Idem

/-! ### Two-sided ideals as right ideals

A chain of **two-sided** ideals is simultaneously a chain of left ideals and a chain of right
ideals, so it bounds both of DART's `DIM_000002` cells from below at once. -/

section OpIdeal

variable {R : Type*} [Ring R]

/-- A left ideal that is also closed under right multiplication, read as a submodule of `Rᵐᵒᵖ`. -/
def opIdealR (L : Submodule R R) (h : ∀ (z : R) {x : R}, x ∈ L → x * z ∈ L) :
    Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  carrier := {x | x.unop ∈ L}
  add_mem' ha hb := L.add_mem ha hb
  zero_mem' := L.zero_mem
  smul_mem' z _ hx := h z.unop hx

@[simp] theorem mem_opIdealR {L : Submodule R R} {h} {x : Rᵐᵒᵖ} :
    x ∈ opIdealR L h ↔ x.unop ∈ L := Iff.rfl

theorem opIdealR_lt_opIdealR {L L' : Submodule R R} {h h'} (hlt : L < L') :
    opIdealR L h < opIdealR L' h' := by
  refine lt_of_le_of_ne (fun x hx => hlt.le hx) fun hc => hlt.ne (SetLike.ext fun y => ?_)
  constructor
  · intro hy
    exact (SetLike.ext_iff.mp hc (MulOpposite.op y)).mp hy
  · intro hy
    exact (SetLike.ext_iff.mp hc (MulOpposite.op y)).mpr hy

theorem bot_lt_opIdealR {L : Submodule R R} {h} (hL : ⊥ < L) : ⊥ < opIdealR L h := by
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff L).mp hL.ne'
  refine bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨MulOpposite.op y, hy, ?_⟩)
  simpa using hy0

theorem opIdealR_lt_top {L : Submodule R R} {h} (hL : L < ⊤) : opIdealR L h < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun hc => hL.ne (le_antisymm le_top fun y _ => ?_)
  have : MulOpposite.op y ∈ opIdealR L h := hc ▸ Submodule.mem_top
  exact this

end OpIdeal

end DartLean
