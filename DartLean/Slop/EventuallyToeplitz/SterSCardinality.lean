module

public import DartLean.Slop.EventuallyToeplitz.SterS
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

namespace DartLean

namespace SterS

universe u

variable {A : Type u} [Ring A]

/-! # `#(M_ℕ(A)) ≤ #A ^ ℵ₀`

A generic bound on the size of the column-finite matrix ring, used for `RING_000067`'s
cardinality: `f : E A` is determined by its entry function `entry f : ℕ → ℕ → A`
(`entry_injective`), so `E A` embeds into `ℕ → ℕ → A`, of size `(#A ^ ℵ₀) ^ ℵ₀ = #A ^ ℵ₀`
(`Cardinal.mk_arrow` twice, `Cardinal.mul_eq_self`/`Cardinal.aleph0_mul_aleph0` to collapse the
exponent `ℵ₀ * ℵ₀`). -/

/-- `f` is determined by its entries. -/
theorem entry_injective : Function.Injective (fun f : E A => entry f) := by
  intro f g h
  refine ext_of_single fun j c => ?_
  have hej : f (e j) = g (e j) := by
    refine Finsupp.ext fun i => ?_
    simpa [entry_def] using congrFun (congrFun h i) j
  have hsingle : ∀ x : E A, x (Finsupp.single j c) = (MulOpposite.op c) • x (e j) := by
    intro x
    have : Finsupp.single j c = (MulOpposite.op c) • e j := by simp [e, Finsupp.smul_single]
    rw [this, map_smul]
  rw [hsingle f, hsingle g, hej]

/-- **`#(M_ℕ(A)) ≤ #A ^ ℵ₀`.** -/
theorem card_E_le : Cardinal.mk (E A) ≤ Cardinal.mk A ^ Cardinal.aleph0 := by
  refine le_trans (Cardinal.mk_le_of_injective entry_injective) ?_
  have h1 : Cardinal.mk (ℕ → A) = Cardinal.mk A ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_aleph0]
  have h2 : Cardinal.mk (ℕ → ℕ → A) = Cardinal.mk (ℕ → A) ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_aleph0]
  rw [h2, h1, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-! # `#(S(A, A)) = #A ^ ℵ₀`, for a commutative `A`

Generalizes `RING_000070`'s own top-row Toeplitz elements (`Slop/Rings/R_70/Toeplitz.lean`,
built for `A = ℚ` and `g : ℕ → Bool`) to an arbitrary `g : ℕ → A`: the "top row only" matrix
`topRow g` (`eⱼ ↦ g(j)·e₀`) trivially satisfies the Toeplitz-tail condition (rows `≥ 1` vanish)
and, since `A = F` here, the `F`-tail condition too (`algebraMap A A = id`, so every entry is
trivially in its range).  This gives the lower bound `#(ℕ → A) ≤ #(S(A,A))` matching the upper
bound `card_E_le`. -/

section RowZero

variable {A : Type u} [CommRing A]

/-- The "top row only" matrix for `g : ℕ → A`: `eⱼ ↦ g(j) · e₀`. -/
noncomputable def topRow (g : ℕ → A) : E A where
  toFun v := Finsupp.single 0 (v.sum fun k c => g k * c)
  map_add' v w := by
    rw [Finsupp.sum_add_index' (fun k => mul_zero (g k)) (fun k c c' => mul_add (g k) c c'),
      Finsupp.single_add]
  map_smul' r v := by
    have hsum : (r • v).sum (fun k c => g k * c) = (v.sum fun k c => g k * c) * r.unop := by
      rw [Finsupp.sum_smul_index' (fun k => mul_zero (g k))]
      simp_rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc]
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    change Finsupp.single 0 ((r • v).sum fun k c => g k * c)
      = r • Finsupp.single 0 (v.sum fun k c => g k * c)
    rw [hsum, Finsupp.smul_single, MulOpposite.smul_eq_mul_unop]

theorem entry_topRow (g : ℕ → A) (i j : ℕ) :
    entry (topRow g) i j = if i = 0 then g j else 0 := by
  rw [entry_def, e]
  change Finsupp.single 0 ((Finsupp.single j (1 : A)).sum fun k c => g k * c) i = _
  have hsum : (Finsupp.single j (1 : A)).sum (fun k c => g k * c) = g j := by
    simp [Finsupp.sum_single_index]
  rw [hsum, Finsupp.single_apply]
  by_cases h : i = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem isToeplitzTail_topRow (g : ℕ → A) : IsToeplitzTail (topRow g) := by
  refine ⟨1, fun i j hi => ?_⟩
  rw [entry_topRow, entry_topRow]
  have h1 : i ≠ 0 := by omega
  simp [h1]

theorem isFTail_topRow (g : ℕ → A) : IsFTail A (topRow g) :=
  ⟨0, fun i j _ => ⟨entry (topRow g) i j, rfl⟩⟩

theorem topRow_mem_sub (g : ℕ → A) : topRow g ∈ sub A A :=
  ⟨isToeplitzTail_topRow g, isFTail_topRow g⟩

theorem topRow_injective : Function.Injective (fun g : ℕ → A => topRow g) := by
  intro g g' h
  funext j
  have := congrFun (congrFun (congrArg entry h) 0) j
  simpa [entry_topRow] using this

/-- **`#(S(A, A)) = #A ^ ℵ₀`**, for a commutative `A`: sandwiched between the `topRow` embedding
of `ℕ → A` (lower bound) and `card_E_le` applied to the ambient `E A` (upper bound). -/
theorem card_sub_self_eq : Cardinal.mk (sub A A) = Cardinal.mk A ^ Cardinal.aleph0 := by
  have hlo : Cardinal.mk (ℕ → A) ≤ Cardinal.mk (sub A A) :=
    Cardinal.mk_le_of_injective (f := fun g => (⟨topRow g, topRow_mem_sub g⟩ : sub A A))
      (fun g g' h => topRow_injective (congrArg Subtype.val h))
  have heq : Cardinal.mk (ℕ → A) = Cardinal.mk A ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_aleph0]
  have hhi : Cardinal.mk (sub A A) ≤ Cardinal.mk (E A) :=
    Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun x => x ∈ sub A A))
  refine le_antisymm (hhi.trans card_E_le) ?_
  rwa [heq] at hlo

end RowZero

end SterS

end DartLean
