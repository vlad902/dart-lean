module

public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

namespace DartLean

universe u

/-! # The socle of a matrix ring

The half of `Soc(Mₙ(R)) = Mₙ(Soc R)` (Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM **131**, §11; Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §9) that the
`MP_2` ("passes to matrix rings") metaproperties of the socle family need, packaged so that it
composes with the **corner** engine of `DartLean/Slop/Matrix/CornerMorita.lean`.

`E := E_{i₀i₀}` is a full idempotent of `A := Mₙ(R)` with `EAE ≅ R`
(`Corner.matrixUnit_idem`/`Corner.matrixUnit_full`/`Corner.matrixCornerEquiv`), so the corner
engine transports a property of `R` to the *column ideal* `A·E = Ideal.span {E}`; what is missing
is the last step back up to `A` itself.  That step is supplied here, for the two shapes that
actually occur, by the **column decomposition**

```
x = ∑ⱼ (x · E_{j i₀}) · E_{i₀ j}          (`MatrixSocle.sum_mul_single`)
```

with every `x · E_{j i₀}` lying in `A·E` (`MatrixSocle.mul_single_mem_span`).  Since the left
socle is a *two-sided* ideal (`DartLean.socle_isTwoSided`, `DartLean/Slop/Socle/ModuleSocle.lean`), the
decomposition says `Soc A` is recovered from `Soc A ⊓ A·E` by finitely many right
multiplications:

* `MatrixSocle.fg_socle_of_fg_inf` — `Soc A ⊓ A·E` finitely generated ⟹ `Soc A` finitely
  generated (`P_99`), because `Soc A = ⨆ⱼ (Soc A ⊓ A·E) · E_{i₀ j}`.
* `MatrixSocle.isEssential_socle_of_isEssentialIn` — `Soc A ⊓ A·E` essential **in `A·E`** ⟹
  `Soc A` essential in `A` (`P_101`).  Here the direct-sum decomposition `A ≅ (A·E)ⁿ` is avoided
  entirely: right multiplication by `E_{j i₀}` is a left `A`-linear map of `A` into `A·E`, so
  `Essential.isEssential_comap_of_isEssentialIn` makes each preimage
  `Cⱼ := {x | x·E_{j i₀} ∈ Soc A}` essential in `A`, and `⨅ⱼ Cⱼ ≤ Soc A` by the decomposition
  again (a finite intersection of essentials is essential, `essential_inf`).

`P_100` (nonzero socle) needs nothing from this file: `Soc(EAE) ≠ 0` already forces
`A·Soc(EAE) ≠ 0` inside `Soc A` by the corner engine alone.
-/

namespace MatrixSocle

open Matrix

variable {R : Type u} [Ring R] {n : ℕ} (i₀ : Fin n)

/-- **The column decomposition of a matrix**: `x = ∑ⱼ (x · E_{j i₀}) · E_{i₀ j}`, the elementary
form of `A ≅ (A·E_{i₀i₀})ⁿ` (`Corner.matrixColEquiv`). -/
theorem sum_mul_single (x : Matrix (Fin n) (Fin n) R) :
    ∑ j, x * single j i₀ (1 : R) * single i₀ j (1 : R) = x := by
  have h : ∀ j : Fin n, x * single j i₀ (1 : R) * single i₀ j (1 : R) = x * single j j (1 : R) :=
    fun j => by rw [mul_assoc, single_mul_single_same, mul_one]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_single_one, mul_one]

/-- Every `x · E_{j i₀}` lies in the column ideal `A·E_{i₀i₀}`. -/
theorem mul_single_mem_span (x : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    x * single j i₀ (1 : R) ∈
      Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)) :=
  Ideal.mem_span_singleton'.2
    ⟨x * single j i₀ 1, by rw [mul_assoc, single_mul_single_same, mul_one]⟩

/-- **`Soc(Mₙ(R))` is the sum of the right translates of its column part.**  `⊆` is the column
decomposition, `⊇` is two-sidedness of the left socle. -/
theorem socle_eq_iSup_map (i₀ : Fin n) :
    Ring.socle (Matrix (Fin n) (Fin n) R)
      = ⨆ j : Fin n, Submodule.map (Corner.rmulEnd (single i₀ j (1 : R)))
          (Ring.socle (Matrix (Fin n) (Fin n) R) ⊓
            Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R))) := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun j => ?_)
  · rw [← sum_mul_single i₀ x]
    refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact Submodule.mem_map_of_mem
      ⟨Ideal.mul_mem_right _ _ hx, mul_single_mem_span i₀ x j⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_right _ _ hy.1

/-- **`MP_2` engine for `P_99`**: if the column part `Soc(Mₙ(R)) ⊓ Mₙ(R)·E_{i₀i₀}` is finitely
generated, so is `Soc(Mₙ(R))` — it is the sum of its `n` right translates. -/
theorem fg_socle_of_fg_inf
    (h : (Ring.socle (Matrix (Fin n) (Fin n) R) ⊓
      Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R))).FG) :
    (Ring.socle (Matrix (Fin n) (Fin n) R)).FG := by
  rw [socle_eq_iSup_map i₀]
  exact Submodule.fg_iSup _ fun j => Submodule.FG.map (f := Corner.rmulEnd (single i₀ j (1 : R))) h

/-- **`MP_2` engine for `P_101`**: if the column part `Soc(Mₙ(R)) ⊓ Mₙ(R)·E_{i₀i₀}` is essential
*in the column ideal*, then `Soc(Mₙ(R))` is essential in `Mₙ(R)`.

Right multiplication by `E_{j i₀}` is a left `Mₙ(R)`-linear map landing in the column ideal, so
each `Cⱼ = (Soc ⊓ column).comap (· * E_{j i₀})` is essential
(`isEssential_comap_of_isEssentialIn`, i.e. Lam, *Lectures on Modules and Rings*, GTM **189**,
Exercise (3.7)); a finite intersection of essential submodules is essential, and
`⨅ⱼ Cⱼ ≤ Soc(Mₙ(R))` by the column decomposition together with two-sidedness of the socle. -/
theorem isEssential_socle_of_isEssentialIn
    (h : IsEssentialIn
      (Ring.socle (Matrix (Fin n) (Fin n) R) ⊓
        Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)))
      (Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)))) :
    IsEssential (Ring.socle (Matrix (Fin n) (Fin n) R)) := by
  classical
  set C : Fin n → Ideal (Matrix (Fin n) (Fin n) R) := fun j =>
    Submodule.comap (Corner.rmulEnd (single j i₀ (1 : R)))
      (Ring.socle (Matrix (Fin n) (Fin n) R) ⊓
        Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R))) with hC
  have hCess : ∀ j, IsEssential (C j) := fun j =>
    isEssential_comap_of_isEssentialIn _ h fun x => mul_single_mem_span i₀ x j
  have hfin : ∀ s : Finset (Fin n), IsEssential (s.inf C) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isEssential_top (R := Matrix (Fin n) (Fin n) R)
    | insert a s _ ih => rw [Finset.inf_insert]; exact essential_inf (hCess a) ih
  refine IsEssential.mono (fun x hx => ?_) (hfin Finset.univ)
  have hxj : ∀ j : Fin n, x * single j i₀ (1 : R) ∈
      Ring.socle (Matrix (Fin n) (Fin n) R) ⊓
        Ideal.span ({single i₀ i₀ (1 : R)} : Set (Matrix (Fin n) (Fin n) R)) := by
    intro j
    have hle : Finset.univ.inf C ≤ C j := Finset.inf_le (Finset.mem_univ j)
    have := hle hx
    rw [hC] at this
    exact this
  rw [← sum_mul_single i₀ x]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hxj j).1

end MatrixSocle

end DartLean
