module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

universe u

namespace DartLean

/-! # Projectivity of left ideals along a ring surjection with idempotent kernel

Let `π : A ↠ C` be a surjective ring homomorphism whose kernel `K` is idempotent (`K ⊆ K²`,
written elementwise: every element of `K` is a finite `A`-combination of products `a * b` with
`a, b ∈ K`).  If a left ideal `L ⊇ K` of `A` is projective, then `π(L)` is a projective left
`C`-module.  Hence (`forall_projective_of_surjective`): **a quotient of a left hereditary ring by
an idempotent two-sided ideal is left hereditary.**

The usual proof goes through `C ⊗_A L = L / K L` and `K L = K` (as `K = K² ⊆ K L ⊆ K`).  Mathlib
has no tensor product over a noncommutative ring, so we argue elementwise: a dual basis
`s : L → (L →₀ A)` of `L` is pushed along `π` to `G : L → (L →₀ C)`; `G` kills `K` (because
`K = K²` and `G (a • l) = π a • G l`), so it descends to `π(L)`, where it splits the
`C`-linear surjection `(L →₀ C) ↠ π(L)`, `[l] ↦ π l`.  A summand of a free module is projective.

Main declarations:
* `ProjQuot.idemSpan` — the left ideal spanned by products of two kernel elements;
* `ProjQuot.projective_of_surjective` — `π(L)` (as the left ideal `L̄` of `C` with preimage `L`) is
  projective;
* `ProjQuot.forall_projective_of_surjective` — left heredity passes to `C`.
-/

namespace ProjQuot

variable {A C : Type u} [Ring A] [Ring C]

/-- The left ideal of `A` spanned by the products `a * b` of two elements of `ker π`; the kernel
is idempotent exactly when it is contained in this ideal. -/
def idemSpan (π : A →+* C) : Ideal A :=
  Submodule.span A {x | ∃ a b, π a = 0 ∧ π b = 0 ∧ x = a * b}

/-- **Projectivity descends along a surjection with idempotent kernel.**  If `L̄` is a left
ideal of `C` whose preimage `L = π⁻¹(L̄)` is a projective left `A`-module, then `L̄` is a projective
left `C`-module. -/
theorem projective_of_surjective (π : A →+* C) (hπ : Function.Surjective π)
    (hK : ∀ k, π k = 0 → k ∈ idemSpan π) (Lb : Ideal C)
    (hL : Module.Projective A (Lb.comap π)) : Module.Projective C Lb := by
  classical
  set L : Ideal A := Lb.comap π with hLdef
  obtain ⟨s, hs⟩ := Module.projective_def.mp hL
  -- `G` : the dual basis pushed along `π`
  let G : L → (L →₀ C) := fun y => Finsupp.mapRange π (map_zero π) (s y)
  have hGadd : ∀ y y' : L, G (y + y') = G y + G y' := by
    intro y y'
    simp only [G, map_add]
    exact Finsupp.mapRange_add (map_add π) _ _
  have hGsmul : ∀ (a : A) (y : L), G (a • y) = π a • G y := by
    intro a y
    ext l
    simp [G, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  have hGzero : G 0 = 0 := by simp [G]
  -- `G` kills the kernel
  have hGker : ∀ y : L, π y = 0 → G y = 0 := by
    intro y hy
    have hmem := hK y hy
    -- induct on the span, keeping track of membership in `L`
    suffices h : ∀ x (hx : x ∈ idemSpan π), ∀ hxL : x ∈ L, G ⟨x, hxL⟩ = 0 from h _ hmem y.property
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      intro hxL
      have hbL : b ∈ L := by
        change π b ∈ Lb
        rw [hb]; exact Lb.zero_mem
      have : (⟨a * b, hxL⟩ : L) = a • ⟨b, hbL⟩ := rfl
      rw [this, hGsmul, ha, zero_smul]
    | zero => intro _; exact hGzero
    | add x x' hx hx' ihx ihx' =>
      intro hxL
      -- both summands lie in the kernel-span, hence in `L` (`π` kills them)
      have hker : ∀ z ∈ idemSpan π, π z = 0 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a, b, ha, _, rfl⟩ := hz
          rw [map_mul, ha, zero_mul]
        | zero => exact map_zero π
        | add z z' _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul r z _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
      have hxL' : x ∈ L := by change π x ∈ Lb; rw [hker x hx]; exact Lb.zero_mem
      have hxL'' : x' ∈ L := by change π x' ∈ Lb; rw [hker x' hx']; exact Lb.zero_mem
      have : (⟨x + x', hxL⟩ : L) = ⟨x, hxL'⟩ + ⟨x', hxL''⟩ := rfl
      rw [this, hGadd, ihx hxL', ihx' hxL'', add_zero]
    | smul r x hx ih =>
      intro hxL
      have hker : ∀ z ∈ idemSpan π, π z = 0 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a, b, ha, _, rfl⟩ := hz
          rw [map_mul, ha, zero_mul]
        | zero => exact map_zero π
        | add z z' _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul r z _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
      have hxL' : x ∈ L := by change π x ∈ Lb; rw [hker x hx]; exact Lb.zero_mem
      have : (⟨r • x, hxL⟩ : L) = r • ⟨x, hxL'⟩ := rfl
      rw [this, hGsmul, ih hxL', smul_zero]
  have hGcongr : ∀ y y' : L, π y = π y' → G y = G y' := by
    intro y y' h
    have h0 : G (y - y') = 0 := hGker _ (by simp [h])
    have : G y = G (y - y') + G y' := by rw [← hGadd, sub_add_cancel]
    rw [this, h0, zero_add]
  -- lifting elements of `L̄` to `L`
  have hlift : ∀ z : Lb, ∃ y : L, π y = z := by
    intro z
    obtain ⟨a, ha⟩ := hπ z
    exact ⟨⟨a, by change π a ∈ Lb; rw [ha]; exact z.property⟩, ha⟩
  choose lift hlift using hlift
  -- the splitting map
  let i : Lb →ₗ[C] (L →₀ C) :=
    { toFun := fun z => G (lift z)
      map_add' := by
        intro z z'
        rw [← hGadd]
        refine hGcongr _ _ ?_
        simp only [map_add, Submodule.coe_add, hlift]
      map_smul' := by
        intro c z
        obtain ⟨r, rfl⟩ := hπ c
        simp only [RingHom.id_apply]
        rw [← hGsmul]
        refine hGcongr _ _ ?_
        simp only [Submodule.coe_smul, smul_eq_mul, map_mul, hlift] }
  let p : (L →₀ C) →ₗ[C] Lb := Finsupp.linearCombination C
    (fun l : L => (⟨π l, Ideal.mem_comap.mp l.property⟩ : Lb))
  have hpG : ∀ y : L, ((p (G y) : Lb) : C) = π y := by
    intro y
    have hy : ((Finsupp.linearCombination A id (s y) : L) : A) = y := by rw [hs y]
    simp only [p, G, Finsupp.linearCombination_apply] at hy ⊢
    rw [Finsupp.sum_mapRange_index (by intro; exact zero_smul _ _)]
    rw [← hy]
    simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, map_sum,
      map_mul, id]
  refine Module.Projective.of_split i p ?_
  ext z
  change ((p (G (lift z)) : Lb) : C) = z
  rw [hpG, hlift]

/-- **A quotient of a left hereditary ring by an idempotent two-sided ideal is left
hereditary**, in surjection form. -/
theorem forall_projective_of_surjective (π : A →+* C) (hπ : Function.Surjective π)
    (hK : ∀ k, π k = 0 → k ∈ idemSpan π) (hA : ∀ L : Ideal A, Module.Projective A L) :
    ∀ Lb : Ideal C, Module.Projective C Lb := fun Lb =>
  projective_of_surjective π hπ hK Lb (hA _)

end ProjQuot

end DartLean
