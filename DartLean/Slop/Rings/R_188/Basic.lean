module

public import DartLean.Slop.Rings.R_188.Def
public import DartLean.Slop.Regular.StableRange
public import Mathlib.RepresentationTheory.Maschke

@[expose] public section

namespace DartLean

/-! # `RING_000188`: basic structure of Domanov's group `G = A ⋊ H`

* `R_188.H_apply`: every `h ∈ H` is `n ↦ n ^^^ h 0`; in particular `h` is an involution and is
  determined by `h 0`.
* `R_188.phi_toAdd_apply`: the coordinate formula `(φ_h n)(i, λ) = n(h i, λ)`.
* `R_188.locallyFinite`: **`G` is locally finite** — every finite subset lies in a finite
  subgroup `R_188.finSub prm T S` (indices `< 2^T`, labels in `S`, `H`-part `xorPerm m`, `m < 2^T`).
* `R_188.isUnitRegular_monoidAlgebra_of_locallyFinite`: `kG` is **unit-regular** for any
  locally finite `G` over a field of characteristic `0` (Maschke on each finite subgroup, then
  `isUnitRegular_of_isSemisimpleRing`).
* `R_188.isUnitRegular`: hence `R_188 prm` is unit-regular.
-/

namespace R_188

open R_188

universe u

/-! ## The group `H` -/

theorem H_apply (h : R_188.H) (i : ℕ) : (h : Equiv.Perm ℕ) i = i ^^^ (h : Equiv.Perm ℕ) 0 := by
  obtain ⟨m, hm⟩ := R_188.mem_H_iff.mp h.property
  rw [hm]; simp

theorem H_apply_apply (h : R_188.H) (i : ℕ) :
    (h : Equiv.Perm ℕ) ((h : Equiv.Perm ℕ) i) = i := by
  rw [H_apply h ((h : Equiv.Perm ℕ) i), H_apply h i, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem H_ext {h h' : R_188.H} (e : (h : Equiv.Perm ℕ) 0 = (h' : Equiv.Perm ℕ) 0) : h = h' := by
  apply Subtype.ext
  ext i
  rw [H_apply h i, H_apply h' i, e]

theorem H_inv_apply (h : R_188.H) (i : ℕ) : ((h⁻¹ : R_188.H) : Equiv.Perm ℕ) i =
    (h : Equiv.Perm ℕ) i := by
  have : ((h⁻¹ : R_188.H) : Equiv.Perm ℕ) ((h : Equiv.Perm ℕ) ((h : Equiv.Perm ℕ) i)) =
      (h : Equiv.Perm ℕ) i := by
    rw [← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  rwa [H_apply_apply] at this

theorem H_mul_apply (h h' : R_188.H) (i : ℕ) :
    ((h * h' : R_188.H) : Equiv.Perm ℕ) i = (h : Equiv.Perm ℕ) ((h' : Equiv.Perm ℕ) i) := rfl

/-- The element `xorPerm m` of `H`. -/
noncomputable def hx (m : ℕ) : R_188.H := ⟨R_188.xorPerm m, R_188.xorPerm_mem_H m⟩

@[simp] theorem hx_apply (m i : ℕ) : ((hx m : R_188.H) : Equiv.Perm ℕ) i = i ^^^ m := rfl

/-! ## Coordinates of `φ_h` -/

theorem phi_toAdd_apply (prm : R_188.Param.{u}) (h : R_188.H) (n : Multiplicative (R_188.A prm))
    (p : ℕ × R_188.Lam prm) :
    (R_188.phi prm h n).toAdd p = n.toAdd ((h : Equiv.Perm ℕ) p.1, p.2) := by
  change Finsupp.equivMapDomain (R_188.idxEquiv prm h) n.toAdd p = _
  rw [Finsupp.equivMapDomain_apply]
  congr 1
  obtain ⟨i, l⟩ := p
  simp only [R_188.idxEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq, and_true]
  have := H_inv_apply h i
  rw [Subgroup.coe_inv, Equiv.Perm.inv_def] at this
  exact this

theorem mem_support_phi (prm : R_188.Param.{u}) (h : R_188.H) (n : Multiplicative (R_188.A prm))
    (p : ℕ × R_188.Lam prm) :
    p ∈ (R_188.phi prm h n).toAdd.support ↔ ((h : Equiv.Perm ℕ) p.1, p.2) ∈ n.toAdd.support := by
  simp [Finsupp.mem_support_iff, phi_toAdd_apply]

/-! ## `G` is locally finite -/

/-- The finite subgroup of `G` of elements whose `A`-part is supported on indices `< 2^T` and
labels in `S`, and whose `H`-part is `xorPerm m` with `m < 2^T`. -/
def finSub (prm : R_188.Param.{u}) (T : ℕ) (S : Set (R_188.Lam prm)) :
    Subgroup (R_188.G prm) where
  carrier := {g | ((g.right : R_188.H) : Equiv.Perm ℕ) 0 < 2 ^ T ∧
    ∀ p ∈ g.left.toAdd.support, p.1 < 2 ^ T ∧ p.2 ∈ S}
  one_mem' := by
    refine ⟨by simp [SemidirectProduct.one_right], ?_⟩
    intro p hp
    simp [SemidirectProduct.one_left] at hp
  mul_mem' := by
    classical
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · rw [SemidirectProduct.mul_right, H_mul_apply, H_apply a.right]
      exact Nat.xor_lt_two_pow hb1 ha1
    · intro p hp
      rw [SemidirectProduct.mul_left, toAdd_mul] at hp
      rcases Finset.mem_union.mp (Finsupp.support_add hp) with hp | hp
      · exact ha2 p hp
      · rw [mem_support_phi] at hp
        obtain ⟨h1, h2⟩ := hb2 _ hp
        refine ⟨?_, h2⟩
        rw [← H_apply_apply a.right p.1, H_apply a.right ((a.right : Equiv.Perm ℕ) p.1)]
        exact Nat.xor_lt_two_pow h1 ha1
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · rw [SemidirectProduct.inv_right, H_inv_apply]; exact ha1
    · intro p hp
      rw [SemidirectProduct.inv_left, mem_support_phi, H_inv_apply, toAdd_inv,
        Finsupp.support_neg] at hp
      obtain ⟨h1, h2⟩ := ha2 _ hp
      refine ⟨?_, h2⟩
      rw [← H_apply_apply a.right p.1, H_apply a.right ((a.right : Equiv.Perm ℕ) p.1)]
      exact Nat.xor_lt_two_pow h1 ha1

theorem mem_finSub (prm : R_188.Param.{u}) (T : ℕ) (S : Set (R_188.Lam prm)) (g : R_188.G prm) :
    g ∈ finSub prm T S ↔ ((g.right : R_188.H) : Equiv.Perm ℕ) 0 < 2 ^ T ∧
      ∀ p ∈ g.left.toAdd.support, p.1 < 2 ^ T ∧ p.2 ∈ S := Iff.rfl

theorem finite_finSub (prm : R_188.Param.{u}) (T : ℕ) (S : Finset (R_188.Lam prm)) :
    Finite (finSub prm T (S : Set (R_188.Lam prm))) := by
  classical
  let P : Finset (ℕ × R_188.Lam prm) := Finset.range (2 ^ T) ×ˢ S
  let f : finSub prm T (S : Set (R_188.Lam prm)) → (P → ZMod 2) × Fin (2 ^ T) :=
    fun g => (fun q => (g : R_188.G prm).left.toAdd q, ⟨_, ((mem_finSub _ _ _ _).mp g.property).1⟩)
  refine Finite.of_injective f ?_
  rintro ⟨g, hg⟩ ⟨g', hg'⟩ e
  rw [mem_finSub] at hg hg'
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  apply Subtype.ext
  change g = g'
  have hr : g.right = g'.right := H_ext e2
  have hl : g.left = g'.left := by
    apply Multiplicative.toAdd.injective
    ext p
    by_cases hp : p ∈ P
    · exact congrFun e1 ⟨p, hp⟩
    · have h1 : p ∉ g.left.toAdd.support := fun h => hp (by
        obtain ⟨a, b⟩ := hg.2 p h
        simpa [P] using ⟨a, b⟩)
      have h2 : p ∉ g'.left.toAdd.support := fun h => hp (by
        obtain ⟨a, b⟩ := hg'.2 p h
        simpa [P] using ⟨a, b⟩)
      rw [Finsupp.notMem_support_iff] at h1 h2
      rw [h1, h2]
  exact SemidirectProduct.ext hl hr

/-- **`G` is locally finite.** -/
theorem locallyFinite (prm : R_188.Param.{u}) (s : Finset (R_188.G prm)) :
    ∃ F : Subgroup (R_188.G prm), Finite F ∧ (s : Set (R_188.G prm)) ⊆ F := by
  classical
  let P : Finset (ℕ × R_188.Lam prm) := s.biUnion fun g => g.left.toAdd.support
  let T : ℕ :=
    (P.image Prod.fst ∪ s.image fun g => ((g.right : R_188.H) : Equiv.Perm ℕ) 0).sup id
  have hT : ∀ n ∈ P.image Prod.fst ∪ s.image fun g => ((g.right : R_188.H) : Equiv.Perm ℕ) 0,
      n < 2 ^ T := fun n hn =>
    lt_of_lt_of_le n.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (Finset.le_sup (f := id) hn))
  refine ⟨finSub prm T (P.image Prod.snd : Set _), finite_finSub prm T _, ?_⟩
  intro g hg
  refine (mem_finSub _ _ _ _).mpr
    ⟨hT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)), fun p hp => ?_⟩
  have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨g, hg, hp⟩
  exact ⟨hT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpP)),
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpP)⟩

/-! ## Unit-regularity -/

/-- **A group algebra of a locally finite group over a field of characteristic zero is
unit-regular**: every element lives in `kF` for a finite subgroup `F`, which is semisimple by
Maschke, hence unit-regular. -/
theorem isUnitRegular_monoidAlgebra_of_locallyFinite {k G : Type*} [Field k] [CharZero k]
    [Group G] (hG : ∀ s : Finset G, ∃ F : Subgroup G, Finite F ∧ (s : Set G) ⊆ F) :
    IsUnitRegular (MonoidAlgebra k G) := by
  classical
  intro x
  obtain ⟨F, hF, hs⟩ := hG x.coeff.support
  have : NeZero (Nat.card F : k) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let ι : MonoidAlgebra k F →+* MonoidAlgebra k G := MonoidAlgebra.mapDomainRingHom k F.subtype
  let y : MonoidAlgebra k F := MonoidAlgebra.comapDomain Subtype.val Subtype.val_injective x
  have hy : ι y = x := by
    refine MonoidAlgebra.mapDomain_comapDomain ?_ _
    intro g hg
    exact ⟨⟨g, hs hg⟩, rfl⟩
  obtain ⟨u, hu⟩ := isUnitRegular_of_isSemisimpleRing (MonoidAlgebra k F) y
  refine ⟨Units.map ι.toMonoidHom u, ?_⟩
  rw [← hy]
  conv_lhs => rw [hu]
  simp [map_mul]

theorem isUnitRegular (prm : R_188.Param.{u}) : IsUnitRegular (R_188 prm) :=
  isUnitRegular_monoidAlgebra_of_locallyFinite (k := ℚ) (locallyFinite prm)

end R_188

end DartLean
