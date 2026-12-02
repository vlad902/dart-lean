module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-! # Cancellation of a finite semisimple summand -/

namespace DartLean

universe u

variable {A : Type u} [Ring A]
variable {S : Type u} {M N : Type u}
variable [AddCommGroup S] [Module A S] [AddCommGroup M] [Module A M]
variable [AddCommGroup N] [Module A N]

private theorem cancel_preserved_left (e : (S × M) ≃ₗ[A] (S × N))
    (he : ∀ s : S, (e (s, 0)).2 = 0)
    (hs : ∀ s : S, ∃ t : S, e (t, 0) = (s, 0)) :
    Nonempty (M ≃ₗ[A] N) := by
  let f := (LinearMap.snd A S N).comp
    (e.toLinearMap.comp (LinearMap.inr A S M))
  let g := (LinearMap.snd A S M).comp
    (e.symm.toLinearMap.comp (LinearMap.inr A S N))
  have hg (s : S) : (e.symm (s, 0)).2 = 0 := by
    obtain ⟨t, ht⟩ := hs s
    rw [← ht, e.symm_apply_apply]
  have proj_forward (s : S) (m : M) : (e (s, m)).2 = f m := by
    rw [show (s, m) = (s, 0) + (0, m) by simp, map_add]
    change (e (s, 0)).2 + (e (0, m)).2 = (e (0, m)).2
    rw [he, zero_add]
  have proj_backward (s : S) (n : N) : (e.symm (s, n)).2 = g n := by
    rw [show (s, n) = (s, 0) + (0, n) by simp, map_add]
    change (e.symm (s, 0)).2 + (e.symm (0, n)).2 = (e.symm (0, n)).2
    rw [hg, zero_add]
  refine ⟨{ f with invFun := g, left_inv := ?_, right_inv := ?_ }⟩
  · intro m
    change g (e (0, m)).2 = m
    rw [← proj_backward (e (0, m)).1, Prod.eta, e.symm_apply_apply]
  · intro n
    change f (e.symm (0, n)).2 = n
    rw [← proj_forward (e.symm (0, n)).1, Prod.eta, e.apply_symm_apply]

/-- A simple module can be cancelled from a direct sum. -/
theorem cancel_simple [IsSimpleModule A S] (e : (S × M) ≃ₗ[A] (S × N)) :
    Nonempty (M ≃ₗ[A] N) := by
  let a := (LinearMap.fst A S N).comp (e.toLinearMap.comp (LinearMap.inl A S M))
  let j := (LinearMap.snd A S N).comp (e.toLinearMap.comp (LinearMap.inl A S M))
  by_cases ha : a = 0
  · let r := (LinearMap.fst A S M).comp (e.symm.toLinearMap.comp (LinearMap.inr A S N))
    have hj (s : S) : e (s, 0) = (0, j s) := by
      refine Prod.ext ?_ rfl
      change a s = 0
      rw [ha, LinearMap.zero_apply]
    have hr (s : S) : r (j s) = s := by
      change (e.symm (0, j s)).1 = s
      rw [← hj, e.symm_apply_apply]
    let K := LinearMap.ker r
    let u : N →ₗ[A] K := (LinearMap.id - j.comp r).codRestrict K fun x => by
      change r (x - j (r x)) = 0
      rw [map_sub, hr, sub_self]
    let E : (S × N) ≃ₗ[A] (S × (S × K)) := {
      toFun := fun x => (r x.2, (x.1, u x.2))
      invFun := fun x => (x.2.1, j x.1 + x.2.2.val)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp
      left_inv := fun x => by
        ext
        · rfl
        · change j (r x.2) + (x.2 - j (r x.2)) = x.2
          abel
      right_inv := fun x => by
        have hx := LinearMap.mem_ker.mp x.2.2.property
        have hx' : r (j x.1 + x.2.2.val) = x.1 := by rw [map_add, hr, hx, add_zero]
        refine Prod.ext hx' (Prod.ext rfl (Subtype.ext ?_))
        change j x.1 + x.2.2.val - j (r (j x.1 + x.2.2.val)) = x.2.2.val
        rw [hx']; abel }
    have hEs (s : S) : (e.trans E) (s, 0) = (s, 0) := by
      change E (e (s, 0)) = (s, 0)
      rw [hj]
      refine Prod.ext (hr s) (Prod.ext rfl (Subtype.ext ?_))
      change j s - j (r (j s)) = 0
      rw [hr, sub_self]
    obtain ⟨F⟩ := cancel_preserved_left (e.trans E) (fun s => by rw [hEs])
      (fun s => ⟨s, hEs s⟩)
    let eN : (S × K) ≃ₗ[A] N := {
      toFun := fun x => j x.1 + x.2.val
      invFun := fun x => (r x, u x)
      map_add' := fun x y => by simp; abel
      map_smul' := fun a x => by simp [smul_add]
      left_inv := fun x => by
        have hx := LinearMap.mem_ker.mp x.2.property
        have hx' : r (j x.1 + x.2.val) = x.1 := by rw [map_add, hr, hx, add_zero]
        refine Prod.ext hx' (Subtype.ext ?_)
        change j x.1 + x.2.val - j (r (j x.1 + x.2.val)) = x.2.val
        rw [hx']; abel
      right_inv := fun x => by change j (r x) + (x - j (r x)) = x; abel }
    exact ⟨F.trans eN⟩
  · let a' := LinearEquiv.ofBijective a (LinearMap.bijective_of_ne_zero ha)
    let b := j.comp a'.symm.toLinearMap
    let E : (S × N) ≃ₗ[A] (S × N) := {
      toFun := fun x => (x.1, x.2 - b x.1)
      invFun := fun x => (x.1, x.2 + b x.1)
      map_add' := fun x y => by simp; abel
      map_smul' := fun a x => by simp [smul_sub]
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
    have hEs (s : S) : (e.trans E) (s, 0) = (a' s, 0) := by
      refine Prod.ext rfl ?_
      change j s - j (a'.symm (a' s)) = 0
      rw [a'.symm_apply_apply, sub_self]
    exact cancel_preserved_left (e.trans E) (fun s => by rw [hEs])
      (fun s => ⟨a'.symm s, by rw [hEs, a'.apply_symm_apply]⟩)

/-- Split the zero coordinate from a family indexed by a successor finite type. -/
def finSuccLinearEquiv {n : ℕ} (X : Fin (n + 1) → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)] :
    (∀ i, X i) ≃ₗ[A] (X 0 × (∀ i : Fin n, X i.succ)) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cases x.1 x.2
  left_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cancel_fin_product (n : ℕ) {X : Fin n → Type u}
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)] [∀ i, IsSimpleModule A (X i)]
    (e : ((∀ i, X i) × M) ≃ₗ[A] ((∀ i, X i) × N)) : Nonempty (M ≃ₗ[A] N) := by
  induction n with
  | zero =>
    let fM : ((∀ i, X i) × M) ≃ₗ[A] M := {
      toFun := Prod.snd
      invFun := fun m => (0, m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
    let fN : ((∀ i, X i) × N) ≃ₗ[A] N := {
      toFun := Prod.snd
      invFun := fun m => (0, m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
    exact ⟨fM.symm.trans (e.trans fN)⟩
  | succ n ih =>
    let fM := ((finSuccLinearEquiv (A := A) X).prodCongr (LinearEquiv.refl A M)).trans
      (LinearEquiv.prodAssoc A (X 0) (∀ i : Fin n, X i.succ) M)
    let fN := ((finSuccLinearEquiv (A := A) X).prodCongr (LinearEquiv.refl A N)).trans
      (LinearEquiv.prodAssoc A (X 0) (∀ i : Fin n, X i.succ) N)
    obtain ⟨g⟩ := cancel_simple (fM.symm.trans (e.trans fN))
    exact ih g

/-- Finite semisimple modules can be cancelled from a direct sum. -/
theorem cancel_finite_semisimple [IsSemisimpleModule A S] [Module.Finite A S]
    (e : (S × M) ≃ₗ[A] (S × N)) : Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨n, X, F, hX⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A S
  have (i : Fin n) : IsSimpleModule A (X i) := hX i
  let G := F.trans DFinsupp.linearEquivFunOnFintype
  let fM := G.prodCongr (LinearEquiv.refl A M)
  let fN := G.prodCongr (LinearEquiv.refl A N)
  exact cancel_fin_product n (fM.symm.trans (e.trans fN))

end DartLean
