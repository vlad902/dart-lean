module

public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Rings.R_196.Socle
public import DartLean.Slop.Rings.R_196.WGDLoc
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # The socle of R_196 is simple on neither side

A finite-dimensional representation detects each nonzero class of W/Wp. A triangular
extension of this representation supplies a separator for the simple-socle reduction.
Three extra coordinates let us annihilate two error vectors while retaining one nonzero
coordinate.
-/

/-! ## Finite-dimensional detectors

On a finite-dimensional subspace V of a representation L, extend each of the two block
automorphisms wherever both its input and output lie in V². A finite set of intermediate
vectors suffices to preserve any fixed computation on L.
-/

namespace DartLean.R_196.FiniteDetector

open FreeField R196 _root_.Matrix
open scoped WGD

noncomputable section

variable {L : Type} [AddCommGroup L] [Module ℚ L]

private theorem extend {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    (ι : U →ₗ[ℚ] L) (hi : Function.Injective ι) (A : Module.End ℚ L)
    (hA : Function.Injective A) :
    ∃ B : U ≃ₗ[ℚ] U, ∀ x y, A (ι x) = ι y → B x = y := by
  let D := (LinearMap.range ι).comap (A.comp ι)
  let e := LinearEquiv.ofInjective ι hi
  let f : D →ₗ[ℚ] U := e.symm.toLinearMap.comp
    (((A.comp ι).comp D.subtype).codRestrict (LinearMap.range ι) fun x => x.property)
  have hf (x : D) : ι (f x) = A (ι x) := congrArg Subtype.val
    (e.apply_symm_apply ⟨A (ι x), x.property⟩)
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply hi
    apply hA
    rw [← hf, ← hf, h]
  obtain ⟨B, hB⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective f hinj)
  refine ⟨B, fun x y h => ?_⟩
  let z : D := ⟨x, y, h.symm⟩
  exact (hB z).symm.trans (hi ((hf z).trans h))

private abbrev Block (L : Type) [AddCommGroup L] [Module ℚ L] :=
  Matrix (Fin 2) (Fin 2) (Module.End ℚ L)

private abbrev blocks (L : Type) [AddCommGroup L] [Module ℚ L] :=
  endVecRingEquivMatrixEnd (Fin 2) ℚ L

private def Agrees (V : Submodule ℚ L) (A : Block L) (B : Block V) : Prop :=
  ∀ x y : Fin 2 → V, (blocks L).symm A (fun i => (x i : L)) = (fun i => (y i : L)) →
    (blocks V).symm B x = y

private theorem compress (V : Submodule ℚ L) [FiniteDimensional ℚ V]
    (A : Block L) (hA : IsUnit A) : ∃ B : Block V, IsUnit B ∧ Agrees V A B := by
  let ι : (Fin 2 → V) →ₗ[ℚ] (Fin 2 → L) := LinearMap.piMap fun _ => V.subtype
  have hi : Function.Injective ι := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  obtain ⟨B, hB⟩ := extend ι hi ((blocks L).symm A)
    ((Module.End.isUnit_iff _).mp (hA.map (blocks L).symm)).injective
  refine ⟨blocks V B.toLinearMap, IsUnit.map _ ((Module.End.isUnit_iff _).mpr B.bijective), ?_⟩
  unfold Agrees
  rw [RingEquiv.symm_apply_apply]
  exact hB

private theorem Agrees.inv {V : Submodule ℚ L} {A A' : Block L} {B B' : Block V}
    (h : Agrees V A B) (hA : A * A' = 1) (hB : B' * B = 1) : Agrees V A' B' := by
  intro x y hxy
  have he : (blocks V).symm B y = x := by
    apply h
    rw [← hxy, ← mul_apply_eq_comp, ← map_mul, hA, map_one, one_apply_eq_self]
  rw [← he, ← mul_apply_eq_comp, ← map_mul, hB, map_one, one_apply_eq_self]

private theorem Agrees.entry {V : Submodule ℚ L} {A : Block L} {B : Block V}
    (h : Agrees V A B) (i j : Fin 2) (x : V) (hx : ∀ k, A k j x ∈ V) :
    (B i j x : L) = A i j x := by
  let y : Fin 2 → V := fun k => ⟨_, hx k⟩
  have he := h (Pi.single j x) y (by
    funext k
    change (∑ l, A k l ((Pi.single j x : Fin 2 → V) l : L)) = A k j x
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · simp)
  have hk := congrFun he i
  change (∑ l, B i l ((Pi.single j x : Fin 2 → V) l)) = y i at hk
  rw [Finset.sum_eq_single j, Pi.single_eq_same] at hk
  · exact congrArg Subtype.val hk
  · intro l _ hl; simp [hl]
  · simp

private abbrev Mat := Matrix (Fin 2) (Fin 2) A8

variable (ρ : W →+* Module.End ℚ L)

private def Compatible (V : Submodule ℚ L) (σ : W →+* Module.End ℚ V) : Prop :=
  ∀ M : Mat, SigW 2 M → Agrees V (M.map (ρ.comp toW)) (M.map (σ.comp toW))

private theorem exists_compatible (V : Submodule ℚ L) [FiniteDimensional ℚ V] :
    ∃ σ, Compatible ρ V σ := by
  obtain ⟨B, hB, h⟩ := compress V (Xmat.map (ρ.comp toW))
    ((UnivLoc.isUnit_map_toLoc Units.sigW_X).map ρ.mapMatrix)
  obtain ⟨C, hC, h'⟩ := compress V (Xmat'.map (ρ.comp toW))
    ((UnivLoc.isUnit_map_toLoc Units.sigW_X').map ρ.mapMatrix)
  let g : Fin 8 → Module.End ℚ V :=
    ![B 0 0, B 0 1, B 1 0, B 1 1, C 0 0, C 0 1, C 1 0, C 1 1]
  let f : A8 →+* Module.End ℚ V := FreeAlgebra.lift ℚ g
  have hf : Xmat.map f = B := by
    change Xmat.map (FreeAlgebra.lift ℚ g) = B
    rw [Xmat_map_lift]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> rfl
  have hf' : Xmat'.map f = C := by
    change Xmat'.map (FreeAlgebra.lift ℚ g) = C
    rw [Xmat'_map_lift]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> rfl
  let σ := spec f (hf.symm ▸ hB) (hf'.symm ▸ hC)
  have he : σ.comp toW = f := UnivLoc.lift_comp_toLoc _ _
  refine ⟨σ, fun M hM => ?_⟩
  obtain ⟨h2, hM⟩ := hM
  rw [finCongr_refl, reindex_refl_refl] at hM
  rw [he]
  rcases hM with rfl | rfl
  · rw [hf]; exact h
  · rw [hf']; exact h'

private def Tracks (w : W) : Prop :=
  ∀ x : L, ∃ s : Set L, s.Finite ∧ ∀ (V : Submodule ℚ L) (σ : W →+* Module.End ℚ V),
    Compatible ρ V σ → s ⊆ V → ∀ y : V, (y : L) = x → (σ w y : L) = ρ w x

private theorem tracks_entry (M : Matrix (Fin 2) (Fin 2) W)
    (h : ∀ (V : Submodule ℚ L) (σ : W →+* Module.End ℚ V),
      Compatible ρ V σ → Agrees V (M.map ρ) (M.map σ))
    (i j : Fin 2) : Tracks ρ (M i j) := by
  intro x
  refine ⟨Set.range (fun k => ρ (M k j) x), Set.finite_range _, ?_⟩
  intro V σ hc hs y hy
  subst x
  exact (h V σ hc).entry i j y (fun k => hs ⟨k, rfl⟩)

private theorem tracks_gen (M : Mat) (hM : SigW 2 M) (i j : Fin 2) :
    Tracks ρ (toW (M i j)) :=
  tracks_entry ρ (M.map toW) (fun _ _ h => h M hM) i j

private theorem tracks_add {a b : W} (ha : Tracks ρ a) (hb : Tracks ρ b) :
    Tracks ρ (a + b) := by
  intro x
  obtain ⟨s, hs, h⟩ := ha x
  obtain ⟨t, ht, h'⟩ := hb x
  refine ⟨s ∪ t, hs.union ht, ?_⟩
  intro V σ hc hu y hy
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
    h V σ hc (Set.Subset.trans Set.subset_union_left hu) y hy,
    h' V σ hc (Set.Subset.trans Set.subset_union_right hu) y hy]

private theorem tracks_mul {a b : W} (ha : Tracks ρ a) (hb : Tracks ρ b) :
    Tracks ρ (a * b) := by
  intro x
  obtain ⟨s, hs, h⟩ := ha (ρ b x)
  obtain ⟨t, ht, h'⟩ := hb x
  refine ⟨s ∪ t, hs.union ht, ?_⟩
  intro V σ hc hu y hy
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact h V σ hc (Set.Subset.trans Set.subset_union_left hu) _
    (h' V σ hc (Set.Subset.trans Set.subset_union_right hu) y hy)

private theorem tracks (w : W) : Tracks ρ w := by
  induction w using UnivLoc.induction with
  | h_of r =>
    change Tracks ρ (toW r)
    induction r using FreeAlgebra.induction with
    | grade0 q =>
      intro x
      refine ⟨∅, Set.finite_empty, ?_⟩
      intro V σ _ _ y hy
      rw [← WGD.algebraMap_W, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap,
        Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul_of_tower, hy]
    | grade1 k =>
      fin_cases k
      · exact tracks_gen ρ Xmat Units.sigW_X 0 0
      · exact tracks_gen ρ Xmat Units.sigW_X 0 1
      · exact tracks_gen ρ Xmat Units.sigW_X 1 0
      · exact tracks_gen ρ Xmat Units.sigW_X 1 1
      · exact tracks_gen ρ Xmat' Units.sigW_X' 0 0
      · exact tracks_gen ρ Xmat' Units.sigW_X' 0 1
      · exact tracks_gen ρ Xmat' Units.sigW_X' 1 0
      · exact tracks_gen ρ Xmat' Units.sigW_X' 1 1
    | add a b ha hb => rw [map_add]; exact tracks_add ρ ha hb
    | mul a b ha hb => rw [map_mul]; exact tracks_mul ρ ha hb
  | h_inv n M hM i j =>
    have hn : n = 2 := hM.choose
    subst n
    exact tracks_entry ρ (UnivLoc.invMat SigW M hM)
      (fun _ σ h => (h M hM).inv (UnivLoc.map_invMat ρ hM).1
        (UnivLoc.map_invMat σ hM).2) i j
  | h_add a b ha hb => exact tracks_add ρ ha hb
  | h_mul a b ha hb => exact tracks_mul ρ ha hb

/-- A nonzero class of W/Wp can be detected by a vector in a finite-dimensional
rational representation of W annihilated by p. -/
private theorem exists_representation {a p : W} (ha : a ∉ Ideal.span {p}) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : FiniteDimensional ℚ V)
      (σ : W →+* Module.End ℚ V) (e : V), σ p e = 0 ∧ σ a e ≠ 0 := by
  let I : Ideal W := Ideal.span {p}
  let ρ : W →+* Module.End ℚ (W ⧸ I) := Module.toModuleEnd ℚ _
  let v : W ⧸ I := Submodule.Quotient.mk (1 : W)
  have he (w : W) : ρ w v = Submodule.Quotient.mk w := by
    change w • (Submodule.Quotient.mk (1 : W) : W ⧸ I) = _
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  obtain ⟨s, hs, h⟩ := tracks ρ p v
  obtain ⟨t, ht, h'⟩ := tracks ρ a v
  let V := Submodule.span ℚ (insert v (s ∪ t))
  have : FiniteDimensional ℚ V := Module.Finite.span_of_finite ℚ ((hs.union ht).insert v)
  obtain ⟨σ, hc⟩ := exists_compatible ρ V
  let e : V := ⟨v, Submodule.subset_span (Set.mem_insert _ _)⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, σ, e, ?_, ?_⟩
  · apply Subtype.ext
    rw [h V σ hc (fun _ hx => Submodule.subset_span (Set.mem_insert_of_mem _ (.inl hx))) e rfl,
      he]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.subset_span (Set.mem_singleton p))
  · intro hz
    have H := h' V σ hc (fun _ hx => Submodule.subset_span (Set.mem_insert_of_mem _ (.inr hx))) e rfl
    rw [hz, he] at H
    exact ha ((Submodule.Quotient.mk_eq_zero I).mp H.symm)

end

end DartLean.R_196.FiniteDetector

/-! ## Reduction to separation in W

A simple right socle gives a simple right A8-submodule of D/W preserved by left
multiplication by W. The separation property of principal left ideals rules this out.
-/

namespace DartLean.R_196

open FreeField R196 MulOpposite

universe u

variable (prm : R_196.Param.{u})

/-- Left multiplication by an element of `W` on the right `A8`-module `D/W`. -/
private noncomputable def leftMulW (z : W) : M prm →ₗ[A8ᵐᵒᵖ] M prm where
  __ := QuotientAddGroup.map (Wsub prm) (Wsub prm) (AddMonoidHom.mulLeft (prm.j z)) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨z * w, map_mul _ _ _⟩)
  map_smul' f m := by
    obtain ⟨d, rfl⟩ := mk_surjective m
    change mk (prm.j z * (d * φ prm f.unop)) = mk ((prm.j z * d) * φ prm f.unop)
    rw [mul_assoc]

@[simp] private theorem leftMulW_mk (z : W) (d : prm.D) :
    leftMulW prm z (mk d) = mk (prm.j z * d) := rfl

private theorem eq_add_of_mk_eq {x y : prm.D} (h : mk x = (mk y : M prm)) :
    ∃ w : W, x = y + prm.j w := by
  have hsub : (mk (x - y) : M prm) = 0 := by
    change (QuotientAddGroup.mk' (Wsub prm)) (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨w, hw⟩ := mk_eq_zero.mp hsub
  exact ⟨w, by rw [hw]; abel⟩

/-- Separation inside `W` suffices to rule out simple socle on the right. -/
private theorem not_right_simpleSocle_of_separation
    (sep : ∀ a q : W, (∀ w : W, a ≠ w * q) →
      ∃ z : W, (∀ w : W, z * a ≠ w * q) ∧
        ∀ v w : W, a ≠ z * v + w * q) :
    ¬ P_98.right (R_196 prm) := by
  intro h
  change IsSimpleModule (R_196 prm)ᵐᵒᵖ (Ring.socle (R_196 prm)ᵐᵒᵖ) at h
  let S := TauCeti.socle A8ᵐᵒᵖ (M prm)
  let d := socleDataOp prm
  have hs : Ring.socle (R_196 prm)ᵐᵒᵖ = d.toIdeal S := by
    ext x
    exact d.mem_socle_iff socle_A8_op_eq_bot x
  have hS : IsAtom S := by
    rw [isSimpleModule_iff_isAtom, hs] at h
    simpa only [d.ofIdeal_toIdeal] using
      d.isAtom_ofIdeal h (fun x hx => d.π_eq_zero_of_mem_toIdeal hx)
  have : IsSimpleModule A8ᵐᵒᵖ S := isSimpleModule_iff_isAtom.mpr hS
  obtain ⟨u₁, hu₁, hn₁⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.1
  let u0 : S := ⟨u₁, hu₁⟩
  have hu0 : u0 ≠ 0 := fun h0 => hn₁ (congrArg Subtype.val h0)
  obtain ⟨u, hu⟩ := mk_surjective (u0 : M prm)
  have hu' : (mk u : M prm) ≠ 0 := by
    rw [hu]
    exact fun h0 => hu0 (Subtype.ext h0)
  obtain ⟨f, hf, hfkill⟩ : ∃ f : A8ᵐᵒᵖ, f ≠ 0 ∧ f • u0 = 0 := by
    by_contra! hker
    let l := LinearMap.toSpanSingleton A8ᵐᵒᵖ S u0
    have hi : Function.Injective l := by
      rw [← LinearMap.ker_eq_bot]
      apply le_bot_iff.mp
      intro x hx
      rw [Submodule.mem_bot]
      by_contra hn
      exact hker x hn (by simpa [l] using hx)
    have hsurj := IsSimpleModule.toSpanSingleton_surjective A8ᵐᵒᵖ hu0
    have hreg : IsSimpleModule A8ᵐᵒᵖ A8ᵐᵒᵖ :=
      IsSimpleModule.congr (LinearEquiv.ofBijective l ⟨hi, hsurj⟩)
    have htop : IsSimpleModule A8ᵐᵒᵖ (⊤ : Submodule A8ᵐᵒᵖ A8ᵐᵒᵖ) :=
      IsSimpleModule.congr (Submodule.topEquiv (R := A8ᵐᵒᵖ) (M := A8ᵐᵒᵖ))
    have hle : (⊤ : Ideal A8ᵐᵒᵖ) ≤ Ring.socle A8ᵐᵒᵖ := TauCeti.le_socle htop
    rw [socle_A8_op_eq_bot] at hle
    exact top_ne_bot (le_antisymm hle bot_le)
  let q := toW f.unop
  have hq : prm.j q ≠ 0 := by
    change φ prm f.unop ≠ 0
    exact (map_ne_zero_iff _ (φ_injective (prm := prm))).mpr fun h0 =>
      hf (unop_injective (h0.trans unop_zero.symm))
  have hs0 : (mk (u * prm.j q) : M prm) = 0 := by
    have he := congrArg Subtype.val hfkill
    change f • (u0 : M prm) = 0 at he
    rw [← hu, op_smul_mk'] at he
    exact he
  obtain ⟨a, ha⟩ := mk_eq_zero.mp hs0
  have hap : ∀ w : W, a ≠ w * q := by
    intro w hw
    have huj : u = prm.j w := by
      apply mul_right_cancel₀ hq
      rw [← ha, hw, map_mul]
    exact hu' (mk_eq_zero.mpr ⟨w, huj.symm⟩)
  obtain ⟨z, hza, hzsum⟩ := sep a q hap
  let lz : S →ₗ[A8ᵐᵒᵖ] S := (leftMulW prm z).restrict fun x hx =>
    map_socle_le (leftMulW prm z) (Submodule.mem_map_of_mem hx)
  have hlz : lz ≠ 0 := by
    intro hz
    have hz0 : (mk (prm.j z * u) : M prm) = 0 := by
      change leftMulW prm z (mk u) = 0
      rw [hu]
      exact congrArg Subtype.val (LinearMap.congr_fun hz u0)
    obtain ⟨w, hw⟩ := mk_eq_zero.mp hz0
    apply hza w
    apply prm.injective
    simp only [map_mul]
    rw [hw, ha, mul_assoc]
  have hb := lz.bijective_of_ne_zero hlz
  obtain ⟨v0, hv0⟩ := hb.surjective u0
  have hkill : f • v0 = 0 := hb.injective (by rw [map_smul, hv0, hfkill, map_zero])
  obtain ⟨v, hv⟩ := mk_surjective (v0 : M prm)
  have hveq : (mk u : M prm) = mk (prm.j z * v) := by
    rw [hu, ← leftMulW_mk, hv]
    exact (congrArg Subtype.val hv0).symm
  obtain ⟨w, hw⟩ := eq_add_of_mk_eq prm hveq
  have hvq : (mk (v * prm.j q) : M prm) = 0 := by
    have he := congrArg Subtype.val hkill
    change f • (v0 : M prm) = 0 at he
    rw [← hv, op_smul_mk'] at he
    exact he
  obtain ⟨b, hb'⟩ := mk_eq_zero.mp hvq
  apply hzsum b w
  apply prm.injective
  simp only [map_add, map_mul]
  rw [hb', ha, hw, add_mul, mul_assoc]

/-- The same separation excludes simple socle on the left by the opposite parameter. -/
private theorem not_left_simpleSocle_of_separation
    (sep : ∀ a q : W, (∀ w : W, a ≠ w * q) →
      ∃ z : W, (∀ w : W, z * a ≠ w * q) ∧
        ∀ v w : W, a ≠ z * v + w * q) :
    ¬ P_98.left (R_196 prm) := by
  intro h
  apply not_right_simpleSocle_of_separation prm.op sep
  exact P_98.well_defined ((RingEquiv.opOp (R_196 prm)).trans (opEquiv prm).op) h

end DartLean.R_196

/-! ## Triangular separation and the two socle refutations -/

namespace DartLean

open FreeField R196 _root_.Matrix Polynomial
open scoped R_196.WGD

namespace R_196.Separation

noncomputable section

variable {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

private theorem intertwine_inv {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Module.End ℚ V))
    (C D : Matrix (Fin n) (Fin n) (Module.End ℚ U))
    (T : V →ₗ[ℚ] U) (h : ∀ i j x, T (A i j x) = C i j (T x))
    (hAB : A * B = 1) (hDC : D * C = 1) (i j : Fin n) (x : V) :
    T (B i j x) = D i j (T x) := by
  calc
    _ = ∑ k, (D * C) i k (T (B k j x)) := by
      rw [hDC, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk.symm]
      · simp
    _ = ∑ l, D i l (T ((A * B) l j x)) := by
      simp only [Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp, map_sum, h]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [hAB, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · simp

/-- Intertwining the eight generators suffices even after universal localization. -/
private theorem intertwine (ρ : W →+* Module.End ℚ V) (σ : W →+* Module.End ℚ U)
    (T : V →ₗ[ℚ] U) (h : ∀ i x, T (ρ (toW (gen i)) x) = σ (toW (gen i)) (T x))
    (w : W) (x : V) : T (ρ w x) = σ w (T x) := by
  have hbase (r : A8) (v : V) : T (ρ (toW r) v) = σ (toW r) (T v) := by
    induction r using FreeAlgebra.induction generalizing v with
    | grade0 q =>
      rw [← WGD.algebraMap_W, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap,
        Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
    | grade1 i => exact h i v
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]
  induction w using UnivLoc.induction generalizing x with
  | h_of r => exact hbase r x
  | h_inv n M hM i j =>
    exact intertwine_inv _ _ _ _ T (fun k l => hbase (M k l))
      (UnivLoc.map_invMat ρ hM).1 (UnivLoc.map_invMat σ hM).2 i j x
  | h_add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | h_mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

private abbrev E := Fin 3 → ℚ
private abbrev Block (L : Type) [AddCommGroup L] [Module ℚ L] :=
  Matrix (Fin 2) (Fin 2) (Module.End ℚ L)

/-- The upper right block makes every row (c, c(u)b) a left eigenvector at t. -/
private def tri (t : ℚ) (u : E) (b : V →ₗ[ℚ] ℚ) (A : Module.End ℚ V) :
    Module.End ℚ (E × V) where
  toFun x := (t • x.1 + (t * b x.2 - b (A x.2)) • u, A x.2)
  map_add' x y := by simp [mul_add, add_sub_add_comm, add_smul, smul_add, add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, Prod.smul_mk,
      smul_add, ← mul_smul, mul_sub, RingHom.id_apply]
    rw [mul_comm t c, mul_left_comm t]

private theorem tri_unit [FiniteDimensional ℚ V] (A : Block V) (hA : IsUnit A)
    (t : ℚ) (ht : t ≠ 0) (u v : E) (b : V →ₗ[ℚ] ℚ) :
    IsUnit (!![tri t u b (A 0 0), tri 0 0 b (A 0 1);
      tri 0 0 b (A 1 0), tri t v b (A 1 1)] : Block (E × V)) := by
  let B : Block (E × V) := !![tri t u b (A 0 0), tri 0 0 b (A 0 1);
      tri 0 0 b (A 1 0), tri t v b (A 1 1)]
  let F := (endVecRingEquivMatrixEnd (Fin 2) ℚ (E × V)).symm
  let G := (endVecRingEquivMatrixEnd (Fin 2) ℚ V).symm
  suffices hi : Function.Injective (F B) by
    have hu := IsUnit.map F.symm
      ((Module.End.isUnit_iff _).mpr ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)
    rw [F.symm_apply_apply] at hu
    exact hu
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (i : Fin 2) : B i 0 (x 0) + B i 1 (x 1) = 0 := by
    have e := congrFun hx i
    change ∑ j, B i j (x j) = 0 at e
    rwa [Fin.sum_univ_two] at e
  have hs : (fun i => (x i).2) = 0 := by
    apply ((Module.End.isUnit_iff _).mp (hA.map G)).injective
    rw [map_zero]
    funext i
    change ∑ j, A i j (x j).2 = 0
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact congrArg Prod.snd (h 0)
    · exact congrArg Prod.snd (h 1)
  have hz (i : Fin 2) : (x i).2 = 0 := congrFun hs i
  funext i
  refine Prod.ext ?_ (hz i)
  have he := congrArg Prod.fst (h i)
  fin_cases i <;> simpa [B, tri, hz, ht] using he

private def scalar (t : ℚ) : Fin 8 → ℚ := ![t, 0, 0, t, t, 0, 0, t]

private theorem character (t : ℚ) (ht : t ≠ 0) :
    ∃ χ : W →+* ℚ, ∀ i, χ (toW (gen i)) = scalar t i := by
  let f : A8 →+* ℚ := FreeAlgebra.lift ℚ (scalar t)
  have he : IsUnit (!![t, 0; 0, t] : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [ht]
  have h : IsUnit (Xmat.map f) := by
    change IsUnit (Xmat.map (FreeAlgebra.lift ℚ (scalar t)))
    rw [Xmat_map_lift]
    exact he
  have h' : IsUnit (Xmat'.map f) := by
    change IsUnit (Xmat'.map (FreeAlgebra.lift ℚ (scalar t)))
    rw [Xmat'_map_lift]
    exact he
  refine ⟨spec f h h', fun i => ?_⟩
  rw [spec_toW]
  simp [f, gen]

private def basis (j : Fin 3) : E := Pi.basisFun ℚ (Fin 3) j
private def row : Fin 8 → E := ![basis 0, 0, 0, basis 1, basis 2, 0, 0, 0]
private def idx : Fin 3 → Fin 8 := ![0, 3, 4]
private def letter (j : Fin 3) : W := toW (gen (idx j))

variable [FiniteDimensional ℚ V] (σ : W →+* Module.End ℚ V)

private theorem lift_tri (t : ℚ) (ht : t ≠ 0) (b : V →ₗ[ℚ] ℚ) :
    ∃ ρ : W →+* Module.End ℚ (E × V), ∀ i,
      ρ (toW (gen i)) = tri (scalar t i) (row i) b (σ (toW (gen i))) := by
  let g := fun i => tri (scalar t i) (row i) b (σ (toW (gen i)))
  let f : A8 →+* Module.End ℚ (E × V) := FreeAlgebra.lift ℚ g
  have h : IsUnit (Xmat.map f) := by
    change IsUnit (Xmat.map (FreeAlgebra.lift ℚ g))
    rw [Xmat_map_lift]
    exact tri_unit (Xmat.map (σ.comp toW))
      ((UnivLoc.isUnit_map_toLoc Units.sigW_X).map σ.mapMatrix) t ht (basis 0) (basis 1) b
  have h' : IsUnit (Xmat'.map f) := by
    change IsUnit (Xmat'.map (FreeAlgebra.lift ℚ g))
    rw [Xmat'_map_lift]
    exact tri_unit (Xmat'.map (σ.comp toW))
      ((UnivLoc.isUnit_map_toLoc Units.sigW_X').map σ.mapMatrix) t ht (basis 2) 0 b
  refine ⟨spec f h h', fun i => ?_⟩
  rw [spec_toW]
  simp [f, g, gen]

private theorem choose_scalar :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ j, (σ (letter j)).charpoly.eval t ≠ 0 := by
  let s := fun j => {t : ℚ | t ∈ (σ (letter j)).charpoly.roots}
  have hs : (⋃ j, s j).Finite := Set.finite_iUnion fun j => Multiset.finite_toSet _
  obtain ⟨t, ht⟩ := (hs.insert 0).exists_notMem
  refine ⟨t, fun h => ht (.inl h), fun j h => ht (.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩))⟩
  exact (mem_roots (σ (letter j)).charpoly_monic.ne_zero).mpr h

private theorem choose_row (u v : E) :
    ∃ (c : E →ₗ[ℚ] ℚ) (j : Fin 3), c u = 0 ∧ c v = 0 ∧ c (basis j) ≠ 0 := by
  have h : Submodule.span ℚ ({u, v} : Set E) < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank (by simp)
    rw [Module.finrank_pi, Fintype.card_fin]
    exact lt_of_le_of_lt (Set.ncard_insert_le u {v}) (by simp)
  obtain ⟨c, hc, hk⟩ := Submodule.exists_le_ker_of_lt_top _ h
  obtain ⟨j, hj⟩ : ∃ j, c (basis j) ≠ 0 := by
    by_contra! hzero
    exact hc ((Pi.basisFun ℚ (Fin 3)).ext fun j => hzero j)
  exact ⟨c, j, hk (Submodule.subset_span (by simp : u ∈ ({u, v} : Set E))),
    hk (Submodule.subset_span (by simp : v ∈ ({u, v} : Set E))), hj⟩

private theorem eval_map (ρ : W →+* Module.End ℚ U) (x : W) (m : ℚ[X]) :
    ρ (aeval x m) = aeval (ρ x) m := by
  let f : W →ₐ[ℚ] Module.End ℚ U := { ρ with commutes' := ρ.map_rat_algebraMap }
  exact (aeval_algHom_apply f x m).symm

private theorem eval_row (A : Module.End ℚ U) (r : U →ₗ[ℚ] ℚ) (t : ℚ)
    (h : ∀ x, r (A x) = t * r x) (m : ℚ[X]) (x : U) :
    r (aeval A m x) = m.eval t * r x := by
  induction m using Polynomial.induction_on generalizing x with
  | C a => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, ih, h]
    simp only [eval_mul, eval_X, mul_assoc]

private theorem separate (a p : W) (e : V) (hp : σ p e = 0) (ha : σ a e ≠ 0) :
    ∃ z : W, (∀ w : W, z * a ≠ w * p) ∧ ∀ v w : W, a ≠ z * v + w * p := by
  obtain ⟨b, hb⟩ := Module.Projective.exists_dual_eq_one ℚ ha
  obtain ⟨t, ht, hroot⟩ := choose_scalar σ
  obtain ⟨ρ, hρ⟩ := lift_tri σ t ht b
  obtain ⟨χ, hχ⟩ := character t ht
  have hs (w : W) (x : E × V) : (ρ w x).2 = σ w x.2 :=
    intertwine ρ σ (LinearMap.snd ℚ E V) (fun i y => by rw [hρ]; rfl) w x
  have hi (w : W) (u : E) : ρ w (u, 0) = χ w • (u, (0 : V)) := by
    let T := LinearMap.toSpanSingleton ℚ (E × V) (u, (0 : V))
    let α := (algebraMap ℚ (Module.End ℚ ℚ)).comp χ
    have H := intertwine α ρ T (fun i y => by
      rw [show α _ y = χ (toW (gen i)) * y from rfl]
      simp [T, hχ, hρ, tri, mul_smul]) w 1
    rw [show α w 1 = χ w * 1 from rfl] at H
    simpa [T] using H.symm
  -- The row c kills both errors. Since W acts by scalars on E, it also kills Wpy.
  let y : E × V := (0, e)
  obtain ⟨c, j, hc, hc', hj⟩ := choose_row (ρ p y).1 (ρ a y).1
  let r : (E × V) →ₗ[ℚ] ℚ := c.comp (LinearMap.fst ℚ E V) +
    c (basis j) • b.comp (LinearMap.snd ℚ E V)
  have heig (x : E × V) : r (ρ (letter j) x) = t * r x := by
    have h₁ : scalar t (idx j) = t := by fin_cases j <;> rfl
    have h₂ : row (idx j) = basis j := by fin_cases j <;> rfl
    rw [letter, hρ, h₁, h₂]
    simp [r, tri]
    ring
  -- Cayley–Hamilton kills z on V, while its eigenvalue on the lifted row is nonzero.
  let m := (σ (letter j)).charpoly
  let z := aeval (letter j) m
  refine ⟨z, ?_, ?_⟩
  · intro w hw
    have hpy : ρ p y = ((ρ p y).1, 0) := Prod.ext rfl ((hs p y).trans hp)
    have hzero : r (ρ (w * p) y) = 0 := by
      rw [map_mul, mul_apply_eq_comp, hpy, hi, map_smul]
      simp [r, hc]
    rw [← hw, map_mul, mul_apply_eq_comp, show ρ z = aeval (ρ (letter j)) m from
      eval_map ρ _ _, eval_row _ _ _ heig] at hzero
    have hra : r (ρ a y) = c (basis j) := by
      simp [r, hc', hs, show y.2 = e from rfl, hb]
    rw [hra] at hzero
    exact mul_ne_zero (hroot j) hj hzero
  · intro v w h
    have hz : σ z = 0 := (eval_map σ _ _).trans (σ (letter j)).aeval_self_charpoly
    apply ha
    rw [h, map_add, map_mul, map_mul, hz, zero_mul, zero_add, mul_apply_eq_comp, hp, map_zero]

/-- Separate a nonzero class of W/Wp from the image of a left multiplier z
that acts nontrivially on that class. -/
private theorem separation (a p : W) (h : ∀ w : W, a ≠ w * p) :
    ∃ z : W, (∀ w : W, z * a ≠ w * p) ∧ ∀ v w : W, a ≠ z * v + w * p := by
  have ha : a ∉ Ideal.span {p} := fun ha => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp ha
    exact h w hw.symm
  obtain ⟨V, _, _, _, σ, e, hp, he⟩ := FiniteDetector.exists_representation ha
  exact separate σ a p e hp he

end

end R_196.Separation

universe u

/-- The right socle of every member of R_196 fails to be simple. -/
@[dart_ring_property]
theorem not_P_98_right_R_196 (prm : R_196.Param.{u}) : ¬ P_98.right (R_196 prm) :=
  R_196.not_right_simpleSocle_of_separation prm R_196.Separation.separation

/-- The left socle of every member of R_196 fails to be simple. -/
@[dart_ring_property]
theorem not_P_98_left_R_196 (prm : R_196.Param.{u}) : ¬ P_98.left (R_196 prm) :=
  R_196.not_left_simpleSocle_of_separation prm R_196.Separation.separation

end DartLean
