module

public import DartLean.Slop.FreeField.Full
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace DartLean.FreeField

universe u v

/-! # The universal field of fractions — interface (Cohn's B1)

This file states, as a `Prop`-valued structure (never an axiom), the one input the free-field
half of `R_118.Param.nonempty` needs:

> **B1** (Cohn, *Skew Fields* 1995, Cor. 4.5.9 p. 182; *FIR* 2006 Thm 7.5.13).  A semifir `R` has
> a universal field of fractions, namely the universal localization `R_Φ` of `R` at the set `Φ` of
> all full matrices, and `R_Φ` is a division ring.

`IsUniversalFieldOfFractions K ι` says exactly that `ι : R →+* K` is the universal `Φ`-inverting
homomorphism (existence *and* uniqueness of factorizations), with `K` a division ring.  Everything
else needed by the `R_118` witness construction is **derived** here:

* **B4** (epic) — `IsUniversalFieldOfFractions.subfield_eq_top`: a division subring of `K`
  containing `ι(R)` is all of `K`.  Derived from uniqueness plus the linear-algebra fact that a
  matrix over a division subring `L ⊆ K` invertible over `K` is invertible over `L`.
* **B2** (the direction used: honest maps extend) — `exists_extend_of_isHonest`.
* **B3** (retracts are honest) — `DartLean.FreeField.isHonest_of_leftInverse` in `Full.lean`.

B1 itself is **proved** in `UniversalField.lean`: `hasUniversalFieldOfFractions_of_P_15` (every
semifir) and `hasUniversalFieldOfFractions_freeAlgebra` (`FreeAlgebra k X`), via the universal
localization `FullLoc R` at the full matrices.  This file remains the interface those results and
`R_118.Param.nonempty_of_hasUniversalFieldOfFractions` are stated against.
-/

/-- **B1's conclusion**: `ι : R →+* K` is the universal localization of `R` at the full
matrices, and `K` is a division ring.

* `fullInverting` — `ι` inverts every full matrix;
* `exists_lift` — every full-inverting homomorphism into a ring (in `K`'s universe) factors through
  `ι`;
* `ext` — that factorization is unique (`ι` is an epimorphism of rings). -/
structure IsUniversalFieldOfFractions {R : Type u} [Ring R] (K : Type v) [DivisionRing K]
    (ι : R →+* K) : Prop where
  fullInverting : IsFullInverting ι
  exists_lift : ∀ (S : Type v) [Ring S] (f : R →+* S), IsFullInverting f →
    ∃ g : K →+* S, g.comp ι = f
  ext : ∀ (S : Type v) [Ring S] (g₁ g₂ : K →+* S), g₁.comp ι = g₂.comp ι → g₁ = g₂

/-- `R` has a universal field of fractions (in its own universe).  This is the statement
`R_118.Param.nonempty_of_hasUniversalFieldOfFractions` consumes for
`R = FreeAlgebra k (ℕ × ℕ)`; it is proved by `hasUniversalFieldOfFractions_freeAlgebra` /
`hasUniversalFieldOfFractions_of_P_15` in `UniversalField.lean`. -/
def HasUniversalFieldOfFractions (R : Type u) [Ring R] : Prop :=
  ∃ (K : Type u) (_ : DivisionRing K) (ι : R →+* K), IsUniversalFieldOfFractions K ι

namespace IsUniversalFieldOfFractions

open Matrix

variable {R : Type u} [Ring R] {K : Type v} [DivisionRing K] {ι : R →+* K}

/-- `ι` is injective: a nonzero `r` is a full `1 × 1` matrix, hence becomes invertible. -/
theorem injective (h : IsUniversalFieldOfFractions K ι) : Function.Injective ι := by
  refine (injective_iff_map_eq_zero ι).2 fun r hr => ?_
  by_contra hne
  have hu := h.fullInverting 1 _ ((isFull_one_iff r).2 hne)
  have h0 : (Matrix.of fun (_ _ : Fin 1) => r).map ι = 0 := by
    ext i j; simp [hr]
  rw [h0] at hu
  exact not_isUnit_zero hu

/-- A square matrix over a division subring `L` of a division ring `K` that is invertible over `K`
is invertible over `L`. -/
theorem _root_.DartLean.FreeField.isUnit_of_isUnit_map_subfield {K : Type v} [DivisionRing K]
    (L : Subfield K) {n : ℕ} (A : Matrix (Fin n) (Fin n) L)
    (hA : IsUnit (A.map (L.subtype : L →+* K))) : IsUnit A := by
  obtain ⟨B, hB⟩ := hA.exists_right_inv
  set A' := A.map (L.subtype : L →+* K)
  -- the left-`L`-linear map `v ↦ v ᵥ* A`
  let φ : (Fin n → L) →ₗ[L] (Fin n → L) :=
    { toFun := fun v => v ᵥ* A
      map_add' := fun v w => Matrix.add_vecMul A v w
      map_smul' := fun c v => by
        ext j
        simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
  have hmap : ∀ v : Fin n → L, (fun i => (v i : K)) ᵥ* A' = fun j => ((v ᵥ* A) j : K) := by
    intro v; ext j
    simp [A', Matrix.vecMul, dotProduct]
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun v hv => ?_
    have hv' : (fun i => (v i : K)) ᵥ* A' = 0 := by
      rw [hmap]; ext j
      have := congrFun hv j
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      simp [this]
    have : (fun i => (v i : K)) = 0 := by
      calc (fun i => (v i : K)) = (fun i => (v i : K)) ᵥ* (A' * B) := by rw [hB, Matrix.vecMul_one]
        _ = 0 := by rw [← Matrix.vecMul_vecMul, hv', Matrix.zero_vecMul]
    ext i
    simpa using congrFun this i
  have hsurj : Function.Surjective φ := LinearMap.injective_iff_surjective.1 hinj
  choose w hw using hsurj
  let W : Matrix (Fin n) (Fin n) L := Matrix.of fun i => w (Pi.single i 1)
  have hWA : W * A = 1 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (hw (Pi.single i 1)) j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [Matrix.mul_apply]
    rw [Matrix.vecMul, dotProduct] at this
    simpa [W, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  exact ⟨⟨A, W, mul_eq_one_comm.1 hWA, hWA⟩, rfl⟩

/-- **B4 — `K` is epic**: the only division subring of `K` containing `ι(R)` is `K` itself. -/
theorem subfield_eq_top (h : IsUniversalFieldOfFractions K ι) {L : Subfield K}
    (hL : ∀ r, ι r ∈ L) : L = ⊤ := by
  let ι' : R →+* L := ι.codRestrict L hL
  have hι' : IsFullInverting ι' := by
    intro n A hA
    apply isUnit_of_isUnit_map_subfield L
    rw [Matrix.map_map]
    exact h.fullInverting n A hA
  obtain ⟨g, hg⟩ := h.exists_lift L ι' hι'
  have hext := h.ext K (L.subtype.comp g) (RingHom.id K) (by
    ext r
    simp [← RingHom.comp_apply, hg, ι'])
  rw [eq_top_iff]
  intro a _
  have := congrArg (fun φ : K →+* K => φ a) hext
  simp only [RingHom.comp_apply, RingHom.id_apply] at this
  rw [← this]
  exact (g a).property

/-- Membership form of `subfield_eq_top`. -/
theorem mem_of_forall (h : IsUniversalFieldOfFractions K ι) {L : Subfield K}
    (hL : ∀ r, ι r ∈ L) (a : K) : a ∈ L := by
  rw [h.subfield_eq_top hL]; exact Subfield.mem_top a

/-- **B2 (the direction needed)**: an honest endomorphism of `R` extends to an endomorphism of
`K`. -/
theorem exists_extend_of_isHonest (h : IsUniversalFieldOfFractions K ι) {f : R →+* R}
    (hf : IsHonest f) : ∃ g : K →+* K, ∀ r, g (ι r) = ι (f r) := by
  obtain ⟨g, hg⟩ := h.exists_lift K (ι.comp f) (h.fullInverting.comp_of_isHonest hf)
  exact ⟨g, fun r => by simpa using congrArg (fun φ : R →+* K => φ r) hg⟩

/-- Central elements of `R` stay central in `K` (the centralizer is a division subring containing
`ι(R)`).  Used to make `K` an algebra over the scalars of `R`. -/
theorem commute_of_forall_commute (h : IsUniversalFieldOfFractions K ι) {r : R}
    (hr : ∀ s, Commute r s) (a : K) : Commute (ι r) a := by
  let L : Subfield K :=
    { Subring.centralizer {ι r} with
      inv_mem' := fun x hx => by
        have hx' : x ∈ Subring.centralizer {ι r} := hx
        change x⁻¹ ∈ Subring.centralizer {ι r}
        rw [Subring.mem_centralizer_iff] at hx' ⊢
        intro c hc
        exact (Commute.inv_right₀ (hx' c hc)).eq }
  have hmem : ∀ s, ι s ∈ L := by
    intro s
    change ι s ∈ Subring.centralizer {ι r}
    rw [Subring.mem_centralizer_iff]
    rintro c rfl
    rw [← map_mul, ← map_mul, (hr s).eq]
  have ha := h.mem_of_forall hmem a
  have ha' : a ∈ Subring.centralizer {ι r} := ha
  rw [Subring.mem_centralizer_iff] at ha'
  exact ha' _ rfl

end IsUniversalFieldOfFractions

/-- Over a division ring, a square matrix does not factor through fewer columns than its size:
if `A.map f` is invertible over a division ring then `A` is full. -/
theorem isFull_of_isUnit_map {R L : Type*} [Ring R] [DivisionRing L] (f : R →+* L) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (h : IsUnit (A.map f)) : IsFull A := by
  intro r hr P Q hPQ
  obtain ⟨B, hB⟩ := h.exists_right_inv
  have h1 : P.map f * (Q.map f * B) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, hPQ, hB]
  let ψ : (Fin n → L) →ₗ[L] (Fin r → L) :=
    { toFun := fun v => Matrix.vecMul v (P.map f)
      map_add' := fun v w => Matrix.add_vecMul _ v w
      map_smul' := fun c v => by
        ext j
        simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective ψ := by
    intro v w hvw
    have hvw' : Matrix.vecMul v (P.map f) = Matrix.vecMul w (P.map f) := hvw
    have : Matrix.vecMul v (P.map f * (Q.map f * B)) =
        Matrix.vecMul w (P.map f * (Q.map f * B)) := by
      simp only [← Matrix.vecMul_vecMul, hvw']
    simpa [h1] using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at this
  omega

/-- Transport of a universal field of fractions along a ring isomorphism of the field. -/
theorem isUniversalFieldOfFractions_trans {R : Type*} [Ring R] {L L' : Type v} [DivisionRing L]
    [DivisionRing L'] {c : R →+* L} (hc : IsUniversalFieldOfFractions L c) (e : L ≃+* L') :
    IsUniversalFieldOfFractions L' ((e : L →+* L').comp c) where
  fullInverting n A hA := by
    have := (hc.fullInverting n A hA).map (e : L →+* L').mapMatrix
    rwa [RingHom.mapMatrix_apply, Matrix.map_map] at this
  exists_lift S _ f hf := by
    obtain ⟨g, hg⟩ := hc.exists_lift S f hf
    exact ⟨g.comp (e.symm : L' →+* L), by rw [← hg]; ext r; simp⟩
  ext S _ g₁ g₂ h := by
    have h' := hc.ext S (g₁.comp (e : L →+* L')) (g₂.comp (e : L →+* L')) (by
      simpa only [RingHom.comp_assoc] using h)
    ext a
    simpa using congrArg (fun g : L →+* S => g (e.symm a)) h'

end DartLean.FreeField
