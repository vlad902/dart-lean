module

public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.RingProperties.P_18.Def
public import TauCeti.Algebra.Algebra.Frobenius.Basic

@[expose] public section

namespace DartLean

universe u v w

/-! # A Frobenius algebra is a Frobenius *ring*: `soc(_A A) ≅ A ⧸ J(A)`

`DartLean/Slop/QuasiFrobenius/FrobeniusAlgebra.lean` proves that a finite-dimensional `k`-algebra `A` carrying a
nondegenerate form `λ` is quasi-Frobenius (`P_19`).  DART's `PROP_000018` asks for one more
conjunct: an isomorphism of left `A`-modules `soc(A) ≅ A ⧸ J(A)`.  This file supplies it *in
general*, so every Frobenius algebra in the database — in particular **every group algebra of a
finite group over a field** — gets `P_18` for free (`P_18_of_form`, `P_18_monoidAlgebra`).

## The argument

Write `J = J(A)`, `S = A ⧸ J`, and `φ : A ≃ₗ[A] A*` for the left-module isomorphism
`a ↦ λ (· * a)` (injective by nondegeneracy, surjective by counting dimensions —
`FrobeniusAlgebra.surjective_toDual`).

The one real input is that **`S` is again a Frobenius algebra**
(`exists_nondegenerate_of_isSemisimpleRing`): a finite-dimensional *semisimple* algebra admits a
nondegenerate functional `μ`.  Given `μ`, put `f = μ ∘ π : A → k` (`π : A ↠ S`) and let `c ∈ A`
be the unique element with `λ (b * c) = μ (π b)` for all `b`.  Then `ψ : x ↦ x * c` has

* **kernel `J`**: `x * c = 0` iff `λ (b * (x * c)) = 0` for all `b`, i.e. `μ (π b * π x) = 0` for
  all `b`; since `π` is onto, this says `μ (S * π x) = 0`, i.e. `π x = 0` by nondegeneracy of `μ`;
* **range `soc(A)`**: `soc(A) = r(J)` (`socle_eq_rightAnnihilatorIdeal_jacobson`).  Each `x * c`
  is killed by `J` on the left because `j * x ∈ J = ker ψ`.  Conversely if `J * y = 0` then
  `λ (· * y)` kills `J`, hence factors as `ḡ ∘ π`; nondegeneracy of `μ` on `S` (via
  `surjective_toDual` *for `S`*) writes `ḡ = μ (· * s)`, and lifting `s` to `x` gives
  `λ (b * (x * c)) = λ (b * y)` for all `b`, so `y = x * c`.

The first isomorphism theorem then reads `A ⧸ J ≅ soc(A)`.

## Semisimple ⟹ Frobenius

`exists_nondegenerate_of_isSemisimpleRing` is the only place structure theory enters: by
Artin–Wedderburn (`IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite`) `S` is a finite
product of matrix algebras `Mₙ(D)` over division `k`-algebras, nondegenerate forms transport along
`≃ₐ[k]` and combine over finite products, and on `Mₙ(D)` the form `μ_D ∘ trace` works for *any*
nonzero `k`-functional `μ_D` on `D`: `trace (single q p t * C) = t * C p q`, and if `C p q ≠ 0`
then `t ↦ t * C p q` is onto `D`, so `μ_D (t * C p q) = 0` for all `t` forces `μ_D = 0`.
-/

namespace FrobeniusAlgebra

/-- `IsNondegenerate lam` says the associated bilinear form `(a, b) ↦ lam (a * b)` is
nondegenerate on the right — exactly the hypothesis of `FrobeniusAlgebra.injective_toDual`. -/
def IsNondegenerate {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
    (lam : A →ₗ[k] k) : Prop :=
  ∀ c : A, (∀ b : A, lam (b * c) = 0) → c = 0

/-- In finite dimension, our one-sided nondegeneracy of `λ` is TauCeti's two-sided
`LinearMap.IsFrobeniusFunctional`. -/
theorem isNondegenerate_iff_isFrobeniusFunctional {k : Type v} {A : Type u} [Field k] [Ring A]
    [Algebra k A] [Module.Finite k A] {lam : A →ₗ[k] k} :
    IsNondegenerate lam ↔ lam.IsFrobeniusFunctional :=
  ⟨fun h => LinearMap.IsFrobeniusFunctional.of_right fun _ hb => h _ hb,
   fun h c hc => h.eq_zero_of_forall_right (b := c) hc⟩

/-- A symmetric nondegenerate functional is a TauCeti symmetric Frobenius functional. -/
theorem isSymmetricFrobeniusFunctional_of_isNondegenerate_symm {k : Type v} {A : Type u}
    [Field k] [Ring A] [Algebra k A] [Module.Finite k A] {lam : A →ₗ[k] k}
    (hnd : IsNondegenerate lam) (hsym : ∀ a b, lam (a * b) = lam (b * a)) :
    lam.IsSymmetricFrobeniusFunctional :=
  ⟨isNondegenerate_iff_isFrobeniusFunctional.mp hnd, hsym⟩

/-! ### Semisimple finite-dimensional algebras are Frobenius -/

section Semisimple

variable {k : Type v} [Field k]

/-- A nondegenerate form transports backwards along a `k`-algebra isomorphism. -/
theorem isNondegenerate_comp_algEquiv {S : Type u} {T : Type w} [Ring S] [Ring T] [Algebra k S]
    [Algebra k T] (e : S ≃ₐ[k] T) {nu : T →ₗ[k] k} (h : IsNondegenerate nu) :
    IsNondegenerate (nu.comp (e.toLinearMap : S →ₗ[k] T)) := by
  intro c hc
  have he : e c = 0 := by
    refine h _ fun b => ?_
    obtain ⟨b', rfl⟩ := e.surjective b
    simpa [map_mul] using hc b'
  simpa using congrArg e.symm he

/-- Nondegenerate forms on the factors assemble into a nondegenerate form on a finite product. -/
theorem exists_isNondegenerate_pi {ι : Type*} [Finite ι] (T : ι → Type w)
    [∀ i, Ring (T i)] [∀ i, Algebra k (T i)]
    (h : ∀ i, ∃ nu : T i →ₗ[k] k, IsNondegenerate nu) :
    ∃ nu : (∀ i, T i) →ₗ[k] k, IsNondegenerate nu := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose nu hnu using h
  refine ⟨∑ i, (nu i).comp (LinearMap.proj i), fun c hc => ?_⟩
  funext j
  refine hnu j _ fun b => ?_
  have hb := hc (Pi.single j b)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Pi.mul_apply] at hb
  rw [Finset.sum_eq_single j] at hb
  · simpa using hb
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- `trace (single q p t * C) = t * C p q`: the matrix units read off the entries of `C` through
the trace form. -/
theorem trace_single_mul {D : Type w} [Semiring D] {n : Type*} [Fintype n] [DecidableEq n]
    (q p : n) (t : D) (C : Matrix n n D) :
    (Matrix.single q p t * C).trace = t * C p q := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- **A matrix algebra over a division `k`-algebra is Frobenius**, with form `μ ∘ trace` for *any*
nonzero `k`-functional `μ` on `D`. -/
theorem isNondegenerate_matrix {D : Type w} [DivisionRing D] [Algebra k D] {n : Type*}
    [Fintype n] [DecidableEq n] {mu : D →ₗ[k] k} (hmu : mu ≠ 0) :
    IsNondegenerate (mu.comp (Matrix.traceLinearMap n k D)) := by
  intro C hC
  ext p q
  by_contra hpq
  refine hmu (LinearMap.ext fun u => ?_)
  have h := hC (Matrix.single q p (u * (C p q)⁻¹))
  rw [LinearMap.comp_apply, Matrix.traceLinearMap_apply, trace_single_mul,
    inv_mul_cancel_right₀ hpq] at h
  simpa using h

/-- **Every finite-dimensional semisimple `k`-algebra is a Frobenius algebra.**  This is the one
structural input of `socle_equiv_quotient_jacobson`, and the only place Artin–Wedderburn is used. -/
theorem exists_isNondegenerate_of_isSemisimpleRing (k : Type v) (S : Type u) [Field k] [Ring S]
    [Algebra k S] [IsSemisimpleRing S] [Module.Finite k S] :
    ∃ nu : S →ₗ[k] k, IsNondegenerate nu := by
  classical
  obtain ⟨n, D, d, hDring, hDalg, hDfin, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite k S
  have hfac : ∀ i : Fin n,
      ∃ nu : Matrix (Fin (d i)) (Fin (d i)) (D i) →ₗ[k] k, IsNondegenerate nu := by
    intro i
    have h1 : (1 : D i) ≠ 0 := one_ne_zero
    have : ¬ ∀ φ : Module.Dual k (D i), φ 1 = 0 := fun h =>
      h1 ((Module.forall_dual_apply_eq_zero_iff k (1 : D i)).mp h)
    push Not at this
    obtain ⟨φ, hφ⟩ := this
    exact ⟨φ.comp (Matrix.traceLinearMap _ k (D i)),
      isNondegenerate_matrix (fun h => hφ (by rw [h]; rfl))⟩
  obtain ⟨nu, hnu⟩ := exists_isNondegenerate_pi _ hfac
  exact ⟨nu.comp (e.toLinearMap), isNondegenerate_comp_algEquiv e hnu⟩

end Semisimple

/-! ### The socle of a Frobenius algebra -/

section Socle

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

/-- **The socle conjunct of `PROP_000018` for an arbitrary Frobenius algebra**:
if `A` is a finite-dimensional `k`-algebra with a nondegenerate form `λ`, then
`soc(_A A) ≅ A ⧸ J(A)` as left `A`-modules.

The isomorphism is generated by the single element `c` representing `μ ∘ π` under
`a ↦ λ (· * a)`, where `μ` is a nondegenerate form on the semisimple algebra `A ⧸ J(A)`
(`exists_isNondegenerate_of_isSemisimpleRing`). -/
theorem socle_equiv_quotient_jacobson (lam : A →ₗ[k] k) (hnd : IsNondegenerate lam) :
    Nonempty (↥(Ring.socle A) ≃ₗ[A] (A ⧸ Ring.jacobson A)) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
  obtain ⟨mu, hmu⟩ := exists_isNondegenerate_of_isSemisimpleRing k (A ⧸ Ring.jacobson A)
  set pi : A →ₗ[k] (A ⧸ Ring.jacobson A) := ((Ring.jacobson A).restrictScalars k).mkQ with hpi
  obtain ⟨c, hcdef⟩ := surjective_toDual lam hnd (mu.comp pi)
  -- `λ (b * c) = μ (π b)`, the defining property of the socle generator `c`.
  have hcm : ∀ b : A, lam (b * c) = mu (Submodule.Quotient.mk b) := fun b =>
    congrArg (fun g : Module.Dual k A => g b) hcdef
  have hmk : ∀ b x : A, (Submodule.Quotient.mk (b * x) : A ⧸ Ring.jacobson A)
      = Submodule.Quotient.mk b * Submodule.Quotient.mk x := fun _ _ => rfl
  set ψ : A →ₗ[A] A := LinearMap.toSpanSingleton A A c with hψdef
  have hψ : ∀ x : A, ψ x = x * c := fun x => by
    rw [hψdef, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  -- **kernel**: `x * c = 0` iff `x ∈ J`.
  have hker : LinearMap.ker ψ = Ring.jacobson A := by
    ext x
    rw [LinearMap.mem_ker, hψ]
    constructor
    · intro hx
      refine (Submodule.Quotient.mk_eq_zero _).mp (hmu _ fun s => ?_)
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (Ring.jacobson A) s
      rw [← hmk, ← hcm, mul_assoc, hx, mul_zero, map_zero]
    · intro hx
      refine hnd _ fun b => ?_
      rw [← mul_assoc, hcm, hmk, (Submodule.Quotient.mk_eq_zero _).mpr hx, mul_zero, map_zero]
  -- **range**: `A c = r(J) = soc(A)`.
  have hrange : LinearMap.range ψ = Ring.socle A := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson A]
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      rw [mem_rightAnnihilatorIdeal]
      intro j hj
      rw [hψ, ← mul_assoc]
      have : j * x ∈ LinearMap.ker ψ := by rw [hker]; exact Ideal.mul_mem_right _ _ hj
      rw [← hψ]; exact this
    · rw [mem_rightAnnihilatorIdeal] at hy
      have hgker : ((Ring.jacobson A).restrictScalars k) ≤ LinearMap.ker (toDual lam y) := by
        intro j hj
        have hjy : j * y = 0 := hy j hj
        simp [LinearMap.mem_ker, hjy]
      set gbar : (A ⧸ Ring.jacobson A) →ₗ[k] k :=
        Submodule.liftQ ((Ring.jacobson A).restrictScalars k) (toDual lam y) hgker with hgbar
      have hgbar_apply : ∀ b : A, gbar (Submodule.Quotient.mk b) = lam (b * y) := fun b => rfl
      obtain ⟨s, hs⟩ := surjective_toDual mu hmu gbar
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Ring.jacobson A) s
      refine ⟨x, ?_⟩
      rw [hψ]
      refine sub_eq_zero.mp (hnd _ fun b => ?_)
      rw [mul_sub, map_sub, ← mul_assoc, hcm, hmk, sub_eq_zero]
      exact congrArg
        (fun g : Module.Dual k (A ⧸ Ring.jacobson A) => g (Submodule.Quotient.mk b)) hs
  exact ⟨(hker ▸ (LinearMap.quotKerEquivRange ψ).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩

/-- **A Frobenius algebra is a Frobenius ring** (DART `PROP_000018`): a finite-dimensional
`k`-algebra with a nondegenerate form satisfies both conjuncts of `P_18` — quasi-Frobenius
(`P_19_of_form`) and `soc(A) ≅ A ⧸ J(A)` (`socle_equiv_quotient_jacobson`). -/
theorem P_18_of_form (lam : A →ₗ[k] k) (hnd : IsNondegenerate lam) : P_18 A :=
  ⟨P_19_of_form lam hnd, socle_equiv_quotient_jacobson lam hnd⟩

end Socle

end FrobeniusAlgebra

namespace GroupAlgebraFrobenius

/-- **Every group algebra of a finite group over a field is Frobenius** (`PROP_000018`) — DART's
own reason for this row: *"every group ring using a field and a finite group is Frobenius"*.

This upgrades `P_19_monoidAlgebra` (quasi-Frobenius) with the socle conjunct, and applies to
*every* group algebra in the database, not just any one ring. -/
theorem P_18_monoidAlgebra (k : Type v) (G : Type u) [Field k] [Group G] [Finite G] :
    P_18 (MonoidAlgebra k G) :=
  FrobeniusAlgebra.P_18_of_form (k := k) (frobeniusForm k G) (frobeniusForm_nondegenerate k G)

end GroupAlgebraFrobenius

end DartLean
