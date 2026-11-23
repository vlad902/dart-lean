module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

namespace DartLean

/-!
# Directed unions of nice subrings

A commutative ring which is the *directed union* of a family of subrings inherits every
property that only ever involves finitely many elements at a time.  Two such properties are
recorded here:

* `DartLean.SubringCover.decompositionMonoid_of_cover` — every element is primal (Cohn's
  *pre-Schreier* condition);
* `DartLean.SubringCover.isIntegrallyClosed_of_cover` — the ring is integrally closed.

Both are stated against the hypothesis "every finite subset of `R` lies in a subring which is a
unique factorization domain".  Together they say that a directed union of UFDs is a **Schreier
domain** in Cohn's sense (*Bezout rings and their subrings*, Math. Proc. Camb. Phil. Soc. **64**
(1968), §2): an integrally closed domain in which every element is primal.  Note that the union
itself is typically very far from being a UFD (it need not even be atomic).
-/

namespace SubringCover

open Polynomial

variable {R : Type*} [CommRing R]

/-- A directed union of *decomposition monoids* is a decomposition monoid: primality of an
element only involves the four elements `a`, `b`, `c` and the cofactor `d`. -/
theorem decompositionMonoid_of_cover
    (H : ∀ a b c d : R, ∃ S : Subring R, ∃ _ : DecompositionMonoid S,
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S) :
    DecompositionMonoid R where
  primal a := by
    rintro b c ⟨d, hd⟩
    obtain ⟨S, hS, ha, hb, hc, hdS⟩ := H a b c d
    have hdvd : (⟨a, ha⟩ : S) ∣ (⟨b, hb⟩ : S) * (⟨c, hc⟩ : S) := ⟨⟨d, hdS⟩, Subtype.ext hd⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hS.primal _ hdvd
    exact ⟨(x : R), (y : R), map_dvd S.subtype hx, map_dvd S.subtype hy,
      congrArg Subtype.val hxy⟩

/-- A directed union of unique factorization domains is a decomposition monoid. -/
theorem decompositionMonoid_of_ufd_cover
    (H : ∀ a b c d : R, ∃ S : Subring R, ∃ _ : UniqueFactorizationMonoid S,
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S) :
    DecompositionMonoid R :=
  decompositionMonoid_of_cover fun a b c d ↦ by
    obtain ⟨S, hS, h⟩ := H a b c d
    refine ⟨S, ?_, h⟩
    have := hS
    infer_instance

/-- `DecompositionMonoid` transfers along a ring isomorphism. -/
theorem decompositionMonoid_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [DecompositionMonoid A] (e : A ≃+* B) : DecompositionMonoid B where
  primal x := by
    rintro y z ⟨d, hd⟩
    have hdvd : e.symm x ∣ e.symm y * e.symm z := ⟨e.symm d, by rw [← map_mul, ← map_mul, hd]⟩
    obtain ⟨x₁, x₂, h₁, h₂, h₃⟩ := DecompositionMonoid.primal _ hdvd
    refine ⟨e x₁, e x₂, ?_, ?_, ?_⟩
    · simpa using map_dvd (e : A →+* B) h₁
    · simpa using map_dvd (e : A →+* B) h₂
    · rw [← map_mul, ← h₃, e.apply_symm_apply]

variable [IsDomain R]

/-- A directed union of *integrally closed* subrings is integrally closed: an integral
dependence relation and a fraction only involve finitely many elements. -/
theorem isIntegrallyClosed_of_cover
    (H : ∀ s : Finset R, ∃ S : Subring R, ∃ _ : IsIntegrallyClosed S, ∀ x ∈ s, x ∈ S) :
    IsIntegrallyClosed R := by
  classical
  set K := FractionRing R
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨p, hpm, hpe⟩ := hx
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
  simp only at hab
  obtain ⟨S, hSic, hmem⟩ := H (insert a (insert b p.coeffs))
  have haS : a ∈ S := hmem _ (Finset.mem_insert_self _ _)
  have hbS : b ∈ S := hmem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcoeff : (↑p.coeffs : Set R) ⊆ S := fun t ht ↦
    hmem _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
  -- the polynomial with coefficients read inside `S`
  set q : S[X] := p.toSubring S hcoeff with hq
  have hqm : q.Monic := (Polynomial.monic_toSubring _ _ _).2 hpm
  -- the embedding of `Frac S` into `Frac R`
  set g : S →+* K := (algebraMap R K).comp S.subtype with hg
  have hginj : Function.Injective g :=
    (IsFractionRing.injective R K).comp Subtype.val_injective
  set f : FractionRing S →+* K := IsFractionRing.lift hginj with hf
  have hfalg : ∀ t : S, f (algebraMap S (FractionRing S) t) = g t := fun t ↦
    IsFractionRing.lift_algebraMap hginj t
  have hfinj : Function.Injective f := f.injective
  -- the fraction `a / b`, formed inside `Frac S`
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hbS0 : (⟨b, hbS⟩ : S) ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  set z : FractionRing S :=
    IsLocalization.mk' (FractionRing S) (⟨a, haS⟩ : S)
      (⟨(⟨b, hbS⟩ : S), mem_nonZeroDivisors_of_ne_zero hbS0⟩ : nonZeroDivisors S) with hz
  have hzspec : z * algebraMap S (FractionRing S) (⟨b, hbS⟩ : S) =
      algebraMap S (FractionRing S) (⟨a, haS⟩ : S) := IsLocalization.mk'_spec _ _ _
  have hfz : f z = x := by
    have h1 : f z * g (⟨b, hbS⟩ : S) = g (⟨a, haS⟩ : S) := by
      rw [← hfalg, ← hfalg, ← map_mul, hzspec]
    have hbK : (algebraMap R K b) ≠ 0 := fun h ↦
      hb0 (IsFractionRing.injective R K (by simpa using h))
    have h2 : f z * algebraMap R K b = x * algebraMap R K b := by
      rw [hab]; exact h1
    exact mul_right_cancel₀ hbK h2
  -- `z` is integral over `S`
  have hint : IsIntegral S z := by
    refine ⟨q, hqm, ?_⟩
    apply hfinj
    rw [map_zero]
    have hcomp : f.comp (algebraMap S (FractionRing S)) = g := RingHom.ext hfalg
    rw [Polynomial.hom_eval₂, hcomp, hfz, hg, ← Polynomial.eval₂_map, hq,
      Polynomial.map_toSubring]
    exact hpe
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨(y : R), ?_⟩
  rw [← hfz, ← hy, hfalg, hg]
  rfl

/-- A directed union of unique factorization domains is integrally closed. -/
theorem isIntegrallyClosed_of_ufd_cover
    (H : ∀ s : Finset R, ∃ S : Subring R, ∃ _ : UniqueFactorizationMonoid S, ∀ x ∈ s, x ∈ S) :
    IsIntegrallyClosed R :=
  isIntegrallyClosed_of_cover fun s ↦ by
    obtain ⟨S, hS, h⟩ := H s
    refine ⟨S, ?_, h⟩
    have := hS
    have : IsDomain S := inferInstance
    exact GCDMonoid.toIsIntegrallyClosed

end SubringCover

end DartLean
