module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingProperties.P_88.Def
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-! # Compatible sequences in linearly compact modules

In an inverse sequence of nonempty affine subspaces, intersect the images of all later
stages. Linear compactness makes these intersections nonempty and the maps between them
surjective, so the sequence admits a compatible choice of elements.
-/

namespace DartLean

namespace LinearCompactThreads

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

private theorem exists_mem_all (hlc : IsLinearlyCompact S M) (X : ℕ → AffineSubspace S M)
    (hne : ∀ n, ∃ x, x ∈ X n) (hanti : Antitone X) : ∃ x, ∀ n, x ∈ X n := by
  choose c hc using hne
  have hmem {x : M} (i : ℕ) : x - c i ∈ (X i).direction ↔ x ∈ X i := by
    simpa [vadd_eq_add] using
      (AffineSubspace.vadd_mem_iff_mem_direction (x - c i) (hc i)).symm
  obtain ⟨x, hx⟩ := hlc.system (fun i => (X i).direction) c fun s =>
    ⟨c (s.sup id), fun i hi => (hmem i).mpr (hanti (Finset.le_sup (f := id) hi) (hc _))⟩
  exact ⟨x, fun n => (hmem n).mp (hx n)⟩

private def imageAt (f : ℕ → M →ᵃ[S] M) (X : ℕ → AffineSubspace S M) :
    ℕ → ℕ → AffineSubspace S M
  | 0, n => X n
  | k + 1, n => (imageAt f X k (n + 1)).map (f n)

theorem exists_thread (hlc : IsLinearlyCompact S M) (f : ℕ → M →ᵃ[S] M)
    (X : ℕ → AffineSubspace S M) (hne : ∀ n, ∃ x, x ∈ X n)
    (hmap : ∀ n, (X (n + 1)).map (f n) ≤ X n) :
    ∃ x : ℕ → M, (∀ n, x n ∈ X n) ∧ ∀ n, f n (x (n + 1)) = x n := by
  have himg (k n : ℕ) : ∃ x, x ∈ imageAt f X k n := by
    induction k generalizing n with
    | zero => exact hne n
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih (n + 1)
      exact ⟨f n x, AffineSubspace.mem_map_of_mem (f n) hx⟩
  have hanti (n : ℕ) : Antitone fun k => imageAt f X k n := by
    apply antitone_nat_of_succ_le
    intro k
    induction k generalizing n with
    | zero => exact hmap n
    | succ k ih => exact AffineSubspace.map_mono (f n) (ih (n + 1))
  let T (n : ℕ) : AffineSubspace S M := ⨅ k, imageAt f X k n
  have hT (n : ℕ) : ∃ x, x ∈ T n := by
    obtain ⟨x, hx⟩ := exists_mem_all hlc (fun k => imageAt f X k n) (fun k => himg k n) (hanti n)
    exact ⟨x, (AffineSubspace.mem_iInf_iff _ _).mpr hx⟩
  have hlift (n : ℕ) (x : T n) : ∃ y : T (n + 1), f n y = x := by
    let V : AffineSubspace S M := (AffineSubspace.mk' (x : M) ⊥).comap (f n)
    have hV (y : M) : y ∈ V ↔ f n y = x := by
      simp [V, AffineSubspace.mem_comap, vsub_eq_sub, sub_eq_zero]
    obtain ⟨y, hy⟩ := exists_mem_all hlc (fun k => imageAt f X k (n + 1) ⊓ V) (fun k => by
      have hx := (AffineSubspace.mem_iInf_iff _ _).mp x.property (k + 1)
      obtain ⟨z, hz, he⟩ := AffineSubspace.mem_map.mp hx
      exact ⟨z, hz, (hV z).mpr he⟩) (fun _ _ h => inf_le_inf_right _ (hanti _ h))
    exact ⟨⟨y, (AffineSubspace.mem_iInf_iff _ _).mpr fun k => (hy k).1⟩, (hV y).mp (hy 0).2⟩
  choose next hnext using hlift
  obtain ⟨x₀, hx₀⟩ := hT 0
  let x : (n : ℕ) → T n := Nat.rec ⟨x₀, hx₀⟩ next
  refine ⟨fun n => (x n).val, ?_, ?_⟩
  · intro n
    exact (AffineSubspace.mem_iInf_iff _ _).mp (x n).property 0
  · intro n
    exact hnext n (x n)

/-- A nonzero sequence in which each element is a radical multiple of the next contradicts
the ascending chain condition on principal left ideals. -/
theorem false_of_radical_chain {R : Type*} [Ring R] (hacc : P_88.left R) (a c : ℕ → R)
    (ha : a 0 ≠ 0) (hc : ∀ n, c n ∈ Ring.jacobson R)
    (hstep : ∀ n, a n = c n * a (n + 1)) : False := by
  have hne (n : ℕ) : a n ≠ 0 := by
    induction n with
    | zero => exact ha
    | succ n ih => exact fun hz => ih (by rw [hstep n, hz, mul_zero])
  apply not_wellFoundedGT_isPrincipal_of_span_chain a _ _ hacc
  · intro n
    exact Ideal.mem_span_singleton'.mpr ⟨c n, (hstep n).symm⟩
  · intro n h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).mul_mem_left r (hc n))
    apply hne (n + 1) (hu.mul_right_eq_zero.mp ?_)
    rw [sub_mul, one_mul, mul_assoc, ← hstep, hr, sub_self]

end LinearCompactThreads

end DartLean
