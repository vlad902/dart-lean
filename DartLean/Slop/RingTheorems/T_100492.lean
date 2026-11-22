module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import Mathlib.LinearAlgebra.Finsupp.Span
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

universe u

namespace DartLean

/-- **A commutative ring that is a (not necessarily direct) sum of uniserial ideals has a
distributive ideal lattice.**

Write `1 = ∑_{i ∈ s} eᵢ` with `eᵢ ∈ fᵢ`. For `x = j + k ∈ I ⊓ (J ⊔ K)`, each `eᵢ x` lies in `I`,
and `eᵢ j ∈ J ⊓ fᵢ`, `eᵢ k ∈ K ⊓ fᵢ`; these two ideals lie in the uniserial `fᵢ`, so one contains
the other and `eᵢ x = eᵢ j + eᵢ k` lies in `I ⊓ J` or in `I ⊓ K`. Summing gives `x`. -/
theorem distrib_of_iSup_uniserial {R : Type u} [CommRing R] {ι : Type*} (f : ι → Ideal R)
    (hsup : (⨆ i, f i) = ⊤) (hchain : ∀ (i : ι) (J K : Ideal R), J ≤ f i → K ≤ f i → J ≤ K ∨ K ≤ J)
    (I J K : Ideal R) : I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  classical
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hxI, hxJK⟩
  obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hxJK
  have h1 : (1 : R) ∈ ⨆ i, f i := hsup ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  obtain ⟨e, he⟩ := (Submodule.mem_iSup_finset_iff_exists_sum f 1).mp hs
  have hx : j + k = ∑ i ∈ s, (e i : R) * (j + k) := by
    rw [← Finset.sum_mul]
    change j + k = (∑ i ∈ s, ((e i : f i) : R)) * (j + k)
    rw [he, one_mul]
  rw [hx]
  refine sum_mem fun i _ => ?_
  have hei : (e i : R) ∈ f i := (e i).property
  have hjf : (e i : R) * j ∈ J ⊓ f i :=
    ⟨J.mul_mem_left _ hj, by rw [mul_comm]; exact (f i).mul_mem_left _ hei⟩
  have hkf : (e i : R) * k ∈ K ⊓ f i :=
    ⟨K.mul_mem_left _ hk, by rw [mul_comm]; exact (f i).mul_mem_left _ hei⟩
  have hxI' : (e i : R) * (j + k) ∈ I := I.mul_mem_left _ hxI
  rw [mul_add] at hxI' ⊢
  rcases hchain i (J ⊓ f i) (K ⊓ f i) inf_le_right inf_le_right with hle | hle
  · exact Ideal.mem_sup_right ⟨hxI', K.add_mem (hle hjf).1 hkf.1⟩
  · exact Ideal.mem_sup_left ⟨hxI', J.add_mem hjf.1 (hle hkf).1⟩

/-- **T_100492** (not a DaRT `LOG` id; the proposed row is `T_100492/LOG.yaml`): *"ring is
commutative AND ring is serial on the left `===>` ring is arithmetical."*

**Citation: none (checked).** The argument is a few lines from the definitions: `P_77` writes `R`
as a sum of uniserial ideals, and `distrib_of_iSup_uniserial` shows such a commutative ring has a
distributive ideal lattice, which is how `P_159` is stated (Jensen's equivalence with "locally
uniserial" is `P_159_iff_commRing`). No textbook states "commutative serial ⟹ arithmetical" as a
numbered result that we found.

**Strengthening.** The original row has serial on *both* sides; one side suffices (for a
commutative ring the two coincide anyway), and the direct-sum (independence) part of `P_77` is
not used. -/
@[dart_ring_theorem]
theorem T_100492 {R : Type u} [Ring R] (h : P_1 R ∧ P_77.left R) : P_159 R := by
  obtain ⟨hc, ι, f, -, hsup, hchain⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc', distrib_of_iSup_uniserial f hsup hchain⟩

end DartLean
