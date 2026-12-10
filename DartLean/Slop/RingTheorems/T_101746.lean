module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

universe u

namespace DartLean

/-! # Mininjectivity and semi-Artinianity give opposite-side semi-Noetherianity

In a left semi-Artinian ring, take a simple layer above the left annihilator of a nonzero
right ideal (I) and choose a generator (x) modulo that annihilator. All nonzero elements
of (xI) generate minimal left ideals with the same annihilator. Left mininjectivity then
makes (xI) a simple right ideal, giving a simple quotient of (I).

The extension criterion for mininjectivity is Nicholson and Yousif, *Mininjective rings*
(1997), Lemma 1.1, in its left-handed form. No published source giving the
semi-Noetherianity conclusion is known.  Left P-injective (`T_644_left`) and left
simple-injective (`T_643_left`) rings are left mininjective, so both are covered.
-/

open MulOpposite

variable {R : Type u} [Ring R]

namespace MinInjKasch

/-- Left semi-Artinianity and left mininjectivity give every nonzero right ideal a simple quotient. -/
theorem semiNoetherian_right (hmi : P_179.left R) (hsa : P_177.left R) :
    P_176.right R := by
  intro I hI
  let A : Ideal R := leftAnnihilator (unop '' (I : Set Rᵐᵒᵖ))
  have hA : A ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi, hi0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have h1 : (1 : R) ∈ A := htop ▸ Submodule.mem_top
    have he := mem_leftAnnihilator.mp h1 (unop i) ⟨i, hi, rfl⟩
    exact hi0 (unop_injective (by simpa using he))
  obtain ⟨N, hAN, hNA, hN⟩ := hsa A hA
  obtain ⟨x, hxN, hxA⟩ := not_le_iff_exists_mem_notMem.mp
    (fun h => hNA (le_antisymm h hAN))
  have hi : ∃ i : Rᵐᵒᵖ, i ∈ I ∧ x * i.unop ≠ 0 := by
    by_contra! h
    apply hxA
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  obtain ⟨i, hiI, hxi⟩ := hi
  have hann : N ⊓ leftAnnihilator {i.unop} = A := by
    refine (hN _ (le_inf hAN ?_) inf_le_left).resolve_right (fun he => hxi ?_)
    · intro a ha
      exact mem_leftAnnihilator_singleton.mpr (ha i.unop ⟨i, hiI, rfl⟩)
    · exact mem_leftAnnihilator_singleton.mp ((he.ge hxN).2)
  have hAtom : IsAtom (Ideal.span ({x * i.unop} : Set R)) := by
    refine isAtom_span_of_forall hxi fun y hy => ?_
    have hyN : y * x ∈ N := N.mul_mem_left y hxN
    have hyA : y * x ∉ A := fun h =>
      hy (by rw [← mul_assoc]; exact h i.unop ⟨i, hiI, rfl⟩)
    have hsup : A ⊔ Ideal.span {y * x} = N :=
      (hN _ le_sup_left (sup_le hAN ((Ideal.span_singleton_le_iff_mem _).2 hyN))).resolve_left
        (fun h => hyA (h.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))))
    obtain ⟨a, haA, z, hz, hax⟩ := Submodule.mem_sup.mp (hsup.ge hxN)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨c, ?_⟩
    have h := congrArg (· * i.unop) hax
    rwa [add_mul, haA i.unop ⟨i, hiI, rfl⟩, zero_add, mul_assoc c, mul_assoc y] at h
  let f := LinearMap.mulRight Rᵐᵒᵖ (op x)
  have himg (j : Rᵐᵒᵖ) (hj : j ∈ I) :
      f j ∈ Ideal.span ({op (x * i.unop)} : Set Rᵐᵒᵖ) := by
    change op (x * j.unop) ∈ _
    obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 hmi _ _ hAtom fun r hr => by
      have hrA : r * x ∈ A := hann.le
        ⟨N.mul_mem_left r hxN, mem_leftAnnihilator_singleton.mpr (by rwa [mul_assoc])⟩
      rw [← mul_assoc]
      exact hrA j.unop ⟨j, hj, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨op c, by simpa only [← op_mul] using congrArg op hc.symm⟩
  let K : Ideal Rᵐᵒᵖ := I ⊓ LinearMap.ker f
  have hK : K ≠ I := fun he => hxi (op_injective (he.ge hiI).2)
  refine ⟨K, inf_le_left, hK, fun J hKJ hJI => ?_⟩
  by_cases hJ : J ≤ K
  · exact Or.inl (le_antisymm hJ hKJ)
  · refine Or.inr (le_antisymm hJI fun j hj => ?_)
    obtain ⟨k, hkJ, hkK⟩ := not_le_iff_exists_mem_notMem.mp hJ
    have hk0 : f k ≠ 0 := fun h => hkK ⟨hJI hkJ, h⟩
    have hspan := mem_span_of_isAtom (isAtom_op hmi hAtom) (himg k (hJI hkJ)) hk0
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hspan
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (himg j hj)
    have he : f ((c * d) * k) = f j := by
      change ((c * d) * k) * op x = f j
      rw [mul_assoc _ k, show k * op x = f k by rfl, mul_assoc, hd]
      exact hc
    have hmem : (c * d) * k ∈ J := J.mul_mem_left _ hkJ
    have hsub : j - (c * d) * k ∈ K :=
      ⟨I.sub_mem hj (hJI hmem), LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
    exact sub_add_cancel j ((c * d) * k) ▸ J.add_mem (hKJ hsub) hmem

end MinInjKasch

/-- A left principally injective left semi-Artinian ring is right semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_101746 : P_179.left R ∧ P_177.left R → P_176.right R :=
  fun ⟨hmi, hsa⟩ => MinInjKasch.semiNoetherian_right hmi hsa

/-- The opposite-ring form of `T_101746`. -/
theorem T_101746_mirror : P_179.right R ∧ P_177.right R → P_176.left R :=
  fun ⟨hp, hsa⟩ => (RingProperty.left_iff_right_op R).mpr (T_101746 ⟨hp, hsa⟩)

end DartLean
