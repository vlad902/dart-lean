module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingTheorems.T_100656
public import DartLean.Slop.RingTheorems.T_160

/-! # Coherent FI-injective rings are semiregular

Coherence is used only to make left annihilators of single elements finitely generated.
FI-injectivity extends projections along maximal disjoint left ideals. Principal injectivity
then gives regularity modulo the Jacobson radical, which is the left singular ideal.
A second projection produces an idempotent inducing the prescribed action on the essential
sum of the left annihilators of a lift and its complement.

No published source is known.
-/

@[expose] public section

namespace DartLean

namespace FICoherentSemiregular

variable {R : Type*} [Ring R]

private theorem annihilator_eq_of_projection {L C : Ideal R} {e : R}
    (hmax : Maximal (fun D : Ideal R => Disjoint L D) C)
    (hkill : ∀ x ∈ C, x * e = 0) (hfix : ∀ x ∈ L, x * e = x) :
    leftAnnihilator {e} = C := by
  have hle : C ≤ leftAnnihilator {e} :=
    fun x hx => mem_leftAnnihilator_singleton.mpr (hkill x hx)
  refine le_antisymm (hmax.2 ?_ hle) hle
  change Disjoint L (leftAnnihilator {e})
  rw [Submodule.disjoint_def]
  intro x hx hx'
  exact (hfix x hx).symm.trans (mem_leftAnnihilator_singleton.mp hx')

private theorem exists_idempotent_projection (hFI : P_108.left R)
    (hfg : ∀ a : R, (leftAnnihilator {a}).FG) {K L : Ideal R}
    (hdisj : Disjoint K L) (hL : L.FG) :
    ∃ e : R, e * e = e ∧ (∀ x ∈ K, x * e = 0) ∧ ∀ x ∈ L, x * e = x := by
  obtain ⟨C, hKC, hC⟩ := exists_maximal_disjoint_of_le hdisj.symm
  obtain ⟨v, hvC, hvL⟩ := FIInjective.exists_mul_of_disjoint hFI hC.1.symm hL
  have hCfg : C.FG := annihilator_eq_of_projection hC hvC hvL ▸ hfg v
  obtain ⟨Y, hLY, hY⟩ := exists_maximal_disjoint_of_le hC.1.symm
  obtain ⟨q, hqY, hqC⟩ := FIInjective.exists_mul_of_disjoint hFI hY.1.symm hCfg
  let e : R := 1 - q
  have heC : ∀ x ∈ C, x * e = 0 := fun x hx => by simp [e, mul_sub, hqC x hx]
  have heY : ∀ x ∈ Y, x * e = x := fun x hx => by simp [e, mul_sub, hqY x hx]
  have heL : ∀ x ∈ L, x * e = x := fun x hx => heY x (hLY hx)
  have hAnnSq : leftAnnihilator {e * e} = C :=
    annihilator_eq_of_projection hC
      (fun x hx => by rw [← mul_assoc, heC x hx, zero_mul])
      (fun x hx => by rw [← mul_assoc, heL x hx, heL x hx])
  have hspan : Y ≤ Ideal.span {e} := fun x hx =>
    Ideal.mem_span_singleton'.mpr ⟨x, heY x hx⟩
  have hdisj' : Disjoint C (Ideal.span {e}) := by
    rw [Submodule.disjoint_def]
    intro z hzC hz
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hxC : x ∈ C := by
      rw [← hAnnSq]
      exact mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc]; exact heC _ hzC)
    exact heC x hxC
  exact ⟨e, heY e (hY.2 hdisj' hspan (Ideal.mem_span_singleton_self e)),
    fun x hx => heC x (hKC hx), heL⟩

private theorem regularTop (hFI : P_108.left R)
    (hfg : ∀ a : R, (leftAnnihilator {a}).FG) : P_14 (R ⧸ Ring.jacobson R) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hpi := T_160 hFI
  obtain ⟨C, hC⟩ := exists_maximal_disjoint (leftAnnihilator {a})
  obtain ⟨e, heC, heA⟩ := FIInjective.exists_mul_of_disjoint hFI hC.1.symm (hfg a)
  obtain ⟨b, hb⟩ := (P_95_iff R).mp hpi a (1 - e) fun x hx => by
    rw [mul_sub, mul_one, heA x (mem_leftAnnihilator_singleton.mpr hx), sub_self]
  refine ⟨Ideal.Quotient.mk _ b, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  have heq : a - a * b * a = e * a := by rw [← hb, sub_mul, one_mul, sub_sub_cancel]
  rw [heq]
  refine mem_jacobson_of_kills hpi hC (fun x hx => ?_) (fun x hx => ?_)
  · rw [← mul_assoc, heA x hx]
    exact mem_leftAnnihilator_singleton.mp hx
  · rw [← mul_assoc, heC x hx, zero_mul]

/-- Finite generation of principal left annihilators suffices for semiregularity. -/
theorem semiregular (hFI : P_108.left R)
    (hfg : ∀ a : R, (leftAnnihilator {a}).FG) : P_50 R := by
  refine ⟨P50.liftRad_iff.mpr ?_, regularTop hFI hfg⟩
  intro a ha
  let K := leftAnnihilator ({a} : Set R)
  let L := leftAnnihilator ({1 - a} : Set R)
  have hdisj : Disjoint K L := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    have hx' := mem_leftAnnihilator_singleton.mp hx
    have hy' := mem_leftAnnihilator_singleton.mp hy
    rwa [mul_sub, mul_one, hx', sub_zero] at hy'
  have hAnn : leftAnnihilator ({a * a - a} : Set R) ≤ K ⊔ L := by
    intro x hx
    have hx' := mem_leftAnnihilator_singleton.mp hx
    have hcalc : x * a * a = x * a := by
      rwa [mul_sub, ← mul_assoc, sub_eq_zero] at hx'
    refine Submodule.mem_sup.mpr ⟨x * (1 - a), ?_, x * a, ?_, ?_⟩
    · exact mem_leftAnnihilator_singleton.mpr (by rw [mul_sub, mul_one, sub_mul, hcalc, sub_self])
    · exact mem_leftAnnihilator_singleton.mpr (by rw [mul_sub, mul_one, hcalc, sub_self])
    · rw [mul_sub, mul_one, sub_add_cancel]
  have hpi := T_160 hFI
  have hess := (isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective hpi ha).mono hAnn
  obtain ⟨e, he, heK, heL⟩ := exists_idempotent_projection hFI hfg hdisj (hfg (1 - a))
  refine ⟨e, he, mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi (hess.mono ?_)⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  have hya : y * a = y := by
    have hy' := mem_leftAnnihilator_singleton.mp hy
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hy'
  exact mem_leftAnnihilator_singleton.mpr (by
    rw [add_mul, mul_sub, mul_sub, heK x hx, mem_leftAnnihilator_singleton.mp hx, heL y hy,
      hya, sub_self, sub_self, zero_add])

end FICoherentSemiregular

variable {R : Type*} [Ring R]

/-- Left FI-injective left coherent rings are semiregular. -/
@[dart_ring_theorem]
theorem T_101448 : P_108.left R ∧ P_87.left R → P_50 R :=
  fun ⟨hFI, hcoh⟩ =>
    FICoherentSemiregular.semiregular hFI (PrimaryCoherent.fg_leftAnnihilator hcoh)

/-- Right FI-injective right coherent rings are semiregular. -/
theorem T_101448_right : P_108.right R ∧ P_87.right R → P_50 R :=
  fun h => (SymmetricRingProperty.symmetric_iff R P_50).mpr (T_101448 (R := Rᵐᵒᵖ) h)

end DartLean
