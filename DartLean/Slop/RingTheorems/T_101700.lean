module

public import DartLean.Slop.Injectivity.InjectiveDirectlyFiniteStablyFinite
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

namespace DartLean

/-! # CS McCoy rings are stably finite

The McCoy condition forbids a monomorphism from a nonzero left summand into its
complement: the factors `e - a X` and `(1 - e) + a X` have zero product, where
the monomorphism is right multiplication by `a`. In a CS ring, an isomorphism
between disjoint nonzero left ideals gives such a monomorphism by taking a summand
containing its graph essentially. The regular module is therefore square free,
and its injective hull is directly finite. Stable finiteness follows from the
injective-hull criterion.

No published source for the full implication is known.
-/

open Polynomial QuasiContIC QCTypes QCNonIBN

universe u

variable {R : Type u} [Ring R]

/-- A left McCoy ring has no injective linear map from a summand `A` into a complement `B`
of `A` unless `A = ⊥`. -/
theorem eq_bot_of_injective_to_complement (hMcCoy : P_156.left R)
    {A B : Ideal R} (hAB : IsCompl A B) (j : A →ₗ[R] B)
    (hj : Function.Injective j) : A = ⊥ := by
  let p := A.projection B hAB
  let e : R := p 1
  have hp (x : R) : p x = x * e := by
    simpa [e, smul_eq_mul] using p.map_smul x (1 : R)
  have heA : e ∈ A := A.projection_apply_mem hAB _
  have he : e * e = e := by rw [← hp, A.projection_apply_left hAB ⟨e, heA⟩]
  have hB (x : B) : (x : R) * e = 0 := by
    rw [← hp, A.projection_apply_right hAB x]
  have hA (x : A) : (x : R) * e = x := by rw [← hp, A.projection_apply_left hAB x]
  by_contra hA0
  have he0 : e ≠ 0 := by
    obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA0
    intro hz
    exact hx0 (by simpa [hz] using (hA ⟨x, hxA⟩).symm)
  let a : R := j ⟨e, heA⟩
  have ha0 : a ≠ 0 := by
    intro h
    have hj0 : j (⟨e, heA⟩ : A) = j 0 := by
      rw [map_zero]
      exact Subtype.ext h
    exact he0 (congrArg Subtype.val (hj hj0))
  have hae : a * e = 0 := hB _
  have hea : e * a = a := by
    have h := j.map_smul e (⟨e, heA⟩ : A)
    rw [show e • (⟨e, heA⟩ : A) = ⟨e, heA⟩ from Subtype.ext he] at h
    exact (congrArg Subtype.val h).symm
  have haa : a * a = 0 := by
    calc
      a * a = (a * e) * a := by rw [mul_assoc, hea]
      _ = 0 := by rw [hae, zero_mul]
  let f : R[X] := C e - C a * X
  let g : R[X] := C (1 - e) + C a * X
  have hf : f ≠ 0 := by
    intro h
    have h0 := congrArg (fun q : R[X] => q.coeff 0) h
    exact he0 (by simpa [f, coeff_C_zero, mul_coeff_zero] using h0)
  have hg : g ≠ 0 := by
    intro h
    have h1 := congrArg (fun q : R[X] => q.coeff 1) h
    exact ha0 (by simpa only [coeff_C_mul, g, coeff_add, coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0),
      coeff_mul_X, coeff_C_zero, zero_add, coeff_zero] using h1)
  have hfg : f * g = 0 := by
    have he' : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have ha' : a * (1 - e) = a := by rw [mul_sub, mul_one, hae, sub_zero]
    have hX : X * (C a * X) = C a * (X * X) := by
      rw [← mul_assoc, X_mul_C, mul_assoc]
    simp only [f, g, sub_mul, mul_add]
    rw [mul_assoc (C a) X (C (1 - e)), X_mul_C, mul_assoc (C a) X (C a * X), hX]
    simp only [← mul_assoc, ← C_mul, he', ha', hea, haa, map_zero, zero_mul]
    abel
  obtain ⟨r, hr, hrg⟩ := hMcCoy f g hf hg hfg
  have h0 : r * (1 - e) = 0 := by
    simpa [g, coeff_C_mul, coeff_C_zero, mul_coeff_zero] using
      congrArg (fun q : R[X] => q.coeff 0) hrg
  have h1 : r * a = 0 := by
    simpa only [coeff_C_mul, g, coeff_add, coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0),
      coeff_mul_X, coeff_C_zero, zero_add, coeff_zero] using
      congrArg (fun q : R[X] => q.coeff 1) hrg
  have hre : r * e = r := by
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  have hrA : r ∈ A := by rw [← hre, ← hp]; exact A.projection_apply_mem hAB _
  have hsmul : r • (⟨e, heA⟩ : A) = ⟨r, hrA⟩ := Subtype.ext hre
  have h := j.map_smul r (⟨e, heA⟩ : A)
  rw [hsmul] at h
  have hjr : j (⟨r, hrA⟩ : A) = j 0 := by
    rw [map_zero]
    exact Subtype.ext ((congrArg Subtype.val h).trans h1)
  exact hr (congrArg Subtype.val (hj hjr))

/-- The left regular module of a left CS left McCoy ring is square-free. -/
theorem sqFree_of_cs_mccoy (hCS : P_110.left R) (hMcCoy : P_156.left R) :
    SqFree (⊤ : Submodule R R) := by
  rintro U V - - hUV ⟨θ⟩
  by_contra hU
  obtain ⟨A, ⟨B, hAB⟩, hUA⟩ := hCS U hU
  have hVA : Disjoint V A := by
    rw [disjoint_iff]
    by_contra hVA
    exact hUA.2 (V ⊓ A) inf_le_right hVA
      (hUV.mono_right inf_le_left).eq_bot
  let j : U →ₗ[R] R := B.projection A hAB.symm ∘ₗ V.subtype ∘ₗ θ.toLinearMap
  let graph : U →ₗ[R] R := U.subtype + j
  have hjB (x : U) : j x ∈ B := B.projection_apply_mem hAB.symm _
  have hprojA (x : U) : A.projection B hAB (graph x) = x := by
    rw [LinearMap.add_apply, map_add, Submodule.projection_apply_right hAB ⟨j x, hjB x⟩,
      add_zero]
    exact Submodule.projection_apply_of_mem_left hAB (hUA.le x.property)
  have hgraphA : Disjoint (LinearMap.range graph) A := by
    rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    have hxj : j x ∈ A := by
      have hh := A.sub_mem hx (hUA.le x.property)
      rwa [show graph x - x = j x from by simp [graph]] at hh
    have hj0 := hAB.disjoint.le_bot ⟨hxj, hjB x⟩
    have hxA : (θ x : R) ∈ A := (B.projection_apply_eq_zero_iff hAB.symm).mp hj0
    have hx0 : θ x = 0 := Subtype.ext (hVA.le_bot ⟨(θ x).property, hxA⟩)
    have : x = 0 := θ.injective (by simpa using hx0)
    simp [this]
  have hgraphB : Disjoint (LinearMap.range graph) B := by
    rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    have hx0 : (x : R) = 0 := (hprojA x).symm.trans
      (A.projection_apply_right hAB ⟨graph x, hx⟩)
    simp [show x = 0 from Subtype.ext hx0]
  have hgraph0 : LinearMap.range graph ≠ ⊥ := by
    intro hbot
    have heq := LinearMap.range_eq_bot.mp hbot
    apply hU
    rw [eq_bot_iff]
    intro x hx
    have h := (hprojA ⟨x, hx⟩).symm
    rw [heq, LinearMap.zero_apply, map_zero] at h
    exact h
  obtain ⟨H, ⟨K, hHK⟩, hGH⟩ := hCS _ hgraph0
  have hdisjoint {L : Ideal R} (hGL : Disjoint (LinearMap.range graph) L) :
      Disjoint H L := by
    rw [disjoint_iff]
    by_contra hHL
    exact hGH.2 (H ⊓ L) inf_le_left hHL (hGL.mono_right inf_le_right).eq_bot
  let q : H →ₗ[R] K := K.projectionOnto H hHK.symm ∘ₗ A.projection B hAB ∘ₗ H.subtype
  have hq : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxH : A.projection B hAB x ∈ H :=
      (K.projectionOnto_apply_eq_zero_iff hHK.symm).mp (LinearMap.mem_ker.mp hx)
    have hxA : A.projection B hAB x ∈ A := A.projection_apply_mem hAB _
    have hx0 := (hdisjoint hgraphA).le_bot ⟨hxH, hxA⟩
    have hxB : (x : R) ∈ B := (A.projection_apply_eq_zero_iff hAB).mp hx0
    exact Subtype.ext ((hdisjoint hgraphB).le_bot ⟨x.property, hxB⟩)
  exact hgraph0 (le_bot_iff.mp ((eq_bot_of_injective_to_complement hMcCoy hHK q hq) ▸ hGH.le))

private theorem modDF_of_noShift {E : Type u} [AddCommGroup E] [Module R E]
    (hns : NoShift R E) : ModDF R E := by
  rintro S ⟨B, hSB⟩ ⟨e⟩
  let j : Module.End R E := S.subtype ∘ₗ e.toLinearMap
  have hj : Function.Injective j := S.injective_subtype.comp e.injective
  have hB : B = ⊥ := hns B j (by rw [LinearMap.ker_eq_bot.mpr hj]; exact disjoint_bot_right)
    (hSB.disjoint.symm.mono_right (by rintro _ ⟨x, -, rfl⟩; exact (e x).property))
  exact eq_top_of_isCompl_bot (hB ▸ hSB)

/-- A left CS left McCoy ring is stably finite. -/
@[dart_ring_theorem]
theorem T_101700 : P_110.left R ∧ P_156.left R → P_42 R := by
  rintro ⟨hCS, hMcCoy⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) (⊤ : Submodule R R)
  let κ : R →ₗ[R] E := ι ∘ₗ (Submodule.topEquiv (R := R) (M := R)).symm.toLinearMap
  have hκ : IsInjectiveHull κ :=
    hι.comp_linearEquiv (Submodule.topEquiv (R := R) (M := R)).symm
  exact InjectiveStablyFinite.isStablyFiniteRing_of_modDF hκ
    (modDF_of_noShift (noShift_of_hull (sqFree_of_cs_mccoy hCS hMcCoy) hι))

/-- A right CS right McCoy ring is stably finite. -/
theorem T_101700_mirror : P_110.right R ∧ P_156.right R → P_42 R :=
  fun h => (SymmetricRingProperty.symmetric_iff R P_42).mpr (T_101700 (R := Rᵐᵒᵖ) h)

end DartLean
