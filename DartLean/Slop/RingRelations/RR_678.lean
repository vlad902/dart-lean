module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_151.Def
public import DartLean.Slop.Rings.R_230.Def
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

@[expose] public section

/-! # `R_230` embeds in the adeles of `ℚ`

Index the coordinates by the finite places `v` of `ℚ` and send `a` to `((a 0)_∞, (a_v)_v)`: an
integer is integral at every place. -/

open NumberField IsDedekindDomain

namespace DartLean

/-- The finite places of `ℚ`, indexed by `ℕ`. -/
noncomputable def RR_678.places : HeightOneSpectrum ℤ ≃ ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).trans
    (Classical.choice nonempty_equiv_of_countable)

/-- `a ↦ (a_v)_v`. -/
noncomputable def RR_678.toFinite : R_230 →+* FiniteAdeleRing ℤ ℚ where
  toFun a := ⟨fun v => algebraMap ℚ (v.adicCompletion ℚ) (a.val (places v)),
    (a.property.preimage places.injective.injOn).subset fun v hv ⟨z, hz⟩ => hv (by
      change algebraMap ℚ (v.adicCompletion ℚ) (a.val (places v)) ∈ v.adicCompletionIntegers ℚ
      rw [← hz, eq_intCast, map_intCast]
      exact intCast_mem (v.adicCompletionIntegers ℚ) z)⟩
  map_one' := FiniteAdeleRing.ext ℚ fun v => (algebraMap ℚ (v.adicCompletion ℚ)).map_one
  map_mul' _ _ := FiniteAdeleRing.ext ℚ fun v => (algebraMap ℚ (v.adicCompletion ℚ)).map_mul _ _
  map_zero' := FiniteAdeleRing.ext ℚ fun v => (algebraMap ℚ (v.adicCompletion ℚ)).map_zero
  map_add' _ _ := FiniteAdeleRing.ext ℚ fun v => (algebraMap ℚ (v.adicCompletion ℚ)).map_add _ _

theorem RR_678.toFinite_injective : Function.Injective toFinite := fun a b h =>
  Subtype.ext (funext fun i => by
    have h1 : algebraMap ℚ ((places.symm i).adicCompletion ℚ) (a.val (places (places.symm i))) =
        algebraMap ℚ _ (b.val (places (places.symm i))) :=
      congrArg (fun x : FiniteAdeleRing ℤ ℚ => x (places.symm i)) h
    have h2 := (algebraMap ℚ ((places.symm i).adicCompletion ℚ)).injective h1
    rwa [Equiv.apply_symm_apply] at h2)

@[dart_ring_rel]
theorem RR_678 : SubringOf R_230 R_151 :=
  ⟨((algebraMap ℚ (InfiniteAdeleRing ℚ)).comp
      ((Pi.evalRingHom (fun _ => ℚ) 0).comp R_230.subring.subtype)).prod RR_678.toFinite,
    fun _ _ h => RR_678.toFinite_injective (congrArg Prod.snd h)⟩

end DartLean
