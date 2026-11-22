module

public import DartLean.Slop.Rings.R_56.LeftSocle
public import DartLean.Slop.RingTheorems.T_207

@[expose] public section

namespace DartLean

universe u

namespace R_56

variable (prm : R_56.Param.{u})

/-- The projection `T(S, D) → S`. -/
def fstRingHom : TrivSqZeroExt (S prm) prm.D →+* S prm where
  toFun := TrivSqZeroExt.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fstRingHom_surjective : Function.Surjective (fstRingHom prm) :=
  fun s => ⟨TrivSqZeroExt.inl (M := prm.D) s, TrivSqZeroExt.fst_inl prm.D s⟩

instance : RingHomSurjective (fstRingHom prm) := ⟨fstRingHom_surjective prm⟩

theorem jacobson_eq_ker :
    Ring.jacobson (TrivSqZeroExt (S prm) prm.D) = RingHom.ker (fstRingHom prm) := by
  ext x
  constructor
  · intro hx
    have h1 : fstRingHom prm x ∈ Ring.jacobson (S prm) :=
      Ring.le_comap_jacobson (fstRingHom prm) hx
    rw [DartLean.T_207Aux.jacobson_eq_bot_of_isSimpleRing] at h1
    exact Ideal.mem_bot.mp h1
  · intro hx
    have hx' : x.fst = 0 := hx
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hu : (y * x).fst = 0 := by rw [TrivSqZeroExt.fst_mul, hx', mul_zero]
    have hsq : (y * x) * (y * x) = 0 := by
      ext
      · simp [TrivSqZeroExt.fst_mul, hu]
      · simp [TrivSqZeroExt.snd_mul, hu]
    refine ⟨1 - y * x, ?_⟩
    have : (1 - y * x) * y * x + (1 - y * x) - 1 = - ((y * x) * (y * x)) := by noncomm_ring
    rw [this, hsq]; simp

end R_56

end DartLean
