module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_176.Diagonal

@[expose] public section

namespace DartLean

open EndFinsupp R_176

namespace RR_145

/-- The diagonal matrices: `∏_ω ℚ →+* End ℚ (ℕ →₀ ℚ)`, `q ↦ diag(q)`. -/
noncomputable def diagRingHom : R_177 →+* Module.End ℚ (ℕ →₀ ℚ) where
  toFun q := diagEnd q
  map_one' := Finsupp.lhom_ext fun j c => by
    rw [diagEnd_single, one_apply_eq_self]
    exact congrArg (Finsupp.single j) (one_mul c)
  map_mul' q p := (diagEnd_mul q p).symm
  map_zero' := Finsupp.lhom_ext fun j c => by
    rw [diagEnd_single, LinearMap.zero_apply]
    exact (congrArg (Finsupp.single j) (zero_mul c)).trans (Finsupp.single_zero j)
  map_add' q p := Finsupp.lhom_ext fun j c => by
    rw [LinearMap.add_apply, diagEnd_single, diagEnd_single, diagEnd_single, ← Finsupp.single_add]
    exact congrArg (Finsupp.single j) (add_mul (q j) (p j) c)

theorem diagRingHom_apply (q : R_177) : diagRingHom q = diagEnd q := rfl

theorem entry_diagRingHom (q : R_177) (i : ℕ) : entry (diagRingHom q) i i = q i := by
  rw [diagRingHom_apply, entry_diagEnd, ite_eq_left rfl]

theorem diagRingHom_injective : Function.Injective diagRingHom := fun q p h => funext fun i => by
  rw [← entry_diagRingHom q i, ← entry_diagRingHom p i, h]

end RR_145

/-- `RINGRELATION_000145`: `RING_000177` (`∏_{i=0}^∞ ℚ`) `SUBRING_OF` `RING_000176` (`T_ω(ℚ)`).
The map sends `q` to the diagonal matrix `diag(q)`, which is upper triangular. -/
@[dart_ring_rel]
theorem RR_145 : SubringOf R_177 R_176 :=
  ⟨RR_145.diagRingHom.codRestrict R_176Sub.toSubring diagEnd_mem, fun _ _ h =>
    RR_145.diagRingHom_injective (congrArg Subtype.val h)⟩

end DartLean
