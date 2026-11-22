module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.TrivSqZeroExtMap
public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Rings.R_206.Def

@[expose] public section

namespace DartLean

namespace RR_206

/-- `ℤ × ℤ → ℤ × ZMod 2`, keeping the first factor and reducing the second mod `2`; the diagonal
ring map underlying the quotient `Γ_2(ℤ) ↠ R_30`. -/
def ρ : (ℤ × ℤ) →+* (ℤ × ZMod 2) := RingHom.prodMap (RingHom.id ℤ) (Int.castRingHom (ZMod 2))

theorem ρ_surjective : Function.Surjective ρ :=
  Function.Surjective.prodMap Function.surjective_id ZMod.intCast_surjective

/-- `R_206N = ℤ × ℤ → TriBimod ℤ (ZMod 2) R_30N`, keeping only the first coordinate (mod `2`); the
off-diagonal part of the quotient `Γ_2(ℤ) ↠ R_30`. -/
noncomputable def β : R_206N →+ TriBimod ℤ (ZMod 2) R_30N where
  toFun v := TriBimod.of (R_30N.of ((v : R_206N).1 : ZMod 2))
  map_zero' := rfl
  map_add' v w := by
    have h : (v + w : R_206N).1 = v.1 + w.1 := rfl
    change TriBimod.of (R_30N.of ((v + w : R_206N).1 : ZMod 2))
      = TriBimod.of (R_30N.of ((v : R_206N).1 : ZMod 2))
        + TriBimod.of (R_30N.of ((w : R_206N).1 : ZMod 2))
    rw [h]
    push_cast
    rfl

theorem β_surjective : Function.Surjective β := fun q => by
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (R_30N.val (TriBimod.val q))
  refine ⟨R_206N.of (n, 0), ?_⟩
  change TriBimod.of (R_30N.of ((R_206N.of (n, 0) : R_206N).1 : ZMod 2)) = q
  have h : (R_206N.of (n, 0) : R_206N).1 = n := rfl
  rw [h, hn]
  change TriBimod.of (R_30N.of (R_30N.val (TriBimod.val q))) = q
  rw [R_30N.of_val, TriBimod.of_val]

theorem β_smul_left (p : ℤ × ℤ) (v : R_206N) : β (p • v) = ρ p • β v := by
  have h1 : (p • v : R_206N).1 = p.1 * v.1 := rfl
  change TriBimod.of (R_30N.of ((p • v : R_206N).1 : ZMod 2))
    = ρ p • TriBimod.of (R_30N.of ((v : R_206N).1 : ZMod 2))
  rw [TriBimod.smul_def, h1]
  have hρ1 : (ρ p).1 = p.1 := rfl
  rw [hρ1]
  have hcast : ((p.1 * v.1 : ℤ) : ZMod 2) = p.1 • ((v.1 : ℤ) : ZMod 2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  change TriBimod.of (R_30N.of (((p.1 * v.1 : ℤ) : ZMod 2)))
    = TriBimod.of (p.1 • R_30N.of ((v.1 : ℤ) : ZMod 2))
  rw [hcast]
  rfl

theorem β_smul_right (p : ℤ × ℤ) (v : R_206N) :
    β ((MulOpposite.op p : (ℤ × ℤ)ᵐᵒᵖ) • v)
      = (MulOpposite.op (ρ p) : (ℤ × ZMod 2)ᵐᵒᵖ) • β v := by
  have h1 : ((MulOpposite.op p : (ℤ × ℤ)ᵐᵒᵖ) • v : R_206N).1 = p.2 * v.1 := rfl
  change TriBimod.of (R_30N.of (((MulOpposite.op p : (ℤ × ℤ)ᵐᵒᵖ) • v : R_206N).1 : ZMod 2))
    = (MulOpposite.op (ρ p) : (ℤ × ZMod 2)ᵐᵒᵖ) • TriBimod.of (R_30N.of ((v : R_206N).1 : ZMod 2))
  rw [TriBimod.op_smul_def, h1]
  change TriBimod.of (R_30N.of (((p.2 * v.1 : ℤ) : ZMod 2)))
    = (MulOpposite.op (p.2 : ZMod 2) : (ZMod 2)ᵐᵒᵖ) • TriBimod.of (R_30N.of ((v.1 : ℤ) : ZMod 2))
  have hcast : ((p.2 * v.1 : ℤ) : ZMod 2) = ((v.1 : ℤ) : ZMod 2) * (p.2 : ZMod 2) := by
    push_cast; ring
  rw [hcast]
  rfl

end RR_206

/-- `RINGRELATION_000206`: `RING_000030` (right-not-left nonsingular ring
`[[ℤ, ℤ/2], [0, ℤ/2]]`) `IMAGE_OF` `RING_000206` (Kronecker algebra `Γ_2(ℤ) = [[ℤ, ℤ×ℤ], [0, ℤ]]`),
via the diagonal reduction `ℤ×ℤ → ℤ×ZMod 2` and the off-diagonal projection `ℤ×ℤ → ZMod 2` onto the
first coordinate mod `2`. -/
@[dart_ring_rel]
theorem RR_206 : ImageOf R_30 R_206 :=
  ⟨TrivSqZeroExtMapOfRingHom RR_206.ρ RR_206.β RR_206.β_smul_left RR_206.β_smul_right,
    TrivSqZeroExtMapOfRingHom_surjective _ _ _ _ RR_206.ρ_surjective RR_206.β_surjective⟩

end DartLean
