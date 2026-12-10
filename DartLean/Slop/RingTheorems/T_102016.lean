module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.ChainConditions.JonahACCP
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.CSContinuous.Continuous

@[expose] public section

namespace DartLean

/-! # Semilocal left continuous right semi-Noetherian rings satisfy right ACCP

In the radical quotient of the union of an ascending chain of cyclic right ideals,
the cyclic images have length bounded by the length of the Jacobson quotient,
as in the short proof of D. Jonah's principal ideal chain theorem
(Math. Z. **113** (1970), 106–112), and hence stabilize. A left multiplier
annihilating a sufficiently late stage then sends the union to a radical-full ideal.
Right semi-Noetherianity forces that ideal to be zero. Thus the left annihilators
stabilize. Conditions C1 and C2 of left continuity extend the inverse of an
injective multiplier from its essential summand hull, so comparable principal
right ideals with equal left annihilators are equal.

No source for the exact implication was found in the references on continuous rings
and on principal ideal chain conditions.
-/

universe u

variable {R : Type u} [Ring R]

open MulOpposite

/-- When right multiplication by `d` is injective on `R b`, left continuity supplies
a right multiplier inverting it on `R b`. -/
private theorem exists_mul_mul_eq_of_kernel (hcont : P_92.left R) {b d : R}
    (hker : ∀ x : R, x * (b * d) = 0 → x * b = 0) : ∃ t : R, b * d * t = b := by
  obtain ⟨D, hD, hess⟩ := hcont.1 (Ideal.span {b})
  let f : D →ₗ[R] R := (LinearMap.mulRight R d).domRestrict D
  have hdis : (D ⊓ leftAnnihilator {d} : Submodule R R) = ⊥ := by
    by_contra hn
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp
      (hess.2 _ inf_le_left hn)
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy.1
    exact hy0 (hker x (by rw [← mul_assoc]; exact mem_leftAnnihilator_singleton.mp hy.2.2))
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ hxd
    apply Subtype.ext
    have hm : x ∈ (D ⊓ leftAnnihilator {d} : Submodule R R) :=
      ⟨hx, mem_leftAnnihilator_singleton.mpr hxd⟩
    rwa [hdis, Submodule.mem_bot] at hm
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨C, hC⟩ := hcont.2 (LinearMap.range f) D hD ⟨e.symm⟩
  let π := (LinearMap.range f).projectionOnto C hC
  let g : R →ₗ[R] R := D.subtype ∘ₗ e.symm.toLinearMap ∘ₗ π
  let y : D := ⟨b, hess.le (Ideal.mem_span_singleton_self b)⟩
  have hg : g (b * d) = b := by
    change (g ((LinearMap.range f).subtype (e y))) = y
    simp [g, π]
  refine ⟨g 1, ?_⟩
  calc b * d * g 1 = g ((b * d) • (1 : R)) := (g.map_smul _ _).symm
    _ = b := by simpa [smul_eq_mul] using hg

/-- In a right continuous ring, a left principal ideal inclusion reverses strictly under
the right annihilator. -/
private theorem span_singleton_eq_of_mul_eq_zero (hcont : P_92.right R) {a b : R}
    (hle : Ideal.span {a} ≤ Ideal.span {b})
    (hker : ∀ x : R, a * x = 0 → b * x = 0) : Ideal.span {a} = Ideal.span {b} := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self a))
  have hker' (x : Rᵐᵒᵖ) (hx : x * (op b * op d) = 0) : x * op b = 0 :=
    unop_injective (hker (unop x) (by simpa only [unop_mul, unop_op, unop_zero, mul_assoc] using congrArg unop hx))
  obtain ⟨t, ht⟩ := exists_mul_mul_eq_of_kernel hcont hker'
  apply le_antisymm hle
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_span_singleton'.mpr ⟨unop t, by simpa only [unop_mul, unop_op] using congrArg unop ht⟩

/-- The chain of cyclic images in the quotient of its union by the radical multiple
reaches the image of the whole union at a finite stage. -/
private theorem exists_stage_le_sup_jacobson_smul
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (I : ℕ →o {I : Ideal R // I.IsPrincipal}) :
    ∃ n, (⨆ i, (I i).val) ≤ (I n).val ⊔ Ring.jacobson R • (⨆ i, (I i).val) := by
  let N : Ideal R := ⨆ i, (I i).val
  let K : Ideal R := Ring.jacobson R • N
  let c : ℕ →o Submodule R (R ⧸ K) :=
    ⟨fun n => Submodule.map K.mkQ (I n).val, fun _ _ hnm => Submodule.map_mono (I.monotone hnm)⟩
  have hfinite : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤ := by
    have hlength := length_quotient_jacobson_smul_top_ne_top hss
    rwa [jacobson_smul_top_eq] at hlength
  let B := (Module.length R (R ⧸ Ring.jacobson R)).toNat
  have hbound (n : ℕ) : Module.length R (c n) ≤ (B : ℕ∞) := by
    obtain ⟨x, hx⟩ := (I n).property
    have hxN : x ∈ N := le_iSup (fun i => (I i).val) n (hx ▸ Ideal.mem_span_singleton_self x)
    change Module.length R (Submodule.map K.mkQ (I n).val) ≤ (B : ℕ∞)
    rw [hx, Submodule.map_span, Set.image_singleton, ENat.natCast_toNat hfinite]
    exact length_span_singleton_le _ fun j hj => by
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hj hxN
  obtain ⟨n, hn⟩ := exists_forall_eq_of_length_le c B hbound
  have hQ : Submodule.map K.mkQ N ≤ c n := by
    change Submodule.map K.mkQ (⨆ i, (I i).val) ≤ c n
    rw [Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rcases le_total i n with hi | hi
    · exact c.monotone hi
    · exact (hn i hi).le
  refine ⟨n, ?_⟩
  change N ≤ (I n).val ⊔ K
  have hcomap := Submodule.map_le_iff_le_comap.mp hQ
  change N ≤ Submodule.comap K.mkQ (Submodule.map K.mkQ (I n).val) at hcomap
  simpa only [Submodule.comap_map_mkQ, sup_comm] using hcomap

/-- Semilocal right continuous left semi-Noetherian rings satisfy left ACCP. -/
theorem T_102016_left : P_24 R ∧ P_92.right R ∧ P_176.left R → P_88.left R := by
  rintro ⟨hsemi, hcont, hnoeth⟩
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr hsemi
  change WellFoundedGT {I : Ideal R // I.IsPrincipal}
  refine wellFoundedGT_of_forall_exists_succ_le fun I => ?_
  let N : Ideal R := ⨆ i, (I i).val
  obtain ⟨n, hn⟩ := exists_stage_le_sup_jacobson_smul hss I
  obtain ⟨a, ha⟩ := (I n).property
  obtain ⟨b, hb⟩ := (I (n + 1)).property
  have hle : Ideal.span {a} ≤ Ideal.span {b} := by
    change (R ∙ a) ≤ (R ∙ b)
    rw [← ha, ← hb]
    exact I.monotone (Nat.le_succ n)
  have heq : Ideal.span {a} = Ideal.span {b} :=
    span_singleton_eq_of_mul_eq_zero hcont hle fun x hx => by
      let f : R →ₗ[R] R := LinearMap.mulRight R x
      have ha0 : Submodule.map f (I n).val = ⊥ := by
        rw [ha, Submodule.map_span, Set.image_singleton]
        exact Submodule.span_singleton_eq_bot.mpr hx
      have hmap : Submodule.map f N ≤ Ring.jacobson R * Submodule.map f N := by
        have h := Submodule.map_mono (f := f) hn
        rw [Submodule.map_sup, Submodule.map_smul'', ha0, bot_sup_eq] at h
        exact h
      have hz := SemiNoetherianRadical.eq_bot_of_le_jacobson_mul hnoeth hmap
      have hbN : b ∈ N := le_iSup (fun i => (I i).val) (n + 1) (hb ▸ Ideal.mem_span_singleton_self b)
      exact (Submodule.mem_bot R).mp (hz ▸ Submodule.mem_map_of_mem hbN)
  exact ⟨n, hb.trans (heq.symm.trans ha.symm) |>.le⟩

/-- Semilocal left continuous right semi-Noetherian rings satisfy right ACCP. -/
@[dart_ring_theorem]
theorem T_102016 : P_24 R ∧ P_92.left R ∧ P_176.right R → P_88.right R :=
  fun ⟨hsemi, hcont, hnoeth⟩ => T_102016_left (R := Rᵐᵒᵖ)
    ⟨P_24.symmetric hsemi, (RingProperty.left_iff_right_op R).mp hcont, hnoeth⟩

end DartLean
