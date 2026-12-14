module

public import DartLean.Slop.Distributive.DualSemiperfect
public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.RingProperties.P_26.Def

/-! # Idempotent lifting in a distributive dual ring

The local-factor kernels separate distinct maximal left ideals. For a fixed maximal
ideal `M`, the elements `d` for which some `c ∉ M` vanishes in all factors over maximal
ideals avoiding `d` form a left ideal. Products of witnesses give closure under addition,
so maximality packages the finite gluing argument. The two support ideals associated
to a residue idempotent and its complement then give a decomposition of `1`.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

private abbrev MaxLeftIdeal (R : Type*) [Ring R] := {M : Ideal R // M.IsMaximal}

private theorem mem_or_mem_of_mul_mem (hqd : P_96.left R) (M : MaxLeftIdeal R)
    {a b : R} (hab : a * b ∈ M.val) : a ∈ M.val ∨ b ∈ M.val :=
  DuoDistributive.mem_or_mem_of_isMaximal M.property (hqd M.val M.property) hab

private theorem support_not_le (hqd : P_96.left R) (C : MaxLeftIdeal R → Ideal R)
    (hC : ∀ M, (C M).IsTwoSided)
    (hsep : ∀ M N : MaxLeftIdeal R, M ≠ N →
      ∃ d ∉ N.val, ∃ c ∉ M.val, ∀ P, d ∉ P.val → c ∈ C P)
    {a : R} (M : MaxLeftIdeal R) (ha : a ∉ M.val) :
    ¬ (⨅ N : {N : MaxLeftIdeal R // a ∈ N.val}, C N.val) ≤ M.val := by
  let V : Ideal R := {
    carrier := {d | ∃ c ∉ M.val, ∀ P : MaxLeftIdeal R, d ∉ P.val → c ∈ C P}
    zero_mem' := ⟨1, (Ideal.ne_top_iff_one _).mp M.property.ne_top,
      fun P h => (h P.val.zero_mem).elim⟩
    add_mem' := by
      rintro d e ⟨c, hc, hcd⟩ ⟨b, hb, hbe⟩
      refine ⟨c * b, fun h => (mem_or_mem_of_mul_mem hqd M h).elim hc hb, fun P h => ?_⟩
      by_cases hdP : d ∈ P.val
      · exact (C P).mul_mem_left c (hbe P fun he => h (P.val.add_mem hdP he))
      · let := hC P
        exact (C P).mul_mem_right b (hcd P hdP)
    smul_mem' r d := by
      rintro ⟨c, hc, hcd⟩
      exact ⟨c, hc, fun P h => hcd P fun hdP => h (P.val.mul_mem_left r hdP)⟩ }
  have htop : V ⊔ Ideal.span {a} = ⊤ := by
    by_contra hn
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
    let N : MaxLeftIdeal R := ⟨P, hP⟩
    have haN : a ∈ N.val := hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self a))
    have hMN : M ≠ N := fun h => ha (h ▸ haN)
    obtain ⟨d, hdN, c, hcM, hc⟩ := hsep M N hMN
    exact hdN (hle (Submodule.mem_sup_left (show d ∈ V from ⟨c, hcM, hc⟩)))
  obtain ⟨d, hdV, x, hx, hdx⟩ := Submodule.mem_sup.mp
    (htop ▸ Submodule.mem_top (x := (1 : R)))
  obtain ⟨c, hcM, hc⟩ := hdV
  intro hle
  refine hcM (hle ((Submodule.mem_iInf _).mpr fun N => hc N.val fun hdN => ?_))
  exact (Ideal.ne_top_iff_one _).mp N.val.property.ne_top
    (hdx ▸ N.val.val.add_mem hdN ((Ideal.span_singleton_le_iff_mem _).mpr N.property hx))

/-- A left quasi-duo, left dual ring lifts idempotents modulo the radical if disjoint
principal left ideals admit complementary left multipliers annihilating the generators. -/
theorem DistributiveDual.liftRad_of_split (hqd : P_96.left R) (hdual : P_91.left R)
    (hsplit : ∀ {x y : R}, Disjoint (Ideal.span {x}) (Ideal.span {y}) →
      ∃ d : R, d * x = 0 ∧ (1 - d) * y = 0) : P_26 R := by
  intro e' he'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e'
  obtain ⟨C, hC, hle, hfaithful, hsep⟩ :=
    DistributiveDual.exists_separating_local_kernels hqd hdual hsplit
  let I (x : R) : Ideal R := ⨅ M : {M : MaxLeftIdeal R // x ∈ M.val}, C M.val
  have hmem {x y : R} (hy : y ∈ I x) (M : MaxLeftIdeal R) (hx : x ∈ M.val) :
      y ∈ C M := (Submodule.mem_iInf _).mp hy ⟨M, hx⟩
  have hj : a * (1 - a) ∈ Ring.jacobson R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, he'.eq, sub_self]
  have hcases (M : MaxLeftIdeal R) : a ∈ M.val ∨ 1 - a ∈ M.val := by
    let := M.property
    exact mem_or_mem_of_mul_mem hqd M (Ring.jacobson_le_of_isMaximal M.val hj)
  have htop : I a ⊔ I (1 - a) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hsup⟩ := Ideal.exists_le_maximal _ h
    have hn (x : R) (hx : I x ≤ M) : x ∈ M := by
      by_contra hx'
      exact support_not_le hqd C hC hsep ⟨M, hM⟩ hx' hx
    exact (Ideal.ne_top_iff_one _).mp hM.ne_top (by
      simpa using M.add_mem (hn _ (le_sup_right.trans hsup)) (hn _ (le_sup_left.trans hsup)))
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp
    (htop ▸ Submodule.mem_top (x := (1 : R)))
  have hef0 : e * f = 0 := hfaithful _ fun M => by
    rcases hcases M with ha | hb
    · let := hC M
      exact (C M).mul_mem_right f (hmem he M ha)
    · exact (C M).mul_mem_left e (hmem hf M hb)
  refine ⟨e, ?_, Ideal.Quotient.eq.mpr ?_⟩
  · change e * e = e
    calc
      e * e = e * (e + f) := by rw [mul_add, hef0, add_zero]
      _ = e := by rw [hef, mul_one]
  · rw [Ring.jacobson_eq_sInf_isMaximal]
    refine Submodule.mem_sInf.mpr fun M hM => ?_
    rcases hcases ⟨M, hM⟩ with ha | hb
    · exact M.sub_mem (hle ⟨M, hM⟩ (hmem he ⟨M, hM⟩ ha)) ha
    · have h : e - a = (1 - a) - f := by rw [← hef]; abel
      exact h ▸ M.sub_mem hb (hle ⟨M, hM⟩ (hmem hf ⟨M, hM⟩ hb))

/-- In a left distributive, left dual ring, idempotents lift modulo the Jacobson radical. -/
@[dart_ring_theorem]
theorem T_102204 : P_104.left R ∧ P_91.left R → P_26 R := fun ⟨hd, hdual⟩ =>
  DistributiveDual.liftRad_of_split (DistributiveQuasiDuo.P_96_left_of_P_104_left hd) hdual
    (DistributiveUniform.exists_mul_eq_zero_of_disjoint hd)

/-- Right-handed form of `T_102204`. -/
theorem T_102204_right : P_104.right R ∧ P_91.right R → P_26 R :=
  fun h => (SymmetricRingProperty.symmetric_iff R P_26).mpr (T_102204 (R := Rᵐᵒᵖ) h)

end DartLean
