module

public import DartLean.Slop.QuasiFrobenius.ACCAnnKaschHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101208` — semilocal ∧ ACC on left annihilators ∧ right P-injective ⟹ left Kasch

No literature source states it
(cf. Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003); the proof
combines standard results.

Proof (`SemilocalKasch.P_81_left_of_P_24_of_P_95_right`):
1. Right P-injective ⟹ `Z_r = J` (Nicholson–Yousif, Theorem 5.14, on `Rᵐᵒᵖ`).
2. ACC on left annihilators ∧ `J ⊆ Z_r` ⟹ `r(J)` is essential as a right ideal
   (`ACCAnnKasch.exists_jacobson_mul_eq_zero`).
3. Let `m` be a maximal left ideal.  `R / J` is semisimple, so `m / J` has a complement `C`; write
   `1 = f + ē` with `f ∈ m / J`, `ē ∈ C`.  Then `(m / J) ē = 0` and `ē ≠ 0`, i.e. a lift `e` has
   `m e ⊆ J` and `e ∉ J` (`SemilocalKasch.exists_not_mem_jacobson_mul_mem`).
4. `m (e · r(J)) = 0`.  If `e · r(J) = 0` then `r(e) ⊇ r(J)` is essential, so `e ∈ Z_r = J`, a
   contradiction.  Hence `r(m) ≠ 0` for every maximal left ideal `m`, which is left Kasch.

Only "`R / J` is left Kasch" is used from semilocality (not a DaRT property). -/

namespace SemilocalKasch

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Semilocal rings**: for every maximal left ideal `m` there is `e ∉ J` with `m e ⊆ J`
(i.e. `m / J` has nonzero right annihilator in the semisimple ring `R / J`). -/
theorem exists_not_mem_jacobson_mul_mem (h24 : P_24 R) {m : Ideal R} (hm : m.IsMaximal) :
    ∃ e : R, e ∉ Ring.jacobson R ∧ ∀ x ∈ m, x * e ∈ Ring.jacobson R := by
  set J := Ring.jacobson R with hJ
  have hart : IsArtinianRing (R ⧸ J) := h24
  have hss : IsSemisimpleRing (R ⧸ J) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hJm : J ≤ m := by
    rw [hJ, Ring.jacobson_eq_sInf_isMaximal]
    exact sInf_le hm
  let π := Ideal.Quotient.mk J
  let m' : Ideal (R ⧸ J) := Ideal.map π m
  obtain ⟨C, hC⟩ := exists_isCompl m'
  have h1 : (1 : R ⧸ J) ∈ m' ⊔ C := by rw [hC.sup_eq_top]; trivial
  obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp h1
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ⟨e, fun heJ => ?_, fun x hx => ?_⟩
  · have he0 : π e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr heJ
    rw [he0, add_zero] at hfg
    rw [hfg] at hf
    obtain ⟨x, hx, hx1⟩ :=
      (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hf
    have h1x : 1 - x ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      change 1 - π x = 0
      rw [hx1, sub_self]
    refine hm.ne_top ((Ideal.eq_top_iff_one m).mpr ?_)
    simpa using m.add_mem hx (hJm h1x)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    change π x * π e = 0
    have hxm : π x ∈ m' := Ideal.mem_map_of_mem _ hx
    have hCm : π x * π e ∈ C := C.smul_mem _ hg
    have hsplit : π x * π e = π x - π x * f := by
      rw [eq_sub_iff_add_eq, ← mul_add, add_comm (π e), hfg, mul_one]
    have hm' : π x * π e ∈ m' := by
      rw [hsplit]
      exact m'.sub_mem hxm (m'.mul_mem_left _ hf)
    have hmem : π x * π e ∈ m' ⊓ C := ⟨hm', hCm⟩
    rw [hC.inf_eq_bot] at hmem
    simpa using hmem

/-- **Semilocal ∧ ACC on left annihilators ∧ right P-injective ⟹ left Kasch.** -/
theorem P_81_left_of_P_24_of_P_95_right (h24 : P_24 R) (h89 : P_89.left R)
    (h95 : P_95.right R) : P_81.left R := by
  have hJZ : ∀ A ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {A}) :=
    fun _ hA => isEssential_leftAnnihilator_of_mem_jacobson_of_pInjective (R := Rᵐᵒᵖ) h95 hA
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨e, heJ, hme⟩ := exists_not_mem_jacobson_mul_mem h24 hm
  by_contra hcon
  push Not at hcon
  refine heJ ?_
  have hess : IsEssential (leftAnnihilator {op e} : Ideal Rᵐᵒᵖ) := by
    intro K hK
    obtain ⟨A, hAK, hA0⟩ := (Submodule.ne_bot_iff K).mp hK
    obtain ⟨c, hc0, ⟨t, hct⟩, hJc⟩ :=
      ACCAnnKasch.exists_jacobson_mul_eq_zero h89 hJZ (a := A.unop) (by simpa using hA0)
    have hec : e * c = 0 := by
      by_contra hne
      obtain ⟨x, hx, hxc⟩ := hcon (e * c) hne
      exact hxc (by rw [← mul_assoc]; exact hJc _ (hme x hx))
    refine (Submodule.ne_bot_iff _).mpr ⟨op c, ⟨?_, ?_⟩, by simpa using hc0⟩
    · exact mem_leftAnnihilator_singleton.mpr (by rw [← op_mul, hec, op_zero])
    · have hc : op c = op t * A := by rw [hct, op_mul, op_unop]
      rw [hc]
      exact K.smul_mem _ hAK
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp
    (mem_jacobson_of_isEssential_leftAnnihilator_pInjective (R := Rᵐᵒᵖ) h95 hess)

end SemilocalKasch

variable {R : Type u} [Ring R]

/-- **T_101208**: semilocal ∧ ACC on left annihilators ∧ right P-injective ⟹ left Kasch. -/
@[dart_ring_theorem]
theorem T_101208 : P_24 R ∧ P_89.left R ∧ P_95.right R → P_81.left R := fun ⟨h24, h89, h95⟩ =>
  SemilocalKasch.P_81_left_of_P_24_of_P_95_right h24 h89 h95

/-- Mirror of `T_101208`: semilocal ∧ ACC on right annihilators ∧ left P-injective ⟹ right
Kasch. -/
theorem T_101208_right : P_24 R ∧ P_89.right R ∧ P_95.left R → P_81.right R :=
  fun ⟨h24, h89, h95⟩ => T_101208 (R := Rᵐᵒᵖ)
    ⟨P_24.symmetric h24, h89, (RingProperty.left_iff_right_op R).mp h95⟩

end DartLean
