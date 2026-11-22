module

public import DartLean.Slop.RingTheorems.T_101051
public import DartLean.Slop.CSContinuous.DualKaschQuasiContinuous
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.Annihilators.ArmendarizAbelian
public import DartLean.Slop.Divisibility.PIRSerial

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_101052` — Armendariz ∧ left dual ∧ right Kasch ⟹ left serial

**Proof.**
1. Left dual ∧ right Kasch ⟹ semiperfect (T_100168,
   `DualKasch.P_25_P_101_left_of_P_91_left_of_P_81_right`), so `1 = e₁ + ⋯ + eₙ` for orthogonal
   local idempotents `eᵢ`.  Armendariz rings are Abelian (`P155.commute_of_P_155`, DaRT
   `LOG_000576`), so every `eᵢ` is central.
2. Fix `e = eᵢ`.  The right ideal `T₀ = {t | e t ∈ J}` is proper (`e ∉ J`); right Kasch gives
   `s ≠ 0` with `s T₀ = 0`.  As `1 - e ∈ T₀`, `s = s e ∈ R e`.  If `0 ≠ L ≤ R e` is a left ideal
   and `L y = 0`, then `e y ∈ J`: otherwise `e y` is invertible in the local corner `e R e`, and
   `0 ≠ x ∈ L` gives `x = x e = x (e y) b = (x y) b = 0`.  So `s` kills `r(L)` and left duality
   puts `s ∈ L`.  Hence any two nonzero left ideals inside `R e` meet (in `s`).
3. `ArmendarizDual.le_total_of_uniform` (from `T_101051`) with `M = R e` makes the left ideals
   inside `R e` a chain, and `R = ⨁ R eᵢ` is left serial.

The argument does not pass to the factor rings `eᵢ R`: step 2 works inside `R`.

**Citation.**  None: own proof; not stated in the literature on Armendariz dual rings.
-/

namespace ArmendarizDual

variable {R : Type u} [Ring R]

/-- In a left dual, right Kasch ring, for a central local idempotent `e` there is `s ≠ 0` lying in
every nonzero left ideal inside `R e`. -/
theorem exists_mem_of_local (h91 : P_91.left R) (h81 : P_81.right R) {e : R}
    (he : IsLocalIdempotent e) (hcen : ∀ r : R, e * r = r * e) :
    ∃ s : R, s ≠ 0 ∧ ∀ L : Ideal R, L ≤ Ideal.span {e} → L ≠ ⊥ → s ∈ L := by
  have hidem := he.isIdempotentElem
  let T₀ : Ideal Rᵐᵒᵖ :=
    { carrier := {t | e * t.unop ∈ Ring.jacobson R}
      add_mem' := by
        rintro a b ha hb
        simpa [mul_add] using Ideal.add_mem _ ha hb
      zero_mem' := by simp
      smul_mem' := by
        rintro c a ha
        simpa [smul_eq_mul, ← mul_assoc] using Ideal.mul_mem_right c.unop _ ha }
  have hT₀ : T₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rᵐᵒᵖ) ∈ T₀ := htop ▸ Submodule.mem_top
    exact he.not_mem_jacobson (by simpa [T₀] using h1)
  obtain ⟨T, hTmax, hT₀T⟩ := Ideal.exists_le_maximal T₀ hT₀
  have h81' : P_81.left Rᵐᵒᵖ := h81
  obtain ⟨y, hy0, hyT⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81' hTmax
  have hs : ∀ t : R, e * t ∈ Ring.jacobson R → y.unop * t = 0 := fun t ht => by
    simpa using congrArg unop (hyT (op t) (hT₀T (by simpa [T₀] using ht)))
  have hse : y.unop * e = y.unop := by
    have := hs (1 - e) (by rw [mul_sub, mul_one, hidem.eq, sub_self]; exact zero_mem _)
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  refine ⟨y.unop, fun h => hy0 (by simpa using congrArg op h), fun L hL hL0 => ?_⟩
  refine mem_of_dual h91 L fun z hz => hs z ?_
  by_contra hez
  obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hL0
  have hxe : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hidem).mp (hL hxL)
  have hcorner : e * (e * z) = e * z := by rw [← mul_assoc, hidem.eq]
  have hcorner' : e * z * e = e * z := by rw [mul_assoc, ← hcen z, ← mul_assoc, hidem.eq]
  obtain ⟨b, -, -, hab, -⟩ :=
    (he.mem_jacobson_or_isUnit (e * z) hcorner hcorner').resolve_left hez
  apply hx0
  calc x = x * e := hxe.symm
    _ = x * (e * z * b) := by rw [hab]
    _ = (x * e) * z * b := by noncomm_ring
    _ = 0 := by rw [hxe, hz x hxL, zero_mul]

/-- **Armendariz ∧ left dual ∧ right Kasch ⟹ left serial.** -/
theorem P_77_left (h155 : P_155 R) (h91 : P_91.left R) (h81 : P_81.right R) : P_77.left R := by
  have h25 := (DualKasch.P_25_P_101_left_of_P_91_left_of_P_81_right h91 h81).1
  obtain ⟨n, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  refine PIRSerial.P_77_left_of_completeOrthogonalIdempotents hc fun i N N' hN hN' => ?_
  have hidem := (hloc i).isIdempotentElem
  have hcen : ∀ r : R, ε i * r = r * ε i := fun r => P155.commute_of_P_155 h155 hidem r
  obtain ⟨s, hs0, hs⟩ := exists_mem_of_local h91 h81 (hloc i) hcen
  have hmem : ∀ x : R, x ∈ Ideal.span {ε i} ↔ x * ε i = x := fun x =>
    TauCeti.mem_span_singleton_iff_mul_eq_self hidem
  refine le_total_of_uniform h155 h91 (fun a ha r => ?_) (fun K K' hK hK' hK0 hK'0 => ?_) hN hN'
  · rw [hmem] at ha ⊢
    rw [mul_assoc, ← hcen r, ← mul_assoc, ha]
  · exact (Submodule.ne_bot_iff _).mpr ⟨s, ⟨hs K hK hK0, hs K' hK' hK'0⟩, hs0⟩

end ArmendarizDual

variable {R : Type u} [Ring R]

/-- **T_101052**: Armendariz ∧ left dual ∧ right Kasch ⟹ left serial. -/
@[dart_ring_theorem]
theorem T_101052 : P_155 R ∧ P_91.left R ∧ P_81.right R → P_77.left R :=
  fun ⟨h155, h91, h81⟩ => ArmendarizDual.P_77_left h155 h91 h81

/-- Mirror of `T_101052`: Armendariz ∧ right dual ∧ left Kasch ⟹ right serial. -/
theorem T_101052_right : P_155 R ∧ P_91.right R ∧ P_81.left R → P_77.right R :=
  fun ⟨h155, h91, h81⟩ => T_101052 (R := Rᵐᵒᵖ)
    ⟨P_155.symmetric h155, h91, (RingProperty.left_iff_right_op R).mp h81⟩

end DartLean
