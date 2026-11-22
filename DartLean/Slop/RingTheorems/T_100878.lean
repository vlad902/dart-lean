module

public import DartLean.Slop.RingTheorems.T_100466
public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.Slop.RingTheorems.T_74

@[expose] public section

universe u

namespace DartLean

/-! # `T_100878` — NI ∧ left serial ⟹ 2-primal

**Proof.**  Own proof; no literature source is known.  Let `R` be NI and left serial, `1 = e₁ + ⋯ + eₙ`
complete orthogonal idempotents with every `R eᵢ` uniserial (`NoethSerial.exists_family_left`),
and `P` a prime ideal.

1. Each corner `T = eᵢ R eᵢ` is a left chain ring: for `a, b ∈ T`, `R a` and `R b` lie in the
   chain `R eᵢ`, and `a = r b` gives `a = (eᵢ r eᵢ) b` (`corner_P_76`).  So `T` is left
   distributive (`T_74`), hence Armendariz (`T_100403`).
2. `T` is NI, since nilpotency of `q ∈ T` is nilpotency of `q` in `R` (`corner_P_33`).
3. If `eᵢ ∉ P`, then `{q ∈ T | q ∈ P}` is a prime ideal of `T` (`isPrimeIdeal_comap`).  So by
   T_100466 (`ArmendarizTwoPrimal.mem_of_isNilpotent`, Armendariz ∧ NI ⟹ nilpotents lie in every
   prime) `eᵢ x eᵢ ∈ P` for every nilpotent `x` of `R`; if `eᵢ ∈ P` this is trivial.
4. For nilpotent `x` and `r ∈ R`, `(x eᵢ) r (x eᵢ) = x (eᵢ (r x) eᵢ) ∈ P`, as `r x` is nilpotent
   (NI).  Primeness gives `x eᵢ ∈ P`, so `x = ∑ x eᵢ ∈ P`.  Hence every nilpotent lies in every
   prime, and an NI ring with this property is 2-primal (`NITwoPrimal.P_34_of_P_33`).

Steps 2–4 prove the general lemma *NI ∧ `1 = ∑ eᵢ` with every corner `eᵢ R eᵢ` Armendariz ⟹
2-primal* (`P_34_of_corners`).
-/

namespace NISerialTwoPrimal

open MulOpposite NoethSerial

variable {R : Type u} [Ring R]

section Corner

variable {e : R} (he : IsIdempotentElem e)

/-- A corner of an NI ring is NI. -/
theorem corner_P_33 (hNI : P_33 R) : P_33 he.Corner := by
  refine ⟨fun a b ha hb => ?_, fun a r ha => ?_, fun a r ha => ?_⟩
  · rw [← DartLean.Corner.isNilpotent_coe_iff] at ha hb ⊢
    exact hNI.1 _ _ ha hb
  · rw [← DartLean.Corner.isNilpotent_coe_iff] at ha ⊢
    exact hNI.2.1 _ r.val ha
  · rw [← DartLean.Corner.isNilpotent_coe_iff] at ha ⊢
    exact hNI.2.2 _ r.val ha

/-- If `R e` is uniserial, the corner `e R e` is a left chain ring. -/
theorem corner_P_76 (hcu : CU e) : P_76.left he.Corner := by
  intro I J
  by_contra hIJ
  simp only [not_or, IsConcreteLE.not_le_iff_exists] at hIJ
  obtain ⟨⟨a, haI, haJ⟩, ⟨b, hbJ, hbI⟩⟩ := hIJ
  rcases hcu a.val b.val (Corner.val_mul he a) (Corner.val_mul he b) with ⟨r, hr⟩ | ⟨r, hr⟩
  · apply haJ
    have : a = Corner.proj he r * b := Subtype.ext (by
      change a.val = e * r * e * b.val
      rw [mul_assoc (e * r), Corner.mul_val, mul_assoc, ← hr, Corner.mul_val])
    rw [this]
    exact J.mul_mem_left _ hbJ
  · apply hbI
    have : b = Corner.proj he r * a := Subtype.ext (by
      change b.val = e * r * e * a.val
      rw [mul_assoc (e * r), Corner.mul_val, mul_assoc, ← hr, Corner.mul_val])
    rw [this]
    exact I.mul_mem_left _ haI

/-- The trace on `e R e` of a prime ideal `P ∌ e` of `R`. -/
def comap (P : TwoSidedIdeal R) : TwoSidedIdeal he.Corner :=
  TwoSidedIdeal.mk' {q | q.val ∈ P} P.zero_mem (fun hx hy => P.add_mem hx hy)
    (fun hx => P.neg_mem hx) (fun {x _} hy => P.mul_mem_left x.val _ hy)
    (fun {_ y} hx => P.mul_mem_right _ y.val hx)

theorem mem_comap {P : TwoSidedIdeal R} {q : he.Corner} : q ∈ comap he P ↔ q.val ∈ P :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- For `e ∉ P`, the trace of a prime `P` on `e R e` is prime. -/
theorem isPrimeIdeal_comap {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) (heP : e ∉ P) :
    IsPrimeIdeal (comap he P) := by
  refine ⟨fun htop => heP ?_, fun a b hab => ?_⟩
  · have : (1 : he.Corner) ∈ comap he P := htop ▸ trivial
    exact (mem_comap he).mp this
  · have hall : ∀ r : R, a.val * r * b.val ∈ P := by
      intro r
      have h := (mem_comap he).mp (hab (Corner.proj he r))
      have heq : (a * Corner.proj he r * b).val = a.val * r * b.val := by
        change a.val * (e * r * e) * b.val = a.val * r * b.val
        rw [← mul_assoc, ← mul_assoc, Corner.val_mul, mul_assoc a.val r e, mul_assoc, mul_assoc,
          Corner.mul_val, mul_assoc]
      rwa [heq] at h
    rcases hP.2 _ _ hall with h | h
    · exact Or.inl ((mem_comap he).mpr h)
    · exact Or.inr ((mem_comap he).mpr h)

/-- **Corner step**: if `R` is NI and `e R e` is Armendariz, then `e x e` lies in every prime
ideal for every nilpotent `x`. -/
theorem mul_mul_mem (hNI : P_33 R) (h155 : P_155 he.Corner) {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) {x : R} (hx : IsNilpotent x) : e * x * e ∈ P := by
  by_cases heP : e ∈ P
  · exact P.mul_mem_right _ _ (P.mul_mem_right _ _ heP)
  have hq : IsNilpotent (Corner.proj he x) := by
    rw [← DartLean.Corner.isNilpotent_coe_iff, Corner.proj_val]
    exact hNI.2.2 _ e (hNI.2.1 x e hx)
  have := ArmendarizTwoPrimal.mem_of_isNilpotent h155 (corner_P_33 he hNI) (comap he P)
    (isPrimeIdeal_comap he hP heP) _ hq
  exact (mem_comap he).mp this

end Corner

/-- **NI ∧ Armendariz corners ⟹ 2-primal**: if `R` is NI and `1 = ∑ eᵢ` (complete orthogonal
idempotents) with every corner `eᵢ R eᵢ` Armendariz, then `R` is 2-primal. -/
theorem P_34_of_corners {κ : Type*} [Fintype κ] {e : κ → R} (hNI : P_33 R)
    (he : CompleteOrthogonalIdempotents e) (h155 : ∀ i, P_155 (he.idem i).Corner) :
    P_34 R := by
  refine NITwoPrimal.P_34_of_P_33 hNI fun P hP x hx => ?_
  have hxi : ∀ i, x * e i ∈ P := by
    intro i
    refine (hP.2 _ _ fun r => ?_).elim id id
    have h := mul_mul_mem (he.idem i) hNI (h155 i) hP (hNI.2.1 x r hx)
    have heq : x * e i * r * (x * e i) = x * (e i * (r * x) * e i) := by
      simp only [mul_assoc]
    rw [heq]
    exact P.mul_mem_left _ _ h
  have : x = ∑ i, x * e i := by rw [← Finset.mul_sum, he.complete, mul_one]
  rw [this]
  exact Finset.sum_induction _ (· ∈ P) (fun _ _ => P.add_mem) P.zero_mem fun i _ => hxi i

/-- **T_100878 core**: NI ∧ left serial ⟹ 2-primal. -/
theorem P_34_of_P_33_of_P_77_left (hNI : P_33 R) (h77 : P_77.left R) : P_34 R := by
  obtain ⟨κ, _, e, he, hcu⟩ := exists_family_left h77
  exact P_34_of_corners hNI he fun i =>
    DistributiveArmendariz.P_155_of_P_104_left (T_74 (corner_P_76 (he.idem i) (hcu i)))

end NISerialTwoPrimal

variable {R : Type u} [Ring R]

/-- **T_100878** (DaRT side codes `0 ∧ 2 ⟹ 0`): *NI ∧ left serial ⟹ 2-primal*. -/
@[dart_ring_theorem]
theorem T_100878 : P_33 R ∧ P_77.left R → P_34 R := fun ⟨hNI, h77⟩ =>
  NISerialTwoPrimal.P_34_of_P_33_of_P_77_left hNI h77

/-- The mirror of **T_100878**: *NI ∧ right serial ⟹ 2-primal*. -/
theorem T_100878_right : P_33 R ∧ P_77.right R → P_34 R := fun ⟨hNI, h77⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_34).mpr
    (T_100878 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_33).mp hNI, h77⟩)

end DartLean
