module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Radicals.CampsDicksWF
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Injectivity.PInjectiveArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101374` — semilocal ∧ nil radical ∧ ACC annihilator (R) ⟹ essential socle (R)

**Proof** (stated and proved here in the left-handed mirror: ACC on *left* annihilators gives an
essential *left* socle; the DaRT orientation is obtained on `Rᵐᵒᵖ`).  Let `J = J(R)` be nil, `R ⧸ J`
semisimple, and let `R` have ACC on left annihilators.

1. *`J` lies in the prime radical* (Herstein–Small, *Nil rings satisfying certain chain
   conditions*, Canad. J. Math. 16 (1964) 771–776, Lemma 1).  Let `P` be a prime ideal with
   `J ⊄ P`; pick `a ∈ J ∖ P` with `l(a)` maximal among `{l(z) : z ∈ J ∖ P}`.  For `y ∈ R` put
   `b = a y`.  If `b² ∉ P` then `l(b²) = l(a)` by maximality, so `r b² = 0 ⟹ r b = 0`; `b` is
   nilpotent, hence `b = 0`, a contradiction.  So `(a y)² ∈ P` for every `y`, and expanding
   `(a (y + 1))²` gives `a y a ∈ P`, i.e. `a R a ⊆ P`, so `a ∈ P`.
2. *DCC on right annihilators* (equivalent to ACC on left annihilators) gives a finite `F ⊆ J` with
   `r(F) = r(J)`.  By step 1 and Levitzki's theorem (the prime radical is locally nilpotent),
   `F^q = 0` for some `q`.
3. For `x ≠ 0` let `i` be maximal with `F^i x ≠ 0` and pick `w ∈ F^i` with `w x ≠ 0`; then
   `F w x = 0`, so `0 ≠ w x ∈ R x ∩ r(J)`.
4. Over a semilocal ring `r(J) = Soc(_R R)` (`socle_eq_jacobsonTorsion`).  So the left socle is
   essential.

Step 1 uses the prime radical in place of Herstein–Small's Corollary (Levitzki radical).  No
published source is known.
-/

namespace SemilocalNilAccSocle

open MulOpposite Pointwise

variable {A : Type u} [Ring A]

/-- **Herstein–Small 1964, Lemma 1** (prime-ideal form): with ACC on left annihilators, a nil set
closed under right multiplication lies in the prime radical. -/
theorem mem_primeRadical_of_nil (h89 : P_89.left A) {N : Set A}
    (hN : ∀ a ∈ N, ∀ y : A, a * y ∈ N) (hnil : ∀ a ∈ N, IsNilpotent a) :
    ∀ a ∈ N, a ∈ primeRadical A := by
  intro a₀ ha₀
  refine mem_primeRadical.mpr fun P hP => ?_
  by_contra ha₀P
  obtain ⟨a, ⟨haN, haP⟩, hmin⟩ :=
    (CampsDicks.wellFounded_lAnn_gt h89).has_min {z | z ∈ N ∧ z ∉ P} ⟨a₀, ha₀, ha₀P⟩
  have hsq : ∀ y : A, (a * y) * (a * y) ∈ P := by
    intro y
    by_contra hb
    set b := a * y with hbdef
    have hbbN : b * b ∈ N := by
      have := hN a haN (y * b)
      rwa [← mul_assoc] at this
    have hle : CampsDicks.lAnn a ≤ CampsDicks.lAnn (b * b) := fun r hr => by
      rw [CampsDicks.mem_lAnn] at hr ⊢
      rw [hbdef, show r * (a * y * (a * y)) = r * a * (y * (a * y)) by noncomm_ring, hr, zero_mul]
    have heq : CampsDicks.lAnn a = CampsDicks.lAnn (b * b) :=
      hle.lt_or_eq.resolve_left (hmin _ ⟨hbbN, hb⟩)
    have hb0 : b = 0 := FisherNil.eq_zero_of_leftAnn (hnil b (hN a haN y)) fun r hr => by
      have : r ∈ CampsDicks.lAnn a := by rw [heq, CampsDicks.mem_lAnn]; exact hr
      rw [CampsDicks.mem_lAnn] at this
      rw [hbdef, ← mul_assoc, this, zero_mul]
    exact hb (by rw [hb0, mul_zero]; exact P.zero_mem)
  have haya : ∀ y : A, a * y * a ∈ P := by
    intro y
    have h1 := hsq (y + 1)
    have h2 := hsq y
    have h3 := hsq 1
    have h4 : a * a * y ∈ P := P.mul_mem_right _ _ (by simpa using h3)
    have hid : a * y * a = (a * (y + 1)) * (a * (y + 1)) - (a * y) * (a * y) - a * a * y
        - (a * 1) * (a * 1) := by noncomm_ring
    rw [hid]
    exact P.sub_mem (P.sub_mem (P.sub_mem h1 h2) h4) h3
  exact haP ((hP.2 a a haya).elim id id)

/-- The mirror (left-handed) form of the rule: ACC on left annihilators, nil radical and
semilocal give an essential left socle. -/
theorem P_101_left (h24 : P_24 A) (h22 : P_22 A) (h89 : P_89.left A) : P_101.left A := by
  classical
  have : IsArtinianRing (A ⧸ Ring.jacobson A) := h24
  have hss : IsSemisimpleRing (A ⧸ Ring.jacobson A) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)
  have hrad : ∀ x ∈ (Ring.jacobson A : Set A), x ∈ primeRadical A :=
    mem_primeRadical_of_nil h89 (fun a ha y => (Ring.jacobson A).mul_mem_right y ha) h22
  obtain ⟨F, hFJ, hF⟩ := exists_finset_rightAnnihilator_eq h89 (Ring.jacobson A : Set A)
  obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical
    (S := (F : Set A)) F.finite_toSet fun x hx => hrad x (hFJ hx)
  intro K hK
  obtain ⟨x, hxK, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hex : ∃ j, ∀ w ∈ (F : Set A) ^ j, w * x = 0 :=
    ⟨q, fun w hw => by rw [hq w hw, zero_mul]⟩
  set j₀ := Nat.find hex with hj₀
  have hj₀spec := Nat.find_spec hex
  have hj₀ne : j₀ ≠ 0 := by
    intro h
    rw [← hj₀, h] at hj₀spec
    exact hx (by simpa using hj₀spec 1 (by simp))
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj₀ne
  have hnot := Nat.find_min hex (show i < j₀ by omega)
  push Not at hnot
  obtain ⟨w, hw, hwx⟩ := hnot
  have hJ : ∀ j ∈ Ring.jacobson A, j * (w * x) = 0 := by
    have hr : w * x ∈ rightAnnihilator (F : Set A) := fun f hf => by
      rw [← mul_assoc]
      have : f * w ∈ (F : Set A) ^ j₀ := by
        rw [hi, pow_succ']; exact Set.mul_mem_mul hf hw
      exact hj₀spec _ this
    rw [hF] at hr
    exact fun j hj => hr j hj
  have hsoc : w * x ∈ Ring.socle A := by
    have : Ring.socle A = jacobsonTorsion A A := socle_eq_jacobsonTorsion
    rw [this]
    exact fun j hj => hJ j hj
  intro hbot
  have : w * x ∈ Ring.socle A ⊓ K := ⟨hsoc, K.smul_mem w hxK⟩
  rw [hbot] at this
  exact hwx ((Submodule.mem_bot A).mp this)

end SemilocalNilAccSocle

variable {R : Type u} [Ring R]

/-- **T_101374** (matching `T_101374/LOG.yaml`, side codes `0:24 ∧ 0:22 ∧ 3:89 ⟹ 3:101`): *a
semilocal ring with nil Jacobson radical and ACC on right annihilators has essential right
socle.* -/
@[dart_ring_theorem]
theorem T_101374 : P_24 R ∧ P_22 R ∧ P_89.right R → P_101.right R := fun ⟨h24, h22, h89⟩ =>
  SemilocalNilAccSocle.P_101_left (A := Rᵐᵒᵖ) (P_24.symmetric h24) (P_22.symmetric h22) h89

/-- **T_101374, mirror** (`0:24 ∧ 0:22 ∧ 2:89 ⟹ 2:101`). -/
theorem T_101374_left : P_24 R ∧ P_22 R ∧ P_89.left R → P_101.left R := fun ⟨h24, h22, h89⟩ =>
  SemilocalNilAccSocle.P_101_left h24 h22 h89

end DartLean
