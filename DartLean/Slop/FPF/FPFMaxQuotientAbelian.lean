module

public import DartLean.Slop.FPF.FPFMaxQuotientFPF
public import DartLean.Slop.FPF.StronglyRegularFPF

@[expose] public section

universe u

namespace DartLean

/-! # The maximal left quotient ring of a left nonsingular left FPF ring is of type I

Combines Faith–Page 3.5 (`FPFQuot.P_79_left_maxLeftQuotientRing`) with the structure theory of
`FPFRegularSelfInjective.lean`: `Q = Qˡ_max(B)` is regular, left self-injective and left FPF, so

* `Q` has a **full abelian idempotent** (`exists_full_abelianIdem_maxLeftQuotientRing`), and
* every idempotent of `Q` is a **finite sum of orthogonal abelian idempotents**
  (`exists_orthogonal_abelian_sum_maxLeftQuotientRing`) — the input of Faith–Page Lemma 3.11G;
* `Q` is also right self-injective and right FPF.
-/

namespace FPFQuot

open MaxLeftQuotientRing

variable {B : Type u} [Ring B]

theorem exists_full_abelianIdem_maxLeftQuotientRing (hns : IsLeftNonsingular B)
    (hfpf : P_79.{u}.left B) :
    ∃ G : MaxLeftQuotientRing B, IsIdempotentElem G ∧ IsAbelianIdem G ∧
      ∃ (n : ℕ) (a b : Fin n → MaxLeftQuotientRing B), ∑ i, a i * G * b i = 1 :=
  FPFRegular.exists_full_abelianIdem (P_79_left_maxLeftQuotientRing hns hfpf)
    (isVonNeumannRegular hns) (injective hns)

theorem exists_orthogonal_abelian_sum_maxLeftQuotientRing (hns : IsLeftNonsingular B)
    (hfpf : P_79.{u}.left B) {f : MaxLeftQuotientRing B} (hf : IsIdempotentElem f) :
    ∃ (n : ℕ) (g : Fin n → MaxLeftQuotientRing B), (∀ i, IsIdempotentElem (g i)) ∧
      (∀ i, IsAbelianIdem (g i)) ∧ (∀ i j, i ≠ j → g i * g j = 0) ∧
      (∀ i, f * g i = g i ∧ g i * f = g i) ∧ ∑ i, g i = f :=
  FPFRegular.exists_orthogonal_abelian_sum (P_79_left_maxLeftQuotientRing hns hfpf)
    (isVonNeumannRegular hns) (injective hns) hf

theorem P_80_right_and_P_79_right_maxLeftQuotientRing (hns : IsLeftNonsingular B)
    (hfpf : P_79.{u}.left B) :
    P_80.right (MaxLeftQuotientRing B) ∧ P_79.right (MaxLeftQuotientRing B) :=
  P_80_right_and_P_79_right_of_P_79_left (isVonNeumannRegular hns) (injective hns)
    (P_79_left_maxLeftQuotientRing hns hfpf)

end FPFQuot

end DartLean
