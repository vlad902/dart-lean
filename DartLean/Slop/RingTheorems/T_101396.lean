module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.ChainConditions.GoldiePIRStructure
public import DartLean.Slop.Radicals.PrimeRadicalOp
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.RingTheorems.T_100303
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! # Mixed quasi-duo max rings that are one-sided Noetherian

A left quasi-duo right max ring that is Noetherian on the left or on the right is strongly
π-regular.

For the finite-character argument, use the candidates `a + v * (1 - a ^ n)`.
At residues where the image of `a` has finite multiplicative order, choose `n`
divisible by that order. At the other nonzero residues each point forbids at
most one exponent. This gives simultaneous avoidance using powers alone.
-/

namespace DartLean
namespace MixedMax

open MulOpposite

universe u
variable {R : Type u} [Ring R]

private theorem exists_pow_avoid {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ i, DivisionRing (D i)] (a v : ∀ i, D i) (hzero : ∀ i, a i = 0 → v i = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, a i + v i * (1 - a i ^ n) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let N := ∏ i, max 1 (orderOf (a i))
  have hN : 0 < N := Finset.prod_pos fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have finite_bad (i : ι) :
      {k : ℕ | a i + v i * (1 - a i ^ (N * (k + 1))) = 0}.Finite := by
    by_cases ha : a i = 0
    · apply Set.Finite.subset Set.finite_empty
      intro k hk
      simp [ha, hzero i ha, Nat.ne_of_gt (Nat.mul_pos hN (Nat.succ_pos k))] at hk
    by_cases hv : v i = 0
    · apply Set.Finite.subset Set.finite_empty
      intro k hk
      simp [hv, ha] at hk
    by_cases ho : orderOf (a i) = 0
    · apply Set.Subsingleton.finite
      intro k hk l hl
      change a i + v i * (1 - a i ^ (N * (k + 1))) = 0 at hk
      change a i + v i * (1 - a i ^ (N * (l + 1))) = 0 at hl
      have hp := sub_right_inj.mp (mul_left_cancel₀ hv (add_left_cancel (hk.trans hl.symm)))
      have pow_inj : Function.Injective (fun m : ℕ => a i ^ m) := by
        intro m n heq
        change a i ^ m = a i ^ n at heq
        wlog hmn : m ≤ n generalizing m n
        · exact (this (m := n) (n := m) heq.symm (by omega)).symm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [pow_add] at heq
        have hd : a i ^ d = 1 := mul_left_cancel₀ (pow_ne_zero _ ha)
          (by simpa only [mul_one] using heq.symm)
        have := (orderOf_dvd_iff_pow_eq_one.mpr hd : orderOf (a i) ∣ d)
        rw [ho, zero_dvd_iff] at this
        simp [this]
      have hi := pow_inj hp
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hN hi)
    · have hd : orderOf (a i) ∣ N := by
        have hle : 1 ≤ orderOf (a i) := Nat.pos_of_ne_zero ho
        have h := Finset.dvd_prod_of_mem (fun j => max 1 (orderOf (a j))) (Finset.mem_univ i)
        rwa [max_eq_right hle] at h
      apply Set.Finite.subset Set.finite_empty
      intro k hk
      have hp : a i ^ (N * (k + 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hd.trans (dvd_mul_right _ _))
      simp [hp, ha] at hk
  have hfinite := Set.finite_iUnion finite_bad
  obtain ⟨k, hk⟩ := hfinite.exists_notMem
  refine ⟨N * (k + 1), Nat.mul_pos hN (Nat.succ_pos k), fun i hi => hk ?_⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

private theorem right_quasiDuo_of_finite_character [Nontrivial R] (hqd : P_96.left R)
    (hfinite : ∀ w : R, w ≠ 0 → {M : Ideal R | M.IsMaximal ∧ w ∈ M}.Finite) :
    P_96.right R := by
  classical
  have htwo (M : Ideal R) (hM : M.IsMaximal) : M.IsTwoSided := ⟨fun r hx => hqd M hM _ hx r⟩
  have hsf : IsStablyFiniteRing R := isStablyFiniteRing_of_forall_isMaximal fun M hM => by
    let := htwo M hM
    exact ⟨M, ‹M.IsTwoSided›, le_rfl,
      isStablyFiniteRing_of_isDivisionRing (isDivisionRing_quotient_of_isMaximal M hM)⟩
  intro K hK b hb s
  by_contra hsb
  let c := s.unop * b.unop
  have hc : op c ∉ K := hsb
  have htop : K ⊔ Ideal.span {op c} = ⊤ := by
    apply hK.out.2
    refine lt_of_le_not_ge le_sup_left fun h => hc (h ?_)
    exact (show Ideal.span {op c} ≤ K ⊔ Ideal.span {op c} from le_sup_right)
      (Ideal.mem_span_singleton_self _)
  obtain ⟨k, hk, z, hz, hsum⟩ := Submodule.mem_sup.mp
    (show (1 : Rᵐᵒᵖ) ∈ K ⊔ Ideal.span {op c} by rw [htop]; trivial)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  let a := b.unop * t.unop
  let v := 1 - s.unop * a
  have ha : op a ∈ K := K.mul_mem_left t hb
  have hv : op v ∈ K := by
    have heq := congrArg unop hsum
    change k.unop + (s.unop * b.unop) * t.unop = 1 at heq
    rw [mul_assoc] at heq
    have : k.unop = v := eq_sub_of_add_eq heq
    rwa [← this, op_unop]
  let w := a * v - v * a
  have hw : w ≠ 0 := by
    intro h
    have hh : (a * s.unop - s.unop * a) * a = 0 := by
      have heq : a * v = v * a := sub_eq_zero.mp h
      dsimp [v] at heq
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, sub_right_inj] at heq
      rw [sub_mul, heq, sub_self]
    have hj : a * s.unop - s.unop * a ∈ Ring.jacobson R := by
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro M hM
      let := htwo M hM
      let := (isDivisionRing_quotient_of_isMaximal M hM).toDivisionRing
      let f := Ideal.Quotient.mk M
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hprod : f (a * s.unop - s.unop * a) * f a = 0 := by rw [← map_mul, hh, map_zero]
      rcases mul_eq_zero.mp hprod with h | h
      · exact h
      · simp [map_sub, map_mul, show Ideal.Quotient.mk M a = 0 from h]
    have hu : IsUnit (1 + (a * s.unop - s.unop * a)) := by
      simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1
    have hm : op (1 + (a * s.unop - s.unop * a)) ∈ K := by
      rw [show 1 + (a * s.unop - s.unop * a) = v + a * s.unop by dsimp [v]; abel, op_add]
      exact K.add_mem hv (K.mul_mem_left s ha)
    exact hK.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hu.op)
  let ι := {M : Ideal R // M.IsMaximal ∧ w ∈ M}
  let : Fintype ι := (hfinite w hw).fintype
  let D (i : ι) := let := htwo i.val i.property.1; R ⧸ i.val
  let (i : ι) : Ring (D i) := by
    let := htwo i.val i.property.1
    exact Ideal.Quotient.ring i.val
  let π (i : ι) : R →+* D i := let := htwo i.val i.property.1; Ideal.Quotient.mk i.val
  let (i : ι) : DivisionRing (D i) := by
    let := htwo i.val i.property.1
    exact (isDivisionRing_quotient_of_isMaximal i.val i.property.1).toDivisionRing
  obtain ⟨n, hn, havoid⟩ := exists_pow_avoid (fun i => π i a) (fun i => π i v) (by
    intro i hi
    change π i (1 - s.unop * a) = 1
    simp [map_sub, map_mul, hi])
  let z := a + v * (1 - a ^ n)
  have hzK : op z ∈ K := K.add_mem ha (K.mul_mem_left (op (1 - a ^ n)) hv)
  have hzproper : Ideal.span ({z} : Set R) ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ Ideal.span ({z} : Set R) := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    have hu : IsUnit z := isUnit_iff_exists_inv'.mpr ⟨r, hr⟩
    exact hK.ne_top (Ideal.eq_top_of_isUnit_mem _ hzK hu.op)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hzproper
  have hzM := hle (Ideal.mem_span_singleton_self z)
  let := htwo M hM
  let := (isDivisionRing_quotient_of_isMaximal M hM).toDivisionRing
  let f := Ideal.Quotient.mk M
  have hf : f a + f v * (1 - f a ^ n) = 0 := by
    have hz0 : f z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hzM
    change f (a + v * (1 - a ^ n)) = 0 at hz0
    simpa only [map_add, map_mul, map_sub, map_one, map_pow] using hz0
  have hcomm : Commute (f a) (f v) := by
    let x := f a
    let y := f v
    let p := 1 - x ^ n
    change x + y * p = 0 at hf
    change x * y = y * x
    by_cases hx : x = 0
    · simp [hx]
    have hp : p ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at hf
      exact hx hf
    have hxp : Commute x p := (Commute.one_right x).sub_right ((Commute.refl x).pow_right n)
    have heq : y * p = -x := eq_neg_of_add_eq_zero_right hf
    apply mul_right_cancel₀ hp
    rw [mul_assoc, heq, mul_assoc, hxp.eq, ← mul_assoc, heq, mul_neg, neg_mul]
  have hwM : w ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change f (a * v - v * a) = 0
    rw [map_sub, map_mul f a v, map_mul f v a, hcomm.eq, sub_self])
  let i : ι := ⟨M, hM, hwM⟩
  exact havoid i hf

private theorem jacobson_eq_bot_of_prime (hp : P_9 R) (ht : P_97.left R) :
    Ring.jacobson R = ⊥ := by
  classical
  refine le_antisymm (fun j hj => ?_) bot_le
  by_contra hj0
  have hjne : j ≠ 0 := fun h => hj0 (h ▸ Submodule.zero_mem _)
  have step (x : {x : R // x ≠ 0}) : ∃ b ∈ Ring.jacobson R, x.val * b ≠ 0 := by
    by_contra h
    push Not at h
    exact (hp x.val j (fun r => by
      rw [mul_assoc]
      exact h (r * j) ((Ring.jacobson R).mul_mem_left r hj))).elim x.property hjne
  choose b hb hne using step
  let next (x : {x : R // x ≠ 0}) : {x : R // x ≠ 0} := ⟨x.val * b x, hne x⟩
  let seq (n : ℕ) := next^[n] (⟨1, by
    intro h
    exact hjne (by rw [← one_mul j, h, zero_mul])⟩ : {x : R // x ≠ 0})
  have hstep (n : ℕ) : (seq (n + 1)).val = (seq n).val * b (seq n) := by
    simp only [seq, Function.iterate_succ_apply', next]
  let f (n : ℕ) := b (seq n)
  have hprod (n : ℕ) : (seq n).val = (List.ofFn (fun i : Fin n => f i)).prod := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep, ih, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      rfl
  obtain ⟨n, hn⟩ := ht f (fun i => hb (seq i))
  exact (seq (n + 1)).property ((hprod _).trans hn)

private theorem noZeroDivisors_of_prime (hp : P_9 R) (hqd : P_96.left R)
    (hmax : P_148.{u}.right R) : NoZeroDivisors R := by
  have hJop := jacobson_eq_bot_of_prime (P_9.symmetric hp) (T_388 hmax)
  have hJ : Ring.jacobson R = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx
    rw [hJop, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot (R := R)).mpr (op_injective (hx'.trans op_zero.symm))
  have htwo (M : Ideal R) (hM : M.IsMaximal) : M.IsTwoSided :=
    ⟨fun r hx => hqd M hM _ hx r⟩
  refine ⟨fun {a b} hab => hp a b fun r => ?_⟩
  apply (Submodule.mem_bot (R := R)).mp
  rw [← hJ, Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M hM
  let := htwo M hM
  let := (isDivisionRing_quotient_of_isMaximal M hM).toDivisionRing
  let π := Ideal.Quotient.mk M
  have h : π a * π b = 0 := by rw [← map_mul, hab, map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rcases mul_eq_zero.mp h with h | h
  · rw [map_mul, map_mul, h, zero_mul, zero_mul]
  · rw [map_mul, h, mul_zero]

private theorem exists_finite_prime_cover (hw : WellFoundedGT (TwoSidedIdeal R)) (I : TwoSidedIdeal R) :
    ∃ S : Finset (TwoSidedIdeal R),
      (∀ P ∈ S, I ≤ P ∧ IsPrimeIdeal P) ∧
      ∀ Q, IsPrimeIdeal Q → I ≤ Q → ∃ P ∈ S, P ≤ Q := by
  classical
  induction I using WellFounded.induction hw with
  | h I ih =>
    by_cases htop : I = ⊤
    · exact ⟨∅, by simp, fun Q hQ hIQ => (hQ.1 (top_le_iff.mp (htop ▸ hIQ))).elim⟩
    by_cases hp : IsPrimeIdeal I
    · exact ⟨{I}, by simpa, fun Q _ hIQ => ⟨I, by simp, hIQ⟩⟩
    have hex : ∃ a b : R, (∀ r : R, a * r * b ∈ I) ∧ a ∉ I ∧ b ∉ I := by
      by_contra h
      push Not at h
      exact hp ⟨htop, fun a b hab => or_iff_not_imp_left.mpr (h a b hab)⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hex
    let A (x : R) := I ⊔ TwoSidedIdeal.span {x}
    have hlt (x : R) (hx : x ∉ I) : I < A x := by
      refine lt_of_le_not_ge le_sup_left fun hle => hx (hle ?_)
      exact (show TwoSidedIdeal.span {x} ≤ A x from le_sup_right)
        (TwoSidedIdeal.subset_span rfl)
    obtain ⟨S, hS, hSc⟩ := ih (A a) (hlt a ha)
    obtain ⟨T, hT, hTc⟩ := ih (A b) (hlt b hb)
    refine ⟨S ∪ T, fun P hP => ?_, fun Q hQ hIQ => ?_⟩
    · rcases Finset.mem_union.mp hP with h | h
      · exact ⟨le_sup_left.trans (hS P h).1, (hS P h).2⟩
      · exact ⟨le_sup_left.trans (hT P h).1, (hT P h).2⟩
    · rcases hQ.2 a b (fun r => hIQ (hab r)) with h | h
      · obtain ⟨P, hP, hPQ⟩ := hSc Q hQ (sup_le hIQ (TwoSidedIdeal.span_le.mpr (by simpa)))
        exact ⟨P, Finset.mem_union_left _ hP, hPQ⟩
      · obtain ⟨P, hP, hPQ⟩ := hTc Q hQ (sup_le hIQ (TwoSidedIdeal.span_le.mpr (by simpa)))
        exact ⟨P, Finset.mem_union_right _ hP, hPQ⟩

private theorem division_prime_factors (hqd : P_96.left R) (hmax : P_148.{u}.right R)
    (hw : WellFoundedGT (TwoSidedIdeal R)) (P : TwoSidedIdeal R) :
    IsPrimeIdeal P → IsDivisionRing P.ringCon.Quotient := by
  classical
  induction P using WellFounded.induction hw with
  | h P ih =>
    intro hp
    let B := P.ringCon.Quotient
    let π : R →+* B := P.ringCon.mk'
    have hπ : Function.Surjective π := P.ringCon.mk'_surjective
    have ⟨hnt, hprime⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hp
    have : Nontrivial B := hnt
    have hqB := YuQD.P_96_left_of_surjective π hπ hqd
    have hmB := MarkovMaxPI.P_148_right_of_surjective π hπ hmax
    have : NoZeroDivisors B := noZeroDivisors_of_prime hprime hqB hmB
    have finite_character (w : B) (hw0 : w ≠ 0) :
        {M : Ideal B | M.IsMaximal ∧ w ∈ M}.Finite := by
      obtain ⟨z, rfl⟩ := hπ w
      let I := P ⊔ TwoSidedIdeal.span {z}
      have hzI : z ∈ I :=
        (show TwoSidedIdeal.span {z} ≤ I from le_sup_right) (TwoSidedIdeal.subset_span rfl)
      have hzP : z ∉ P := fun hz => hw0 (MarkovMaxPI.mk'_eq_zero_iff P z |>.mpr hz)
      obtain ⟨S, hS, hcover⟩ := exists_finite_prime_cover hw I
      let lift (M : Ideal B) : Ideal R := M.comap π
      have hinj : Function.Injective lift := by
        intro M N hMN
        ext b
        obtain ⟨r, rfl⟩ := hπ b
        change r ∈ lift M ↔ r ∈ lift N
        rw [hMN]
      refine ((S.finite_toSet.image TwoSidedIdeal.asIdeal).preimage hinj.injOn).subset ?_
      rintro M ⟨hM, hwM⟩
      let : M.IsTwoSided := ⟨fun r hx => hqB M hM _ hx r⟩
      let := (isDivisionRing_quotient_of_isMaximal M hM).toDivisionRing
      let Q := TwoSidedIdeal.ker ((Ideal.Quotient.mk M).comp π)
      have hQ : IsPrimeIdeal Q := isPrimeIdeal_ker _
      have hQeq : Q.asIdeal = lift M := by
        ext r
        change ((Ideal.Quotient.mk M) (π r) = 0) ↔ π r ∈ M
        exact Ideal.Quotient.eq_zero_iff_mem
      have hIQ : I ≤ Q := sup_le (fun r hr => by
        change Ideal.Quotient.mk M (π r) = 0
        rw [show π r = 0 from (MarkovMaxPI.mk'_eq_zero_iff P r).mpr hr, map_zero])
        (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
          (show z ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mpr hwM)))
      obtain ⟨A, hAS, hAQ⟩ := hcover Q hQ hIQ
      have hIA := (hS A hAS).1
      have hPA : P < A := lt_of_le_not_ge (le_sup_left.trans hIA)
        (fun h => hzP (h (hIA hzI)))
      let := (ih A hPA (hS A hAS).2).toDivisionRing
      have hAmax : A.asIdeal.IsMaximal := by
        have : (⊥ : Ideal A.ringCon.Quotient).IsMaximal := Ideal.bot_isMaximal
        have hm := Ideal.comap_isMaximal_of_surjective A.ringCon.mk' A.ringCon.mk'_surjective
          (K := (⊥ : Ideal A.ringCon.Quotient))
        have heq : Ideal.comap A.ringCon.mk' (⊥ : Ideal A.ringCon.Quotient) = A.asIdeal := by
          ext r
          exact (Submodule.mem_bot (R := A.ringCon.Quotient)).trans (MarkovMaxPI.mk'_eq_zero_iff A r)
        exact heq ▸ hm
      have hQproper : Q.asIdeal ≠ ⊤ := hQeq ▸ (Ideal.comap_isMaximal_of_surjective π hπ
        (K := M)).ne_top
      have heq : A.asIdeal = Q.asIdeal :=
        hAmax.eq_of_le hQproper (TwoSidedIdeal.asIdeal.monotone hAQ)
      exact ⟨A, hAS, heq.trans hQeq⟩
    have hqr := right_quasiDuo_of_finite_character hqB finite_character
    refine ⟨hnt, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := YuQD.exists_mul_eq_one_of_P_96_left_of_P_148_left
      (R := Bᵐᵒᵖ) (x := op x) hqr hmB
      (fun r hr => (mul_eq_zero.mp hr).resolve_right (fun h => hx (op_injective (h.trans op_zero.symm))))
    exact (isUnit_iff_exists_inv.mpr ⟨y.unop, congrArg unop hy⟩)

/-- ACC on two-sided ideals suffices for a left quasi-duo right max ring to be strongly π-regular. -/
theorem stronglyPiRegular (hqd : P_96.left R) (hmax : P_148.{u}.right R)
    (hw : WellFoundedGT (TwoSidedIdeal R)) : P_45 R := by
  refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hp => ?_
  let := (division_prime_factors hqd hmax hw P hp).toDivisionRing
  intro x
  by_cases hx : x = 0
  · exact ⟨1, 0, by decide, by simp [hx]⟩
  · exact ⟨1, x⁻¹, by decide, by rw [pow_one, pow_succ, pow_one, mul_assoc,
      mul_inv_cancel₀ hx, mul_one]⟩

end MixedMax

variable {R : Type u} [Ring R]

/-- A left quasi-duo right max ring that is Noetherian on the left or on the right is strongly
π-regular. -/
@[dart_ring_theorem]
theorem T_101396 : P_96.left R ∧ P_148.{u}.right R ∧ (P_64.left R ∨ P_64.right R) → P_45 R := by
  rintro ⟨hqd, hmax, hn | hn⟩
  · have : IsNoetherianRing R := hn
    exact MixedMax.stronglyPiRegular hqd hmax GoldiePIR.wellFoundedGT_twoSidedIdeal
  · have : IsNoetherianRing Rᵐᵒᵖ := hn
    have : WellFoundedGT (TwoSidedIdeal Rᵐᵒᵖ) := GoldiePIR.wellFoundedGT_twoSidedIdeal
    exact MixedMax.stronglyPiRegular hqd hmax
      (TwoSidedIdeal.opOrderIso (R := R)).strictMono.wellFoundedGT

end DartLean
