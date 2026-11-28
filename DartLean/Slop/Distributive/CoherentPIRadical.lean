module

public import DartLean.Slop.Distributive.PowerDenominator
public import DartLean.Slop.Annihilators.ReducedAnnihilator
public import DartLean.Slop.FPF.FPFSimpleTop
public import DartLean.Slop.RingTheorems.T_101191

@[expose] public section

/-! # Rickart support modulo a nilpotent ideal

A bounded right power equation converts a zero product in a reduced quotient into an
ordinary annihilator witness. Left coherence supplies finite generators for that witness.
-/

namespace DartLean.CoherentPIRadical

open _root_.TwoSidedIdeal

variable {R : Type*} [Ring R]

private theorem mul_pow_eq_zero_iff_of_reduced [IsReduced R] (x y : R) (n : ℕ) :
    x * y ^ (n + 1) = 0 ↔ x * y = 0 := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      intro h
      have hz : (x * y ^ n * y) * y = 0 := by
        simpa only [Nat.succ_eq_add_one, pow_succ, ← mul_assoc] using h
      have hz' : y * (x * y ^ n * y) = 0 := ReducedAnn.mul_eq_zero_symm hz
      have hshort : x * y ^ n * y = 0 := IsReduced.eq_zero _ ⟨2, by
        rw [pow_two, mul_assoc, hz', mul_zero]⟩
      exact ih (by rwa [pow_succ, ← mul_assoc])
  · intro h
    rw [pow_succ', ← mul_assoc, h, zero_mul]

private theorem mul_pow_eq_zero_of_mul_eq_zero {x y : R} (h : x * y = 0)
    {n : ℕ} (hn : 0 < n) : x * y ^ n = 0 := by
  cases n with
  | zero => omega
  | succ n => rw [pow_succ', ← mul_assoc, h, zero_mul]

/-- The exponent in the successive ideal-depth bounds. -/
def supportExponent (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => supportExponent n m * n + 1

private theorem supportExponent_pos (n m : ℕ) : 0 < supportExponent n m := by
  cases m <;> simp [supportExponent]

/-- A zero product modulo a reduced quotient can be put in successively deeper powers of the
ideal, using a single bound on the right power equations. -/
theorem pow_mul_pow_mem_of_bounded_right_power (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] {n : ℕ} (hn : 0 < n)
    (hpower : ∀ x s : R, ∃ b : R, x * s ^ n = s * b)
    {x a : R} (hxa : x * a ∈ P) (m : ℕ) :
    x ^ (m + 1) * a ^ supportExponent n m ∈ P.asIdeal ^ (m + 1) := by
  let π := P.ringCon.mk'
  have hmap : π x * π a = 0 := by
    rw [← map_mul]
    exact (MarkovMaxPI.mk'_eq_zero_iff P _).mpr hxa
  induction m with
  | zero => simpa only [Nat.zero_add, pow_one, supportExponent, Submodule.pow_one, TwoSidedIdeal.mem_asIdeal] using hxa
  | succ m ih =>
    let k := supportExponent n m
    obtain ⟨b, hb⟩ := hpower x (a ^ k)
    rw [← pow_mul] at hb
    have hba : b * a ∈ P := by
      have hs : π a ^ k * π b = 0 := by
        rw [← map_pow, ← map_mul, ← hb, map_mul, map_pow]
        exact mul_pow_eq_zero_of_mul_eq_zero hmap (Nat.mul_pos (supportExponent_pos n m) hn)
      have hs' : π b * π a ^ k = 0 := ReducedAnn.mul_eq_zero_symm hs
      have hz : π b * π a = 0 := by
        cases hk : k with
        | zero => exact (Nat.ne_of_gt (supportExponent_pos n m) hk).elim
        | succ j =>
          exact (mul_pow_eq_zero_iff_of_reduced _ _ j).mp (hk ▸ hs')
      exact (MarkovMaxPI.mk'_eq_zero_iff P _).mp (by rwa [map_mul])
    change x ^ (m + 1 + 1) * a ^ (k * n + 1) ∈ P.asIdeal ^ (m + 1 + 1)
    rw [show x ^ (m + 1 + 1) * a ^ (k * n + 1) =
      (x ^ (m + 1) * a ^ k) * (b * a) by
        rw [pow_succ x, pow_succ a, mul_assoc, ← mul_assoc x, hb]
        noncomm_ring, Submodule.pow_succ]
    exact Ideal.mul_mem_mul ih hba

/-- The image of a finitely generated ordinary left annihilator witnesses all powers in the
left annihilator of the indicated quotient element. -/
theorem exists_fg_annihilator_witness (P : TwoSidedIdeal R) [IsReduced P.ringCon.Quotient]
    (hcoh : P_87.left R) {h n : ℕ} (hh : P.asIdeal ^ (h + 1) = ⊥) (hn : 0 < n)
    (hpower : ∀ x s : R, ∃ b : R, x * s ^ n = s * b) (a : R) :
    ∃ I : Ideal P.ringCon.Quotient, I.FG ∧ I ≤ leftAnnihilator {P.ringCon.mk' a} ∧
      ∀ x ∈ leftAnnihilator {P.ringCon.mk' a}, x ^ (h + 1) ∈ I := by
  let π := P.ringCon.mk'
  let J := leftAnnihilator {a ^ supportExponent n h}
  have hfg : J.FG := by
    change (leftAnnihilator {a ^ supportExponent n h}).FG
    rw [← ker_mulRight_eq_leftAnnihilator]
    exact FPFSimpleTop.fg_ker_mulRight_of_P_87 hcoh _
  refine ⟨J.map π, hfg.map π, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective π P.ringCon.mk'_surjective).mp hy
    rw [mem_leftAnnihilator_singleton]
    have hx' : x * a ^ supportExponent n h = 0 := mem_leftAnnihilator_singleton.mp hx
    have hzero : π x * π a ^ supportExponent n h = 0 := by
      rw [← map_pow, ← map_mul, hx', map_zero]
    cases hk : supportExponent n h with
    | zero => exact (Nat.ne_of_gt (supportExponent_pos n h) hk).elim
    | succ k => exact (mul_pow_eq_zero_iff_of_reduced _ _ k).mp (hk ▸ hzero)
  · intro y hy
    obtain ⟨x, rfl⟩ := P.ringCon.mk'_surjective y
    have hx : x * a ∈ P := (MarkovMaxPI.mk'_eq_zero_iff P _).mp (by
      rw [map_mul]
      exact mem_leftAnnihilator_singleton.mp hy)
    rw [← map_pow]
    apply Ideal.mem_map_of_mem π
    apply mem_leftAnnihilator_singleton.mpr
    have hm := pow_mul_pow_mem_of_bounded_right_power P hn hpower hx h
    rwa [hh, Submodule.mem_bot] at hm


private theorem sup_annihilator_eq_top [IsReduced R] (hd : P_104.left R)
    {a b : R} (hab : a * b = 0) :
    leftAnnihilator {a} ⊔ leftAnnihilator {b} = ⊤ := by
  obtain ⟨e, c, d, ha, hb⟩ := DistributiveHelpers.exists_stephenson hd a b
  have hba := ReducedAnn.mul_eq_zero_symm hab
  have he : e ∈ leftAnnihilator {a} := mem_leftAnnihilator_singleton.mpr
    ((mul_pow_eq_zero_iff_of_reduced e a 1).mp (by
      rw [pow_succ, pow_one, ← mul_assoc, ha, mul_assoc, hba, mul_zero]))
  have he' : 1 - e ∈ leftAnnihilator {b} := mem_leftAnnihilator_singleton.mpr
    ((mul_pow_eq_zero_iff_of_reduced (1 - e) b 1).mp (by
      rw [pow_succ, pow_one, ← mul_assoc, hb, mul_assoc, hab, mul_zero]))
  exact Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_sup.mpr
    ⟨e, he, 1 - e, he', by abel⟩) isUnit_one

private theorem exists_idempotent_of_fg_annihilator_witness [IsReduced R] (hd : P_104.left R)
    (a : R) (I : Ideal R) (hfg : I.FG) (hIH : I ≤ leftAnnihilator {a})
    {h : ℕ} (hh : 0 < h) (hpow : ∀ x ∈ leftAnnihilator {a}, x ^ h ∈ I) :
    ∃ e : R, IsIdempotentElem e ∧ leftAnnihilator {a} = Ideal.span {e} := by
  classical
  let H := leftAnnihilator {a}
  let K := leftAnnihilator (H : Set R)
  obtain ⟨F, hF⟩ := hfg
  have hFH : (↑F : Set R) ⊆ H := by
    intro x hx
    exact hIH (hF ▸ Submodule.subset_span hx)
  have hKF : K = leftAnnihilator (↑F : Set R) := by
    ext x
    constructor
    · intro hx y hy
      exact hx y (hFH hy)
    · intro hx
      have hle : I ≤ leftAnnihilator {x} := by
        rw [← hF, Submodule.span_le]
        intro y hy
        exact mem_leftAnnihilator_singleton.mpr (ReducedAnn.mul_eq_zero_symm (hx y hy))
      intro y hy
      have hz := ReducedAnn.mul_eq_zero_symm
        (mem_leftAnnihilator_singleton.mp (hle (hpow y hy)))
      cases h with
      | zero => omega
      | succ k => exact (mul_pow_eq_zero_iff_of_reduced x y k).mp hz
  let : DistribLattice (Ideal R) := DistribLattice.ofInfSupLe fun A B C => (hd A B C).le
  have hsup : ∀ G : Finset R, (↑G : Set R) ⊆ H → H ⊔ leftAnnihilator (↑G : Set R) = ⊤ := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      have ht : leftAnnihilator (↑(∅ : Finset R) : Set R) = ⊤ := by
        ext x
        simp [mem_leftAnnihilator]
      rw [ht, sup_top_eq]
    | insert b G hb ih =>
      intro hGH
      have heq : leftAnnihilator (↑(insert b G) : Set R) =
          leftAnnihilator {b} ⊓ leftAnnihilator (↑G : Set R) := by
        ext x
        simp [mem_leftAnnihilator, Submodule.mem_inf]
      have hab := ReducedAnn.mul_eq_zero_symm
        (mem_leftAnnihilator_singleton.mp (hGH (by simp : b ∈ (↑(insert b G) : Set R))))
      rw [heq, sup_inf_left, sup_annihilator_eq_top hd hab,
        ih (fun x hx => hGH (Finset.mem_insert_of_mem hx)), inf_idem]
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ H ⊔ K from by rw [hKF, hsup F hFH]; exact Submodule.mem_top)
  have hfe : f * e = 0 := hf e he
  have hef0 := ReducedAnn.mul_eq_zero_symm hfe
  have hide : IsIdempotentElem e := by
    change e * e = e
    calc
      e * e = e * (e + f) := by rw [mul_add, hef0, add_zero]
      _ = e := by rw [hef, mul_one]
  refine ⟨e, hide, le_antisymm ?_ (Ideal.span_singleton_le_iff_mem _ |>.mpr he)⟩
  intro x hx
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨x, ?_⟩
  have hxf := ReducedAnn.mul_eq_zero_symm (hf x hx)
  calc
    x * e = x * (e + f) := by rw [mul_add, hxf, add_zero]
    _ = x := by rw [hef, mul_one]

/-- A bounded right power equation and left coherence give Rickartness for a reduced quotient
by a nilpotent ideal. -/
theorem left_rickart_of_bounded_right_power (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] (hd : P_104.left P.ringCon.Quotient)
    (hcoh : P_87.left R) {h n : ℕ} (hh : P.asIdeal ^ (h + 1) = ⊥) (hn : 0 < n)
    (hpower : ∀ x s : R, ∃ b : R, x * s ^ n = s * b) : P_72.left P.ringCon.Quotient := by
  refine P_72_left_iff_exists_isIdempotentElem.mpr fun y => ?_
  obtain ⟨a, rfl⟩ := P.ringCon.mk'_surjective y
  obtain ⟨I, hfg, hIH, hpow⟩ := exists_fg_annihilator_witness P hcoh hh hn hpower a
  exact exists_idempotent_of_fg_annihilator_witness hd _ I hfg hIH (Nat.succ_pos h) hpow


open P51

private theorem bounded_left_power_of_isReduced [IsReduced R]
    (hd : P_104.left R) (hpi : P_51 R) :
    ∃ n : ℕ, 0 < n ∧ ∀ a s : R, ∃ b : R, s ^ n * a = b * s := by
  classical
  obtain ⟨d, f, hf, h1, hid⟩ := exists_multilinear hpi
  refine ⟨(d ^ 2).factorial + 1, Nat.succ_pos _, fun a s => ?_⟩
  let H := leftAnnihilator {s}
  let : H.IsTwoSided := ⟨fun r hx => by
    apply mem_leftAnnihilator_singleton.mpr
    apply ReducedAnn.mul_eq_zero_symm
    rw [← mul_assoc, ReducedAnn.mul_eq_zero_symm (mem_leftAnnihilator_singleton.mp hx), zero_mul]⟩
  let I := H.toTwoSided
  let π := I.ringCon.mk'
  have hπ : Function.Surjective π := I.ringCon.mk'_surjective
  have hker (x : R) : π x = 0 ↔ x * s = 0 := by
    rw [MarkovMaxPI.mk'_eq_zero_iff, show I = H.toTwoSided from rfl,
      Ideal.mem_toTwoSided, show H = leftAnnihilator {s} from rfl,
      mem_leftAnnihilator_singleton]
  have : IsReduced I.ringCon.Quotient := (isReduced_iff_pow_one_lt 2 (by omega)).mpr (by
    intro z hz
    obtain ⟨x, rfl⟩ := hπ z
    apply (hker x).mpr
    apply ReducedAnn.mul_eq_zero_symm
    apply (mul_pow_eq_zero_iff_of_reduced s x 1).mp
    apply ReducedAnn.mul_eq_zero_symm
    exact (hker (x ^ 2)).mp (by rw [map_pow, hz]))
  have hs : π s ∈ nonZeroDivisors I.ringCon.Quotient := by
    have hright : ∀ z : I.ringCon.Quotient, z * π s = 0 → z = 0 := by
      intro z hz
      obtain ⟨x, rfl⟩ := hπ z
      apply (hker x).mpr
      apply (mul_pow_eq_zero_iff_of_reduced x s 1).mp
      rw [pow_succ, pow_one, ← mul_assoc]
      exact (hker (x * s)).mp (by rw [map_mul, hz])
    exact mem_nonZeroDivisors_iff.mpr ⟨fun z hz => hright z (ReducedAnn.mul_eq_zero_symm hz),
      hright⟩
  have hId : ∀ xs : Fin d → I.ringCon.Quotient, evalPI xs f = 0 := by
    intro xs
    obtain ⟨ys, hys⟩ : ∃ ys : Fin d → R, (fun i => π (ys i)) = xs :=
      ⟨fun i => (hπ (xs i)).choose, funext fun i => (hπ (xs i)).choose_spec⟩
    rw [← hys, ← evalPI_map, hid, map_zero]
  obtain ⟨b', hb'⟩ := DistributivePIOre.pow_factorial_mul_mem
    (PIRDistributive.P_104_left_of_surjective π hπ hd) (P51.P_51_of_surjective π hπ hpi)
    hf h1 hId hs (π a)
  obtain ⟨b, rfl⟩ := hπ b'
  have hdef : (s ^ (d ^ 2).factorial * a - b * s) * s = 0 :=
    (hker _).mp (by simp only [map_sub, map_mul, map_pow, hb', sub_self])
  have hdef' := ReducedAnn.mul_eq_zero_symm hdef
  refine ⟨s * b, ?_⟩
  rw [mul_sub, sub_eq_zero] at hdef'
  rw [pow_succ', mul_assoc, hdef', ← mul_assoc]

private theorem right_two_step (hd : P_104.right R) (u s : R) :
    ∃ b p q : R, u * s ^ 2 = s * b + u * p * u * q := by
  have split (w : R) : ∃ d b r : R, w * (1 - d) = s * b ∧ s * d = w * r := by
    obtain ⟨e, b, r, hb, hr⟩ :=
      DistributiveHelpers.exists_stephenson (R := Rᵐᵒᵖ) hd (MulOpposite.op w) (MulOpposite.op s)
    exact ⟨1 - e.unop, b.unop, r.unop, by simpa using congrArg MulOpposite.unop hb,
      by simpa using congrArg MulOpposite.unop hr⟩
  obtain ⟨d, b, r, hb, _⟩ := split u
  obtain ⟨e, c, t, hc, ht⟩ := split (u * d * s)
  have hfirst : u * s = s * b * s + u * d * s := by
    rw [← hb]
    noncomm_ring
  have hsecond : (u * d * s) * s = s * c * s + (u * d * s) * e * s := by
    rw [← hc]
    noncomm_ring
  refine ⟨b * s ^ 2 + c * s, d, d * s * t * s, ?_⟩
  calc
    u * s ^ 2 = (u * s) * s := by rw [pow_two, mul_assoc]
    _ = (s * b * s + u * d * s) * s := by rw [hfirst]
    _ = s * b * s * s + (s * c * s + (u * d * s) * e * s) := by rw [add_mul, hsecond]
    _ = s * (b * s ^ 2 + c * s) + u * d * (s * e) * s := by noncomm_ring
    _ = _ := by rw [ht]; noncomm_ring

private theorem right_distributive_quotient (P : TwoSidedIdeal R) (hd : P_104.right R) :
    P_104.right P.ringCon.Quotient := by
  let π := P.ringCon.mk'
  have hπ : Function.Surjective π.op := by
    intro y
    obtain ⟨x, hx⟩ := P.ringCon.mk'_surjective y.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective hx⟩
  exact PIRDistributive.P_104_left_of_surjective π.op hπ hd

private theorem bounded_right_power_of_nilpotent (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] (hd : P_104.right R) (hpi : P_51 R)
    {h : ℕ} (hP : P.asIdeal ^ (h + 1) = ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∀ a s : R, ∃ b : R, a * s ^ n = s * b := by
  let Q := P.ringCon.Quotient
  let π := P.ringCon.mk'
  have hdQ : P_104.right Q := right_distributive_quotient P hd
  have hpiQ : P_51 Q := P51.P_51_of_surjective π P.ringCon.mk'_surjective hpi
  obtain ⟨n, hn, hbound⟩ := bounded_left_power_of_isReduced (R := Qᵐᵒᵖ) hdQ
    ((SymmetricRingProperty.symmetric_iff' Q P_51).mp hpiQ)
  refine ⟨n + 2 * h, by omega, fun a s => ?_⟩
  have hdepth (k : ℕ) : ∃ b u : R, u ∈ P.asIdeal ^ (k + 1) ∧
      a * s ^ (n + 2 * k) = s * b + u := by
    induction k with
    | zero =>
      obtain ⟨b', hb⟩ := hbound (MulOpposite.op (π a)) (MulOpposite.op (π s))
      obtain ⟨b, hbb⟩ := P.ringCon.mk'_surjective b'.unop
      have hb' : π a * π s ^ n = π s * π b := by
        rw [hbb]
        simpa using congrArg MulOpposite.unop hb
      refine ⟨b, a * s ^ n - s * b, ?_, by simp⟩
      rw [Nat.zero_add, Submodule.pow_one, TwoSidedIdeal.mem_asIdeal,
        ← MarkovMaxPI.mk'_eq_zero_iff, map_sub, map_mul, map_pow, map_mul, hb', sub_self]
    | succ k ih =>
      obtain ⟨b, u, hu, heq⟩ := ih
      obtain ⟨c, v, w, hv⟩ := right_two_step hd u s
      have hu₀ : u ∈ P.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero k) hu
      have huv : u * v ∈ P.asIdeal ^ (k + 1) := Ideal.mul_mem_right _ _ hu
      have huv' : (u * v) * u ∈ P.asIdeal ^ (k + 1 + 1) := by
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul huv hu₀
      refine ⟨b * s ^ 2 + c, u * v * u * w, Ideal.mul_mem_right _ _ huv', ?_⟩
      rw [show n + 2 * (k + 1) = (n + 2 * k) + 2 by omega, pow_add, ← mul_assoc, heq, add_mul, hv]
      noncomm_ring
  obtain ⟨b, u, hu, heq⟩ := hdepth h
  rw [hP, Submodule.mem_bot] at hu
  exact ⟨b, by rwa [hu, add_zero] at heq⟩

/-- A reduced quotient by a nilpotent ideal of a right distributive, left coherent PI ring is
left Rickart. The bound in the argument uses one fixed multilinear identity. -/
theorem left_rickart_quotient (P : TwoSidedIdeal R) [IsReduced P.ringCon.Quotient]
    (hd : P_104.right R) (hpi : P_51 R) (hcoh : P_87.left R)
    {h : ℕ} (hP : P.asIdeal ^ (h + 1) = ⊥) : P_72.left P.ringCon.Quotient := by
  let Q := P.ringCon.Quotient
  let π := P.ringCon.mk'
  have hsemi : P_11 Q := fun x hx => IsReduced.eq_zero x ⟨2, by
    rw [pow_two]
    simpa using hx 1⟩
  have hdQ : P_104.right Q := right_distributive_quotient P hd
  have hpiQ : P_51 Q := P51.P_51_of_surjective π P.ringCon.mk'_surjective hpi
  obtain ⟨n, hn, hbound⟩ := bounded_right_power_of_nilpotent P hd hpi hP
  exact left_rickart_of_bounded_right_power P (T_101191 ⟨hsemi, hpiQ, hdQ⟩) hcoh hP hn hbound

/-- The reduced quotient is Rickart on both sides under the same hypotheses. -/
theorem rickart_quotient (P : TwoSidedIdeal R) [IsReduced P.ringCon.Quotient]
    (hd : P_104.right R) (hpi : P_51 R) (hcoh : P_87.left R)
    {h : ℕ} (hP : P.asIdeal ^ (h + 1) = ⊥) :
    P_72.left P.ringCon.Quotient ∧ P_72.right P.ringCon.Quotient := by
  let Q := P.ringCon.Quotient
  have hl : P_72.left Q := left_rickart_quotient P hd hpi hcoh hP
  exact ⟨hl, DistributiveHelpers.P_72_left_of_P_72_right (R := Qᵐᵒᵖ)
    (right_distributive_quotient P hd) (RingProperty.right_op_of_left Q hl)⟩


/-- Right multiplication by \(s\) being surjective on the ideal gives exact lifting at each
specified exponent. -/
theorem left_pow_equation_iff_quotient (P : TwoSidedIdeal R) (a s : R) (n : ℕ)
    (hs : ∀ x ∈ P, ∃ y ∈ P, y * s = x) :
    (∃ b : R, s ^ n * a = b * s) ↔
      ∃ b : P.ringCon.Quotient, (P.ringCon.mk' s) ^ n * P.ringCon.mk' a = b * P.ringCon.mk' s := by
  let π := P.ringCon.mk'
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨π b, by simpa only [map_mul, map_pow] using congrArg π hb⟩
  · rintro ⟨b, hb⟩
    obtain ⟨d, rfl⟩ := P.ringCon.mk'_surjective b
    have hdef : s ^ n * a - d * s ∈ P := (MarkovMaxPI.mk'_eq_zero_iff P _).mp (by
      rw [map_sub, map_mul, map_mul, map_pow, hb, sub_self])
    obtain ⟨y, _, hy⟩ := hs _ hdef
    exact ⟨d + y, by rw [add_mul, hy]; abel⟩

/-- The opposite PI power equation lifts from a reduced quotient whenever the radical
correction can be divided on the right by the chosen element. -/
theorem left_power_of_surjective_mul_right (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] (hd : P_104.right R) (hpi : P_51 P.ringCon.Quotient)
    (a s : R) (hs : ∀ x ∈ P, ∃ y ∈ P, y * s = x) : PowerDenominator.Left a s := by
  let Q := P.ringCon.Quotient
  let π := P.ringCon.mk'
  have hsemi : P_11 Q := fun x hx => IsReduced.eq_zero x ⟨2, by
    rw [pow_two]
    simpa using hx 1⟩
  have hdQ : P_104.left Q := T_101191 ⟨hsemi, hpi, right_distributive_quotient P hd⟩
  obtain ⟨n, hn, b, hb⟩ := PowerDenominator.left_of_pi hdQ hpi (π a) (π s)
  obtain ⟨c, hc⟩ := (left_pow_equation_iff_quotient P a s n hs).mpr ⟨b, hb⟩
  exact ⟨n, hn, c, hc⟩

/-- The fixed-pair correction condition, given for every classical denominator, implies left
Ore for a right distributive ring with reduced PI quotient. -/
theorem left_ore_of_surjective_mul_right (P : TwoSidedIdeal R)
    [IsReduced P.ringCon.Quotient] (hd : P_104.right R) (hpi : P_51 P.ringCon.Quotient)
    (hs : ∀ s ∈ nonZeroDivisors R, ∀ x ∈ P, ∃ y ∈ P, y * s = x) : P_94.left R := by
  refine SerialOre.P_94_left_of_forall_exists fun a s hs' => ?_
  obtain ⟨n, _, b, hb⟩ := left_power_of_surjective_mul_right P hd hpi a s (hs s hs')
  exact ⟨s ^ n, pow_mem hs' n, b, hb⟩

private theorem exists_right_split (hd : P_104.right R) (a b : R) :
    ∃ e c d : R, a * e = b * c ∧ b * (1 - e) = a * d := by
  obtain ⟨e, c, d, h₁, h₂⟩ := DistributiveHelpers.exists_stephenson
    (R := Rᵐᵒᵖ) hd (MulOpposite.op a) (MulOpposite.op b)
  exact ⟨e.unop, c.unop, d.unop, by simpa using congrArg MulOpposite.unop h₁,
    by simpa using congrArg MulOpposite.unop h₂⟩

/-- In the domain-top case, every outsider acts surjectively on the nil ideal from the left. -/
theorem surjective_mul_left_of_domain_quotient (P : TwoSidedIdeal R)
    [IsDomain P.ringCon.Quotient] (hd : P_104.right R)
    (hnil : ∀ x ∈ P, IsNilpotent x) {c : R} (hc : c ∉ P) :
    ∀ p ∈ P, ∃ v ∈ P, c * v = p := by
  let π := P.ringCon.mk'
  have hc' : π c ≠ 0 := fun h => hc ((MarkovMaxPI.mk'_eq_zero_iff P _).mp h)
  intro p hp
  have hp' : π p = 0 := (MarkovMaxPI.mk'_eq_zero_iff P _).mpr hp
  obtain ⟨e, b, d, he, hd'⟩ := exists_right_split hd c p
  have hce : π c * π e = 0 := by rw [← map_mul, he, map_mul, hp', zero_mul]
  have heP : e ∈ P := (MarkovMaxPI.mk'_eq_zero_iff P _).mp
    ((mul_eq_zero.mp hce).resolve_left hc')
  have hdP : d ∈ P := (MarkovMaxPI.mk'_eq_zero_iff P _).mp
    ((mul_eq_zero.mp (show π c * π d = 0 by
      rw [← map_mul, ← hd', map_mul, hp', zero_mul])).resolve_left hc')
  obtain ⟨u, hu⟩ := (hnil e heP).isUnit_one_sub
  refine ⟨d * ↑u⁻¹, P.mul_mem_right _ _ hdP, ?_⟩
  rw [← mul_assoc, ← hd', ← hu, mul_assoc, Units.mul_inv, mul_one]

private theorem mul_eq_zero_of_square_zero (P : TwoSidedIdeal R) (hP : P.asIdeal ^ 2 = ⊥)
    {x y : R} (hx : x ∈ P) (hy : y ∈ P) : x * y = 0 := by
  have hm : x * y ∈ P.asIdeal ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
    exact Ideal.mul_mem_mul hx hy
  rwa [hP, Submodule.mem_bot] at hm

/-- The square-zero module step of R14 for a denominator central in the top. This separates
the actual coefficient calculation from the pointwise left-torsion hypothesis. -/
theorem surjective_mul_right_of_square_zero (P : TwoSidedIdeal R)
    [IsDomain P.ringCon.Quotient] (hd : P_104.right R) (hP : P.asIdeal ^ 2 = ⊥)
    (htors : ∀ p ∈ P, ∃ c ∉ P, c * p = 0) (s : R)
    (hcentral : P.ringCon.mk' s ∈ Subring.center P.ringCon.Quotient)
    (hs : ∀ x : R, x * s = 0 → x = 0) :
    ∀ p ∈ P, ∃ v ∈ P, v * s = p := by
  let π := P.ringCon.mk'
  have hcomm (x : R) {v : R} (hv : v ∈ P) : v * (s * x) = v * (x * s) := by
    have hdef : s * x - x * s ∈ P := (MarkovMaxPI.mk'_eq_zero_iff P _).mp (by
      rw [map_sub, map_mul, map_mul, Subring.mem_center_iff.mp hcentral, sub_self])
    exact sub_eq_zero.mp (by simpa only [mul_sub] using
      mul_eq_zero_of_square_zero P hP hv hdef)
  have hnil : ∀ x ∈ P, IsNilpotent x :=
    fun x hx => ⟨2, by rw [pow_two, mul_eq_zero_of_square_zero P hP hx hx]⟩
  intro p hp
  obtain ⟨c, hc, hcp⟩ := htors p hp
  obtain ⟨v, hv, hcv⟩ := surjective_mul_left_of_domain_quotient P hd hnil hc p hp
  obtain ⟨d, b, e, hpd, hvs⟩ := exists_right_split hd p (v * s)
  have hp0 : p * (1 - d) = 0 := by
    apply hs _
    calc
      p * (1 - d) * s = p * (s * (1 - d)) := by
        rw [mul_assoc, hcomm (1 - d) hp]
      _ = c * ((v * s) * (1 - d)) := by rw [← hcv]; noncomm_ring
      _ = 0 := by rw [hvs, ← mul_assoc, hcp, zero_mul]
  refine ⟨v * b, P.mul_mem_right _ _ hv, ?_⟩
  rw [mul_assoc, ← hcomm b hv, ← mul_assoc, ← hpd]
  exact (sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hp0)).symm


/-- Left coherence forces pointwise left torsion on a square-zero radical with a nondivision,
left quasi-duo domain top. Nondivision is expressed by nonmaximality of the ideal. -/
theorem left_torsion_of_square_zero (P : TwoSidedIdeal R)
    [IsDomain P.ringCon.Quotient] (hd : P_104.right R) (hcoh : P_87.left R)
    (hqd : P_96.left P.ringCon.Quotient) (hP : P.asIdeal ^ 2 = ⊥)
    (hnot : ¬ P.asIdeal.IsMaximal) :
    ∀ p ∈ P, ∃ c ∉ P, c * p = 0 := by
  classical
  let π := P.ringCon.mk'
  have hπ : Function.Surjective π := P.ringCon.mk'_surjective
  have hk : Ideal.comap π ⊥ = P.asIdeal := by
    ext x
    simp only [Ideal.mem_comap, Submodule.mem_bot, TwoSidedIdeal.mem_asIdeal]
    exact MarkovMaxPI.mk'_eq_zero_iff P x
  have hnil : ∀ x ∈ P, IsNilpotent x :=
    fun x hx => ⟨2, by rw [pow_two, mul_eq_zero_of_square_zero P hP hx hx]⟩
  intro p hp
  by_contra! h
  have hp0 : p ≠ 0 := by
    intro hp0
    have h1 : (1 : R) ∉ P := fun h1 =>
      (one_ne_zero : (1 : P.ringCon.Quotient) ≠ 0)
        (by simpa using (MarkovMaxPI.mk'_eq_zero_iff P 1).mpr h1)
    exact h 1 h1 (by rw [hp0, mul_zero])
  have hAnn : leftAnnihilator {p} = P.asIdeal := by
    ext c
    rw [mem_leftAnnihilator_singleton, TwoSidedIdeal.mem_asIdeal]
    exact ⟨fun hc => by_contra fun hc' => h c hc' hc,
      fun hc => mul_eq_zero_of_square_zero P hP hc hp⟩
  have hfg : P.asIdeal.FG := by
    rw [← hAnn, ← ker_mulRight_eq_leftAnnihilator]
    exact FPFSimpleTop.fg_ker_mulRight_of_P_87 hcoh p
  have : Module.Finite R P.asIdeal := Module.Finite.of_fg_top
    ((Submodule.fg_top P.asIdeal).mpr hfg)
  have hn : (⊥ : Submodule R P.asIdeal) ≠ ⊤ := by
    intro hzero
    have hmem : (⟨p, hp⟩ : P.asIdeal) ∈ (⊥ : Submodule R P.asIdeal) := by
      rw [hzero]; exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact hp0 (congrArg Subtype.val hmem)
  obtain ⟨L, hL, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R P.asIdeal)).resolve_left hn
  obtain ⟨w, hw⟩ : ∃ w : P.asIdeal, w ∉ L := by
    by_contra! hw
    exact hL.1 (eq_top_iff.mpr (fun x _ => hw x))
  let Q := P.asIdeal ⧸ L
  have : IsSimpleModule R Q := isSimpleModule_iff_isCoatom.mpr hL
  let z : Q := Submodule.Quotient.mk w
  have hz : z ≠ 0 := fun h => hw ((Submodule.Quotient.mk_eq_zero L).mp h)
  let M : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R Q z)
  have hM : M.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal R hz
  have hmem (r : R) : r ∈ M ↔ r • z = 0 := by simp [M, LinearMap.toSpanSingleton_apply]
  have hPM : P.asIdeal ≤ M := by
    intro r hr
    apply (hmem r).mpr
    change r • (Submodule.Quotient.mk w : Q) = 0
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    have hzero : r • w = 0 := Subtype.ext (mul_eq_zero_of_square_zero P hP hr w.property)
    rw [hzero]
    exact L.zero_mem
  have hcom : Ideal.comap π (M.map π) = M := by
    rw [Ideal.comap_map_of_surjective π hπ, hk, sup_eq_left.mpr hPM]
  have hMq : (M.map π).IsMaximal := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective π hπ hM with ht | hm
    · rw [ht, Ideal.comap_top] at hcom
      exact (hM.out.1 hcom.symm).elim
    · exact hm
  obtain ⟨c, hcM, hcP⟩ : ∃ c ∈ M, c ∉ P := by
    by_contra! hall
    apply hnot
    have hEq : M = P.asIdeal := le_antisymm (fun x hx => hall x hx) hPM
    exact hEq ▸ hM
  obtain ⟨v, hv, hcv⟩ := surjective_mul_left_of_domain_quotient P hd hnil hcP w.val w.property
  let y : Q := Submodule.Quotient.mk (⟨v, hv⟩ : P.asIdeal)
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective R hz y
  have hcb : c * b ∈ M := by
    rw [← hcom]
    change π (c * b) ∈ M.map π
    rw [map_mul]
    exact hqd _ hMq _ (Ideal.mem_map_of_mem π hcM) _
  have hcz : c • y = 0 := by
    rw [← hb, LinearMap.toSpanSingleton_apply, ← mul_smul]
    exact (hmem _).mp hcb
  apply hz
  calc
    z = c • y := by
      change (Submodule.Quotient.mk w : Q) = c • Submodule.Quotient.mk (⟨v, hv⟩ : P.asIdeal)
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hcv.symm)
    _ = 0 := hcz

/-- In the maximal case the square-zero correction follows from a left inverse modulo the ideal. -/
theorem surjective_mul_right_of_square_zero_of_isMaximal (P : TwoSidedIdeal R)
    (hP : P.asIdeal ^ 2 = ⊥) (hmax : P.asIdeal.IsMaximal) {s : R} (hs : s ∉ P) :
    ∀ p ∈ P, ∃ v ∈ P, v * s = p := by
  have htop : P.asIdeal ⊔ Ideal.span {s} = ⊤ := hmax.out.2 _
    (lt_of_le_of_ne le_sup_left fun he => by
      apply hs
      change s ∈ P.asIdeal
      rw [he]
      exact (show Ideal.span {s} ≤ P.asIdeal ⊔ Ideal.span {s} from le_sup_right)
        (Ideal.mem_span_singleton_self s))
  obtain ⟨x, hx, z, hz, hsum⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ P.asIdeal ⊔ Ideal.span {s} by rw [htop]; exact Submodule.mem_top)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  intro p hp
  refine ⟨p * b, P.mul_mem_right _ _ hp, ?_⟩
  calc
    p * b * s = p * (x + b * s) := by
      rw [mul_add, mul_eq_zero_of_square_zero P hP hp hx, zero_add, mul_assoc]
    _ = p := by rw [hsum, mul_one]

/-- For a left coherent square-zero extension, centrality in the domain top suffices for
right surjectivity of a regular denominator on the radical. -/
theorem surjective_mul_right_of_coherent_square_zero (P : TwoSidedIdeal R)
    [IsDomain P.ringCon.Quotient] (hd : P_104.right R) (hcoh : P_87.left R)
    (hqd : P_96.left P.ringCon.Quotient) (hP : P.asIdeal ^ 2 = ⊥) (s : R)
    (hcentral : P.ringCon.mk' s ∈ Subring.center P.ringCon.Quotient)
    (hs : s ∈ nonZeroDivisors R) : ∀ p ∈ P, ∃ v ∈ P, v * s = p := by
  by_cases hm : P.asIdeal.IsMaximal
  · apply surjective_mul_right_of_square_zero_of_isMaximal P hP hm
    intro hsP
    have hs0 := (mem_nonZeroDivisors_iff.mp hs).2 s
      (mul_eq_zero_of_square_zero P hP hsP hsP)
    have h1 := (mem_nonZeroDivisors_iff.mp hs).2 1 (by rw [hs0, mul_zero])
    exact (one_ne_zero : (1 : P.ringCon.Quotient) ≠ 0)
      (by simpa using congrArg (P.ringCon.mk') h1)
  · exact surjective_mul_right_of_square_zero P hd hP
      (left_torsion_of_square_zero P hd hcoh hqd hP hm) s hcentral
      (mem_nonZeroDivisors_iff.mp hs).2

/-- A left coherent right distributive square-zero extension with commutative domain top has
exponent-one left Ore equations for regular denominators. -/
theorem left_power_one_of_commutative_square_zero (P : TwoSidedIdeal R)
    [IsDomain P.ringCon.Quotient] (hd : P_104.right R) (hcoh : P_87.left R)
    (hP : P.asIdeal ^ 2 = ⊥)
    (hcomm : ∀ a b : P.ringCon.Quotient, a * b = b * a)
    (a s : R) (hs : s ∈ nonZeroDivisors R) : ∃ b : R, s * a = b * s := by
  have hqd : P_96.left P.ringCon.Quotient := fun M _ x hx y => by
    rw [hcomm x y]
    exact Ideal.mul_mem_left _ _ hx
  have hcentral := Subring.mem_center_iff.mpr (fun x => hcomm x (P.ringCon.mk' s))
  obtain ⟨b, hb⟩ := (left_pow_equation_iff_quotient P a s 1
    (surjective_mul_right_of_coherent_square_zero P hd hcoh hqd hP s hcentral hs)).mpr
    ⟨P.ringCon.mk' a, by rw [pow_one, hcomm]⟩
  exact ⟨b, by simpa only [pow_one] using hb⟩


/-- A central positive power of the image of a regular denominator suffices for an opposite
power equation in a coherent square-zero extension of a PI domain. -/
theorem left_power_of_coherent_square_zero_of_central_power (P : TwoSidedIdeal R)
    [IsDomain P.ringCon.Quotient] (hd : P_104.right R) (hcoh : P_87.left R)
    (hpi : P_51 P.ringCon.Quotient) (hP : P.asIdeal ^ 2 = ⊥)
    (a s : R) (hs : s ∈ nonZeroDivisors R)
    (hcentral : ∃ k : ℕ, 0 < k ∧ P.ringCon.mk' (s ^ k) ∈ Subring.center P.ringCon.Quotient) :
    PowerDenominator.Left a s := by
  let Q := P.ringCon.Quotient
  have hsemi : P_11 Q := fun x hx => IsReduced.eq_zero x ⟨2, by
    rw [pow_two]
    simpa using hx 1⟩
  have hqd : P_96.left Q := DistributiveQuasiDuo.P_96_left_of_P_104_left
    (T_101191 ⟨hsemi, hpi, right_distributive_quotient P hd⟩)
  obtain ⟨k, hk, hcentral⟩ := hcentral
  apply left_power_of_surjective_mul_right P hd hpi a s
  intro p hp
  obtain ⟨v, hv, hv'⟩ := surjective_mul_right_of_coherent_square_zero
    P hd hcoh hqd hP (s ^ k) hcentral (pow_mem hs k) p hp
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨v * s ^ k, P.mul_mem_right _ _ hv, by rw [mul_assoc, ← pow_succ, hv']⟩

/-- Right surjectivity on a lower ideal together with surjectivity modulo it gives right
surjectivity on the larger ideal. -/
theorem surjective_mul_right_of_layer (P J : TwoSidedIdeal R) (hJP : J ≤ P) (s : R)
    (hlower : ∀ x ∈ J, ∃ y ∈ J, y * s = x)
    (hlayer : ∀ x ∈ P, ∃ y ∈ P, x - y * s ∈ J) :
    ∀ x ∈ P, ∃ y ∈ P, y * s = x := by
  intro x hx
  obtain ⟨y, hy, hdef⟩ := hlayer x hx
  obtain ⟨z, hz, hz'⟩ := hlower _ hdef
  exact ⟨y + z, P.add_mem hy (hJP hz), by rw [add_mul, hz']; abel⟩

end DartLean.CoherentPIRadical
