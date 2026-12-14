module

public import DartLean.Slop.RingTheorems.T_102199.CommutatorIdeals

@[expose] public section

/-! # The separated quotient of the commutator filtration -/

/-! ## The separated quotient of a duo ring

We use ideals upstairs throughout. The separated quotient has kernel the
intersection of the closed powers. Its supports are the finitely many
completely prime ideals above this kernel missing the commutator ideal.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

/-- Support and closedness conclusions for the separated quotient. -/
structure SeparatedData (R : Type u) [Ring R] (K : ℕ → Ideal R) where
  closed : ∀ I : Ideal R, (⨅ n, I ⊔ K n) = I ⊔ iInf K
  indexCount : ℕ
  P : Fin indexCount → Ideal R
  prime : ∀ i x y, x * y ∈ P i → x ∈ P i ∨ y ∈ P i
  incomparable : ∀ i j, i ≠ j → ¬ P i ≤ P j
  le : ∀ i, iInf K ≤ P i
  h : R
  mem : h ∈ commutatorIdeal R
  avoid : ∀ i, h ∉ P i
  deep : ∀ I : Ideal R, ∃ n, ∀ x ∈ K n, (∀ i, I ≤ P i → x ∈ P i) → x ∈ I ⊔ iInf K
  torsionBound : ∃ n : ℕ, ∀ x, (∀ i, x ∈ P i) → ∀ y ∈ commutatorIdeal R ^ n, y * x ∈ iInf K

/-- Finite-truncation and closed-coset input for the separated quotient. -/
structure SeparatedHyp (K : ℕ → Ideal R) where
  left : P_84.left R
  right : P_84.right R
  rad : commutatorIdeal R ≤ Ring.jacobson R
  anti : Antitone K
  power : ∀ n : ℕ, commutatorIdeal R ^ n ≤ K n
  mul : ∀ m n, K m * K n ≤ K (m + n)
  C : Ideal R → Prop
  trunc : ∀ n I, K n ≤ I → C I
  fg : ∀ I : Ideal R, I.FG → C I
  inf : C (iInf K)
  sup : ∀ I J, C I → C J → C (I ⊔ J)
  image : ∀ y : R, ∀ I, C I → C (Ideal.span {y} * I)
  preimage : ∀ y : R, ∀ I, C I → ∃ J, C J ∧ ∀ x, x ∈ J ↔ y * x ∈ I
  closure : ∀ n I, C I → commutatorIdeal R ^ n ≤ I → K n ≤ I
  solve : ∀ {ι : Type} (I : ι → Ideal R) (c : ι → R), (∀ i, C (I i)) →
    (∀ s : Finset ι, ∃ d, ∀ i ∈ s, d - c i ∈ I i) → ∃ d, ∀ i, d - c i ∈ I i
  redundant : ∀ n (x : ℕ → R), ∃ i, x i ∈ Ideal.span (x '' {j | j ≠ i}) ⊔ K n

open scoped Pointwise

namespace SeparatedHyp

variable {K : ℕ → Ideal R} (a : SeparatedHyp K)

local notation "H" => commutatorIdeal R

include a

theorem solve_inter {I : Ideal R} (hI : a.C I) (J : ℕ → Ideal R) (hJ : ∀ n, a.C (J n))
    (hanti : Antitone J) {x : R} (hx : ∀ n, x ∈ I ⊔ J n) : x ∈ I ⊔ iInf J := by
  let L : Option ℕ → Ideal R := fun o => o.elim I J
  let c : Option ℕ → R := fun o => o.elim x (fun _ => 0)
  have hc : ∀ i, a.C (L i) := by
    rintro (_ | i)
    · exact hI
    · exact hJ i
  obtain ⟨d, hd⟩ := a.solve L c hc (by
    intro s
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hx (s.sup (fun o => o.getD 0)))
    refine ⟨q, ?_⟩
    rintro (_|i) hi
    · change q - x ∈ I
      rwa [← hpq, sub_add_cancel_right, neg_mem_iff]
    · change q - 0 ∈ J i
      rw [sub_zero]
      exact hanti (Finset.le_sup (f := fun o => o.getD 0) hi) hq)
  refine Submodule.mem_sup.mpr ⟨-(d - x), neg_mem (hd none), d, ?_, by abel⟩
  exact (Submodule.mem_iInf _).mpr fun n => by simpa [L, c] using hd (some n)

theorem closed_inter {I : Ideal R} (hI : a.C I) {x : R}
    (hx : ∀ n, x ∈ I ⊔ K n) : x ∈ I ⊔ iInf K :=
  a.solve_inter hI K (fun n => a.trunc n _ le_rfl) a.anti hx

theorem right_mem_span_mul {x y : R} {I : Ideal R} :
    x ∈ Ideal.span {y} * I ↔ ∃ z ∈ I, y * z = x := by
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro v hv b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      obtain ⟨d, hd⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right a.right c y
      exact ⟨d*b, I.mul_mem_left d hb, by rw [← mul_assoc, ← hd]⟩
    · rintro b c ⟨d, hd, he⟩ ⟨e, he', hf⟩
      exact ⟨d+e, add_mem hd he', by rw [mul_add, he, hf]⟩
  · rintro ⟨z, hz, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz

theorem mk_preimage (y : R) {I : Ideal R} (hI : a.C I) :
    ∃ J, a.C J ∧ ∀ x, x ∈ J ↔ y * x ∈ I := a.preimage y I hI

theorem fg_mul {I J : Ideal R} (hi : I.FG) (hj : J.FG) : (I * J).FG := by
  obtain ⟨s, rfl⟩ := hi
  obtain ⟨t, rfl⟩ := hj
  let _ := a.left (Ideal.span (s : Set R))
  rw [show (Submodule.span R (s : Set R) : Ideal R) * Submodule.span R (t : Set R) =
      Ideal.span ((s : Set R) * (t : Set R)) from Ideal.span_mul_span _ _]
  exact Submodule.fg_span (s.finite_toSet.mul t.finite_toSet)

theorem fg_pow {I : Ideal R} (hi : I.FG) (n : ℕ) : (I ^ n).FG := by
  let _ := a.left I
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact (show (⊤ : Submodule R R).FG from Module.Finite.fg_top)
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]
    exact a.fg_mul hi ih

theorem nakayama {F I : Ideal R} (hf : F.FG) (hle : F ≤ I ⊔ H * F) : F ≤ I := by
  have he : Submodule.map I.mkQ F = ⊥ := by
    refine (Submodule.FG.map I.mkQ hf).eq_bot_of_le_jacobson_smul ?_
    rw [← Submodule.map_smul'']
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hle hx)
    refine Submodule.mem_map.mpr ⟨v, ?_, ?_⟩
    · exact (Ideal.mul_mono a.rad (le_refl F)) hv
    · rw [map_add, Submodule.mkQ_apply I u, (Submodule.Quotient.mk_eq_zero I).mpr hu, zero_add]
  intro x hx
  exact (Submodule.Quotient.mk_eq_zero I).mp
    (show I.mkQ x ∈ (⊥ : Submodule R (R ⧸ I)) from he ▸ Submodule.mem_map_of_mem hx)

end SeparatedHyp

end DartLean.T102199

/-! ## A finite ideal cofinal with the commutator powers

Mixed comparison and compactness patch single-coordinate multipliers.
A failure of cofinality would produce an infinite irredundant sequence
modulo the second closed power.
-/

namespace DartLean.T102199.SeparatedHyp

universe u

variable {R : Type u} [Ring R] {K : ℕ → Ideal R} (a : SeparatedHyp K)

local notation "H" => commutatorIdeal R

include a

open MulOpposite

theorem compare (x y : R) {h : R} (hh : h ∈ H) :
    ∃ b : R, x * b ∈ Ideal.span {y} ∧ y * (h - b) ∈ Ideal.span {x} := by
  have hop : op h ∈ commutatorIdeal Rᵐᵒᵖ := by
    let _ := a.right (commutatorIdeal Rᵐᵒᵖ)
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, q, rfl⟩ := hx
      rw [op_sub, op_mul, op_mul]
      exact sub_mul_comm_mem_commutatorIdeal _ _
    | zero => simp
    | add x y _ _ hx hy => rw [op_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, op_mul]
      exact Ideal.mul_mem_right _ _ hx
  obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp
    (commutatorIdeal_le_sup_colon a.right (RingProperty.right_op_of_left R a.left) (op x) (op y) hop)
  have aux {x y : R} {b : Rᵐᵒᵖ} (hb : b ∈ (Ideal.span {op y}).colon ({op x} : Set Rᵐᵒᵖ)) :
      x * b.unop ∈ Ideal.span {y} := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_colon_singleton.mp hb)
    let _ := a.left (Ideal.span {y})
    have hd' : y * d.unop = x * b.unop := congrArg unop hd
    exact hd' ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have he' : b.unop + c.unop = h := congrArg unop he
  exact ⟨b.unop, aux hb, by rw [← he', add_sub_cancel_left]; exact aux hc⟩

private theorem next_obstruction {G : Ideal R} (hg : G.FG) {y : R} {h : R} (hh : h ∈ H)
    (hy : y * h ∉ G ⊔ iInf K) :
    ∃ b ∈ H, ∃ n, y * b ∉ G ⊔ Ideal.span {y} * K 2 ⊔ K n := by
  let L := G ⊔ iInf K
  let Y := Ideal.span {y}
  let _ := a.left L
  let _ := a.left H
  let _ := a.left Y
  have hL : a.C L := a.sup _ _ (a.fg _ hg) a.inf
  by_contra! hcon
  have hmem : ∀ b ∈ H, y * b ∈ L ⊔ Y * K 2 := by
    intro b hb
    have hu := a.closed_inter (a.sup G (Y * K 2) (a.fg _ hg)
      (a.image y _ (a.trunc 2 _ le_rfl))) (hcon b hb)
    rwa [sup_right_comm] at hu
  have step (n : ℕ) : Y * K (n+1) ≤ L ⊔ Y * K (n+2) := by
    obtain ⟨J, hJ, hpre⟩ := a.mk_preimage y (a.sup _ _ hL
      (a.image y _ (a.trunc (n+2) _ le_rfl)))
    suffices h : H ^ (n + 1) ≤ J by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := a.right_mem_span_mul.mp hx
      exact (hpre _).mp (a.closure _ _ hJ h hb)
    rw [Ideal.IsTwoSided.pow_succ]
    apply Ideal.mul_le.mpr
    intro b hb c hc
    apply (hpre _).mpr
    rw [← mul_assoc]
    obtain ⟨d, hd, v, hv, he⟩ := Submodule.mem_sup.mp (hmem b hb)
    obtain ⟨t, ht, rfl⟩ := a.right_mem_span_mul.mp hv
    rw [← he, add_mul, mul_assoc]
    refine Submodule.add_mem_sup (L.mul_mem_right c hd) (a.right_mem_span_mul.mpr ?_)
    exact ⟨_, by rw [Nat.add_comm n]; exact a.mul 2 n (Ideal.mul_mem_mul ht (a.power n hc)), rfl⟩
  have hdeep (n : ℕ) : y * h ∈ L ⊔ Y * K (n + 1) := by
    induction n with
    | zero => exact Submodule.mem_sup_right (a.right_mem_span_mul.mpr
        ⟨h, a.power 1 (by rwa [Submodule.pow_one]), rfl⟩)
    | succ n ih => exact (sup_le le_sup_left (step n)) ih
  apply hy
  have he : y * h ∈ L ⊔ iInf K := a.closed_inter hL (fun n =>
    (sup_le_sup_left (Ideal.mul_le_right.trans (a.anti (Nat.le_succ n))) L) (hdeep n))
  rwa [show L ⊔ iInf K = L from sup_eq_left.mpr le_sup_right] at he

private theorem patch (y : ℕ → R) (J : ℕ → Ideal R) (hj : ∀ i, a.C (J i))
    (hoff : ∀ i j, i ≠ j → y j ∈ J i) (i : ℕ) {h : R} (hh : h ∈ H) :
    ∃ b, y i * (h - b) ∈ J i ∧ ∀ j, j ≠ i → y j * b ∈ J j := by
  classical
  choose L hL hp using fun j => a.mk_preimage (y j) (hj j)
  let c (j : ℕ) := if j = i then h else 0
  obtain ⟨b, hb⟩ := a.solve L c hL (by
    intro s
    let u := ∑ j ∈ s.erase i, y j
    obtain ⟨b, hb, hi⟩ := a.compare u (y i) hh
    refine ⟨b, fun j hjs => (hp j _).mpr ?_⟩
    by_cases hji : j = i
    · subst j
      rw [show c i = h by simp [c], ← neg_sub, mul_neg]
      refine neg_mem ((Ideal.span_singleton_le_iff_mem (J i)).mpr ?_ hi)
      exact Submodule.sum_mem _ fun k hk => hoff i k (Finset.mem_erase.mp hk).1.symm
    · rw [show c j = 0 by simp [c,hji], sub_zero]
      let _ := a.left (J j)
      have hu : u * b ∈ J j := (Ideal.span_singleton_le_iff_mem _).mpr (hoff j i hji) hb
      have hsum : u - y j ∈ J j := by
        have hje := Finset.mem_erase.mpr ⟨hji, hjs⟩
        rw [show u = y j + ∑ k ∈ (s.erase i).erase j, y k from
          (Finset.add_sum_erase _ y hje).symm, add_sub_cancel_left]
        exact Submodule.sum_mem _ fun k hk => hoff j k (Finset.mem_erase.mp hk).1.symm
      have := (J j).sub_mem hu ((J j).mul_mem_right b hsum)
      rwa [sub_mul, sub_sub_cancel] at this)
  refine ⟨b, ?_, fun j hji => ?_⟩
  · have := (hp i _).mp (neg_mem (hb i))
    rw [neg_sub, show c i = h by simp [c]] at this
    exact this
  · simpa [c,hji] using (hp j _).mp (hb j)

private theorem contradiction (y b : ℕ → R) (J : ℕ → Ideal R)
    (hj : ∀ i, a.C (J i)) (hoff : ∀ i j, i ≠ j → y j ∈ J i)
    (hb : ∀ i, b i ∈ H) (hdiag : ∀ i, y i * b i ∉ J i ⊔ Ideal.span {y i} * K 2) :
    False := by
  choose p hp hzero using fun i => a.patch y J hj hoff i (hb i)
  obtain ⟨i, hi⟩ := a.redundant 2 p
  apply hdiag i
  obtain ⟨z, hz, v, hv, he⟩ := Submodule.mem_sup.mp hi
  obtain ⟨L, _, hL⟩ := a.mk_preimage (y i) (hj i)
  have hz' : y i * z ∈ J i := by
    refine (hL _).mp ((Ideal.span_le.mpr ?_) hz)
    rintro _ ⟨j, hji, rfl⟩
    exact (hL _).mpr (hzero j i (Ne.symm hji))
  have hs := (J i).add_mem (hp i) hz'
  have := Submodule.add_mem_sup hs
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (y i)) hv)
  rwa [mul_sub, ← he, mul_add, sub_add, add_sub_cancel_left, sub_add_cancel] at this

/-- Some finite list in the commutator ideal generates an ideal containing
a power of it modulo the intersection of the closed powers. -/
theorem finite_cover :
    ∃ F : Ideal R, F.FG ∧ F ≤ H ∧ ∃ m : ℕ, H ^ m ≤ F ⊔ iInf K := by
  classical
  by_contra! h
  let S := {s : Ideal R × ℕ // s.1.FG ∧ s.1 ≤ H ∧ 1 ≤ s.2}
  let G (s : S) := s.val.1
  let M (s : S) := s.val.2
  let _ := a.left H
  have step (s : S) : ∃ y ∈ H ^ M s, ∃ b ∈ H, ∃ n,
      y * b ∉ G s ⊔ Ideal.span {y} * K 2 ⊔ K n := by
    have hn := h (G s) s.property.1 s.property.2.1 (M s + 1)
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one, Ideal.mul_le] at hn
    push Not at hn
    obtain ⟨y, hy, b, hb, hne⟩ := hn
    exact ⟨y, hy, a.next_obstruction s.property.1 hb hne⟩
  choose Y hY B hB N hN using step
  let next (s : S) : S := ⟨(G s ⊔ Ideal.span {Y s}, M s + N s),
    Submodule.FG.sup s.property.1 (Submodule.fg_span_singleton _),
    sup_le s.property.2.1 ((Ideal.span_singleton_le_iff_mem H).mpr
      ((show H ^ M s ≤ H from (Ideal.pow_le_pow_right s.property.2.2).trans
        (le_of_eq (Submodule.pow_one _))) (hY s))), s.property.2.2.trans (Nat.le_add_right _ _)⟩
  let t (i : ℕ) : S := Nat.rec ⟨(⊥,1), Submodule.fg_bot, bot_le, le_rfl⟩ (fun _ s => next s) i
  have hg : Monotone fun i => G (t i) := monotone_nat_of_le_succ (fun i =>
    show G (t i) ≤ G (t i) ⊔ Ideal.span {Y (t i)} from le_sup_left)
  have hm : Monotone fun i => M (t i) := monotone_nat_of_le_succ (fun i =>
    Nat.le_add_right (M (t i)) (N (t i)))
  let J (i : ℕ) := G (t i) ⊔ K (M (t (i+1)))
  refine a.contradiction (fun i => Y (t i)) (fun i => B (t i)) J
    (fun i => a.trunc _ _ le_sup_right) ?_ (fun _ => hB _) ?_
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Submodule.mem_sup_right (a.anti (hm (Nat.succ_le_of_lt hlt)) (a.power _ (hY _)))
    · have hmem : Y (t j) ∈ G (t (j+1)) := Submodule.mem_sup_right
        (Ideal.mem_span_singleton_self _)
      exact Submodule.mem_sup_left (hg (Nat.succ_le_of_lt hgt) hmem)
  · intro i hi
    apply hN (t i)
    unfold J at hi
    rw [sup_right_comm] at hi
    exact (sup_le_sup_left (a.anti (Nat.le_add_left (N (t i)) (M (t i)))) _) hi

end DartLean.T102199.SeparatedHyp

/-! ## Completely prime supports of the separated quotient

Finite generation up to a power provides both a prime avoidance argument
and a uniform bound on the depth at which each support can be detected.
-/

namespace DartLean.T102199.SeparatedHyp

universe u

variable {R : Type u} [Ring R] {K : ℕ → Ideal R} (a : SeparatedHyp K)

local notation "H" => commutatorIdeal R

include a

/-- The relevant prime ideals, recorded before taking the quotient. -/
def Supports (K : ℕ → Ideal R) :=
  {P : Ideal R // iInf K ≤ P ∧ ¬ commutatorIdeal R ≤ P ∧
    ∀ x y, x * y ∈ P → x ∈ P ∨ y ∈ P}

private theorem prod_aux {I J L : Ideal R} :
    (I ⊔ L) * (J ⊔ L) ≤ I * J ⊔ L := by
  let _ := a.left L
  rw [Ideal.sup_mul, Ideal.mul_sup]
  exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
    (Ideal.mul_le_left.trans le_sup_right)

theorem power_cover {F : Ideal R} (hfg : F.FG) {m : ℕ} (hm : H ^ m ≤ F ⊔ iInf K)
    (n : ℕ) : K (m * n) ≤ F ^ n ⊔ iInf K := by
  let _ := a.left F
  let _ := a.left H
  apply a.closure _ _ (a.sup _ _ (a.fg _ (a.fg_pow hfg n)) a.inf)
  induction n with
  | zero => rw [Nat.mul_zero, Submodule.pow_zero, Submodule.pow_zero]; exact le_sup_left
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, Ideal.IsTwoSided.pow_add, Ideal.IsTwoSided.pow_succ]
    exact (Ideal.mul_mono hm ih).trans a.prod_aux

/-- An ideal containing no commutator power is contained in a relevant prime. -/
theorem prime_over {I : Ideal R} (hi : iInf K ≤ I) (hn : ∀ n : ℕ, ¬ K n ≤ I) :
    ∃ P : Supports K, I ≤ P.val := by
  obtain ⟨F, hfg, hF, m, hm⟩ := a.finite_cover
  let S : Set (Ideal R) := {J | ∀ n : ℕ, ¬ F ^ n ≤ J}
  have hiS : I ∈ S := fun n h => hn _ ((a.power_cover hfg hm n).trans (sup_le h hi))
  have hu (C : Set (Ideal R)) (hC : C ⊆ S) (hc : IsChain (· ≤ ·) C) (k) (hk : k ∈ C) :
      ∃ J ∈ S, ∀ I ∈ C, I ≤ J := by
    refine ⟨sSup C, ?_, fun _ h => le_sSup h⟩
    intro n h
    have hcpt := (Submodule.fg_iff_compact _).mp (a.fg_pow hfg n)
    obtain ⟨L, hl, hle⟩ := hcpt C (sSup C) ⟨_, hk⟩ hc.directedOn (isLUB_sSup C) h
    exact hC hl n hle
  obtain ⟨P, hip, hP⟩ := zorn_le_nonempty₀ S hu I hiS
  have hnP : ¬ H ≤ P := fun h => hP.1 1 (by rw [Submodule.pow_one]; exact hF.trans h)
  refine ⟨⟨P, hi.trans hip, hnP, ?_⟩, hip⟩
  intro x y hxy
  have hit {z : R} (hz : z ∉ P) : ∃ n : ℕ, F ^ n ≤ Ideal.span {z} ⊔ P := by
    by_contra! h
    exact hz (hP.2 h le_sup_right (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)))
  by_contra! h
  obtain ⟨i, hi⟩ := hit h.1
  obtain ⟨j, hj⟩ := hit h.2
  let _ := a.left F
  let _ := a.left (Ideal.span {x})
  apply hP.1 (i+j)
  rw [Ideal.IsTwoSided.pow_add]
  refine ((Ideal.mul_mono hi hj).trans a.prod_aux).trans (sup_le ?_ le_rfl)
  rw [Ideal.span_singleton_mul_span_singleton]
  exact (Ideal.span_singleton_le_iff_mem _).mpr hxy

private theorem misses (P : Supports K) (n : ℕ) : ¬ H ^ n ≤ P.val := by
  let _ := a.left H
  obtain ⟨x, hx, hxp⟩ := not_le_iff_exists_mem_notMem.mp P.property.2.1
  have hxn : x ^ n ∈ H ^ n ∧ x ^ n ∉ P.val := by
    induction n with
    | zero =>
      rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top]
      exact ⟨Submodule.mem_top, fun h => hxp ((Ideal.eq_top_iff_one _ |>.mpr h).symm ▸
        (show x ∈ (⊤ : Ideal R) from Submodule.mem_top))⟩
    | succ n ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact ⟨Ideal.mul_mem_mul hx ih.1, fun h =>
        (P.property.2.2 _ _ h).elim hxp ih.2⟩
  exact fun h => hxn.2 (h hxn.1)

theorem depth : ∃ N, ∀ P : Supports K, ¬ H * H ≤ P.val ⊔ K N := by
  obtain ⟨F, hfg, hf, m, hm⟩ := a.finite_cover
  refine ⟨m * 3, fun P hp => ?_⟩
  let _ := a.left F
  have hs : F ^ 2 ≤ P.val ⊔ H * F ^ 2 := by
    have hf2 : F ^ 2 ≤ H * H := by
      rw [show (2 : ℕ) = 1+1 from rfl, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mono hf hf
    refine hf2.trans (hp.trans (sup_le le_sup_left ?_))
    refine (a.power_cover hfg hm 3).trans (sup_le ?_ (P.property.1.trans le_sup_left))
    rw [show (3 : ℕ) = 2+1 from rfl, Ideal.IsTwoSided.pow_succ]
    exact (Ideal.mul_mono hf le_rfl).trans le_sup_right
  have hle := a.nakayama (a.fg_pow hfg 2) hs
  exact a.misses P (m * 2) ((a.power _).trans
    ((a.power_cover hfg hm 2).trans (sup_le hle P.property.1)))

/-- Simultaneous comparison with all powers of a commutator-ideal element. -/
theorem compare_all (y : R) {z h : R} (hz : z ∈ H) (hh : h ∈ H) (N : ℕ) :
    ∃ b c u : R, b + u + c = h ∧ u ∈ K N ∧ y * c ∈ iInf K ∧
      ∃ n : ℕ, z ^ n * b ∈ Ideal.span {y} := by
  let _ := a.left H
  let A : Ideal R :=
    { carrier := {b | ∃ n : ℕ, z ^ n * b ∈ Ideal.span {y}}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro b c ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [mul_add]
        apply add_mem
        · rw [Nat.add_comm, pow_add, mul_assoc]
          exact Ideal.mul_mem_left _ _ hn
        · rw [pow_add, mul_assoc]
          exact Ideal.mul_mem_left _ _ hm
      smul_mem' := by
        rintro t b ⟨n, hn⟩
        obtain ⟨v, hv⟩ := DuoDistributive.exists_mul_eq_of_duo a.left (z ^ n) t
        refine ⟨n, ?_⟩
        rw [smul_eq_mul, ← mul_assoc, ← hv, mul_assoc]
        exact Ideal.mul_mem_left _ _ hn }
  choose J hj he using (fun n => a.mk_preimage y (a.trunc n _ le_rfl))
  have hanti : Antitone J := fun _ _ h _ hx => (he _ _).mpr (a.anti h ((he _ _).mp hx))
  have him (n : ℕ) : h ∈ A ⊔ K N ⊔ J n := by
    obtain ⟨b, hb, hc⟩ := a.compare (z ^ n) y hh
    refine Submodule.mem_sup.mpr ⟨b, Submodule.mem_sup_left (show b ∈ A from ⟨n,hb⟩),
      h-b, (he n _).mpr ?_, by abel⟩
    refine a.power n ((Ideal.span_singleton_le_iff_mem _).mpr ?_ hc)
    clear hb hc
    induction n with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hz ih
  obtain ⟨d,hd,c,hc,hdc⟩ := Submodule.mem_sup.mp
    (a.solve_inter (a.trunc N _ (show K N ≤ A ⊔ K N from le_sup_right)) J hj hanti him)
  obtain ⟨b,hb,u,hu,rfl⟩ := Submodule.mem_sup.mp hd
  exact ⟨b,c,u,hdc,hu,(Submodule.mem_iInf _).mpr fun n =>
    (he n c).mp ((Submodule.mem_iInf J).mp hc n),hb⟩

omit a in
theorem not_mem_pow {P : Supports K} {z : R} (hz : z ∉ P.val) (n : ℕ) :
    z ^ n ∉ P.val := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact fun h => hz ((Ideal.eq_top_iff_one _ |>.mpr h).symm ▸
      (show z ∈ (⊤ : Ideal R) from Submodule.mem_top))
  | succ n ih =>
    rw [pow_succ]
    exact fun h => (P.property.2.2 _ _ h).elim ih hz

theorem separate (P : Supports K) {y : R} (hy : y ∈ P.val) :
    ∃ c ∉ P.val, y * c ∈ iInf K := by
  obtain ⟨N, hN⟩ := a.depth
  obtain ⟨z,hz,hzp⟩ := not_le_iff_exists_mem_notMem.mp P.property.2.1
  obtain ⟨h,hh,hout⟩ := not_le_iff_exists_mem_notMem.mp (show ¬ H ≤ P.val ⊔ K N from
    fun h => hN P (Ideal.mul_le_right.trans h))
  obtain ⟨b,c,u,rfl,hu,hc,n,hb⟩ := a.compare_all y hz hh N
  have hb' : b ∈ P.val := (P.property.2.2 _ _
    ((Ideal.span_singleton_le_iff_mem _).mpr hy hb)).resolve_left (not_mem_pow hzp n)
  exact ⟨c,fun h => hout (add_mem (Submodule.add_mem_sup hb' hu) (Submodule.mem_sup_left h)),hc⟩

theorem incomparable {P Q : Supports K} (hne : P ≠ Q) : ¬ P.val ≤ Q.val := by
  intro h
  apply hne
  refine Subtype.ext (le_antisymm h ?_)
  intro x hx
  obtain ⟨c,hc,he⟩ := a.separate Q hx
  exact (P.property.2.2 _ _ (P.property.1 he)).resolve_right (fun hc' => hc (h hc'))

/-- Distinct supports have disjoint basic neighborhoods. An infinite
sequence of disjoint neighborhoods contradicts finite rank modulo a
single fixed closed power. -/
theorem finite_supports : Finite (Supports K) := by
  classical
  by_contra hn
  let X := Supports K
  have : Infinite X := not_finite_iff_infinite.mp hn
  let O (x : R) : Set X := {P | x ∉ P.val}
  let _ : TopologicalSpace X := TopologicalSpace.generateFrom (Set.range O)
  have hopen (x : R) : IsOpen (O x) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩
  have hbasis : TopologicalSpace.IsTopologicalBasis (Set.range O) := by
    refine ⟨?_, ?_, rfl⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ P hP
      refine ⟨O (x*y), ⟨_,rfl⟩, fun h => (P.property.2.2 _ _ h).elim hP.1 hP.2, ?_⟩
      intro Q hQ
      let _ := a.left Q.val
      exact ⟨fun h => hQ (Q.val.mul_mem_right _ h), fun h => hQ (Q.val.mul_mem_left _ h)⟩
    · refine Set.eq_univ_of_forall fun P => Set.mem_sUnion.mpr ?_
      obtain ⟨x,_,hx⟩ := not_le_iff_exists_mem_notMem.mp P.property.2.1
      exact ⟨O x, ⟨x,rfl⟩, hx⟩
  let _ : T2Space X := ⟨by
    intro P Q hpq
    obtain ⟨y,hy,hy'⟩ := not_le_iff_exists_mem_notMem.mp (a.incomparable hpq)
    obtain ⟨c,hc,he⟩ := a.separate P hy
    refine ⟨O c,O y,hopen _,hopen _,hc,hy',Set.disjoint_left.mpr ?_⟩
    exact fun S hs ht => (S.property.2.2 _ _ (S.property.1 he)).elim ht hs⟩
  obtain ⟨V,hV,ho,hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  have choosePoint (i : ℕ) : ∃ P : X, ∃ y : R, y ∉ P.val ∧ O y ⊆ V i := by
    obtain ⟨P,hP⟩ := (hV i).nonempty
    obtain ⟨_,⟨y,rfl⟩,hy,hsub⟩ := hbasis.exists_subset_of_mem_open hP (ho i)
    exact ⟨P,y,hy,hsub⟩
  choose P Y hY hs using choosePoint
  obtain ⟨N,hN⟩ := a.depth
  have chooseCoef (i : ℕ) : ∃ x : R, x ∉ (P i).val ⊔ K N ∧
      ∀ j, j ≠ i → x ∈ (P j).val := by
    have hu := hN (P i)
    rw [Ideal.mul_le] at hu
    push Not at hu
    obtain ⟨z,hz,h,hh,hout⟩ := hu
    obtain ⟨b,c,u,rfl,huk,hc,n,hb⟩ := a.compare_all (Y i) hz hh N
    have hcp : c ∈ (P i).val :=
      ((P i).property.2.2 _ _ ((P i).property.1 hc)).resolve_left (hY i)
    refine ⟨z*b, ?_, ?_⟩
    · intro hz'
      apply hout
      rw [mul_add,mul_add]
      exact add_mem (add_mem hz' (Submodule.mem_sup_right ((K N).mul_mem_left _ huk)))
        (Submodule.mem_sup_left ((P i).val.mul_mem_left _ hcp))
    · intro j hji
      have hy : Y i ∈ (P j).val := by
        by_contra h
        exact Set.disjoint_left.mp (hd hji) (hs j (hY j)) (hs i h)
      let _ := a.left (P j).val
      by_cases hjz : z ∈ (P j).val
      · exact (P j).val.mul_mem_right b hjz
      have hjb : b ∈ (P j).val := ((P j).property.2.2 _ _
        ((Ideal.span_singleton_le_iff_mem _).mpr hy hb)).resolve_left (not_mem_pow hjz n)
      exact (P j).val.mul_mem_left _ hjb
  choose x hx hother using chooseCoef
  obtain ⟨i,hi⟩ := a.redundant N x
  apply hx i
  refine (sup_le_sup_right (Ideal.span_le.mpr ?_) (K N)) hi
  rintro _ ⟨j,hji,rfl⟩
  exact hother j i (Ne.symm hji)

end DartLean.T102199.SeparatedHyp

/-! ## Torsion in the separated commutator quotient

An element vanishing on all prime supports is killed by a power of the
commutator ideal. Nested closed cosets supply a single exponent valid
for every such element.
-/

namespace DartLean.T102199.SeparatedHyp

universe u

variable {R : Type u} [Ring R] {K : ℕ → Ideal R} (a : SeparatedHyp K)

local notation "H" => commutatorIdeal R

include a

/-- The preimage of the torsion in the separated quotient. -/
def torsion (K : ℕ → Ideal R) : Ideal R := ⨅ P : Supports K, P.val

omit a in
theorem mem_torsion {x : R} : x ∈ torsion K ↔ ∀ P : Supports K, x ∈ P.val :=
  Submodule.mem_iInf _

theorem cover_supports {I : Ideal R} (hI : iInf K ≤ I)
    (h : ∀ P : Supports K, ¬ I ≤ P.val) : ∃ n, K n ≤ I := by
  by_contra! hn
  obtain ⟨P,hP⟩ := a.prime_over hI hn
  exact h P hP

theorem isolate (P : Supports K) :
    ∃ x ∉ P.val, ∀ Q : Supports K, Q ≠ P → x ∈ Q.val := by
  classical
  let _ := @Fintype.ofFinite (Supports K) a.finite_supports
  suffices ∀ s : Finset (Supports K), ∃ x ∉ P.val, ∀ Q ∈ s, Q ≠ P → x ∈ Q.val by
    obtain ⟨x,hx,he⟩ := this Finset.univ
    exact ⟨x,hx,fun Q => he Q (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,_,hx⟩ := not_le_iff_exists_mem_notMem.mp P.property.2.1
    exact ⟨x,hx,by simp⟩
  | insert Q s _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    by_cases h : Q = P
    · exact ⟨x,hx,fun U hu hne =>
        he U ((Finset.mem_insert.mp hu).resolve_left (fun e => hne (e.trans h))) hne⟩
    obtain ⟨y,hy,hy'⟩ := not_le_iff_exists_mem_notMem.mp (a.incomparable h)
    refine ⟨x*y,fun hm => (P.property.2.2 _ _ hm).elim hx hy',fun U hu hne => ?_⟩
    let _ := a.left U.val
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact U.val.mul_mem_left _ hy
    · exact U.val.mul_mem_right _ (he U hu hne)

theorem exists_generator :
    ∃ h ∈ H, (∀ P : Supports K, h ∉ P.val) ∧ ∃ d : ℕ,
      ∀ n : ℕ, K (d * n) ≤ Ideal.span {h ^ n} ⊔ iInf K := by
  classical
  let _ := a.left H
  let _ := @Fintype.ofFinite (Supports K) a.finite_supports
  have pick (P : Supports K) : ∃ y ∈ H, y ∉ P.val ∧ ∀ Q : Supports K, Q ≠ P → y ∈ Q.val := by
    obtain ⟨x,hx,hx'⟩ := a.isolate P
    obtain ⟨z,hz,hz'⟩ := not_le_iff_exists_mem_notMem.mp P.property.2.1
    exact ⟨z*x, (commutatorIdeal R).mul_mem_right _ hz, fun h => (P.property.2.2 _ _ h).elim hz' hx,
      fun Q hne => Q.val.mul_mem_left _ (hx' Q hne)⟩
  choose y hy hout hsep using pick
  let h := ∑ P, y P
  have hh : ∀ P : Supports K, h ∉ P.val := by
    intro P hmem
    apply hout P
    have hu : ∑ Q ∈ Finset.univ.erase P, y Q ∈ P.val :=
      Submodule.sum_mem _ fun Q hQ => hsep Q P (Finset.mem_erase.mp hQ).1.symm
    have hv := P.val.sub_mem hmem hu
    rwa [show h = y P + ∑ Q ∈ Finset.univ.erase P, y Q from
      (Finset.add_sum_erase _ y (Finset.mem_univ P)).symm, add_sub_cancel_right] at hv
  obtain ⟨d,hd⟩ := a.cover_supports (I := Ideal.span {h} ⊔ iInf K) le_sup_right
    (fun P hp => hh P (hp (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))))
  let _ := a.left (Ideal.span {h})
  refine ⟨h,Submodule.sum_mem _ (fun i _ => hy i),hh,d,fun n => ?_⟩
  rw [← Ideal.span_singleton_pow]
  exact a.power_cover (Submodule.fg_span_singleton h) ((a.power d).trans hd) n

variable {h : R} {d : ℕ}

private theorem generator_outside (hh : h ∈ H) (ho : ∀ P : Supports K, h ∉ P.val)
    (hk : ∀ n, K (d * n) ≤ Ideal.span {h ^ n} ⊔ iInf K) (P : Supports K) :
    h ∉ P.val ⊔ K (d*2) := by
  intro hx
  obtain ⟨b,hb,u,hu,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,hv,t,ht,rfl⟩ := Submodule.mem_sup.mp (hk 2 hu)
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  have hm : (1 - w*h) * h ∈ P.val := by
    rw [sub_mul, one_mul, mul_assoc, ← pow_two, show h - w*h^2 = b + t by
      exact sub_eq_iff_eq_add.mpr (he.symm.trans (by abel))]
    exact add_mem hb (P.property.1 ht)
  obtain ⟨r, hr⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
    ((Ring.jacobson R).mul_mem_left w (a.rad hh))).exists_left_inv
  have := P.val.mul_mem_left r hm
  rw [← mul_assoc, hr, one_mul] at this
  exact ho P this

theorem prime_closed (P : Supports K) {x : R} (hx : ∀ n, x ∈ P.val ⊔ K n) : x ∈ P.val := by
  obtain ⟨h,hh,ho,d,hk⟩ := a.exists_generator
  by_contra hp
  obtain ⟨b,c,u,he,hu,hc,n,hb⟩ := a.compare_all x hh hh (d*2)
  have hc' : c ∈ P.val := (P.property.2.2 _ _ (P.property.1 hc)).resolve_left hp
  have hb' : b ∉ P.val ⊔ K (d*2) := by
    intro hm
    apply a.generator_outside hh ho hk P
    rw [← he]
    exact add_mem (add_mem hm (Submodule.mem_sup_right hu)) (Submodule.mem_sup_left hc')
  obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp (hx (d * (n + d*2)))
  obtain ⟨q,hq,t,ht,rfl⟩ := Submodule.mem_sup.mp (hk _ hw)
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hq
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨p,hp'⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right a.right (s*r) (h^n)
  have hhpow (m : ℕ) : h ^ m ∈ K m := by
    apply a.power
    let _ := a.left H
    induction m with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m ih =>
      rw [pow_succ',Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hh ih
  have ht' : h^n * (b - p * h^(d*2)) ∈ P.val := by
    rw [mul_sub, ← hs, ← mul_assoc, ← hp', mul_assoc, ← pow_add, ← hvw,
        mul_add, mul_add, ← mul_assoc s r, ← add_assoc, add_sub_right_comm, add_sub_cancel_right]
    exact add_mem (P.val.mul_mem_left _ hv) (P.val.mul_mem_left _ (P.property.1 ht))
  have hz := (P.property.2.2 _ _ ht').resolve_left (not_mem_pow (ho P) _)
  exact hb' (Submodule.mem_sup.mpr ⟨_,hz,_,(K _).mul_mem_left p (hhpow _),sub_add_cancel _ _⟩)

theorem torsion_closed {x : R} (hx : ∀ n, x ∈ torsion K ⊔ K n) : x ∈ torsion K := by
  refine mem_torsion.mpr fun P => a.prime_closed P fun n => ?_
  exact (sup_le_sup_right (iInf_le (fun Q : Supports K => Q.val) P) (K n)) (hx n)

theorem torsion_killed {x : R} (hx : x ∈ torsion K) :
    ∃ n : ℕ, ∀ b ∈ H ^ n, b * x ∈ iInf K := by
  obtain ⟨h,hh,ho,d,hk⟩ := a.exists_generator
  obtain ⟨b,c,u,he,hu,hc,n,hb⟩ := a.compare_all x hh hh (d*2)
  obtain ⟨m, hm⟩ := a.cover_supports (I := Ideal.span {c} ⊔ iInf K) le_sup_right (by
    intro P hP
    have hc' : c ∈ P.val := hP (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
    have hb' : b ∈ P.val := (P.property.2.2 _ _
      ((Ideal.span_singleton_le_iff_mem _).mpr (mem_torsion.mp hx P) hb)).resolve_left
      (not_mem_pow (ho P) n)
    apply a.generator_outside hh ho hk P
    rw [← he]
    exact add_mem (Submodule.add_mem_sup hb' hu) (Submodule.mem_sup_left hc'))
  refine ⟨m, fun t ht => ?_⟩
  obtain ⟨v,hv,heq⟩ := exists_mul_eq_of_mem_commutatorIdeal_pow a.left a.right m (x := x) ht
  obtain ⟨w,hw,q,hq,rfl⟩ := Submodule.mem_sup.mp (hm (a.power m hv))
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  obtain ⟨r',hr⟩ := DuoDistributive.exists_mul_eq_of_duo a.left x r
  rw [← heq, mul_add, ← mul_assoc, ← hr, mul_assoc]
  exact add_mem ((iInf K).mul_mem_left _ hc) ((iInf K).mul_mem_left _ hq)

private theorem nested {m : ℕ → ℕ} (hm : StrictMono m) (x : ℕ → R)
    (hx : ∀ i, x (i + 1) - x i ∈ K (m i)) : ∃ t, ∀ i, t - x i ∈ K (m i) := by
  refine a.solve (fun i => K (m i)) x (fun i => a.trunc _ _ le_rfl) ?_
  have h {i j : ℕ} (hle : i ≤ j) : x j - x i ∈ K (m i) := by
    induction j, hle using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [show x (j+1) - x i = x (j+1) - x j + (x j - x i) by abel]
      exact add_mem (a.anti (hm.monotone hij) (hx j)) ih
  exact fun s => ⟨x (s.sup id), fun _ hi => h (Finset.le_sup (f := id) hi)⟩

/-- Uniform boundedness of torsion, by a nested sequence of closed cosets. -/
theorem torsion_bound : ∃ n : ℕ, ∀ x ∈ torsion K, ∀ y ∈ H ^ n, y * x ∈ iInf K := by
  classical
  by_contra! h
  let _ := a.left H
  have large (n m : ℕ) : ∃ x ∈ torsion K, x ∈ K m ∧ ∃ y ∈ H ^ n, y * x ∉ iInf K := by
    obtain ⟨x,hx,y,hy,hn⟩ := h (n+m)
    rw [Ideal.IsTwoSided.pow_add] at hy
    by_contra! he
    apply hn
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro u hu v hv
      rw [mul_assoc]
      let _ := a.left (K m)
      exact he _ ((torsion K).mul_mem_left _ hx) ((K m).mul_mem_right _ (a.power _ hv)) _ hu
    · intro b c hb hc
      rw [add_mul]
      exact add_mem hb hc
  let S := (torsion K) × ℕ
  have step (n : ℕ) (s : S) :
      ∃ s' : S, s.2 < s'.2 ∧ s'.1.val - s.1.val ∈ K s.2 ∧
        ∃ y ∈ H ^ n, y * s'.1.val ∉ K s'.2 := by
    have hu : ∃ x ∈ torsion K, x - s.1.val ∈ K s.2 ∧ ∃ y ∈ H ^ n, y * x ∉ iInf K := by
      by_cases he : ∀ y ∈ H ^ n, y * s.1.val ∈ iInf K
      · obtain ⟨z,hz,hk,y,hy,hne⟩ := large n s.2
        refine ⟨z + s.1.val,add_mem hz s.1.property,by simpa using hk,y,hy,fun hm => hne ?_⟩
        rw [mul_add] at hm
        have hh := (iInf K).sub_mem hm (he y hy)
        rwa [add_sub_cancel_right] at hh
      · push Not at he
        exact ⟨s.1.val,s.1.property,by simp,he⟩
    obtain ⟨x,hx,hk,y,hy,hn⟩ := hu
    rw [Submodule.mem_iInf] at hn
    push Not at hn
    obtain ⟨m,hm⟩ := hn
    refine ⟨(⟨x,hx⟩,s.2+m+1),by dsimp; omega,hk,y,hy,fun h => hm ?_⟩
    exact a.anti (show m ≤ s.2 + m + 1 by omega) h
  choose f hg hd he using step
  let v : ℕ → S := Nat.rec (0,0) f
  let m (i : ℕ) := (v i).2
  have hs : StrictMono m := strictMono_nat_of_lt_succ fun i => hg i (v i)
  obtain ⟨t,ht⟩ := a.nested hs (fun i => (v i).1.val) (fun i => hd i (v i))
  have ht' : t ∈ torsion K := a.torsion_closed fun n =>
    Submodule.mem_sup.mpr ⟨(v n).1.val,(v n).1.property,_,a.anti (hs.id_le n) (ht n),
      add_sub_cancel _ _⟩
  obtain ⟨n,hn⟩ := a.torsion_killed ht'
  obtain ⟨y,hy,hne⟩ := he n (v n)
  apply hne
  have hu := (K (m (n+1))).mul_mem_left y (ht (n+1))
  have hv := (K (m (n+1))).sub_mem ((iInf_le K (m (n+1))) (hn y hy)) hu
  rw [mul_sub, sub_sub_cancel] at hv
  exact hv

end DartLean.T102199.SeparatedHyp

/-! ## Closed ideals above the intersection of closed commutator powers

We recover every ideal above the intersection by its finite truncations.
The proof uses the bounded torsion and the finite prime supports, without
forming a noncommutative localization.
-/

namespace DartLean.T102199.SeparatedHyp

universe u

variable {R : Type u} [Ring R] {K : ℕ → Ideal R} (a : SeparatedHyp K)

local notation "H" => commutatorIdeal R

include a

/-- Deep elements with the support of an ideal belong to it modulo
the intersection of the closed powers. -/
theorem deep_containment (I : Ideal R) :
    ∃ n, ∀ x ∈ K n, (∀ P : Supports K, I ≤ P.val → x ∈ P.val) → x ∈ I ⊔ iInf K := by
  let E := ⨅ P : {P : Supports K // ¬ I ≤ P.val}, P.val.val
  have he : iInf K ≤ E := le_iInf fun P => P.val.property.1
  obtain ⟨m,hm⟩ := a.cover_supports (I := I ⊔ E) (he.trans le_sup_right) (by
    intro P hP
    obtain ⟨x,hx,hx'⟩ := a.isolate P
    have hu : I ≤ P.val := le_sup_left.trans hP
    apply hx
    apply hP
    refine Submodule.mem_sup_right ((Submodule.mem_iInf _).mpr fun Q => hx' Q.val ?_)
    exact fun h => Q.property (h.symm ▸ hu))
  obtain ⟨h,hh,ho,d,hk⟩ := a.exists_generator
  obtain ⟨r, hr⟩ := a.torsion_bound
  have hpow (l : ℕ) : h ^ l ∈ H ^ l := by
    let _ := a.left H
    induction l with
    | zero => rw [Submodule.pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ l ih =>
      rw [pow_succ',Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hh ih
  refine ⟨d*(r+m), fun x hx hs => ?_⟩
  obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp (hk _ hx)
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b,hb⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right a.right w (h^(r+m))
  rw [hb,pow_add,mul_assoc] at hs ⊢
  let _ := a.left (K m)
  obtain ⟨i,hi,e,hE,heq⟩ := Submodule.mem_sup.mp (hm
    ((K m).mul_mem_right b (a.power _ (hpow m))))
  have het : e ∈ torsion K := by
    apply mem_torsion.mpr
    intro P
    by_cases hI : I ≤ P.val
    · have hprod := P.val.sub_mem (hs P hI) (P.property.1 ht)
      rw [add_sub_cancel_right] at hprod
      have hsum := (P.property.2.2 _ _ hprod).resolve_left (not_mem_pow (ho P) _)
      rw [← heq] at hsum
      exact (add_mem_cancel_left (hI hi)).mp hsum
    · exact (Submodule.mem_iInf _).mp hE ⟨P,hI⟩
  rw [← heq,mul_add,add_assoc]
  exact Submodule.add_mem_sup (I.mul_mem_left _ hi) (add_mem (hr e het _ (hpow r)) ht)

theorem all_closed (I : Ideal R) :
    (⨅ n, I ⊔ K n) = I ⊔ iInf K := by
  refine le_antisymm ?_ (le_iInf fun n => sup_le_sup_left (iInf_le K n) _)
  intro x hx
  obtain ⟨m, hm⟩ := a.deep_containment I
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx m)
  apply add_mem (Submodule.mem_sup_left hy)
  refine hm z hz fun P hp => a.prime_closed P fun n => ?_
  have hmem := (sup_le_sup_right hp (K n)) ((Submodule.mem_iInf _).mp hx n)
  have := (P.val ⊔ K n).sub_mem hmem (Submodule.mem_sup_left (hp hy))
  rwa [add_sub_cancel_left] at this

theorem data : Nonempty (SeparatedData R K) := by
  classical
  let _ := @Fintype.ofFinite (Supports K) a.finite_supports
  let f := (Fintype.equivFin (Supports K)).symm
  obtain ⟨h,hh,ho,_⟩ := a.exists_generator
  refine ⟨⟨a.all_closed, Fintype.card (Supports K), fun i => (f i).val,
    fun i => (f i).property.2.2, fun i j h => a.incomparable (f.injective.ne h),
    fun i => (f i).property.1,h,hh,fun i => ho (f i),?_,?_⟩⟩
  · intro I
    obtain ⟨m,hm⟩ := a.deep_containment I
    refine ⟨m,fun x hx hp => hm x hx fun P => ?_⟩
    obtain ⟨i,rfl⟩ := f.surjective P
    exact hp i
  · obtain ⟨m,hm⟩ := a.torsion_bound
    refine ⟨m,fun x hx => hm x (mem_torsion.mpr fun P => ?_)⟩
    obtain ⟨i,rfl⟩ := f.surjective P
    exact hx i

omit a

private theorem solve_small (hinj : P_80.left R) {ι : Type} (I : ι → Ideal R) (c : ι → R)
    (hi : ∀ i, IsClosedIdeal (I i))
    (hf : ∀ s : Finset ι, ∃ d, ∀ i ∈ s, d - c i ∈ I i) :
    ∃ d, ∀ i, d - c i ∈ I i := by
  classical
  obtain ⟨d,hd⟩ := exists_mem_cosets_of_isClosedIdeal hinj
    (fun i : ULift.{u} ι => I i.down) (fun i => c i.down) (fun i => hi i.down) (by
      intro s
      obtain ⟨d,hd⟩ := hf (s.image ULift.down)
      exact ⟨d,fun i h => hd i.down (Finset.mem_image_of_mem _ h)⟩)
  exact ⟨d,fun i => hd ⟨i⟩⟩

private theorem redundancy (hinj : P_80.left R) (L : Ideal R)
    (hc : ∀ I : Ideal R, L ≤ I → IsClosedIdeal I) (x : ℕ → R) :
    ∃ i, x i ∈ Ideal.span (x '' {j | j ≠ i}) ⊔ L := by
  classical
  let J (i : ℕ) := Ideal.span (x '' {j | j ≠ i}) ⊔ L
  obtain ⟨d,hd⟩ := solve_small hinj J x (fun i => hc _ le_sup_right) (by
    intro s
    refine ⟨∑ j ∈ s, x j, fun i hi => ?_⟩
    rw [← Finset.sum_erase_add _ x hi, add_sub_cancel_right]
    exact Submodule.sum_mem _ fun j hj => Submodule.mem_sup_left (Ideal.subset_span
      ⟨j,(Finset.mem_erase.mp hj).1,rfl⟩))
  have hm : d ∈ Ideal.span (Set.range x) ⊔ L := by
    have hu : J 0 ≤ Ideal.span (Set.range x) ⊔ L :=
      sup_le_sup_right (Submodule.span_mono (Set.image_subset_range x _)) L
    have := (Ideal.span (Set.range x) ⊔ L).add_mem (hu (hd 0))
      (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self 0)))
    rwa [sub_add_cancel] at this
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨s,hs⟩ : ∃ s : Finset ℕ, ∀ i ∉ s, b ∈ J i := by
    clear hd hm
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ⟨{i}, fun j hj => Submodule.mem_sup_left
        (Ideal.subset_span ⟨i,Ne.symm (show j ≠ i by simpa using hj),rfl⟩)⟩
    | zero => exact ⟨∅,fun _ _ => zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨s,hs⟩ := hy
      obtain ⟨t,ht⟩ := hz
      exact ⟨s ∪ t, fun i hi => add_mem (hs i (fun h => hi (Finset.mem_union_left _ h)))
        (ht i (fun h => hi (Finset.mem_union_right _ h)))⟩
    | smul r y _ hy =>
      obtain ⟨s,hs⟩ := hy
      exact ⟨s,fun i hi => (J i).smul_mem _ (hs i hi)⟩
  obtain ⟨i,hi⟩ := s.exists_notMem
  have := (J i).sub_mem (add_mem (hs i hi) (Submodule.mem_sup_right hc)) (hd i)
  rw [sub_sub_cancel] at this
  exact ⟨i,this⟩

theorem of_truncations [IsLocalRing R] (hl : P_84.left R) (hr : P_84.right R)
    (hinj : P_80.left R) (hH : H ≠ ⊤)
    (ht : ∀ n : ℕ, ∀ I : Ideal R, doubleRightAnnihilator hl (H ^ n) ≤ I → IsClosedIdeal I) :
    Nonempty (SeparatedData R (fun n : ℕ => doubleRightAnnihilator hl (H ^ n))) :=
  data {
  left := hl
  right := hr
  rad := commutatorIdeal_le_jacobson hH
  anti := by
    intro m n h x hx y hy
    exact hx y fun b hb => hy b (Ideal.pow_le_pow_right h hb)
  power := by
    intro n x hx y hy
    exact (mul_pow_commutatorIdeal_eq_zero_iff hl hr n y).mp hy x hx
  mul := mul_doubleRightAnnihilator_commutatorIdeal_pow_le hl
  C := IsClosedIdeal
  trunc := ht
  fg := by
    rintro I ⟨s,rfl⟩
    exact isClosedIdeal_span_finset hl hr hinj s
  inf := IsClosedIdeal.iInf (fun _ => isClosedIdeal_doubleRightAnnihilator hl _)
  sup := fun _ _ => IsClosedIdeal.sup hinj
  image := fun y _ hi => hi.span_singleton_mul hr hinj y
  preimage := by
    intro y I hI
    let J : Ideal R :=
      { carrier := {x | y*x ∈ I}
        zero_mem' := by simp
        add_mem' := by
          intro b c hb hc
          change y * (b + c) ∈ I
          rw [mul_add]
          exact add_mem hb hc
        smul_mem' := by
          intro c b hb
          obtain ⟨v,hv⟩ := DuoDistributive.exists_mul_eq_of_duo hl y c
          change y * (c*b) ∈ I
          rw [← mul_assoc,← hv,mul_assoc]
          exact I.mul_mem_left v hb }
    exact ⟨J,hI.of_mul_mem y (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  closure := by
    intro n I hI h x hx
    apply (isClosedIdeal_iff _).mp hI
    intro y hy
    exact hx y ((mul_pow_commutatorIdeal_eq_zero_iff hl hr n y).mpr fun t ht => hy t (h ht))
  solve := solve_small hinj
  redundant := fun n => redundancy hinj _ (ht n) }

end DartLean.T102199.SeparatedHyp
