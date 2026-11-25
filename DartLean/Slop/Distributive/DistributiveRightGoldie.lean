module

public import DartLean.Slop.ChainConditions.LayerAnnihilatorDCC
public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.Annihilators.ACCAnnihilator

@[expose] public section

universe u

namespace DartLean

/-! # Right distributive rings with ACC on left annihilators: inputs to `LayerAnnihilatorDCC`

Engine for `T_101327` (right distributive ∧ left Goldie ⟹ ACC on right annihilators).  Everything
is right-handed in the distributivity (`P_104.right`) and left-handed in the chain condition
(`P_89.left`), the orientation of the rule itself.

* `eq_zero_of_surjOn` — **Hopfian lemma**: in a right distributive ring with ACC on left
  annihilators (hence DCC on principal right annihilators), if left multiplication by `c` maps a
  set `M` onto itself, it is injective on `M`.  A kernel element `x₀ ≠ 0` and preimages
  `c xₙ₊₁ = xₙ` give descending right annihilators `r(xₙ)`; once they stabilize at `N`, the right
  ideals `x_N R` and `x_{2N+1} R` are disjoint with equal annihilators, and their diagonal violates
  distributivity.
* For a finite family `F` of completely prime ideals with nilpotent intersection `N` (the
  "good" set `S = R ∖ ⋃ F`): `exists_mul_eq_of_mem_NN` (`c N = N`, Tuganbaev 9.1(1)),
  `eq_zero_of_mul_eq_zero` (left cancellation, via the Hopfian lemma), the left ideals
  `pw F n` spanned by `n`-fold products of elements of `N`, and their `S`-divisibility.
* `sat_eq` / `wellFoundedLT_sat` — the level-0 hypothesis of `LayerAnnihilatorDCC` for a family
  of pairwise incomparable completely prime ideals whose quotients satisfy the left Ore condition.
* `P_89_right_of_family` — assembly: such a family, plus DCC on the `S`-divisible layer ideals,
  gives `P_89.right`.
-/

namespace DistributiveRightGoldie

open LayerAnnihilatorDCC
open DistributiveUniformDim (IsCP)

variable {R : Type u} [Ring R]

/-! ## The Hopfian lemma -/

/-- `r(l(r(y))) = r(y)` elementwise: membership in a right annihilator is detected by the left
annihilator of that right annihilator. -/
theorem rann_eq_of_lann_eq {y y' : R}
    (h : leftAnnihilator {a : R | y * a = 0} = leftAnnihilator {a : R | y' * a = 0}) (a : R) :
    y * a = 0 ↔ y' * a = 0 := by
  have key : ∀ {y y' : R}, leftAnnihilator {a : R | y * a = 0} =
      leftAnnihilator {a : R | y' * a = 0} → ∀ a, y' * a = 0 → y * a = 0 := by
    intro y y' h a ha
    have hy : y ∈ leftAnnihilator {a : R | y * a = 0} := fun b hb => hb
    rw [h] at hy
    exact hy a ha
  exact ⟨key h.symm a, key h a⟩

/-- **Hopfian lemma.**  In a right distributive ring with ACC on left annihilators, if left
multiplication by `c` maps `M` onto `M`, then it is injective on `M`. -/
theorem eq_zero_of_surjOn (hd : P_104.right R) (h89 : P_89.left R) {M : Set R} {c : R}
    (hon : ∀ x ∈ M, ∃ z ∈ M, c * z = x) {z : R} (hz : z ∈ M) (hcz : c * z = 0) : z = 0 := by
  by_contra hz0
  choose! g hgM hg using hon
  let x : ℕ → R := fun n => g^[n] z
  have hxM : ∀ n, x n ∈ M := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      change g^[n + 1] z ∈ M
      rw [Function.iterate_succ_apply']
      exact hgM _ ih
  have hxs : ∀ n, c * x (n + 1) = x n := by
    intro n
    change c * g^[n + 1] z = g^[n] z
    rw [Function.iterate_succ_apply']
    exact hg _ (hxM n)
  have hx0 : ∀ n, x n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih => exact fun h => ih (by rw [← hxs n, h, mul_zero])
  have hkill : ∀ n, c ^ (n + 1) * x n = 0 := by
    intro n
    induction n with
    | zero => change c ^ 1 * z = 0; rw [pow_one]; exact hcz
    | succ n ih => rw [pow_succ, mul_assoc, hxs n, ih]
  have hshift : ∀ j n, c ^ j * x (n + j) = x n := by
    intro j
    induction j with
    | zero => intro n; simp
    | succ j ih =>
      intro n
      rw [pow_succ, mul_assoc, show n + (j + 1) = (n + j) + 1 by omega, hxs, ih]
  have hdown : ∀ m k a, x (m + k) * a = 0 → x m * a = 0 := by
    intro m k a
    induction k with
    | zero => exact id
    | succ k ih =>
      intro ha
      exact ih (by rw [← hxs, mul_assoc, show m + k + 1 = m + (k + 1) by omega, ha, mul_zero])
  -- the left annihilators of the right annihilators ascend, hence stabilize
  have hWF := wellFoundedGT_leftAnnihilatorPoset h89
  let f : ℕ →o LeftAnnihilatorPoset R :=
    ⟨fun n => ⟨leftAnnihilator {a : R | x n * a = 0}, {a : R | x n * a = 0}, rfl⟩, fun m n hmn => by
      refine Subtype.coe_le_coe.mp (leftAnnihilator_antitone ?_)
      intro a ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact hdown m k a ha⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition f
  have hr : ∀ a, x N * a = 0 ↔ x (2 * N + 1) * a = 0 :=
    rann_eq_of_lann_eq (congrArg Subtype.val (hN (2 * N + 1) (by omega)))
  have hcy : c ^ (N + 1) * x (2 * N + 1) = x N := by
    rw [show 2 * N + 1 = N + (N + 1) by omega, hshift]
  -- disjointness of `x_N R` and `y R`
  have hdisj : ∀ a b, x N * a = x (2 * N + 1) * b → x (2 * N + 1) * b = 0 := by
    intro a b hab
    have h1 : c ^ (N + 1) * (x N * a) = c ^ (N + 1) * (x (2 * N + 1) * b) := by rw [hab]
    rw [← mul_assoc, ← mul_assoc, hkill, zero_mul, hcy] at h1
    exact (hr b).mp h1.symm
  -- distributivity of the right ideal lattice
  let sp : R → Ideal Rᵐᵒᵖ := fun v => Ideal.span {MulOpposite.op v}
  have hmem : ∀ {u v : R}, MulOpposite.op v ∈ sp u ↔ ∃ a, v = u * a := by
    intro u v
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.unop, by simpa using congrArg MulOpposite.unop ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨MulOpposite.op a, by simp⟩
  have hdist := hd (sp (x N)) (sp (x (2 * N + 1))) (sp (x N + x (2 * N + 1)))
  have hin : MulOpposite.op (x N) ∈ sp (x N) ⊓ (sp (x (2 * N + 1)) ⊔ sp (x N + x (2 * N + 1))) := by
    refine ⟨hmem.mpr ⟨1, (mul_one _).symm⟩, ?_⟩
    have := Submodule.sub_mem_sup (hmem.mpr ⟨1, (mul_one _).symm⟩ :
        MulOpposite.op (x N + x (2 * N + 1)) ∈ sp (x N + x (2 * N + 1)))
      (hmem.mpr ⟨1, (mul_one _).symm⟩ : MulOpposite.op (x (2 * N + 1)) ∈ sp (x (2 * N + 1)))
    rw [sup_comm]
    simpa using this
  have hAB : sp (x N) ⊓ sp (x (2 * N + 1)) = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    obtain ⟨a, ha⟩ := hmem.mp (show MulOpposite.op w.unop ∈ _ from hw.1)
    obtain ⟨b, hb⟩ := hmem.mp (show MulOpposite.op w.unop ∈ _ from hw.2)
    have := hdisj a b (ha.symm.trans hb)
    rw [Submodule.mem_bot, ← MulOpposite.op_unop w, hb, this, MulOpposite.op_zero]
  have hAD : sp (x N) ⊓ sp (x N + x (2 * N + 1)) = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    obtain ⟨a, ha⟩ := hmem.mp (show MulOpposite.op w.unop ∈ _ from hw.1)
    obtain ⟨d, hd'⟩ := hmem.mp (show MulOpposite.op w.unop ∈ _ from hw.2)
    have hyd : x (2 * N + 1) * d = 0 :=
      hdisj (a - d) d (by rw [mul_sub, ← ha, hd', add_mul, add_sub_cancel_left])
    have hxd : x N * d = 0 := (hr d).mpr hyd
    rw [Submodule.mem_bot, ← MulOpposite.op_unop w, hd', add_mul, hxd, hyd, add_zero,
      MulOpposite.op_zero]
  rw [hdist, hAB, hAD, bot_sup_eq, Submodule.mem_bot] at hin
  exact hx0 N (MulOpposite.op_injective (by simpa using hin))

/-! ## A family of completely prime ideals with nilpotent intersection -/

section Family

variable (F : Finset (Set R))

/-- `N = ⋂ F`. -/
def NN : Set R := {x | ∀ Q ∈ F, x ∈ Q}

/-- The good set `S = R ∖ ⋃ F`. -/
def Good : Set R := {c | ∀ Q ∈ F, c ∉ Q}

/-- The left ideal spanned by the `n`-fold products of elements of `N`. -/
def pw (n : ℕ) : Ideal R :=
  Ideal.span {y | ∃ l : List R, l.length = n ∧ (∀ x ∈ l, x ∈ NN F) ∧ y = l.prod}

variable {F} (hF : ∀ Q ∈ F, IsCP Q)
include hF

theorem one_mem_good : (1 : R) ∈ Good F := fun Q hQ => (hF Q hQ).one_not_mem

theorem mem_NN_of_good_mul {c x : R} (hc : c ∈ Good F) (h : c * x ∈ NN F) : x ∈ NN F :=
  fun Q hQ => ((hF Q hQ).mem_or_mem (h Q hQ)).resolve_left (hc Q hQ)

variable {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
include hK

omit hF in
theorem isNilpotent_of_mem_NN {x : R} (hx : x ∈ NN F) : IsNilpotent x :=
  ⟨K, by simpa using hK (List.replicate K x) (by simp) (fun y hy => by
    rw [(List.mem_replicate.mp hy).2]; exact hx)⟩

/-- **`c N = N` for good `c`** (Tuganbaev 1998, 9.1(1)). -/
theorem exists_mul_eq_of_mem_NN (hd : P_104.right R) {c : R} (hc : c ∈ Good F) {n : R}
    (hn : n ∈ NN F) : ∃ z ∈ NN F, c * z = n := by
  obtain ⟨α, c', d, h1, h2⟩ := PIRDistributive.exists_stephenson_right hd c n
  have hα : α ∈ NN F := mem_NN_of_good_mul hF hc (h1 ▸ fun Q hQ => (hF Q hQ).mul_right c' (hn Q hQ))
  have hu : IsUnit (1 - α) := (isNilpotent_of_mem_NN hK hα).isUnit_one_sub
  refine ⟨d * ↑hu.unit⁻¹, ?_, ?_⟩
  · refine mem_NN_of_good_mul hF hc ?_
    rw [← mul_assoc, ← h2]
    exact fun Q hQ => (hF Q hQ).mul_right _ ((hF Q hQ).mul_right _ (hn Q hQ))
  · rw [← mul_assoc, ← h2, mul_assoc]
    simp

/-- **Left cancellation by good elements** (Hopfian lemma applied to `N`). -/
theorem eq_zero_of_mul_eq_zero (hd : P_104.right R) (h89 : P_89.left R) {c : R}
    (hc : c ∈ Good F) {z : R} (hcz : c * z = 0) : z = 0 :=
  eq_zero_of_surjOn hd h89 (fun _ hx => exists_mul_eq_of_mem_NN hF hK hd hc hx)
    (mem_NN_of_good_mul hF hc (hcz ▸ fun Q hQ => (hF Q hQ).zero_mem)) hcz

omit hF hK in
theorem mem_pw_of_list {n : ℕ} {l : List R} (hl : l.length = n) (hlN : ∀ x ∈ l, x ∈ NN F) :
    l.prod ∈ pw F n :=
  Ideal.subset_span ⟨l, hl, hlN, rfl⟩

omit hF hK in
theorem pw_succ_le (n : ℕ) : pw F (n + 1) ≤ pw F n := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨l, hl, hlN, rfl⟩
  obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
    cases l with
    | nil => simp at hl
    | cons a l' => exact ⟨a, l', rfl⟩
  rw [List.prod_cons]
  exact (pw F n).mul_mem_left a
    (mem_pw_of_list (by simpa using hl) fun x hx => hlN x (List.mem_cons_of_mem _ hx))

omit hF hK in
theorem pw_antitone : Antitone (pw F) := antitone_nat_of_succ_le (pw_succ_le)

omit hF in
theorem pw_eq_bot : pw F K = ⊥ := by
  refine eq_bot_iff.mpr (Ideal.span_le.mpr ?_)
  rintro _ ⟨l, hl, hlN, rfl⟩
  simp [hK l hl hlN]

omit hF hK in
theorem NN_subset_pw_one : NN F ⊆ pw F 1 := fun x hx => by
  simpa using mem_pw_of_list (F := F) (l := [x]) rfl (by simpa using hx)

omit hF hK in
theorem pw_one_le (Q : Set R) (hQ : IsCP Q) (hNQ : NN F ⊆ Q) : (pw F 1 : Set R) ⊆ Q := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ Q) ?_ hQ.zero_mem
    (fun _ _ _ _ ha hb => hQ.add_mem ha hb) (fun r _ _ h => hQ.mul_left r h) hx
  rintro _ ⟨l, hl, hlN, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, l = [a] := List.length_eq_one_iff.mp hl
  simpa using hNQ (hlN a (by simp))

/-- **`c Nⁿ = Nⁿ` for good `c`** (`n ≥ 1`). -/
theorem exists_mul_eq_of_mem_pw (hd : P_104.right R) {n : ℕ} (hn : 1 ≤ n) {c : R}
    (hc : c ∈ Good F) {x : R} (hx : x ∈ pw F n) : ∃ z ∈ pw F n, c * z = x := by
  -- strengthen to all left multiples, which makes the property a left ideal
  suffices h : ∀ r : R, ∃ z ∈ pw F n, c * z = r * x by simpa using h 1
  refine Submodule.span_induction (p := fun x _ => ∀ r : R, ∃ z ∈ pw F n, c * z = r * x) ?_
    (fun r => ⟨0, (pw F n).zero_mem, by simp⟩) ?_ ?_ hx
  · rintro _ ⟨l, hl, hlN, rfl⟩ r
    obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
      cases l with
      | nil => simp at hl; omega
      | cons a l' => exact ⟨a, l', rfl⟩
    have hra : r * a ∈ NN F := fun Q hQ => (hF Q hQ).mul_left r (hlN a (by simp) Q hQ)
    obtain ⟨a', ha', ha'eq⟩ := exists_mul_eq_of_mem_NN hF hK hd hc hra
    refine ⟨(a' :: l').prod, mem_pw_of_list (by simpa using hl) fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ha'
      · exact hlN y (List.mem_cons_of_mem _ hy)
    · rw [List.prod_cons, List.prod_cons, ← mul_assoc, ha'eq, mul_assoc]
  · intro x y _ _ hx hy r
    obtain ⟨z, hz, hzx⟩ := hx r
    obtain ⟨w, hw, hwy⟩ := hy r
    exact ⟨z + w, (pw F n).add_mem hz hw, by rw [mul_add, hzx, hwy, mul_add]⟩
  · intro s x _ hx r
    obtain ⟨z, hz, hzx⟩ := hx (r * s)
    exact ⟨z, hz, by rw [hzx, smul_eq_mul, mul_assoc]⟩

end Family

/-! ## Level 0: the saturations for a family of completely prime ideals -/

section Level0

variable {F : Finset (Set R)} (hF : ∀ Q ∈ F, IsCP Q)
include hF

/-- An element in every other member of `F` but not in `Q` (pairwise incomparability). -/
theorem exists_sep (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q) {Q : Set R} (hQ : Q ∈ F) :
    ∃ e, e ∉ Q ∧ ∀ Q' ∈ F, Q' ≠ Q → e ∈ Q' := by
  classical
  have hw : ∀ Q' ∈ F, Q' ≠ Q → ∃ w ∈ Q', w ∉ Q := fun Q' hQ' hne => by
    by_contra h
    push Not at h
    exact hne (hinc Q hQ Q' hQ' h)
  choose! w hwQ' hwQ using hw
  let l := ((F.erase Q).toList).map w
  refine ⟨l.prod, (hF Q hQ).prod_not_mem l fun y hy => ?_, fun Q' hQ' hne =>
    (hF Q' hQ').prod_mem l ⟨w Q', List.mem_map.mpr ⟨Q', by simp [hne, hQ'], rfl⟩, hwQ' Q' hQ' hne⟩⟩
  obtain ⟨Q', hQ', rfl⟩ := List.mem_map.mp hy
  have := Finset.mem_toList.mp hQ'
  exact hwQ Q' (Finset.mem_of_mem_erase this) (Finset.ne_of_mem_erase this)

/-- **The saturation of a left ideal is determined by the members of `F` containing it**, given
the left Ore condition in each `R / Q`. -/
theorem sat_eq (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q)
    (hore : ∀ Q ∈ F, ∀ x, x ∉ Q → ∀ u : R, ∃ c, c ∉ Q ∧ ∃ d, c * u - d * x ∈ Q)
    {I₁ : Ideal R} (hI₁ : ∀ x, (∀ Q ∈ F, x ∈ Q) → x ∈ I₁) (hI₁' : ∀ Q ∈ F, (I₁ : Set R) ⊆ Q)
    (H : Ideal R) : sat (Good F) I₁ H = {u | ∀ Q ∈ F, (H : Set R) ⊆ Q → u ∈ Q} := by
  classical
  ext u
  constructor
  · rintro ⟨c, hc, a, ha, hca⟩ Q hQ hHQ
    have h1 : c * u ∈ Q := by
      have := (hF Q hQ).add_mem (hI₁' Q hQ hca) (hHQ ha)
      rwa [sub_add_cancel] at this
    exact ((hF Q hQ).mem_or_mem h1).resolve_left (hc Q hQ)
  · intro hu
    -- local solutions
    have hloc : ∀ Q ∈ F, ∃ c, c ∉ Q ∧ ∃ a ∈ H, c * u - a ∈ Q := by
      intro Q hQ
      by_cases hHQ : (H : Set R) ⊆ Q
      · exact ⟨1, (hF Q hQ).one_not_mem, 0, H.zero_mem, by simpa using hu Q hQ hHQ⟩
      · obtain ⟨y, hyH, hyQ⟩ := Set.not_subset.mp hHQ
        obtain ⟨c, hc, d, hcd⟩ := hore Q hQ y hyQ u
        exact ⟨c, hc, d * y, H.mul_mem_left d hyH, hcd⟩
    choose! cl hcl al hal hcal using hloc
    choose! e he he' using fun Q (hQ : Q ∈ F) => exists_sep hF hinc hQ
    refine ⟨∑ Q ∈ F, e Q * cl Q, fun Q hQ hmem => ?_, ∑ Q ∈ F, e Q * al Q,
      H.sum_mem fun Q _ => H.mul_mem_left _ (hal Q ‹_›), hI₁ _ fun Q hQ => ?_⟩
    · -- the combined denominator is good
      rw [← Finset.add_sum_erase _ _ hQ] at hmem
      have hrest : ∑ Q' ∈ F.erase Q, e Q' * cl Q' ∈ Q := by
        refine Finset.sum_induction _ (· ∈ Q) (fun _ _ => (hF Q hQ).add_mem) (hF Q hQ).zero_mem
          fun Q' hQ' => (hF Q hQ).mul_right _ (he' Q' (Finset.mem_of_mem_erase hQ') Q hQ
            (Finset.ne_of_mem_erase hQ').symm)
      have h1 : e Q * cl Q ∈ Q := by
        have := (hF Q hQ).sub_mem hmem hrest
        rwa [add_sub_cancel_right] at this
      rcases (hF Q hQ).mem_or_mem h1 with h | h
      · exact he Q hQ h
      · exact hcl Q hQ h
    · -- the error lies in every member of `F`
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_induction _ (· ∈ Q) (fun _ _ => (hF Q hQ).add_mem) (hF Q hQ).zero_mem
        fun Q' hQ' => ?_
      rw [mul_assoc, ← mul_sub]
      by_cases hQQ' : Q' = Q
      · subst hQQ'
        exact (hF Q' hQ').mul_left _ (hcal Q' hQ')
      · exact (hF Q hQ).mul_right _ (he' Q' hQ' Q hQ (Ne.symm hQQ'))

/-- The level-0 hypothesis of `LayerAnnihilatorDCC`: finitely many saturations. -/
theorem wellFoundedLT_sat (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q)
    (hore : ∀ Q ∈ F, ∀ x, x ∉ Q → ∀ u : R, ∃ c, c ∉ Q ∧ ∃ d, c * u - d * x ∈ Q)
    {I₁ : Ideal R} (hI₁ : ∀ x, (∀ Q ∈ F, x ∈ Q) → x ∈ I₁) (hI₁' : ∀ Q ∈ F, (I₁ : Set R) ⊆ Q) :
    WellFoundedLT {T : Set R // ∃ H : Ideal R, IsLeftAnn H ∧ T = sat (Good F) I₁ H} := by
  classical
  let g : Finset (Set R) → Set R := fun G => {u | ∀ Q ∈ G, u ∈ Q}
  have hfin : (Set.range fun G : F.powerset => g G).Finite := Set.finite_range _
  have hsub : {T : Set R | ∃ H : Ideal R, IsLeftAnn H ∧ T = sat (Good F) I₁ H} ⊆
      Set.range fun G : F.powerset => g G := by
    rintro _ ⟨H, -, rfl⟩
    refine ⟨⟨F.filter fun Q => (H : Set R) ⊆ Q, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,
      ?_⟩
    rw [sat_eq hF hinc hore hI₁ hI₁' H]
    ext u
    simp [g]
  have : Finite {T : Set R // ∃ H : Ideal R, IsLeftAnn H ∧ T = sat (Good F) I₁ H} :=
    (hfin.subset hsub).to_subtype
  exact Finite.to_wellFoundedLT

end Level0

/-! ## Assembly -/

/-- **Assembly.**  A right distributive ring with ACC on left annihilators has ACC on right
annihilators as soon as it has a finite family `F` of pairwise incomparable completely prime
ideals with nilpotent intersection, the left Ore condition in each `R / Q` (`Q ∈ F`), and DCC on
the `S`-divisible layer ideals of the filtration `pw F` (`S = R ∖ ⋃ F`). -/
theorem P_89_right_of_family (hd : P_104.right R) (h89 : P_89.left R) {F : Finset (Set R)}
    (hF : ∀ Q ∈ F, IsCP Q) (hinc : ∀ Q ∈ F, ∀ Q' ∈ F, Q' ⊆ Q → Q' = Q) {K : ℕ}
    (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
    (hore : ∀ Q ∈ F, ∀ x, x ∉ Q → ∀ u : R, ∃ c, c ∉ Q ∧ ∃ d, c * u - d * x ∈ Q)
    (hlayer : ∀ i, 1 ≤ i → i < K →
      WellFoundedLT {V : Ideal R // IsDivLayer (Good F) (pw F) i V}) :
    P_89.right R :=
  P_89_right_of_layers (S := Good F) (I := pw F)
    (fun _ hc _ hz => eq_zero_of_mul_eq_zero hF hK hd h89 hc hz)
    (fun _ hi _ hc _ hx => exists_mul_eq_of_mem_pw hF hK hd hi hc hx)
    (one_mem_good hF) (pw_antitone) (pw_eq_bot hK) hlayer
    (wellFoundedLT_sat hF hinc hore (fun _ hx => NN_subset_pw_one hx)
      fun Q hQ => pw_one_le Q (hF Q hQ) fun _ hx => hx Q hQ)

end DistributiveRightGoldie

end DartLean
