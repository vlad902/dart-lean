module

public import DartLean.Slop.Distributive.DistributiveACCPGoldie
public import DartLean.Slop.RingTheorems.T_177

@[expose] public section

universe u

namespace DartLean

/-! # `T_101330` — reversible ∧ left distributive ∧ right ACCP ⟹ symmetric

**Proof.**  Let `A` be reversible (`ab = 0 ⟹ ba = 0`) with distributive lattice of left ideals
and ACC on principal right ideals.  "cp" means completely prime two-sided ideal.

1. `A` has finite left uniform dimension (`finiteUniformDimension_of_reversible_distributive_accp`), so finitely many uniform left ideals
   `U` have closures `hat U` meeting every nonzero left ideal (`exists_uniform_finset`), and each
   `T U = {y | v y = 0 for some 0 ≠ v ∈ hat U}` is a cp ideal (`isCP_T`).  An element with a
   nonzero left annihilator lies in some `T U`.
2. **A minimal cp ideal `P` has no left-regular element** (`false_of_mem_of_leftRegular`).  `A` is
   2-primal (`T_177`), so a prime ideal disjoint from the m-system `N` of products of elements
   outside `P` and copies of `a` contains a minimal prime, which is a cp ideal inside `P`, hence
   `P` itself, contradicting `a ∈ N`.  `0 ∉ N`: in a vanishing product rotate a copy of `a` to
   the right end (reversibility) and cancel it (left regularity); what remains is a product of
   elements outside the cp ideal `P`, which is nonzero.
3. Prime avoidance (step 2 and 1) puts every minimal cp ideal inside some `T U`; two distinct
   minimal cp ideals are comaximal (Tuganbaev 1998, 7.13), so no `T U` contains two of them.
   Hence there are finitely many minimal cp ideals (`finite_isMinCP`), and their intersection is
   nil because `A` is 2-primal (`SymDistACCP.isNilpotent_of_P_34`).
4. Lifting the idempotents of `A / ⋂ Pᵢ` splits `A` into factors with a unique minimal cp ideal
   (`SymDistACCP.exists_decomposition`); each factor is reversible, hence local or a domain
   (`SymDistACCP.P_89_P_94_P_87_left_of_isCP_le`), so `A` has ACC on left annihilators.
5. With finite left uniform dimension `A` is left Goldie (`T_116`), and a left distributive left
   Goldie ring with right ACCP is symmetric (`DistribACCPGoldie.P_36_P_109_left`, the engine of
   `T_101236`).

No published source is known for the statement; the proof is assembled from Tuganbaev,
*Semidistributive Modules and Rings* (Kluwer, 1998), §§5.13, 7.13, 9.1–9.2.
-/

namespace T101330

open DistributiveUniformDim SymDistACCP

variable {A : Type u} [Ring A]

/-- In a reversible ring, a product of elements each outside a cp ideal `P` or equal to a fixed
left-regular element `a` is nonzero. -/
theorem list_prod_ne_zero (h35 : P_35 A) {P : Set A} (hP : IsCP P) {a : A}
    (ha : ∀ y : A, y * a = 0 → y = 0) (l : List A) (hl : ∀ y ∈ l, y ∉ P ∨ y = a) :
    l.prod ≠ 0 := by
  obtain ⟨n, hn⟩ : ∃ n, l.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro h0
  by_cases hal : a ∈ l
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
    rw [List.prod_append, List.prod_cons] at h0
    have h1 : l₂.prod * (l₁.prod * a) = 0 :=
      h35 (l₁.prod * a) l₂.prod (by rw [mul_assoc]; exact h0)
    have h2 : l₂.prod * l₁.prod = 0 := ha _ (by rw [mul_assoc]; exact h1)
    refine ih (l₂ ++ l₁).length ?_ (l₂ ++ l₁) (fun y hy => ?_) rfl (by rw [List.prod_append, h2])
    · simp only [List.length_append, List.length_cons] at hn ⊢
      omega
    · rcases List.mem_append.mp hy with hy | hy
      · exact hl y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      · exact hl y (List.mem_append_left _ hy)
  · exact hP.prod_not_mem l (fun y hy => (hl y hy).resolve_right fun h => hal (h ▸ hy))
      (h0 ▸ hP.zero_mem)

/-- **A minimal cp ideal of a reversible ring contains no left-regular element.** -/
theorem false_of_mem_of_leftRegular (h35 : P_35 A) {P : Set A} (hP : IsMinCP P) {a : A}
    (haP : a ∈ P) (ha : ∀ y : A, y * a = 0 → y = 0) : False := by
  set N : Set A := {x | ∃ l : List A, (∀ y ∈ l, y ∉ P ∨ y = a) ∧ l.prod = x} with hNdef
  have hN : IsMSystem N := by
    rintro _ ⟨l₁, h₁, rfl⟩ _ ⟨l₂, h₂, rfl⟩
    refine ⟨1, l₁ ++ l₂, fun y hy => ?_, by rw [List.prod_append, mul_one]⟩
    rcases List.mem_append.mp hy with hy | hy
    exacts [h₁ y hy, h₂ y hy]
  have hne : N.Nonempty := ⟨1, [], by simp, rfl⟩
  have h0 : (0 : A) ∉ N := by
    rintro ⟨l, hl, hl0⟩
    exact list_prod_ne_zero h35 hP.1 ha l hl hl0
  obtain ⟨Q, hQ, hQN⟩ := exists_isPrimeIdeal_disjoint hN hne h0
  obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := exists_isMinimalPrimeIdeal_le hQ
  have hp : Q₀.asIdeal.IsPrime := T_177 h35 Q₀ hQ₀
  have hcp : IsCP (Q₀ : Set A) :=
    { zero_mem := Q₀.zero_mem
      add_mem := fun hx hy => Q₀.add_mem hx hy
      mul_left := fun r _ hx => Q₀.mul_mem_left r _ hx
      mul_right := fun r hx => Q₀.mul_mem_right _ r hx
      one_not_mem := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr
        (TwoSidedIdeal.mem_asIdeal.mpr h))
      mem_or_mem := fun {x y} h => by
        have := hp.mem_or_mem (TwoSidedIdeal.mem_asIdeal.mpr h)
        simpa only [TwoSidedIdeal.mem_asIdeal, SetLike.mem_coe] using this }
  have hsub : (Q₀ : Set A) ⊆ P := fun x hx => by
    by_contra hxP
    exact hQN x ⟨[x], by simpa using Or.inl hxP, by simp⟩ (hQ₀Q hx)
  have heq := hP.2 _ hcp hsub
  have haQ₀ : a ∈ (Q₀ : Set A) := heq ▸ haP
  exact hQN a ⟨[a], by simp, by simp⟩ (hQ₀Q haQ₀)

/-- **Finitely many minimal cp ideals.** A reversible left distributive ring with ACC on
principal right ideals has finitely many minimal cp ideals. -/
theorem finite_isMinCP (h35 : P_35 A) (hd : P_104.left A) (h88 : P_88.right A) :
    {P : Set A | IsMinCP P}.Finite := by
  classical
  have h85 : P_85.left A := finiteUniformDimension_of_reversible_distributive_accp ⟨h35, hd, h88⟩
  obtain ⟨s, hs, hcov⟩ := exists_uniform_finset hd h85
  have hT : ∀ U ∈ s, IsCP (T hd U) := fun U hU => isCP_T (hs U hU)
  -- an element with a nonzero left annihilator lies in some `T U`
  have hzd : ∀ a y : A, y * a = 0 → y ≠ 0 → ∃ U ∈ s, a ∈ T hd U := by
    intro a y hya hy0
    have hK : (Ideal.span {y} : Ideal A) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, hU, hne⟩ := hcov _ hK
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv.1
    exact ⟨U, hU, r * y, hv.2, hv0, by rw [mul_assoc, hya, mul_zero]⟩
  -- every minimal cp ideal lies in some `T U`
  have hsub : ∀ P : Set A, IsMinCP P → ∃ U ∈ s, P ⊆ T hd U := by
    intro P hP
    by_contra hcon
    push Not at hcon
    obtain ⟨a, haP, ha⟩ := exists_forall_not_mem hP.1.zero_mem
      (fun x hx y hy => hP.1.add_mem hx hy) (fun x _ y hy => hP.1.mul_left x hy)
      (s.image (T hd))
      (fun Q hQ => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
        exact hT U hU)
      (fun Q hQ => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hQ
        exact hcon U hU)
    refine false_of_mem_of_leftRegular h35 hP haP fun y hya => ?_
    by_contra hy0
    obtain ⟨U, hU, haU⟩ := hzd a y hya hy0
    exact ha _ (Finset.mem_image_of_mem _ hU) haU
  choose! g hgs hg using hsub
  refine Set.Finite.of_finite_image (f := g) (s.finite_toSet.subset ?_) fun P hP P' hP' hgg => ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact hgs P hP
  · by_contra hne
    have hP : IsMinCP P := hP
    have hP' : IsMinCP P' := hP'
    obtain ⟨c, hc, hc'⟩ := exists_one_sub_mem hd hP.1 hP'.1 (hP.not_subset hP' hne)
      (hP'.not_subset hP (Ne.symm hne))
    have hcT : c ∈ T hd (g P) := hg P hP hc
    have hc'T : 1 - c ∈ T hd (g P) := hgg ▸ hg P' hP' hc'
    exact (hT _ (hgs P hP)).one_not_mem (by simpa using (hT _ (hgs P hP)).add_mem hcT hc'T)

/-- **Assembly (reversible).** A reversible left distributive ring with right ACCP has ACC on
left annihilators, is left Ore and is left coherent. -/
theorem P_89_P_94_P_87_left (h35 : P_35 A) (hd : P_104.left A) (h88 : P_88.right A) :
    P_89.left A ∧ P_94.left A ∧ P_87.left A :=
  P_89_P_94_P_87_left_of_finite hd h88 (finite_isMinCP h35 hd h88)
    (fun _ hz => isNilpotent_of_P_34 (T_177 h35) hz) (Or.inl h35)

end T101330

variable {R : Type u} [Ring R]

/-- **T_101330** (DaRT sides `0:35 ∧ 2:104 ∧ 3:88 ⟹ 0:36`): *a reversible ring whose left ideals
form a distributive lattice, with ACC on principal right ideals, is symmetric.* -/
@[dart_ring_theorem]
theorem T_101330 : P_35 R ∧ P_104.left R ∧ P_88.right R → P_36 R := fun ⟨h35, hd, h88⟩ =>
  (DistribACCPGoldie.P_36_P_109_left hd h88 (T_116_mirror.mpr
    ⟨(T101330.P_89_P_94_P_87_left h35 hd h88).1, finiteUniformDimension_of_reversible_distributive_accp ⟨h35, hd, h88⟩⟩)).1

/-- The mirror of **T_101330**: *reversible ∧ right distributive ∧ left ACCP ⟹ symmetric.* -/
theorem T_101330_mirror : P_35 R ∧ P_104.right R ∧ P_88.left R → P_36 R :=
  fun ⟨h35, hd, h88⟩ => (SymmetricRingProperty.symmetric_iff' R P_36).mpr
    (T_101330 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_35).mp h35, hd,
      RingProperty.right_op_of_left R h88⟩)

end DartLean
