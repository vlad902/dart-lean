module

public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.RingProperties.P_85.Def


@[expose] public section

universe u

namespace DartLean

/-! # Distributive rings: uniform dimension, completely prime covers and the Ore condition

Shared API for the Ore theorems (`T_100565` and the right-distributive Ore result), stated **left-handed** (left ideals are
Mathlib's `Ideal R`); the right-handed DaRT rows are obtained by applying them to `Rᵐᵒᵖ`.

* `exists_sep`, `P_85_left_of_P_85_right` (**T_100565**, Lemma UD): in a left distributive ring, if the
  left ideals `R xᵢ` meet pairwise in `0` then the right ideals `xᵢ R` are independent (a
  *separating element* `u` with `u xⱼ = xⱼ`, `u xᵢ = 0` is built one index at a time from
  Stephenson's criterion).  Hence finite right uniform dimension forces finite left uniform
  dimension.
* `IsCP`: a *completely prime ideal*, as a set (two-sided ideal, `1 ∉ P`, `xy ∈ P ⟹ x ∈ P ∨ y ∈ P`).
* `exists_forall_not_mem`: **prime avoidance** for finitely many completely prime ideals and any
  additively and multiplicatively closed set (in particular any one-sided ideal).
* `exists_avoid`: for `t` outside finitely many completely prime ideals and any `r`, the left
  ideal `{u | u r ∈ R t}` contains an element outside all of them (Stephenson + avoidance).
* `P_94_left_of_cover`: a left distributive ring whose non-regular elements are covered by
  finitely many completely prime ideals containing no regular element is left Ore.
* `isTwoSided_of_isMaximal`, `mem_or_mem_of_isMaximal`, `exists_perm_of_isMaximal`: a maximal
  left ideal of a left distributive ring is a completely prime two-sided ideal whose complement
  is left permutable (Tuganbaev 1998, 3.47, 5.1(8), 7.7(1), left-handed).
-/

namespace DistributiveUniformDim

variable {R : Type u} [Ring R]

/-! ### Lemma UD -/

/-- Pair lemma: `Rx ∩ Ry = 0` gives `v` with `v x = 0` and `v y = y`. -/
theorem exists_sep_pair (hd : P_104.left R) {x y : R}
    (h : Disjoint (Ideal.span {x} : Ideal R) (Ideal.span {y})) :
    ∃ v : R, v * x = 0 ∧ v * y = y := by
  obtain ⟨t, h1, h2⟩ := DistributiveUniform.exists_mul_eq_zero_of_disjoint hd h
  refine ⟨t, h1, ?_⟩
  rw [sub_mul, one_mul, sub_eq_zero] at h2
  exact h2.symm

/-- **Separating element.**  If `R xⱼ` meets each `R xᵢ` (`i ∈ S`, `i ≠ j`) in `0`, there is `u`
with `u xⱼ = xⱼ` and `u xᵢ = 0` for those `i`. -/
theorem exists_sep (hd : P_104.left R) {ι : Type*} (x : ι → R) (j : ι) (S : Finset ι)
    (hdisj : ∀ i ∈ S, i ≠ j → Disjoint (Ideal.span {x i} : Ideal R) (Ideal.span {x j})) :
    ∃ u : R, u * x j = x j ∧ ∀ i ∈ S, i ≠ j → u * x i = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mul _, by simp⟩
  | insert i S hiS ih =>
    obtain ⟨u, hu1, hu2⟩ := ih fun k hk hkj => hdisj k (Finset.mem_insert_of_mem hk) hkj
    by_cases hij : i = j
    · refine ⟨u, hu1, fun k hk hkj => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact absurd hij hkj
      · exact hu2 k hk hkj
    · have hD : Disjoint (Ideal.span {u * x i} : Ideal R) (Ideal.span {x j}) := by
        refine (hdisj i (Finset.mem_insert_self _ _) hij).mono_left ?_
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mul_mem_left _ u (Ideal.subset_span rfl)
      obtain ⟨v, hv1, hv2⟩ := exists_sep_pair hd hD
      refine ⟨v * u, by rw [mul_assoc, hu1, hv2], fun k hk hkj => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [mul_assoc, hv1]
      · rw [mul_assoc, hu2 k hk hkj, mul_zero]

/-- **T_100565, left-handed**: left distributive ∧ finite right uniform dimension ⟹ finite
left uniform dimension. -/
theorem P_85_left_of_P_85_right (hd : P_104.left R) (h85 : P_85.right R) : P_85.left R := by
  classical
  rintro ⟨f, hne, hind⟩
  have hx : ∀ n, ∃ x ∈ f n, x ≠ 0 := fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  choose x hxf hx0 using hx
  have hdisj : ∀ i j, i ≠ j → Disjoint (Ideal.span {x i} : Ideal R) (Ideal.span {x j}) :=
    fun i j hij => (hind.pairwiseDisjoint hij).mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (hxf i))
      ((Ideal.span_singleton_le_iff_mem _).mpr (hxf j))
  apply h85
  refine ⟨fun n => Submodule.span Rᵐᵒᵖ {MulOpposite.op (x n)}, fun n hn => hx0 n ?_, ?_⟩
  · have : MulOpposite.op (x n) ∈ Submodule.span Rᵐᵒᵖ {MulOpposite.op (x n)} :=
      Submodule.subset_span rfl
    have hn' : Submodule.span Rᵐᵒᵖ {MulOpposite.op (x n)} = ⊥ := hn
    rw [hn', Submodule.mem_bot] at this
    exact MulOpposite.op_injective this
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  have hle : (⨆ (j : ℕ) (_ : j ≠ i), Submodule.span Rᵐᵒᵖ {MulOpposite.op (x j)}) ≤
      Submodule.span Rᵐᵒᵖ {y | ∃ j, j ≠ i ∧ y = MulOpposite.op (x j)} := by
    refine iSup₂_le fun j hj => Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨j, hj, rfl⟩
  obtain ⟨m, c, g, hsum⟩ := Submodule.mem_span_set'.mp (hle hz2)
  choose k hk hkg using fun l : Fin m => (g l).property
  obtain ⟨u, hu1, hu2⟩ := exists_sep hd x i (Finset.univ.image k) fun j hj hji => hdisj j i hji
  have key : x i * MulOpposite.unop a = ∑ l, x (k l) * MulOpposite.unop (c l) := by
    have := congrArg MulOpposite.unop hsum
    simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, Finset.unop_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hkg l, MulOpposite.unop_op]
  have h0 : x i * MulOpposite.unop a = 0 := by
    rw [← hu1, mul_assoc, key, Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← mul_assoc, hu2 (k l) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hk l), zero_mul]
  rw [smul_eq_mul]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, h0, MulOpposite.unop_zero]


/-! ### Completely prime ideals and prime avoidance -/

/-- `P` is a **completely prime (two-sided) ideal**, spelled as a set. -/
structure IsCP (P : Set R) : Prop where
  zero_mem : (0 : R) ∈ P
  add_mem : ∀ {x y : R}, x ∈ P → y ∈ P → x + y ∈ P
  mul_left : ∀ (r : R) {x : R}, x ∈ P → r * x ∈ P
  mul_right : ∀ {x : R} (r : R), x ∈ P → x * r ∈ P
  one_not_mem : (1 : R) ∉ P
  mem_or_mem : ∀ {x y : R}, x * y ∈ P → x ∈ P ∨ y ∈ P

namespace IsCP

variable {P : Set R}

theorem neg_mem (hP : IsCP P) {x : R} (hx : x ∈ P) : -x ∈ P := by
  simpa using hP.mul_left (-1) hx

theorem sub_mem (hP : IsCP P) {x y : R} (hx : x ∈ P) (hy : y ∈ P) : x - y ∈ P := by
  rw [sub_eq_add_neg]; exact hP.add_mem hx (hP.neg_mem hy)

theorem prod_not_mem (hP : IsCP P) : ∀ l : List R, (∀ x ∈ l, x ∉ P) → l.prod ∉ P
  | [], _ => by simpa using hP.one_not_mem
  | a :: l, h => by
    rw [List.prod_cons]
    intro hm
    rcases hP.mem_or_mem hm with ha | hl
    · exact h a (List.mem_cons_self) ha
    · exact prod_not_mem hP l (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl

theorem prod_mem (hP : IsCP P) : ∀ l : List R, (∃ x ∈ l, x ∈ P) → l.prod ∈ P
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, ⟨x, hx, hxP⟩ => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hP.mul_right _ hxP
    · exact hP.mul_left _ (prod_mem hP l ⟨x, hx, hxP⟩)

/-- A completely prime ideal contains every nilpotent element. -/
theorem mem_of_pow_mem (hP : IsCP P) {x : R} : ∀ n : ℕ, x ^ n ∈ P → x ∈ P
  | 0, h => absurd (by simpa using h) hP.one_not_mem
  | n + 1, h => by
    rw [pow_succ] at h
    rcases hP.mem_or_mem h with h | h
    · exact mem_of_pow_mem hP n h
    · exact h

end IsCP

/-- A nonempty list of elements of a multiplicatively closed set has its product in the set. -/
theorem list_prod_mem {I : Set R} (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) :
    ∀ l : List R, l ≠ [] → (∀ x ∈ l, x ∈ I) → l.prod ∈ I
  | [], h, _ => absurd rfl h
  | [a], _, h => by simpa using h a (by simp)
  | a :: b :: l, _, h => by
    rw [List.prod_cons]
    exact hmul _ (h a List.mem_cons_self) _
      (list_prod_mem hmul (b :: l) (List.cons_ne_nil _ _)
        fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Prime avoidance** for completely prime ideals: a set closed under `0`, `+` and `*` (e.g. a
one-sided ideal) contained in none of finitely many completely prime ideals contains an element
outside all of them. -/
theorem exists_forall_not_mem {I : Set R} (h0 : (0 : R) ∈ I)
    (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) :
    ∀ F : Finset (Set R), (∀ P ∈ F, IsCP P) → (∀ P ∈ F, ¬ I ⊆ P) →
      ∃ x ∈ I, ∀ P ∈ F, x ∉ P := by
  classical
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hF hnot
  rcases F.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · exact ⟨0, h0, by simp⟩
  have hsub : ∀ P ∈ F, ∃ x ∈ I, ∀ Q ∈ F.erase P, x ∉ Q := fun P hP =>
    ih _ (Finset.erase_ssubset hP) (fun Q hQ => hF Q (Finset.mem_of_mem_erase hQ))
      (fun Q hQ => hnot Q (Finset.mem_of_mem_erase hQ))
  choose! x hxI hx using hsub
  by_cases hgood : ∃ P ∈ F, x P ∉ P
  · obtain ⟨P, hP, hxP⟩ := hgood
    refine ⟨x P, hxI P hP, fun Q hQ => ?_⟩
    by_cases hQP : Q = P
    · rwa [hQP]
    · exact hx P hP Q (Finset.mem_erase.mpr ⟨hQP, hQ⟩)
  push Not at hgood
  rcases (F.erase P₀).eq_empty_or_nonempty with he | ⟨P₁, hP₁⟩
  · obtain ⟨y, hyI, hyP⟩ := Set.not_subset.mp (hnot P₀ hP₀)
    refine ⟨y, hyI, fun Q hQ => ?_⟩
    by_cases hQP : Q = P₀
    · rwa [hQP]
    · have : Q ∈ F.erase P₀ := Finset.mem_erase.mpr ⟨hQP, hQ⟩
      rw [he] at this; simp at this
  set L : List R := (F.erase P₀).toList.map x with hL
  have hLne : L ≠ [] := by
    intro h
    have : x P₁ ∈ L := List.mem_map.mpr ⟨P₁, Finset.mem_toList.mpr hP₁, rfl⟩
    rw [h] at this; simp at this
  have hLI : ∀ y ∈ L, y ∈ I := by
    intro y hy
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hy
    exact hxI Q (Finset.mem_of_mem_erase (Finset.mem_toList.mp hQ))
  have hprodI : L.prod ∈ I := list_prod_mem hmul L hLne hLI
  have hprodP₀ : L.prod ∉ P₀ := (hF P₀ hP₀).prod_not_mem L fun y hy => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hy
    have hQ' := Finset.mem_toList.mp hQ
    exact hx Q (Finset.mem_of_mem_erase hQ') P₀
      (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hQ').1 h.symm, hP₀⟩)
  refine ⟨x P₀ + L.prod, hadd _ (hxI P₀ hP₀) _ hprodI, fun Q hQ hmem => ?_⟩
  by_cases hQP : Q = P₀
  · subst hQP
    apply hprodP₀
    have := (hF Q hQ).sub_mem hmem (hgood Q hQ)
    rwa [add_sub_cancel_left] at this
  · have hQe : Q ∈ F.erase P₀ := Finset.mem_erase.mpr ⟨hQP, hQ⟩
    have hprodQ : L.prod ∈ Q := (hF Q hQ).prod_mem L
      ⟨x Q, List.mem_map.mpr ⟨Q, Finset.mem_toList.mpr hQe, rfl⟩, hgood Q hQ⟩
    exact hx P₀ hP₀ Q hQe (by
      have := (hF Q hQ).sub_mem hmem hprodQ
      rwa [add_sub_cancel_right] at this)

/-- **Avoidance for the Ore colon ideal.**  In a left distributive ring, if `t` lies outside
finitely many completely prime ideals then, for every `r`, the left ideal `{u | u r ∈ R t}`
contains an element outside all of them. -/
theorem exists_avoid (hd : P_104.left R) (F : Finset (Set R)) (hF : ∀ P ∈ F, IsCP P) {t : R}
    (ht : ∀ P ∈ F, t ∉ P) (r : R) : ∃ u, (∀ P ∈ F, u ∉ P) ∧ ∃ r', u * r = r' * t := by
  obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd r t
  obtain ⟨u, ⟨r', hr'⟩, hu⟩ := exists_forall_not_mem (I := {u | ∃ r', u * r = r' * t})
    ⟨0, by simp⟩ (fun x ⟨a, ha⟩ y ⟨b, hb⟩ => ⟨a + b, by rw [add_mul, add_mul, ha, hb]⟩)
    (fun x ⟨a, ha⟩ y ⟨b, hb⟩ => ⟨x * b, by rw [mul_assoc, hb, mul_assoc]⟩) F hF
    (fun P hP hsub => by
      have hα : α ∈ P := hsub ⟨c, h1⟩
      have hdP : d ∈ P := hsub ⟨1 - α, h2.symm⟩
      have h3 : (1 - α) * t ∈ P := h2 ▸ (hF P hP).mul_right r hdP
      rcases (hF P hP).mem_or_mem h3 with h4 | h4
      · exact (hF P hP).one_not_mem (by simpa using (hF P hP).add_mem hα h4)
      · exact ht P hP h4)
  exact ⟨u, hu, r', hr'⟩

/-- **The Ore condition from a completely prime cover.**  A left distributive ring whose
non-regular elements are covered by finitely many completely prime ideals, none containing a
regular element, is left Ore. -/
theorem P_94_left_of_cover (hd : P_104.left R) (F : Finset (Set R)) (hF : ∀ P ∈ F, IsCP P)
    (hreg : ∀ P ∈ F, ∀ s ∈ nonZeroDivisors R, s ∉ P)
    (hcov : ∀ y : R, (∀ P ∈ F, y ∉ P) → y ∈ nonZeroDivisors R) : P_94.left R := by
  have h : ∀ (r s : R), s ∈ nonZeroDivisors R →
      ∃ s' ∈ nonZeroDivisors R, ∃ r', s' * r = r' * s := fun r s hs => by
    obtain ⟨u, hu, r', hr'⟩ := exists_avoid hd F hF (fun P hP => hreg P hP s hs) r
    exact ⟨u, hcov u hu, r', hr'⟩
  choose s' hs' r' hr' using h
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ r' r s s.property
    oreDenom := fun r s ↦ ⟨s' r s s.property, hs' r s s.property⟩
    ore_eq := fun r s ↦ hr' r s s.property }⟩

/-! ### Maximal left ideals of a left distributive ring -/

/-- **A maximal left ideal of a left distributive ring is two-sided** (Tuganbaev 1998, 3.47,
left-handed).  If `m ∈ M` but `m a ∉ M`, the left ideals `K = {x | x a ∈ M}` and
`L = {x | x a - x ∈ M}` satisfy `K + L = R` and `M ∩ L ⊆ K`, so distributivity gives `M ⊆ K`. -/
theorem mul_mem_of_isMaximal (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal) {m : R}
    (hm : m ∈ M) (a : R) : m * a ∈ M := by
  by_contra hma
  have htop : M ⊔ Ideal.span {m * a} = ⊤ := by
    refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hma ?_)
    have : m * a ∈ M ⊔ Ideal.span {m * a} := Submodule.mem_sup_right (Ideal.subset_span rfl)
    rwa [← h] at this
  have hsurj : ∀ c : R, ∃ n ∈ M, n * a - c ∈ M := fun c => by
    have hc : c ∈ M ⊔ Ideal.span {m * a} := htop ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hc
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨r * m, M.mul_mem_left r hm, ?_⟩
    have : r * m * a - (y + r * (m * a)) = -y := by noncomm_ring
    rw [this]; exact M.neg_mem hy
  let K : Ideal R := Submodule.comap (LinearMap.mulRight R a) M
  let L : Ideal R := Submodule.comap (LinearMap.mulRight R a - LinearMap.id) M
  have hK : ∀ x, x ∈ K ↔ x * a ∈ M := fun x => Iff.rfl
  have hL : ∀ x, x ∈ L ↔ x * a - x ∈ M := fun x => Iff.rfl
  have hKL : K ⊔ L = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨n, hn, hna⟩ := hsurj (-((x - x * a) * a))
    have hk : (x - x * a + n) * a ∈ M := by
      have : (x - x * a + n) * a = n * a - -((x - x * a) * a) := by noncomm_ring
      rw [this]; exact hna
    have hl : (x * a - n) * a - (x * a - n) ∈ M := by
      have : (x * a - n) * a - (x * a - n) = -((x - x * a + n) * a) + n := by noncomm_ring
      rw [this]; exact M.add_mem (M.neg_mem hk) hn
    have : x = (x - x * a + n) + (x * a - n) := by noncomm_ring
    rw [this]
    exact Submodule.add_mem_sup ((hK _).mpr hk) ((hL _).mpr hl)
  have hle : M ≤ K := by
    have h := hd M K L
    rw [hKL, inf_top_eq] at h
    rw [h]
    refine sup_le inf_le_right fun x hx => ?_
    rw [hK]
    have : x * a = (x * a - x) + x := by abel
    rw [this]; exact M.add_mem ((hL x).mp hx.2) hx.1
  exact hma ((hK m).mp (hle hm))

/-- A maximal left ideal of a left distributive ring is completely prime. -/
theorem isCP_of_isMaximal (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal) :
    IsCP (M : Set R) where
  zero_mem := M.zero_mem
  add_mem hx hy := M.add_mem hx hy
  mul_left r _ hx := M.mul_mem_left r hx
  mul_right r hx := mul_mem_of_isMaximal hd hM hx r
  one_not_mem h := hM.ne_top ((Ideal.eq_top_iff_one M).mpr h)
  mem_or_mem {x y} h := by
    by_cases hx : x ∈ M
    · exact Or.inl hx
    · right
      have htop : M ⊔ Ideal.span {x} = ⊤ := by
        refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h' => hx ?_)
        have : x ∈ M ⊔ Ideal.span {x} := Submodule.mem_sup_right (Ideal.subset_span rfl)
        rwa [← h'] at this
      have h1 : (1 : R) ∈ M ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
      obtain ⟨m, hm, z, hz, hmz⟩ := Submodule.mem_sup.mp h1
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have : y = m * y + r * (x * y) := by
        calc y = (m + r * x) * y := by rw [hmz, one_mul]
          _ = m * y + r * (x * y) := by noncomm_ring
      rw [this]
      exact M.add_mem (mul_mem_of_isMaximal hd hM hm y) (M.mul_mem_left r h)

end DistributiveUniformDim

end DartLean
