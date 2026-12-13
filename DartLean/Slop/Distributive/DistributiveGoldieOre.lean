module

public import DartLean.Slop.Distributive.DistributiveFiniteBimodule
public import DartLean.Slop.Annihilators.ACCAnnihilator


@[expose] public section

universe u

namespace DartLean

/-! # Left distributive rings with ACC on left annihilators and finite uniform dimension

Engine of the right-distributive Ore implication, left-handed.

## Part 1: the minimal completely prime ideals (`exists_cp_family`)

For a uniform left ideal `U` of a left distributive ring, its *closure*
`hat U = {x | Rx ∩ {z | Rz ∩ U = 0} = 0}` is a two-sided (`disjointCompl_isTwoSided`) uniform
left ideal, and `T U = {y | ∃ v ∈ hat U, v ≠ 0, v y = 0}` is a completely prime ideal containing
no regular element.  With finite left uniform dimension, finitely many `U` have essential sum;
by distributivity every nonzero left ideal meets some `hat U`, so `⋂ T U` is the left singular
ideal, which is nilpotent under ACC on left annihilators (Mewborn–Winton,
`isNilpotent_of_wellFoundedGT_leftAnnihilator`).  The minimal members of `{T U}` form a finite
family `F` of pairwise incomparable completely prime ideals with nilpotent intersection.
-/

namespace DistributiveUniformDim

variable {R : Type u} [Ring R]

section Closure

variable (hd : P_104.left R)

/-- The closure of a left ideal in a left distributive ring: `{x | Rx ∩ dC(U) = 0}`. -/
def hat (U : Ideal R) : Ideal R := DistributiveHelpers.disjointCompl hd
  (DistributiveHelpers.disjointCompl hd U)

variable {hd}

theorem le_hat (U : Ideal R) : U ≤ hat hd U := fun _ hx =>
  DistributiveHelpers.mem_disjointCompl.mpr <|
    (DistributiveHelpers.disjoint_disjointCompl hd U).symm.mono_left
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)

theorem hat_mul_mem (U : Ideal R) {x : R} (hx : x ∈ hat hd U) (r : R) : x * r ∈ hat hd U :=
  (DistributiveHelpers.disjointCompl_isTwoSided hd _).mul_mem_of_left r hx

theorem span_inf_ne_bot_of_mem_hat (U : Ideal R) {x : R} (hx : x ∈ hat hd U) (hx0 : x ≠ 0) :
    Ideal.span {x} ⊓ U ≠ ⊥ := by
  intro h
  have hxc : x ∈ DistributiveHelpers.disjointCompl hd U :=
    DistributiveHelpers.mem_disjointCompl.mpr (disjoint_iff.mpr h)
  exact hx0 ((Submodule.disjoint_def.mp (DistributiveHelpers.mem_disjointCompl.mp hx)) x
    (Ideal.subset_span rfl) hxc)

/-- Elementwise uniformity of `hat U`. -/
theorem exists_common_of_mem_hat {U : Ideal R} (hU : IsUniformSubmodule U) {x x' : R}
    (hx : x ∈ hat hd U) (hx0 : x ≠ 0) (hx' : x' ∈ hat hd U) (hx'0 : x' ≠ 0) :
    ∃ a a' : R, a * x = a' * x' ∧ a * x ≠ 0 := by
  have h := hU.2 _ _ inf_le_right inf_le_right (span_inf_ne_bot_of_mem_hat U hx hx0)
    (span_inf_ne_bot_of_mem_hat U hx' hx'0)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hw.1.1
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp hw.2.1
  exact ⟨a, a', ha.trans ha'.symm, ha ▸ hw0⟩

/-- Two nonzero left ideals inside `hat U` meet. -/
theorem inf_ne_bot_of_le_hat {U : Ideal R} (hU : IsUniformSubmodule U) {K L : Ideal R}
    (hK : K ⊓ hat hd U ≠ ⊥) (hL : L ⊓ hat hd U ≠ ⊥) : K ⊓ L ≠ ⊥ := by
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨l, hl, hl0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  obtain ⟨a, a', h, h0⟩ := exists_common_of_mem_hat hU hk.2 hk0 hl.2 hl0
  intro hbot
  apply h0
  have : a * k ∈ K ⊓ L := ⟨K.mul_mem_left a hk.1, h ▸ L.mul_mem_left a' hl.1⟩
  rwa [hbot, Submodule.mem_bot] at this

variable (hd) in
/-- The completely prime ideal attached to a uniform left ideal. -/
def T (U : Ideal R) : Set R := {y | ∃ v ∈ hat hd U, v ≠ 0 ∧ v * y = 0}

theorem isCP_T {U : Ideal R} (hU : IsUniformSubmodule U) : IsCP (T hd U) := by
  obtain ⟨v₀, hv₀, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.1
  refine
    { zero_mem := ⟨v₀, le_hat U hv₀, hv₀0, mul_zero _⟩
      add_mem := ?_
      mul_left := ?_
      mul_right := ?_
      one_not_mem := ?_
      mem_or_mem := ?_ }
  · rintro y y' ⟨v, hv, hv0, hvy⟩ ⟨v', hv', hv'0, hvy'⟩
    obtain ⟨a, a', h, h0⟩ := exists_common_of_mem_hat hU hv hv0 hv' hv'0
    refine ⟨a * v, (hat hd U).mul_mem_left a hv, h0, ?_⟩
    rw [mul_add, mul_assoc, hvy, mul_zero, zero_add, h, mul_assoc, hvy', mul_zero]
  · rintro r y ⟨v, hv, hv0, hvy⟩
    by_cases hvr : v * r = 0
    · exact ⟨v, hv, hv0, by rw [← mul_assoc, hvr, zero_mul]⟩
    · obtain ⟨a, a', h, h0⟩ := exists_common_of_mem_hat hU (hat_mul_mem U hv r) hvr hv hv0
      refine ⟨a * v, (hat hd U).mul_mem_left a hv, fun h' => h0 (by rw [← mul_assoc, h',
        zero_mul]), ?_⟩
      rw [mul_assoc, ← mul_assoc v, ← mul_assoc a, h, mul_assoc, hvy, mul_zero]
  · rintro y r ⟨v, hv, hv0, hvy⟩
    exact ⟨v, hv, hv0, by rw [← mul_assoc, hvy, zero_mul]⟩
  · rintro ⟨v, -, hv0, hv1⟩
    exact hv0 (by simpa using hv1)
  · rintro y z ⟨v, hv, hv0, hvyz⟩
    by_cases hvy : v * y = 0
    · exact Or.inl ⟨v, hv, hv0, hvy⟩
    · exact Or.inr ⟨v * y, hat_mul_mem U hv y, hvy, by rw [mul_assoc, hvyz]⟩

theorem not_mem_T_of_mem_nonZeroDivisors (U : Ideal R) {s : R} (hs : s ∈ nonZeroDivisors R) :
    s ∉ T hd U := by
  rintro ⟨v, -, hv0, hvs⟩
  exact hv0 ((mem_nonZeroDivisors_iff.mp hs).2 v hvs)

theorem mem_T_of_isEssential {U : Ideal R} (hU : IsUniformSubmodule U) {x : R}
    (hx : IsEssential (leftAnnihilator {x})) : x ∈ T hd U := by
  have hne : hat hd U ≠ ⊥ := fun h => hU.1 (eq_bot_iff.mpr (h ▸ le_hat U))
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hne)
  exact ⟨v, hv.2, hv0, mem_leftAnnihilator_singleton.mp hv.1⟩

/-- Distributivity over a finite supremum. -/
theorem inf_finset_sup_eq_bot (hd : P_104.left R) {ι : Type*} (s : Finset ι) (f : ι → Ideal R)
    (K : Ideal R) (h : ∀ i ∈ s, K ⊓ f i = ⊥) : K ⊓ s.sup f = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, hd K, h a (Finset.mem_insert_self _ _), bot_sup_eq]
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem exists_finset_of_isUniformSum :
    ∀ {n : ℕ} {E : Ideal R}, IsUniformSum n E →
      ∃ s : Finset (Ideal R), (∀ U ∈ s, IsUniformSubmodule U) ∧ E ≤ s.sup id
  | 0, E, h => ⟨∅, by simp, by rw [show E = ⊥ from h]; exact bot_le⟩
  | n + 1, E, h => by
    classical
    obtain ⟨U, A, hU, hA, -, rfl⟩ := h
    obtain ⟨s, hs, hAs⟩ := exists_finset_of_isUniformSum hA
    refine ⟨insert U s, fun V hV => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hV with rfl | hV
      · exact hU
      · exact hs V hV
    · rw [Finset.sup_insert]
      exact sup_le_sup le_rfl hAs

/-- **Finitely many closures meet every nonzero left ideal.** -/
theorem exists_uniform_finset (hd : P_104.left R) (h85 : P_85.left R) :
    ∃ s : Finset (Ideal R), (∀ U ∈ s, IsUniformSubmodule U) ∧
      ∀ K : Ideal R, K ≠ ⊥ → ∃ U ∈ s, K ⊓ hat hd U ≠ ⊥ := by
  obtain ⟨n, E, hE, hess⟩ := exists_isUniformSum_isEssential (R := R) (M := R) h85
  obtain ⟨s, hs, hEs⟩ := exists_finset_of_isUniformSum hE
  refine ⟨s, hs, fun K hK => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := inf_finset_sup_eq_bot hd s (hat hd) K hcon
  apply hess K hK
  rw [inf_comm]
  refine eq_bot_iff.mpr (le_trans (inf_le_inf_left K (hEs.trans ?_)) h1.le)
  exact Finset.sup_mono_fun fun U _ => le_hat U

/-- In a finite family of sets, every member contains a minimal member. -/
theorem exists_minimal_subset {α : Type*} (𝒯 : Finset (Set α)) {P : Set α} (hP : P ∈ 𝒯) :
    ∃ Q ∈ 𝒯, Q ⊆ P ∧ ∀ Q' ∈ 𝒯, Q' ⊆ Q → Q' = Q := by
  classical
  obtain ⟨Q, hQ, hmin⟩ := (𝒯.filter (· ⊆ P)).exists_min_image
    (fun Q => (𝒯.filter (· ⊆ Q)).card) ⟨P, Finset.mem_filter.mpr ⟨hP, subset_rfl⟩⟩
  obtain ⟨hQ𝒯, hQP⟩ := Finset.mem_filter.mp hQ
  refine ⟨Q, hQ𝒯, hQP, fun Q' hQ' hQ'Q => ?_⟩
  have hsub : 𝒯.filter (· ⊆ Q') ⊆ 𝒯.filter (· ⊆ Q) := fun X hX => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨h1, h2.trans hQ'Q⟩
  have hcard := hmin Q' (Finset.mem_filter.mpr ⟨hQ', hQ'Q.trans hQP⟩)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : Q ∈ 𝒯.filter (· ⊆ Q') := heq ▸ Finset.mem_filter.mpr ⟨hQ𝒯, subset_rfl⟩
  exact subset_antisymm hQ'Q (Finset.mem_filter.mp this).2

theorem list_prod_mem_pow (I : Ideal R) : ∀ l : List R, l ≠ [] → (∀ x ∈ l, x ∈ I) →
    l.prod ∈ I ^ l.length
  | [], h, _ => absurd rfl h
  | [a], _, h => by simpa [Submodule.pow_one] using h a (by simp)
  | a :: b :: l, _, h => by
    rw [List.prod_cons, List.length_cons, Submodule.pow_succ' _ (by simp)]
    exact Ideal.mul_mem_mul (h a (by simp))
      (list_prod_mem_pow I (b :: l) (by simp) fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Part 1.**  A left distributive ring with finite left uniform dimension and ACC on left
annihilators has a finite family of pairwise incomparable completely prime ideals, none containing
a regular element, whose intersection is nilpotent. -/
theorem exists_cp_family (hd : P_104.left R) (h85 : P_85.left R) (h89 : P_89.left R) :
    ∃ F : Finset (Set R), (∀ P ∈ F, IsCP P) ∧ (∀ P ∈ F, ∀ s ∈ nonZeroDivisors R, s ∉ P) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ⊆ Q → P = Q) ∧
      ∃ K : ℕ, ∀ l : List R, l.length = K → (∀ x ∈ l, ∀ P ∈ F, x ∈ P) → l.prod = 0 := by
  classical
  obtain ⟨s, hs, hmeet⟩ := exists_uniform_finset hd h85
  let 𝒯 : Finset (Set R) := s.image (T hd)
  have h𝒯 : ∀ P ∈ 𝒯, ∃ U ∈ s, P = T hd U := fun P hP => by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hP; exact ⟨U, hU, rfl⟩
  let F := 𝒯.filter fun P => ∀ Q ∈ 𝒯, Q ⊆ P → Q = P
  have hF𝒯 : ∀ P ∈ F, P ∈ 𝒯 := fun P hP => (Finset.mem_filter.mp hP).1
  -- the left singular ideal is nilpotent
  obtain ⟨K, hK⟩ := isNilpotent_of_wellFoundedGT_leftAnnihilator
    (wellFoundedGT_leftAnnihilatorPoset h89) (I := singularSubmodule R R)
    (fun a ha r => mem_singularSubmodule_self.2
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.1 ha) r))
    (fun a ha => mem_singularSubmodule_self.1 ha)
  refine ⟨F, fun P hP => ?_, fun P hP s' hs' => ?_, fun P hP Q hQ hPQ => ?_, K + 1, ?_⟩
  · obtain ⟨U, hU, rfl⟩ := h𝒯 P (hF𝒯 P hP); exact isCP_T (hs U hU)
  · obtain ⟨U, hU, rfl⟩ := h𝒯 P (hF𝒯 P hP); exact not_mem_T_of_mem_nonZeroDivisors U hs'
  · exact (Finset.mem_filter.mp hQ).2 P (hF𝒯 P hP) hPQ
  · intro l hl hlF
    -- every element of `⋂ F` has essential left annihilator
    have hsing : ∀ x ∈ l, x ∈ singularSubmodule R R := by
      intro x hx
      rw [mem_singularSubmodule_self]
      intro L hL
      obtain ⟨U, hU, hLU⟩ := hmeet L hL
      obtain ⟨Q, hQ, hQT, hQmin⟩ := exists_minimal_subset 𝒯 (Finset.mem_image_of_mem _ hU)
      have hQF : Q ∈ F := Finset.mem_filter.mpr ⟨hQ, hQmin⟩
      obtain ⟨v, hv, hv0, hvx⟩ := hQT (hlF x hx Q hQF)
      have h2 : leftAnnihilator {x} ⊓ hat hd U ≠ ⊥ := fun h => hv0 (by
        have : v ∈ leftAnnihilator {x} ⊓ hat hd U := ⟨mem_leftAnnihilator_singleton.mpr hvx, hv⟩
        rwa [h, Submodule.mem_bot] at this)
      exact inf_ne_bot_of_le_hat (hs U hU) h2 hLU
    have hl0 : l ≠ [] := fun h => by simp [h] at hl
    have := list_prod_mem_pow _ l hl0 hsing
    obtain ⟨l₁, a, rfl⟩ : ∃ l₁ a, l = l₁ ++ [a] := ⟨l.dropLast, l.getLast hl0,
      (List.dropLast_append_getLast hl0).symm⟩
    have hlen : l₁.length = K := by simpa using hl
    rw [List.prod_append]
    by_cases h₁ : l₁ = []
    · subst h₁
      have hK0 : K = 0 := by simpa using hlen.symm
      subst hK0
      have htop : (⊤ : Ideal R) = ⊥ := by simpa [Submodule.pow_zero] using hK
      have ha : a ∈ (⊤ : Ideal R) := Submodule.mem_top
      rw [htop, Submodule.mem_bot] at ha
      simp [ha]
    · have h1 := list_prod_mem_pow _ l₁ h₁ fun x hx => hsing x (by simp [hx])
      rw [hlen, show (singularSubmodule R R) ^ K = 0 from hK] at h1
      rw [show l₁.prod = 0 from h1, zero_mul]

end Closure

/-! ## Part 2: regularity modulo the family

Fix a finite family `F` of completely prime ideals in a left distributive ring with
`N = ⋂ F` nilpotent.  Elements outside `⋃ F` ("good") satisfy `N ⊆ N y` (Tuganbaev 9.1(1)) and,
under ACC on left annihilators, have zero left annihilator (Tuganbaev 9.2(2)).  On
`B₀ = {x ∈ N | N x = 0}` right multiplication by a good element is bijective, and pushing the
inverses past elements of `N` (left permutability of the good elements) gives the descent used
in Part 3. -/

section Family

variable (F : Finset (Set R))

/-- `N = ⋂ F`. -/
def NN : Set R := {x | ∀ P ∈ F, x ∈ P}

/-- Elements outside every member of `F`. -/
def Good (y : R) : Prop := ∀ P ∈ F, y ∉ P

/-- Sets through which inverses of good elements can be pushed. -/
def Adm (S : Set R) : Prop :=
  (∀ r : R, ∀ e ∈ S, r * e ∈ S) ∧ ∀ e t : R, Good F t → e * t ∈ S → e ∈ S

/-- `B₀ = {x ∈ N | N x = 0}`. -/
def B0 : Set R := {x | x ∈ NN F ∧ ∀ n ∈ NN F, n * x = 0}

/-- `x t⁻¹ z = 0` for every good `t` and every `z ∈ S`. -/
def CC (S : Set R) : Set R :=
  {x | x ∈ B0 F ∧ ∀ t, Good F t → ∀ w, w * t = x → ∀ z ∈ S, w * z = 0}

/-- `x' = (x u⁻¹) l₁ ⋯ lₖ` with `lᵢ ∈ Ssᵢ`. -/
def Reach (x : R) (Ss : List (Set R)) (x' : R) : Prop :=
  ∃ u w l, Good F u ∧ w * u = x ∧ List.Forall₂ (· ∈ ·) l Ss ∧ x' = w * l.prod

variable {F} (hF : ∀ P ∈ F, IsCP P)
include hF

theorem good_mul {a b : R} (ha : Good F a) (hb : Good F b) : Good F (a * b) := fun P hP h =>
  ((hF P hP).mem_or_mem h).elim (ha P hP) (hb P hP)

theorem good_one : Good F (1 : R) := fun P hP => (hF P hP).one_not_mem

theorem mem_NN_of_mul_good {x t : R} (ht : Good F t) (h : x * t ∈ NN F) : x ∈ NN F :=
  fun P hP => ((hF P hP).mem_or_mem (h P hP)).resolve_right (ht P hP)

theorem mem_NN_of_good_mul {x t : R} (ht : Good F t) (h : t * x ∈ NN F) : x ∈ NN F :=
  fun P hP => ((hF P hP).mem_or_mem (h P hP)).resolve_left (ht P hP)

theorem NN_mul_left (r : R) {x : R} (hx : x ∈ NN F) : r * x ∈ NN F :=
  fun P hP => (hF P hP).mul_left r (hx P hP)

theorem NN_mul_right {x : R} (r : R) (hx : x ∈ NN F) : x * r ∈ NN F :=
  fun P hP => (hF P hP).mul_right r (hx P hP)

theorem adm_NN : Adm F (NN F) :=
  ⟨fun r _ he => NN_mul_left hF r he, fun _ _ ht h => mem_NN_of_mul_good hF ht h⟩

theorem adm_mem {P : Set R} (hP : P ∈ F) : Adm F P :=
  ⟨fun r _ he => (hF P hP).mul_left r he,
    fun _ _ ht h => ((hF P hP).mem_or_mem h).resolve_right (ht P hP)⟩

variable (hd : P_104.left R)
include hd

/-- Left permutability of the good elements. -/
theorem good_perm {t : R} (ht : Good F t) (r : R) : ∃ u, Good F u ∧ ∃ r', u * r = r' * t :=
  exists_avoid hd F hF ht r

variable {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
include hK

omit hF hd in
theorem isNilpotent_of_mem_NN {x : R} (hx : x ∈ NN F) : IsNilpotent x :=
  ⟨K, by simpa using hK (List.replicate K x) (by simp) (fun y hy => by
    rw [(List.mem_replicate.mp hy).2]; exact hx)⟩

/-- **`N ⊆ N y` for good `y`** (Tuganbaev 1998, 9.1(1), left-handed). -/
theorem exists_eq_mul_good {y : R} (hy : Good F y) {n : R} (hn : n ∈ NN F) :
    ∃ n' ∈ NN F, n = n' * y := by
  obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd y n
  have hα : α ∈ NN F := mem_NN_of_mul_good hF hy (h1 ▸ NN_mul_left hF c hn)
  have hd' : d ∈ NN F := mem_NN_of_mul_good hF hy (h2 ▸ NN_mul_left hF _ hn)
  have hu : IsUnit (1 - α) := (isNilpotent_of_mem_NN hK hα).isUnit_one_sub
  refine ⟨↑hu.unit⁻¹ * d, NN_mul_left hF _ hd', ?_⟩
  rw [mul_assoc, ← h2, ← mul_assoc]
  simp

theorem exists_eq_mul_good_pow {y : R} (hy : Good F y) :
    ∀ k : ℕ, ∀ n ∈ NN F, ∃ n' ∈ NN F, n = n' * y ^ k
  | 0, n, hn => ⟨n, hn, by simp⟩
  | k + 1, n, hn => by
    obtain ⟨n₁, hn₁, rfl⟩ := exists_eq_mul_good_pow hy k n hn
    obtain ⟨n₂, hn₂, rfl⟩ := exists_eq_mul_good hF hd hK hy hn₁
    exact ⟨n₂, hn₂, by rw [pow_succ', mul_assoc]⟩

variable (h89 : P_89.left R)
include h89

/-- **Good elements have zero left annihilator** (Tuganbaev 1998, 9.2(2), left-handed). -/
theorem eq_zero_of_mul_good {y : R} (hy : Good F y) {x : R} (hxy : x * y = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := h89 (fun n => {a | a * y ^ (n + 1) = 0})
    (fun n => ⟨{y ^ (n + 1)}, by ext a; simp⟩)
    (fun n a ha => by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [pow_succ, ← mul_assoc, ha, zero_mul])
  have hx : x ∈ NN F := mem_NN_of_mul_good hF hy (hxy ▸ fun P hP => (hF P hP).zero_mem)
  obtain ⟨x', -, rfl⟩ := exists_eq_mul_good_pow hF hd hK hy (m + 1) x hx
  have : x' * y ^ (m + 1 + 1) = 0 := by rw [pow_succ, ← mul_assoc, hxy]
  exact hm this

theorem mul_cancel_good {y : R} (hy : Good F y) {x x' : R} (h : x * y = x' * y) : x = x' :=
  sub_eq_zero.mp (eq_zero_of_mul_good hF hd hK h89 hy (by rw [sub_mul, h, sub_self]))

theorem mem_B0_of_mul_good {t w : R} (ht : Good F t) (h : w * t ∈ B0 F) : w ∈ B0 F :=
  ⟨mem_NN_of_mul_good hF ht h.1, fun n hn =>
    eq_zero_of_mul_good hF hd hK h89 ht (by rw [mul_assoc]; exact h.2 n hn)⟩

/-- Right multiplication by a good element is onto `B₀`. -/
theorem exists_mul_good_eq {t : R} (ht : Good F t) {x : R} (hx : x ∈ B0 F) :
    ∃ w ∈ B0 F, w * t = x := by
  obtain ⟨w, hw, rfl⟩ := exists_eq_mul_good hF hd hK ht hx.1
  exact ⟨w, mem_B0_of_mul_good hF hd hK h89 ht hx, rfl⟩

omit hd hK h89 in
theorem B0_mul_right {x : R} (hx : x ∈ B0 F) (r : R) : x * r ∈ B0 F :=
  ⟨NN_mul_right hF r hx.1, fun n hn => by rw [← mul_assoc, hx.2 n hn, zero_mul]⟩

omit hd hK h89 in
theorem B0_mul_left (r : R) {x : R} (hx : x ∈ B0 F) : r * x ∈ B0 F :=
  ⟨NN_mul_left hF r hx.1, fun n hn => by
    rw [← mul_assoc]; exact hx.2 _ (NN_mul_right hF r hn)⟩

omit hK h89 in
/-- **Pushing an inverse through a product**: `l₁ ⋯ lₖ t⁻¹ = u⁻¹ l'₁ ⋯ l'ₖ`. -/
theorem push {t : R} (ht : Good F t) : ∀ (Ss : List (Set R)), (∀ S ∈ Ss, Adm F S) →
    ∀ l : List R, List.Forall₂ (· ∈ ·) l Ss →
      ∃ u, Good F u ∧ ∃ l', List.Forall₂ (· ∈ ·) l' Ss ∧ u * l.prod = l'.prod * t
  | [], _, l, hl => by
    rw [List.forall₂_nil_right_iff.mp hl]
    exact ⟨t, ht, [], List.Forall₂.nil, by simp⟩
  | S :: Ss, hS, l, hl => by
    obtain ⟨a, l₀, ha, hl₀, rfl⟩ := List.forall₂_cons_right_iff.mp hl
    obtain ⟨u₁, hu₁, l₁, hl₁, he₁⟩ :=
      push ht Ss (fun S' hS' => hS S' (List.mem_cons_of_mem _ hS')) l₀ hl₀
    obtain ⟨u₂, hu₂, a', ha'⟩ := good_perm hF hd hu₁ a
    have hSa := hS S List.mem_cons_self
    have ha'S : a' ∈ S := hSa.2 a' u₁ hu₁ (ha' ▸ hSa.1 u₂ a ha)
    refine ⟨u₂, hu₂, a' :: l₁, List.Forall₂.cons ha'S hl₁, ?_⟩
    rw [List.prod_cons, List.prod_cons, ← mul_assoc, ha', mul_assoc, he₁, mul_assoc]

theorem reach_step {x : R} (hx : x ∈ B0 F) {Ss : List (Set R)} (hSs : ∀ S ∈ Ss, Adm F S)
    {x' : R} (hr : Reach F x Ss x') {t : R} (ht : Good F t) {w' : R} (hw' : w' * t = x')
    (S : Set R) {z : R} (hz : z ∈ S) : Reach F x (Ss ++ [S]) (w' * z) := by
  obtain ⟨u, w, l, hu, hwu, hl, rfl⟩ := hr
  obtain ⟨u₂, hu₂, l', hl', he⟩ := push hF hd ht Ss hSs l hl
  have hw : w ∈ B0 F := mem_B0_of_mul_good hF hd hK h89 hu (hwu ▸ hx)
  obtain ⟨w₂, -, hw₂⟩ := exists_mul_good_eq hF hd hK h89 hu₂ hw
  have hw'eq : w' = w₂ * l'.prod := mul_cancel_good hF hd hK h89 ht (by
    rw [hw', mul_assoc, ← he, ← mul_assoc, hw₂])
  refine ⟨u₂ * u, w₂, l' ++ [z], good_mul hF hu₂ hu, by rw [← mul_assoc, hw₂, hwu],
    List.rel_append hl' (List.Forall₂.cons hz List.Forall₂.nil), ?_⟩
  rw [hw'eq, List.prod_append, List.prod_singleton, mul_assoc]

theorem reach_props {x : R} (hx : x ∈ B0 F) {Ss : List (Set R)} {x' : R}
    (hr : Reach F x Ss x') : x' ∈ B0 F ∧ ∀ y, y * x = 0 → y * x' = 0 := by
  obtain ⟨u, w, l, hu, hwu, -, rfl⟩ := hr
  have hw : w ∈ B0 F := mem_B0_of_mul_good hF hd hK h89 hu (hwu ▸ hx)
  refine ⟨B0_mul_right hF hw _, fun y hy => ?_⟩
  have : y * w = 0 := eq_zero_of_mul_good hF hd hK h89 hu (by rw [mul_assoc, hwu, hy])
  rw [← mul_assoc, this, zero_mul]

/-- **The descent**: starting from `x ≠ 0` in `B₀`, push along `Ss` until the next step kills
everything. -/
theorem descent {x : R} (hx : x ∈ B0 F) (hx0 : x ≠ 0) (Ss : List (Set R))
    (hSs : ∀ S ∈ Ss, Adm F S) (hterm : ∀ x', Reach F x Ss x' → x' = 0) :
    ∃ k, ∃ hk : k < Ss.length, ∃ x', Reach F x (Ss.take k) x' ∧ x' ≠ 0 ∧
      ∀ t, Good F t → ∀ w', w' * t = x' → ∀ z ∈ Ss[k], w' * z = 0 := by
  classical
  have hex : ∃ j, ∀ x', Reach F x (Ss.take j) x' → x' = 0 :=
    ⟨Ss.length, by rw [List.take_length]; exact hterm⟩
  let j := Nat.find hex
  have hj : ∀ x', Reach F x (Ss.take j) x' → x' = 0 := Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h => hx0 (by
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h] at this
    exact this x ⟨1, x, [], good_one hF, mul_one x, by simp, by simp⟩)
  have hjle : j ≤ Ss.length := Nat.find_min' hex (by rw [List.take_length]; exact hterm)
  have hmin := Nat.find_min hex (show j - 1 < j by omega)
  push Not at hmin
  obtain ⟨x', hx', hx'0⟩ := hmin
  refine ⟨j - 1, by omega, x', hx', hx'0, fun t ht w' hw' z hz => ?_⟩
  apply hj
  have htake : Ss.take j = Ss.take (j - 1) ++ [Ss[j - 1]] := by
    have hj1 : j = j - 1 + 1 := by omega
    conv_lhs => rw [hj1]
    exact (List.take_concat_get' Ss (j - 1) (by omega)).symm
  rw [htake]
  exact reach_step hF hd hK h89 hx (fun S hS => hSs S (List.mem_of_mem_take hS)) hx' ht hw' _ hz

end Family

/-! ## Part 3: detecting right zero-divisors on the `C_P`

For `P ∈ F`, `C_P = CC F P` is the set of `x ∈ B₀` with `x t⁻¹ P = 0` for all good `t`.  It is
an `(R, R / P)`-bimodule inside `R` on which every `a ∉ P` acts bijectively on the right (given
that the members of `F` are pairwise incomparable), and a good `y` with `y x = 0` for some
`x ≠ 0` already kills a nonzero element of some `C_P` (`detect`). -/

section Detect

variable {F : Finset (Set R)} (hF : ∀ P ∈ F, IsCP P) (hd : P_104.left R)
  {K : ℕ} (hK : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0)
  (h89 : P_89.left R)

theorem forall₂_replicate {α : Type*} {S : Set α} : ∀ {l : List α} {k : ℕ},
    List.Forall₂ (· ∈ ·) l (List.replicate k S) → l.length = k ∧ ∀ e ∈ l, e ∈ S
  | [], 0, _ => ⟨rfl, by simp⟩
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | a :: l, k + 1, h => by
    rw [List.replicate_succ, List.forall₂_cons] at h
    obtain ⟨h1, h2⟩ := forall₂_replicate h.2
    exact ⟨by simp [h1], fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact h.1
      · exact h2 e he⟩

theorem exists_mem_of_forall₂ {α : Type*} {P : Set α} : ∀ {l : List α} {Ss : List (Set α)},
    List.Forall₂ (· ∈ ·) l Ss → P ∈ Ss → ∃ e ∈ l, e ∈ P
  | [], [], _, h => by simp at h
  | a :: l, S :: Ss, hf, h => by
    rw [List.forall₂_cons] at hf
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self, hf.1⟩
    · obtain ⟨e, he, heP⟩ := exists_mem_of_forall₂ hf.2 h
      exact ⟨e, List.mem_cons_of_mem _ he, heP⟩

include hF hd hK h89

/-- **Detection.** -/
theorem detect {y : R} (hy : Good F y) {x : R} (hyx : y * x = 0) (hx0 : x ≠ 0) :
    ∃ P ∈ F, ∃ x' ∈ CC F P, x' ≠ 0 ∧ y * x' = 0 := by
  classical
  have hxN : x ∈ NN F := mem_NN_of_good_mul hF hy (hyx ▸ fun P hP => (hF P hP).zero_mem)
  have hxB : x ∈ B0 F := ⟨hxN, fun n hn => by
    obtain ⟨n', -, rfl⟩ := exists_eq_mul_good hF hd hK hy hn
    rw [mul_assoc, hyx, mul_zero]⟩
  -- step 1: into `C_N`
  obtain ⟨k, hk, x₁, hx₁, hx₁0, hx₁C⟩ := descent hF hd hK h89 hxB hx0 (List.replicate K (NN F))
    (fun S hS => (List.eq_of_mem_replicate hS) ▸ adm_NN hF)
    (fun x' ⟨u, w, l, _, _, hl, he⟩ => by
      obtain ⟨hlen, hlN⟩ := forall₂_replicate hl
      rw [he, hK l hlen hlN, mul_zero])
  obtain ⟨hx₁B, hx₁y⟩ := reach_props hF hd hK h89 hxB hx₁
  have hx₁CN : ∀ t, Good F t → ∀ w, w * t = x₁ → ∀ n ∈ NN F, w * n = 0 := by
    intro t ht w hw n hn
    exact hx₁C t ht w hw n (by rw [List.getElem_replicate]; exact hn)
  -- step 2: into some `C_P`
  obtain ⟨k₂, hk₂, x₂, hx₂, hx₂0, hx₂C⟩ := descent hF hd hK h89 hx₁B hx₁0 F.toList
    (fun S hS => adm_mem hF (Finset.mem_toList.mp hS))
    (fun x' ⟨u, w, l, hu, hwu, hl, he⟩ => by
      rw [he]
      refine hx₁CN u hu w hwu _ fun P hP => (hF P hP).prod_mem l ?_
      exact exists_mem_of_forall₂ hl (Finset.mem_toList.mpr hP))
  obtain ⟨hx₂B, hx₂y⟩ := reach_props hF hd hK h89 hx₁B hx₂
  exact ⟨F.toList[k₂], Finset.mem_toList.mp (List.getElem_mem hk₂), x₂, ⟨hx₂B, hx₂C⟩, hx₂0,
    hx₂y y (hx₁y y hyx)⟩

variable {P : Set R} (hP : P ∈ F)
include hP

omit hP in
theorem CC_zero : (0 : R) ∈ CC F P :=
  ⟨⟨fun Q hQ => (hF Q hQ).zero_mem, fun n _ => mul_zero n⟩, fun t ht w hw z _ => by
    rw [eq_zero_of_mul_good hF hd hK h89 ht hw, zero_mul]⟩

omit hP in
theorem CC_add {x x' : R} (hx : x ∈ CC F P) (hx' : x' ∈ CC F P) : x + x' ∈ CC F P := by
  refine ⟨⟨fun Q hQ => (hF Q hQ).add_mem (hx.1.1 Q hQ) (hx'.1.1 Q hQ),
    fun n hn => by rw [mul_add, hx.1.2 n hn, hx'.1.2 n hn, add_zero]⟩, ?_⟩
  intro t ht w hw z hz
  obtain ⟨w₁, -, hw₁⟩ := exists_mul_good_eq hF hd hK h89 ht hx.1
  obtain ⟨w₂, -, hw₂⟩ := exists_mul_good_eq hF hd hK h89 ht hx'.1
  have : w = w₁ + w₂ := mul_cancel_good hF hd hK h89 ht (by rw [hw, add_mul, hw₁, hw₂])
  rw [this, add_mul, hx.2 t ht w₁ hw₁ z hz, hx'.2 t ht w₂ hw₂ z hz, add_zero]

omit hP in
theorem CC_mul_left (r : R) {x : R} (hx : x ∈ CC F P) : r * x ∈ CC F P := by
  refine ⟨B0_mul_left hF r hx.1, fun t ht w hw z hz => ?_⟩
  obtain ⟨w₁, -, hw₁⟩ := exists_mul_good_eq hF hd hK h89 ht hx.1
  have : w = r * w₁ := mul_cancel_good hF hd hK h89 ht (by rw [hw, mul_assoc, hw₁])
  rw [this, mul_assoc, hx.2 t ht w₁ hw₁ z hz, mul_zero]

omit hP in
theorem CC_neg {x : R} (hx : x ∈ CC F P) : -x ∈ CC F P := by
  simpa using CC_mul_left hF hd hK h89 (-1) hx

theorem CC_mul_right {x : R} (hx : x ∈ CC F P) (r : R) : x * r ∈ CC F P := by
  refine ⟨B0_mul_right hF hx.1 r, fun t ht w hw z hz => ?_⟩
  obtain ⟨u, hu, r', hr'⟩ := good_perm hF hd ht r
  obtain ⟨w₁, -, hw₁⟩ := exists_mul_good_eq hF hd hK h89 hu hx.1
  have : w = w₁ * r' := mul_cancel_good hF hd hK h89 ht (by
    rw [hw, mul_assoc, ← hr', ← mul_assoc, hw₁])
  rw [this, mul_assoc]
  exact hx.2 u hu w₁ hw₁ _ ((hF P hP).mul_left r' hz)

omit hd hK h89 hP in
theorem CC_kill {x : R} (hx : x ∈ CC F P) {z : R} (hz : z ∈ P) : x * z = 0 :=
  hx.2 1 (good_one hF) x (mul_one x) z hz

omit hP in
theorem CC_inv {t : R} (ht : Good F t) {x : R} (hx : x ∈ CC F P) :
    ∃ w ∈ CC F P, w * t = x := by
  obtain ⟨w, hwB, hw⟩ := exists_mul_good_eq hF hd hK h89 ht hx.1
  refine ⟨w, ⟨hwB, fun t' ht' w' hw' z hz => ?_⟩, hw⟩
  exact hx.2 (t' * t) (good_mul hF ht' ht) w' (by rw [← mul_assoc, hw', hw]) z hz

variable (hinc : ∀ P ∈ F, ∀ Q ∈ F, P ⊆ Q → P = Q)
include hinc

omit hd hK h89 in
theorem exists_good_mul_add {a : R} (ha : a ∉ P) : ∃ c z, z ∈ P ∧ Good F (a * c + z) := by
  obtain ⟨g, ⟨c, z, hz, rfl⟩, hg⟩ := exists_forall_not_mem
    (I := {g | ∃ c z, z ∈ P ∧ g = a * c + z}) ⟨0, 0, (hF P hP).zero_mem, by simp⟩
    (fun _ ⟨c, z, hz, he⟩ _ ⟨c', z', hz', he'⟩ =>
      ⟨c + c', z + z', (hF P hP).add_mem hz hz', by rw [he, he']; noncomm_ring⟩)
    (fun g ⟨c, z, hz, he⟩ g' ⟨c', z', hz', he'⟩ =>
      ⟨c * g', z * g', (hF P hP).mul_right _ hz, by rw [he]; noncomm_ring⟩)
    F hF (fun Q hQ hsub => by
      have hPQ : P ⊆ Q := fun z hz => hsub ⟨0, z, hz, by simp⟩
      rw [← hinc P hP Q hQ hPQ] at hsub
      exact ha (hsub ⟨1, 0, (hF P hP).zero_mem, by simp⟩))
  exact ⟨c, z, hz, hg⟩

omit hd hK h89 in
theorem exists_good_mul_add' {a : R} (ha : a ∉ P) : ∃ c z, z ∈ P ∧ Good F (c * a + z) := by
  obtain ⟨g, ⟨c, z, hz, rfl⟩, hg⟩ := exists_forall_not_mem
    (I := {g | ∃ c z, z ∈ P ∧ g = c * a + z}) ⟨0, 0, (hF P hP).zero_mem, by simp⟩
    (fun _ ⟨c, z, hz, he⟩ _ ⟨c', z', hz', he'⟩ =>
      ⟨c + c', z + z', (hF P hP).add_mem hz hz', by rw [he, he']; noncomm_ring⟩)
    (fun g ⟨c, z, hz, he⟩ g' ⟨c', z', hz', he'⟩ =>
      ⟨g * c', g * z', (hF P hP).mul_left _ hz', by rw [he']; noncomm_ring⟩)
    F hF (fun Q hQ hsub => by
      have hPQ : P ⊆ Q := fun z hz => hsub ⟨0, z, hz, by simp⟩
      rw [← hinc P hP Q hQ hPQ] at hsub
      exact ha (hsub ⟨1, 0, (hF P hP).zero_mem, by simp⟩))
  exact ⟨c, z, hz, hg⟩

theorem CC_eq_zero_of_mul {a : R} (ha : a ∉ P) {x : R} (hx : x ∈ CC F P) (hxa : x * a = 0) :
    x = 0 := by
  obtain ⟨c, z, hz, hg⟩ := exists_good_mul_add hF hP hinc ha
  refine eq_zero_of_mul_good hF hd hK h89 hg ?_
  rw [mul_add, ← mul_assoc, hxa, zero_mul, zero_add, CC_kill hF hx hz]

theorem CC_exists_mul_eq {a : R} (ha : a ∉ P) {x : R} (hx : x ∈ CC F P) :
    ∃ w ∈ CC F P, w * a = x := by
  obtain ⟨c, z, hz, hg⟩ := exists_good_mul_add' hF hP hinc ha
  obtain ⟨w₀, hw₀, hw₀g⟩ := CC_inv hF hd hK h89 hg hx
  refine ⟨w₀ * c, CC_mul_right hF hd hK h89 hP hw₀ c, ?_⟩
  rw [← hw₀g, mul_add, CC_kill hF hw₀ hz, add_zero, mul_assoc]

end Detect

/-! ## Part 4: `C_P` is a finite-dimensional vector space -/

section VectorSpace

/-- **Finite dimension from finite right uniform dimension**: if a division ring `D` acts on an
additive subgroup `C ⊆ R` so that the scalars `ι r` act as right multiplication by `r`, then
`D`-independent vectors span independent right ideals of `R`. -/
theorem finiteDimensional_of_P_85_right (h85 : P_85.right R) (C : AddSubgroup R)
    {D : Type*} [DivisionRing D] [Module D C] (ι : R → D)
    (hsmul : ∀ (r : R) (x : C), ((ι r • x : C) : R) = (x : R) * r) : FiniteDimensional D C := by
  classical
  by_contra hfin
  let b := Module.Basis.ofVectorSpace D C
  have hinf : (Module.Basis.ofVectorSpaceIndex D C).Infinite := fun hf =>
    hfin (FiniteDimensional.of_finite_basis b hf)
  let e := hinf.natEmbedding
  let v : ℕ → C := fun n => b (e n)
  have hv : LinearIndependent D v := b.linearIndependent.comp e e.injective
  apply h85
  refine ⟨fun n => Submodule.span Rᵐᵒᵖ {MulOpposite.op (v n : R)}, fun n hn => hv.ne_zero n ?_,
    ?_⟩
  · have : MulOpposite.op (v n : R) ∈ Submodule.span Rᵐᵒᵖ {MulOpposite.op (v n : R)} :=
      Submodule.subset_span rfl
    have hn' : Submodule.span Rᵐᵒᵖ {MulOpposite.op (v n : R)} = ⊥ := hn
    rw [hn', Submodule.mem_bot] at this
    exact Subtype.ext (MulOpposite.op_injective this)
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  have hle : (⨆ (j : ℕ) (_ : j ≠ i), Submodule.span Rᵐᵒᵖ {MulOpposite.op (v j : R)}) ≤
      Submodule.span Rᵐᵒᵖ {y | ∃ j, j ≠ i ∧ y = MulOpposite.op (v j : R)} := by
    refine iSup₂_le fun j hj => Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨j, hj, rfl⟩
  obtain ⟨m, c, g, hsum⟩ := Submodule.mem_span_set'.mp (hle hz2)
  choose k hk hkg using fun l : Fin m => (g l).property
  have key : (v i : R) * MulOpposite.unop a = ∑ l, (v (k l) : R) * MulOpposite.unop (c l) := by
    have := congrArg MulOpposite.unop hsum
    simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, Finset.unop_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hkg l, MulOpposite.unop_op]
  have hkeyC : ι (MulOpposite.unop a) • v i = ∑ l, ι (MulOpposite.unop (c l)) • v (k l) := by
    apply Subtype.ext
    rw [hsmul, AddSubgroup.val_finsetSum, key]
    exact Finset.sum_congr rfl fun l _ => (hsmul _ _).symm
  let f : ℕ →₀ D := (∑ l, Finsupp.single (k l) (ι (MulOpposite.unop (c l)))) -
    Finsupp.single i (ι (MulOpposite.unop a))
  have hf : Finsupp.linearCombination D v f = 0 := by
    simp only [f, map_sub, map_sum, Finsupp.linearCombination_single]
    rw [hkeyC, sub_self]
  have hf0 := (linearIndependent_iff.mp hv) f hf
  have hfi : f i = 0 := by rw [hf0]; rfl
  have hιa : ι (MulOpposite.unop a) = 0 := by
    simp only [f, Finsupp.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_eq_same] at hfi
    rw [Finset.sum_eq_zero fun l _ => by rw [Finsupp.single_apply, ite_eq_right (hk l)], zero_sub,
      neg_eq_zero]
      at hfi
    exact hfi
  have h0 : (v i : R) * MulOpposite.unop a = 0 := by
    rw [← hsmul, hιa, zero_smul, ZeroMemClass.coe_zero]
  rw [smul_eq_mul]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, h0, MulOpposite.unop_zero]


/-- **`C_P` as a vector space.**  An additive subgroup `C ⊆ R`, stable under multiplication on
both sides, killed on the right by a completely prime ideal `P`, on which every `a ∉ P` acts
bijectively on the right, is a vector space over the division ring `D = Frac(R / P)ᵐᵒᵖ`
(`R / P` is a left Ore domain by Stephenson's criterion), finite-dimensional when `R` has finite
right uniform dimension, and `R` acts on it `D`-linearly by left multiplication. -/
theorem exists_vectorSpace (hd : P_104.left R) (h85 : P_85.right R) {P : Set R} (hP : IsCP P)
    (C : AddSubgroup R) (c1 : ∀ x ∈ C, ∀ r : R, x * r ∈ C) (c2 : ∀ r : R, ∀ x ∈ C, r * x ∈ C)
    (c3 : ∀ x ∈ C, ∀ z ∈ P, x * z = 0) (c4 : ∀ a ∉ P, ∀ x ∈ C, x * a = 0 → x = 0)
    (c5 : ∀ a ∉ P, ∀ x ∈ C, ∃ w ∈ C, w * a = x) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Module D C) (_ : FiniteDimensional D C)
      (φ : R →+* Module.End D C), ∀ (y : R) (x : C), (φ y x : R) = y * x := by
  classical
  let I : Ideal R :=
    { carrier := P
      add_mem' := hP.add_mem
      zero_mem' := hP.zero_mem
      smul_mem' := fun c _ hx => hP.mul_left c hx }
  have hI : ∀ x, x ∈ I ↔ x ∈ P := fun _ => Iff.rfl
  have : I.IsTwoSided := ⟨fun b ha => hP.mul_right b ha⟩
  let A := R ⧸ I
  have hmk0 : ∀ r : R, (Ideal.Quotient.mk I r : A) = 0 ↔ r ∈ P := fun r =>
    (Ideal.Quotient.eq_zero_iff_mem).trans (hI r)
  have : Nontrivial A := ⟨⟨0, 1, fun h => hP.one_not_mem ((hmk0 1).mp (by
    rw [map_one]; exact h.symm))⟩⟩
  have : NoZeroDivisors A := ⟨fun {a b} h => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hmk0] at h
    rcases hP.mem_or_mem h with h | h
    · exact Or.inl ((hmk0 a).mpr h)
    · exact Or.inr ((hmk0 b).mpr h)⟩
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  have hore : ∀ (a : A) (s : nonZeroDivisors A), ∃ (a' : A) (s' : nonZeroDivisors A),
      (s' : A) * a = a' * s := by
    intro a s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : A)
    have htP : t ∉ P := fun h => nonZeroDivisors.coe_ne_zero s (by rw [← ht]; exact (hmk0 t).mpr h)
    obtain ⟨u, hu, r', hr'⟩ := exists_avoid hd {P} (by simpa using hP) (by simpa using htP) a
    have huP : u ∉ P := by simpa using hu
    refine ⟨Ideal.Quotient.mk I r', ⟨Ideal.Quotient.mk I u,
      mem_nonZeroDivisors_of_ne_zero fun h => huP ((hmk0 u).mp h)⟩, ?_⟩
    simp only
    rw [← ht, ← map_mul, ← map_mul, hr']
  choose oreNum oreDenom hore_eq using hore
  have : OreLocalization.OreSet (nonZeroDivisors A) :=
    { ore_right_cancel := fun r₁ r₂ s h => ⟨1, by
        rw [OneMemClass.coe_one, one_mul, one_mul]
        exact mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero s) h⟩
      oreNum := oreNum
      oreDenom := oreDenom
      ore_eq := hore_eq }
  let Q := OreLocalization (nonZeroDivisors A) A
  let E := Module.End ℤ C
  let rmul : R → E := fun r =>
    { toFun := fun x => ⟨(x : R) * r, c1 x x.property r⟩
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun n x => Subtype.ext (by
        change ((n • x : C) : R) * r = n • ((x : R) * r)
        rw [AddSubgroup.coe_zsmul, smul_mul_assoc]) }
  have rmul_apply : ∀ r (x : C), ((rmul r x : C) : R) = (x : R) * r := fun _ _ => rfl
  let ρR : R →+* Eᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op (rmul r)
      map_one' := by
        apply MulOpposite.unop_injective; ext x; simp [rmul_apply]
      map_mul' := fun r s => by
        apply MulOpposite.unop_injective; ext x
        change (x : R) * (r * s) = (x : R) * r * s
        rw [mul_assoc]
      map_zero' := by
        apply MulOpposite.unop_injective; ext x; simp [rmul_apply]
      map_add' := fun r s => by
        apply MulOpposite.unop_injective; ext x
        change (x : R) * (r + s) = (x : R) * r + (x : R) * s
        rw [mul_add] }
  let ρ : A →+* Eᵐᵒᵖ := Ideal.Quotient.lift I ρR fun a ha => by
    apply MulOpposite.unop_injective; ext x
    simp [ρR, rmul_apply, c3 x x.property a ha]
  have hρ : ∀ r, ρ (Ideal.Quotient.mk I r) = MulOpposite.op (rmul r) := fun r =>
    Ideal.Quotient.lift_mk I ρR _
  have hunit : ∀ s : nonZeroDivisors A, IsUnit (ρ s) := by
    intro s
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : A)
    have htP : t ∉ P := fun h => nonZeroDivisors.coe_ne_zero s (by rw [← ht]; exact (hmk0 t).mpr h)
    rw [← ht, hρ]
    refine IsUnit.op ((Module.End.isUnit_iff _).mpr ⟨fun x y hxy => ?_, fun x => ?_⟩)
    · have : ((x : R) - y) * t = 0 := by
        have := congrArg Subtype.val hxy
        simp only [rmul_apply] at this
        rw [sub_mul, this, sub_self]
      exact Subtype.ext (sub_eq_zero.mp (c4 t htP _ (C.sub_mem x.property y.property) this))
    · obtain ⟨w, hw, hwt⟩ := c5 t htP x x.property
      exact ⟨⟨w, hw⟩, Subtype.ext hwt⟩
  let fS : nonZeroDivisors A →* Eᵐᵒᵖˣ :=
    { toFun := fun s => (hunit s).unit
      map_one' := Units.ext (by simp)
      map_mul' := fun a b => Units.ext (by simp) }
  let ψ : Q →+* Eᵐᵒᵖ := OreLocalization.universalHom ρ fS fun s => (IsUnit.unit_spec _).symm
  let φD : Qᵐᵒᵖ →+* E := (RingEquiv.opOp E).symm.toRingHom.comp (RingHom.op ψ)
  let _ : Module Qᵐᵒᵖ C := Module.compHom C φD
  have smul_def : ∀ (d : Qᵐᵒᵖ) (x : C), d • x = φD d x := fun _ _ => rfl
  let lmul : R → E := fun y =>
    { toFun := fun x => ⟨y * x, c2 y x x.property⟩
      map_add' := fun x x' => Subtype.ext (mul_add _ _ _)
      map_smul' := fun n x => Subtype.ext (by
        change y * ((n • x : C) : R) = n • (y * (x : R))
        rw [AddSubgroup.coe_zsmul, mul_smul_comm]) }
  have lmul_apply : ∀ y (x : C), ((lmul y x : C) : R) = y * x := fun _ _ => rfl
  have hcomm : ∀ (y : R) (q : Q), Commute (MulOpposite.op (lmul y)) (ψ q) := by
    intro y q
    have hρc : ∀ a : A, Commute (MulOpposite.op (lmul y)) (ρ a) := by
      intro a
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hρ]
      apply MulOpposite.unop_injective
      ext x
      change y * (x : R) * r = y * ((x : R) * r)
      rw [mul_assoc]
    induction q using OreLocalization.ind with
    | _ a s =>
    rw [OreLocalization.universalHom_apply]
    refine Commute.mul_right (Commute.units_inv_right ?_) (hρc a)
    rw [show ((fS s : Eᵐᵒᵖˣ) : Eᵐᵒᵖ) = ρ s from IsUnit.unit_spec _]
    exact hρc s
  let φ : R →+* Module.End Qᵐᵒᵖ C :=
    { toFun := fun y =>
        { toFun := lmul y
          map_add' := (lmul y).map_add
          map_smul' := fun d x => by
            have := (hcomm y (MulOpposite.unop d)).unop
            simp only [MulOpposite.unop_op] at this
            exact congrArg (fun f : E => f x) this.eq }
      map_one' := by ext x; exact one_mul (x : R)
      map_mul' := fun y z => by ext x; exact mul_assoc y z (x : R)
      map_zero' := by ext x; exact zero_mul (x : R)
      map_add' := fun y z => by ext x; exact add_mul y z (x : R) }
  have hfd : FiniteDimensional Qᵐᵒᵖ C :=
    finiteDimensional_of_P_85_right h85 C
      (fun r => MulOpposite.op (OreLocalization.numeratorRingHom (Ideal.Quotient.mk I r)))
      fun r x => by
        rw [smul_def]
        simp only [φD, RingHom.coe_comp, Function.comp_apply, RingHom.op_apply_apply,
          MulOpposite.unop_op, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [show ψ (OreLocalization.numeratorRingHom (Ideal.Quotient.mk I r)) =
            ρ (Ideal.Quotient.mk I r) from OreLocalization.universalHom_commutes _ _ _, hρ]
        rfl
  exact ⟨Qᵐᵒᵖ, inferInstance, inferInstance, hfd, φ, fun y x => rfl⟩

end VectorSpace

/-! ## Part 5: assembly -/

/-- **Left distributive ∧ ACC on left annihilators ∧ finite uniform dimension on both sides ⟹
left Ore.**  The non-regular elements are covered by the family `F` of Part 1 together with
the completely prime singular sets of the finite-dimensional bimodules `C_P` (Part 4 and
`exists_cover`); `P_94_left_of_cover` concludes. -/
theorem P_94_left_of_goldie (hd : P_104.left R) (h85l : P_85.left R) (h85r : P_85.right R)
    (h89 : P_89.left R) : P_94.left R := by
  classical
  obtain ⟨F, hF, hFreg, hinc, K, hK⟩ := exists_cp_family hd h85l h89
  have hK' : ∀ l : List R, l.length = K → (∀ x ∈ l, x ∈ NN F) → l.prod = 0 := hK
  have hG : ∀ P ∈ F, ∃ G : Finset (Set R), (∀ Q ∈ G, IsCP Q) ∧
      (∀ Q ∈ G, ∀ s ∈ nonZeroDivisors R, s ∉ Q) ∧
      ∀ y, (∀ Q ∈ G, y ∉ Q) → ∀ x ∈ CC F P, y * x = 0 → x = 0 := by
    intro P hP
    let C : AddSubgroup R :=
      { carrier := CC F P
        add_mem' := CC_add hF hd hK' h89
        zero_mem' := CC_zero hF hd hK' h89
        neg_mem' := CC_neg hF hd hK' h89 }
    obtain ⟨D, _, _, _, φ, hφ⟩ := exists_vectorSpace hd h85r (hF P hP) C
      (fun x hx r => CC_mul_right hF hd hK' h89 hP hx r)
      (fun r x hx => CC_mul_left hF hd hK' h89 r hx)
      (fun x hx z hz => CC_kill hF hx hz)
      (fun a ha x hx hxa => CC_eq_zero_of_mul hF hd hK' h89 hP hinc ha hx hxa)
      (fun a ha x hx => CC_exists_mul_eq hF hd hK' h89 hP hinc ha hx)
    obtain ⟨G, hGcp, hGinj, hGcov⟩ := exists_cover (φ := φ) hd
    refine ⟨G, hGcp, fun Q hQ s hs => hGinj Q hQ s fun x x' hxx' => ?_, fun y hy x hx hyx => ?_⟩
    · have h : s * ((x : R) - x') = 0 := by
        have := congrArg Subtype.val hxx'
        rw [hφ, hφ] at this
        rw [mul_sub, this, sub_self]
      exact Subtype.ext (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 _ h))
    · have := hGcov y hy (a₁ := ⟨x, hx⟩) (a₂ := 0) (Subtype.ext (by rw [hφ, map_zero]; exact hyx))
      exact congrArg Subtype.val this
  choose! G hGcp hGreg hGcov using hG
  refine P_94_left_of_cover hd (F ∪ F.biUnion G) (fun Q hQ => ?_) (fun Q hQ => ?_) ?_
  · rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact hF Q hQ
    · obtain ⟨P, hP, hQP⟩ := Finset.mem_biUnion.mp hQ
      exact hGcp P hP Q hQP
  · rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact hFreg Q hQ
    · obtain ⟨P, hP, hQP⟩ := Finset.mem_biUnion.mp hQ
      exact hGreg P hP Q hQP
  · intro y hy
    have hgood : Good F y := fun P hP => hy P (Finset.mem_union_left _ hP)
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hyx => ?_, fun x hxy => eq_zero_of_mul_good hF hd hK' h89 hgood hxy⟩
    by_contra hx0
    obtain ⟨P, hP, x', hx', hx'0, hyx'⟩ := detect hF hd hK' h89 hgood hyx hx0
    exact hx'0 (hGcov P hP y (fun Q hQ => hy Q (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨P, hP, hQ⟩))) x' hx' hyx')

end DistributiveUniformDim

end DartLean
