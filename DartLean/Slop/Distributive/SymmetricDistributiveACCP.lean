module

public import DartLean.Slop.Distributive.DistributiveUniformDimHelpers
public import DartLean.Slop.Distributive.DistributiveGoldieOre
public import DartLean.Slop.Distributive.ReversibleDistributiveACCP
public import DartLean.Slop.ChainConditions.ACCPCorner
public import DartLean.Slop.RingProperties.P_35.Meta
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.RingProperties.P_94.Meta
public import DartLean.Slop.RingTheorems.T_101123
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.RingProperties.P_36.Def
public import Mathlib.Tactic.ENatToNat
public import DartLean.Slop.RingTheorems.T_178
public import DartLean.Slop.Distributive.DistributiveCrossNoetherian
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.Distributive.ChainACCP

@[expose] public section

universe u

namespace DartLean

/-! # Symmetric (or semilocal 2-primal) left distributive rings with right ACCP

In both cases, `A` is **left distributive**
(`P_104.left`) with **ACC on principal right ideals** (`P_88.right`), and either **symmetric**
(`abc = 0 ⟹ acb = 0`, `P_36`) or **semilocal and 2-primal** (`P_24`, `P_34`).  "cp" means
completely prime two-sided ideal (`DistributiveUniformDim.IsCP`).  Conclusion: `A` is a finite
product of local left principal ideal rings and domains, so it has ACC on left annihilators, is
left Ore and is left coherent.

* `exists_isCP_avoid`: for a multiplicative set `S` and an element `u` with `s uᵏ ≠ 0`
  (`s ∈ S`), some cp ideal misses every `s uᵏ` (`A` symmetric).  A *symmetric ideal* (a left
  ideal `I` with `xyz ∈ I ⟹ xzy ∈ I`) maximal among those missing every `s uᵏ` is completely
  prime; `{0}` is a symmetric ideal because `A` is symmetric.
* `exists_isMinCP_subset`: every cp ideal contains a minimal cp ideal (Zorn).
* `exists_mul_pow_eq_zero` (**local nilpotence**, symmetric): `u ∈ P`, `P` minimal cp ⟹
  `s uᵏ = 0` for some `s ∉ P`.  `isNilpotent_of_forall_isMinCP`: the minimal cp ideals meet in a
  nil set (symmetric); `isNilpotent_of_P_34`: the same for 2-primal rings.
* `exists_one_sub_mem` (Tuganbaev 1998, 7.13 mirrored): in a left distributive ring
  two incomparable cp ideals are comaximal.
* `finite_isMinCP` (symmetric): finitely many minimal cp ideals.  For distinct minimal
  `P₀, …, Pₙ` we build `xᵢ ∉ Pᵢ` with the left ideals `A xᵢ` pairwise disjoint; finite left
  uniform dimension (`finiteUniformDimension_of_reversible_distributive_accp`) bounds `n`.  `finite_isMaximal_of_P_24` and
  `finite_isMinCP_of_finite_isMaximal`: the semilocal route.
* `exists_decomposition`: lifting the idempotents of `A / ⋂ Pᵢ ≅ ∏ A / Pᵢ` (nil kernel) gives
  complete orthogonal central idempotents `eᵢ` with `1 - eᵢ ∈ Pᵢ` and `eᵢ ∈ Pⱼ` (`j ≠ i`).
* `P_89_P_94_P_87_left_of_isCP_le` (one factor, reversible or finitely many maximal left ideals):
  with a cp ideal `Q` inside every cp ideal the factor is local (a left chain ring, hence a left
  PIR by the chain ACCP criterion) or a domain (`Q = 0`: for `z ∈ Q` Stephenson gives `z = r₁ t = r₂ t² = ⋯`, right
  ACCP gives `rₖ(1 - st) = 0`; reversibility, or `t ∈ J`, finishes).
* `P_89_P_94_P_87_left` (**T_101127**) and `P_89_P_94_P_87_left_of_P_24`.
-/

namespace SymDistACCP

open DistributiveUniformDim

variable {A : Type u} [Ring A]

/-! ### Symmetric ideals -/

/-- A left ideal (as a set) in which the membership of a triple product is invariant under
swapping the last two factors. -/
structure IsSymIdeal (I : Set A) : Prop where
  zero_mem : (0 : A) ∈ I
  add_mem : ∀ {x y : A}, x ∈ I → y ∈ I → x + y ∈ I
  mul_left : ∀ (r : A) {x : A}, x ∈ I → r * x ∈ I
  swap : ∀ {x y z : A}, x * y * z ∈ I → x * z * y ∈ I

namespace IsSymIdeal

variable {I : Set A}

theorem mul_right (h : IsSymIdeal I) {x : A} (r : A) (hx : x ∈ I) : x * r ∈ I := by
  have := h.swap (x := 1) (y := r) (z := x) (by simpa using h.mul_left r hx)
  simpa using this

theorem swap4 (h : IsSymIdeal I) {a b c d : A} (habcd : a * b * c * d ∈ I) :
    a * c * b * d ∈ I := by
  have h1 : a * (b * d) * c ∈ I := by simpa [mul_assoc] using h.swap habcd
  simpa [mul_assoc] using h.swap h1

theorem colon (h : IsSymIdeal I) (b : A) : IsSymIdeal {x | x * b ∈ I} where
  zero_mem := by simpa using h.zero_mem
  add_mem hx hy := by simpa [add_mul] using h.add_mem hx hy
  mul_left r x hx := by simpa [mul_assoc] using h.mul_left r hx
  swap hxyz := h.swap4 hxyz

end IsSymIdeal

theorem isSymIdeal_zero (h36 : P_36 A) : IsSymIdeal ({0} : Set A) where
  zero_mem := rfl
  add_mem hx hy := by simp_all
  mul_left r x hx := by simp_all
  swap h := h36 _ _ _ h

/-- `P_36` gives the insertion property `ab = 0 ⟹ arb = 0`. -/
theorem mul_mul_eq_zero (h36 : P_36 A) {a b : A} (r : A) (h : a * b = 0) : a * r * b = 0 :=
  h36 a b r (by rw [h, zero_mul])

/-! ### Completely prime ideals avoiding `S uᵏ` -/

/-- **A cp ideal avoiding `S uᵏ`.** -/
theorem exists_isCP_avoid (h36 : P_36 A) (S : Set A) (hS1 : (1 : A) ∈ S)
    (hSmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (u : A) (h0 : ∀ s ∈ S, ∀ k : ℕ, s * u ^ k ≠ 0) :
    ∃ Q : Set A, IsCP Q ∧ ∀ s ∈ S, ∀ k : ℕ, s * u ^ k ∉ Q := by
  classical
  set 𝒮 : Set (Set A) := {I | IsSymIdeal I ∧ ∀ s ∈ S, ∀ k : ℕ, s * u ^ k ∉ I} with h𝒮
  have h0mem : ({0} : Set A) ∈ 𝒮 := ⟨isSymIdeal_zero h36, fun s hs k h => h0 s hs k h⟩
  obtain ⟨Q, -, hQ⟩ := zorn_subset_nonempty 𝒮 (fun c hc hchain hne => by
    refine ⟨⋃₀ c, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨I, hI⟩ := hne
      exact ⟨I, hI, (hc hI).1.zero_mem⟩
    · rintro x y ⟨I, hI, hx⟩ ⟨J, hJ, hy⟩
      rcases hchain.total hI hJ with h | h
      · exact ⟨J, hJ, (hc hJ).1.add_mem (h hx) hy⟩
      · exact ⟨I, hI, (hc hI).1.add_mem hx (h hy)⟩
    · rintro r x ⟨I, hI, hx⟩
      exact ⟨I, hI, (hc hI).1.mul_left r hx⟩
    · rintro x y z ⟨I, hI, hx⟩
      exact ⟨I, hI, (hc hI).1.swap hx⟩
    · rintro s hs k ⟨I, hI, hx⟩
      exact (hc hI).2 s hs k hx) {0} h0mem
  obtain ⟨hQs, hQav⟩ := hQ.prop
  -- a symmetric ideal strictly above `Q` meets `S uᵏ`
  have hbig : ∀ I : Set A, IsSymIdeal I → Q ⊆ I → ∀ a ∈ I, a ∉ Q →
      ∃ s ∈ S, ∃ k : ℕ, s * u ^ k ∈ I := by
    intro I hI hQI a ha haQ
    by_contra hcon
    push Not at hcon
    exact haQ (hQ.2 ⟨hI, hcon⟩ hQI ha)
  refine ⟨Q, ⟨hQs.zero_mem, hQs.add_mem, hQs.mul_left, fun r hx => hQs.mul_right r hx,
    fun h => hQav 1 hS1 0 (by simpa using h), fun {a b} hab => ?_⟩, hQav⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  obtain ⟨s₁, hs₁, k₁, h₁⟩ := hbig _ (hQs.colon b) (fun x hx => hQs.mul_right b hx) a hab ha
  have h₁' : b * (s₁ * u ^ k₁) ∈ Q := by
    have := hQs.swap (x := 1) (y := s₁ * u ^ k₁) (z := b) (by simpa using h₁)
    simpa using this
  obtain ⟨s₂, hs₂, k₂, h₂⟩ := hbig _ (hQs.colon (s₁ * u ^ k₁))
    (fun x hx => hQs.mul_right _ hx) b h₁' hb
  have h₃ := hQs.swap (x := s₂) (y := u ^ k₂) (z := s₁ * u ^ k₁) h₂
  apply hQav (s₂ * s₁) (hSmul _ hs₂ _ hs₁) (k₁ + k₂)
  simpa [mul_assoc, pow_add] using h₃

/-! ### Minimal completely prime ideals -/

/-- A minimal completely prime ideal. -/
def IsMinCP (P : Set A) : Prop := IsCP P ∧ ∀ Q : Set A, IsCP Q → Q ⊆ P → Q = P

/-- Every cp ideal contains a minimal cp ideal. -/
theorem exists_isMinCP_subset {P : Set A} (hP : IsCP P) : ∃ Q, IsMinCP Q ∧ Q ⊆ P := by
  obtain ⟨Q, hQP, hQ⟩ := zorn_superset_nonempty {Q : Set A | IsCP Q} (fun c hc hchain hne => by
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · exact fun I hI => (hc hI).zero_mem
    · exact fun hx hy I hI => (hc hI).add_mem (hx I hI) (hy I hI)
    · exact fun r x hx I hI => (hc hI).mul_left r (hx I hI)
    · exact fun r hx I hI => (hc hI).mul_right r (hx I hI)
    · obtain ⟨I, hI⟩ := hne
      exact fun h => (hc hI).one_not_mem (h I hI)
    · intro x y hxy
      by_contra hcon
      simp only [not_or, Set.mem_sInter, not_forall] at hcon
      obtain ⟨⟨I, hI, hx⟩, ⟨J, hJ, hy⟩⟩ := hcon
      rcases hchain.total hI hJ with h | h
      · rcases (hc hI).mem_or_mem (hxy I hI) with h' | h'
        · exact hx h'
        · exact hy (h h')
      · rcases (hc hJ).mem_or_mem (hxy J hJ) with h' | h'
        · exact hx (h h')
        · exact hy h') P hP
  exact ⟨Q, ⟨hQ.prop, fun Q' hQ' hle => le_antisymm hle (hQ.2 hQ' hle)⟩, hQP⟩

/-- Two distinct minimal cp ideals are incomparable. -/
theorem IsMinCP.not_subset {P P' : Set A} (hP : IsMinCP P) (hP' : IsMinCP P') (hne : P ≠ P') :
    ¬ P ⊆ P' := fun h => hne (hP'.2 P hP.1 h)

/-- In a left distributive ring two incomparable cp ideals are comaximal. -/
theorem exists_one_sub_mem (hd : P_104.left A) {P P' : Set A} (hP : IsCP P) (hP' : IsCP P')
    (h₁ : ¬ P ⊆ P') (h₂ : ¬ P' ⊆ P) : ∃ a ∈ P, 1 - a ∈ P' := by
  obtain ⟨x, hxP, hxP'⟩ := Set.not_subset.mp h₁
  obtain ⟨y, hyP', hyP⟩ := Set.not_subset.mp h₂
  obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd x y
  have hα : α ∈ P' := by
    rcases hP'.mem_or_mem (h1 ▸ hP'.mul_left c hyP' : α * x ∈ P') with h | h
    · exact h
    · exact absurd h hxP'
  have hα' : 1 - α ∈ P := by
    rcases hP.mem_or_mem (h2 ▸ hP.mul_left d hxP : (1 - α) * y ∈ P) with h | h
    · exact h
    · exact absurd h hyP
  exact ⟨1 - α, hα', by simpa using hα⟩

/-- **Local nilpotence.** If `P` is a minimal cp ideal and `u ∈ P`, then `s uᵏ = 0` for some
`s ∉ P`. -/
theorem exists_mul_pow_eq_zero (h36 : P_36 A) {P : Set A} (hP : IsMinCP P) {u : A}
    (hu : u ∈ P) : ∃ s ∉ P, ∃ k : ℕ, s * u ^ k = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQ, hQav⟩ := exists_isCP_avoid h36 Pᶜ hP.1.one_not_mem
    (fun a ha b hb h => (hP.1.mem_or_mem h).elim ha hb) u hcon
  have hQP : Q ⊆ P := fun x hx => by
    by_contra hxP
    exact hQav x hxP 0 (by simpa using hx)
  have := hP.2 Q hQ hQP
  exact hQav 1 hP.1.one_not_mem 1 (by simpa [this] using hu)

/-- The intersection of all minimal cp ideals is nil. -/
theorem isNilpotent_of_forall_isMinCP (h36 : P_36 A) {z : A}
    (hz : ∀ P : Set A, IsMinCP P → z ∈ P) : IsNilpotent z := by
  by_contra hcon
  obtain ⟨Q, hQ, hQav⟩ := exists_isCP_avoid h36 {1} rfl (fun a ha b hb => by simp_all) z
    (fun s hs k h => hcon ⟨k, by simpa [Set.mem_singleton_iff.mp hs] using h⟩)
  obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := exists_isMinCP_subset hQ
  exact hQav 1 rfl 1 (by simpa using hQ₀Q (hz Q₀ hQ₀))

/-- Finitely many elements of a minimal cp ideal `P` are killed (on the right, after raising to a
common power) by one element outside `P`. -/
theorem exists_kill (h36 : P_36 A) {P : Set A} (hP : IsMinCP P) (F : Finset A)
    (hF : ∀ a ∈ F, a ∈ P) : ∃ x ∉ P, ∃ k : ℕ, ∀ a ∈ F, x * a ^ k = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, hP.1.one_not_mem, 0, by simp⟩
  | insert a F haF ih =>
    obtain ⟨x, hx, k, hk⟩ := ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
    obtain ⟨s, hs, k', hk'⟩ := exists_mul_pow_eq_zero h36 hP (hF a (Finset.mem_insert_self _ _))
    refine ⟨x * s, fun h => (hP.1.mem_or_mem h).elim hx hs, k + k', fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [add_comm, pow_add, ← mul_assoc, mul_assoc x, hk', mul_zero, zero_mul]
    · rw [pow_add, ← mul_assoc, mul_mul_eq_zero h36 s (hk b hb), zero_mul]

/-- `w aᵏ = 0` and `w (1 - a)ˡ = 0` force `w = 0`. -/
theorem eq_zero_of_mul_pow_eq_zero {w a : A} {k l : ℕ} (h₁ : w * a ^ k = 0)
    (h₂ : w * (1 - a) ^ l = 0) : w = 0 := by
  open Polynomial in
  have hc : IsCoprime ((X : ℤ[X]) ^ k) ((1 - X) ^ l) :=
    IsCoprime.pow ⟨1, 1, by ring⟩
  obtain ⟨p, q, hpq⟩ := hc
  have h := congrArg (aeval a) (show X ^ k * p + (1 - X) ^ l * q = (1 : ℤ[X]) by
    rw [mul_comm, mul_comm ((1 - X) ^ l)]; exact hpq)
  simp only [map_add, map_mul, map_pow, map_sub, map_one, aeval_X] at h
  calc w = w * (a ^ k * aeval a p + (1 - a) ^ l * aeval a q) := by rw [h, mul_one]
    _ = w * a ^ k * aeval a p + w * (1 - a) ^ l * aeval a q := by
      simp only [mul_add, mul_assoc]
    _ = 0 := by rw [h₁, h₂]; simp

/-! ### Finitely many minimal cp ideals -/

/-- **Finitely many minimal cp ideals.** A symmetric left distributive ring with right ACCP has finitely many minimal cp
ideals. -/
theorem finite_isMinCP (h36 : P_36 A) (hd : P_104.left A) (h88 : P_88.right A) :
    {P : Set A | IsMinCP P}.Finite := by
  classical
  have h85 : P_85.left A := finiteUniformDimension_of_reversible_distributive_accp ⟨DartLean.T_178 h36, hd, h88⟩
  obtain ⟨s, hs, hcov⟩ := exists_uniform_finset hd h85
  by_contra hinf
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (s.card + 1)
  have hTmin : ∀ P ∈ T, IsMinCP P := fun P hP => hTsub hP
  -- separating elements for each pair
  have hsep : ∀ P ∈ T, ∀ P' ∈ T, P ≠ P' → ∃ a ∈ P, 1 - a ∈ P' := fun P hP P' hP' hne =>
    exists_one_sub_mem hd (hTmin P hP).1 (hTmin P' hP').1 ((hTmin P hP).not_subset (hTmin P' hP') hne)
      ((hTmin P' hP').not_subset (hTmin P hP) (Ne.symm hne))
  choose! c hc₁ hc₂ using hsep
  -- the killing elements
  have hx : ∀ P ∈ T, ∃ x ∉ P, ∃ k : ℕ, ∀ P' ∈ T, P' ≠ P →
      x * c P P' ^ k = 0 ∧ x * (1 - c P' P) ^ k = 0 := by
    intro P hP
    obtain ⟨x, hxP, k, hk⟩ := exists_kill h36 (hTmin P hP)
      ((T.erase P).image (c P) ∪ (T.erase P).image (fun P' => 1 - c P' P)) (by
        intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hne, hP'⟩ := Finset.mem_erase.mp hP'
          exact hc₁ P hP P' hP' (Ne.symm hne)
        · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hne, hP'⟩ := Finset.mem_erase.mp hP'
          exact hc₂ P' hP' P hP hne)
    refine ⟨x, hxP, k, fun P' hP' hne => ⟨hk _ ?_, hk _ ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hP'⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun P' => 1 - c P' P) (Finset.mem_erase.mpr ⟨hne, hP'⟩))
  choose! x hxP k hk using hx
  have hx0 : ∀ P ∈ T, (Ideal.span {x P} : Ideal A) ≠ ⊥ := fun P hP h => by
    rw [Ideal.span_singleton_eq_bot] at h
    exact hxP P hP (h ▸ (hTmin P hP).1.zero_mem)
  have hdisj : ∀ P ∈ T, ∀ P' ∈ T, P ≠ P' →
      (Ideal.span {x P} : Ideal A) ⊓ Ideal.span {x P'} = ⊥ := by
    intro P hP P' hP' hne
    refine eq_bot_iff.mpr fun w hw => ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw.1
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hw.2
    refine (Submodule.mem_bot A).mpr (eq_zero_of_mul_pow_eq_zero (a := c P P') (k := k P)
      (l := k P') ?_ ?_)
    · rw [mul_assoc, (hk P hP P' hP' (Ne.symm hne)).1, mul_zero]
    · rw [← hr', mul_assoc, (hk P' hP' P hP hne).2, mul_zero]
  have hU : ∀ P ∈ T, ∃ U ∈ s, (Ideal.span {x P} : Ideal A) ⊓ hat hd U ≠ ⊥ :=
    fun P hP => hcov _ (hx0 P hP)
  choose! g hgs hg using hU
  have hinj : Set.InjOn g T := by
    intro P hP P' hP' hgg
    by_contra hne
    apply inf_ne_bot_of_le_hat (hs _ (hgs P hP)) (hg P hP) (hgg ▸ hg P' hP')
    exact hdisj P hP P' hP' hne
  have := Finset.card_le_card_of_injOn g (fun P hP => hgs P hP) hinj
  omega

/-! ### Images and preimages of cp ideals -/

theorem isCP_preimage {B : Type*} [Ring B] (f : A →+* B) {P : Set B} (hP : IsCP P) :
    IsCP (f ⁻¹' P) where
  zero_mem := show f 0 ∈ P by rw [map_zero]; exact hP.zero_mem
  add_mem {x y} hx hy := show f (x + y) ∈ P by rw [map_add]; exact hP.add_mem hx hy
  mul_left r x hx := show f (r * x) ∈ P by rw [map_mul]; exact hP.mul_left _ hx
  mul_right {x} r hx := show f (x * r) ∈ P by rw [map_mul]; exact hP.mul_right _ hx
  one_not_mem h := hP.one_not_mem (by simpa using (h : f 1 ∈ P))
  mem_or_mem {x y} h := hP.mem_or_mem (show f x * f y ∈ P by rw [← map_mul]; exact h)

theorem mem_of_map_mem {B : Type*} [Ring B] (f : A →+* B) {Q : Set A} (hQ : IsCP Q)
    (hker : ∀ a, f a = 0 → a ∈ Q) {a : A} (ha : f a ∈ f '' Q) : a ∈ Q := by
  obtain ⟨q, hq, hfq⟩ := ha
  have : a - q ∈ Q := hker _ (by rw [map_sub, hfq, sub_self])
  simpa using hQ.add_mem this hq

theorem isCP_image {B : Type*} [Ring B] (f : A →+* B) (hf : Function.Surjective f) {Q : Set A}
    (hQ : IsCP Q) (hker : ∀ a, f a = 0 → a ∈ Q) : IsCP (f '' Q) where
  zero_mem := ⟨0, hQ.zero_mem, map_zero f⟩
  add_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, hQ.add_mem hx hy, map_add f x y⟩
  mul_left r := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hf r
    exact ⟨r * x, hQ.mul_left r hx, map_mul f r x⟩
  mul_right {y} r hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨r, rfl⟩ := hf r
    exact ⟨x * r, hQ.mul_right r hx, map_mul f x r⟩
  one_not_mem h := hQ.one_not_mem (mem_of_map_mem f hQ hker (by rwa [map_one]))
  mem_or_mem {x y} h := by
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rcases hQ.mem_or_mem (mem_of_map_mem f hQ hker (by rwa [map_mul])) with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨y, h, rfl⟩

theorem isCP_sum_mem {Q : Set A} (hQ : IsCP Q) {ι : Type*} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, f i ∈ Q) : ∑ i ∈ s, f i ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hQ.zero_mem
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hQ.add_mem (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### One factor -/

section Factor

variable {B : Type u} [Ring B]

/-- If every maximal left ideal lies in `Q`, an element outside `Q` has a left inverse. -/
theorem exists_mul_eq_one_of_notMem {Q : Set B}
    (hmax : ∀ M : Ideal B, M.IsMaximal → (M : Set B) ⊆ Q) {x : B} (hx : x ∉ Q) :
    ∃ y, y * x = 1 := by
  by_contra h
  push Not at h
  have hne : (Ideal.span {x} : Ideal B) ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : B) ∈ _)
    exact h y hy
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact hx (hmax M hM (hle (Ideal.subset_span rfl)))

/-- A cp ideal containing every maximal left ideal makes the ring local. -/
theorem isLocalRing_of_forall_subset {Q : Set B} (hQ : IsCP Q)
    (hmax : ∀ M : Ideal B, M.IsMaximal → (M : Set B) ⊆ Q) : IsLocalRing B := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => hQ.one_not_mem (h ▸ hQ.zero_mem)⟩⟩
  have key : ∀ a : B, ¬ IsUnit a → a ∈ Q := by
    intro a ha
    by_contra haQ
    obtain ⟨b, hb⟩ := exists_mul_eq_one_of_notMem hmax haQ
    have hbQ : b ∉ Q := fun h => hQ.one_not_mem (hb ▸ hQ.mul_right a h)
    obtain ⟨c, hc⟩ := exists_mul_eq_one_of_notMem hmax hbQ
    have hca : c = a := by
      calc c = c * (b * a) := by rw [hb, mul_one]
        _ = a := by rw [← mul_assoc, hc, one_mul]
    exact ha ⟨⟨a, b, hca ▸ hc, hb⟩, rfl⟩
  have key' : ∀ a : B, a ∈ Q → ¬ IsUnit a := by
    rintro a haQ ⟨u, rfl⟩
    exact hQ.one_not_mem (by simpa using hQ.mul_left (↑u⁻¹ : B) haQ)
  exact IsLocalRing.of_nonunits_add fun a b ha hb => key' _ (hQ.add_mem (key a ha) (key b hb))

/-- **Step (i).** In a left distributive ring, if the cp ideal `Q` lies in every maximal left
ideal, `z ∈ Q` and `t ∉ Q`, then `z ∈ B t`. -/
theorem exists_mul_eq_of_mem (hd : P_104.left B) {Q : Set B} (hQ : IsCP Q)
    (hQM : ∀ M : Ideal B, M.IsMaximal → Q ⊆ M) {z t : B} (hz : z ∈ Q) (ht : t ∉ Q) :
    ∃ r, r * t = z := by
  let L : Ideal B := Submodule.comap (LinearMap.mulRight B z) (Ideal.span {t})
  have hL : L = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal L hne
    obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd z t
    have hαL : α ∈ L := by
      change α * z ∈ Ideal.span {t}
      rw [h1]; exact Ideal.mul_mem_left _ c (Ideal.subset_span rfl)
    have h1α : 1 - α ∈ Q := by
      rcases hQ.mem_or_mem (h2 ▸ hQ.mul_left d hz : (1 - α) * t ∈ Q) with h | h
      · exact h
      · exact absurd h ht
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
      simpa using M.add_mem (hle hαL) (hQM M hM h1α)))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (show 1 * z ∈ Ideal.span {t} from (hL ▸ Submodule.mem_top : (1 : B) ∈ L))
  exact ⟨r, by rw [hr, one_mul]⟩

/-- **Steps (ii)–(iii), the chain.** With right ACCP, `z ∈ Q` and `t ∉ Q` give
`z = r tⁿ` with `r (1 - c t) = 0`. -/
theorem exists_chain (hd : P_104.left B) (h88 : P_88.right B) {Q : Set B} (hQ : IsCP Q)
    (hQM : ∀ M : Ideal B, M.IsMaximal → Q ⊆ M) {z t : B} (hz : z ∈ Q) (htQ : t ∉ Q) :
    ∃ (r c : B) (n : ℕ), r * (1 - c * t) = 0 ∧ r * t ^ n = z := by
  have hstep : ∀ y ∈ Q, ∃ r ∈ Q, r * t = y := fun y hy => by
    obtain ⟨r, hr⟩ := exists_mul_eq_of_mem hd hQ hQM hy htQ
    refine ⟨r, ?_, hr⟩
    rcases hQ.mem_or_mem (hr ▸ hy : r * t ∈ Q) with h | h
    · exact h
    · exact absurd h htQ
  choose! g hgQ hg using hstep
  let r : ℕ → B := fun n => g^[n] z
  have hrQ : ∀ n, r n ∈ Q := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih =>
      simp only [r, Function.iterate_succ_apply']
      exact hgQ _ ih
  have hr : ∀ n, r (n + 1) * t = r n := fun n => by
    simp only [r, Function.iterate_succ_apply']
    exact hg _ (hrQ n)
  have hz' : ∀ n, r n * t ^ n = z := fun n => by
    induction n with
    | zero => simp [r]
    | succ n ih => rw [pow_succ', ← mul_assoc, hr n, ih]
  obtain ⟨n, c, hc⟩ : ∃ n c, r (n + 1) = r n * c := by
    by_contra hcon
    push Not at hcon
    exact ReversibleDistributiveACCP.not_exists_strict_chain h88
      ⟨r, fun k => ⟨⟨t, (hr k).symm⟩, fun ⟨c, hc⟩ => hcon k c hc⟩⟩
  refine ⟨r n, c, n, ?_, hz' n⟩
  rw [mul_sub, mul_one, ← mul_assoc, ← hc, hr n, sub_self]

/-- An element lying in no maximal left ideal has a left inverse. -/
theorem exists_mul_eq_one_of_forall_notMem {x : B} (hx : ∀ M : Ideal B, M.IsMaximal → x ∉ M) :
    ∃ y, y * x = 1 := by
  by_contra h
  push Not at h
  have hne : (Ideal.span {x} : Ideal B) ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : B) ∈ _)
    exact h y hy
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact hx M hM (hle (Ideal.subset_span rfl))

/-- In a left distributive ring, if `t` lies in every maximal left ideal then `1 - c t` is a
unit, so `r (1 - c t) = 0` forces `r = 0`. -/
theorem eq_zero_of_mul_one_sub_eq_zero (hd : P_104.left B) {t : B}
    (ht : ∀ M : Ideal B, M.IsMaximal → t ∈ M) {r c : B} (h : r * (1 - c * t) = 0) : r = 0 := by
  have hx : ∀ M : Ideal B, M.IsMaximal → 1 - c * t ∉ M := fun M hM hmem =>
    hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
      simpa using M.add_mem hmem (M.mul_mem_left c (ht M hM))))
  obtain ⟨u, hu⟩ := exists_mul_eq_one_of_forall_notMem hx
  obtain ⟨w, hw⟩ := exists_mul_eq_one_of_forall_notMem (x := u) fun M hM hmem =>
    hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hu ▸ mul_mem_of_isMaximal hd hM hmem _))
  have hwx : w = 1 - c * t := by
    calc w = w * (u * (1 - c * t)) := by rw [hu, mul_one]
      _ = 1 - c * t := by rw [← mul_assoc, hw, one_mul]
  calc r = r * ((1 - c * t) * u) := by rw [← hwx, hw, mul_one]
    _ = 0 := by rw [← mul_assoc, h, zero_mul]

/-- **Steps (ii)–(iii).** If moreover `B` is reversible, or has finitely many maximal left
ideals, and no maximal left ideal lies in `Q`, then `Q = 0`. -/
theorem eq_zero_of_mem (hkey : P_35 B ∨ {M : Ideal B | M.IsMaximal}.Finite)
    (hd : P_104.left B) (h88 : P_88.right B) {Q : Set B}
    (hQ : IsCP Q) (hQM : ∀ M : Ideal B, M.IsMaximal → Q ⊆ M)
    (hnot : ∀ M : Ideal B, M.IsMaximal → ¬ (M : Set B) ⊆ Q) {z : B} (hz : z ∈ Q) : z = 0 := by
  classical
  rcases hkey with h35 | hfin
  swap
  · -- finitely many maximal left ideals: `t = ∏ t_M ∈ J(B) ∖ Q`
    have ht : ∀ M : Ideal B, M.IsMaximal → ∃ t ∈ M, t ∉ Q := fun M hM =>
      Set.not_subset.mp (hnot M hM)
    choose! tM htM htMQ using ht
    let t : B := (hfin.toFinset.toList.map tM).prod
    have htJ : ∀ M : Ideal B, M.IsMaximal → t ∈ M := fun M hM =>
      (isCP_of_isMaximal hd hM).prod_mem _ ⟨tM M, List.mem_map.mpr ⟨M, Finset.mem_toList.mpr
        ((Set.Finite.mem_toFinset _).mpr hM), rfl⟩, htM M hM⟩
    have htQ : t ∉ Q := hQ.prod_not_mem _ fun y hy => by
      obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hy
      exact htMQ M ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hM))
    obtain ⟨r, c, n, h0, hrz⟩ := exists_chain hd h88 hQ hQM hz htQ
    rw [← hrz, eq_zero_of_mul_one_sub_eq_zero hd htJ h0, zero_mul]
  -- reversible: for every maximal `M`, some `v ∉ M` kills `z`
  have hkill : ∀ M : Ideal B, M.IsMaximal → ∃ v ∉ M, v * z = 0 := by
    intro M hM
    obtain ⟨t, htM, htQ⟩ := Set.not_subset.mp (hnot M hM)
    obtain ⟨r, c, n, h0, hrz⟩ := exists_chain hd h88 hQ hQM hz htQ
    refine ⟨1 - c * t, fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr ?_), ?_⟩
    · simpa using M.add_mem h (M.mul_mem_left c htM)
    · calc (1 - c * t) * z = (1 - c * t) * r * t ^ n := by rw [mul_assoc, hrz]
        _ = 0 := by rw [h35 _ _ h0, zero_mul]
  let L : Ideal B := Submodule.comap (LinearMap.mulRight B z) ⊥
  have hL : L = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal L hne
    obtain ⟨v, hv, hvz⟩ := hkill M hM
    exact hv (hle (show v * z ∈ (⊥ : Ideal B) from (Submodule.mem_bot B).mpr hvz))
  have h1 : (1 : B) * z ∈ (⊥ : Ideal B) := (hL ▸ Submodule.mem_top : (1 : B) ∈ L)
  simpa using (Submodule.mem_bot B).mp h1

/-- A ring without zero divisors has ACC on left annihilators. -/
theorem P_89_left_of_noZeroDivisors (h : ∀ a b : B, a * b = 0 → a = 0 ∨ b = 0) :
    P_89.left B := by
  intro f hf _
  have hzero : ∀ n, (0 : B) ∈ f n := fun n => by
    obtain ⟨X, hX⟩ := hf n
    rw [hX]; intro x _; exact zero_mul x
  have hcase : ∀ n, f n = Set.univ ∨ f n ⊆ {0} := by
    intro n
    obtain ⟨X, hX⟩ := hf n
    by_cases hXz : ∀ x ∈ X, x = 0
    · left
      rw [hX, Set.eq_univ_iff_forall]
      intro a x hx
      rw [hXz x hx, mul_zero]
    · right
      push Not at hXz
      obtain ⟨x, hx, hx0⟩ := hXz
      rw [hX]
      intro a ha
      exact (h a x (ha x hx)).resolve_right hx0
  rcases hcase 0 with h0 | h0
  · exact ⟨0, h0 ▸ Set.subset_univ _⟩
  rcases hcase 1 with h1 | h1
  · exact ⟨1, h1 ▸ Set.subset_univ _⟩
  · refine ⟨0, fun a ha => ?_⟩
    rw [Set.mem_singleton_iff.mp (h1 ha)]
    exact hzero 0

/-- A left distributive ring without zero divisors is left Ore (Stephenson's criterion). -/
theorem P_94_left_of_noZeroDivisors (hd : P_104.left B)
    (h : ∀ a b : B, a * b = 0 → a = 0 ∨ b = 0) : P_94.left B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact SerialOre.P_94_left_of_forall_exists fun r s hs => ⟨s, hs, r, Subsingleton.elim _ _⟩
  have hreg : ∀ x : B, x ≠ 0 → x ∈ nonZeroDivisors B := fun x hx =>
    ⟨fun y hy => (h x y hy).resolve_left hx, fun y hy => (h y x hy).resolve_right hx⟩
  refine SerialOre.P_94_left_of_forall_exists fun r s hs => ?_
  obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd r s
  by_cases hα : α = 0
  · rw [hα, sub_zero, one_mul] at h2
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact nonZeroDivisors.ne_zero hs (by rw [h2, zero_mul])
    exact ⟨d, hreg d hd0, 1, by rw [one_mul, h2]⟩
  · exact ⟨α, hreg α hα, c, h1⟩

/-- A left distributive ring without zero divisors is left coherent (`(I : a)` is f.g. by T_101123's
colon lemma, every left annihilator being `0` or `B`). -/
theorem P_87_left_of_noZeroDivisors (hd : P_104.left B)
    (h : ∀ a b : B, a * b = 0 → a = 0 ∨ b = 0) : P_87.left B := by
  classical
  have hann : ∀ a : B, (LinearMap.ker (LinearMap.mulRight B a)).FG := fun a => by
    by_cases ha : a = 0
    · subst ha
      have : LinearMap.ker (LinearMap.mulRight B (0 : B)) = Submodule.span B {1} := by
        ext x; simp
      rw [this]; exact Submodule.fg_span_singleton 1
    · have : LinearMap.ker (LinearMap.mulRight B a) = ⊥ := by
        ext x
        simp only [LinearMap.mem_ker, LinearMap.mulRight_apply, Submodule.mem_bot]
        exact ⟨fun hx => (h x a hx).resolve_right ha, fun hx => by rw [hx, zero_mul]⟩
      rw [this]; exact Submodule.fg_bot
  exact NCColonCoherence.coherent_of_fg_lcolon fun I hI a =>
    DistributiveRickartCoherent.fg_lcolon hd hann hI a

/-- **One factor.** A reversible (or semilocal-type: finitely many maximal left ideals) left
distributive ring with right ACCP having a cp ideal `Q`
contained in every cp ideal has ACC on left annihilators, is left Ore and is left coherent: it is
either local (then a left chain ring, hence a left PIR by the chain ACCP criterion) or a domain. -/
theorem P_89_P_94_P_87_left_of_isCP_le (hkey : P_35 B ∨ {M : Ideal B | M.IsMaximal}.Finite)
    (hd : P_104.left B)
    (h88 : P_88.right B) {Q : Set B} (hQ : IsCP Q) (hle : ∀ P : Set B, IsCP P → Q ⊆ P) :
    P_89.left B ∧ P_94.left B ∧ P_87.left B := by
  have hQM : ∀ M : Ideal B, M.IsMaximal → Q ⊆ M := fun M hM => hle _ (isCP_of_isMaximal hd hM)
  by_cases hloc : ∀ M : Ideal B, M.IsMaximal → (M : Set B) ⊆ Q
  · have := isLocalRing_of_forall_subset hQ hloc
    have h76 := DistributiveCrossNoeth.P_76_left_of_local hd
    have h66 : P_66.left B := ChainACCP.P_66_left h76 h88
    have : IsPrincipalIdealRing B := h66
    exact ⟨DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance,
      P_94_left_of_P_76_left h76, NCColonCoherence.coherent_of_fg_lcolon fun I _ a =>
        IsNoetherian.noetherian _⟩
  · push Not at hloc
    obtain ⟨M₀, hM₀, hM₀Q⟩ := hloc
    have hnot : ∀ M : Ideal B, M.IsMaximal → ¬ (M : Set B) ⊆ Q := by
      intro M hM hMQ
      have hMM₀ : M ≤ M₀ := fun x hx => hQM M₀ hM₀ (hMQ hx)
      have heq := hM.eq_of_le hM₀.ne_top hMM₀
      apply hM₀Q
      rw [← heq]; exact hMQ
    have hQ0 : ∀ z ∈ Q, z = 0 := fun z hz => eq_zero_of_mem hkey hd h88 hQ hQM hnot hz
    have hdom : ∀ a b : B, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab =>
      (hQ.mem_or_mem (hab ▸ hQ.zero_mem)).imp (hQ0 a) (hQ0 b)
    exact ⟨P_89_left_of_noZeroDivisors hdom, P_94_left_of_noZeroDivisors hd hdom,
      P_87_left_of_noZeroDivisors hd hdom⟩

end Factor

/-! ### The decomposition -/

theorem one_sub_mul_mem {Q : Set A} (hQ : IsCP Q) {a b : A} (ha : 1 - a ∈ Q)
    (hb : 1 - b ∈ Q) : 1 - a * b ∈ Q := by
  have : 1 - a * b = (1 - a) + a * (1 - b) := by noncomm_ring
  rw [this]; exact hQ.add_mem ha (hQ.mul_left a hb)

theorem one_sub_pow_mem {Q : Set A} (hQ : IsCP Q) {a : A} (ha : 1 - a ∈ Q) :
    ∀ n : ℕ, 1 - a ^ n ∈ Q
  | 0 => by simpa using hQ.zero_mem
  | n + 1 => by rw [pow_succ]; exact one_sub_mul_mem hQ (one_sub_pow_mem hQ ha n) ha

theorem one_sub_list_prod_mem {Q : Set A} (hQ : IsCP Q) :
    ∀ l : List A, (∀ a ∈ l, 1 - a ∈ Q) → 1 - l.prod ∈ Q
  | [], _ => by simpa using hQ.zero_mem
  | a :: l, h => by
    rw [List.prod_cons]
    exact one_sub_mul_mem hQ (h a List.mem_cons_self)
      (one_sub_list_prod_mem hQ l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Decomposition.** The minimal cp ideals `Q i` (finitely many) carry complete orthogonal
central idempotents `e i` with `1 - e i ∈ Q i` and `e i ∈ Q j` for `j ≠ i`. -/
theorem exists_decomposition (hd : P_104.left A) (hfin : {P : Set A | IsMinCP P}.Finite)
    (hnil' : ∀ z : A, (∀ P : Set A, IsMinCP P → z ∈ P) → IsNilpotent z) :
    ∃ (m : ℕ) (Q : Fin m → Set A) (e : Fin m → A), (∀ i, IsMinCP (Q i)) ∧
      (∀ P, IsMinCP P → ∃ i, Q i = P) ∧ CompleteOrthogonalIdempotents e ∧
      (∀ i, IsMulCentral (e i)) ∧ (∀ i, 1 - e i ∈ Q i) ∧ (∀ i j, i ≠ j → e i ∈ Q j) := by
  classical
  set F := hfin.toFinset
  let Q : Fin F.card → Set A := fun i => (F.equivFin.symm i).val
  have hQmin : ∀ i, IsMinCP (Q i) := fun i =>
    (Set.Finite.mem_toFinset _).mp (F.equivFin.symm i).property
  have hQall : ∀ P, IsMinCP P → ∃ i, Q i = P := fun P hP =>
    ⟨F.equivFin ⟨P, (Set.Finite.mem_toFinset _).mpr hP⟩, by simp [Q]⟩
  have hQinj : ∀ i j, Q i = Q j → i = j := fun i j h =>
    F.equivFin.symm.injective (Subtype.ext h)
  have hnil : ∀ z, (∀ i, z ∈ Q i) → IsNilpotent z := fun z hz =>
    hnil' z fun P hP => by
      obtain ⟨i, rfl⟩ := hQall P hP
      exact hz i
  have hcom : ∀ i j, i ≠ j → ∃ a ∈ Q j, 1 - a ∈ Q i := fun i j hij =>
    exists_one_sub_mem hd (hQmin j).1 (hQmin i).1
      ((hQmin j).not_subset (hQmin i) fun h => hij (hQinj _ _ h).symm)
      ((hQmin i).not_subset (hQmin j) fun h => hij (hQinj _ _ h))
  choose! a ha₁ ha₂ using hcom
  let x : Fin F.card → A := fun i => (((List.finRange F.card).filter (· ≠ i)).map (a i)).prod
  have hx₁ : ∀ i j, i ≠ j → x i ∈ Q j := fun i j hij =>
    (hQmin j).1.prod_mem _ ⟨a i j, List.mem_map.mpr ⟨j, List.mem_filter.mpr
      ⟨List.mem_finRange j, by simpa using Ne.symm hij⟩, rfl⟩, ha₁ i j hij⟩
  have hx₂ : ∀ i, 1 - x i ∈ Q i := fun i => one_sub_list_prod_mem (hQmin i).1 _ fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hji : j ≠ i := by simpa using (List.mem_filter.mp hj).2
    exact ha₂ i j hji.symm
  have hlift : ∀ i, ∃ f : A, IsIdempotentElem f ∧ 1 - f ∈ Q i ∧ ∀ j, i ≠ j → f ∈ Q j := by
    intro i
    have hxx : x i - x i ^ 2 = x i * (1 - x i) := by noncomm_ring
    obtain ⟨n, hn⟩ := hnil (x i - x i ^ 2) fun l => by
      rw [hxx]
      by_cases hil : i = l
      · subst hil
        exact (hQmin i).1.mul_left _ (hx₂ i)
      · exact (hQmin l).1.mul_right _ (hx₁ i l hil)
    have hn' : (x i - x i ^ 2) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
    refine ⟨1 - (1 - x i ^ (n + 1)) ^ (n + 1),
      isIdempotentElem_one_sub_one_sub_pow_pow _ _ hn', ?_, ?_⟩
    · rw [sub_sub_cancel, pow_succ]
      exact (hQmin i).1.mul_left _ (one_sub_pow_mem (hQmin i).1 (hx₂ i) (n + 1))
    · intro j hij
      refine one_sub_pow_mem (hQmin j).1 ?_ (n + 1)
      rw [sub_sub_cancel, pow_succ]
      exact (hQmin j).1.mul_left _ (hx₁ i j hij)
  choose e he hQe hQe' using hlift
  have hcen : ∀ i, IsMulCentral (e i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z =>
      (isCentral_of_isIdempotentElem_of_distrib hd (he i) z).symm
  have hortho : OrthogonalIdempotents e := ⟨he, fun i j hij => by
    refine IsIdempotentElem.eq_zero_of_isNilpotent
      ((he i).mul_of_commute (isCentral_of_isIdempotentElem_of_distrib hd (he i) (e j))
        (he j)) (hnil _ fun l => ?_)
    by_cases hil : i = l
    · subst hil
      exact (hQmin i).1.mul_left _ (hQe' j i (Ne.symm hij))
    · exact (hQmin l).1.mul_right _ (hQe' i l hil)⟩
  refine ⟨F.card, Q, e, hQmin, hQall, ⟨hortho, ?_⟩, hcen, hQe, hQe'⟩
  have hidem : IsIdempotentElem (1 - ∑ i, e i) :=
    (hortho.isIdempotentElem_sum (s := Finset.univ)).one_sub
  have h0 := IsIdempotentElem.eq_zero_of_isNilpotent hidem (hnil _ fun l => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have : 1 - (e l + ∑ i ∈ Finset.univ.erase l, e i) =
        (1 - e l) - ∑ i ∈ Finset.univ.erase l, e i := by abel
    rw [this]
    exact (hQmin l).1.sub_mem (hQe l) (isCP_sum_mem (hQmin l).1 _ _ fun i hi =>
      hQe' i l (Finset.ne_of_mem_erase hi)))
  exact (sub_eq_zero.mp h0).symm

/-- **Assembly.** A left distributive ring with right ACCP, finitely many minimal cp ideals with
nil intersection, which is reversible (e.g. symmetric) or has finitely many maximal left ideals,
has ACC on left annihilators, is left Ore and is left coherent. -/
theorem P_89_P_94_P_87_left_of_finite (hd : P_104.left A) (h88 : P_88.right A)
    (hfin : {P : Set A | IsMinCP P}.Finite)
    (hnil : ∀ z : A, (∀ P : Set A, IsMinCP P → z ∈ P) → IsNilpotent z)
    (hkey : P_35 A ∨ {M : Ideal A | M.IsMaximal}.Finite) :
    P_89.left A ∧ P_94.left A ∧ P_87.left A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨fun f hf _ => ⟨0, fun y _ => ?_⟩,
      SerialOre.P_94_left_of_forall_exists fun r s hs => ⟨s, hs, r, Subsingleton.elim _ _⟩,
      NCColonCoherence.coherent_of_fg_lcolon fun I _ a => IsNoetherian.noetherian _⟩
    obtain ⟨X, hX⟩ := hf 0
    rw [hX]; intro x _; exact Subsingleton.elim _ _
  obtain ⟨m, Q, e, hQmin, hQall, hco, hcen, hQe, hQe'⟩ := exists_decomposition hd hfin hnil
  have hne : Nonempty (Fin m) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal A
    obtain ⟨P, hP, -⟩ := exists_isMinCP_subset (isCP_of_isMaximal hd hM)
    obtain ⟨i, -⟩ := hQall P hP
    exact ⟨i⟩
  suffices hfac : ∀ i, P_89.left (hco.idem i).Corner ∧ P_94.left (hco.idem i).Corner ∧
      P_87.left (hco.idem i).Corner from
    ⟨PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_89 (fun i => (hco.idem i).Corner)
      (hco.ringEquivOfIsMulCentral hcen) fun i => (hfac i).1,
    PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_94 (fun i => (hco.idem i).Corner)
      (hco.ringEquivOfIsMulCentral hcen) fun i => (hfac i).2.1,
    PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_87 (fun i => (hco.idem i).Corner)
      (hco.ringEquivOfIsMulCentral hcen) fun i => (hfac i).2.2⟩
  intro i
  let π : A →+* (hco.idem i).Corner :=
    (Pi.evalRingHom (fun j => (hco.idem j).Corner) i).comp
      (hco.ringEquivOfIsMulCentral hcen).toRingHom
  have hπ : ∀ a, (π a).val = e i * a * e i := fun a => rfl
  have hπsurj : Function.Surjective π := fun c => ⟨c.val, Subtype.ext (by
    rw [hπ]
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (hco.idem i)).mp c.property
    rw [h1, h2])⟩
  have hπe : π (e i) = 1 := Subtype.ext (by rw [hπ, (hco.idem i).eq, (hco.idem i).eq]; rfl)
  have hker : ∀ a, π a = 0 → a ∈ Q i := by
    intro a ha
    have h1 : e i * a * e i = 0 := by rw [← hπ, ha]; rfl
    have h2 : e i * a = 0 := by
      rw [← h1, mul_assoc, ← (hcen i).comm a, ← mul_assoc, (hco.idem i).eq]
    have : a = (1 - e i) * a + e i * a := by noncomm_ring
    rw [this, h2, add_zero]
    exact (hQmin i).1.mul_right _ (hQe i)
  have hkey' : P_35 (hco.idem i).Corner ∨ {M : Ideal (hco.idem i).Corner | M.IsMaximal}.Finite := by
    rcases hkey with h35 | hmax
    · exact Or.inl (MP_7_P_35 (hco.idem i) h35)
    · refine Or.inr ((hmax.preimage (Ideal.comap_injective_of_surjective π hπsurj).injOn).subset
        fun M hM => ?_)
      have : M.IsMaximal := hM
      exact Ideal.comap_isMaximal_of_surjective π hπsurj
  refine P_89_P_94_P_87_left_of_isCP_le hkey' (MP_7_P_104 (hco.idem i) hd) (ACCPCorner.P_88_right_corner (hco.idem i) h88)
    (isCP_image π hπsurj (hQmin i).1 hker) fun P hP => ?_
  obtain ⟨P₀, hP₀, hP₀sub⟩ := exists_isMinCP_subset (isCP_preimage π hP)
  obtain ⟨j, rfl⟩ := hQall P₀ hP₀
  by_cases hij : i = j
  · subst hij
    rintro _ ⟨q, hq, rfl⟩
    exact hP₀sub hq
  · exact absurd (hπe ▸ hP₀sub (hQe' i j hij)) hP.one_not_mem

/-- **T_101127 (left-handed).** A symmetric left distributive ring with ACC on principal right
ideals has ACC on left annihilators, is left Ore and is left coherent. -/
theorem P_89_P_94_P_87_left (h36 : P_36 A) (hd : P_104.left A) (h88 : P_88.right A) :
    P_89.left A ∧ P_94.left A ∧ P_87.left A :=
  P_89_P_94_P_87_left_of_finite hd h88 (finite_isMinCP h36 hd h88)
    (fun _ hz => isNilpotent_of_forall_isMinCP h36 hz) (Or.inl (DartLean.T_178 h36))

/-! ### The semilocal 2-primal case -/

/-- A completely prime set as a left ideal. -/
def cpIdeal {P : Set A} (hP : IsCP P) : Ideal A where
  carrier := P
  add_mem' := hP.add_mem
  zero_mem' := hP.zero_mem
  smul_mem' c _ hx := hP.mul_left c hx

/-- If there are finitely many maximal left ideals, there are finitely many minimal cp ideals
(each maximal left ideal contains at most one: distinct ones are comaximal). -/
theorem finite_isMinCP_of_finite_isMaximal (hd : P_104.left A)
    (hmax : {M : Ideal A | M.IsMaximal}.Finite) : {P : Set A | IsMinCP P}.Finite := by
  classical
  have hex : ∀ P : Set A, IsMinCP P → ∃ M : Ideal A, M.IsMaximal ∧ P ⊆ M := fun P hP => by
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (cpIdeal hP.1) fun h =>
      hP.1.one_not_mem (show (1 : A) ∈ cpIdeal hP.1 from h ▸ Submodule.mem_top)
    exact ⟨M, hM, hle⟩
  choose! f hfM hfP using hex
  refine Set.Finite.of_finite_image (f := f) (hmax.subset ?_) fun P hP P' hP' hPP' => ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact hfM P hP
  · by_contra hne
    obtain ⟨a, ha, ha'⟩ := exists_one_sub_mem hd hP.1 hP'.1 (hP.not_subset hP' hne)
      (hP'.not_subset hP (Ne.symm hne))
    have hM := hfM P hP
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      rw [← add_sub_cancel a (1 : A)]
      exact (f P).add_mem (hfP P hP ha) (hPP' ▸ hfP P' hP' ha')))

/-- A semilocal left distributive ring has finitely many maximal left ideals. -/
theorem finite_isMaximal_of_P_24 (hd : P_104.left A) (h24 : P_24 A) :
    {M : Ideal A | M.IsMaximal}.Finite := by
  classical
  by_contra hinf
  set emb := Set.Infinite.natEmbedding _ hinf
  let Mk : ℕ → Ideal A := fun n => (emb n).val
  have hMk : ∀ n, (Mk n).IsMaximal := fun n => (emb n).property
  have hMinj : ∀ i j, Mk i = Mk j → i = j := fun i j h => emb.injective (Subtype.ext h)
  have hnle : ∀ i j, i ≠ j → ∃ m ∈ Mk i, m ∉ Mk j := fun i j hij => by
    by_contra hcon
    push Not at hcon
    exact hij (hMinj i j ((hMk i).eq_of_le (hMk j).ne_top hcon))
  set J := Ring.jacobson A
  have hJ : ∀ n, J ≤ Mk n := fun n => by
    have := hMk n
    exact Ring.jacobson_le_of_isMaximal (Mk n)
  let I : ℕ → Ideal A := fun k => ⨅ i ∈ Finset.range k, Mk i
  have hJI : ∀ k, J ≤ I k := fun k => le_iInf₂ fun i _ => hJ i
  have hlt : ∀ k, I (k + 1) < I k := fun k => by
    refine lt_of_le_of_ne (le_iInf₂ fun i hi => iInf₂_le i
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))) fun heq => ?_
    choose! m hm hmk using fun i (hi : i ∈ Finset.range k) =>
      hnle i k (Finset.mem_range.mp hi).ne
    let t : A := ((List.range k).map m).prod
    have htI : t ∈ I k := Submodule.mem_iInf _ |>.mpr fun i => Submodule.mem_iInf _ |>.mpr
      fun hi => (isCP_of_isMaximal hd (hMk i)).prod_mem _
        ⟨m i, List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩, hm i hi⟩
    have htk : t ∉ Mk k := (isCP_of_isMaximal hd (hMk k)).prod_not_mem _ fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact hmk i (Finset.mem_range.mpr (List.mem_range.mp hi))
    rw [← heq] at htI
    exact htk ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp htI k)
      (Finset.mem_range.mpr k.lt_succ_self))
  have : IsArtinianRing (A ⧸ J) := h24
  let π := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hcm : ∀ k, Ideal.comap π (Ideal.map π (I k)) = I k := fun k => by
    refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hx
    have : x - y ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hxy, sub_self]
    simpa using (I k).add_mem (hJI k this) hy
  obtain ⟨k, hk⟩ := (wellFounded_lt (α := Ideal (A ⧸ J))).not_rel_apply_succ
    fun k => (I k).map π
  apply hk
  refine lt_of_le_of_ne (Ideal.map_mono (hlt k).le) fun heq => (hlt k).ne ?_
  rw [← hcm (k + 1), heq, hcm k]

/-- In a 2-primal ring, an element of every minimal cp ideal is nilpotent. -/
theorem isNilpotent_of_P_34 (h34 : P_34 A) {z : A} (hz : ∀ P : Set A, IsMinCP P → z ∈ P) :
    IsNilpotent z := by
  refine isNilpotent_of_mem_minimalPrimes fun Q hQ => ?_
  have hp : Q.asIdeal.IsPrime := h34 Q hQ
  have hcp : IsCP (Q : Set A) :=
    { zero_mem := Q.zero_mem
      add_mem := fun hx hy => Q.add_mem hx hy
      mul_left := fun r _ hx => Q.mul_mem_left r _ hx
      mul_right := fun r hx => Q.mul_mem_right _ r hx
      one_not_mem := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr
        (TwoSidedIdeal.mem_asIdeal.mpr h))
      mem_or_mem := fun {x y} h => by
        have := hp.mem_or_mem (TwoSidedIdeal.mem_asIdeal.mpr h)
        simpa only [TwoSidedIdeal.mem_asIdeal, SetLike.mem_coe] using this }
  obtain ⟨P, hP, hPQ⟩ := exists_isMinCP_subset hcp
  exact hPQ (hz P hP)

/-- A semilocal 2-primal left distributive ring with ACC
on principal right ideals has ACC on left annihilators, is left Ore and is left coherent. -/
theorem P_89_P_94_P_87_left_of_P_24 (h24 : P_24 A) (h34 : P_34 A) (hd : P_104.left A)
    (h88 : P_88.right A) : P_89.left A ∧ P_94.left A ∧ P_87.left A := by
  have hmax := finite_isMaximal_of_P_24 hd h24
  exact P_89_P_94_P_87_left_of_finite hd h88 (finite_isMinCP_of_finite_isMaximal hd hmax)
    (fun _ hz => isNilpotent_of_P_34 h34 hz) (Or.inr hmax)

end SymDistACCP

end DartLean
