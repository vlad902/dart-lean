module

public import DartLean.Slop.Distributive.DistributivePrimeSquareZero
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.RingProperties.P_11.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime distributive rings: square-zero elements are singular

**Main result** (`eq_zero_of_mul_self_eq_zero_of_semiprime`, left-handed): let `R` be a semiprime
ring whose left ideals form a distributive lattice, `c² = 0`, and `b ≠ 0` with `bR ∩ r(c) = 0`
(i.e. `c b y = 0 ⟹ b y = 0`).  Then `c = 0`.  The right-handed form is
`eq_zero_of_mul_self_eq_zero_of_semiprime_right`.

This reduces to the prime case (`DistributivePrimeSquareZero.eq_zero_of_mul_self_eq_zero`) by
an elementary *generic prime ideal* in place of Beidar–Martindale–Mikhalev's Pierce stalks of the
orthogonal completion:

1. *Countable reduction* (`exists_countable_subring`).  Close `{b, c}` under the ring operations,
   Stephenson witnesses and semiprimeness witnesses (`x ≠ 0 ⟹ x a x ≠ 0`).  The result `R₀` is a
   countable subring which is again semiprime and left distributive (Stephenson's criterion implies
   distributivity, `P_104_left_of_stephenson`); `c b y = 0 ⟹ b y = 0` is inherited.
2. *Generic prime* (`exists_prime_avoiding`).  In a countable semiprime ring `B`, enumerate all
   pairs `(x, y)` and refine a nonzero element `v₀` step by step, `vₙ₊₁ = α vₙ β ≠ 0`, so that
   `x B vₙ₊₁ B = 0`, or `y B vₙ₊₁ B = 0`, or `vₙ₊₁ ∈ B (x a y) B` for some `a` (`refine_step`;
   semiprimeness supplies the third case).  Then `P = {x | ∃ n, x B vₙ B = 0}` is a prime ideal not
   containing `v₀`: if `x B y ⊆ P` and `x, y ∉ P`, the third case at the step for `(x, y)` gives
   `vₖ B vₖ = 0` for large `k`.
3. *Transfer.*  `P` is a union of left annihilators of ideals, so `c b y ∈ P ⟹ b y ∈ P`.  With
   `v₀ = c b`, the prime factor ring `R₀ / P` is left distributive, `b̄ ≠ 0`, `c̄² = 0` and
   `c̄ b̄ ȳ = 0 ⟹ b̄ ȳ = 0`; the prime case gives `c̄ = 0`, i.e. `c b ∈ P`, a contradiction.
-/

namespace DistributiveSemiprimeSquareZero

open DistributiveHelpers

variable {R : Type u} [Ring R]

/-! ### Stephenson's criterion implies distributivity -/

/-- **Converse of Stephenson's criterion**: if for all `x y` there is `α` with `α x ∈ R y` and
`(1 - α) y ∈ R x`, the left ideals form a distributive lattice. -/
theorem P_104_left_of_stephenson
    (h : ∀ x y : R, ∃ α c d : R, α * x = c * y ∧ (1 - α) * y = d * x) : P_104.left R := by
  intro I J K
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro z ⟨hzI, hzJK⟩
  obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hzJK
  obtain ⟨α, c, d, h1, h2⟩ := h j k
  have e : j + k = (1 - α) * (j + k) + α * (j + k) := by noncomm_ring
  rw [e]
  refine Submodule.add_mem_sup ⟨I.smul_mem (1 - α) hzI, ?_⟩ ⟨I.smul_mem α hzI, ?_⟩
  · rw [mul_add, h2]
    exact J.add_mem (J.smul_mem (1 - α) hj) (J.smul_mem d hj)
  · rw [mul_add, h1]
    exact K.add_mem (K.smul_mem c hk) (K.smul_mem α hk)

/-! ### Countable reduction -/

section Closure

variable (st : R → R → R × R × R) (sp : R → R)

/-- The witnesses added for a pair `(x, y)`. -/
def witnesses (x y : R) : Set R :=
  {x + y, x * y, -x, 0, 1, (st x y).1, (st x y).2.1, (st x y).2.2, sp x}

/-- One closure step. -/
def step (X : Set R) : Set R := X ∪ ⋃ x ∈ X, ⋃ y ∈ X, witnesses st sp x y

/-- The iterated closure steps. -/
def closureSeq (X₀ : Set R) : ℕ → Set R
  | 0 => X₀
  | n + 1 => step st sp (closureSeq X₀ n)

theorem closureSeq_mono (X₀ : Set R) : Monotone (closureSeq st sp X₀) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem witnesses_subset {X₀ : Set R} {n : ℕ} {x y : R} (hx : x ∈ closureSeq st sp X₀ n)
    (hy : y ∈ closureSeq st sp X₀ n) : witnesses st sp x y ⊆ closureSeq st sp X₀ (n + 1) :=
  fun _ hz => Or.inr (Set.mem_biUnion hx (Set.mem_biUnion hy hz))

theorem closureSeq_countable {X₀ : Set R} (h : X₀.Countable) (n : ℕ) :
    (closureSeq st sp X₀ n).Countable := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ih.union (ih.biUnion fun x _ => ih.biUnion fun y _ => ?_)
    exact Set.Finite.countable (by simp [witnesses])

/-- The union of the closure steps is a subring (given one element to start from). -/
def closureSubring (X₀ : Set R) {a : R} (ha : a ∈ X₀) : Subring R where
  carrier := ⋃ n, closureSeq st sp X₀ n
  mul_mem' {x y} hx hy := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max n m + 1, witnesses_subset st sp
      (closureSeq_mono st sp X₀ (le_max_left n m) hn)
      (closureSeq_mono st sp X₀ (le_max_right n m) hm) (by simp [witnesses])⟩
  one_mem' := Set.mem_iUnion.mpr ⟨1, witnesses_subset st sp (n := 0) ha ha (by simp [witnesses])⟩
  add_mem' {x y} hx hy := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max n m + 1, witnesses_subset st sp
      (closureSeq_mono st sp X₀ (le_max_left n m) hn)
      (closureSeq_mono st sp X₀ (le_max_right n m) hm) (by simp [witnesses])⟩
  zero_mem' := Set.mem_iUnion.mpr ⟨1, witnesses_subset st sp (n := 0) ha ha (by simp [witnesses])⟩
  neg_mem' {x} hx := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, witnesses_subset st sp hn hn (by simp [witnesses])⟩

theorem mem_closureSubring_of_mem {X₀ : Set R} {a : R} (ha : a ∈ X₀) {x y : R}
    (hx : x ∈ closureSubring st sp X₀ ha) (hy : y ∈ closureSubring st sp X₀ ha) :
    witnesses st sp x y ⊆ closureSubring st sp X₀ ha := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
  exact fun z hz => Set.mem_iUnion.mpr ⟨max n m + 1, witnesses_subset st sp
    (closureSeq_mono st sp X₀ (le_max_left n m) hn)
    (closureSeq_mono st sp X₀ (le_max_right n m) hm) hz⟩

end Closure

/-- **Countable reduction.**  A countable set in a semiprime left distributive ring lies in a
countable semiprime left distributive subring. -/
theorem exists_countable_subring (hd : P_104.left R) (hs : P_11 R) {X₀ : Set R}
    (hX₀ : X₀.Countable) {a : R} (ha : a ∈ X₀) :
    ∃ R₀ : Subring R, (R₀ : Set R).Countable ∧ X₀ ⊆ R₀ ∧ P_104.left R₀ ∧ P_11 R₀ := by
  classical
  let st : R → R → R × R × R := fun x y =>
    ((exists_stephenson hd x y).choose, (exists_stephenson hd x y).choose_spec.choose,
      (exists_stephenson hd x y).choose_spec.choose_spec.choose)
  have hst : ∀ x y : R, (st x y).1 * x = (st x y).2.1 * y ∧
      (1 - (st x y).1) * y = (st x y).2.2 * x := fun x y =>
    (exists_stephenson hd x y).choose_spec.choose_spec.choose_spec
  let sp : R → R := fun x => if h : ∃ a : R, x * a * x ≠ 0 then h.choose else 0
  have hsp : ∀ x : R, x ≠ 0 → x * sp x * x ≠ 0 := by
    intro x hx
    have h : ∃ a : R, x * a * x ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (hs x h)
    simp only [sp, h, ↓reduceDIte]
    exact h.choose_spec
  let R₀ := closureSubring st sp X₀ ha
  have hmem : ∀ {x y : R}, x ∈ R₀ → y ∈ R₀ → witnesses st sp x y ⊆ R₀ := fun hx hy =>
    mem_closureSubring_of_mem st sp ha hx hy
  refine ⟨R₀, Set.countable_iUnion (closureSeq_countable st sp hX₀),
    fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩, ?_, ?_⟩
  · apply P_104_left_of_stephenson
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨⟨(st x y).1, hmem hx hy (by simp [witnesses])⟩,
      ⟨(st x y).2.1, hmem hx hy (by simp [witnesses])⟩,
      ⟨(st x y).2.2, hmem hx hy (by simp [witnesses])⟩, ?_, ?_⟩
    · exact Subtype.ext (hst x y).1
    · exact Subtype.ext (hst x y).2
  · rintro ⟨x, hx⟩ h
    by_contra hx0
    have hx0' : x ≠ 0 := fun h' => hx0 (Subtype.ext h')
    apply hsp x hx0'
    have := congrArg Subtype.val (h ⟨sp x, hmem hx hx (by simp [witnesses])⟩)
    simpa using this

/-! ### A generic prime ideal in a countable semiprime ring -/

section Generic

variable {B : Type u} [Ring B]

/-- **Refinement step.**  For `v ≠ 0` and a pair `(x, y)` there is `v' = α v β ≠ 0` with
`x B v' B = 0`, or `y B v' B = 0`, or `v' ∈ B (x a y) B` for some `a`. -/
theorem refine_step (hs : P_11 B) {v : B} (hv : v ≠ 0) (x y : B) :
    ∃ α β : B, α * v * β ≠ 0 ∧ ((∀ p q : B, x * (p * (α * v * β) * q) = 0) ∨
      (∀ p q : B, y * (p * (α * v * β) * q) = 0) ∨
      ∃ a r s : B, α * v * β = r * (x * a * y) * s) := by
  by_cases h1 : ∀ p q : B, x * (p * v * q) = 0
  · exact ⟨1, 1, by simpa using hv, Or.inl (by simpa using h1)⟩
  push Not at h1
  obtain ⟨p, q, hu⟩ := h1
  by_cases h2 : ∀ r s : B, y * (r * (x * (p * v * q)) * s) = 0
  · have e : x * p * v * q = x * (p * v * q) := by noncomm_ring
    refine ⟨x * p, q, by rw [e]; exact hu, Or.inr (Or.inl fun r s => ?_)⟩
    rw [e]; exact h2 r s
  push Not at h2
  obtain ⟨r, s, hw⟩ := h2
  set w := y * (r * (x * (p * v * q)) * s) with hw_def
  obtain ⟨a', ha'⟩ : ∃ a' : B, w * a' * w ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (hs w h)
  refine ⟨y * r * x * p, q * s * a' * w, ?_, Or.inr (Or.inr ⟨p * v * q * s * a', y * r,
    r * x * p * v * q * s, ?_⟩)⟩
  · have : y * r * x * p * v * (q * s * a' * w) = w * a' * w := by rw [hw_def]; noncomm_ring
    rwa [this]
  · rw [hw_def]; noncomm_ring

variable (hs : P_11 B) (f : ℕ → B × B)

/-- The generic sequence `vₙ`, refined along the enumeration `f` of pairs. -/
noncomputable def gseq (v₀ : {v : B // v ≠ 0}) : ℕ → {v : B // v ≠ 0}
  | 0 => v₀
  | n + 1 =>
    let h := refine_step hs (gseq v₀ n).property (f n).1 (f n).2
    ⟨h.choose * (gseq v₀ n).val * h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

theorem gseq_succ (v₀ : {v : B // v ≠ 0}) (n : ℕ) :
    ∃ α β : B, ((gseq hs f v₀ (n + 1)).val = α * (gseq hs f v₀ n).val * β) ∧
      ((∀ p q : B, (f n).1 * (p * (gseq hs f v₀ (n + 1)).val * q) = 0) ∨
      (∀ p q : B, (f n).2 * (p * (gseq hs f v₀ (n + 1)).val * q) = 0) ∨
      ∃ a r s : B, (gseq hs f v₀ (n + 1)).val = r * ((f n).1 * a * (f n).2) * s) :=
  let h := refine_step hs (gseq hs f v₀ n).property (f n).1 (f n).2
  ⟨h.choose, h.choose_spec.choose, rfl, h.choose_spec.choose_spec.2⟩

theorem gseq_le (v₀ : {v : B // v ≠ 0}) {n k : ℕ} (hnk : n ≤ k) :
    ∃ α β : B, (gseq hs f v₀ k).val = α * (gseq hs f v₀ n).val * β := by
  induction k, hnk using Nat.le_induction with
  | base => exact ⟨1, 1, by simp⟩
  | succ k _ ih =>
    obtain ⟨α, β, h⟩ := ih
    obtain ⟨α', β', h', -⟩ := gseq_succ hs f v₀ k
    exact ⟨α' * α, β * β', by rw [h', h]; noncomm_ring⟩

/-- Elements killing `B vₙ B` for some `n`. -/
def genIdeal (v₀ : {v : B // v ≠ 0}) : Ideal B where
  carrier := {x | ∃ n, ∀ p q : B, x * (p * (gseq hs f v₀ n).val * q) = 0}
  zero_mem' := ⟨0, fun _ _ => zero_mul _⟩
  add_mem' {x y} := by
    rintro ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun p q => ?_⟩
    obtain ⟨α, β, h⟩ := gseq_le hs f v₀ (le_max_left n m)
    obtain ⟨α', β', h'⟩ := gseq_le hs f v₀ (le_max_right n m)
    have e1 : x * (p * (gseq hs f v₀ (max n m)).val * q) = 0 := by
      rw [h, show x * (p * (α * (gseq hs f v₀ n).val * β) * q) =
        x * ((p * α) * (gseq hs f v₀ n).val * (β * q)) by noncomm_ring, hn]
    have e2 : y * (p * (gseq hs f v₀ (max n m)).val * q) = 0 := by
      rw [h', show y * (p * (α' * (gseq hs f v₀ m).val * β') * q) =
        y * ((p * α') * (gseq hs f v₀ m).val * (β' * q)) by noncomm_ring, hm]
    rw [add_mul, e1, e2, add_zero]
  smul_mem' r x := by
    rintro ⟨n, hn⟩
    exact ⟨n, fun p q => by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩

instance (v₀ : {v : B // v ≠ 0}) : (genIdeal hs f v₀).IsTwoSided := by
  refine ⟨fun {x} r hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, fun p q => by rw [mul_assoc, ← mul_assoc r, ← mul_assoc r, hn]⟩

/-- If `vₖ = α z β` and `z B vₖ B = 0`, then `vₖ B vₖ = 0`, contradicting `vₖ ≠ 0`. -/
theorem false_of_mul_eq_zero (v₀ : {v : B // v ≠ 0}) {z α β : B} {k : ℕ}
    (hk : (gseq hs f v₀ k).val = α * z * β)
    (hz : ∀ p q : B, z * (p * (gseq hs f v₀ k).val * q) = 0) :
    False := by
  apply (gseq hs f v₀ k).property
  apply hs
  intro p
  nth_rewrite 1 [hk]
  rw [show α * z * β * p * (gseq hs f v₀ k).val = α * (z * ((β * p) * (gseq hs f v₀ k).val * 1)) by
    noncomm_ring, hz, mul_zero]

theorem not_mem_genIdeal (v₀ : {v : B // v ≠ 0}) : v₀.val ∉ genIdeal hs f v₀ := by
  rintro ⟨n, hn⟩
  obtain ⟨α, β, h⟩ := gseq_le hs f v₀ (Nat.zero_le n)
  refine false_of_mul_eq_zero hs f v₀ (z := v₀.val) (k := n) h fun p q => ?_
  exact hn p q

theorem isPrime_genIdeal (v₀ : {v : B // v ≠ 0}) (hf : Function.Surjective f) {x y : B}
    (hxy : ∀ a : B, x * a * y ∈ genIdeal hs f v₀) :
    x ∈ genIdeal hs f v₀ ∨ y ∈ genIdeal hs f v₀ := by
  obtain ⟨n, hn⟩ := hf (x, y)
  obtain ⟨-, -, -, hcase⟩ := gseq_succ hs f v₀ n
  rw [hn] at hcase
  rcases hcase with h | h | ⟨a, r, s, h⟩
  · exact Or.inl ⟨n + 1, h⟩
  · exact Or.inr ⟨n + 1, h⟩
  · exfalso
    obtain ⟨m, hm⟩ := hxy a
    set k := max m (n + 1)
    obtain ⟨α₁, β₁, h₁⟩ := gseq_le hs f v₀ (le_max_left m (n + 1))
    obtain ⟨α₂, β₂, h₂⟩ := gseq_le hs f v₀ (le_max_right m (n + 1))
    refine false_of_mul_eq_zero hs f v₀ (z := x * a * y) (α := α₂ * r) (β := s * β₂) (k := k)
      (by rw [h₂, h]; noncomm_ring) fun p q => ?_
    rw [h₁, show x * a * y * (p * (α₁ * (gseq hs f v₀ m).val * β₁) * q) =
      x * a * y * ((p * α₁) * (gseq hs f v₀ m).val * (β₁ * q)) by noncomm_ring, hm]

end Generic

/-! ### The theorems -/

/-- **Semiprime square-zero lemma (left-handed).**  In a semiprime ring with distributive left
ideals, if `c² = 0` and `b ≠ 0` satisfies `c b y = 0 ⟹ b y = 0`, then `c = 0`. -/
theorem eq_zero_of_mul_self_eq_zero_of_semiprime (hd : P_104.left R) (hs : P_11 R) {b c : R}
    (hc : c * c = 0) (hb : b ≠ 0) (hbc : ∀ y : R, c * b * y = 0 → b * y = 0) : c = 0 := by
  by_contra hc0
  have hcb : c * b ≠ 0 := fun h => hb (by simpa using hbc 1 (by simpa using h))
  obtain ⟨R₀, hcount, hsub, hd₀, hs₀⟩ := exists_countable_subring hd hs
    (X₀ := {b, c}) (Set.toFinite _).countable (a := b) (by simp)
  have : Countable R₀ := hcount.to_subtype
  let b₀ : R₀ := ⟨b, hsub (by simp)⟩
  let c₀ : R₀ := ⟨c, hsub (by simp)⟩
  have hcb₀ : c₀ * b₀ ≠ 0 := fun h => hcb (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := exists_surjective_nat (R₀ × R₀)
  let v₀ : {v : R₀ // v ≠ 0} := ⟨c₀ * b₀, hcb₀⟩
  let P := genIdeal hs₀ f v₀
  have hP : ∀ x : R₀, Ideal.Quotient.mk P x = 0 ↔ x ∈ P := fun _ => Ideal.Quotient.eq_zero_iff_mem
  have hvP : c₀ * b₀ ∉ P := not_mem_genIdeal hs₀ f v₀
  -- The prime factor ring.
  have hprime : P_9 (R₀ ⧸ P) := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hP, hP]
    refine isPrime_genIdeal hs₀ f v₀ hf fun a => ?_
    rw [← hP, map_mul, map_mul]
    exact hxy _
  have hdq : P_104.left (R₀ ⧸ P) :=
    PIRDistributive.P_104_left_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective hd₀
  have key := DistributivePrimeSquareZero.eq_zero_of_mul_self_eq_zero hdq hprime
    (b := Ideal.Quotient.mk P b₀) (c := Ideal.Quotient.mk P c₀)
    (by rw [← map_mul, show c₀ * c₀ = 0 from Subtype.ext hc, map_zero])
    (fun h => hvP (P.mul_mem_left c₀ ((hP b₀).mp h)))
    (fun y hy => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← map_mul, hP] at hy
      rw [← map_mul, hP]
      obtain ⟨n, hn⟩ := hy
      refine ⟨n, fun p q => ?_⟩
      have h := hn p q
      have h' : c * b * ((y * (p * (gseq hs₀ f v₀ n).val * q) : R₀) : R) = 0 := by
        have := congrArg Subtype.val h
        simpa [mul_assoc] using this
      have := hbc _ h'
      apply Subtype.ext
      simpa [mul_assoc] using this)
  exact hvP (P.mul_mem_right b₀ ((hP c₀).mp key))

/-- **Semiprime square-zero lemma (right-handed).**  In a semiprime ring with distributive right
ideals, if `c² = 0` and `b ≠ 0` satisfies `y b c = 0 ⟹ y b = 0` (`Rb ∩ l(c) = 0`), then `c = 0`.
Equivalently, every square-zero element is left singular. -/
theorem eq_zero_of_mul_self_eq_zero_of_semiprime_right (hd : P_104.right R) (hs : P_11 R)
    {b c : R} (hc : c * c = 0) (hb : b ≠ 0) (hbc : ∀ y : R, y * b * c = 0 → y * b = 0) :
    c = 0 := by
  have h := eq_zero_of_mul_self_eq_zero_of_semiprime (R := Rᵐᵒᵖ) hd (P_11.symmetric hs)
    (b := MulOpposite.op b) (c := MulOpposite.op c)
    (by rw [← MulOpposite.op_mul, hc, MulOpposite.op_zero])
    (by simpa using hb)
    (fun y hy => by
      have := hbc y.unop (by
        have := congrArg MulOpposite.unop hy
        simpa [mul_assoc] using this)
      apply MulOpposite.unop_injective
      simpa using this)
  simpa using h

end DistributiveSemiprimeSquareZero

end DartLean
