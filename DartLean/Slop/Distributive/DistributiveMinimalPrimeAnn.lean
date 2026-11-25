module

public import DartLean.Slop.Distributive.DistributiveNilpotents

@[expose] public section

universe u

namespace DartLean

/-! # Minimal primes of right distributive left Goldie rings have nonzero right annihilators

Let `R` be right distributive (`P_104.right`) and left Goldie (`P_86.left`), and let `P` be a
minimal prime.  By `DistributiveNilpotents`, `R` is NI and 2-primal, so `P` is completely prime
and the nilpotent elements `N` form an ideal with `N^K = 0`.

1. **NI rings are symmetric modulo `N`** (`isNilpotent_mul_mul_swap`): `x b c` nilpotent forces
   `x c b` nilpotent, since `(x c b)² = x · (c b x c b)` and `c b x c b` arises from `c (x b)` by
   two insertions.
2. **Minimal primes of NI rings** (`exists_isNilpotent_mul_of_mem`; Shin, *Prime ideals and sheaf
   representation of a pseudo symmetric ring*, Trans. AMS 184 (1973), Prop. 1.11): for a
   completely prime minimal `P` and `a ∈ P` there is `s ∉ P` with `a s` nilpotent.  Otherwise no
   word over `(R ∖ P) ∪ {a}` is nilpotent (by 1. every such word can be sorted to `s aᵏ`), so the
   m-system of these words lies in `R ∖ P`, contradicting `a ∈ P`.
3. **Right Ore for `P` against `R ∖ P`** (`exists_mul_eq_mul_of_mem`, right distributivity):
   `a ∈ P`, `t ∉ P` give `a α = t c` with `α ∉ P`, `c ∈ P`.
4. **`P^K` is right `(R ∖ P)`-torsion** (`exists_prod_mul_eq_prod`): moving `t` leftwards with 3.
   and extracting a nilpotent with 2., every product `a₁ ⋯ aₖ` of elements of `P` has
   `a₁ ⋯ aₖ t = n₁ ⋯ nₖ` for some `t ∉ P` and nilpotent `nᵢ`; for `k = K` this is `0`.
5. **A common torsion annihilator** (`exists_forall_mul_eq_zero`): choosing `t₀ ∉ P` with
   `l(t₀)` maximal (ACC on left annihilators), right distributivity shows `x t = 0` with `t ∉ P`
   forces `x t₀ = 0`.
6. With `j` maximal such that some `j`-fold product `p` of elements of `P` has `p t₀ ≠ 0`,
   `w = p t₀` satisfies `P w = 0` (`exists_rann_ne_zero`).
-/

namespace DistributiveMinimalPrimeAnn

open T_195

variable {R : Type u} [Ring R]

/-! ### NI rings -/

section NI

variable (hNI : P_33 R)
include hNI

/-- **NI rings are symmetric modulo the nilpotents**: `x b c` nilpotent ⟹ `x c b` nilpotent. -/
theorem isNilpotent_mul_mul_swap {x b c : R} (h : IsNilpotent (x * b * c)) :
    IsNilpotent (x * c * b) := by
  have h1 : IsNilpotent (c * (x * b)) := NITwoPrimal.isNilpotent_mul_swap h
  have h2 : IsNilpotent (c * b * (x * b)) := NITwoPrimal.isNilpotent_mul_mid hNI h1 b
  have h3 : IsNilpotent (c * b * x * c * b) :=
    NITwoPrimal.isNilpotent_mul_mid hNI (x := c * b * x) (y := b) (by simpa [mul_assoc] using h2) c
  have h4 : IsNilpotent ((x * c * b) ^ 2) := by
    have := hNI.2.1 _ x h3
    simpa [pow_two, mul_assoc] using this
  obtain ⟨n, hn⟩ := h4
  exact ⟨2 * n, by rw [pow_mul, hn]⟩

/-- In an NI ring, `aᵏ⁺¹ s` nilpotent ⟹ `a s` nilpotent. -/
theorem isNilpotent_mul_of_pow_mul {a s : R} :
    ∀ k : ℕ, IsNilpotent (a ^ (k + 1) * s) → IsNilpotent (a * s)
  | 0, h => by simpa using h
  | k + 1, h => by
    apply isNilpotent_mul_of_pow_mul k
    have h2 : IsNilpotent (a ^ (k + 1) * (s * a ^ k) * (a * s)) :=
      NITwoPrimal.isNilpotent_mul_mid hNI (x := a ^ (k + 1)) (y := a * s)
        (by rwa [← mul_assoc, ← pow_succ]) (s * a ^ k)
    have e : a ^ (k + 1) * (s * a ^ k) * (a * s) = (a ^ (k + 1) * s) ^ 2 := by
      rw [pow_two, pow_succ a k]
      simp only [mul_assoc]
    rw [e] at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨2 * n, by rw [pow_mul, hn]⟩

/-- **Minimal primes of NI rings** (Shin 1973, Prop. 1.11): if `P` is a completely prime minimal
prime and `a ∈ P`, then `a s` is nilpotent for some `s ∉ P`. -/
theorem exists_isNilpotent_mul_of_mem {P : TwoSidedIdeal R} (hcp : P.asIdeal.IsPrime)
    (hP : Minimal IsPrimeIdeal P) {a : R} (ha : a ∈ P) : ∃ s, s ∉ P ∧ IsNilpotent (a * s) := by
  by_contra hcon
  push Not at hcon
  have h1 : (1 : R) ∉ P := fun h => hP.1.1 ((TwoSidedIdeal.one_mem_iff P).mp h)
  have hmulP : ∀ x y : R, x ∉ P → y ∉ P → x * y ∉ P :=
    fun x y hx hy hxy => (hcp.mem_or_mem hxy).elim hx hy
  have key : ∀ l : List (Option R), ValidWord {x | x ∉ P} l → ∀ z : R,
      IsNilpotent (z * wordProd a l) → ∃ s, s ∉ P ∧ ∃ k : ℕ, IsNilpotent (z * s * a ^ k) := by
    intro l
    induction l with
    | nil => intro _ z hz; exact ⟨1, h1, 0, by simpa using hz⟩
    | cons o t ih =>
      intro hv z hz
      have hvt : ValidWord {x | x ∉ P} t :=
        fun o' ho' s hs => hv o' (List.mem_cons_of_mem _ ho') s hs
      cases o with
      | none =>
        obtain ⟨s, hs, k, hk⟩ := ih hvt (z * a) (by simpa [mul_assoc] using hz)
        refine ⟨s, hs, k + 1, ?_⟩
        have := isNilpotent_mul_mul_swap hNI (x := z) (b := a) (c := s * a ^ k)
          (by simpa [mul_assoc] using hk)
        simpa [pow_succ, mul_assoc] using this
      | some x =>
        have hx : x ∉ P := hv (some x) (by simp) x rfl
        obtain ⟨s, hs, k, hk⟩ := ih hvt (z * x) (by simpa [mul_assoc] using hz)
        exact ⟨x * s, hmulP _ _ hx hs, k, by simpa [mul_assoc] using hk⟩
  have h0 : (0 : R) ∉ wordSet a {x | x ∉ P} := by
    rintro ⟨l, _, hv, hl0⟩
    obtain ⟨s, hs, k, hk⟩ := key l hv 1 (by rw [one_mul, hl0]; exact IsNilpotent.zero)
    rw [one_mul] at hk
    cases k with
    | zero => exact hs (mem_of_isNilpotent hcp (by simpa using hk))
    | succ k =>
      exact hcon s hs (isNilpotent_mul_of_pow_mul hNI k (NITwoPrimal.isNilpotent_mul_swap hk))
  have hsub := subset_compl_of_isMinimalPrimeIdeal hP (isMSystem_wordSet a _) h0
    (subset_wordSet a _)
  exact hsub (self_mem_wordSet a _) ha

end NI

/-! ### Right distributive left Goldie rings -/

section Goldie

variable (hd : P_104.right R) (hg : P_86.left R) {P : TwoSidedIdeal R}
  (hP : Minimal IsPrimeIdeal P)
include hd hg hP

omit hg hP in
/-- **Right Ore for `P` against its complement** (right distributive, `P` completely prime):
`a ∈ P`, `t ∉ P` give `a α = t c` with `α ∉ P` and `c ∈ P`. -/
theorem exists_mul_eq_mul_of_mem (hcp : P.asIdeal.IsPrime) {a t : R} (ha : a ∈ P)
    (ht : t ∉ P) : ∃ α c : R, α ∉ P ∧ c ∈ P ∧ a * α = t * c := by
  obtain ⟨α, c, d, h1, h2⟩ := PIRDistributive.exists_stephenson_right hd a t
  have hα : α ∉ P := by
    intro hα
    have h1α : 1 - α ∉ P := fun h => by
      have := P.add_mem h hα
      rw [sub_add_cancel] at this
      exact hcp.ne_top (Ideal.eq_top_of_isUnit_mem _
        (show (1 : R) ∈ P.asIdeal from TwoSidedIdeal.mem_asIdeal.mpr this) isUnit_one)
    have hmem : t * (1 - α) ∈ P := h2 ▸ P.mul_mem_right a d ha
    exact (hcp.mem_or_mem hmem).elim ht h1α
  refine ⟨α, c, hα, ?_, h1⟩
  have hmem : t * c ∈ P := h1 ▸ P.mul_mem_right a α ha
  exact (hcp.mem_or_mem hmem).resolve_left ht

/-- **`P` acts nilpotently up to right `(R ∖ P)`-torsion**: for every list `l` of elements of
`P` there are `t ∉ P` and a list `m` of nilpotents of the same length with `l.prod * t = m.prod`. -/
theorem exists_prod_mul_eq_prod (l : List R) (hl : ∀ x ∈ l, x ∈ P) :
    ∃ t, t ∉ P ∧ ∃ m : List R, m.length = l.length ∧ (∀ y ∈ m, IsNilpotent y) ∧
      l.prod * t = m.prod := by
  have hcp : P.asIdeal.IsPrime := DistributiveNilpotents.P_34_of_P_104_right_of_P_86_left hd hg P hP
  have hNI := DistributiveNilpotents.P_33_of_P_104_right_of_P_86_left hd hg
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨1, fun h => hP.1.1 ((TwoSidedIdeal.one_mem_iff P).mp h), [], rfl, by simp, by simp⟩
  | append_singleton l a ih =>
    obtain ⟨t, ht, m, hm, hmN, hlt⟩ := ih fun x hx => hl x (List.mem_append_left _ hx)
    have ha : a ∈ P := hl a (by simp)
    obtain ⟨α, c, hα, hc, hac⟩ := exists_mul_eq_mul_of_mem hd hcp ha ht
    obtain ⟨s, hs, hcs⟩ := exists_isNilpotent_mul_of_mem hNI hcp hP hc
    refine ⟨α * s, fun h => (hcp.mem_or_mem h).elim hα hs, m ++ [c * s], by simp [hm],
      fun y hy => ?_, ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact hmN y hy
      · rw [List.mem_singleton.mp hy]; exact hcs
    · rw [List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton, ← hlt]
      calc l.prod * a * (α * s) = l.prod * (a * α) * s := by simp only [mul_assoc]
        _ = l.prod * t * (c * s) := by rw [hac]; simp only [mul_assoc]

/-- **A common annihilator for the right `(R ∖ P)`-torsion**: some `t₀ ∉ P` kills every `x` that
is killed by some `t ∉ P`. -/
theorem exists_forall_mul_eq_zero :
    ∃ t₀, t₀ ∉ P ∧ ∀ x t : R, t ∉ P → x * t = 0 → x * t₀ = 0 := by
  have hcp : P.asIdeal.IsPrime := DistributiveNilpotents.P_34_of_P_104_right_of_P_86_left hd hg P hP
  have h1 : (1 : R) ∉ P := fun h => hP.1.1 ((TwoSidedIdeal.one_mem_iff P).mp h)
  have hWF : WellFoundedGT (LeftAnnihilatorPoset R) := hg.2
  let la : R → LeftAnnihilatorPoset R := fun t => ⟨leftAnnihilator {t}, {t}, rfl⟩
  let S : Set (LeftAnnihilatorPoset R) := {J | ∃ t, t ∉ P ∧ J = la t}
  obtain ⟨J, ⟨t₀, ht₀, rfl⟩, hmax⟩ :=
    (wellFounded_gt (α := LeftAnnihilatorPoset R)).has_min S ⟨la 1, 1, h1, rfl⟩
  -- right multiples of `t₀` outside `P` have the same left annihilator
  have hsame : ∀ r x : R, t₀ * r ∉ P → x * (t₀ * r) = 0 → x * t₀ = 0 := by
    intro r x hr hx
    have hle : la t₀ ≤ la (t₀ * r) := by
      intro y hy z hz
      rw [Set.mem_singleton_iff.mp hz, ← mul_assoc, hy t₀ rfl, zero_mul]
    have heq : la t₀ = la (t₀ * r) := by
      by_contra hne
      exact hmax _ ⟨t₀ * r, hr, rfl⟩ (lt_of_le_of_ne hle hne)
    have hx' : x ∈ (la (t₀ * r) : Ideal R) := fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hx
    rw [← heq] at hx'
    exact hx' t₀ rfl
  refine ⟨t₀, ht₀, fun x t ht hxt => ?_⟩
  obtain ⟨α, c, d, e1, e2⟩ := PIRDistributive.exists_stephenson_right hd t₀ t
  by_cases hα : α ∈ P
  · have h1α : 1 - α ∉ P := fun h => h1 (by simpa using P.add_mem h hα)
    have hd' : t₀ * d ∉ P := by
      rw [← e2]; exact fun h => (hcp.mem_or_mem h).elim ht h1α
    exact hsame d x hd' (by rw [← e2, ← mul_assoc, hxt, zero_mul])
  · exact hsame α x (fun h => (hcp.mem_or_mem h).elim ht₀ hα)
      (by rw [e1, ← mul_assoc, hxt, zero_mul])

/-- **F1e.**  Every minimal prime `P` of a right distributive left Goldie ring has a nonzero
right annihilator. -/
theorem exists_rann_ne_zero : ∃ w : R, w ≠ 0 ∧ ∀ a ∈ P, a * w = 0 := by
  classical
  obtain ⟨K, hK⟩ := DistributiveNilpotents.exists_nil_prod_eq_zero hd hg
  obtain ⟨t₀, ht₀, htor⟩ := exists_forall_mul_eq_zero hd hg hP
  have ht₀0 : t₀ ≠ 0 := fun h => ht₀ (h ▸ P.zero_mem)
  let p : ℕ → Prop := fun n =>
    ∀ l : List R, l.length = n → (∀ x ∈ l, x ∈ P) → l.prod * t₀ = 0
  have hpK : p K := by
    intro l hl hlP
    obtain ⟨t, ht, m, hm, hmN, hlt⟩ := exists_prod_mul_eq_prod hd hg hP l hlP
    exact htor _ t ht (by rw [hlt, hK m (hm.trans hl) hmN])
  have hex : ∃ n, p n := ⟨K, hpK⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    exact ht₀0 (by simpa using this [] rfl (by simp))
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hnot : ¬ p j := Nat.find_min hex (by omega)
  simp only [p, not_forall] at hnot
  obtain ⟨l, hl, hlP, hne⟩ := hnot
  refine ⟨l.prod * t₀, hne, fun a ha => ?_⟩
  have := Nat.find_spec hex (a :: l) (by simp [hl, hj]) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hlP x hx)
  simpa [mul_assoc] using this

end Goldie

end DistributiveMinimalPrimeAnn

end DartLean
