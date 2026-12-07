module

public import DartLean.Slop.RingTheorems.T_195
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `(a w)^(k+1) = a (w a)^k w`. -/
theorem mul_pow_succ_eq_mul_pow_mul (a w : R) (k : ℕ) :
    (a * w) ^ (k + 1) = a * (w * a) ^ k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]


/-! # NI rings whose nilpotents lie in every prime are 2-primal

If the nilpotent elements of `R` form an ideal (`P_33`, NI) and that ideal is contained in every
prime two-sided ideal (e.g. because it is nilpotent), then every minimal prime is completely prime
(`P_34`).  This is the "nilpotents = prime radical ⟹ 2-primal" half of Shin's theorem (Shin,
*Prime ideals and sheaf representation of a pseudo symmetric ring*, Trans. AMS 184 (1973),
Prop. 1.11), proved by running `T_195`'s word descent modulo the nilpotent ideal instead of
modulo `0`. -/

namespace NITwoPrimal

open T_195

variable {R : Type*} [Ring R]

theorem isNilpotent_mul_swap {x y : R} (h : IsNilpotent (x * y)) : IsNilpotent (y * x) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [DartLean.mul_pow_succ_eq_mul_pow_mul, hn, mul_zero, zero_mul]⟩

/-- In an NI ring, `x * y` nilpotent forces `x * z * y` nilpotent for every `z`:
`(x z y)² = (x z) (y x) (z y)` and `y x` is nilpotent with `x y`. -/
theorem isNilpotent_mul_mid (hNI : P_33 R) {x y : R} (h : IsNilpotent (x * y)) (z : R) :
    IsNilpotent (x * z * y) := by
  obtain ⟨-, hl, hr⟩ := hNI
  have h2 : IsNilpotent ((x * z * y) ^ 2) := by
    have := hr _ (z * y) (hl _ (x * z) (isNilpotent_mul_swap h))
    convert this using 1
    simp only [pow_two, mul_assoc]
  obtain ⟨n, hn⟩ := h2
  exact ⟨2 * n, by rw [pow_mul, hn]⟩

/-- `T_195.wordProd_ne_zero` modulo the nilpotent ideal of an NI ring: if `S` is an m-system with
no nilpotent elements and `a, b ∈ S`, then no nonempty word over `S ∪ {a * b}` is nilpotent. -/
theorem wordProd_not_isNilpotent (hNI : P_33 R)
    {S : Set R} (hS : IsMSystem S) (h0 : ∀ s ∈ S, ¬ IsNilpotent s) {a b : R} (ha : a ∈ S)
    (hb : b ∈ S) :
    ∀ (n : ℕ) (l : List (Option R)),
      2 * (l.countP fun o => o.isNone) + l.length ≤ n → ValidWord S l → l ≠ [] →
        ¬ IsNilpotent (wordProd (a * b) l) := by
  have hsc : ∀ x y : R, IsNilpotent (x * y) → ∀ z : R, IsNilpotent (x * z * y) :=
    fun x y h z => isNilpotent_mul_mid hNI h z
  have hab : ¬ IsNilpotent (a * b) := by
    intro h
    obtain ⟨r, hr⟩ := hS a ha b hb
    exact h0 _ hr (hsc a b h r)
  intro n
  induction n with
  | zero =>
    intro l hle _ hne
    exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp (le_trans (Nat.le_add_left _ _) hle)))
      hne
  | succ n ih =>
    rintro (_ | ⟨o₁, _ | ⟨o₂, t⟩⟩) hle hv hne
    · exact absurd rfl hne
    · match o₁ with
      | some s =>
        have hs : s ∈ S := hv _ (by simp) s rfl
        intro hz
        simp only [wordProd_cons, wordProd_nil, Option.getD_some, mul_one] at hz
        exact h0 s hs hz
      | none => simpa using hab
    · have hvt : ValidWord S t := fun o ho s hs => hv o (by simp [ho]) s hs
      have hv₂ : ValidWord S (o₂ :: t) := fun o ho s hs => hv o (by simp [ho]) s hs
      set rest : R := wordProd (a * b) t with hrest
      intro hzero
      match o₁ with
      | none =>
        have hz : IsNilpotent (a * (b * (o₂.getD (a * b) * rest))) := by
          simpa [mul_assoc] using hzero
        obtain ⟨r, hr⟩ := hS a ha b hb
        have hz' := hsc _ _ hz r
        refine ih (some (a * r * b) :: o₂ :: t) ?_ ?_ (by simp) ?_
        · simp only [List.countP_cons, List.length_cons] at hle ⊢
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Option.isNone_none,
            ite_true] at hle ⊢
          omega
        · intro o ho s hs
          rcases List.mem_cons.mp ho with rfl | ho'
          · exact Option.some.inj hs ▸ hr
          · exact hv₂ o ho' s hs
        · simpa [mul_assoc] using hz'
      | some x =>
        have hx : x ∈ S := hv _ (by simp) x rfl
        match o₂ with
        | some y =>
          have hy : y ∈ S := hv₂ _ (by simp) y rfl
          have hz : IsNilpotent (x * (y * rest)) := by simpa [mul_assoc] using hzero
          obtain ⟨r, hr⟩ := hS x hx y hy
          have hz' := hsc _ _ hz r
          refine ih (some (x * r * y) :: t) ?_ ?_ (by simp) ?_
          · simp only [List.countP_cons, List.length_cons] at hle ⊢
            simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hle ⊢
            omega
          · intro o ho s hs
            rcases List.mem_cons.mp ho with rfl | ho'
            · exact Option.some.inj hs ▸ hr
            · exact hvt o ho' s hs
          · simpa [mul_assoc] using hz'
        | none =>
          have hz : IsNilpotent (x * (a * (b * rest))) := by simpa [mul_assoc] using hzero
          obtain ⟨r, hr⟩ := hS x hx a ha
          have hz' := hsc _ _ hz r
          refine ih (some (x * r * a) :: some b :: t) ?_ ?_ (by simp) ?_
          · simp only [List.countP_cons, List.length_cons] at hle ⊢
            simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Option.isNone_none,
              ite_true] at hle ⊢
            omega
          · intro o ho s hs
            rcases List.mem_cons.mp ho with rfl | ho'
            · exact Option.some.inj hs ▸ hr
            · rcases List.mem_cons.mp ho' with rfl | ho''
              · exact Option.some.inj hs ▸ hb
              · exact hvt o ho'' s hs
          · simpa [mul_assoc] using hz'

/-- **NI ∧ (every nilpotent lies in every prime) ⟹ 2-primal.** -/
theorem P_34_of_P_33 (hNI : P_33 R)
    (hmem : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P → ∀ x : R, IsNilpotent x → x ∈ P) :
    P_34 R := by
  intro P hP
  refine ⟨fun htop => hP.1.1 ((TwoSidedIdeal.one_mem_iff P).mp ?_), fun {a b} hab => ?_⟩
  · rw [← TwoSidedIdeal.mem_asIdeal, htop]; trivial
  replace hab : a * b ∈ P := hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hS : IsMSystem {x : R | x ∉ P} := isMSystem_compl hP.1
  have h0 : ∀ s ∈ {x : R | x ∉ P}, ¬ IsNilpotent s := fun s hs hn => hs (hmem P hP.1 s hn)
  have h0N : (0 : R) ∉ wordSet (a * b) {x : R | x ∉ P} := by
    rintro ⟨l, hl, hv, hval⟩
    exact wordProd_not_isNilpotent hNI hS h0 ha hb _ l le_rfl hv hl (hval ▸ IsNilpotent.zero)
  have hsub := DartLean.subset_compl_of_isMinimalPrimeIdeal hP (isMSystem_wordSet (a * b) _)
    h0N (subset_wordSet (a * b) _)
  exact hsub (self_mem_wordSet (a * b) _) hab

/-- The ideal of nilpotent elements of an NI ring. -/
def nilIdeal (hNI : P_33 R) : Ideal R where
  carrier := {x | IsNilpotent x}
  zero_mem' := IsNilpotent.zero
  add_mem' ha hb := hNI.1 _ _ ha hb
  smul_mem' r _ ha := hNI.2.1 _ r ha

instance (hNI : P_33 R) : (nilIdeal hNI).IsTwoSided :=
  ⟨fun b ha => hNI.2.2 _ b ha⟩

/-- If the nilpotents of an NI ring form a nilpotent ideal, the ring is 2-primal. -/
theorem P_34_of_isNilpotent_nilIdeal (hNI : P_33 R) (h : IsNilpotent (nilIdeal hNI)) :
    P_34 R := by
  refine P_34_of_P_33 hNI fun P hP x hx => ?_
  obtain ⟨n, hn⟩ := h
  have hle := le_of_pow_le_of_isPrimeIdeal hP (nilIdeal hNI) n
    (by rw [hn, Submodule.zero_eq_bot]; exact bot_le)
  exact hle (show x ∈ nilIdeal hNI from hx)

end NITwoPrimal

end DartLean
