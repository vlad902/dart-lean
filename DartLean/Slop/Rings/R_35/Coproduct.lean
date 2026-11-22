module

public import DartLean.Slop.FreeAlgebra.CoproductHereditary
public import DartLean.Slop.Matrix.MatrixUnitsAlgHom
public import DartLean.Slop.Rings.R_35.Def
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.NoncommRing
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-! # `M₄(RING_000035)` as a coproduct of semisimple algebras over `ℚ²`

Write `n = Fin 2 ⊕ Fin 2` (two blocks `e = inl`, `f = inr`).  Then

  `M_n(R_35) ≅ M_n(ℚ) ∗_{ℚ²} (M₂(ℚ) × ℚ)`,

with `ℚ² → M_n(ℚ)` the two block idempotents and `ℚ² → M₂(ℚ) × ℚ` given by
`e ↦ (E₀₀, 1)`, `f ↦ (E₁₁, 0)`: in `M_n(R_35)` the second factor is spanned by the matrix units
`E₀₁ = [0 B; 0 0]`, `E₁₀ = [0 0; A 0]`, `E₀₀ = [BA 0; 0 0]`, `E₁₁ = [0 0; 0 1]` and the idempotent
`[1 - BA 0; 0 0]`, where `A = [[s,t],[u,v]]`, `B = [[w,x],[y,z]]`, `AB = 1`.  (A module over the
coproduct is a module `V_e ≅ V⁴`-style datum with `V_e = V_{e₁} ⊕ V_c`, `V_{e₁} ≅ V_f`: a split
monomorphism `V² → V²`, i.e. a module over `U_{2,2} = R_35`.)

Conversely, in any `ℚ`-algebra `Z` with compatible copies `φ₁ : M_n(ℚ) → Z` and
`φ₂ : M₂(ℚ) × ℚ → Z`, the corner elements `A_ij = ε_{0,fᵢ} φ₂(E₁₀) ε_{eⱼ,0}`,
`B_jk = ε_{0,eⱼ} φ₂(E₀₁) ε_{f_k,0}` spread along the diagonal satisfy `AB = 1`, giving
`R_35 → Z` and then `M_n(R_35) → Z` (`R_35.Cop.gam`).  Applied to Bergman's module `N` this
identifies `M_n(R_35)` with the coproduct (`CoprodWords.NF.basisOfRep`), so `M_n(R_35)` is left
hereditary (`CoprodWords.NF.projective_ideal`; G. M. Bergman, *Modules over coproducts of rings*,
Trans. AMS 200 (1974) 1–32), and hence so is `R_35` (Morita invariance).  This is Bergman's
Theorem 6.1 (*Coproducts and some universal ring constructions*, Trans. AMS 200 (1974) 33–88) for
`U_{2,2}`. -/

namespace DartLean

namespace R_35.Cop

open Matrix

/-- The index type of the `4 × 4` matrices: block `e = inl`, block `f = inr`. -/
abbrev n : Type := Fin 2 ⊕ Fin 2

/-- The block of an index. -/
def blk : n → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The `e`-block idempotent of `M_n(ℚ)`. -/
def Pe : Matrix n n ℚ := single (.inl 0) (.inl 0) 1 + single (.inl 1) (.inl 1) 1

/-- The `f`-block idempotent of `M_n(ℚ)`. -/
def Pf : Matrix n n ℚ := single (.inr 0) (.inr 0) 1 + single (.inr 1) (.inr 1) 1

/-! ### The alphabet, the factors and their homogeneous bases -/

/-- `A₁`-letters: the matrix units `E_pq` of `M_n(ℚ)` except `E_{e₀e₀}`, `E_{f₀f₀}`. -/
abbrev L1 : Type := {t : n × n // t ≠ (.inl 0, .inl 0) ∧ t ≠ (.inr 0, .inr 0)}

/-- All letters: `A₁`-letters and the `A₂`-letters `E₀₀` (`inr 0`), `E₀₁` (`inr 1`),
`E₁₀` (`inr 2`) of `M₂(ℚ) × ℚ`. -/
abbrev Let : Type := L1 ⊕ Fin 3

/-- The alphabet (`false` = `A₁ = M_n(ℚ)`, `true` = `A₂ = M₂(ℚ) × ℚ`). -/
def alph : CoprodWords.Alph (Fin 2) Bool Let where
  fac := Sum.elim (fun _ => false) (fun _ => true)
  src := Sum.elim (fun t => blk t.val.1) (fun b => ![0, 0, 1] b)
  tgt := Sum.elim (fun t => blk t.val.2) (fun b => ![0, 1, 0] b)

/-- The factors. -/
abbrev A : Bool → Type
  | false => Matrix n n ℚ
  | true => Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ

instance instRingA : ∀ l, Ring (A l)
  | false => inferInstanceAs (Ring (Matrix n n ℚ))
  | true => inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ))

instance instAlgebraA : ∀ l, Algebra ℚ (A l)
  | false => inferInstanceAs (Algebra ℚ (Matrix n n ℚ))
  | true => inferInstanceAs (Algebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ))

/-- The `A₂` units `E₀₀, E₀₁, E₁₀`. -/
def unit2 (b : Fin 3) : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ :=
  (![single 0 0 1, single 0 1 1, single 1 0 1] b, 0)

/-- The intended basis vectors. -/
def vec : (l : Bool) → CoprodWords.NF.BIdx alph l → A l
  | false, .inl 0 => Pe
  | false, .inl 1 => Pf
  | false, .inr ⟨.inl t, _⟩ => single t.val.1 t.val.2 1
  | false, .inr ⟨.inr _, _⟩ => 0
  | true, .inl 0 => (single 0 0 1, 1)
  | true, .inl 1 => (single 1 1 1, 0)
  | true, .inr ⟨.inr b, _⟩ => unit2 b
  | true, .inr ⟨.inl _, _⟩ => 0

theorem card_BIdx_false : Fintype.card (CoprodWords.NF.BIdx alph false) = 16 := by
  rfl

theorem card_BIdx_true : Fintype.card (CoprodWords.NF.BIdx alph true) = 5 := by
  rfl

theorem mem_span_of_singles {m : Type*} [Finite m] [DecidableEq m]
    {V : Submodule ℚ (Matrix m m ℚ)} (h : ∀ i j, single i j (1 : ℚ) ∈ V) (M : Matrix m m ℚ) :
    M ∈ V := by
  have := Fintype.ofFinite m
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : single i j (M i j) = M i j • single i j (1 : ℚ) := by simp [Matrix.smul_single]
  rw [this]; exact Submodule.smul_mem _ _ (h i j)

theorem span_vec_false : ⊤ ≤ Submodule.span ℚ (Set.range (vec false)) := by
  set V := Submodule.span ℚ (Set.range (vec false))
  have hlet : ∀ t : n × n, t ≠ (.inl 0, .inl 0) ∧ t ≠ (.inr 0, .inr 0) →
      single t.1 t.2 (1 : ℚ) ∈ V := fun t ht =>
    Submodule.subset_span ⟨.inr ⟨.inl ⟨t, ht⟩, rfl⟩, rfl⟩
  have he : Pe ∈ V := Submodule.subset_span ⟨.inl 0, rfl⟩
  have hf : Pf ∈ V := Submodule.subset_span ⟨.inl 1, rfl⟩
  intro M _
  refine mem_span_of_singles (fun p q => ?_) M
  by_cases h1 : (p, q) = (.inl 0, .inl 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have : single (.inl 0 : n) (.inl 0) (1 : ℚ) = Pe - single (.inl 1) (.inl 1) 1 := by
      simp [Pe]
    rw [this]
    exact sub_mem he (hlet (.inl 1, .inl 1) (by simp))
  by_cases h2 : (p, q) = (.inr 0, .inr 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have : single (.inr 0 : n) (.inr 0) (1 : ℚ) = Pf - single (.inr 1) (.inr 1) 1 := by
      simp [Pf]
    rw [this]
    exact sub_mem hf (hlet (.inr 1, .inr 1) (by simp))
  exact hlet (p, q) ⟨h1, h2⟩

theorem span_vec_true : ⊤ ≤ Submodule.span ℚ (Set.range (vec true)) := by
  set V := Submodule.span ℚ (Set.range (vec true))
  have hu : ∀ b : Fin 3, unit2 b ∈ V := fun b =>
    Submodule.subset_span ⟨.inr ⟨.inr b, rfl⟩, rfl⟩
  have he : ((single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ), (1 : Matrix (Fin 1) (Fin 1) ℚ)) ∈ V :=
    Submodule.subset_span ⟨.inl 0, rfl⟩
  have hf : ((single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ), (0 : Matrix (Fin 1) (Fin 1) ℚ)) ∈ V :=
    Submodule.subset_span ⟨.inl 1, rfl⟩
  have h0 : ∀ i j : Fin 2, ((single i j (1 : ℚ)), (0 : Matrix (Fin 1) (Fin 1) ℚ)) ∈ V := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [unit2] using hu 0
    · simpa [unit2] using hu 1
    · simpa [unit2] using hu 2
    · exact hf
  have h1 : ∀ i j : Fin 1, ((0 : Matrix (Fin 2) (Fin 2) ℚ), single i j (1 : ℚ)) ∈ V := by
    intro i j
    fin_cases i; fin_cases j
    have e : ((0 : Matrix (Fin 2) (Fin 2) ℚ), single (0 : Fin 1) (0 : Fin 1) (1 : ℚ)) =
        ((single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ), (1 : Matrix (Fin 1) (Fin 1) ℚ)) -
          (single 0 0 1, 0) := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
    change ((0 : Matrix (Fin 2) (Fin 2) ℚ), single (0 : Fin 1) (0 : Fin 1) (1 : ℚ)) ∈ V
    rw [e]
    exact sub_mem he (h0 0 0)
  rintro ⟨P, Q⟩ _
  have hP : (P, (0 : Matrix (Fin 1) (Fin 1) ℚ)) ∈ V := by
    have hm : P ∈ Submodule.comap (LinearMap.inl ℚ _ (Matrix (Fin 1) (Fin 1) ℚ)) V :=
      mem_span_of_singles (V := Submodule.comap
        (LinearMap.inl ℚ _ (Matrix (Fin 1) (Fin 1) ℚ)) V) (fun i j => h0 i j) P
    exact hm
  have hQ : ((0 : Matrix (Fin 2) (Fin 2) ℚ), Q) ∈ V := by
    have hm : Q ∈ Submodule.comap (LinearMap.inr ℚ (Matrix (Fin 2) (Fin 2) ℚ) _) V :=
      mem_span_of_singles (V := Submodule.comap
        (LinearMap.inr ℚ (Matrix (Fin 2) (Fin 2) ℚ) _) V) (fun i j => h1 i j) Q
    exact hm
  have : (P, Q) = (P, 0) + (0, Q) := by simp
  rw [this]; exact add_mem hP hQ

theorem span_vec (l : Bool) : ⊤ ≤ Submodule.span ℚ (Set.range (vec l)) := by
  cases l
  · exact span_vec_false
  · exact span_vec_true

theorem card_eq_finrank (l : Bool) :
    Fintype.card (CoprodWords.NF.BIdx alph l) = Module.finrank ℚ (A l) := by
  cases l
  · rw [card_BIdx_false]
    change 16 = Module.finrank ℚ (Matrix n n ℚ)
    simp [Module.finrank_matrix]
  · rw [card_BIdx_true]
    change 5 = Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ)
    simp [Module.finrank_prod, Module.finrank_matrix]

/-- The homogeneous basis of a factor. -/
noncomputable def B (l : Bool) : Module.Basis (CoprodWords.NF.BIdx alph l) ℚ (A l) :=
  Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank (span_vec l)
    (card_eq_finrank l)) (span_vec l)

theorem B_apply (l : Bool) (τ : CoprodWords.NF.BIdx alph l) : B l τ = vec l τ :=
  Module.Basis.mk_apply _ _ _

theorem Pe_mul_single (p q : n) :
    Pe * single p q (1 : ℚ) = if (0 : Fin 2) = blk p then single p q 1 else 0 := by
  rcases p with p | p <;> fin_cases p <;> simp [Pe, add_mul, blk]

theorem Pf_mul_single (p q : n) :
    Pf * single p q (1 : ℚ) = if (1 : Fin 2) = blk p then single p q 1 else 0 := by
  rcases p with p | p <;> fin_cases p <;> simp [Pf, add_mul, blk]

theorem single_mul_Pe (p q : n) :
    single p q (1 : ℚ) * Pe = if (0 : Fin 2) = blk q then single p q 1 else 0 := by
  rcases q with q | q <;> fin_cases q <;> simp [Pe, mul_add, blk]

theorem single_mul_Pf (p q : n) :
    single p q (1 : ℚ) * Pf = if (1 : Fin 2) = blk q then single p q 1 else 0 := by
  rcases q with q | q <;> fin_cases q <;> simp [Pf, mul_add, blk]

theorem Pe_mul_Pe : Pe * Pe = Pe := by simp [Pe, add_mul, mul_add]
theorem Pe_mul_Pf : Pe * Pf = 0 := by simp [Pe, Pf, add_mul, mul_add]
theorem Pf_mul_Pe : Pf * Pe = 0 := by simp [Pe, Pf, add_mul, mul_add]
theorem Pf_mul_Pf : Pf * Pf = Pf := by simp [Pf, add_mul, mul_add]

theorem inl_mul_false (i : Fin 2) (τ : CoprodWords.NF.BIdx alph false) :
    vec false (.inl i) * vec false τ =
      if i = CoprodWords.NF.lIdx τ then vec false τ else 0 := by
  rcases τ with j | ⟨t | b, hx⟩
  · fin_cases i <;> fin_cases j <;>
      simp [vec, Pe_mul_Pe, Pe_mul_Pf, Pf_mul_Pe, Pf_mul_Pf, CoprodWords.NF.lIdx]
  · fin_cases i
    · exact (Pe_mul_single t.val.1 t.val.2).trans (by congr 1)
    · exact (Pf_mul_single t.val.1 t.val.2).trans (by congr 1)
  · exact absurd hx (by simp [alph])

theorem mul_inl_false (j : Fin 2) (τ : CoprodWords.NF.BIdx alph false) :
    vec false τ * vec false (.inl j) =
      if j = CoprodWords.NF.rIdx τ then vec false τ else 0 := by
  rcases τ with i | ⟨t | b, hx⟩
  · fin_cases i <;> fin_cases j <;>
      simp [vec, Pe_mul_Pe, Pe_mul_Pf, Pf_mul_Pe, Pf_mul_Pf, CoprodWords.NF.rIdx]
  · fin_cases j
    · exact (single_mul_Pe t.val.1 t.val.2).trans (by congr 1)
    · exact (single_mul_Pf t.val.1 t.val.2).trans (by congr 1)
  · exact absurd hx (by simp [alph])

theorem inl_mul_true (i : Fin 2) (τ : CoprodWords.NF.BIdx alph true) :
    vec true (.inl i) * vec true τ =
      if i = CoprodWords.NF.lIdx τ then vec true τ else 0 := by
  rcases τ with j | ⟨x | b, hx⟩
  · fin_cases i <;> fin_cases j <;> simp [vec, CoprodWords.NF.lIdx]
  · exact absurd hx (by simp [alph])
  · fin_cases i <;> fin_cases b <;> simp [vec, unit2, alph, CoprodWords.NF.lIdx]

theorem mul_inl_true (j : Fin 2) (τ : CoprodWords.NF.BIdx alph true) :
    vec true τ * vec true (.inl j) =
      if j = CoprodWords.NF.rIdx τ then vec true τ else 0 := by
  rcases τ with i | ⟨x | b, hx⟩
  · fin_cases i <;> fin_cases j <;> simp [vec, CoprodWords.NF.rIdx]
  · exact absurd hx (by simp [alph])
  · fin_cases j <;> fin_cases b <;> simp [vec, unit2, alph, CoprodWords.NF.rIdx]

theorem Pe_add_Pf : Pe + Pf = 1 := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [Pe, Pf]

/-- The homogeneous bases of `A₁`, `A₂`. -/
noncomputable def H : CoprodWords.NF.HomBasis alph ℚ A where
  B := B
  inl_mul l i τ := by
    simp only [B_apply]
    cases l
    · exact inl_mul_false i τ
    · exact inl_mul_true i τ
  mul_inl l j τ := by
    simp only [B_apply]
    cases l
    · exact mul_inl_false j τ
    · exact mul_inl_true j τ
  sum_inl l := by
    rw [Fin.sum_univ_two, B_apply, B_apply]
    cases l
    · exact Pe_add_Pf
    · change ((single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ), (1 : Matrix (Fin 1) (Fin 1) ℚ)) +
        (single 1 1 1, 0) = 1
      ext i j <;> fin_cases i <;> fin_cases j <;> simp

instance isSemisimpleRing_A (l : Bool) : IsSemisimpleRing (A l) := by
  cases l
  · exact inferInstanceAs (IsSemisimpleRing (Matrix n n ℚ))
  · exact inferInstanceAs
      (IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ))

/-! ### Computations in a ring with compatible copies of `M_n(ℚ)` and `M₂(ℚ) × ℚ` -/

section Z

variable {Z : Type*} [Ring Z] [Algebra ℚ Z]
  (φ₁ : Matrix n n ℚ →ₐ[ℚ] Z)
  (φ₂ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ →ₐ[ℚ] Z)

/-- The matrix units `ε_pq = φ₁ E_pq`. -/
noncomputable def ε (p q : n) : Z := φ₁ (single p q 1)

/-- The base index `e₀`. -/
abbrev o : n := .inl 0

/-- `φ₂ (E₁₀, 0)`. -/
noncomputable def F10 : Z := φ₂ (single 1 0 1, 0)

/-- `φ₂ (E₀₁, 0)`. -/
noncomputable def F01 : Z := φ₂ (single 0 1 1, 0)

/-- `A_ij = ε_{o,fᵢ} F₁₀ ε_{eⱼ,o}`. -/
noncomputable def Aent (i j : Fin 2) : Z := ε φ₁ o (.inr i) * F10 φ₂ * ε φ₁ (.inl j) o

/-- `B_jk = ε_{o,eⱼ} F₀₁ ε_{f_k,o}`. -/
noncomputable def Bent (j k : Fin 2) : Z := ε φ₁ o (.inl j) * F01 φ₂ * ε φ₁ (.inr k) o

/-- Spreading a corner element along the diagonal. -/
noncomputable def spread (x : Z) : Z := ∑ p : n, ε φ₁ p o * x * ε φ₁ o p

variable {φ₁ φ₂}

theorem ε_mul_ε (p q p' q' : n) :
    ε φ₁ p q * ε φ₁ p' q' = if q = p' then ε φ₁ p q' else 0 := by
  rw [ε, ε, ← map_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]; rfl
  · simp [h]

theorem ε_mul_ε' (p q p' q' : n) (r : Z) :
    ε φ₁ p q * (ε φ₁ p' q' * r) = if q = p' then ε φ₁ p q' * r else 0 := by
  rw [← mul_assoc, ε_mul_ε]; split_ifs <;> simp

theorem sum_ε : ∑ p : n, ε φ₁ p p = 1 := by
  rw [← map_one φ₁, ← Matrix.sum_single_one, map_sum]
  rfl

theorem spread_mul_ε (x : Z) (p q : n) :
    spread φ₁ x * ε φ₁ p q = ε φ₁ p o * x * ε φ₁ o q := by
  rw [spread, Finset.sum_mul, Finset.sum_eq_single p]
  · rw [mul_assoc _ (ε φ₁ o p), ε_mul_ε]; simp
  · intro r _ hr
    rw [mul_assoc _ (ε φ₁ o r), ε_mul_ε]; simp [hr]
  · simp

theorem ε_mul_spread (x : Z) (p q : n) :
    ε φ₁ p q * spread φ₁ x = ε φ₁ p o * x * ε φ₁ o q := by
  rw [spread, Finset.mul_sum, Finset.sum_eq_single q]
  · rw [← mul_assoc, ← mul_assoc, ε_mul_ε]; simp
  · intro r _ hr
    rw [← mul_assoc, ← mul_assoc, ε_mul_ε]; simp [Ne.symm hr]
  · simp

theorem spread_mul (x y : Z) : spread φ₁ x * spread φ₁ y = spread φ₁ (x * ε φ₁ o o * y) := by
  conv_lhs => rw [spread, Finset.sum_mul]
  conv_rhs => rw [spread]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc _ (ε φ₁ o p), ε_mul_spread]
  simp only [mul_assoc]

theorem spread_add (x y : Z) : spread φ₁ (x + y) = spread φ₁ x + spread φ₁ y := by
  simp only [spread, mul_add, add_mul, Finset.sum_add_distrib]

theorem spread_εoo : spread φ₁ (ε φ₁ o o) = 1 := by
  simp only [spread, ε_mul_ε, ite_true]
  exact sum_ε

theorem spread_zero : spread φ₁ (0 : Z) = 0 := by simp [spread]

theorem Aent_mul_εoo (i j : Fin 2) : Aent φ₁ φ₂ i j * ε φ₁ o o = Aent φ₁ φ₂ i j := by
  rw [Aent, mul_assoc, ε_mul_ε]; simp

theorem F10_e_F01 : F10 φ₂ * φ₂ (single 0 0 1, 1) * F01 φ₂ = φ₂ (single 1 1 1, 0) := by
  rw [F10, F01, ← map_mul, ← map_mul]
  congr 1
  ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem F01_f_F10 : F01 φ₂ * φ₂ (single 1 1 1, 0) * F10 φ₂ = φ₂ (single 0 0 1, 0) := by
  rw [F10, F01, ← map_mul, ← map_mul]
  congr 1
  ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Compatibility of the two copies on `R₀ = ℚ²`. -/
class Compat (φ₁ : Matrix n n ℚ →ₐ[ℚ] Z)
    (φ₂ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ →ₐ[ℚ] Z) : Prop where
  hPe : φ₁ Pe = φ₂ (single 0 0 1, 1)
  hPf : φ₁ Pf = φ₂ (single 1 1 1, 0)

variable [hc : Compat φ₁ φ₂]

include hc in
theorem sum_εe : ε φ₁ (.inl 0) (.inl 0) + ε φ₁ (.inl 1) (.inl 1) = φ₂ (single 0 0 1, 1) := by
  rw [ε, ε, ← map_add, ← hc.hPe]; rfl

include hc in
theorem sum_εf : ε φ₁ (.inr 0) (.inr 0) + ε φ₁ (.inr 1) (.inr 1) = φ₂ (single 1 1 1, 0) := by
  rw [ε, ε, ← map_add, ← hc.hPf]; rfl

include hc in
/-- `AB = 1` in the corner `ε_oo Z ε_oo`. -/
theorem sum_Aent_Bent (i k : Fin 2) :
    Aent φ₁ φ₂ i 0 * Bent φ₁ φ₂ 0 k + Aent φ₁ φ₂ i 1 * Bent φ₁ φ₂ 1 k =
      if i = k then ε φ₁ o o else 0 := by
  have e : ∀ j : Fin 2, Aent φ₁ φ₂ i j * Bent φ₁ φ₂ j k =
      ε φ₁ o (.inr i) * F10 φ₂ * ε φ₁ (.inl j) (.inl j) * F01 φ₂ * ε φ₁ (.inr k) o := by
    intro j
    rw [Aent, Bent]
    have : ε φ₁ (.inl j) o * ε φ₁ o (.inl j) = ε φ₁ (.inl j) (.inl j) := by
      rw [ε_mul_ε]; simp
    calc _ = ε φ₁ o (.inr i) * F10 φ₂ * (ε φ₁ (.inl j) o * ε φ₁ o (.inl j)) * F01 φ₂ *
          ε φ₁ (.inr k) o := by noncomm_ring
      _ = _ := by rw [this]
  rw [e, e]
  have h2 : ε φ₁ o (.inr i) * F10 φ₂ * ε φ₁ (.inl 0) (.inl 0) * F01 φ₂ * ε φ₁ (.inr k) o +
      ε φ₁ o (.inr i) * F10 φ₂ * ε φ₁ (.inl 1) (.inl 1) * F01 φ₂ * ε φ₁ (.inr k) o =
      ε φ₁ o (.inr i) * (F10 φ₂ * (ε φ₁ (.inl 0) (.inl 0) + ε φ₁ (.inl 1) (.inl 1)) * F01 φ₂) *
        ε φ₁ (.inr k) o := by noncomm_ring
  rw [h2, sum_εe (φ₂ := φ₂), F10_e_F01, ← sum_εf (φ₁ := φ₁) (φ₂ := φ₂)]
  simp only [mul_add, add_mul, ε_mul_ε]
  fin_cases i <;> fin_cases k <;> simp [ε_mul_ε]

/-- The images of the eight generators of `R_35`. -/
noncomputable def gens (φ₁ : Matrix n n ℚ →ₐ[ℚ] Z)
    (φ₂ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ →ₐ[ℚ] Z) : Fin 8 → Z :=
  ![spread φ₁ (Aent φ₁ φ₂ 0 0), spread φ₁ (Aent φ₁ φ₂ 0 1), spread φ₁ (Aent φ₁ φ₂ 1 0),
    spread φ₁ (Aent φ₁ φ₂ 1 1), spread φ₁ (Bent φ₁ φ₂ 0 0), spread φ₁ (Bent φ₁ φ₂ 0 1),
    spread φ₁ (Bent φ₁ φ₂ 1 0), spread φ₁ (Bent φ₁ φ₂ 1 1)]

include hc in
theorem gens_rel (i k : Fin 2) :
    spread φ₁ (Aent φ₁ φ₂ i 0) * spread φ₁ (Bent φ₁ φ₂ 0 k) +
      spread φ₁ (Aent φ₁ φ₂ i 1) * spread φ₁ (Bent φ₁ φ₂ 1 k) = if i = k then 1 else 0 := by
  rw [spread_mul, spread_mul, Aent_mul_εoo, Aent_mul_εoo, ← spread_add, sum_Aent_Bent]
  split_ifs
  · exact spread_εoo
  · exact spread_zero

include hc in
theorem h11 : gens φ₁ φ₂ 0 * gens φ₁ φ₂ 4 + gens φ₁ φ₂ 1 * gens φ₁ φ₂ 6 = 1 := by
  change spread φ₁ (Aent φ₁ φ₂ 0 0) * spread φ₁ (Bent φ₁ φ₂ 0 0) +
    spread φ₁ (Aent φ₁ φ₂ 0 1) * spread φ₁ (Bent φ₁ φ₂ 1 0) = _
  simpa using gens_rel (φ₁ := φ₁) (φ₂ := φ₂) 0 0
include hc in
theorem h12 : gens φ₁ φ₂ 0 * gens φ₁ φ₂ 5 + gens φ₁ φ₂ 1 * gens φ₁ φ₂ 7 = 0 := by
  change spread φ₁ (Aent φ₁ φ₂ 0 0) * spread φ₁ (Bent φ₁ φ₂ 0 1) +
    spread φ₁ (Aent φ₁ φ₂ 0 1) * spread φ₁ (Bent φ₁ φ₂ 1 1) = _
  simpa using gens_rel (φ₁ := φ₁) (φ₂ := φ₂) 0 1
include hc in
theorem h21 : gens φ₁ φ₂ 2 * gens φ₁ φ₂ 4 + gens φ₁ φ₂ 3 * gens φ₁ φ₂ 6 = 0 := by
  change spread φ₁ (Aent φ₁ φ₂ 1 0) * spread φ₁ (Bent φ₁ φ₂ 0 0) +
    spread φ₁ (Aent φ₁ φ₂ 1 1) * spread φ₁ (Bent φ₁ φ₂ 1 0) = _
  simpa using gens_rel (φ₁ := φ₁) (φ₂ := φ₂) 1 0
include hc in
theorem h22 : gens φ₁ φ₂ 2 * gens φ₁ φ₂ 5 + gens φ₁ φ₂ 3 * gens φ₁ φ₂ 7 = 1 := by
  change spread φ₁ (Aent φ₁ φ₂ 1 0) * spread φ₁ (Bent φ₁ φ₂ 0 1) +
    spread φ₁ (Aent φ₁ φ₂ 1 1) * spread φ₁ (Bent φ₁ φ₂ 1 1) = _
  simpa using gens_rel (φ₁ := φ₁) (φ₂ := φ₂) 1 1

variable (φ₁ φ₂) in
/-- `R_35 → Z`. -/
noncomputable def φt : R_35 →ₐ[ℚ] Z := R_35.eval (gens φ₁ φ₂) h11 h12 h21 h22

theorem φt_g (i : Fin 8) : φt φ₁ φ₂ (R_35.mk (R_35Free.g i)) = gens φ₁ φ₂ i := by
  rw [φt, R_35.eval_g]

omit hc in
theorem gens_spread (i : Fin 8) : ∃ x, gens φ₁ φ₂ i = spread φ₁ x := by
  fin_cases i <;> exact ⟨_, rfl⟩

theorem φt_comm (r : R_35) (p q : n) : φt φ₁ φ₂ r * ε φ₁ p q = ε φ₁ p q * φt φ₁ φ₂ r := by
  obtain ⟨f, rfl⟩ := R_35.mk_surjective r
  induction f using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | grade1 i =>
    rw [show R_35.mk (FreeAlgebra.ι ℚ i) = R_35.mk (R_35Free.g i) from rfl, φt_g]
    obtain ⟨x, hx⟩ := gens_spread (φ₁ := φ₁) (φ₂ := φ₂) i
    rw [hx, spread_mul_ε, ε_mul_spread]
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]

variable (φ₁ φ₂) in
/-- `M ↦ Σ ε_pq φ̃(M_pq)`, linearly. -/
noncomputable def gamL : Matrix n n R_35 →ₗ[ℚ] Z where
  toFun M := ∑ p : n, ∑ q : n, ε φ₁ p q * φt φ₁ φ₂ (M p q)
  map_add' M N := by
    simp only [Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem gamL_apply (M : Matrix n n R_35) :
    gamL φ₁ φ₂ M = ∑ p : n, ∑ q : n, ε φ₁ p q * φt φ₁ φ₂ (M p q) := rfl

theorem gamL_one : gamL φ₁ φ₂ 1 = 1 := by
  rw [gamL_apply, ← sum_ε (φ₁ := φ₁)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
  simp

theorem term_mul_gamL (p q : n) (x : R_35) (N : Matrix n n R_35) :
    ε φ₁ p q * φt φ₁ φ₂ x * gamL φ₁ φ₂ N =
      ∑ r : n, ε φ₁ p r * (φt φ₁ φ₂ x * φt φ₁ φ₂ (N q r)) := by
  rw [gamL_apply, Finset.mul_sum, Finset.sum_eq_single q]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← mul_assoc (φt φ₁ φ₂ x), φt_comm, mul_assoc, ← mul_assoc (ε φ₁ p q),
      ε_mul_ε]
    simp
  · intro q' _ hq'
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [mul_assoc, ← mul_assoc (φt φ₁ φ₂ x), φt_comm, mul_assoc, ← mul_assoc (ε φ₁ p q),
      ε_mul_ε]
    simp [Ne.symm hq']
  · simp

theorem gamL_mul (M N : Matrix n n R_35) : gamL φ₁ φ₂ (M * N) = gamL φ₁ φ₂ M * gamL φ₁ φ₂ N := by
  conv_rhs => rw [gamL_apply M, Finset.sum_mul]
  simp only [Finset.sum_mul, term_mul_gamL]
  rw [gamL_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
  simp only [map_mul]

variable (φ₁ φ₂) in
/-- `γ : M_n(R_35) → Z`. -/
noncomputable def gam : Matrix n n R_35 →ₐ[ℚ] Z :=
  AlgHom.ofLinearMap (gamL φ₁ φ₂) gamL_one gamL_mul

theorem gam_apply (M : Matrix n n R_35) :
    gam φ₁ φ₂ M = ∑ p : n, ∑ q : n, ε φ₁ p q * φt φ₁ φ₂ (M p q) := rfl

end Z


theorem gam_single {Z : Type*} [Ring Z] [Algebra ℚ Z]
    {φ₁ : Matrix n n ℚ →ₐ[ℚ] Z}
    {φ₂ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ →ₐ[ℚ] Z} [Compat φ₁ φ₂]
    (p q : n) (r : R_35) : gam φ₁ φ₂ (single p q r) = ε φ₁ p q * φt φ₁ φ₂ r := by
  rw [gam_apply, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'; simp [Ne.symm hq']
  · simp
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun q' _ => ?_
    simp [Ne.symm hp']
  · simp

/-! ### The matrices `A`, `B` over `R_35` and the maps `β : A_l → M_n(R_35)` -/

/-- `A = [[s, t], [u, v]]`. -/
noncomputable def Am : Matrix (Fin 2) (Fin 2) R_35 := !![R_35.s, R_35.t; R_35.u, R_35.v]

/-- `B = [[w, x], [y, z]]`. -/
noncomputable def Bm : Matrix (Fin 2) (Fin 2) R_35 := !![R_35.w, R_35.x; R_35.y, R_35.z]

theorem Am_mul_Bm : Am * Bm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Am, Bm, Matrix.mul_apply, Fin.sum_univ_two] using R_35.rel11
  · simpa [Am, Bm, Matrix.mul_apply, Fin.sum_univ_two] using R_35.rel12
  · simpa [Am, Bm, Matrix.mul_apply, Fin.sum_univ_two] using R_35.rel21
  · simpa [Am, Bm, Matrix.mul_apply, Fin.sum_univ_two] using R_35.rel22

theorem Am_mul_Bm' (X : Matrix (Fin 2) (Fin 2) R_35) : Am * (Bm * X) = X := by
  rw [← mul_assoc, Am_mul_Bm, one_mul]

/-- The matrix units of the `M₂(ℚ)` factor inside `M_n(R_35)`. -/
noncomputable def u2 (i j : Fin 2) : Matrix n n R_35 :=
  ![![fromBlocks (Bm * Am) 0 0 0, fromBlocks 0 Bm 0 0],
    ![fromBlocks 0 0 Am 0, fromBlocks 0 0 0 1]] i j

/-- The idempotent of the `ℚ` factor: `[1 - BA, 0; 0, 0]`. -/
noncomputable def v1 (_ _ : Fin 1) : Matrix n n R_35 := fromBlocks (1 - Bm * Am) 0 0 0

theorem isSys_u2 : MatrixUnits.IsSys u2 := by
  intro i j j' l
  fin_cases i <;> fin_cases j <;> fin_cases j' <;> fin_cases l <;>
    simp [u2, fromBlocks_multiply, mul_assoc, Am_mul_Bm', Am_mul_Bm]

theorem isSys_v1 : MatrixUnits.IsSys v1 := by
  intro i j j' l
  fin_cases i; fin_cases j; fin_cases j'; fin_cases l
  simp [v1, fromBlocks_multiply, sub_mul, mul_sub, mul_assoc, Am_mul_Bm']

theorem uv_cross (i j : Fin 2) (i' l : Fin 1) : u2 i j * v1 i' l = 0 := by
  fin_cases i <;> fin_cases j <;> simp [u2, v1, fromBlocks_multiply, mul_sub, mul_assoc, Am_mul_Bm']

theorem vu_cross (i j : Fin 1) (i' l : Fin 2) : v1 i j * u2 i' l = 0 := by
  fin_cases i' <;> fin_cases l <;>
    simp [u2, v1, fromBlocks_multiply, sub_mul, mul_assoc, Am_mul_Bm', Am_mul_Bm]

theorem uv_sum : ∑ i, u2 i i + ∑ i, v1 i i = 1 := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, u2, v1]
  simp [fromBlocks_add, ← fromBlocks_one]

/-- `β : A_l → M_n(R_35)`. -/
noncomputable def β : (l : Bool) → A l →ₐ[ℚ] Matrix n n R_35
  | false => (Algebra.ofId ℚ R_35).mapMatrix
  | true => MatrixUnits.algHomProd isSys_u2 isSys_v1 uv_cross vu_cross uv_sum

/-- `R₀ = ℚ²`: the two block idempotents of `M_n(R_35)`. -/
noncomputable def ES (i : Fin 2) : Matrix n n R_35 := ![fromBlocks 1 0 0 0, fromBlocks 0 0 0 1] i

theorem β_true_fst (i j : Fin 2) : β true (single i j 1, 0) = u2 i j :=
  MatrixUnits.algHomProd_fst isSys_u2 isSys_v1 uv_cross vu_cross uv_sum i j

theorem β_true_snd : β true (0, single 0 0 1) = v1 0 0 :=
  MatrixUnits.algHomProd_snd isSys_u2 isSys_v1 uv_cross vu_cross uv_sum 0 0

theorem hE (l : Bool) (i : Fin 2) : β l (B l (.inl i)) = ES i := by
  rw [B_apply]
  cases l
  · change (Algebra.ofId ℚ R_35).mapMatrix (vec false (.inl i)) = ES i
    ext p q
    fin_cases i <;> rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;>
      fin_cases q <;> simp [vec, Pe, Pf, ES]
  · fin_cases i
    · change β true ((single 0 0 1, 1)) = ES 0
      have e : ((single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ), (1 : Matrix (Fin 1) (Fin 1) ℚ)) =
          (single 0 0 1, 0) + (0, single 0 0 1) := by
        ext i j <;> fin_cases i <;> fin_cases j <;> simp
      rw [e, map_add, β_true_fst, β_true_snd]
      simp [u2, v1, ES, fromBlocks_add]
    · change β true ((single 1 1 1, 0)) = ES 1
      rw [β_true_fst]
      rfl

/-! ### The representation `γ : M_n(R_35) → End_ℚ N` -/

/-- Bergman's module. -/
abbrev NN : Type := CoprodWords.NF.N alph ℚ

/-- `ρ_{A₁}`. -/
noncomputable abbrev rho1 : Matrix n n ℚ →ₐ[ℚ] Module.End ℚ NN := CoprodWords.NF.rho H false

/-- `ρ_{A₂}`. -/
noncomputable abbrev rho2 : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ →ₐ[ℚ]
    Module.End ℚ NN := CoprodWords.NF.rho H true

instance compat : Compat rho1 rho2 where
  hPe := by
    have := CoprodWords.NF.rho_inl_eq H false true 0
    change rho1 (B false (.inl 0)) = rho2 (B true (.inl 0)) at this
    rw [B_apply, B_apply] at this
    exact this
  hPf := by
    have := CoprodWords.NF.rho_inl_eq H false true 1
    change rho1 (B false (.inl 1)) = rho2 (B true (.inl 1)) at this
    rw [B_apply, B_apply] at this
    exact this

/-- `γ`. -/
noncomputable abbrev γ : Matrix n n R_35 →ₐ[ℚ] Module.End ℚ NN := gam rho1 rho2

theorem φt_Am (i j : Fin 2) : φt rho1 rho2 (Am i j) = spread rho1 (Aent rho1 rho2 i j) := by
  fin_cases i <;> fin_cases j
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 0
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 1
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 2
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 3

theorem φt_Bm (i j : Fin 2) : φt rho1 rho2 (Bm i j) = spread rho1 (Bent rho1 rho2 i j) := by
  fin_cases i <;> fin_cases j
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 4
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 5
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 6
  · exact φt_g (φ₁ := rho1) (φ₂ := rho2) 7

theorem fromBlocks_A_eq : (fromBlocks 0 0 Am 0 : Matrix n n R_35) =
    ∑ i : Fin 2, ∑ j : Fin 2, single (.inr i) (.inl j) (Am i j) := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_two]

theorem fromBlocks_B_eq : (fromBlocks 0 Bm 0 0 : Matrix n n R_35) =
    ∑ j : Fin 2, ∑ k : Fin 2, single (.inl j) (.inr k) (Bm j k) := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_two]

theorem γ_E10 : γ (u2 1 0) = rho2 (single 1 0 1, 0) := by
  have h : ∀ i j : Fin 2, ε rho1 (.inr i) (.inl j) * spread rho1 (Aent rho1 rho2 i j) =
      ε rho1 (.inr i) (.inr i) * F10 rho2 * ε rho1 (.inl j) (.inl j) := by
    intro i j
    rw [ε_mul_spread, Aent]
    simp only [mul_assoc, ε_mul_ε', ε_mul_ε, ite_true]
  change γ (fromBlocks 0 0 Am 0) = _
  rw [fromBlocks_A_eq]
  simp only [γ, map_sum]
  simp only [gam_single, φt_Am, h]
  simp only [Fin.sum_univ_two]
  have e1 := sum_εf (φ₁ := rho1) (φ₂ := rho2)
  have e2 := sum_εe (φ₁ := rho1) (φ₂ := rho2)
  have : (ε rho1 (.inr 0) (.inr 0) + ε rho1 (.inr 1) (.inr 1)) * F10 rho2 *
      (ε rho1 (.inl 0) (.inl 0) + ε rho1 (.inl 1) (.inl 1)) = rho2 (single 1 0 1, 0) := by
    rw [e1, e2, F10, ← map_mul, ← map_mul]
    congr 1
    ext i j <;> fin_cases i <;> fin_cases j <;> simp
  rw [← this]
  noncomm_ring

theorem γ_E01 : γ (u2 0 1) = rho2 (single 0 1 1, 0) := by
  have h : ∀ j k : Fin 2, ε rho1 (.inl j) (.inr k) * spread rho1 (Bent rho1 rho2 j k) =
      ε rho1 (.inl j) (.inl j) * F01 rho2 * ε rho1 (.inr k) (.inr k) := by
    intro j k
    rw [ε_mul_spread, Bent]
    simp only [mul_assoc, ε_mul_ε', ε_mul_ε, ite_true]
  change γ (fromBlocks 0 Bm 0 0) = _
  rw [fromBlocks_B_eq]
  simp only [γ, map_sum]
  simp only [gam_single, φt_Bm, h]
  simp only [Fin.sum_univ_two]
  have e1 := sum_εf (φ₁ := rho1) (φ₂ := rho2)
  have e2 := sum_εe (φ₁ := rho1) (φ₂ := rho2)
  have : (ε rho1 (.inl 0) (.inl 0) + ε rho1 (.inl 1) (.inl 1)) * F01 rho2 *
      (ε rho1 (.inr 0) (.inr 0) + ε rho1 (.inr 1) (.inr 1)) = rho2 (single 0 1 1, 0) := by
    rw [e1, e2, F01, ← map_mul, ← map_mul]
    congr 1
    ext i j <;> fin_cases i <;> fin_cases j <;> simp
  rw [← this]
  noncomm_ring

theorem hγ (l : Bool) (a : A l) : γ (β l a) = CoprodWords.NF.rho H l a := by
  cases l
  · have : (γ.comp (β false) : Matrix n n ℚ →ₐ[ℚ] _) = rho1 := by
      refine MatrixUnits.algHom_ext (f := γ.comp (β false)) (g := rho1) fun p q => ?_
      rw [AlgHom.comp_apply]
      change γ ((Algebra.ofId ℚ R_35).mapMatrix (single p q 1)) = _
      rw [AlgHom.mapMatrix_apply, Matrix.map_single, map_one, gam_single, map_one, mul_one]
      rfl
    exact DFunLike.congr_fun this a
  · have hf : ∀ x y : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 1) (Fin 1) ℚ,
        γ.comp (β true) (x * y) = γ.comp (β true) x * γ.comp (β true) y := fun x y => map_mul _ x y
    have h10 : γ.comp (β true) (single 1 0 1, 0) = rho2 (single 1 0 1, 0) := by
      rw [AlgHom.comp_apply, β_true_fst, γ_E10]
    have h01 : γ.comp (β true) (single 0 1 1, 0) = rho2 (single 0 1 1, 0) := by
      rw [AlgHom.comp_apply, β_true_fst, γ_E01]
    have e00 : ((single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ), (0 : Matrix (Fin 1) (Fin 1) ℚ)) =
        (single 0 1 1, 0) * (single 1 0 1, 0) := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
    have e11 : ((single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ), (0 : Matrix (Fin 1) (Fin 1) ℚ)) =
        (single 1 0 1, 0) * (single 0 1 1, 0) := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
    have h00 : γ.comp (β true) (single 0 0 1, 0) = rho2 (single 0 0 1, 0) := by
      rw [e00, map_mul, map_mul, h10, h01]
    have h11 : γ.comp (β true) (single 1 1 1, 0) = rho2 (single 1 1 1, 0) := by
      rw [e11, map_mul, map_mul, h10, h01]
    have esnd : ((0 : Matrix (Fin 2) (Fin 2) ℚ), (single 0 0 1 : Matrix (Fin 1) (Fin 1) ℚ)) =
        1 - (single 0 0 1, 0) - (single 1 1 1, 0) := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
    have : (γ.comp (β true) : _ →ₐ[ℚ] _) = rho2 := by
      refine MatrixUnits.algHom_ext_prod (f := γ.comp (β true)) (g := rho2) (fun i j => ?_)
        (fun i j => ?_)
      · fin_cases i <;> fin_cases j
        exacts [h00, h01, h10, h11]
      · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, esnd, map_sub, map_sub, map_sub, map_sub, map_one, map_one, h00, h11]
    exact DFunLike.congr_fun this a

/-! ### Generation -/

theorem hgen : Algebra.adjoin ℚ (⋃ l, Set.range (β l)) = ⊤ := by
  set Ad := Algebra.adjoin ℚ (⋃ l, Set.range (β l))
  have hr : ∀ l a, β l a ∈ Ad := fun l a =>
    Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, a, rfl⟩)
  have hs : ∀ p q : n, single p q (1 : R_35) ∈ Ad := fun p q => by
    have := hr false (single p q 1)
    change (Algebra.ofId ℚ R_35).mapMatrix (single p q 1) ∈ Ad at this
    rwa [AlgHom.mapMatrix_apply, Matrix.map_single, map_one] at this
  have hA : ∀ i j, single o o (Am i j) ∈ Ad := fun i j => by
    have h := mul_mem (mul_mem (hs o (.inr i)) (hr true (single 1 0 1, 0))) (hs (.inl j) o)
    rw [β_true_fst] at h
    change single o (.inr i) 1 * fromBlocks 0 0 Am 0 * single (.inl j) o 1 ∈ Ad at h
    rwa [single_mul_mul_single, one_mul, mul_one, fromBlocks_apply₂₁] at h
  have hB : ∀ j k, single o o (Bm j k) ∈ Ad := fun j k => by
    have h := mul_mem (mul_mem (hs o (.inl j)) (hr true (single 0 1 1, 0))) (hs (.inr k) o)
    rw [β_true_fst] at h
    change single o (.inl j) 1 * fromBlocks 0 Bm 0 0 * single (.inr k) o 1 ∈ Ad at h
    rwa [single_mul_mul_single, one_mul, mul_one, fromBlocks_apply₁₂] at h
  have hT : ∀ r : R_35, single o o r ∈ Ad := by
    intro r
    obtain ⟨f, rfl⟩ := R_35.mk_surjective r
    induction f using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← Matrix.smul_single]
      exact Subalgebra.smul_mem _ (hs o o) c
    | grade1 i =>
      fin_cases i
      · exact hA 0 0
      · exact hA 0 1
      · exact hA 1 0
      · exact hA 1 1
      · exact hB 0 0
      · exact hB 0 1
      · exact hB 1 0
      · exact hB 1 1
    | mul a b ha hb =>
      have e : single o o (R_35.mk a * R_35.mk b) =
          single o o (R_35.mk a) * single o o (R_35.mk b) := by
        rw [single_mul_single_same]
      rw [map_mul, e]
      exact mul_mem ha hb
    | add a b ha hb =>
      rw [map_add, single_add]
      exact add_mem ha hb
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun p _ => Subalgebra.sum_mem _ fun q _ => ?_
  have : single p q (M p q) = single p o 1 * single o o (M p q) * single o q 1 := by
    rw [single_mul_mul_single, one_mul, mul_one, single_apply_same]
  rw [this]
  exact mul_mem (mul_mem (hs p o) (hT _)) (hs o q)

/-- **`M_n(R_35)` is left hereditary**: every left ideal is projective. -/
theorem projective_ideal (L : Submodule (Matrix n n R_35) (Matrix n n R_35)) :
    Module.Projective (Matrix n n R_35) L :=
  CoprodWords.NF.projective_ideal H β ES hE γ hγ hgen (fun l => isSemisimpleRing_A l) L

end R_35.Cop




end DartLean
