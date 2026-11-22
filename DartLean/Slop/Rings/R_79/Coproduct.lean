module

public import DartLean.Slop.Rings.R_79.Def
public import DartLean.Slop.Rings.R_79.CoproductCoherent
public import DartLean.Slop.Matrix.MatrixUnitsCorner

@[expose] public section

/-! # `M₅(R_79)` is the coproduct `M₅(ℤ) *_{ℤ×ℤ} M₂(ℤ)`

G. M. Bergman, *Coproducts and some universal ring constructions*, Trans. Amer. Math. Soc. **200**
(1974) 33–88: a ring receiving `M₅(ℤ)` (with `ℤ × ℤ → M₅(ℤ)` the block idempotents
`e = E₀₀ + E₁₁`, `f = E₂₂ + E₃₃ + E₄₄`) and `M₂(ℤ)` (with `ℤ × ℤ` the diagonal) compatibly is
`M₅(T')` with a `2 × 3` matrix `A` and a `3 × 2` matrix `B` over `T'` with `AB = I₂`, `BA = I₃`;
so the coproduct is `M₅(V_{2,3}) = M₅(R_79)`.

Here we index `5 = 2 + 3` (`n5 = Fin 2 ⊕ Fin 3`) and exhibit Bergman's monomial `ℤ`-basis of
`S = M_{n5}(R_79)` with `CoprodWords.NF.basisOfRep`: the factor maps `β`, Bergman's
representation `γ` of `S` (built from the corner of `End(N)` at `ρ(E₀₀)`, `MatUnits.Γ`), and
generation.  The result is a `R_79.Str` on `S`, hence `S` is left coherent.
-/

namespace DartLean

namespace R_79.Coprod

open CoprodWords Matrix

/-- The index set `5 = 2 + 3`. -/
abbrev n5 : Type := Fin 2 ⊕ Fin 3

/-- The block of an index. -/
def blk : n5 → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The block idempotents `e = eps 0`, `f = eps 1` of `M₅(ℤ)`. -/
def eps (i : Fin 2) : Matrix n5 n5 ℤ := diagonal fun p => if blk p = i then 1 else 0

theorem eps_mul_single (i : Fin 2) (p q : n5) :
    eps i * single p q (1 : ℤ) = if i = blk p then single p q 1 else 0 := by
  ext a b
  rw [eps, diagonal_mul]
  by_cases h : i = blk p
  · rw [ite_eq_left h]
    by_cases ha : a = p
    · subst ha; simp [h]
    · simp [Ne.symm ha]
  · rw [ite_eq_right h]
    by_cases ha : a = p
    · subst ha; simp [Ne.symm h]
    · simp [Ne.symm ha]

theorem single_mul_eps (i : Fin 2) (p q : n5) :
    single p q (1 : ℤ) * eps i = if i = blk q then single p q 1 else 0 := by
  ext a b
  rw [eps, mul_diagonal]
  by_cases h : i = blk q
  · rw [ite_eq_left h]
    by_cases hb : b = q
    · subst hb; simp [h]
    · simp [Ne.symm hb]
  · rw [ite_eq_right h]
    by_cases hb : b = q
    · subst hb; simp [Ne.symm h]
    · simp [Ne.symm hb]

theorem eps_mul_eps (i j : Fin 2) : eps i * eps j = if i = j then eps j else 0 := by
  rw [eps, eps, diagonal_mul_diagonal]
  split_ifs with h
  · subst h; congr 1; funext p; split_ifs <;> simp
  · rw [← diagonal_zero]; congr 1; funext p
    split_ifs with h1 h2 <;> simp_all

theorem eps_add_eps : eps 0 + eps 1 = 1 := by
  rw [eps, eps, diagonal_add, ← diagonal_one]
  congr 1; funext p
  rcases p with p | p <;> simp [blk]

theorem eps_zero : eps 0 = single (.inl 0) (.inl 0) 1 + single (.inl 1) (.inl 1) 1 := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [eps, blk]

theorem eps_one : eps 1 = single (.inr 0) (.inr 0) 1 + single (.inr 1) (.inr 1) 1 +
    single (.inr 2) (.inr 2) (1 : ℤ) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [eps, blk]

/-- The `M₅`-letters: the matrix units other than `E₁₁`, `E₄₄`. -/
abbrev X5 : Type := {pq : n5 × n5 // pq ≠ (.inl 1, .inl 1) ∧ pq ≠ (.inr 2, .inr 2)}

/-- The homogeneous basis family of `M₅(ℤ)`. -/
def v5 : Fin 2 ⊕ X5 → Matrix n5 n5 ℤ := Sum.elim eps fun x => single x.val.1 x.val.2 1

theorem card5 : Fintype.card (Fin 2 ⊕ X5) = Fintype.card (n5 × n5) := by decide

theorem span5 : ⊤ ≤ Submodule.span ℤ (Set.range v5) := by
  rw [← (Matrix.stdBasis ℤ n5 n5).span_eq, Submodule.span_le]
  rintro _ ⟨⟨p, q⟩, rfl⟩
  rw [SetLike.mem_coe, Matrix.stdBasis_eq_single]
  have hmem : ∀ x : X5, single x.val.1 x.val.2 (1 : ℤ) ∈ Submodule.span ℤ (Set.range v5) :=
    fun x => Submodule.subset_span ⟨.inr x, rfl⟩
  have he : ∀ i, eps i ∈ Submodule.span ℤ (Set.range v5) :=
    fun i => Submodule.subset_span ⟨.inl i, rfl⟩
  by_cases h1 : (p, q) = (.inl 1, .inl 1)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    have : single (.inl 1) (.inl 1) (1 : ℤ) = eps 0 - single (.inl 0) (.inl 0) 1 := by
      rw [eps_zero]; abel
    rw [this]
    exact sub_mem (he 0) (hmem ⟨(.inl 0, .inl 0), by decide⟩)
  by_cases h2 : (p, q) = (.inr 2, .inr 2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
    have : single (.inr 2) (.inr 2) (1 : ℤ) =
        eps 1 - single (.inr 0) (.inr 0) 1 - single (.inr 1) (.inr 1) 1 := by
      rw [eps_one]; abel
    rw [this]
    exact sub_mem (sub_mem (he 1) (hmem ⟨(.inr 0, .inr 0), by decide⟩))
      (hmem ⟨(.inr 1, .inr 1), by decide⟩)
  exact hmem ⟨(p, q), h1, h2⟩

/-- The homogeneous basis family of `M₂(ℤ)`. -/
def v2 : Fin 2 ⊕ Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  Sum.elim (fun i => single i i 1) fun j => single j (1 - j) 1

theorem card2 : Fintype.card (Fin 2 ⊕ Fin 2) = Fintype.card (Fin 2 × Fin 2) := by decide

theorem span2 : ⊤ ≤ Submodule.span ℤ (Set.range v2) := by
  rw [← (Matrix.stdBasis ℤ (Fin 2) (Fin 2)).span_eq, Submodule.span_le]
  rintro _ ⟨⟨p, q⟩, rfl⟩
  rw [SetLike.mem_coe, Matrix.stdBasis_eq_single]
  fin_cases p <;> fin_cases q
  · exact Submodule.subset_span ⟨.inl 0, rfl⟩
  · exact Submodule.subset_span ⟨.inr 0, rfl⟩
  · exact Submodule.subset_span ⟨.inr 1, rfl⟩
  · exact Submodule.subset_span ⟨.inl 1, rfl⟩

/-! ### The alphabet and the factors -/

/-- Letters: `M₅`-letters and the two off-diagonal units `E₀₁`, `E₁₀` of `M₂`. -/
abbrev X : Type := X5 ⊕ Fin 2

/-- The letter data (factor `true` = `M₅(ℤ)`, `false` = `M₂(ℤ)`). -/
def α : Alph (Fin 2) Bool X where
  fac := Sum.elim (fun _ => true) fun _ => false
  src := Sum.elim (fun x => blk x.val.1) fun j => j
  tgt := Sum.elim (fun x => blk x.val.2) fun j => 1 - j

/-- The two factors. -/
abbrev Fac : Bool → Type
  | true => Matrix n5 n5 ℤ
  | false => Matrix (Fin 2) (Fin 2) ℤ

instance instRingFac : ∀ l, Ring (Fac l)
  | true => inferInstanceAs (Ring (Matrix n5 n5 ℤ))
  | false => inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) ℤ))

instance instAlgebraFac : ∀ l, Algebra ℤ (Fac l)
  | true => inferInstanceAs (Algebra ℤ (Matrix n5 n5 ℤ))
  | false => inferInstanceAs (Algebra ℤ (Matrix (Fin 2) (Fin 2) ℤ))

/-- `M₅`-letters as letters of factor `true`. -/
def eT : X5 ≃ {x : X // α.fac x = true} where
  toFun y := ⟨.inl y, rfl⟩
  invFun x := match x with
    | ⟨.inl y, _⟩ => y
    | ⟨.inr _, h⟩ => absurd h (by simp [α])
  left_inv y := rfl
  right_inv x := by
    obtain ⟨x | x, h⟩ := x
    · rfl
    · exact absurd h (by simp [α])

/-- `M₂`-letters as letters of factor `false`. -/
def eF : Fin 2 ≃ {x : X // α.fac x = false} where
  toFun y := ⟨.inr y, rfl⟩
  invFun x := match x with
    | ⟨.inr y, _⟩ => y
    | ⟨.inl _, h⟩ => absurd h (by simp [α])
  left_inv y := rfl
  right_inv x := by
    obtain ⟨x | x, h⟩ := x
    · exact absurd h (by simp [α])
    · rfl

/-- The homogeneous bases of the factors. -/
noncomputable def Bf : ∀ l, @Module.Basis (NF.BIdx α l) ℤ (Fac l) _ _ (instAlgebraFac l).toModule
  | true => (MatUnits.basisOfSpanCard (Matrix.stdBasis ℤ n5 n5) v5 card5 span5).reindex
      (Equiv.sumCongr (Equiv.refl _) eT)
  | false => (MatUnits.basisOfSpanCard (Matrix.stdBasis ℤ (Fin 2) (Fin 2)) v2 card2 span2).reindex
      (Equiv.sumCongr (Equiv.refl _) eF)

theorem Bf_true_inl (i : Fin 2) : Bf true (.inl i) = eps i := by
  simp [Bf, MatUnits.basisOfSpanCard_apply, v5]

theorem Bf_true_inr (y : X5) : Bf true (.inr ⟨.inl y, rfl⟩) = single y.val.1 y.val.2 1 := by
  simp [Bf, MatUnits.basisOfSpanCard_apply, v5, eT]

theorem Bf_false_inl (i : Fin 2) : Bf false (.inl i) = single i i 1 := by
  simp [Bf, MatUnits.basisOfSpanCard_apply, v2]

theorem Bf_false_inr (j : Fin 2) : Bf false (.inr ⟨.inr j, rfl⟩) = single j (1 - j) 1 := by
  simp [Bf, MatUnits.basisOfSpanCard_apply, v2, eF]

theorem single2_mul (a b c d : Fin 2) :
    single a b (1 : ℤ) * single c d 1 = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h; rw [single_mul_single_same, mul_one]
  · exact single_mul_single_of_ne (h := h) ..

/-- The homogeneous bases. -/
noncomputable def H : NF.HomBasis α ℤ Fac where
  B := Bf
  inl_mul := by
    intro l i τ
    cases l with
    | true =>
      rcases τ with j | ⟨y | y, hy⟩
      · rw [Bf_true_inl, Bf_true_inl, eps_mul_eps]; rfl
      · rw [Bf_true_inl, Bf_true_inr, eps_mul_single]; rfl
      · exact absurd hy (by simp [α])
    | false =>
      rcases τ with j | ⟨y | y, hy⟩
      · rw [Bf_false_inl, Bf_false_inl, single2_mul]
        split_ifs with h <;> simp_all
      · exact absurd hy (by simp [α])
      · rw [Bf_false_inl, Bf_false_inr, single2_mul]
        change _ = if i = y then _ else _
        split_ifs with h <;> simp_all
  mul_inl := by
    intro l j τ
    cases l with
    | true =>
      rcases τ with i | ⟨y | y, hy⟩
      · rw [Bf_true_inl, Bf_true_inl, eps_mul_eps]
        change _ = if j = i then _ else _
        split_ifs with h1 h2 h2 <;> simp_all
      · rw [Bf_true_inl, Bf_true_inr, single_mul_eps]; rfl
      · exact absurd hy (by simp [α])
    | false =>
      rcases τ with i | ⟨y | y, hy⟩
      · rw [Bf_false_inl, Bf_false_inl, single2_mul]
        change _ = if j = i then _ else _
        split_ifs with h1 h2 h2 <;> simp_all
      · exact absurd hy (by simp [α])
      · rw [Bf_false_inr, Bf_false_inl, single2_mul]
        change _ = if j = 1 - y then _ else _
        split_ifs with h1 h2 h2 <;> simp_all
  sum_inl := by
    intro l
    cases l with
    | true => rw [Fin.sum_univ_two, Bf_true_inl, Bf_true_inl]; exact eps_add_eps
    | false =>
      rw [Fin.sum_univ_two, Bf_false_inl, Bf_false_inl]
      ext a b; fin_cases a <;> fin_cases b <;> simp

/-! ### The factor maps into `S = M₅(R_79)` -/

/-- The ring `S = M₅(R_79)`. -/
abbrev S : Type := Matrix n5 n5 R_79

/-- `e`, `s = [0 A; 0 0]`, `t = [0 0; B 0]`, `f` in `S`. -/
def eS : S := fromBlocks 1 0 0 0
/-- `s`. -/
def sS : S := fromBlocks 0 A_79 0 0
/-- `t`. -/
def tS : S := fromBlocks 0 0 B_79 0
/-- `f`. -/
def fS : S := fromBlocks 0 0 0 1

/-- The factor map `M₅(ℤ) → S`. -/
noncomputable def β5 : Matrix n5 n5 ℤ →ₐ[ℤ] S := (Algebra.ofId ℤ R_79).mapMatrix

theorem β5_eps0 : β5 (eps 0) = eS := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;>
    simp [β5, eS, eps, blk, diagonal_apply, fromBlocks, Matrix.one_apply]

theorem β5_eps1 : β5 (eps 1) = fS := by
  ext p q
  rcases p with p | p <;> rcases q with q | q <;>
    simp [β5, fS, eps, blk, diagonal_apply, fromBlocks, Matrix.one_apply]

/-- The `M₂` matrix units in `S`. -/
def uS : Fin 2 → Fin 2 → S := ![![eS, sS], ![tS, fS]]

theorem uS_sys : MatUnits.IsSys uS := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [uS, eS, sS, tS, fS, fromBlocks_multiply, A_mul_B_79, B_mul_A_79]

theorem uS_sum : ∑ i, uS i i = 1 := by
  simp [uS, Fin.sum_univ_two, eS, fS, fromBlocks_add, fromBlocks_one]

/-- The factor map `M₂(ℤ) → S`. -/
noncomputable def β2 : Matrix (Fin 2) (Fin 2) ℤ →ₐ[ℤ] S := MatUnits.algHom uS_sys uS_sum

/-- The factor maps. -/
noncomputable def β : ∀ l, Fac l →ₐ[ℤ] S
  | true => β5
  | false => β2

/-- The idempotents `e`, `f` of `S`. -/
noncomputable def E (i : Fin 2) : S := β5 (eps i)

theorem hE : ∀ l i, β l (H.B l (.inl i)) = E i := by
  intro l i
  cases l with
  | true => exact congrArg β5 (Bf_true_inl i)
  | false =>
    change β2 (Bf false (.inl i)) = β5 (eps i)
    rw [Bf_false_inl, β2, MatUnits.algHom_single]
    fin_cases i
    · exact β5_eps0.symm
    · exact β5_eps1.symm

/-! ### Bergman's representation `γ : S → End(N)` -/

/-- `End_ℤ(N)`, `N` Bergman's module. -/
abbrev P : Type := Module.End ℤ (NF.N α ℤ)

/-- The factor representations. -/
noncomputable abbrev ρ (l : Bool) : Fac l →ₐ[ℤ] P := NF.rho H l

/-- The `M₅` matrix units in `End(N)`. -/
noncomputable def u (p q : n5) : P := ρ true (single p q 1)

/-- The `M₂` matrix units in `End(N)`. -/
noncomputable def r2 (a b : Fin 2) : P := ρ false (single a b 1)

theorem single_mul_single' {m : Type*} [DecidableEq m] [Fintype m] (a b c d : m) :
    single a b (1 : ℤ) * single c d (1 : ℤ) = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h; rw [single_mul_single_same, mul_one]
  · exact single_mul_single_of_ne (h := h) ..

theorem hu : MatUnits.IsSys u := by
  intro a b c d
  rw [u, u, ← map_mul]
  change ρ true (single a b (1 : ℤ) * single c d 1) = _
  rw [single_mul_single']
  split_ifs <;> simp [u]

theorem hu1 : ∑ p, u p p = 1 := by
  rw [show (∑ p, u p p) = ρ true (∑ p, single p p (1 : ℤ)) by simp [u], sum_single_one, map_one]

theorem r2_mul (a b c d : Fin 2) : r2 a b * r2 c d = if b = c then r2 a d else 0 := by
  rw [r2, r2, ← map_mul]
  change ρ false (single a b (1 : ℤ) * single c d 1) = _
  rw [single_mul_single']
  split_ifs <;> simp [r2]

theorem ρ_eps (i : Fin 2) : ρ true (eps i) = r2 i i := by
  have := NF.rho_inl_eq H true false i
  change ρ true (Bf true (.inl i)) = ρ false (Bf false (.inl i)) at this
  rw [Bf_true_inl, Bf_false_inl] at this
  exact this

theorem r2_00 : r2 0 0 = ∑ i : Fin 2, u (.inl i) (.inl i) := by
  rw [← ρ_eps, eps_zero, map_add, Fin.sum_univ_two]; rfl

theorem r2_11 : r2 1 1 = ∑ j : Fin 3, u (.inr j) (.inr j) := by
  rw [← ρ_eps, eps_one, map_add, map_add, Fin.sum_univ_three]; rfl

/-- The base point `p₀ = 0`. -/
abbrev p0 : n5 := .inl 0

theorem sum_mid_inr (x y z : P) :
    ∑ j : Fin 3, (x * u (.inr j) p0) * (u p0 (.inr j) * y * z) = x * r2 1 1 * y * z := by
  rw [r2_11, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (x * u (.inr j) p0) * (u p0 (.inr j) * y * z) =
    x * (u (.inr j) p0 * u p0 (.inr j)) * y * z by noncomm_ring, hu, ite_eq_left rfl]

theorem sum_mid_inl (x y z : P) :
    ∑ i : Fin 2, (x * u (.inl i) p0) * (u p0 (.inl i) * y * z) = x * r2 0 0 * y * z := by
  rw [r2_00, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (x * u (.inl i) p0) * (u p0 (.inl i) * y * z) =
    x * (u (.inl i) p0 * u p0 (.inl i)) * y * z by noncomm_ring, hu, ite_eq_left rfl]

theorem u_mul_r2_00 (p : n5) (i : Fin 2) : u p (.inl i) * r2 0 0 = u p (.inl i) := by
  rw [r2_00, Finset.mul_sum, Fin.sum_univ_two, hu, hu]
  fin_cases i <;> simp

theorem u_mul_r2_11 (p : n5) (j : Fin 3) : u p (.inr j) * r2 1 1 = u p (.inr j) := by
  rw [r2_11, Finset.mul_sum, Fin.sum_univ_three, hu, hu, hu]
  fin_cases j <;> simp

theorem r2_00_mul_u (q : n5) (i : Fin 2) : r2 0 0 * u (.inl i) q = u (.inl i) q := by
  rw [r2_00, Finset.sum_mul, Fin.sum_univ_two, hu, hu]
  fin_cases i <;> simp

theorem r2_11_mul_u (q : n5) (j : Fin 3) : r2 1 1 * u (.inr j) q = u (.inr j) q := by
  rw [r2_11, Finset.sum_mul, Fin.sum_univ_three, hu, hu, hu]
  fin_cases j <;> simp

/-- The generators of `R_79` in the corner `u₀₀ End(N) u₀₀`. -/
noncomputable def gen : Gen_79 → (MatUnits.idem hu p0).Corner
  | .inl (i, j) => MatUnits.cor hu p0 (.inl i) (.inr j) (r2 0 1)
  | .inr (j, i) => MatUnits.cor hu p0 (.inr j) (.inl i) (r2 1 0)

/-- The free algebra map. -/
noncomputable def φ0 : F_79 →ₐ[ℤ] (MatUnits.idem hu p0).Corner := FreeAlgebra.lift ℤ gen

theorem φ0_rel : ∀ ⦃x y : F_79⦄, Rel_79 x y →
    (φ0 : F_79 →+* (MatUnits.idem hu p0).Corner) x = (φ0 : F_79 →+* _) y := by
  rintro _ _ (⟨i, k⟩ | ⟨j, j'⟩)
  · apply Subtype.ext
    simp only [Matrix.mul_apply, A_free, B_free, map_sum, map_mul, AlgHom.coe_toRingHom, φ0,
      FreeAlgebra.lift_ι_apply, gen]
    rw [MatUnits.val_sum hu p0]
    simp only [MatUnits.val_mul hu p0, MatUnits.cor_val]
    rw [sum_mid_inr, mul_assoc (u p0 (.inl i)) (r2 0 1), r2_mul, ite_eq_left rfl,
      mul_assoc (u p0 (.inl i)) (r2 0 1), r2_mul, ite_eq_left rfl, u_mul_r2_00, hu]
    by_cases hik : i = k
    · subst hik; simp [MatUnits.val_one hu p0]
    · rw [ite_eq_right (fun h => hik (Sum.inl_injective h)), one_apply_ne hik, map_zero]; rfl
  · apply Subtype.ext
    simp only [Matrix.mul_apply, A_free, B_free, map_sum, map_mul, AlgHom.coe_toRingHom, φ0,
      FreeAlgebra.lift_ι_apply, gen]
    rw [MatUnits.val_sum hu p0]
    simp only [MatUnits.val_mul hu p0, MatUnits.cor_val]
    rw [sum_mid_inl, mul_assoc (u p0 (.inr j)) (r2 1 0), r2_mul, ite_eq_left rfl,
      mul_assoc (u p0 (.inr j)) (r2 1 0), r2_mul, ite_eq_left rfl, u_mul_r2_11, hu]
    by_cases hjj : j = j'
    · subst hjj; simp [MatUnits.val_one hu p0]
    · rw [ite_eq_right (fun h => hjj (Sum.inr_injective h)), one_apply_ne hjj, map_zero]; rfl

/-- `R_79 → u₀₀ End(N) u₀₀`. -/
noncomputable def φ : R_79 →+* (MatUnits.idem hu p0).Corner :=
  RingQuot.lift ⟨(φ0 : F_79 →+* _), φ0_rel⟩

theorem φ_A (i : Fin 2) (j : Fin 3) : (φ (A_79 i j)).val = u p0 (.inl i) * r2 0 1 * u (.inr j) p0 := by
  change (φ (π_79 (FreeAlgebra.ι ℤ (.inl (i, j))))).val = _
  rw [φ, π_79, RingQuot.lift_mkRingHom_apply]
  simp [φ0, gen, MatUnits.cor_val]

theorem φ_B (j : Fin 3) (i : Fin 2) : (φ (B_79 j i)).val = u p0 (.inr j) * r2 1 0 * u (.inl i) p0 := by
  change (φ (π_79 (FreeAlgebra.ι ℤ (.inr (j, i))))).val = _
  rw [φ, π_79, RingQuot.lift_mkRingHom_apply]
  simp [φ0, gen, MatUnits.cor_val]

/-- **Bergman's representation of `S`**. -/
noncomputable def γ : S →ₐ[ℤ] P := (MatUnits.Γ hu p0 hu1 φ).toIntAlgHom

theorem γ_apply (M : S) :
    γ M = ∑ p, ∑ q, u p p0 * (φ (M p q)).val * u p0 q := rfl

theorem γ_β5 (a : Matrix n5 n5 ℤ) : γ (β5 a) = ρ true a := by
  rw [γ_apply]
  have hρ : ρ true a = ∑ p, ∑ q, a p q • u p q := by
    conv_lhs => rw [matrix_eq_sum_single a]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [show single p q (a p q) = a p q • single p q (1 : ℤ) by
      rw [smul_single, smul_eq_mul, mul_one], map_zsmul]
    rfl
  rw [hρ]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have : (β5 a) p q = ((a p q : ℤ) : R_79) := by
    simp [β5, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, map_intCast, MatUnits.val_intCast hu p0, mul_smul_comm, smul_mul_assoc, hu,
    ite_eq_left rfl, hu, ite_eq_left rfl]

theorem γ_uS (i j : Fin 2) : γ (uS i j) = r2 i j := by
  fin_cases i <;> fin_cases j
  · change γ eS = r2 0 0
    rw [← β5_eps0, γ_β5, ρ_eps]
  · change γ sS = r2 0 1
    rw [γ_apply]
    simp only [Fintype.sum_sum_type, sS, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, MatUnits.val_zero hu p0,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, φ_A]
    have : ∀ (i : Fin 2) (j : Fin 3), u (.inl i) p0 * (u p0 (.inl i) * r2 0 1 * u (.inr j) p0) *
        u p0 (.inr j) = u (.inl i) (.inl i) * r2 0 1 * u (.inr j) (.inr j) := by
      intro i j
      rw [show u (.inl i) p0 * (u p0 (.inl i) * r2 0 1 * u (.inr j) p0) * u p0 (.inr j) =
        (u (.inl i) p0 * u p0 (.inl i)) * r2 0 1 * (u (.inr j) p0 * u p0 (.inr j)) by
          noncomm_ring, hu, hu, ite_eq_left rfl, ite_eq_left rfl]
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← r2_00, ← r2_11, r2_mul, ite_eq_left rfl, r2_mul, ite_eq_left rfl]
  · change γ tS = r2 1 0
    rw [γ_apply]
    simp only [Fintype.sum_sum_type, tS, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, MatUnits.val_zero hu p0,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, φ_B]
    have : ∀ (j : Fin 3) (i : Fin 2), u (.inr j) p0 * (u p0 (.inr j) * r2 1 0 * u (.inl i) p0) *
        u p0 (.inl i) = u (.inr j) (.inr j) * r2 1 0 * u (.inl i) (.inl i) := by
      intro j i
      rw [show u (.inr j) p0 * (u p0 (.inr j) * r2 1 0 * u (.inl i) p0) * u p0 (.inl i) =
        (u (.inr j) p0 * u p0 (.inr j)) * r2 1 0 * (u (.inl i) p0 * u p0 (.inl i)) by
          noncomm_ring, hu, hu, ite_eq_left rfl, ite_eq_left rfl]
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← r2_00, ← r2_11, r2_mul, ite_eq_left rfl, r2_mul, ite_eq_left rfl]
  · change γ fS = r2 1 1
    rw [← β5_eps1, γ_β5, ρ_eps]

theorem hγ : ∀ l a, γ (β l a) = NF.rho H l a := by
  intro l
  cases l with
  | true => exact γ_β5
  | false =>
    intro a
    change (γ.comp β2) a = ρ false a
    congr 1
    refine MatUnits.algHom_ext fun i j => ?_
    rw [AlgHom.comp_apply, β2, MatUnits.algHom_single, γ_uS]
    rfl

/-! ### Generation -/

/-- The subalgebra generated by the two factors. -/
noncomputable abbrev Ad : Subalgebra ℤ S := Algebra.adjoin ℤ (⋃ l, Set.range (β l))

theorem β_mem (l : Bool) (a : Fac l) : β l a ∈ Ad :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, a, rfl⟩)

theorem β5_mem (a : Matrix n5 n5 ℤ) : β5 a ∈ Ad := β_mem true a

theorem sS_mem : sS ∈ Ad := by
  have := β_mem false (single 0 1 1)
  change β2 (single 0 1 1) ∈ Ad at this
  rwa [β2, MatUnits.algHom_single] at this

theorem tS_mem : tS ∈ Ad := by
  have := β_mem false (single 1 0 1)
  change β2 (single 1 0 1) ∈ Ad at this
  rwa [β2, MatUnits.algHom_single] at this

theorem β5_single (p q : n5) : β5 (single p q 1) = single p q (1 : R_79) := by
  ext a b
  simp [β5, AlgHom.mapMatrix_apply, Matrix.map_apply, single_apply]

/-- The entries `r` with `r E₀₀ ∈ Ad`. -/
noncomputable def Q : Subring R_79 where
  carrier := {r | single p0 p0 r ∈ Ad}
  mul_mem' {a b} ha hb := by
    have := Subalgebra.mul_mem _ (show single p0 p0 a ∈ Ad from ha)
      (show single p0 p0 b ∈ Ad from hb)
    rwa [single_mul_single_same] at this
  one_mem' := by
    change single p0 p0 (1 : R_79) ∈ Ad
    rw [← β5_single]; exact β5_mem _
  add_mem' {a b} ha hb := by
    have := Subalgebra.add_mem _ (show single p0 p0 a ∈ Ad from ha)
      (show single p0 p0 b ∈ Ad from hb)
    rwa [← single_add] at this
  zero_mem' := by
    change single p0 p0 (0 : R_79) ∈ Ad
    rw [single_zero]; exact Subalgebra.zero_mem _
  neg_mem' {a} ha := by
    have := Subalgebra.neg_mem _ (show single p0 p0 a ∈ Ad from ha)
    rwa [single_neg] at this

theorem mem_Q_iff (r : R_79) : r ∈ Q ↔ single p0 p0 r ∈ Ad := Iff.rfl

theorem A_mem_Q (i : Fin 2) (j : Fin 3) : A_79 i j ∈ Q := by
  rw [mem_Q_iff]
  have h := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (β5_mem (single p0 (.inl i) 1)) sS_mem)
    (β5_mem (single (.inr j) p0 1))
  rwa [β5_single, β5_single, single_mul_mul_single, one_mul, mul_one, sS,
    fromBlocks_apply₁₂] at h

theorem B_mem_Q (j : Fin 3) (i : Fin 2) : B_79 j i ∈ Q := by
  rw [mem_Q_iff]
  have h := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (β5_mem (single p0 (.inr j) 1)) tS_mem)
    (β5_mem (single (.inl i) p0 1))
  rwa [β5_single, β5_single, single_mul_mul_single, one_mul, mul_one, tS,
    fromBlocks_apply₂₁] at h

theorem mem_Q (r : R_79) : r ∈ Q := by
  obtain ⟨f, rfl⟩ := π_79_surjective r
  induction f using FreeAlgebra.induction with
  | grade0 z =>
    rw [show π_79 (algebraMap ℤ F_79 z) = (z : R_79) by simp [π_79]]
    exact intCast_mem Q z
  | grade1 x =>
    rcases x with ⟨i, j⟩ | ⟨j, i⟩
    · exact A_mem_Q i j
    · exact B_mem_Q j i
  | mul a b ha hb => rw [map_mul]; exact Subring.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subring.add_mem _ ha hb

theorem hgen : Ad = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun p _ => Subalgebra.sum_mem _ fun q _ => ?_
  have h := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (β5_mem (single p p0 1)) ((mem_Q_iff _).1 (mem_Q (M p q))))
    (β5_mem (single p0 q 1))
  rwa [β5_single, β5_single, single_mul_mul_single, one_mul, mul_one] at h

/-! ### The coproduct structure on `S` -/

/-- The factors' `ℤ`-module structure is the one coming from the algebra structure. -/
local instance (priority := high) instModuleFac (l : Bool) : Module ℤ (Fac l) :=
  (instAlgebraFac l).toModule

/-- **Bergman's normal form for `S = M₅(R_79)`**: the alternating monomials are a `ℤ`-basis. -/
noncomputable def basS : Module.Basis α.Mono ℤ S := NF.basisOfRep H β E hE γ hγ hgen

theorem sum_E : ∑ i, E i = 1 := by
  rw [Fin.sum_univ_two, E, E, ← map_add, eps_add_eps, map_one]

/-- `S` as a coproduct over `ℤ × ℤ`. -/
noncomputable def str : R_79.Str α ℤ S where
  E := E
  lv := NF.lv H β
  bas := basS
  bas_eq u := NF.basisOfRep_apply H β E hE γ hγ hgen u
  E_mul_E := NF.E_mul_E H β E hE
  E_mul_lv := NF.E_mul_lv H β E hE
  lv_mul_E := NF.lv_mul_E H β E hE
  sum_E := sum_E
  A l := (β l).range
  A_eq l := by
    apply le_antisymm
    · have h1 : Subalgebra.toSubmodule (β l).range = Submodule.map (β l).toLinearMap ⊤ := by
        ext x
        simp
      rw [h1, ← (H.B l).span_eq, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
      rcases τ with i | ⟨x, hx⟩
      · exact Or.inl ⟨i, (hE l i).symm⟩
      · exact Or.inr ⟨x, hx, (NF.lv_eq H β hx).symm⟩
    · rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨H.B l (.inl i), hE l i⟩
      · exact ⟨H.B l (.inr ⟨x, hx⟩), NF.lv_eq H β hx⟩

/-- **`M₅(R_79)` is left coherent** (Choo–Lam–Luft for the coproduct `M₅(ℤ) *_{ℤ×ℤ} M₂(ℤ)`). -/
theorem P_87_left_S : P_87.left S := str.P_87_left

end R_79.Coprod

end DartLean
