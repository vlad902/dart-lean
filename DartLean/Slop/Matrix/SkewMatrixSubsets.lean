module

public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

namespace DartLean

/-! # Socle, singular ideal and prime radical of a matrix ring `Mₙ(R)`

* `MatrixRows.orderIso` — the left ideals of `Mₙ(R)` are in order-preserving bijection with the
  `R`-submodules of the row space `Rⁿ`: a left ideal `L` goes to the set of rows of its members,
  and `N ≤ Rⁿ` goes to the matrices all of whose rows lie in `N`.
* `MatrixRows.mem_singularIdeal_iff` — **`Z(Mₙ(R)) = Mₙ(Z(R))`** for the left singular ideals
  (Goodearl, *Ring Theory: Nonsingular Rings and Modules*, §1).
* `MatrixRows.mem_socle_iff` — **`Soc(Mₙ(R)) = Mₙ(Soc(R))`** for the left socles, for an
  *arbitrary* ring `R` (compare `MatrixSocle.socle_matrix`, which needs `R` semilocal).
* `MatrixRows.op_mem_singularIdeal_iff`, `MatrixRows.op_mem_socle_iff` — the right-hand versions,
  through `Matrix.transposeRingEquiv`.
* `MatrixRows.mem_primeRadical_iff_of_sq_ker` — if `f : R →+* D` maps to a domain and products of
  two elements of `ker f` vanish, then `primeRadical (Mₙ(R)) = Mₙ(ker f)`.
-/

namespace MatrixRows

open Matrix

/-- The matrix all of whose rows equal `v`. -/
def rep {R n : Type*} (v : n → R) : Matrix n n R := Matrix.of fun _ => v

@[simp] theorem rep_apply {R n : Type*} (v : n → R) (i j : n) : rep v i j = v j := rfl

variable {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The rows of the members of a left ideal of `Mₙ(R)`. -/
def rows (L : Ideal (Matrix n n R)) : Submodule R (n → R) where
  carrier := {v | rep v ∈ L}
  zero_mem' := by
    have : rep (0 : n → R) = 0 := by ext; rfl
    simp [this]
  add_mem' {v w} hv hw := by
    have : rep (v + w) = rep v + rep w := by ext; rfl
    simp only [Set.mem_ofPred_eq, this] at hv hw ⊢
    exact L.add_mem hv hw
  smul_mem' r v hv := by
    have : rep (r • v) = Matrix.diagonal (fun _ => r) * rep v := by
      ext i j
      simp [Matrix.diagonal_mul]
    simp only [Set.mem_ofPred_eq, this] at hv ⊢
    exact L.mul_mem_left _ hv

theorem mem_rows {L : Ideal (Matrix n n R)} {v : n → R} : v ∈ rows L ↔ rep v ∈ L := Iff.rfl

/-- The left ideal of matrices all of whose rows lie in `N`. -/
def ofRows (N : Submodule R (n → R)) : Ideal (Matrix n n R) where
  carrier := {X | ∀ i, X i ∈ N}
  zero_mem' i := N.zero_mem
  add_mem' {X Y} hX hY i := N.add_mem (hX i) (hY i)
  smul_mem' S X hX i := by
    have : (S • X) i = ∑ k, S i k • X k := by
      ext j
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact N.sum_mem fun k _ => N.smul_mem _ (hX k)

theorem mem_ofRows {N : Submodule R (n → R)} {X : Matrix n n R} : X ∈ ofRows N ↔ ∀ i, X i ∈ N :=
  Iff.rfl

theorem rep_eq_mul (X : Matrix n n R) (i : n) :
    rep (X i) = (Matrix.of fun _ b => if b = i then (1 : R) else 0) * X := by
  ext a c
  simp [Matrix.mul_apply]

theorem eq_sum_single_mul_rep (X : Matrix n n R) :
    X = ∑ i, Matrix.single i i (1 : R) * rep (X i) := by
  ext a c
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp [Matrix.single_mul_apply_same]
  · intro b _ hb
    simp [Matrix.single, Matrix.mul_apply, hb]
  · simp

theorem ofRows_rows (L : Ideal (Matrix n n R)) : ofRows (rows L) = L := by
  ext X
  rw [mem_ofRows]
  constructor
  · intro h
    rw [eq_sum_single_mul_rep X]
    exact L.sum_mem fun i _ => L.mul_mem_left _ (h i)
  · intro h i
    rw [mem_rows, rep_eq_mul]
    exact L.mul_mem_left _ h

theorem rows_ofRows (N : Submodule R (n → R)) : rows (ofRows N) = N := by
  ext v
  rw [mem_rows, mem_ofRows]
  constructor
  · intro h
    cases isEmpty_or_nonempty n with
    | inl _ => simp [Subsingleton.elim v 0]
    | inr hn => exact h hn.some
  · intro h _
    exact h

/-- **Left ideals of `Mₙ(R)` ≃ submodules of the row space `Rⁿ`.** -/
def orderIso : Ideal (Matrix n n R) ≃o Submodule R (n → R) where
  toFun := rows
  invFun := ofRows
  left_inv := ofRows_rows
  right_inv := rows_ofRows
  map_rel_iff' {L L'} := by
    constructor
    · intro h X hX
      rw [← ofRows_rows L']
      exact fun i => h (show X i ∈ rows L by rw [← ofRows_rows L] at hX; exact hX i)
    · intro h v hv
      exact h hv

@[simp] theorem orderIso_apply (L : Ideal (Matrix n n R)) : orderIso L = rows L := rfl

omit [DecidableEq n] in
theorem rep_mul (v : n → R) (X : Matrix n n R) : rep v * X = rep (v ᵥ* X) := by
  ext a c
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- The `R`-submodule `{v | v ᵥ* X = 0}` of `Rⁿ`. -/
def vecMulKer (X : Matrix n n R) : Submodule R (n → R) where
  carrier := {v | v ᵥ* X = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by simp_all [Matrix.add_vecMul]
  smul_mem' r v hv := by simp_all [Matrix.smul_vecMul]

omit [DecidableEq n] in
theorem mem_vecMulKer {X : Matrix n n R} {v : n → R} : v ∈ vecMulKer X ↔ v ᵥ* X = 0 := Iff.rfl

theorem rows_leftAnnihilator' (X : Matrix n n R) :
    rows (leftAnnihilator {X}) = vecMulKer X := by
  ext v
  rw [mem_rows, mem_leftAnnihilator_singleton, rep_mul, mem_vecMulKer]
  constructor
  · intro h
    ext j
    cases isEmpty_or_nonempty n with
    | inl _ => exact isEmptyElim j
    | inr hn => exact congrFun (congrFun h hn.some) j
  · intro h
    rw [h]
    ext; rfl

/-- A finite infimum of essential submodules is essential. -/
theorem isEssential_iInf {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Finite ι]
    {N : ι → Submodule R M} (h : ∀ i, IsEssential (N i)) : IsEssential (⨅ i, N i) := by
  have := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction isEssential_top (fun a ha b hb => essential_inf ha hb)
    fun i _ => h i

omit [DecidableEq n] in
theorem isEssential_vecMulKer_iff (X : Matrix n n R) :
    IsEssential (vecMulKer X) ↔ ∀ i j, IsEssential (leftAnnihilator {X i j}) := by
  classical
  constructor
  · intro h i j
    have hc := essential_comap (LinearMap.single R (fun _ : n => R) i) h
    refine IsEssential.mono (fun r hr => ?_) hc
    rw [Submodule.mem_comap] at hr
    have := congrFun (show Pi.single i r ᵥ* X = 0 from hr) j
    rw [mem_leftAnnihilator_singleton]
    simpa [Matrix.single_vecMul] using this
  · intro h
    refine IsEssential.mono ?_ (isEssential_iInf fun i => essential_comap (LinearMap.proj i)
      (isEssential_iInf fun j => h i j))
    intro v hv
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_proj, Function.eval,
      mem_leftAnnihilator_singleton] at hv
    rw [mem_vecMulKer]
    ext j
    simp [Matrix.vecMul, dotProduct, hv]

/-- **`Z(Mₙ(R)) = Mₙ(Z(R))`** (left singular ideals). -/
theorem mem_singularIdeal_iff (X : Matrix n n R) :
    X ∈ singularIdeal (Matrix n n R) ↔ ∀ i j, X i j ∈ singularIdeal R := by
  simp only [mem_singularIdeal]
  rw [← isEssential_vecMulKer_iff, ← rows_leftAnnihilator']
  constructor
  · intro h
    exact h.orderIso orderIso
  · intro h
    have := h.orderIso (orderIso (R := R) (n := n)).symm
    rwa [← orderIso_apply, OrderIso.symm_apply_apply] at this

theorem orderIso_socle : orderIso (Ring.socle (Matrix n n R)) = TauCeti.socle R (n → R) := by
  rw [Ring.socle_eq, socle_eq_sSup_isAtom, socle_eq_sSup_isAtom, OrderIso.map_sSup]
  apply le_antisymm
  · exact iSup₂_le fun L hL => le_sSup ((OrderIso.isAtom_iff orderIso L).mpr hL)
  · refine sSup_le fun N hN => ?_
    have h := le_iSup₂ (f := fun L (_ : L ∈ {p : Ideal (Matrix n n R) | IsAtom p}) => orderIso L)
      (orderIso.symm N) ((OrderIso.isAtom_iff orderIso _).mp (by simpa using hN))
    simpa using h

omit [Fintype n] [DecidableEq n] in
/-- The socle of the free module `Rⁿ` is `Soc(R)ⁿ`. -/
theorem socle_pi [Finite n] :
    TauCeti.socle R (n → R) = Submodule.pi Set.univ (fun _ : n => Ring.socle R) := by
  apply le_antisymm
  · intro v hv i _
    have := map_socle_le (LinearMap.proj (R := R) (φ := fun _ : n => R) i)
      (Submodule.mem_map_of_mem hv)
    simpa using this
  · classical
    rw [← Submodule.iSup_map_single]
    exact iSup_le fun i => map_socle_le _

/-- **`Soc(Mₙ(R)) = Mₙ(Soc(R))`** (left socles), for an arbitrary ring `R`. -/
theorem mem_socle_iff (X : Matrix n n R) :
    X ∈ Ring.socle (Matrix n n R) ↔ ∀ i j, X i j ∈ Ring.socle R := by
  rw [← ofRows_rows (Ring.socle (Matrix n n R)), mem_ofRows]
  have h := orderIso_socle (R := R) (n := n)
  rw [orderIso_apply] at h
  rw [h, socle_pi]
  simp [Submodule.mem_pi]

/-- **Right singular ideal of `Mₙ(R)`**: entrywise in the right singular ideal of `R`. -/
theorem op_mem_singularIdeal_iff (X : (Matrix n n R)ᵐᵒᵖ) :
    X ∈ singularIdeal (Matrix n n R)ᵐᵒᵖ ↔ ∀ i j, MulOpposite.op (X.unop i j) ∈ singularIdeal Rᵐᵒᵖ := by
  rw [mem_singularIdeal_congr ((RingEquiv.mopMatrix (m := n) (α := R))), mem_singularIdeal_iff]
  constructor
  · intro h i j
    simpa using h j i
  · intro h i j
    simpa using h j i

/-- **Right socle of `Mₙ(R)`**: entrywise in the right socle of `R`. -/
theorem op_mem_socle_iff (X : (Matrix n n R)ᵐᵒᵖ) :
    X ∈ Ring.socle (Matrix n n R)ᵐᵒᵖ ↔ ∀ i j, MulOpposite.op (X.unop i j) ∈ Ring.socle Rᵐᵒᵖ := by
  rw [mem_socle_congr ((RingEquiv.mopMatrix (m := n) (α := R))), mem_socle_iff]
  constructor
  · intro h i j
    simpa using h j i
  · intro h i j
    simpa using h j i

/-- **Prime radical of `Mₙ(R)`** when `R` has a square-zero ideal `ker f` with `f : R →+* D` into
a domain: `primeRadical (Mₙ(R)) = Mₙ(ker f)`.  `Mₙ(ker f)` is prime because `D` is a domain
(test `A · E_{jk} · B`), and every `X ∈ Mₙ(ker f)` satisfies `X Y X = 0`. -/
theorem mem_primeRadical_iff_of_sq_ker [Nonempty n] {D : Type*} [Ring D] [Nontrivial D]
    [NoZeroDivisors D] (f : R →+* D) (hsq : ∀ a b, f a = 0 → f b = 0 → a * b = 0)
    (X : Matrix n n R) :
    X ∈ primeRadical (Matrix n n R) ↔ ∀ i j, f (X i j) = 0 := by
  let F : Matrix n n R →+* Matrix n n D := f.mapMatrix
  have hP : IsPrimeIdeal (TwoSidedIdeal.ker F) := by
    refine ⟨fun h => ?_, fun A B hAB => ?_⟩
    · have h1 : (1 : Matrix n n R) ∈ TwoSidedIdeal.ker F := h ▸ trivial
      rw [TwoSidedIdeal.mem_ker, map_one] at h1
      obtain ⟨i⟩ := ‹Nonempty n›
      have := congrFun (congrFun h1 i) i
      simp at this
    · by_contra hcon
      push Not at hcon
      obtain ⟨hA, hB⟩ := hcon
      rw [TwoSidedIdeal.mem_ker] at hA hB
      obtain ⟨i, j, hij⟩ : ∃ i j, f (A i j) ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hA (by ext i j; exact h' i j)
      obtain ⟨k, l, hkl⟩ : ∃ k l, f (B k l) ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hB (by ext i j; exact h' i j)
      have h := hAB (Matrix.single j k 1)
      rw [TwoSidedIdeal.mem_ker] at h
      have := congrFun (congrFun h i) l
      simp only [F, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this
      have hc : (A * Matrix.single j k (1 : R) * B) i l = A i j * B k l := by
        simp [Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq, ite_and]
      rw [hc, map_mul] at this
      exact mul_ne_zero hij hkl this
  constructor
  · intro hX i j
    have := primeRadical_le hP hX
    rw [TwoSidedIdeal.mem_ker] at this
    simpa [F] using congrFun (congrFun this i) j
  · intro hX
    refine mem_primeRadical.mpr fun P hPp => ?_
    refine (hPp.2 X X fun Y => ?_).elim id id
    have : X * Y * X = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      refine hsq _ _ ?_ (hX c b)
      rw [map_mul, hX a d, zero_mul]
    rw [this]
    exact P.zero_mem

end MatrixRows

end DartLean
