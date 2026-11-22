module

public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.Rings.R_120.P_93
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_120.Def
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

/-! # `R_120`: ring-property facts

Proofs of `P_m` facts about `R_120` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

open Polynomial

/-! ### The degree map `R_120 → ℚ[t]` -/

/-- The monoid hom `M_120 → ℚ[t]`, `y ↦ 1`, `xᵢ ↦ t` (it respects `y xᵢ = x_{i-1}`): a normal
form `x_{i₁} ⋯ x_{i_k} yⁿ` goes to `t ^ k`. -/
noncomputable def xcountMonoidHom_120 : M_120 →* ℚ[X] where
  toFun p := X ^ p.xs.length
  map_one' := by simp [M_120.one_def]
  map_mul' := by
    rintro ⟨l, n⟩ ⟨l', m⟩
    cases l' with
    | nil => simp
    | cons j t => simp [pow_add]

/-- The surjective ring hom `R_120 → ℚ[t]`, `y ↦ 1`, `xᵢ ↦ t`. -/
noncomputable def xcount_120 : R_120 →+* ℚ[X] :=
  (MonoidAlgebra.lift ℚ ℚ[X] M_120 xcountMonoidHom_120).toRingHom

theorem xcount_120_single (p : M_120) (c : ℚ) :
    xcount_120 (MonoidAlgebra.single p c : MonoidAlgebra ℚ M_120) = C c * X ^ p.xs.length := by
  change (MonoidAlgebra.lift ℚ ℚ[X] M_120 xcountMonoidHom_120) (MonoidAlgebra.single p c) = _
  rw [MonoidAlgebra.lift_single]
  simp [xcountMonoidHom_120, Polynomial.smul_eq_C_mul]

/-- The element `x₀ ∈ R_120`. -/
noncomputable def x0_120 : R_120 := MonoidAlgebra.single (M_120.x 0) (1 : ℚ)

theorem xcount_120_x0 : xcount_120 x0_120 = X := by
  rw [x0_120, xcount_120_single]; simp [M_120.x]

theorem x0_120_ne_zero : x0_120 ≠ 0 := by
  intro h
  have := congrArg xcount_120 h
  rw [xcount_120_x0, map_zero] at this
  exact X_ne_zero this


end


section

open Polynomial

/-- **`RING_000120` does not have stable range 1** (`PROP_000027`).  The surjection
`xcount_120 : ℚ[M] ↠ ℚ[t]` (`y ↦ 1`, `xᵢ ↦ t`) sends `x₀ ↦ t`.  With `a = 1 + x₀`, `b = x₀²`,
`x = 1 - x₀` we have `x a + b = 1`, but `a + s b ↦ 1 + t + s' t²` is never a unit of `ℚ[t]`. -/
@[dart_ring_property]
theorem not_P_27_R_120 : ¬ P_27 R_120 := by
  have key : ∀ s : ℚ[X], ¬ IsUnit (1 + X + s * X ^ 2) := by
    intro s hs
    have hdeg : (1 + X + s * X ^ 2 : ℚ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hs
    have hzero : (1 + X + s * X ^ 2 : ℚ[X]).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add, coeff_one, coeff_X_one, coeff_mul_X_pow'] at hzero
    norm_num at hzero
  refine StableRangeRefute.not_isStableRange1_of_hom xcount_120
    (1 + x0_120) (x0_120 ^ 2) (1 - x0_120) (by noncomm_ring) ?_
  intro s
  rw [map_add, map_one, map_pow, xcount_120_x0]
  exact key s

end

section

open MonoidAlgebra

namespace R_120

variable {k G : Type*} [CommRing k] [Monoid G] [DecidableEq G]

/-- For a set `W ⊆ G` closed under right multiplication, the elements of `k[G]` supported on `W`
form a **right ideal**, i.e. a left ideal of `k[G]ᵐᵒᵖ`. -/
def supp (W : Set G) (hW : ∀ w ∈ W, ∀ g : G, w * g ∈ W) :
    Submodule (MonoidAlgebra k G)ᵐᵒᵖ (MonoidAlgebra k G)ᵐᵒᵖ where
  carrier := {a | ↑(MulOpposite.unop a).coeff.support ⊆ W}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    intro g hg
    simp only [MulOpposite.unop_add, coeff_add, Finset.mem_coe] at hg
    rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
    exacts [ha h, hb h]
  smul_mem' c a ha := by
    intro g hg
    simp only [smul_eq_mul, MulOpposite.unop_mul, Finset.mem_coe] at hg
    obtain ⟨u, hu, v, -, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset _ _ hg)
    exact hW u (ha hu) v

theorem supp_mono {W W' : Set G} (hW hW') (h : W ⊆ W') :
    supp (k := k) W hW ≤ supp W' hW' := fun _ ha => ha.trans h

theorem supp_disjoint {W W' : Set G} (hW hW') (h : Disjoint W W') :
    Disjoint (supp (k := k) W hW) (supp W' hW') := by
  rw [Submodule.disjoint_def]
  intro a ha ha'
  have : (MulOpposite.unop a).coeff.support = ∅ := by
    ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    exact Set.disjoint_left.mp h (ha hg) (ha' hg)
  rw [Finsupp.support_eq_empty, ← coeff_zero, coeff_inj] at this
  exact MulOpposite.unop_injective this

/-- **Independence from disjoint right-closed supports.** If `W : ℕ → Set G` are pairwise disjoint
and each closed under right multiplication, then any family of right ideals `f n` supported on
`W n` is independent. -/
theorem iSupIndep_of_supp (W : ℕ → Set G) (hW : ∀ n, ∀ w ∈ W n, ∀ g : G, w * g ∈ W n)
    (hdisj : Pairwise fun m n => Disjoint (W m) (W n))
    (f : ℕ → Submodule (MonoidAlgebra k G)ᵐᵒᵖ (MonoidAlgebra k G)ᵐᵒᵖ)
    (hf : ∀ n, f n ≤ supp (W n) (hW n)) : iSupIndep f := by
  rw [iSupIndep_def]
  intro i
  set W' : Set G := ⋃ (j : ℕ) (_ : j ≠ i), W j
  have hW' : ∀ w ∈ W', ∀ g : G, w * g ∈ W' := by
    intro w hw g
    simp only [W', Set.mem_iUnion] at hw ⊢
    obtain ⟨j, hj, hw⟩ := hw
    exact ⟨j, hj, hW j w hw g⟩
  refine Disjoint.mono (hf i) ?_ (supp_disjoint (hW i) hW' ?_)
  · refine iSup₂_le fun j hj => (hf j).trans (supp_mono _ _ ?_)
    exact Set.subset_biUnion_of_mem (u := W) (show j ∈ {j | j ≠ i} from hj)
  · simp only [W', Set.disjoint_iUnion_right]
    exact fun j hj => hdisj (Ne.symm hj)

end R_120

/-- The chain elements `xₙ ∈ ℚ[M]`, `n : ℕ`. -/
noncomputable def R_120chain (n : ℕ) : R_120 :=
  (MonoidAlgebra.single (M_120.x (n : ℤ)) (1 : ℚ) : MonoidAlgebra ℚ M_120)

namespace R_120

/-- The words of `M` beginning with `xᵢ`; closed under right multiplication. -/
def W (i : ℤ) : Set M_120 := {p | p.xs.head? = some i}

theorem W_mul (i : ℤ) : ∀ w ∈ W i, ∀ g : M_120, w * g ∈ W i := by
  rintro ⟨l, n⟩ hw ⟨l', m⟩
  simp only [W, Set.mem_ofPred_eq] at hw ⊢
  cases l with
  | nil => simp at hw
  | cons a t => cases l' <;> simpa using hw

/-- The right ideal `xₙ R`, as a left ideal of `R_120ᵐᵒᵖ`. -/
noncomputable def I (n : ℕ) : Submodule R_120ᵐᵒᵖ R_120ᵐᵒᵖ :=
  Submodule.span R_120ᵐᵒᵖ {MulOpposite.op (DartLean.R_120chain n)}

end R_120

open R_120 in
/-- **`RING_000120` does not have finite uniform dimension on the right** (`PROP_000085`).

The right ideals `xₙ R` (`n ∈ ℕ`) of Cohn's ring are independent: `xₙ · w` is already a normal
word for every normal word `w`, so every element of `xₙ R` is supported on the words beginning
with `xₙ`, and these supports are pairwise disjoint.

This refutes DaRT's claim that `R_120` is a right principal ideal ring (a right PIR, being right
Noetherian, has finite right uniform dimension); Cohn only shows it is a right fir. -/
@[dart_ring_property]
theorem not_P_85_right_R_120 : ¬ P_85.right R_120 := by
  intro h
  apply h
  refine ⟨I, fun n hn => ?_, ?_⟩
  · have hmem : MulOpposite.op (DartLean.R_120chain n) ∈ I n := Submodule.mem_span_singleton_self _
    rw [hn, Submodule.mem_bot, MulOpposite.op_eq_zero_iff] at hmem
    have := congrArg (fun a : MonoidAlgebra ℚ M_120 => a.coeff (M_120.x (n : ℤ))) hmem
    simp [DartLean.R_120chain, MonoidAlgebra.coeff_single] at this
  · refine R_120.iSupIndep_of_supp (k := ℚ) (G := M_120)
      (fun n => W (n : ℤ)) (fun n => W_mul n) ?_ I ?_
    · intro m n hmn
      rw [Set.disjoint_left]
      intro p hm hn
      simp only [W, Set.mem_ofPred_eq] at hm hn
      rw [hm] at hn
      exact hmn (by exact_mod_cast Option.some.inj hn)
    · intro n
      rw [I, Submodule.span_le, Set.singleton_subset_iff]
      intro g hg
      simp only [DartLean.R_120chain, MulOpposite.unop_op, Finset.mem_coe] at hg
      rw [MonoidAlgebra.coeff_single] at hg
      have := Finsupp.support_single_subset hg
      rw [Finset.mem_singleton] at this
      subst this
      simp [W, M_120.x]

end

section

open MonoidAlgebra

/-! ### `RING_000120` and ACC on principal ideals (`PROP_000088`): left `false`, right `true`

DART records `PROP_000088` for Cohn's ring as `left = false`, `right = true`; both halves are
proved here.  The left half is
immediate from the defining relation `y xᵢ = x_{i-1}`, which says exactly that

  `R x₀ ⊊ R x₁ ⊊ R x₂ ⊊ ⋯`

is a strictly increasing chain of principal left ideals: `xₙ = y · x_{n+1}` gives the inclusions,
and strictness is a normal-form computation — in Cohn's monoid `M` a product `d · xₙ` is the word
`d.xs ++ [n − d.ys]`, whose last `x`-index is `n − d.ys ≤ n < n + 1`, so **no** `d ∈ M` satisfies
`d · xₙ = x_{n+1}`.  Hence the coefficient of the basis element `x_{n+1}` in every element of
`R xₙ` is `0`, while it is `1` in `x_{n+1}`.

This half does **not** rest on `R_120_isDomain`.

The right half is `P_88_right_R_120` at the bottom of the file.  It does **not** go through Cohn's
Theorem 2.10.3 (`DartLean/Slop/FreeAlgebra/TransfiniteWeakAlgorithm.lean`) at all: ACC on
principal *right* ideals follows directly from additivity of Cohn's transfinite degree,
`Cohn.adeg_mul`, since ordinal addition *is* strictly monotone in its right argument.  See
`DartLean.P_88_right_monoidAlgebra`. -/

/-- `xₙ = y · x_{n+1}`, so `R xₙ ⊆ R x_{n+1}`. -/
theorem R_120chain_mem (n : ℕ) :
    R_120chain n ∈ Ideal.span ({R_120chain (n + 1)} : Set R_120) := by
  refine Submodule.mem_span_singleton.mpr
    ⟨(MonoidAlgebra.single M_120.y (1 : ℚ) : MonoidAlgebra ℚ M_120), ?_⟩
  change (MonoidAlgebra.single M_120.y (1 : ℚ) * MonoidAlgebra.single
    (M_120.x ((n : ℤ) + 1)) (1 : ℚ) : MonoidAlgebra ℚ M_120) = _
  rw [MonoidAlgebra.single_mul_single, M_120.y_mul_x]
  norm_num [R_120chain]

/-- **No element of Cohn's monoid carries `xₙ` to `x_{n+1}`.** -/
theorem M_120_no_mul_x (n : ℕ) (d : M_120) : d * M_120.x (n : ℤ) ≠ M_120.x ((n : ℤ) + 1) := by
  obtain ⟨l, k⟩ := d
  intro h
  rw [show (M_120.x (n : ℤ)) = ⟨(n : ℤ) :: [], 0⟩ from rfl, M_120.mul_cons] at h
  rw [show (M_120.x ((n : ℤ) + 1)) = ⟨((n : ℤ) + 1) :: [], 0⟩ from rfl] at h
  have hl : l ++ ((n : ℤ) - (k : ℤ)) :: [] = ((n : ℤ) + 1) :: [] :=
    congrArg M_120.xs h
  cases l with
  | nil => simp at hl; omega
  | cons j t => simp at hl
/-- `x_{n+1} ∉ R xₙ`. -/
theorem R_120chain_notMem (n : ℕ) :
    R_120chain (n + 1) ∉ Ideal.span ({R_120chain n} : Set R_120) := by
  intro hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  set r' : MonoidAlgebra ℚ M_120 := r with hr'
  have hcoeff :
      ((r' * MonoidAlgebra.single (M_120.x (n : ℤ)) (1 : ℚ) : MonoidAlgebra ℚ M_120)).coeff
        (M_120.x ((n : ℤ) + 1)) = 0 :=
    MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ (M_120_no_mul_x n)
  rw [show (r • R_120chain n) = (r' * MonoidAlgebra.single (M_120.x (n : ℤ)) (1 : ℚ) :
    MonoidAlgebra ℚ M_120) from rfl] at hr
  rw [hr] at hcoeff
  have : (R_120chain (n + 1) : MonoidAlgebra ℚ M_120).coeff (M_120.x ((n : ℤ) + 1)) = 1 := by
    simp [R_120chain, MonoidAlgebra.coeff_single]
  rw [this] at hcoeff
  exact one_ne_zero hcoeff

/-- **`RING_000120` does not satisfy ACC on principal left ideals** (`PROP_000088`, `left = F`). -/
@[dart_ring_property]
theorem not_P_88_left_R_120 : ¬ P_88.left R_120 :=
  not_wellFoundedGT_isPrincipal_of_span_chain R_120chain R_120chain_mem R_120chain_notMem

/-- **`RING_000120` satisfies ACC on principal right ideals** (`PROP_000088`, `right = T`).

`P_88_right_monoidAlgebra` applied to Cohn's monoid `M_120`, whose three hypotheses
(`M_120_isConicalMonoid`, `M_120_isRigidMonoid`, `M_120_rightACC1`) are verified in
`DartLean/Slop/Rings/R_120/P_93.lean`.  This cell needs only additivity of the
transfinite degree, not Cohn's Theorem 2.10.3. -/
@[dart_ring_property]
theorem P_88_right_R_120 : P_88.right R_120 :=
  P_88_right_monoidAlgebra (k := ℚ) M_120_isConicalMonoid M_120_isRigidMonoid M_120_rightACC1

end

section

open MonoidAlgebra

/-- The element `y ∈ R_120`. -/
noncomputable def y_120 : R_120 := MonoidAlgebra.single M_120.y (1 : ℚ)

theorem y_120_ne_zero : y_120 ≠ 0 := by
  rw [y_120]; exact single_ne_zero.mpr one_ne_zero

/-- `R y ∩ R x₀ = 0`: elements of `R y` are supported on words ending in `y`, elements of `R x₀`
on words ending in an `x`. -/
theorem eq_zero_of_mul_y_eq_mul_x0 (f g : R_120) (h : f * y_120 = g * x0_120) :
    f * y_120 = 0 := by
  rw [← coeff_inj]
  ext ⟨l, n⟩
  rcases n with _ | n
  · refine coeff_mul_single_of_forall_mul_ne _ _ fun ⟨l', m⟩ he => ?_
    simp [M_120.y] at he
  · change (f * y_120 : MonoidAlgebra ℚ M_120).coeff _ = 0
    rw [h]
    refine coeff_mul_single_of_forall_mul_ne _ _ fun ⟨l', m⟩ he => ?_
    simp [M_120.x] at he

/-- **`RING_000120` is not a left Ore ring** (`PROP_000094`): for `r = y` and `s = x₀`, an Ore
pair `u y = v x₀` with `u` regular is impossible, since `R y ∩ R x₀ = 0` and `u y ≠ 0` in the
domain `R_120`. -/
@[dart_ring_property]
theorem not_P_94_left_R_120 : ¬ P_94.left R_120 := by
  rintro ⟨inst⟩
  have hs : x0_120 ∈ nonZeroDivisors R_120 := mem_nonZeroDivisors_of_ne_zero x0_120_ne_zero
  have he := inst.ore_eq y_120 ⟨x0_120, hs⟩
  have h0 := eq_zero_of_mul_y_eq_mul_x0 _ _ he
  have hu : ((inst.oreDenom y_120 ⟨x0_120, hs⟩ : nonZeroDivisors R_120) : R_120) ≠ 0 :=
    nonZeroDivisors.coe_ne_zero _
  exact mul_ne_zero hu y_120_ne_zero h0

end

section

instance M_120.instCountable : Countable M_120 :=
  Function.Injective.countable (f := fun p : M_120 => (p.xs, p.ys)) fun p q h => by
    cases p; cases q; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- **`RING_000120` is countable** (`PROP_000149`): `ℚ[M]` with `M` countable (its normal forms
are pairs of a list of integers and a natural number). -/
@[dart_ring_property]
theorem P_149_R_120 : P_149 R_120 :=
  Countable.of_equiv _ (MonoidAlgebra.coeffEquiv (R := ℚ) (M := M_120)).symm

end

end DartLean
