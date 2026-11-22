module

public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.Rings.R_79.IntMultiples
public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_79.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Rings.R_79.Coproduct
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.RingProperties.P_10.Def

@[expose] public section

/-! # `R_79`: ring-property facts

Proofs of `P_m` facts about `R_79` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000079` is **not fully semiprime** (`PROP_000016`): the proper ideal `4R` is not
semiprime, since `2 r 2 = 4 r ∈ 4R` for all `r` (integers are central) while `2 ∉ 4R` (the
irreducible words are a `ℤ`-basis, so the coefficient of the empty word would be divisible by
`4`). -/
@[dart_ring_property]
theorem not_P_16_R_79 : ¬ P_16 R_79 := by
  intro h
  have hI : R_79.mult 4 ≠ ⊤ := by
    intro htop
    have h1 : ((1 : ℤ) : R_79) ∈ R_79.mult 4 := htop ▸ trivial
    have := R_79.dvd_of_intCast_mem h1
    norm_num at this
  have key := (semiprime_quotient_iff _).1 (h _ hI) ((2 : ℤ) : R_79) fun r => by
    refine R_79.mem_mult.2 ⟨r, ?_⟩
    rw [mul_assoc, ← Int.cast_comm 2 r, ← mul_assoc, ← Int.cast_mul]
    norm_num
  have := R_79.dvd_of_intCast_mem key
  norm_num at this

end

section

/-- **`RING_000079` fails IBN** (DART's `PROP_000044 = false`): the defining relations
`AB = I₂`, `BA = I₃` give `R² ≅ R³`. -/
@[dart_ring_property]
theorem not_P_44_R_79 : ¬ P_44 R_79 := R_79_not_invariantBasisNumber

end

section

namespace R_79

/-- The transpose relabelling `a_ij ↔ b_ji` of the generators of `RING_000079`. -/
def swap : Gen_79 → Gen_79
  | .inl (i, j) => .inr (j, i)
  | .inr (j, i) => .inl (i, j)

theorem swap_involutive : Function.Involutive swap := by
  rintro (⟨i, j⟩ | ⟨j, i⟩) <;> rfl

theorem revHom_A (i : Fin 2) (v : Fin 3) :
    FreeAlgebraStar.revHom Rel_79 swap (A_free i v) = MulOpposite.op (B_79 v i) := by
  rw [A_free, FreeAlgebraStar.revHom_ι]
  congr 1
  change _ = π_79 (FreeAlgebra.ι ℤ (Sum.inr (v, i)))
  rw [π_79, ← RingQuot.mkAlgHom_coe ℤ]
  rfl

theorem revHom_B (v : Fin 3) (k : Fin 2) :
    FreeAlgebraStar.revHom Rel_79 swap (B_free v k) = MulOpposite.op (A_79 k v) := by
  rw [B_free, FreeAlgebraStar.revHom_ι]
  congr 1
  change _ = π_79 (FreeAlgebra.ι ℤ (Sum.inl (k, v)))
  rw [π_79, ← RingQuot.mkAlgHom_coe ℤ]
  rfl

end R_79

open R_79 in
/-- `PROP_000163` (involutive) for `RING_000079`: the transpose anti-automorphism `a_ij ↔ b_ji`
(composed with word reversal) maps the `(i,k)` entry of `AB = I₂` to its `(k,i)` entry and the
`(v,w)` entry of `BA = I₃` to its `(w,v)` entry, so it preserves the relations; it is an
involution on the generators. -/
@[dart_ring_property]
theorem P_163_R_79 : P_163 R_79 := by
  refine ⟨FreeAlgebraStar.starRing Rel_79 swap ?_ swap_involutive⟩
  rintro _ _ (⟨i, j⟩ | ⟨i, j⟩)
  · have h := congrFun (congrFun A_mul_B_79 j) i
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_mul, revHom_A, revHom_B, ← MulOpposite.op_mul]
    rw [← Finset.op_sum, h, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have h := congrFun (congrFun B_mul_A_79 j) i
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_mul, revHom_A, revHom_B, ← MulOpposite.op_mul]
    rw [← Finset.op_sum, h, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

end

section

/-! ### `RING_000079` is coherent (`PROP_000087`)

`M₅(R_79) = M₅(ℤ) *_{ℤ×ℤ} M₂(ℤ)` (`DartLean/Slop/Rings/R_79/Coproduct.lean`, Bergman's normal form
via a representation), a coproduct of two finite `ℤ`-algebras over `ℤ × ℤ`, is left coherent by
the Choo–Lam–Luft argument (`R_79.Str.P_87_left`,
`DartLean/Slop/Rings/R_79/CoproductCoherent.lean`): K. G. Choo, K. Y. Lam, E. Luft, *On free products of
rings and the coherence property*, LNM **342** (1973) 135–143, Thm. 2.1 (run with Bergman's
homogeneous bases in place of augmentations).  `R_79` is the corner of `M₅(R_79)` at the full
idempotent `E₀₀` (`MP_8_P_87`), and the transpose involution (`P_163_R_79`) gives the right side.
(Åberg's Theorem 12 needs Chase's
flat-products criterion and a Mayer–Vietoris sequence for `Tor`; the CLL argument avoids both.)
-/

/-- **`RING_000079` is left coherent.** -/
@[dart_ring_property]
theorem P_87_left_R_79 : P_87.left R_79 := by
  have h5 : P_87.left (Matrix (Fin 5) (Fin 5) R_79) :=
    P_87.well_defined (Matrix.reindexAlgEquiv ℤ R_79 finSumFinEquiv).toRingEquiv
      R_79.Coprod.P_87_left_S
  have hc := MP_8_P_87 (Corner.matrixUnit_idem (R := R_79) (n := 5) 0) (Corner.matrixUnit_full 0)
    h5
  exact P_87.well_defined (Corner.matrixCornerEquiv 0) hc

/-- **`RING_000079` is right coherent** (transpose involution). -/
@[dart_ring_property]
theorem P_87_right_R_79 : P_87.right R_79 := by
  obtain ⟨_⟩ := P_163_R_79
  exact P_87.well_defined (starRingEquiv (R := R_79)) P_87_left_R_79

end

section

/-! ### `RING_000079` has ACC on principal one-sided ideals (`PROP_000088`)

Cohn's length of the normal form is additive, `deg (xy) = deg x + deg y`
(`CohnPres.deg_mul`, P. M. Cohn, *Some remarks on the invariant basis property* (1966) Thm 5.2), and the elements of degree `0` are the integers.
Let `Ra₀ ⊆ Ra₁ ⊆ ⋯`, `aₙ = tₙ aₙ₊₁`, with some `a_N ≠ 0`.  The degrees `deg aₙ` are
non-increasing; once constant, every `tₙ` is an integer `κₙ ≠ 0`.  Then the coefficient of a
fixed irreducible word `w` satisfies `|cₙ| = |κₙ| |cₙ₊₁|`; once that is constant, `κₙ = ±1` and
`aₙ₊₁ = κₙ aₙ ∈ Raₙ`.  The right side follows by the transpose involution (`P_163_R_79`). -/

namespace R_79

open CohnPres

theorem degN_mul {x y : R_79} (hx : x ≠ 0) (hy : y ≠ 0) :
    cohnPres_79.degN (x * y) = cohnPres_79.degN x + cohnPres_79.degN y := by
  have := R_79_isDomain
  have h := cohnPres_79.deg_mul (by norm_num) (by norm_num) x y
  rw [cohnPres_79.deg_of_ne_zero (mul_ne_zero hx hy), cohnPres_79.deg_of_ne_zero hx,
    cohnPres_79.deg_of_ne_zero hy] at h
  exact_mod_cast h

/-- The elements of degree `0` are the integers. -/
theorem eq_intCast_of_degN_eq_zero {x : R_79} (hx : x ≠ 0) (h0 : cohnPres_79.degN x = 0) :
    ∃ κ : ℤ, x = κ := by
  have hd : cohnPres_79.nfdeg x ≤ ((0 : ℕ) : WithBot ℕ) := by
    rw [← cohnPres_79.deg_eq_nfdeg (by norm_num) (by norm_num), cohnPres_79.deg_of_ne_zero hx,
      h0]
  refine ⟨∑ l ∈ (cohnPres_79.ev x : CohnNF.Mod 2 3).support,
    (cohnPres_79.ev x : CohnNF.Mod 2 3) l, ?_⟩
  conv_lhs => rw [cohnPres_79.ev_eq_sum (by norm_num) (by norm_num) x]
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl0 : l.length ≤ 0 := CohnNF.mdeg_le_iff.1 hd l hl
  rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl0), cohnPres_79.mon_nil, zsmul_one]

theorem coeff_intCast_mul (κ : ℤ) (y : R_79) (w : List (CohnGen 2 3)) :
    (cohnPres_79.ev ((κ : R_79) * y) : CohnNF.Mod 2 3) w =
      κ * (cohnPres_79.ev y : CohnNF.Mod 2 3) w := by
  rw [← zsmul_eq_mul, cohnPres_79.ev_zsmul, Submodule.coe_smul, Finsupp.smul_apply, smul_eq_mul]

end R_79

open R_79 CohnPres in
/-- **`RING_000079` has ACC on principal left ideals.** -/
@[dart_ring_property]
theorem P_88_left_R_79 : P_88.left R_79 := by
  change WellFoundedGT {I : Ideal R_79 // I.IsPrincipal}
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro c
  have hgen : ∀ n, ∃ g : R_79, (c n).val = Ideal.span {g} := fun n =>
    @Submodule.IsPrincipal.principal _ _ _ _ _ (c n).val (c n).property
  choose a ha using hgen
  have hstep : ∀ n, ∃ s : R_79, a n = s * a (n + 1) := fun n => by
    have hmem : a n ∈ (c (n + 1)).val :=
      c.monotone (Nat.le_succ n) (by rw [ha n]; exact Ideal.subset_span rfl)
    rw [ha (n + 1)] at hmem
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨s, hs.symm⟩
  choose t ht using hstep
  suffices H : ∃ n0, ∀ m ≥ n0, a m ∈ Ideal.span {a n0} by
    obtain ⟨n0, hn0⟩ := H
    refine ⟨n0, fun m hm => Subtype.ext (le_antisymm (c.monotone hm) ?_)⟩
    change (c m).val ≤ (c n0).val
    rw [ha m, ha n0, Ideal.span_le, Set.singleton_subset_iff]
    exact hn0 m hm
  by_cases hz : ∀ n, a n = 0
  · exact ⟨0, fun m _ => by rw [hz m]; exact zero_mem _⟩
  push Not at hz
  obtain ⟨N, hN⟩ := hz
  have hne : ∀ k, a (N + k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact hN
    | succ k ih =>
      intro h0
      apply ih
      rw [ht (N + k), show N + k + 1 = N + (k + 1) from rfl, h0, mul_zero]
  have htne : ∀ k, t (N + k) ≠ 0 := fun k h0 => hne k (by rw [ht (N + k), h0, zero_mul])
  -- Degrees stabilize.
  set D : ℕ → ℕ := fun k => cohnPres_79.degN (a (N + k)) with hDdef
  have hD : ∀ k, D k = cohnPres_79.degN (t (N + k)) + D (k + 1) := fun k => by
    simp only [hDdef]
    rw [← degN_mul (htne k) (hne (k + 1)), show N + (k + 1) = N + k + 1 from rfl,
      ← ht (N + k)]
  obtain ⟨k0, hk0⟩ := (WellFoundedLT.antitone_chain_condition (f := D)
    (antitone_nat_of_succ_le fun k => by rw [hD k]; omega)).imp fun _ h k hk => (h k hk).symm
  have htκ' : ∀ j, ∃ κ : ℤ, t (N + k0 + j) = κ := fun j => by
    refine eq_intCast_of_degN_eq_zero (by simpa [add_assoc] using htne (k0 + j)) ?_
    have h1 := hD (k0 + j)
    have h2 := hk0 (k0 + j) (by omega)
    have h3 := hk0 (k0 + j + 1) (by omega)
    rw [show N + (k0 + j) = N + k0 + j by omega] at h1
    omega
  choose κ htκ using htκ'
  set n0 := N + k0 with hn0
  have han : ∀ j, a (n0 + j) = (κ j : R_79) * a (n0 + (j + 1)) :=
    fun j => by rw [ht (n0 + j), htκ j]; rfl
  -- Content of a fixed word stabilizes.
  have hea : cohnPres_79.ev (a n0) ≠ 0 := by
    rw [Ne, cohnPres_79.ev_eq_zero_iff (by norm_num) (by norm_num)]
    exact hne k0
  obtain ⟨w, hw⟩ : ∃ w, (cohnPres_79.ev (a n0) : CohnNF.Mod 2 3) w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hea (Subtype.ext (Finsupp.ext hcon))
  set E : ℕ → ℕ := fun j => ((cohnPres_79.ev (a (n0 + j)) : CohnNF.Mod 2 3) w).natAbs with hEdef
  have hE : ∀ j, E j = (κ j).natAbs * E (j + 1) := fun j => by
    simp only [hEdef]
    rw [han j, coeff_intCast_mul, Int.natAbs_mul]
  have hE0 : ∀ j, E j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [hEdef] using hw
    | succ j ih =>
      intro h0
      apply ih
      rw [hE j, h0, mul_zero]
  have hκ0 : ∀ j, (κ j).natAbs ≠ 0 := fun j h0 => hE0 j (by rw [hE j, h0, zero_mul])
  have hEanti : Antitone E := antitone_nat_of_succ_le fun j => by
    rw [hE j]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hκ0 j))
  obtain ⟨j0, hj0⟩ := (WellFoundedLT.antitone_chain_condition hEanti).imp
    fun _ h k hk => (h k hk).symm
  have hκ1 : ∀ j ≥ j0, κ j * κ j = 1 := fun j hj => by
    have h1 := hE j
    rw [hj0 j hj, hj0 (j + 1) (by omega)] at h1
    have h2 : (κ j).natAbs = 1 := by
      have := hE0 j0
      have h3 : 1 * E j0 = (κ j).natAbs * E j0 := by rw [one_mul]; exact h1
      exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero this) h3).symm
    rw [← Int.natAbs_mul_self, h2]
    rfl
  refine ⟨n0 + j0, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = n0 + j0 + j := ⟨m - (n0 + j0), by omega⟩
  induction j with
  | zero => exact Ideal.subset_span rfl
  | succ j ih =>
    have hnext : a (n0 + j0 + (j + 1)) = (κ (j0 + j) : R_79) * a (n0 + j0 + j) := by
      rw [show n0 + j0 + j = n0 + (j0 + j) by omega, han (j0 + j), ← mul_assoc, ← Int.cast_mul,
        hκ1 (j0 + j) (by omega), Int.cast_one, one_mul]
      congr 1
      omega
    rw [hnext]
    exact Ideal.mul_mem_left _ _ (ih (by omega))

/-- **`RING_000079` has ACC on principal right ideals** (transpose involution). -/
@[dart_ring_property]
theorem P_88_right_R_79 : P_88.right R_79 := by
  obtain ⟨_⟩ := P_163_R_79
  exact P_88.well_defined (starRingEquiv (R := R_79)) P_88_left_R_79

end

section

/-- `RING_000079` is **not subdirectly irreducible** (`PROP_000178`): the ideals `2ᵏR` are
nonzero (`R` is torsion-free over `ℤ`) and their intersection is `0` (an element of `2ᵏR` has all
normal-form coefficients divisible by `2ᵏ`). -/
@[dart_ring_property]
theorem not_P_178_R_79 : ¬ P_178 R_79 := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (hcon x hx))
  refine hx0 (R_79.eq_zero_of_forall_mem fun k => hmin _ ?_ hxI)
  intro hbot
  have hmem := R_79.intCast_mem_mult (2 ^ k)
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  exact R_79.intCast_ne_zero (pow_ne_zero k two_ne_zero) hmem

end

/-- **`PROP_000010` (reduced) for `RING_000079`**. -/
@[dart_ring_property]
theorem P_10_R_79 : P_10 R_79 := by
  have := R_79_isDomain
  exact (inferInstance : IsReduced R_79)

end DartLean
