module

public import DartLean.Slop.Rings.R_84.Dimension
public import DartLean.Slop.Rings.R_69.Subsets
public import DartLean.Slop.Triangular.TriangularSerial
public import DartLean.Slop.Modules.PruferPadicModule
public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

/-! # Element calculus for Puninski's triangular ring `R_97 = [[ℤ_(2), ℤ(2^∞)], [0, ℤ₂]]`

Shared helpers for the `R_97` cell files: the product formula with the right `ℤ₂`-action written
as a plain left action, the `2`-power torsion layers `N_k = {n : 2^k n = 0}`, and the facts that a
nonzero diagonal entry acts surjectively on `ℤ(2^∞)`. -/

theorem Zpinf.smul_gen_one_eq_zero_of_two_dvd {a : R_69} (h : (2 : R_69) ∣ a) :
    a • Zpinf.gen 1 = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [Zpinf.r69_smul_def, map_mul, map_ofNat, mul_comm, mul_smul, Zpinf.two_smul_gen_one,
    smul_zero]

theorem Zpinf.eq_zero_of_isUnit_smul {a : R_69} (ha : IsUnit a) {m : Zpinf} (h : a • m = 0) :
    m = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have : ((↑u⁻¹ : R_69) * (u : R_69)) • m = 0 := by rw [mul_smul, h, smul_zero]
  rwa [u.inv_mul, one_smul] at this

namespace R_97

open Triangular MulOpposite

/-- Local shorthand for the underlying triangular type of `R_97`. -/
local notation "T97" => Triangular R_69 ℤ_[2] Zpinf

/-- The product of two matrices, with the right `ℤ₂`-action read as a left action. -/
theorem mk_mul_mk (a a' : R_69) (b b' : ℤ_[2]) (n n' : Zpinf) :
    (mk a b n : T97) * mk a' b' n' = mk (a * a') (b * b') (a • n' + b' • n) := by
  rw [Triangular.mk_mul_mk, Zpinf.op_smul_eq]

theorem entN_mul' (p q : T97) : entN (p * q) = entA p • entN q + entB q • entN p := by
  rw [entN_mul, Zpinf.op_smul_eq]

theorem r69_two_pow_smul (k : ℕ) (x : Zpinf) :
    ((2 : R_69) ^ k) • x = ((2 : ℤ_[2]) ^ k) • x := by
  rw [Zpinf.r69_smul_def, map_pow, map_ofNat]

theorem r69_smul_comm (a : R_69) (c : ℤ_[2]) (x : Zpinf) : a • c • x = c • a • x := by
  rw [Zpinf.r69_smul_def, Zpinf.r69_smul_def, smul_smul, smul_smul, mul_comm]

theorem two_pow_smul_gen_succ (k : ℕ) : ((2 : ℤ_[2]) ^ k) • Zpinf.gen (k + 1) = Zpinf.gen 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_smul, Zpinf.two_smul_gen_succ, ih]

/-- The torsion layer `N_k = {n : 2^k n = 0}` contains `gen k` but not `gen (k+1)`. -/
theorem two_pow_smul_gen_succ_ne_zero (k : ℕ) : ((2 : ℤ_[2]) ^ k) • Zpinf.gen (k + 1) ≠ 0 := by
  rw [two_pow_smul_gen_succ]; exact Zpinf.gen_one_ne_zero

/-- `ℤ_[2]` is not countable. -/
theorem not_countable_padicInt : ¬ Countable ℤ_[2] := by
  intro h
  have hle : Cardinal.mk ℤ_[2] ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  have h84 : Cardinal.mk ℤ_[2] = Cardinal.continuum := R_84_card_eq
  rw [h84] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem R_69ToPadic_eq_zero_iff {a : R_69} : R_69ToPadic a = 0 ↔ a = 0 :=
  ⟨fun h => Zpinf.R_69ToPadic_injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-- A scalar of `ℤ_(2)` killing all of `ℤ(2^∞)` is zero. -/
theorem r69_eq_zero_of_forall_smul_eq_zero {a : R_69} (h : ∀ x : Zpinf, a • x = 0) : a = 0 :=
  R_69ToPadic_eq_zero_iff.mp (Zpinf.eq_zero_of_forall_smul_eq_zero fun x => h x)

/-- `[[a, n], [0, b]]` as an element of `R_97`. -/
noncomputable def M (a : R_69) (b : ℤ_[2]) (n : Zpinf) : R_97 := Triangular.mk a b n

theorem M_mul_M (a a' : R_69) (b b' : ℤ_[2]) (n n' : Zpinf) :
    M a b n * M a' b' n' = M (a * a') (b * b') (a • n' + b' • n) :=
  mk_mul_mk a a' b b' n n'

theorem M_add_M (a a' : R_69) (b b' : ℤ_[2]) (n n' : Zpinf) :
    M a b n + M a' b' n' = M (a + a') (b + b') (n + n') :=
  Triangular.mk_add_mk a a' b b' n n'

theorem M_eq_zero_iff {a : R_69} {b : ℤ_[2]} {n : Zpinf} : M a b n = 0 ↔ a = 0 ∧ b = 0 ∧ n = 0 :=
  Triangular.mk_eq_zero_iff

theorem M_eq_M_iff {a a' : R_69} {b b' : ℤ_[2]} {n n' : Zpinf} :
    M a b n = M a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' :=
  Triangular.mk_eq_mk_iff

@[simp] theorem M_zero : M 0 0 0 = 0 := Triangular.mk_zero_zero_zero

@[simp] theorem M_one : M 1 1 0 = 1 := Triangular.mk_one_one_zero

theorem eq_M (x : R_97) : x = M (entA x) (entB x) (entN x) := Triangular.eq_mk x

@[simp] theorem entA_M (a : R_69) (b : ℤ_[2]) (n : Zpinf) : entA (M a b n) = a := entA_mk a b n
@[simp] theorem entB_M (a : R_69) (b : ℤ_[2]) (n : Zpinf) : entB (M a b n) = b := entB_mk a b n
@[simp] theorem entN_M (a : R_69) (b : ℤ_[2]) (n : Zpinf) : entN (M a b n) = n := entN_mk a b n

theorem exists_M (x : R_97) : ∃ a b n, x = M a b n := ⟨_, _, _, eq_M x⟩

/-- **Maps out of a power of a cyclic left ideal.**  If `e` generates the left ideal `I` with
`m e = m` for all `m ∈ I`, and `J` is a left ideal with `I R ⊆ J`, then every `R`-linear map
`Iⁿ → R` lands in `J`. -/
theorem linearMap_pi_mem_of_generator {R : Type*} [Ring R] (I : Ideal R) (e : I)
    (he : ∀ m : I, (m : R) * e = m) (J : Ideal R) (hJ : ∀ m ∈ I, ∀ r : R, m * r ∈ J) {n : ℕ}
    (f : (Fin n → I) →ₗ[R] R) (v : Fin n → I) : f v ∈ J := by
  have hv : v = ∑ i, (v i : R) • Pi.single i e := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext j
    by_cases hij : j = i
    · subst hij
      simp only [Pi.single_eq_same, Pi.smul_apply]
      exact Subtype.ext (by rw [Submodule.coe_smul, smul_eq_mul, he])
    · simp [Pi.single_eq_of_ne hij]
  rw [hv, map_sum]
  exact J.sum_mem fun i _ => by
    rw [map_smul, smul_eq_mul]
    exact hJ _ (v i).property _

/-! ### Entry lemmas stated on `R_97` itself (so that `simp` sees `R_97`'s own operations) -/

@[simp] theorem entA_mul97 (p q : R_97) : entA (p * q) = entA p * entA q := entA_mul p q
@[simp] theorem entB_mul97 (p q : R_97) : entB (p * q) = entB p * entB q := entB_mul p q
@[simp] theorem entN_mul97 (p q : R_97) : entN (p * q) = entA p • entN q + entB q • entN p :=
  entN_mul' p q
@[simp] theorem entA_add97 (p q : R_97) : entA (p + q) = entA p + entA q := entA_add p q
@[simp] theorem entB_add97 (p q : R_97) : entB (p + q) = entB p + entB q := entB_add p q
@[simp] theorem entN_add97 (p q : R_97) : entN (p + q) = entN p + entN q := entN_add p q
@[simp] theorem entA_zero97 : entA (0 : R_97) = 0 := entA_zero
@[simp] theorem entB_zero97 : entB (0 : R_97) = 0 := entB_zero
@[simp] theorem entN_zero97 : entN (0 : R_97) = 0 := entN_zero
@[simp] theorem entA_one97 : entA (1 : R_97) = 1 := by rw [← M_one, entA_M]
@[simp] theorem entB_one97 : entB (1 : R_97) = 1 := by rw [← M_one, entB_M]
@[simp] theorem entN_one97 : entN (1 : R_97) = 0 := by rw [← M_one, entN_M]
@[simp] theorem entA_neg97 (p : R_97) : entA (-p) = -entA p := by
  rw [eq_neg_iff_add_eq_zero, ← entA_add97, neg_add_cancel, entA_zero97]
@[simp] theorem entB_neg97 (p : R_97) : entB (-p) = -entB p := by
  rw [eq_neg_iff_add_eq_zero, ← entB_add97, neg_add_cancel, entB_zero97]
@[simp] theorem entN_neg97 (p : R_97) : entN (-p) = -entN p := by
  rw [eq_neg_iff_add_eq_zero, ← entN_add97, neg_add_cancel, entN_zero97]
@[simp] theorem entA_sub97 (p q : R_97) : entA (p - q) = entA p - entA q := by
  rw [sub_eq_add_neg, entA_add97, entA_neg97, sub_eq_add_neg]
@[simp] theorem entB_sub97 (p q : R_97) : entB (p - q) = entB p - entB q := by
  rw [sub_eq_add_neg, entB_add97, entB_neg97, sub_eq_add_neg]
@[simp] theorem entN_sub97 (p q : R_97) : entN (p - q) = entN p - entN q := by
  rw [sub_eq_add_neg, entN_add97, entN_neg97, sub_eq_add_neg]

theorem eq_zero_iff97 {x : R_97} : x = 0 ↔ entA x = 0 ∧ entB x = 0 ∧ entN x = 0 :=
  Triangular.eq_zero_iff

theorem ext97 {x y : R_97} (h1 : entA x = entA y) (h2 : entB x = entB y)
    (h3 : entN x = entN y) : x = y := Triangular.ext' h1 h2 h3

/-- Every nonzero element of `ℤ(2^∞)` generates `1/2` over `ℤ_(2)`. -/
theorem exists_r69_smul_eq_gen_one {n : Zpinf} (hn : n ≠ 0) : ∃ c : R_69, c • n = Zpinf.gen 1 := by
  rcases Zpinf.cyclic_comparable_r69 n (Zpinf.gen 1) with h | ⟨c, hc⟩
  · exact h
  · have hnd : ¬ (2 : R_69) ∣ c := fun h2 =>
      hn (by rw [← hc]; exact Zpinf.smul_gen_one_eq_zero_of_two_dvd h2)
    obtain ⟨u, hu⟩ := R_69_isUnit_of_not_two_dvd hnd
    refine ⟨(↑u⁻¹ : R_69), ?_⟩
    rw [← hc, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- **Socle from a universal minimal ideal**: if `span {x}` is an atom contained in every atom
of the left-ideal lattice, it is the whole socle, which is therefore simple. -/
theorem isAtom_socle_of_forall_atom_mem {R : Type*} [Ring R] {x : R}
    (hx : IsAtom (Ideal.span ({x} : Set R))) (h : ∀ L : Ideal R, IsAtom L → x ∈ L) :
    IsAtom (Ring.socle R) := by
  have hsoc : Ring.socle R = Ideal.span {x} := by
    rw [socle_eq_sSup_atoms]
    refine le_antisymm (sSup_le fun L hL => ?_) (le_sSup hx)
    have hle : Ideal.span {x} ≤ L := (Ideal.span_singleton_le_iff_mem _).mpr (h L hL)
    rcases hL.le_iff.mp hle with h' | h'
    · exact absurd h' hx.1
    · exact h'.ge
  rw [hsoc]; exact hx

theorem M_mul_M_eq_zero_iff {a a' : R_69} {b b' : ℤ_[2]} {n n' : Zpinf} :
    M a b n * M a' b' n' = 0 ↔ a * a' = 0 ∧ b * b' = 0 ∧ a • n' + b' • n = 0 := by
  rw [M_mul_M, M_eq_zero_iff]

end R_97

end DartLean
