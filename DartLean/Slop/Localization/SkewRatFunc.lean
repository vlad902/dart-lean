module

public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.OreLocalization.Cardinality
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# The rational function field `L(X)` over a skew field

For a skew field `L`, the polynomial ring `L[X]` (central indeterminate) satisfies the Ore
condition. Its Ore localization `RatL L` is a skew field, in which `X` commutes with `L`
(`commute_numer_X_C`). Every
*injective* ring hom from `L[X]` to a skew field extends to `RatL L`
(`SkewRatFunc.lift`).

The Ore condition is proved by counting dimensions. Take `r` and `s ≠ 0` of degrees `m` and `n`.
The left-`L`-linear map `(a, b) ↦ a r - b s` sends `L[X]_{<n+1} × L[X]_{<m+1}`, of dimension
`n + m + 2`, into `L[X]_{<n+m+1}`. So it has a nonzero kernel element `(a, b)`, and `a ≠ 0`
because `L[X]` is a domain. (Cf. P. M. Cohn, *Skew Fields*, CUP 1995, §2.1: `K[t; α, δ]` is an Ore
domain.)
-/

namespace DartLean

universe u

namespace SkewRatFunc

open Polynomial Module

variable (L : Type u) [DivisionRing L]

theorem mem_degreeLT_mul {a r : L[X]} {A m : ℕ} (ha : a ∈ degreeLT L (A + 1))
    (hr : r.natDegree ≤ m) : a * r ∈ degreeLT L (A + m + 1) := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro k hk
  have haN : a.natDegree ≤ A := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [mem_degreeLT, degree_lt_iff_coeff_zero] at ha
    exact ha j (by exact_mod_cast hj)
  refine coeff_eq_zero_of_natDegree_lt ?_
  have := natDegree_mul_le (p := a) (q := r)
  have hk' : A + m + 1 ≤ k := by exact_mod_cast hk
  omega

/-- **The left Ore condition for `L[X]`.** -/
theorem exists_ore (r s : L[X]) (hs : s ≠ 0) : ∃ r' s' : L[X], s' ≠ 0 ∧ s' * r = r' * s := by
  classical
  set m := r.natDegree
  set n := s.natDegree
  let φ : (degreeLT L (n + 1) × degreeLT L (m + 1)) →ₗ[L] degreeLT L (n + m + 1) :=
    { toFun := fun x => ⟨(x.1 : L[X]) * r - (x.2 : L[X]) * s, Submodule.sub_mem _
        (mem_degreeLT_mul L x.1.property le_rfl)
        (by rw [show n + m + 1 = m + n + 1 by omega]; exact mem_degreeLT_mul L x.2.property le_rfl)⟩
      map_add' := fun x y => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul]; abel)
      map_smul' := fun c x => Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply,
          smul_mul_assoc, smul_sub]) }
  have hfd1 : FiniteDimensional L (degreeLT L (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv L (n + 1)).symm
  have hfd2 : FiniteDimensional L (degreeLT L (m + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv L (m + 1)).symm
  have hfd3 : FiniteDimensional L (degreeLT L (n + m + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv L (n + m + 1)).symm
  have hker : LinearMap.ker φ ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [finrank_prod, (degreeLTEquiv L _).finrank_eq, (degreeLTEquiv L _).finrank_eq,
      (degreeLTEquiv L _).finrank_eq, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hrel : (x.1 : L[X]) * r = (x.2 : L[X]) * s := by
    have := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    exact sub_eq_zero.1 this
  refine ⟨x.2, x.1, fun h1 => hx0 ?_, hrel⟩
  have h2 : (x.2 : L[X]) = 0 := by
    rw [h1, zero_mul] at hrel
    exact (mul_eq_zero.1 hrel.symm).resolve_right hs
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

noncomputable instance oreSet : OreLocalization.OreSet (nonZeroDivisors L[X]) :=
  Classical.choice (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.2 fun r s => by
    obtain ⟨r', s', hs', h⟩ := exists_ore L r s (nonZeroDivisors.coe_ne_zero s)
    exact ⟨r', ⟨s', mem_nonZeroDivisors_of_ne_zero hs'⟩, h⟩)

/-- The **rational function field** `L(X)` with a central indeterminate. -/
abbrev RatL : Type u := OreLocalization (nonZeroDivisors L[X]) L[X]

/-- `L[X] → L(X)`. -/
noncomputable abbrev numer : L[X] →+* RatL L := OreLocalization.numeratorRingHom

theorem numer_injective : Function.Injective (numer L) :=
  OreLocalization.numeratorHom_inj fun _ hs _ h =>
    (mul_eq_zero.1 h).resolve_left (nonZeroDivisors.coe_ne_zero ⟨_, hs⟩)

instance [Countable L] : Countable (RatL L) := by
  have : Countable L[X] := by
    have : Countable (ℕ →₀ L) := inferInstance
    exact Function.Injective.countable (f := fun p : L[X] => (p.coeff : ℕ →₀ L))
      AddMonoidAlgebra.coeff_injective
  refine Cardinal.mk_le_aleph0_iff.1 ?_
  rw [OreLocalization.cardinalMk fun _ hs _ h =>
    (mul_eq_zero.1 h).resolve_left (nonZeroDivisors.coe_ne_zero ⟨_, hs⟩)]
  exact Cardinal.mk_le_aleph0

variable {L}

/-- A ring hom from `L[X]` sends non-zero-divisors to units, once it is injective and lands in a
skew field. -/
noncomputable def unitsOf {D : Type*} [DivisionRing D] (g : L[X] →+* D) (hg : Function.Injective g) :
    nonZeroDivisors L[X] →* Dˣ where
  toFun s := Units.mk0 (g s) (fun h => nonZeroDivisors.coe_ne_zero s
    (hg (h.trans (map_zero g).symm)))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp)

/-- **Universal property of `L(X)`**: an injective ring hom from `L[X]` into a skew field extends
to `L(X)`. -/
noncomputable def lift {D : Type*} [DivisionRing D] (g : L[X] →+* D) (hg : Function.Injective g) :
    RatL L →+* D :=
  OreLocalization.universalHom g (unitsOf g hg) fun _ => rfl

theorem lift_numer {D : Type*} [DivisionRing D] (g : L[X] →+* D) (hg : Function.Injective g)
    (p : L[X]) : lift g hg (numer L p) = g p :=
  OreLocalization.universalHom_commutes _ _ _

/-- The algebra-hom version of `lift`. -/
noncomputable def liftAlg {F : Type*} [Field F] [Algebra F L] {D : Type*} [DivisionRing D]
    [Algebra F D] (g : L[X] →ₐ[F] D) (hg : Function.Injective g) : RatL L →ₐ[F] D :=
  { lift g.toRingHom hg with
    commutes' := fun c => by
      change lift g.toRingHom hg (numer L (algebraMap F L[X] c)) = _
      rw [lift_numer]
      exact g.commutes c }

theorem liftAlg_numer {F : Type*} [Field F] [Algebra F L] {D : Type*} [DivisionRing D]
    [Algebra F D] (g : L[X] →ₐ[F] D) (hg : Function.Injective g) (p : L[X]) :
    liftAlg g hg (numer L p) = g p :=
  lift_numer g.toRingHom hg p

theorem numer_algebraMap {F : Type*} [Field F] [Algebra F L] (c : F) :
    numer L (algebraMap F L[X] c) = algebraMap F (RatL L) c := rfl

/-- `numer` as an algebra hom. -/
noncomputable def numerAlg (F : Type*) [Field F] [Algebra F L] : L[X] →ₐ[F] RatL L :=
  { numer L with commutes' := fun _ => rfl }

theorem commute_numer_X_C (x : L) : Commute (numer L X) (numer L (C x)) :=
  ((Polynomial.commute_X (C x)).map (numer L))

end SkewRatFunc

end DartLean
