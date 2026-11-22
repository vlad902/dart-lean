module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Products.UltrafilterPiPrime
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Attributes
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

open Filter Cardinal

/-! # `RING_000039` — Chase's left-not-right semihereditary ring

DART: *let `S` be von Neumann regular which has an ideal `I` which is not a direct summand of
`S_S`.  Let `R` be `S/I`.  Form the triangular ring `T = [[R, R], [0, S]]`.  `T` is the ring.  For
concreteness, we pick `S = ∏_{i=1}^∞ F₂`, and `I` a maximal essential ideal.*

The concrete witness formalized here:

* `S_39 = ℕ → F₂` — the countable product of copies of `F₂`, a Boolean (hence von Neumann
  regular) ring;
* `U_39 prm` — a **non-principal** ultrafilter on `ℕ` (the parameter, see below), and
  `I_39 prm = {a | a i = 0 for `U_39 prm`-almost all `i`}`, the *nil-germ* ideal of
  `DartLean/Slop/Products/UltrafilterPiPrime.lean`.  `I_39 prm` is **maximal** (`I_39_isMaximal`) and
  **essential** as a right ideal (`I_39_isEssential_elementwise`: every nonzero `a : S_39` has a
  nonzero multiple inside `I_39 prm`, namely `a` restricted to a single coordinate) — the two
  properties DART asks of `I`.  Essentiality is exactly where non-principality is spent, and it is
  what makes `I_39 prm` fail to be a direct summand of `S_S`.
* `R_39 prm = [[S/I, S/I], [0, S]]` via the `Triangular` recipe of
  `DartLean/Slop/Triangular/TriangularRing.lean`, the right `S`-action on the off-diagonal `S/I` being
  through the quotient map.

DART's recorded dimensions are cardinality `𝔠` (`R_39_card_eq`), composition length `∞`, and
classical Krull dimension `0` (not statable via Mathlib's `ringKrullDim`, which needs a
`CommSemiring` — `R_39` is not commutative, `R_39_not_forall_mul_comm`).  Its one recorded subset
(left singular ideal `{0}`) DART itself marks as *derived* from left nonsingularity, so it is not
restated here.
-/

/-! ### The parameter

DaRT fixes `S = ∏F₂` but leaves `I` free: *"`I` a maximal essential ideal"*.  The maximal ideals
of the Boolean ring `∏_{i ∈ ℕ} F₂` are exactly the nil-germ ideals `{a | {i | a i = 0} ∈ U}` of the
ultrafilters `U` on `ℕ` (Stone duality: `Spec ∏F₂ = βℕ`), and such an ideal is essential iff it
contains every finitely supported `a`, i.e. iff `U` is non-principal (a principal `U = ⟨i⟩` gives
the ideal `{a | a i = 0}`, which misses the nonzero ideal `F₂·δᵢ` entirely).  So DaRT's free
choice is exactly a non-principal ultrafilter, and `R_39.Param` is that.

**The choice is material.**  Different ultrafilters can give non-isomorphic rings: for
`T_U = [[S/I_U, S/I_U], [0, S]]` the centre is `{(π(b), 0, b)} ≅ S`, the Jacobson radical is
`[[0, S/I_U], [0, 0]]`, and the central elements annihilating it are exactly `I_U`.  So a ring
isomorphism `T_U ≅ T_V` induces an automorphism of `S = ∏F₂` carrying `I_U` to `I_V`; since
automorphisms of `∏F₂ ≅ 𝒫(ℕ)` come from permutations of `ℕ`, `V` is a permutation image of `U`.
There are `2^𝔠` non-principal ultrafilters but only `𝔠` permutations, hence `2^𝔠` isomorphism
types.  Every fact in this repo about `R_39` is therefore proved for every `prm`. -/

/-- DaRT's free parameter for `RING_000039`: the maximal essential ideal `I` of `∏F₂`, encoded by
the non-principal ultrafilter `U` with `I = {a | {i | a i = 0} ∈ U}`. -/
structure R_39.Param where
  /-- The ultrafilter. -/
  U : Ultrafilter ℕ
  /-- `U` is non-principal (`I` is essential). -/
  singleton_notMem : ∀ i : ℕ, {i} ∉ U

/-- The member built from `Ultrafilter.of Filter.cofinite`; used only as a vacuity guard. -/
noncomputable def R_39.Param.default : R_39.Param where
  U := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  singleton_notMem i := by
    have hco : ({i}ᶜ : Set ℕ) ∈ Ultrafilter.of (Filter.cofinite : Filter ℕ) :=
      Ultrafilter.of_le (Filter.cofinite : Filter ℕ)
        (Set.Finite.compl_mem_cofinite (Set.finite_singleton i))
    exact (Ultrafilter.compl_mem_iff_notMem).mp hco

/-- Vacuity guard: an empty `Param` would make every cell about `R_39` vacuously true. -/
instance R_39.Param.nonempty : Nonempty R_39.Param := ⟨R_39.Param.default⟩

variable {prm : R_39.Param}

/-! ### The base ring `S = ∏_{i=1}^∞ F₂` and the ideal `I` -/

/-- `S = ∏_{i=1}^∞ F₂`. -/
abbrev S_39 : Type := ∀ _ : ℕ, ZMod 2

/-- The non-principal ultrafilter on `ℕ` of the parameter. -/
abbrev U_39 (prm : R_39.Param) : Ultrafilter ℕ := prm.U

/-- `U_39 prm` is non-principal: no singleton belongs to it. -/
theorem U_39_singleton_notMem (i : ℕ) : {i} ∉ U_39 prm := prm.singleton_notMem i

/-- `U_39 prm` contains every cofinite set. -/
theorem U_39_le_cofinite : (U_39 prm : Filter ℕ) ≤ Filter.cofinite :=
  Filter.le_cofinite_iff_compl_singleton_mem.mpr fun i =>
    Ultrafilter.compl_mem_iff_notMem.mpr (U_39_singleton_notMem i)

/-- **The ideal `I`**: `{a | a i = 0 for `U_39 prm`-almost all `i`}`. -/
noncomputable def I_39 (prm : R_39.Param) : Ideal S_39 :=
  UPi.nilGerm (R := fun _ : ℕ => ZMod 2) (U_39 prm)

theorem mem_I_39 {a : S_39} : a ∈ I_39 prm ↔ {i | a i = 0} ∈ U_39 prm := UPi.mem_nilGerm

theorem I_39_ne_top : I_39 prm ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  intro h
  have hempty : {i : ℕ | (1 : S_39) i = 0} = (∅ : Set ℕ) := by
    ext i
    simp
  exact Filter.empty_notMem (U_39 prm : Filter ℕ) (hempty ▸ mem_I_39.mp h)

/-- **`I_39` is maximal.**  `S_39` is a Boolean ring, so for `a ∉ I` the complement `1 - a`
already lies in `I` and `1 = (1 - a) + a`. -/
theorem I_39_isMaximal : (I_39 prm).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
  · intro h
    exact I_39_ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  · intro J a hIJ haI haJ
    have hcompl : (1 : S_39) - a ∈ I_39 prm := by
      rw [mem_I_39]
      have hkey : ({i | a i = 0}ᶜ : Set ℕ) ∈ U_39 prm :=
        Ultrafilter.compl_mem_iff_notMem.mpr fun h => haI (mem_I_39.mpr h)
      refine Filter.mem_of_superset hkey ?_
      intro i hi
      have hone : a i = 1 := DartLean.NielsenACCP.zmod2_eq_one hi
      simp [hone]
    have h1 : (1 : S_39) = ((1 : S_39) - a) + a := by ring
    rw [h1]
    exact J.add_mem (hIJ hcompl) haJ

/-- **`I_39` is essential as a right ideal**, in elementwise form: every nonzero `a : S_39` has a
nonzero multiple lying in `I_39 prm`.  The multiple is `a` restricted to one coordinate, and it
lies in `I_39 prm` precisely because `U_39 prm` is non-principal. -/
theorem I_39_isEssential_elementwise (prm : R_39.Param) (a : S_39) (ha : a ≠ 0) :
    ∃ b : S_39, a * b ≠ 0 ∧ a * b ∈ I_39 prm := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  classical
  let b : S_39 := fun j => if j = i then 1 else 0
  refine ⟨b, ?_, ?_⟩
  · intro h
    have hcoord := congrFun h i
    refine hi ?_
    simpa [b] using hcoord
  · rw [mem_I_39]
    have hkey : ({i}ᶜ : Set ℕ) ∈ U_39 prm :=
      Ultrafilter.compl_mem_iff_notMem.mpr (U_39_singleton_notMem i)
    refine Filter.mem_of_superset hkey ?_
    intro j hj
    have hne : j ≠ i := hj
    simp [b, hne]

/-! ### The corner ring `R = S/I` and the bimodule -/

/-- `R = S/I`, the upper-left corner of DART's triangular ring. -/
abbrev A_39 (prm : R_39.Param) : Type := S_39 ⧸ I_39 prm

noncomputable instance : CommRing (A_39 prm) := inferInstanceAs (CommRing (S_39 ⧸ I_39 prm))

instance : Nontrivial (A_39 prm) :=
  haveI := I_39_isMaximal (prm := prm)
  inferInstanceAs (Nontrivial (S_39 ⧸ I_39 prm))

/-- `S ᵐᵒᵖ → S/I`: the quotient map read on the opposite ring (`S` is commutative). -/
noncomputable def A_39residueOp (prm : R_39.Param) : S_39ᵐᵒᵖ →+* A_39 prm :=
  (Ideal.Quotient.mk (I_39 prm)).comp ((RingEquiv.toOpposite S_39).symm : S_39ᵐᵒᵖ →+* S_39)

/-- The off-diagonal entry of `RING_000039`: `S/I`, as an `(S/I, S)`-bimodule. -/
def R_39N (prm : R_39.Param) : Type := A_39 prm

namespace R_39N

noncomputable instance : AddCommGroup (R_39N prm) := inferInstanceAs (AddCommGroup (A_39 prm))
noncomputable instance : Module (A_39 prm) (R_39N prm) :=
  inferInstanceAs (Module (A_39 prm) (A_39 prm))
instance : Nontrivial (R_39N prm) := inferInstanceAs (Nontrivial (A_39 prm))

/-- Read an element of `S/I` as an off-diagonal entry. -/
def of (q : A_39 prm) : R_39N prm := q

/-- Read an off-diagonal entry as an element of `S/I`. -/
def val (n : R_39N prm) : A_39 prm := n

@[simp] theorem val_of (q : A_39 prm) : val (of q) = q := rfl
@[simp] theorem of_val (n : R_39N prm) : of (val n) = n := rfl

/-- The right `S`-action on `S/I`, through the quotient map. -/
noncomputable instance : Module S_39ᵐᵒᵖ (R_39N prm) := Module.compHom (A_39 prm) (A_39residueOp prm)

instance : SMulCommClass (A_39 prm) S_39ᵐᵒᵖ (R_39N prm) := by
  refine ⟨fun a b n => ?_⟩
  change (a * (A_39residueOp prm b * val n) : A_39 prm) = A_39residueOp prm b * (a * val n)
  ring

end R_39N

/-- **DART's `RING_000039`**: Chase's ring `[[S/I, S/I], [0, S]]`. -/
@[implicit_reducible]
noncomputable def R_39 (prm : R_39.Param) := Triangular (A_39 prm) S_39 (R_39N prm)

noncomputable instance : Ring (R_39 prm) :=
  inferInstanceAs (Ring (Triangular (A_39 prm) S_39 (R_39N prm)))

instance : Nontrivial (R_39 prm) :=
  inferInstanceAs (Nontrivial (Triangular (A_39 prm) S_39 (R_39N prm)))

/-- `R_39` is not commutative — DART's `is_commutative = false`. -/
theorem R_39_not_forall_mul_comm (prm : R_39.Param) : ¬ ∀ p q : R_39 prm, p * q = q * p :=
  Triangular.not_forall_mul_comm (A := A_39 prm) (B := S_39) (N := R_39N prm)

/-! ### Cardinality -/

theorem S_39_card_eq : Cardinal.mk S_39 = Cardinal.continuum := by
  rw [show (S_39 : Type) = (ℕ → ZMod 2) from rfl, Cardinal.mk_arrow]
  simp [Cardinal.mk_fintype, Cardinal.two_power_aleph0]

theorem A_39_card_le : Cardinal.mk (A_39 prm) ≤ Cardinal.continuum :=
  le_trans (Cardinal.mk_le_of_surjective (Ideal.Quotient.mk_surjective (I := I_39 prm)))
    (le_of_eq S_39_card_eq)

attribute [dart_ring] R_39

end DartLean
