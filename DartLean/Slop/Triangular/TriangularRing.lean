module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

/-! # Triangular rings `[[A, N], [0, B]]`

A *triangular ring* `[[A, N], [0, B]]` — `A`, `B` rings and `N` an `(A, B)`-bimodule — is the
split square-zero extension of the diagonal ring `A × B` by `N`, where `A × B` acts on `N`
through its two projections: `(a, b) • n = a • n` and `n • (a, b) = n • b`.  The multiplication
that results,

`((a, b), n) * ((a', b'), n') = ((a a', b b'), a • n' + n • b')`,

is exactly the triangular-matrix product.  So the whole construction is
`TrivSqZeroExt (A × B) N`, once `N` carries those two `A × B`-actions.

Those actions must *not* be put on `N` itself — `N` is normally a plain Mathlib type (`ℚ`,
`ZMod 2`, …) that already has, or could later acquire, unrelated module structures — so this file
introduces the type synonym `TriBimod A B N` to carry them, and `Triangular A B N` is the
resulting `TrivSqZeroExt`.  This is the recipe already used by hand in `Rings/R_126/Def.lean` and
`Rings/R_206/Def.lean`, factored out.

Also here: the Jacobson radical of *any* trivial square-zero extension,
`TrivSqZeroExt.mem_jacobson_iff` — `x ∈ J(TrivSqZeroExt R M) ↔ x.fst ∈ J(R)`.  The square-zero
ideal `M` is nil, hence radical, and the quotient is `R`; the one-line proof below instead reads
this off `TrivSqZeroExt.isUnit_iff_isUnit_fst` together with the elementwise description of the
radical.  For a triangular ring this is the classical
`J([[A, N], [0, B]]) = [[J(A), N], [0, J(B)]]`.
-/

/-- `N` as a module over the diagonal ring `A × B` of the triangular ring `[[A, N], [0, B]]`: a
type synonym for `N` carrying the two actions through the projections `A × B → A` and
`A × B → B`, so that they do not collide with any module structure `N` has in its own right. -/
def TriBimod (_A _B N : Type*) : Type _ := N

/-- Read an element of `N` as an off-diagonal entry. -/
def TriBimod.of {A B N : Type*} (n : N) : TriBimod A B N := n

/-- Read an off-diagonal entry as an element of `N`. -/
def TriBimod.val {A B N : Type*} (n : TriBimod A B N) : N := n

@[simp] theorem TriBimod.val_of {A B N : Type*} (n : N) : (TriBimod.of n : TriBimod A B N).val = n :=
  rfl

@[simp] theorem TriBimod.of_val {A B N : Type*} (n : TriBimod A B N) :
    TriBimod.of n.val = n := rfl

theorem TriBimod.val_injective {A B N : Type*} :
    Function.Injective (TriBimod.val : TriBimod A B N → N) := fun _ _ h => h

instance TriBimod.instAddCommGroup {A B N : Type*} [AddCommGroup N] :
    AddCommGroup (TriBimod A B N) := inferInstanceAs (AddCommGroup N)

@[simp] theorem TriBimod.val_zero {A B N : Type*} [AddCommGroup N] :
    (0 : TriBimod A B N).val = 0 := rfl

@[simp] theorem TriBimod.val_add {A B N : Type*} [AddCommGroup N] (m n : TriBimod A B N) :
    (m + n).val = m.val + n.val := rfl

@[simp] theorem TriBimod.of_zero {A B N : Type*} [AddCommGroup N] :
    (TriBimod.of 0 : TriBimod A B N) = 0 := rfl

section Bimodule

variable (A B N : Type*) [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

instance TriBimod.instModuleLeftFactor : Module A (TriBimod A B N) := inferInstanceAs (Module A N)

instance TriBimod.instModuleRightFactor : Module Bᵐᵒᵖ (TriBimod A B N) :=
  inferInstanceAs (Module Bᵐᵒᵖ N)

instance TriBimod.instSMulCommClassFactors : SMulCommClass A Bᵐᵒᵖ (TriBimod A B N) :=
  inferInstanceAs (SMulCommClass A Bᵐᵒᵖ N)

/-- The diagonal `A × B` acts on the off-diagonal entry on the left through its first
projection. -/
instance TriBimod.instModuleDiag : Module (A × B) (TriBimod A B N) :=
  Module.compHom (TriBimod A B N) (RingHom.fst A B)

/-- The diagonal `A × B` acts on the off-diagonal entry on the right through its second
projection. -/
instance TriBimod.instModuleDiagOp : Module (A × B)ᵐᵒᵖ (TriBimod A B N) :=
  Module.compHom (TriBimod A B N) (RingHom.op (RingHom.snd A B))

variable {A B N}

omit [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] in
theorem TriBimod.smul_def (p : A × B) (v : TriBimod A B N) : p • v = p.1 • v := rfl

omit [Module A N] [SMulCommClass A Bᵐᵒᵖ N] in
theorem TriBimod.op_smul_def (p : (A × B)ᵐᵒᵖ) (v : TriBimod A B N) :
    p • v = (MulOpposite.op p.unop.2 : Bᵐᵒᵖ) • v := rfl

instance TriBimod.instSMulCommClassDiag :
    SMulCommClass (A × B) (A × B)ᵐᵒᵖ (TriBimod A B N) where
  smul_comm p q v := by
    rw [TriBimod.smul_def, TriBimod.op_smul_def, TriBimod.op_smul_def, TriBimod.smul_def]
    exact smul_comm _ _ _

end Bimodule

/-- The triangular ring `[[A, N], [0, B]]`, as the split square-zero extension of the diagonal
`A × B` by the `(A, B)`-bimodule `N`. -/
abbrev Triangular (A B N : Type*) [Ring A] [Ring B] [AddCommGroup N] [Module A N]
    [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] : Type _ :=
  TrivSqZeroExt (A × B) (TriBimod A B N)

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The matrix `[[a, n], [0, b]]`. -/
def mk (a : A) (b : B) (n : N) : Triangular A B N :=
  TrivSqZeroExt.inl (a, b) + TrivSqZeroExt.inr (TriBimod.of n)

@[simp] theorem fst_mk (a : A) (b : B) (n : N) : (mk a b n).fst = (a, b) := by
  rw [mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

@[simp] theorem snd_mk (a : A) (b : B) (n : N) : (mk a b n).snd = TriBimod.of n := by
  rw [mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem ext {p q : Triangular A B N} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  TrivSqZeroExt.ext h₁ h₂

theorem ext_iff {p q : Triangular A B N} : p = q ↔ p.fst = q.fst ∧ p.snd = q.snd :=
  ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun h => ext h.1 h.2⟩

/-- Every element of a triangular ring is a matrix `[[a, n], [0, b]]`. -/
theorem mk_fst_snd (p : Triangular A B N) : mk p.fst.1 p.fst.2 p.snd.val = p :=
  ext (by simp) (by simp)

theorem mk_eq_mk_iff {a a' : A} {b b' : B} {n n' : N} :
    mk a b n = mk a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := by
  rw [ext_iff]
  simp only [fst_mk, snd_mk, Prod.mk.injEq, and_assoc]
  refine ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · exact congrArg TriBimod.val h.2.2
  · exact congrArg TriBimod.of h.2.2

/-- The diagonal multiplies entrywise … -/
theorem fst_mul (p q : Triangular A B N) : (p * q).fst = p.fst * q.fst :=
  TrivSqZeroExt.fst_mul p q

/-- … and the off-diagonal entry of a product is `a · n' + n · b'`. -/
theorem snd_mul (p q : Triangular A B N) :
    (p * q).snd = p.fst • q.snd + MulOpposite.op q.fst • p.snd :=
  TrivSqZeroExt.snd_mul p q

/-- `[[a, n], [0, b]] * [[a', n'], [0, b']] = [[a a', a n' + n b'], [0, b b']]`. -/
theorem mk_mul_mk (a a' : A) (b b' : B) (n n' : N) :
    mk a b n * mk a' b' n' = mk (a * a') (b * b') (a • n' + (MulOpposite.op b' : Bᵐᵒᵖ) • n) := by
  refine ext ?_ ?_
  · rw [fst_mul, fst_mk, fst_mk, fst_mk, Prod.mk_mul_mk]
  · rw [snd_mul, snd_mk, snd_mk, fst_mk, fst_mk, snd_mk, TriBimod.smul_def,
      TriBimod.op_smul_def]
    rfl

@[simp] theorem mk_zero_zero_zero : mk (0 : A) (0 : B) (0 : N) = 0 := by
  refine ext ?_ ?_ <;> simp [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]

@[simp] theorem mk_one_one_zero : mk (1 : A) (1 : B) (0 : N) = 1 := by
  refine ext ?_ ?_ <;>
    simp [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]

theorem mk_add_mk (a a' : A) (b b' : B) (n n' : N) :
    mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') := by
  refine ext ?_ ?_ <;>
    simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
  rfl

/-- The underlying type of a triangular ring is `(A × B) × N`; used for cardinality. -/
def equivProd : Triangular A B N ≃ (A × B) × N := Equiv.refl _

/-! ### The two elements that make a triangular ring noncommutative

`e = [[1, 0], [0, 0]]` is an idempotent that fails to commute with any nonzero off-diagonal
entry `[[0, n], [0, 0]]`: multiplying on the left keeps `n`, multiplying on the right kills it. -/

/-- The diagonal idempotent `e = [[1, 0], [0, 0]]`. -/
def e : Triangular A B N := mk 1 0 0

/-- The purely off-diagonal element `[[0, n], [0, 0]]`. -/
def off (n : N) : Triangular A B N := mk 0 0 n

@[simp] theorem off_zero : (off 0 : Triangular A B N) = 0 := mk_zero_zero_zero

theorem off_injective : Function.Injective (off : N → Triangular A B N) := fun _ _ h =>
  (mk_eq_mk_iff.mp h).2.2

theorem off_eq_zero_iff {n : N} : (off n : Triangular A B N) = 0 ↔ n = 0 := by
  rw [← off_zero (A := A) (B := B)]
  exact off_injective.eq_iff

theorem off_mul_off (n n' : N) : (off n : Triangular A B N) * off n' = 0 := by
  rw [off, off, mk_mul_mk]
  simp

theorem isNilpotent_off (n : N) : IsNilpotent (off n : Triangular A B N) :=
  ⟨2, by rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, off_mul_off]⟩

theorem isIdempotentElem_e : IsIdempotentElem (e : Triangular A B N) := by
  rw [IsIdempotentElem, e, mk_mul_mk]
  simp

theorem e_mul_off (n : N) : (e : Triangular A B N) * off n = off n := by
  rw [e, off, mk_mul_mk]
  simp

theorem off_mul_e (n : N) : (off n : Triangular A B N) * e = 0 := by
  rw [e, off, mk_mul_mk]
  simp

/-- A triangular ring with a nonzero off-diagonal bimodule is not commutative — indeed `e` is a
non-central idempotent. -/
theorem exists_not_commute_isIdempotentElem [Nontrivial N] :
    ∃ f : Triangular A B N, IsIdempotentElem f ∧ ∃ x, f * x ≠ x * f := by
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  refine ⟨e, isIdempotentElem_e, off n, ?_⟩
  rw [e_mul_off, off_mul_e]
  exact fun h => hn (off_eq_zero_iff.mp h)

theorem not_forall_mul_comm [Nontrivial N] :
    ¬ ∀ p q : Triangular A B N, p * q = q * p := by
  obtain ⟨f, _, x, hx⟩ := exists_not_commute_isIdempotentElem (A := A) (B := B) (N := N)
  exact fun h => hx (h f x)

/-- **The central idempotents of a triangular ring are trivial**, as soon as the corner rings have
only trivial idempotents and the bimodule is nonzero.  (This is DART's `PROP_000038`, "directly
irreducible", for a triangular ring.) -/
theorem central_isIdempotentElem_eq [Nontrivial N]
    (hA : ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1)
    (hB : ∀ b : B, IsIdempotentElem b → b = 0 ∨ b = 1)
    (p : Triangular A B N) (hp : IsIdempotentElem p)
    (hc : ∀ q : Triangular A B N, p * q = q * p) : p = 0 ∨ p = 1 := by
  obtain ⟨a, b, n, rfl⟩ : ∃ a b n, p = mk a b n := ⟨_, _, _, (mk_fst_snd p).symm⟩
  -- the diagonal entries are idempotent
  have hdiag := congrArg TrivSqZeroExt.fst hp.eq
  rw [fst_mul, fst_mk] at hdiag
  have ha : IsIdempotentElem a := congrArg Prod.fst hdiag
  have hb : IsIdempotentElem b := congrArg Prod.snd hdiag
  -- centrality against the off-diagonal elements
  have hcross : ∀ m : N, a • m = (MulOpposite.op b : Bᵐᵒᵖ) • m := by
    intro m
    have h := hc (off m)
    rw [off, mk_mul_mk, mk_mul_mk] at h
    have := (mk_eq_mk_iff.mp h).2.2
    simpa using this
  -- the off-diagonal entry of `p * p = p`
  have hn : a • n + (MulOpposite.op b : Bᵐᵒᵖ) • n = n := by
    have h := hp.eq
    rw [mk_mul_mk] at h
    exact (mk_eq_mk_iff.mp h).2.2
  obtain ⟨m, hm⟩ := exists_ne (0 : N)
  rcases hA a ha with rfl | rfl <;> rcases hB b hb with rfl | rfl
  · -- `a = 0`, `b = 0`: then `n = 0`
    left
    rw [← mk_zero_zero_zero]
    refine mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
    rw [zero_smul, MulOpposite.op_zero, zero_smul, add_zero] at hn
    exact hn.symm
  · -- `a = 0`, `b = 1` is impossible: it forces `N = 0`
    exact absurd ((hcross m).trans (one_smul _ m)).symm (by simpa using hm)
  · -- `a = 1`, `b = 0` is impossible for the same reason
    exact absurd ((one_smul _ m).symm.trans (hcross m)) (by simpa using hm)
  · -- `a = 1`, `b = 1`: then `n + n = n`, so `n = 0`
    right
    rw [← mk_one_one_zero]
    refine mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
    rw [one_smul, MulOpposite.op_one, one_smul] at hn
    exact add_right_cancel (a := n) (by rw [hn, zero_add])

section Flip

variable {A N : Type*} [Ring A] [AddCommGroup N]
variable [Module A N] [Module Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-! ### The transpose-flip involution

When the two corner rings coincide and the bimodule is *balanced* (the left and right actions
agree), `[[a, n], [0, b]] ↦ [[b, n], [0, a]]` — reflection in the antidiagonal — is an involutive
anti-automorphism of `[[A, N], [0, A]]`.  This is what makes Osofsky's `32`-element ring
(`RING_000029`) involutive. -/

/-- Reflection in the antidiagonal, `[[a, n], [0, b]] ↦ [[b, n], [0, a]]`. -/
def flip (p : Triangular A A N) : Triangular A A N := mk p.fst.2 p.fst.1 p.snd.val

@[simp] theorem flip_mk (a b : A) (n : N) : flip (mk a b n) = mk b a n := by
  rw [flip, fst_mk, snd_mk]
  rfl

/-- **The transpose-flip is an involutive anti-automorphism** of `[[A, N], [0, A]]`, provided `A`
is commutative and the two `A`-actions on `N` agree. -/
@[instance_reducible]
def starRing (hA : ∀ a a' : A, a * a' = a' * a)
    (hc : ∀ (a : A) (n : N), (MulOpposite.op a : Aᵐᵒᵖ) • n = a • n) :
    StarRing (Triangular A A N) where
  star := flip
  star_involutive p := by
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, p = mk a b n := ⟨_, _, _, (mk_fst_snd p).symm⟩
    rw [flip_mk, flip_mk]
  star_mul p q := by
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, p = mk a b n := ⟨_, _, _, (mk_fst_snd p).symm⟩
    obtain ⟨a', b', n', rfl⟩ : ∃ a' b' n', q = mk a' b' n' := ⟨_, _, _, (mk_fst_snd q).symm⟩
    rw [mk_mul_mk, flip_mk, flip_mk, flip_mk, mk_mul_mk]
    refine mk_eq_mk_iff.mpr ⟨hA _ _, hA _ _, ?_⟩
    rw [hc, hc]
    exact add_comm _ _
  star_add p q := by
    obtain ⟨a, b, n, rfl⟩ : ∃ a b n, p = mk a b n := ⟨_, _, _, (mk_fst_snd p).symm⟩
    obtain ⟨a', b', n', rfl⟩ : ∃ a' b' n', q = mk a' b' n' := ⟨_, _, _, (mk_fst_snd q).symm⟩
    rw [mk_add_mk, flip_mk, flip_mk, flip_mk, mk_add_mk]

end Flip

end Triangular

/-! ### The Jacobson radical of a product, and of a trivial square-zero extension -/

/-! ### The Jacobson radical of a trivial square-zero extension -/

namespace TrivSqZeroExt

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- The projection `TrivSqZeroExt R M → R` as a ring homomorphism (Mathlib's `fstHom` is an
`AlgHom` and needs a commutative base ring). -/
def fstRingHom (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M] : TrivSqZeroExt R M →+* R where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

@[simp] theorem fstRingHom_apply (x : TrivSqZeroExt R M) : fstRingHom R M x = x.fst := rfl

/-- **The Jacobson radical of a trivial square-zero extension**: `x ∈ J(R ⋉ M)` exactly when
`x.fst ∈ J(R)`.  (The square-zero ideal `M` is nil, hence contained in the radical, and the
quotient by it is `R`.)  For a triangular ring this is
`J([[A, N], [0, B]]) = [[J(A), N], [0, J(B)]]`. -/
theorem mem_jacobson_iff {x : TrivSqZeroExt R M} :
    x ∈ Ring.jacobson (TrivSqZeroExt R M) ↔ x.fst ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h y
    have hy := h (TrivSqZeroExt.inl y)
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl] at hy
    exact hy
  · intro h y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
      TrivSqZeroExt.fst_mul]
    exact h y.fst

/-- `J(R ⋉ M)` is the preimage of `J(R)` under the projection. -/
theorem jacobson_eq_comap :
    Ring.jacobson (TrivSqZeroExt R M) = (Ring.jacobson R).comap (fstRingHom R M) :=
  Ideal.ext fun _ => mem_jacobson_iff

/-- When `R` is semiprimitive, `J(R ⋉ M)` is exactly the square-zero ideal `M`. -/
theorem coe_jacobson_eq_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) :
    (Ring.jacobson (TrivSqZeroExt R M) : Set (TrivSqZeroExt R M)) = {x | x.fst = 0} := by
  ext x
  rw [SetLike.mem_coe, mem_jacobson_iff, h]
  simp

/-- The Jacobson radical of a trivial square-zero extension over a semiprimitive ring squares to
zero; in particular it is nilpotent. -/
theorem jacobson_mul_self_eq_bot_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) :
    Ring.jacobson (TrivSqZeroExt R M) * Ring.jacobson (TrivSqZeroExt R M) = ⊥ := by
  have hfst : ∀ p : TrivSqZeroExt R M, p ∈ Ring.jacobson (TrivSqZeroExt R M) → p.fst = 0 := by
    intro p hp
    have := mem_jacobson_iff.mp hp
    rwa [h, Ideal.mem_bot] at this
  refine le_antisymm (Submodule.mul_le.2 fun p hp q hq => ?_) bot_le
  refine Ideal.mem_bot.2 (TrivSqZeroExt.ext ?_ ?_)
  · rw [TrivSqZeroExt.fst_mul, hfst p hp, zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_mul, hfst p hp, hfst q hq, zero_smul, MulOpposite.op_zero, zero_smul,
      add_zero, TrivSqZeroExt.snd_zero]

/-- Consequence: over a semiprimitive `R`, `J(R ⋉ M)` is a nilpotent ideal. -/
theorem isNilpotent_jacobson_of_jacobson_eq_bot (h : Ring.jacobson R = ⊥) :
    IsNilpotent (Ring.jacobson (TrivSqZeroExt R M)) := by
  refine ⟨2, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
  exact jacobson_mul_self_eq_bot_of_jacobson_eq_bot h

end TrivSqZeroExt

/-! ### Consequences for triangular rings -/

/-- The off-diagonal entries of a triangular ring always lie in its Jacobson radical: their
diagonal part is `0`.  (They form a square-zero two-sided ideal.) -/
theorem Triangular.off_mem_jacobson {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
    [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] (n : N) :
    (Triangular.off n : Triangular A B N) ∈ Ring.jacobson (Triangular A B N) := by
  refine TrivSqZeroExt.mem_jacobson_iff.mpr ?_
  rw [Triangular.off, Triangular.fst_mk, show ((0 : A), (0 : B)) = (0 : A × B) from rfl]
  exact Ideal.zero_mem _

/-- A triangular ring with a nonzero bimodule is never semiprimitive. -/
theorem Triangular.jacobson_ne_bot {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
    [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] [Nontrivial N] :
    Ring.jacobson (Triangular A B N) ≠ ⊥ := by
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  intro h
  have := Triangular.off_mem_jacobson (A := A) (B := B) n
  rw [h, Ideal.mem_bot] at this
  exact hn (Triangular.off_eq_zero_iff.mp this)

/-- A triangular ring with a nonzero bimodule is never reduced: the off-diagonal entries are
square-zero. -/
theorem Triangular.not_isReduced {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
    [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] [Nontrivial N] :
    ¬ IsReduced (Triangular A B N) := by
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  intro h
  exact hn (Triangular.off_eq_zero_iff.mp
    (h.eq_zero _ (Triangular.isNilpotent_off (A := A) (B := B) n)))

/-- The Jacobson radical of a product ring is the product of the Jacobson radicals. -/
theorem mem_jacobson_prod_iff {A B : Type*} [Ring A] [Ring B] {p : A × B} :
    p ∈ Ring.jacobson (A × B) ↔ p.1 ∈ Ring.jacobson A ∧ p.2 ∈ Ring.jacobson B := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h
    refine ⟨fun y => ?_, fun z => ?_⟩
    · exact ((Prod.isUnit_iff.mp (h (y, 0))).1)
    · exact ((Prod.isUnit_iff.mp (h (0, z))).2)
  · rintro ⟨h₁, h₂⟩ y
    exact Prod.isUnit_iff.mpr ⟨h₁ y.1, h₂ y.2⟩

/-- A product of two semiprimitive rings is semiprimitive. -/
theorem jacobson_prod_eq_bot {A B : Type*} [Ring A] [Ring B]
    (hA : Ring.jacobson A = ⊥) (hB : Ring.jacobson B = ⊥) : Ring.jacobson (A × B) = ⊥ := by
  refine le_antisymm (fun p hp => ?_) bot_le
  obtain ⟨h₁, h₂⟩ := mem_jacobson_prod_iff.mp hp
  rw [hA, Ideal.mem_bot] at h₁
  rw [hB, Ideal.mem_bot] at h₂
  exact Ideal.mem_bot.2 (Prod.ext h₁ h₂)

/-- The Jacobson radical of a division ring is trivial. -/
theorem jacobson_eq_bot_of_divisionRing (K : Type*) [DivisionRing K] : Ring.jacobson K = ⊥ :=
  have : (⊥ : Ideal K).IsMaximal := Ideal.bot_isMaximal
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

/-- `ℤ` is semiprimitive: if `1 + y n` is a unit of `ℤ` for every `y`, then taking `y = 1` and
`y = -1` pins `n` to `0`. -/
theorem jacobson_int_eq_bot : Ring.jacobson ℤ = ⊥ := by
  refine le_antisymm (fun n hn => ?_) bot_le
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hn
  have h₁ := Int.isUnit_iff.mp (hn 1)
  have h₂ := Int.isUnit_iff.mp (hn (-1))
  refine Ideal.mem_bot.2 ?_
  omega

end DartLean
