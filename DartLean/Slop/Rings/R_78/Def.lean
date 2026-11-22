module

public import DartLean.Slop.Rings.R_39.Def
public import DartLean.Slop.Rings.R_57.Def
public import DartLean.Slop.Injectivity.Essential

@[expose] public section

namespace DartLean

/-! # `RING_000078` — Page's left-not-right FPF ring

DART: *let `Q` be a commutative, non-Artinian, self-injective von Neumann regular ring: we choose
`Q = R_57`.  Let `M` be a maximal ideal which is essential as a submodule of `Q`.  Let `S = Q/M`
and `D = End_Q(S)`.  The ring is `R = [[Q, S], [0, D]]`.*

The concrete witnesses:

* `Q = R_57 = ∏_{i=1}^∞ F₂` (`Q_78_eq_R_57` — DART's `RING_000057` is literally this type), a
  Boolean, hence von Neumann regular, commutative ring;
* `M = I_39 prm`, the nil-germ ideal of the non-principal ultrafilter `prm` (see "The parameter"
  below), built for `RING_000039` (`DartLean/Slop/Rings/R_39/Def.lean`) over the *same* ring
  `∏F₂`: it is maximal (`M_78_isMaximal`) and essential as an ideal
  (`M_78_isEssential_elementwise`), which is exactly what DART asks of `M`;
* `S = Q/M`;
* `D = End_Q(S)`.  Because `Q` is commutative and `S = Q/M` is a cyclic `Q`-module, `D ≅ Q/M`
  as a ring (`D_78EquivEnd`), so `D` is realized here as `Q/M` itself.  This also removes the
  usual left/right subtlety: `End` acts on `S` on the *right*, i.e. `S` is a module over `Dᵐᵒᵖ`,
  but `D` here is commutative, so the two agree;
* `R = [[Q, S], [0, D]]` via the `Triangular` recipe of `DartLean/Slop/Triangular/TriangularRing.lean`.

DART records no cardinality for `RING_000078`; its recorded dimensions are composition length `∞`
(both sides).  Of its two recorded subsets, the right singular ideal `{0}` DART itself marks as
*derived* from right nonsingularity, and the left singular ideal is
`[[0, S], [0, 0]]` (`R_78_singularIdeal_eq`).
-/

/-! ### The parameter

DaRT fixes `Q = R_57 = ∏F₂` but leaves `M` free: *"a maximal ideal which is essential as a
submodule of `Q`"*.  As for `RING_000039` (see `R_39.Param`), these ideals are exactly the
nil-germ ideals of the non-principal ultrafilters on `ℕ`, so `R_78.Param` is `R_39.Param`.

**The choice is material.**  For `R_U = [[Q, Q/M_U], [0, Q/M_U]]` the centre is
`{(q, 0, π(q))} ≅ Q`, the Jacobson radical is `[[0, Q/M_U], [0, 0]]`, and the central elements
annihilating it are exactly `M_U`; so `R_U ≅ R_V` forces an automorphism of `∏F₂` (a permutation
of `ℕ`) carrying `U` to `V`, and there are `2^𝔠` isomorphism types.  Every fact in this repo about
`R_78` is therefore proved for every `prm`. -/

/-- DaRT's free parameter for `RING_000078`: the maximal essential ideal `M` of `Q = ∏F₂`, encoded
(as for `RING_000039`) by a non-principal ultrafilter on `ℕ`. -/
abbrev R_78.Param : Type := R_39.Param

/-- Vacuity guard: an empty `Param` would make every cell about `R_78` vacuously true. -/
instance R_78.Param.nonempty : Nonempty R_78.Param := R_39.Param.nonempty

variable {prm : R_78.Param}

/-! ### `Q`, `M`, `S`, `D` -/

/-- `Q = R_57 = ∏_{i=1}^∞ F₂`. -/
abbrev Q_78 : Type := S_39

/-- DART's `Q` for `RING_000078` *is* its `RING_000057`. -/
theorem Q_78_eq_R_57 : Q_78 = R_57 := rfl

/-- `M`: a maximal ideal of `Q` which is essential as a submodule of `Q_Q` — the nil-germ ideal of
a non-principal ultrafilter, reused from `RING_000039`. -/
noncomputable def M_78 (prm : R_78.Param) : Ideal Q_78 := (I_39 prm)

theorem M_78_isMaximal : (M_78 prm).IsMaximal := I_39_isMaximal

/-- `M` is essential as an ideal of `Q`, elementwise: every nonzero `a` has a nonzero multiple in
`M`. -/
theorem M_78_isEssential_elementwise (a : Q_78) (ha : a ≠ 0) :
    ∃ b : Q_78, a * b ≠ 0 ∧ a * b ∈ (M_78 prm) := I_39_isEssential_elementwise prm a ha

/-- `S = Q/M`, a simple `Q`-module. -/
abbrev S_78 (prm : R_78.Param) : Type := (A_39 prm)

/-- `D = End_Q(S)`, realized as `Q/M` (see `D_78EquivEnd`). -/
abbrev D_78 (prm : R_78.Param) : Type := (A_39 prm)

/-! ### `D ≅ End_Q(S)` -/

/-- Multiplication by `c ∈ Q/M` is a `Q`-endomorphism of `S = Q/M`. -/
noncomputable def D_78toEnd : (D_78 prm) →+* Module.End Q_78 (S_78 prm) where
  toFun c :=
    { toFun := fun x => c * x
      map_add' := fun x y => mul_add c x y
      map_smul' := fun q x => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        ring }
  map_one' := by ext; simp
  map_mul' c c' := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' c c' := by ext; simp [add_mul]

@[simp] theorem D_78toEnd_apply (c : (D_78 prm)) (x : (S_78 prm)) : D_78toEnd c x = c * x := rfl

/-- **`D = End_Q(S) ≅ Q/M`.**  A `Q`-endomorphism `g` of the cyclic module `S = Q/M` is
multiplication by `g 1`: every `x ∈ S` is `q • 1` for some `q ∈ Q`. -/
noncomputable def D_78EquivEnd : (D_78 prm) ≃+* Module.End Q_78 (S_78 prm) := by
  refine RingEquiv.ofBijective D_78toEnd ⟨fun c c' h => ?_, fun g => ⟨g 1, ?_⟩⟩
  · have := congrArg (fun f : Module.End Q_78 (S_78 prm) => f 1) h
    simpa using this
  · refine LinearMap.ext fun x => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := (I_39 prm)) x
    have hx : (q • (1 : (S_78 prm))) = (Ideal.Quotient.mk (I_39 prm) q : (S_78 prm)) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    calc D_78toEnd (g 1) (Ideal.Quotient.mk (I_39 prm) q)
        = g 1 * (Ideal.Quotient.mk (I_39 prm) q : (S_78 prm)) := rfl
      _ = (Ideal.Quotient.mk (I_39 prm) q : (S_78 prm)) * g 1 := mul_comm _ _
      _ = q • g 1 := by rw [Algebra.smul_def]; rfl
      _ = g (q • (1 : (S_78 prm))) := (map_smul g q 1).symm
      _ = g (Ideal.Quotient.mk (I_39 prm) q) := by rw [hx]

/-! ### The bimodule `S` and the ring `R` -/

/-- The off-diagonal entry of `RING_000078`: `S = Q/M`, as a `(Q, D)`-bimodule. -/
def R_78N (prm : R_78.Param) : Type := (A_39 prm)

namespace R_78N

noncomputable instance : AddCommGroup (R_78N prm) := inferInstanceAs (AddCommGroup (A_39 prm))
noncomputable instance : Module Q_78 (R_78N prm) := inferInstanceAs (Module Q_78 (A_39 prm))
instance : Nontrivial (R_78N prm) := inferInstanceAs (Nontrivial (A_39 prm))

/-- Read an element of `S` as an off-diagonal entry. -/
def of (q : (A_39 prm)) : (R_78N prm) := q

/-- Read an off-diagonal entry as an element of `S`. -/
def val (n : (R_78N prm)) : (A_39 prm) := n

@[simp] theorem val_of (q : (A_39 prm)) : val (of q) = q := rfl
@[simp] theorem of_val (n : (R_78N prm)) : of (val n) = n := rfl

/-- `D = Q/M` is commutative, so its right action on `S` is its own multiplication read through
`(·)ᵐᵒᵖ`. -/
noncomputable instance : Module (D_78 prm)ᵐᵒᵖ (R_78N prm) :=
  Module.compHom (A_39 prm) ((RingEquiv.toOpposite (A_39 prm)).symm : (A_39 prm)ᵐᵒᵖ →+* (A_39 prm))

instance : SMulCommClass Q_78 (D_78 prm)ᵐᵒᵖ (R_78N prm) := by
  refine ⟨fun q d n => ?_⟩
  change (q • (d.unop * val n) : (A_39 prm)) = d.unop * (q • val n)
  rw [Algebra.smul_def, Algebra.smul_def]
  ring

end R_78N

/-- **DART's `RING_000078`**: Page's ring `[[Q, S], [0, D]]`. -/
@[implicit_reducible]
noncomputable def R_78 (prm : R_78.Param) := Triangular Q_78 (D_78 prm) (R_78N prm)

noncomputable instance : Ring (R_78 prm) := inferInstanceAs (Ring (Triangular Q_78 (D_78 prm) (R_78N prm)))

instance : Nontrivial (R_78 prm) := inferInstanceAs (Nontrivial (Triangular Q_78 (D_78 prm) (R_78N prm)))

/-- `R_78` is not commutative — DART's `is_commutative = false` and `PROP_000001 = false`. -/
theorem R_78_not_forall_mul_comm : ¬ ∀ p q : (R_78 prm), p * q = q * p :=
  Triangular.not_forall_mul_comm (A := Q_78) (B := (D_78 prm)) (N := (R_78N prm))

section MatrixNotation
open MulOpposite

/-! ### `R_78`-typed matrix notation

These give `mk78 a b n = [[a, n], [0, b]]` the *declared* type `R_78`, so that `*` and `+` on
them always elaborate with `R_78`s own `Ring` instance rather than the generic `Triangular`
one (the two are defeq but not syntactically equal, which otherwise breaks `rw`). -/

/-- `[[a, n], [0, b]]`, with the declared type `R_78` (so that `*` and `+` always pick up
`R_78`'s own ring instance rather than the generic `Triangular` one). -/
noncomputable def mk78 (a : Q_78) (b : (D_78 prm)) (n : (R_78N prm)) : (R_78 prm) := Triangular.mk a b n

@[simp] theorem mk78_fst (a : Q_78) (b : (D_78 prm)) (n : (R_78N prm)) : (mk78 a b n).fst = (a, b) :=
  Triangular.fst_mk a b n
@[simp] theorem mk78_snd_val (a : Q_78) (b : (D_78 prm)) (n : (R_78N prm)) : (mk78 a b n).snd.val = n := by
  rw [mk78, Triangular.snd_mk]; rfl

theorem mk78_fst_snd (x : (R_78 prm)) : mk78 x.fst.1 x.fst.2 x.snd.val = x := Triangular.mk_fst_snd x

theorem mk78_eq_iff {a a' : Q_78} {b b' : (D_78 prm)} {n n' : (R_78N prm)} :
    mk78 a b n = mk78 a' b' n' ↔ a = a' ∧ b = b' ∧ n = n' := Triangular.mk_eq_mk_iff

@[simp] theorem mk78_zero : (mk78 0 0 0 : R_78 prm) = 0 := Triangular.mk_zero_zero_zero
@[simp] theorem mk78_one : (mk78 1 1 0 : R_78 prm) = 1 := Triangular.mk_one_one_zero

theorem mk78_eq_zero_iff {a : Q_78} {b : (D_78 prm)} {n : (R_78N prm)} :
    mk78 a b n = 0 ↔ a = 0 ∧ b = 0 ∧ n = 0 := by
  rw [← mk78_zero, mk78_eq_iff]

theorem mk78_add (a a' : Q_78) (b b' : (D_78 prm)) (n n' : (R_78N prm)) :
    mk78 a b n + mk78 a' b' n' = mk78 (a + a') (b + b') (n + n') := Triangular.mk_add_mk a a' b b' n n'

theorem R_78_fst_mul (x y : (R_78 prm)) : (x * y).fst = x.fst * y.fst := Triangular.fst_mul x y
theorem R_78_snd_mul (x y : (R_78 prm)) :
    (x * y).snd = x.fst • y.snd + (op y.fst) • x.snd := Triangular.snd_mul x y

/-- The product of two elements of `R_78`, in matrix normal form. -/
theorem R_78_mul (x y : (R_78 prm)) : x * y =
    mk78 (x.fst.1 * y.fst.1) (x.fst.2 * y.fst.2)
      (x.fst.1 • y.snd.val + (op y.fst.2 : (D_78 prm)ᵐᵒᵖ) • x.snd.val) := by
  refine Triangular.ext ?_ ?_
  · rw [R_78_fst_mul, mk78, Triangular.fst_mk]; rfl
  · rw [R_78_snd_mul, mk78, Triangular.snd_mk, TriBimod.smul_def, TriBimod.op_smul_def]; rfl

@[simp] theorem mk78_mul_mk78 (a a' : Q_78) (b b' : (D_78 prm)) (n n' : (R_78N prm)) :
    mk78 a b n * mk78 a' b' n' = mk78 (a * a') (b * b') (a • n' + (op b' : (D_78 prm)ᵐᵒᵖ) • n) := by
  rw [R_78_mul]; simp

theorem R_78N_val_inj {m m' : (R_78N prm)} (h : m.val = m'.val) : m = m' := h

@[simp] theorem R_78N_val_add (m m' : (R_78N prm)) : (m + m').val = m.val + m'.val := rfl
@[simp] theorem R_78N_val_zero : (0 : (R_78N prm)).val = 0 := rfl

/-! ### The three matrix units used below -/

noncomputable def e78 (prm : R_78.Param) : (R_78 prm) := mk78 1 0 0
noncomputable def f78 (prm : R_78.Param) : (R_78 prm) := mk78 0 1 0
noncomputable def n78 (prm : R_78.Param) : (R_78N prm) := R_78N.of 1
noncomputable def o78 (prm : R_78.Param) : (R_78 prm) := mk78 0 0 (n78 prm)

@[simp] theorem n78_val : (n78 prm).val = 1 := rfl

theorem n78_ne_zero : (n78 prm) ≠ 0 := by
  intro h
  have : (1 : (A_39 prm)) = 0 := congrArg R_78N.val h
  exact one_ne_zero this

end MatrixNotation

/-! ### The left singular ideal

DART's `SUBSET_000006` for `RING_000078`: `Z(_R R) = [[0, S], [0, 0]]`, the strictly upper
triangular matrices.  A general essentiality lemma is proved first (the elementwise criterion
`isEssential_of_forall_exists_mul` is in `DartLean/Slop/Injectivity/Essential.lean`). -/

/-- **A witness that a left ideal is not essential**: a nonzero `u` whose principal left ideal
`Ru` meets `I` only in `0`. -/
theorem not_isEssential_of_span_singleton {R : Type*} [Ring R] {I : Ideal R} {u : R} (hu : u ≠ 0)
    (h : ∀ s : R, s * u ∈ I → s * u = 0) : ¬ IsEssential I := by
  intro hI
  refine hI (Ideal.span {u}) (by simpa [Submodule.span_singleton_eq_bot] using hu) ?_
  refine le_bot_iff.mp fun y hy => ?_
  obtain ⟨hyI, hyK⟩ := hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hyK
  rw [smul_eq_mul] at hyI ⊢
  exact Submodule.mem_bot _ |>.mpr (h s hyI)

/-- `Q = ∏F₂` is Boolean; this is `R_57_sq` read at `Q_78`. -/
theorem Q_78_sq (x : Q_78) : x * x = x := R_57_sq x

theorem R_78N_val_smul (q : Q_78) (m : (R_78N prm)) :
    (q • m : (R_78N prm)).val = (Ideal.Quotient.mk (I_39 prm) q) * m.val := by
  change (q • m.val : (A_39 prm)) = _
  rw [Algebra.smul_def]; rfl

/-- `M = I_39` kills `S`, so an entry of `M` annihilates the whole off-diagonal bimodule. -/
theorem R_78N_smul_eq_zero_of_mem {q : Q_78} (hq : q ∈ (I_39 prm)) (m : (R_78N prm)) :
    (q • m : (R_78N prm)) = 0 := by
  have h : (q • m : (R_78N prm)).val = 0 := by
    rw [R_78N_val_smul, (Ideal.Quotient.eq_zero_iff_mem).mpr hq, zero_mul]
  exact h

theorem R_78N_val_op_smul (d : (D_78 prm)) (m : (R_78N prm)) :
    ((MulOpposite.op d) • m : (R_78N prm)).val = d * m.val := rfl

theorem R_78N_eq_zero_of_val {m : (R_78N prm)} (h : m.val = 0) : m = 0 := h

attribute [dart_ring] R_78

end DartLean
