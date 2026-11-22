module

public import DartLean.Slop.Matrix.CompressiblePrimeMinimal
public import DartLean.Slop.Endomorphism.EndModFiniteRankNotMax
public import DartLean.Slop.RingProperties.P_148.Meta
public import DartLean.Slop.EventuallyToeplitz.SterSCornerE00
public import DartLean.Slop.Endomorphism.EndModFiniteRankNotSemiArtinian
public import DartLean.Slop.Socle.MaxRingSemiArtinian
public import DartLean.Slop.RingProperties.P_177.Meta
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.Rings.R_83.Row0
public import DartLean.Slop.RingTheorems.T_133
public import DartLean.Slop.RingProperties.P_53.Meta
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.EventuallyToeplitz.Assembly
public import DartLean.Slop.Rings.R_83.TopRow

@[expose] public section

/-! # `R_83`: ring-property facts

Proofs of `P_m` facts about `R_83` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

/- `R_83 prm` unfolds to the noncommutative subring `↥(SterS.sub _ _)`; every instance search on
that type otherwise tries `Subring.toCommRing`, whose failing `Subring` unification costs ~0.3 s
each time (over half this file's elaboration time). -/
attribute [-instance] Subring.toCommRing

section

/-- **`RING_000083` is prime** (`PROP_000009`): if `a_{ip} ≠ 0` and `b_{qk} ≠ 0`, pick `v` with
`b_{qk} v ≠ 0` and `u ∈ f₁V` with `a_{ip} u ≠ 0`, and a rank-one `c ∈ C` with
`c (b_{qk} v) = u` (`R_83.exists_cEnd_apply_eq`); then the `(i, k)` entry of `a (c E_{pq}) b` is
`a_{ip} c b_{qk} ≠ 0` -/
@[dart_ring_property]
theorem P_9_R_83 (prm : R_83.Param.{u}) : P_9 (R_83 prm) :=
  fun a b h => R_83.SterSMU.prime (F := F_83 prm) (F' := F'_83 prm) a b h

end

section

/-- **`RING_000083` is not Dedekind-finite** (`PROP_000041`): Šter's shifts `v u = 1` but
`u v ≠ 1`. -/
@[dart_ring_property]
theorem not_P_41_R_83 (prm : R_83.Param.{u}) : ¬ P_41 (R_83 prm) := by
  intro h
  have : IsDedekindFiniteMonoid (R_83 prm) := h
  have h1 : (SterS.vShift (A := R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm) : R_83 prm) *
      SterS.uShift (A := R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm) = 1 :=
    SterS.vShift_mul_uShift (F_83 prm)
  exact SterS.uShift_mul_vShift_ne_one (A := R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm)
    (this.mul_eq_one_symm h1)

end

section

/-- **`RING_000083` has invariant basis number** (`PROP_000044`): Šter's symbol map
`ψ : S(C, F) →+* F((X))` lands in a field, and IBN pulls back along ring homomorphisms. -/
@[dart_ring_property]
theorem P_44_R_83 (prm : R_83.Param.{u}) : P_44 (R_83 prm) :=
  invariantBasisNumber_of_ringHom
    (SterS.symbol (R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm))

end

section

universe u

open SterS R_83

/-- **`RING_000083` is not π-regular** (`PROP_000046`).  Šter–Bergman's row-0 argument: with the
shift `a = shC` along the second `Nat.pair` index and `yₖ = πC (pair k 0)` (image
`F' v_{(k,0)}`), let `x = row0 (a, y₀, y₁, …)`.  Then `xⁿ = row0 (aⁿ, aⁿ⁻¹y₀, aⁿ⁻¹y₁, …)`, and
if `xⁿ z xⁿ = xⁿ`, the `(0, 0)` entry `c` of `xⁿ z` satisfies `c · aⁿ⁻¹yₖ = aⁿ⁻¹yₖ` for all `k`,
while `c` is a finite sum `∑ᵢ (xⁿ)₀ᵢ zᵢ₀`.  The projection `π` onto coordinate
`pair k (n − 1) + 1`, for `k + 1` past the support of column `0` of `z`, kills `c` but not
`aⁿ⁻¹yₖ`. -/
@[dart_ring_property]
theorem not_P_46_R_83 (prm : R_83.Param.{u}) : ¬ P_46 (R_83 prm) := by
  intro h
  let ρ : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun j =>
    Nat.casesOn (motive := fun _ => R_83.C (F_83 prm) (F'_83 prm)) j
      (shC (F_83 prm) (F'_83 prm)) fun k => πC (F_83 prm) (F'_83 prm) (Nat.pair k 0)
  let a : R_83 prm := ⟨DartLean.SterS.rowMat' ρ, R_83.topRow'_mem_sub (F_83 prm) ρ⟩
  obtain ⟨z, n, hn, hz⟩ := h a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let ρ' : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun j => shC (F_83 prm) (F'_83 prm) ^ m * ρ j
  have hpow : (a ^ (m + 1)).val = DartLean.SterS.rowMat' ρ' := by
    rw [SubmonoidClass.coe_pow]
    exact topRow'_pow ρ m
  set k := (z.val (e 0)).support.sup id with hk
  have hz0 : entry z.val (k + 1) 0 = 0 := Finsupp.notMem_support_iff.1 fun hmem => by
    have := Finset.le_sup (f := id) hmem
    rw [← hk] at this
    simp at this
  have hπ : ∀ i, i ≠ k + 1 → πC (F_83 prm) (F'_83 prm) (Nat.pair k m) * ρ' i = 0 := by
    intro i hi
    rcases i with _ | i'
    · exact πC_mul_shC_pow_mul_shC k m
    · exact πC_mul_shC_pow_mul_πC_of_ne (show i' ≠ k by omega)
  have hval := congrArg (fun y : R_83 prm => entry y.val 0 (k + 1)) hz
  change entry ((a ^ (m + 1)).val * z.val * (a ^ (m + 1)).val) 0 (k + 1)
    = entry (a ^ (m + 1)).val 0 (k + 1) at hval
  rw [hpow, entry_mul_topRow', DartLean.SterS.entry_rowMat', ite_eq_left rfl] at hval
  have hc := mul_entry_topRow'_mul (πC (F_83 prm) (F'_83 prm) (Nat.pair k m)) ρ' (k + 1) hπ z.val 0
  rw [hz0, mul_zero] at hc
  apply πC_mul_shC_pow_mul_πC_ne_zero (F := F_83 prm) (F' := F'_83 prm) k m
  change πC (F_83 prm) (F'_83 prm) (Nat.pair k m) * ρ' (k + 1) = 0
  rw [← hval, ← mul_assoc, hc, zero_mul]

end

section

/-! ### `RING_000083` is not clean (`PROP_000052`)

DaRT records `PROP_000052` for `RING_000083` as `has = false`.  `R_83 = S(C, F)` is Šter's
counterexample to Morita invariance of cleanness (J. Šter, *The clean property is not a Morita
invariant*, Journal of Algebra **420** (2014), 15–38), and the cell is the `k = 1` instance of his
**Theorem 6.2** (p. 33): *`Mₖ(S)` is clean if and only if `k` is a multiple of `n`* — at `k = 1`
this says `S` is clean iff `n = 1`, and `R_83.Param` carries `2 ≤ n`
(`docs/definition_deviations.md`, row `R_083`).

Šter's proof goes through `K₀`/`K₁` and Perera's unit-lifting theorem.  The proof here is
elementary and uses no `K`-theory:

1. The witness is `A = toepS (X⁻¹)`, the forward shift.  If `A = E + U` with `E` idempotent and
   `U` a unit, the symbol `ψ(E) ∈ F((X))` is `0` or `1`, so after correcting by the Toeplitz unit
   of `(1 − X)⁻¹` there is a unit of `M_ℕ(C)` agreeing with the shift from some row `h + 1` on,
   and comparing kernels of the projection to the coordinates `≥ h + 1` gives `C^h ≅ C^{h+1}` as
   right `C`-modules (`SterS.nonempty_linearEquiv_of_clean_xInvL`, `DartLean/Slop/EventuallyToeplitz/SterSShiftUnit.lean`).
2. `C^a ≅ C^b` forces `n ∣ a − b` (`R_83.dvd_sub_of_linearEquiv`, `R_83/FreeRank.lean`): the
   isomorphism induces an `F`-linear map `V^a → V^b` of Fredholm index `(a − b)(n − 1)` (because
   `1 − f₁ = e − eₙ` has `F`-rank `n − 1`) that is a finite-rank perturbation of an `F'`-linear
   map, whose `F`-index is divisible by `n`.

So `n ∣ −1`, contradicting `n ≥ 2`.
-/

/-- **`PROP_000052` ("clean") fails for `RING_000083`.** -/
@[dart_ring_property]
theorem not_P_52_R_83 (prm : R_83.Param.{u}) : ¬ P_52 (R_83 prm) := by
  intro h
  obtain ⟨e, u, he, hu, hsum⟩ := h (SterS.toepS (SterS.xInvL (F_83 prm)))
  obtain ⟨m, ⟨L⟩⟩ := SterS.nonempty_linearEquiv_of_clean_xInvL
    (A := R_83.C (F_83 prm) (F'_83 prm)) he hu hsum
  have hdvd := R_83.dvd_sub_of_linearEquiv L
  have hn : Module.finrank (F_83 prm) (F'_83 prm) = prm.n :=
    Module.finrank_eq_of_rank_eq prm.rank_eq
  rw [hn, show ((m : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 by push_cast; ring, dvd_neg] at hdvd
  have := Int.eq_one_of_dvd_one (by positivity) hdvd
  have h2 := prm.two_le
  omega

end

section

/-! ### `RING_000083` is weakly clean (`PROP_000053`)

DaRT's source argument is Šter's extension theorem (J. Šter, *Weakly clean rings*, J. Algebra
**401** (2014), 1–12, Theorem 4.5) applied to the ideal `I_S = ker ψ`. It is not needed here:
`Mₙ(R_83)` is clean (`DartLean.Ster2014.P_52_matrix_R_83'`, Šter, *The clean property is not a Morita invariant*,
J. Algebra **420** (2014), Theorem 6.2), hence weakly clean (`T_133`), and weak cleanness passes
to the full corner `R_83 ≅ E₀₀ Mₙ(R_83) E₀₀` (`MP_8_P_53`, Šter 2014 Proposition 2.5). -/

/-- `R_83` is weakly clean: a full corner of the clean ring `Mₙ(R_83)`. -/
@[dart_ring_property]
theorem P_53_R_83 (prm : R_83.Param.{u}) : P_53 (R_83 prm) :=
  FullCornerOf.left_of_MP_8 MP_8_P_53
    (MatrixPatterns.fullCornerOf (B := R_83 prm) (n := prm.n) (by have := prm.two_le; omega))
    (T_133 (DartLean.Ster2014.P_52_matrix_R_83' prm))

end

section

universe u

open SterS R_83

/-- A right Rickart ring: `r.ann(x) = eR` with `x e = 0`. -/
theorem R_83.exists_of_P_72_right {R : Type*} [Ring R] (h : P_72.right R) (x : R) :
    ∃ e : R, x * e = 0 ∧ ∀ w, x * w = 0 → w = e * w := by
  obtain ⟨p, hc⟩ := h (MulOpposite.op x)
  set L := LinearMap.ker (LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op x)) with hL
  have hmem : ∀ r : Rᵐᵒᵖ, r ∈ L ↔ x * r.unop = 0 := fun r => by
    rw [hL, LinearMap.mem_ker, LinearMap.mulRight_apply, ← MulOpposite.unop_inj]
    simp
  have h1 : (1 : Rᵐᵒᵖ) ∈ L ⊔ p := by rw [hc.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  refine ⟨y.unop, (hmem y).1 hy, fun w hw => ?_⟩
  have hwL : MulOpposite.op w ∈ L := (hmem _).2 (by simpa using hw)
  have hz' : MulOpposite.op w * z ∈ p := p.smul_mem _ hz
  have hz1 : z = 1 - y := by rw [← hyz]; abel
  have hzL : MulOpposite.op w * z ∈ L := by
    rw [hz1, mul_sub, mul_one]
    exact L.sub_mem hwL (L.smul_mem _ hy)
  have h0 := (Submodule.disjoint_def.mp hc.disjoint) _ hzL hz'
  have h2 : MulOpposite.op w = MulOpposite.op w * y := by
    calc MulOpposite.op w = MulOpposite.op w * (y + z) := by rw [hyz, mul_one]
      _ = MulOpposite.op w * y := by rw [mul_add, h0, add_zero]
  have h3 := congrArg MulOpposite.unop h2
  simpa using h3

/-- **`RING_000083` is not right Rickart** (`PROP_000072`, right side).  With orthogonal
idempotents `gₖ = πC k` of `C`, `x = row0 (g₀, g₁, …)`: if `r.ann(x) = eS` then, for `H` past
the `F`-tail of `e`, `g_H e_{HH} = 0` forces the scalar `e_{HH}` to be `0`; but
`(1 − g_H) E_{HH} ∈ r.ann(x)` gives `1 − g_H = e_{HH}(1 − g_H) = 0`, i.e. `g_H = 1`,
contradicting `g_H g_{H+1} = 0`. -/
@[dart_ring_property]
theorem not_P_72_right_R_83 (prm : R_83.Param.{u}) : ¬ P_72.right (R_83 prm) := by
  intro h
  let g : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun k => πC (F_83 prm) (F'_83 prm) k
  let x : R_83 prm := ⟨DartLean.SterS.rowMat' g, R_83.topRow'_mem_sub (F_83 prm) g⟩
  obtain ⟨e, hxe, he⟩ := exists_of_P_72_right h x
  obtain ⟨H, hH⟩ := e.property.2
  obtain ⟨lam, hlam⟩ := hH H H le_rfl
  have h1 : πC (F_83 prm) (F'_83 prm) H * entry e.val H H = 0 := by
    have := mul_entry_topRow'_mul (πC (F_83 prm) (F'_83 prm) H) g H
      (fun i hi => πC_orth (Ne.symm hi)) e.val H
    rw [πC_idem] at this
    rw [← this]
    have hx0 : (x * e).val = 0 := congrArg Subtype.val hxe
    change πC (F_83 prm) (F'_83 prm) H * entry (x * e).val 0 H = 0
    rw [hx0, entry_zero, mul_zero]
  have hlam0 : entry e.val H H = 0 := by
    rw [← hlam] at h1 ⊢
    rw [← Algebra.commutes, ← Algebra.smul_def] at h1
    by_cases hl : lam = 0
    · rw [hl, map_zero]
    · exact absurd (by rw [← inv_smul_smul₀ hl (πC (F_83 prm) (F'_83 prm) H), h1, smul_zero])
        (πC_ne_zero H)
  let w : R_83 prm := ⟨muAt (1 - πC (F_83 prm) (F'_83 prm) H) H H, muAt_mem_sub _ _ _ _⟩
  have hxw : x * w = 0 := Subtype.ext (ext_entry fun p q => by
    change entry (DartLean.SterS.rowMat' g * muAt (1 - πC (F_83 prm) (F'_83 prm) H) H H) p q = entry 0 p q
    rw [entry_mul_muAt, DartLean.SterS.entry_rowMat', entry_zero]
    split_ifs
    · simp only [g, mul_sub, mul_one, πC_idem, sub_self]
    · rw [zero_mul]
    · rfl)
  have hw := congrArg (fun z : R_83 prm => entry z.val H H) (he w hxw)
  change entry (muAt (1 - πC (F_83 prm) (F'_83 prm) H) H H) H H
    = entry (e.val * muAt (1 - πC (F_83 prm) (F'_83 prm) H) H H) H H at hw
  rw [entry_mul_muAt, ite_eq_left rfl, hlam0, zero_mul, entry_muAt, ite_eq_left rfl,
    ite_eq_left rfl] at hw
  have hone : πC (F_83 prm) (F'_83 prm) H = 1 := (sub_eq_zero.mp hw).symm
  have horth := πC_orth (F := F_83 prm) (F' := F'_83 prm) (show H ≠ H + 1 by omega)
  rw [hone, one_mul] at horth
  exact πC_ne_zero _ horth

end

section

universe u

open SterS

/-- A regular element (non-zero-divisor) of `S(A, F)` has nonzero symbol: if `ψ(a) = 0` then the
rows of `a` vanish from some `n` on, so `E_{nn} a = 0` with `E_{nn} ≠ 0`. -/
theorem R_83.symbol_ne_zero_of_mem_nonZeroDivisors {A : Type u} [Ring A] [Nontrivial A]
    {F : Type*} [Field F] [Algebra F A] {a : ↥(sub A F)} (ha : a ∈ nonZeroDivisors ↥(sub A F)) :
    symbol A F a ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := (symbol_eq_zero_iff a).1 h0
  let x : ↥(sub A F) := ⟨elemAt n n, elemAt_mem_sub F n n⟩
  have hx : x * a = 0 := Subtype.ext (LinearMap.ext fun v => by
    change (elemAt n n : E A) ((a : E A) v) = 0
    rw [elemAt_apply, hn v n le_rfl, Finsupp.single_zero])
  have := (mem_nonZeroDivisors_iff.mp ha).2 x hx
  exact elemAt_ne_zero (A := A) n n (congrArg Subtype.val this)

/-- In `RING_000083` every regular element is a unit: its symbol is nonzero, so by FRED
`a g a = a`, and cancelling `a` gives `a g = 1`. -/
theorem R_83.isUnit_of_mem_nonZeroDivisors (prm : R_83.Param.{u}) {a : R_83 prm}
    (ha : a ∈ nonZeroDivisors (R_83 prm)) : IsUnit a := by
  obtain ⟨g, hg⟩ := R_83.exists_quasiInverse prm a
    (R_83.symbol_ne_zero_of_mem_nonZeroDivisors ha)
  have h0 : (a * g - 1) * a = 0 := by rw [sub_mul, hg, one_mul, sub_self]
  exact isUnit_of_mul_eq_one_of_mem_nonZeroDivisors' ha
    (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 _ h0))

/-- **`RING_000083` is left Ore** (`PROP_000094`, left side): every regular element is a unit. -/
@[dart_ring_property]
theorem P_94_left_R_83 (prm : R_83.Param.{u}) : P_94.left (R_83 prm) :=
  (P_94_left_right_of_forall_isUnit fun _ hs => R_83.isUnit_of_mem_nonZeroDivisors prm hs).1

/-- **`RING_000083` is right Ore** (`PROP_000094`, right side): every regular element is a unit. -/
@[dart_ring_property]
theorem P_94_right_R_83 (prm : R_83.Param.{u}) : P_94.right (R_83 prm) :=
  (P_94_left_right_of_forall_isUnit fun _ hs => R_83.isUnit_of_mem_nonZeroDivisors prm hs).2

end

section

universe u

open SterS R_83 R_83

namespace R_83

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

/-- With `[F' : F] ≥ 2` some `F`-linear `σ : F' → F'` is not `F'`-linear. -/
theorem exists_not_semilinear (h : 2 ≤ Module.finrank F F') :
    ∃ (σ : F' →ₗ[F] F') (θ y : F'), σ (θ * y) ≠ θ * σ y := by
  let i0 : Fin (Module.finrank F F') := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank F F') := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  have hb0 : basisF F F' i0 ≠ 0 := (basisF F F').ne_zero i0
  refine ⟨proj F F' i0, basisF F F' i1 * (basisF F F' i0)⁻¹, basisF F F' i0, ?_⟩
  have h1 := proj_basis (F := F) (F' := F') i0 i1 1
  rw [one_smul, ite_eq_right hne] at h1
  have h2 := proj_basis (F := F) (F' := F') i0 i0 1
  rw [one_smul, ite_eq_left rfl] at h2
  rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one, h1, h2, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  exact ((basisF F F').ne_zero i1).symm

/-- No `c ∈ C` acts as the non-`F'`-linear `σ` on every coordinate `j + 1`: `c ∈ T = S' + I`, so
its commutator with the scalar `θ` has finite rank, but that commutator sends `y e_{j+1}` to
`(σ(θy) − θσ(y)) e_{j+1} ≠ 0` for every `j`. -/
theorem false_of_mul_αC (σ : F' →ₗ[F] F') {θ y : F'} (hσ : σ (θ * y) ≠ θ * σ y) (c : C F F')
    (hc : ∀ j, c * αC F F' j = mC F σ j * αC F F' j) : False := by
  classical
  have key : ∀ (j : ℕ) (w : F'),
      cEnd c (Finsupp.single (j + 1) w) = Finsupp.single (j + 1) (σ w) := by
    intro j w
    have := congrArg (fun d => cEnd d (Finsupp.single 1 w)) (hc j)
    simp only [cEnd_mul_apply, cEnd_αC_apply, Finsupp.single_eq_same] at this
    rw [this]
    change mσ F σ j _ = _
    rw [mσ_apply, Finsupp.single_eq_same]
  have hθ : ∀ v : V F', incl (F := F) (algebraMap F' (S' F') θ) v = θ • v := fun v => by
    rw [incl_apply, Module.algebraMap_end_apply]
  have hD := isFinRank_commutator c.val.property θ
  set D := c.val.val * incl (algebraMap F' (S' F') θ) - incl (algebraMap F' (S' F') θ) * c.val.val
    with hDdef
  have hDv : ∀ j : ℕ,
      D (Finsupp.single (j + 1) y) = Finsupp.single (j + 1) (σ (θ * y) - θ * σ y) := by
    intro j
    change cEnd c (incl (F := F) (algebraMap F' (S' F') θ) (Finsupp.single (j + 1) y))
      - incl (F := F) (algebraMap F' (S' F') θ) (cEnd c (Finsupp.single (j + 1) y)) = _
    rw [hθ, hθ, Finsupp.smul_single, smul_eq_mul, key, key, Finsupp.smul_single, smul_eq_mul,
      Finsupp.single_sub]
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional _).mpr hD
  set T0 : Finset ℕ := s.biUnion fun v => v.support
  have hle : LinearMap.range D ≤ Finsupp.supported F' F (↑T0 : Set ℕ) := by
    rw [← hs, Submodule.span_le]
    intro v hv
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro i hi
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨v, hv, hi⟩)
  have hmem := hle (LinearMap.mem_range_self D (Finsupp.single (T0.sup id + 1) y))
  rw [hDv, Finsupp.mem_supported] at hmem
  have h1 : T0.sup id + 1 ∈ T0 := Finset.mem_coe.1 (hmem (Finset.mem_coe.2
    (Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact sub_ne_zero.mpr hσ))))
  have h2 : T0.sup id + 1 ≤ T0.sup id := Finset.le_sup (f := id) h1
  omega

end R_83

/-- **`RING_000083` is not left P-injective** (`PROP_000095`, left side).  With
`αⱼ = αC j : v ↦ v₁ e_{j+1}` and `t = tC : v ↦ v₂ e₁`, let `a = row0 (αⱼ)` and
`b = row0 (αⱼ t)`.  Then `y a = 0 ⇒ y b = 0` (as `(y b)ₚⱼ = (y a)ₚⱼ t`), so `r(l(a)) ∋ b`; but
`b = a c` would give `αⱼ t = αⱼ c_{jj}` (isolate with the projection `πC j`), and `c_{jj}` is a
scalar for large `j`, while `αⱼ t` is not a scalar multiple of `αⱼ`. -/
@[dart_ring_property]
theorem not_P_95_left_R_83 (prm : R_83.Param.{u}) : ¬ P_95.left (R_83 prm) := by
  intro h
  rw [P_95_iff] at h
  let α : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun j => αC (F_83 prm) (F'_83 prm) j
  let β : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun j => α j * tC (F_83 prm) (F'_83 prm)
  let a : R_83 prm := ⟨DartLean.SterS.rowMat' α, R_83.topRow'_mem_sub (F_83 prm) α⟩
  let b : R_83 prm := ⟨DartLean.SterS.rowMat' β, R_83.topRow'_mem_sub (F_83 prm) β⟩
  obtain ⟨c, hc⟩ := h a b fun y hy => Subtype.ext (ext_entry fun p q => by
    have := congrArg (fun z : R_83 prm => entry z.val p q) hy
    change entry (y.val * DartLean.SterS.rowMat' α) p q = entry 0 p q at this
    change entry (y.val * DartLean.SterS.rowMat' β) p q = entry 0 p q
    rw [entry_mul_topRow', entry_zero] at this ⊢
    simp only [β]
    rw [← mul_assoc, this, zero_mul])
  obtain ⟨H, hH⟩ := c.property.2
  obtain ⟨lam, hlam⟩ := hH H H le_rfl
  have hval := congrArg (fun z : R_83 prm => πC (F_83 prm) (F'_83 prm) H * entry z.val 0 H) hc
  change πC (F_83 prm) (F'_83 prm) H * entry (DartLean.SterS.rowMat' β) 0 H
    = πC (F_83 prm) (F'_83 prm) H * entry (DartLean.SterS.rowMat' α * c.val) 0 H at hval
  rw [mul_entry_topRow'_mul (πC (F_83 prm) (F'_83 prm) H) α H
    (fun i hi => by simp only [α]; rw [πC_mul_αC, ite_eq_right hi]) c.val H] at hval
  rw [DartLean.SterS.entry_rowMat', ite_eq_left rfl, ← hlam] at hval
  simp only [α, β] at hval
  rw [← mul_assoc, πC_mul_αC, ite_eq_left rfl] at hval
  exact αC_mul_tC_ne H lam hval

/-- **`RING_000083` is not right P-injective** (`PROP_000095`, right side; uses `n ≥ 2`).  With
`αⱼ = αC j`, an `F`-linear but not `F'`-linear `σ : F' → F'`, and `mⱼ = mC σ j`
(`v ↦ σ(v_{j+1}) e_{j+1}`, finite rank), let `a = row0 (αⱼ)` and `z = row0 (mⱼ αⱼ)`.  Then
`a x = 0 ⇒ αₖ x_{kq} = 0 ⇒ z x = 0`, i.e. `z ∈ l(r(a))`; but `z = s a` gives
`s₀₀ αⱼ = mⱼ αⱼ` for all `j`, impossible for `s₀₀ ∈ C ⊆ S' + I` (`false_of_mul_αC`). -/
@[dart_ring_property]
theorem not_P_95_right_R_83 (prm : R_83.Param.{u}) : ¬ P_95.right (R_83 prm) := by
  intro h
  have h' := (P_95_iff (R_83 prm)ᵐᵒᵖ).mp h
  obtain ⟨σ, θ, y, hσ⟩ := exists_not_semilinear (F := F_83 prm) (F' := F'_83 prm)
    (by rw [Module.finrank_eq_of_rank_eq prm.rank_eq]; exact prm.two_le)
  let α : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun j => αC (F_83 prm) (F'_83 prm) j
  let ζ : ℕ → R_83.C (F_83 prm) (F'_83 prm) := fun j => mC (F_83 prm) σ j * α j
  let a : R_83 prm := ⟨DartLean.SterS.rowMat' α, R_83.topRow'_mem_sub (F_83 prm) α⟩
  let zz : R_83 prm := ⟨DartLean.SterS.rowMat' ζ, R_83.topRow'_mem_sub (F_83 prm) ζ⟩
  have hann : ∀ x : R_83 prm, a * x = 0 → zz * x = 0 := by
    intro x hx
    have hk : ∀ k q, α k * entry x.val k q = 0 := by
      intro k q
      have := mul_entry_topRow'_mul (πC (F_83 prm) (F'_83 prm) k) α k
        (fun i hi => by simp only [α]; rw [πC_mul_αC, ite_eq_right hi]) x.val q
      simp only [α] at this
      rw [πC_mul_αC, ite_eq_left rfl] at this
      simp only [α]
      rw [← this]
      have hx0 : (a * x).val = 0 := congrArg Subtype.val hx
      change πC (F_83 prm) (F'_83 prm) k * entry (a * x).val 0 q = 0
      rw [hx0, entry_zero, mul_zero]
    refine Subtype.ext (ext_entry fun p q => ?_)
    change entry (DartLean.SterS.rowMat' ζ * x.val) p q = entry 0 p q
    rw [entry_zero]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [entry_topRow'_mul_zero]
      exact Finset.sum_eq_zero fun k _ => by
        simp only [ζ]
        rw [mul_assoc, hk, mul_zero]
    · exact entry_topRow'_mul_ne _ _ hp _
  obtain ⟨c, hc⟩ := h' (MulOpposite.op a) (MulOpposite.op zz) fun x hx => by
    have h1 : a * x.unop = 0 := by
      have := congrArg MulOpposite.unop hx
      simpa using this
    apply MulOpposite.unop_injective
    simpa using hann x.unop h1
  have hc' : zz = c.unop * a := by
    have := congrArg MulOpposite.unop hc
    simpa using this
  refine false_of_mul_αC σ hσ (entry c.unop.val 0 0) fun j => ?_
  have := congrArg (fun z : R_83 prm => entry z.val 0 j) hc'
  change entry (DartLean.SterS.rowMat' ζ) 0 j = entry (c.unop.val * DartLean.SterS.rowMat' α) 0 j at this
  rw [DartLean.SterS.entry_rowMat', ite_eq_left rfl, entry_mul_topRow'] at this
  exact this.symm

end

section

namespace R_83.SterSMU

open R_83

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']

theorem D_eps_mul_D_eps (a b : F) :
    (D a * eps F F') * (D b * eps F F') = D (a * b) * eps F F' := by
  rw [show (D a * eps F F') * (D b * eps F F') = D a * (eps F F' * D b * eps F F') by
    simp only [mul_assoc], eps_D_eps, ← mul_assoc, ← Dhom_apply, ← Dhom_apply, ← Dhom_apply,
    ← map_mul]

/-- **`S(C, F)` is compressible**: it is prime and `ε S ε = F ε` with `F` central. -/
theorem compressible : P_144 (SC F F') := by
  refine p144_of_prime_of_corner_field (ε := eps F F') prime eps_idem eps_ne_zero ?_ ?_ ?_
  · intro a b
    rw [eps_mul_mul_eps, eps_mul_mul_eps, D_eps_mul_D_eps, D_eps_mul_D_eps, mul_comm]
  · intro a ha
    rw [eps_mul_mul_eps] at ha
    have hk : kappa a ≠ 0 := fun h0 => ha (by
      rw [h0, ← Dhom_apply, map_zero, zero_mul])
    refine ⟨D (kappa a)⁻¹, ?_⟩
    rw [eps_D_eps, eps_mul_mul_eps, D_eps_mul_D_eps, inv_mul_cancel₀ hk, ← Dhom_apply, map_one,
      one_mul]
  · exact fun a => ⟨D (kappa a), D_mem_center _, (eps_mul_mul_eps a).symm⟩

end R_83.SterSMU

/-- **`RING_000083` is compressible** (`PROP_000144`): prime, with `ε = E₀₀(eₙ)` an idempotent
whose corner is `F ε` (`eₙ` has `F`-rank one), the scalars `F` being central
(`p144_of_prime_of_corner_field`). -/
@[dart_ring_property]
theorem P_144_R_83 (prm : R_83.Param.{u}) : P_144 (R_83 prm) :=
  R_83.SterSMU.compressible (F := F_83 prm) (F' := F'_83 prm)

end

section

universe u

/-! ### `RING_000083` is semi-Artinian on neither side (`PROP_000177`)

* The `(0,0)` corner of `S(C, F)` is `C` (`SterS.cornerE00Equiv`), and semi-Artinian passes to
  corners (`MP_7_P_177`).
* `C ↠ End_{F'}(V) ⧸ finite rank`, `x ↦ [gOf x]` (`R_83.toQ`): every `x ∈ C ⊆ T = S' + I` is an
  `F'`-linear map up to finite rank, well defined because an `F'`-linear map of finite `F`-rank has
  finite `F'`-rank, unital since `1 − f₁ = e − eₙ` has finite rank, and onto because
  `f₁ g f₁ ∈ C` differs from `g ∈ S'` by finite rank.
* `End_{F'}(V) ⧸ finite rank` is semi-Artinian on neither side
  (`EndModFin.not_P_177_left`/`_right`), and semi-Artinian passes to quotients.
-/

namespace R_83

open Module LinearMap

variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']

/-- An `F'`-linear map of finite `F`-rank has finite `F'`-rank. -/
theorem fg_range_of_isFinRank {g : S' F'} (h : IsFinRank (incl (F := F) g)) :
    (LinearMap.range g).FG := by
  obtain ⟨s, hs⟩ : (LinearMap.range (incl (F := F) g)).FG := Module.Finite.iff_fg.1 h
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨v, rfl⟩ : x ∈ LinearMap.range (incl (F := F) g) := hs ▸ Submodule.subset_span hx
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    have : g v ∈ Submodule.span F (s : Set (V F')) := hs ▸ ⟨v, rfl⟩
    exact Submodule.span_le_restrictScalars F F' _ this

theorem mem_I_of_isFinRank {g : S' F'} (h : IsFinRank (incl (F := F) g)) :
    g ∈ EndModFin.I F' :=
  mem_finiteRankIdeal.mpr (fg_range_of_isFinRank h)

theorem ring_aux_mul (a b A B : S F F') :
    a * b - A * B = (a - A) * b + A * (b - B) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, map_sub]
  abel

theorem ring_aux_corner (p g : S F F') :
    p * g * p - g = -((1 - p) * g) + -(g * (1 - p)) + (1 - p) * g * (1 - p) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
    map_sub, one_apply_eq_self]
  abel

variable [FiniteDimensional F F']

/-- `gOf x` is determined modulo finite rank. -/
theorem mk_gOf_eq {x : C F F'} {g : S' F'} (h : IsFinRank (cEnd x - incl g)) :
    EndModFin.mk F' (gOf x) = EndModFin.mk F' g := by
  rw [EndModFin.mk_eq_mk_iff]
  refine mem_I_of_isFinRank (F := F) ?_
  have : incl (F := F) (gOf x - g) = (cEnd x - incl g) - (cEnd x - incl (gOf x)) := by
    change incl (F := F) (gOf x) - incl g = _
    abel
  rw [this]
  exact DartLean.R_83.isFinRank_sub h (isFinRank_cEnd_sub_gOf x)

theorem isFinRank_one_sub_f1S : IsFinRank (1 - DartLean.Ster2014.CornerRingClean.fS (F := F) (F' := F')) := by
  rw [one_sub_f1S]
  exact finiteDimensional_range_of_eS_mul eS_mul_eS_sub_eLast

/-- **`C ↠ End_{F'}(V) ⧸ finite rank`.** -/
noncomputable def toQ : C F F' →+* EndModFin.Q F' where
  toFun x := EndModFin.mk F' (gOf x)
  map_one' := by
    rw [mk_gOf_eq (g := 1), map_one]
    rw [cEnd_one, incl_one]
    convert (isFinRank_one_sub_f1S (F := F) (F' := F')).neg using 1
    exact LinearMap.ext fun v => by simp
  map_mul' x y := by
    rw [mk_gOf_eq (g := gOf x * gOf y), map_mul]
    have : cEnd (x * y) - incl (F := F) (gOf x * gOf y)
        = (cEnd x - incl (gOf x)) * cEnd y + incl (gOf x) * (cEnd y - incl (gOf y)) := by
      rw [cEnd_mul, incl_mul, ring_aux_mul]
    rw [this]
    exact ((isFinRank_cEnd_sub_gOf x).mul_right _).add ((isFinRank_cEnd_sub_gOf y).mul_left _)
  map_zero' := by
    rw [mk_gOf_eq (g := 0), map_zero]
    rw [map_zero, incl_zero]
    convert isFinRank_zero (F := F) (F' := F') using 1
    exact LinearMap.ext fun v => by simp
  map_add' x y := by
    rw [mk_gOf_eq (g := gOf x + gOf y), map_add]
    have : cEnd (x + y) - incl (F := F) (gOf x + gOf y)
        = (cEnd x - incl (gOf x)) + (cEnd y - incl (gOf y)) := by
      rw [map_add, incl_add]; abel
    rw [this]
    exact (isFinRank_cEnd_sub_gOf x).add (isFinRank_cEnd_sub_gOf y)

theorem toQ_surjective : Function.Surjective (toQ (F := F) (F' := F')) := by
  intro q
  obtain ⟨g, rfl⟩ := EndModFin.mk_surjective q
  let t : TT F F' := ⟨incl g, incl_mem_T g⟩
  obtain ⟨x, hx⟩ : ∃ x : C F F', x.val = f1 F F' * t * f1 F F' := ⟨⟨_, t, rfl⟩, rfl⟩
  refine ⟨x, mk_gOf_eq ?_⟩
  have hx' : cEnd x = DartLean.Ster2014.CornerRingClean.fS * incl g * DartLean.Ster2014.CornerRingClean.fS := congrArg Subtype.val hx
  rw [hx']
  have hd := isFinRank_one_sub_f1S (F := F) (F' := F')
  rw [ring_aux_corner]
  have h1 : IsFinRank ((1 - DartLean.Ster2014.CornerRingClean.fS) * incl (F := F) g) := hd.mul_right (incl g)
  have h2 : IsFinRank (incl (F := F) g * (1 - DartLean.Ster2014.CornerRingClean.fS)) := hd.mul_left (incl g)
  have h3 : IsFinRank ((1 - DartLean.Ster2014.CornerRingClean.fS) * incl (F := F) g * (1 - DartLean.Ster2014.CornerRingClean.fS)) := h1.mul_right _
  exact (h1.neg.add h2.neg).add h3

end R_83

variable (prm : R_83.Param.{u})

/-- The `(0,0)` corner of `R_83` is `C`. -/
theorem R_83_e00_idem :
    IsIdempotentElem (SterS.e00 (A := R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm) : R_83 prm) :=
  SterS.e00_idem (F_83 prm)

/-- **`RING_000083` is not left semi-Artinian.** -/
@[dart_ring_property]
theorem not_P_177_left_R_83 : ¬ P_177.left (R_83 prm) := by
  intro h
  have hc : P_177.left (R_83_e00_idem prm).Corner := MP_7_P_177 (R_83_e00_idem prm) h
  have hC : P_177.left (R_83.C (F_83 prm) (F'_83 prm)) :=
    P_177.well_defined (SterS.cornerE00Equiv (F_83 prm)).symm hc
  exact EndModFin.not_P_177_left
    (MaxRingSA.P_177_left_of_surjective R_83.toQ R_83.toQ_surjective hC)

/-- **`RING_000083` is not right semi-Artinian.** -/
@[dart_ring_property]
theorem not_P_177_right_R_83 : ¬ P_177.right (R_83 prm) := by
  intro h
  have he' : IsIdempotentElem (MulOpposite.op
      (SterS.e00 (A := R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm) : R_83 prm)) :=
    congrArg MulOpposite.op (R_83_e00_idem prm).eq
  have hc : P_177.left he'.Corner := MP_7_P_177 (R := (R_83 prm)ᵐᵒᵖ) he' h
  have hc' : P_177.right (R_83_e00_idem prm).Corner :=
    P_177.well_defined (opCornerEquivSA (R_83_e00_idem prm) he').symm hc
  have hC : P_177.right (R_83.C (F_83 prm) (F'_83 prm)) :=
    P_177.well_defined (RingEquiv.op (SterS.cornerE00Equiv (F_83 prm)).symm) hc'
  exact EndModFin.not_P_177_right
    (MaxRingSA.P_177_right_of_surjective R_83.toQ R_83.toQ_surjective hC)

end

section

universe u

/-! ### `RING_000083` is a max ring on neither side (`PROP_000148`)

As for `PROP_000177` (`not_P_177_left_R_83`): the `(0,0)` corner of `S(C, F)` is `C`, max passes
to corners (`MP_7_P_148`) and to surjective images, and `C ↠ End_{F'}(V) ⧸ finite rank`
(`R_83.toQ`), which is max on neither side for every field `F'` (`EndModFin.not_P_148_left`/`_right`). -/

variable (prm : R_83.Param.{u})

/-- **`RING_000083` is not a left max ring.** -/
@[dart_ring_property]
theorem not_P_148_left_R_83 : ¬ P_148.left (R_83 prm) := by
  intro h
  have hc : P_148.left (R_83_e00_idem prm).Corner := MP_7_P_148 (R_83_e00_idem prm) h
  have hC : P_148.left (R_83.C (F_83 prm) (F'_83 prm)) :=
    P_148.well_defined (SterS.cornerE00Equiv (F_83 prm)).symm hc
  exact EndModFin.not_P_148_left
    (MarkovMaxPI.P_148_left_of_surjective R_83.toQ R_83.toQ_surjective hC)

/-- **`RING_000083` is not a right max ring.** -/
@[dart_ring_property]
theorem not_P_148_right_R_83 : ¬ P_148.right (R_83 prm) := by
  intro h
  have he' : IsIdempotentElem (MulOpposite.op
      (SterS.e00 (A := R_83.C (F_83 prm) (F'_83 prm)) (F_83 prm) : R_83 prm)) :=
    congrArg MulOpposite.op (R_83_e00_idem prm).eq
  have hc : P_148.left he'.Corner := MP_7_P_148 (R := (R_83 prm)ᵐᵒᵖ) he' h
  have hc' : P_148.right (R_83_e00_idem prm).Corner :=
    P_148.well_defined (opCornerEquivSA (R_83_e00_idem prm) he').symm hc
  have hC : P_148.right (R_83.C (F_83 prm) (F'_83 prm)) :=
    P_148.well_defined (RingEquiv.op (SterS.cornerE00Equiv (F_83 prm)).symm) hc'
  exact EndModFin.not_P_148_right
    (MarkovMaxPI.P_148_right_of_surjective R_83.toQ R_83.toQ_surjective hC)

end

end DartLean
