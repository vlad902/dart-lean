module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Rings.R_19.Subsets
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Rings.R_19.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Triangular.TriangularChain
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_19.RightHereditary
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Rings.R_19.Uniform
public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # `R_19`: ring-property facts

Proofs of `P_m` facts about `R_19` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000019` does not have stable range 1

`[[a, n], [0, b]] ↦ a` is a surjective ring homomorphism `R_19 → ℤ`, and `ℤ` lacks stable range 1
(witness `5 · (-5) + 26 = 1`, with `5 + 26 y` never a unit). -/

namespace R_19

/-- The projection `[[a, n], [0, b]] ↦ a`. -/
def toInt : R_19 →+* ℤ :=
  (RingHom.fst ℤ ℚ).comp (TrivSqZeroExt.fstRingHom (ℤ × ℚ) (TriBimod ℤ ℚ R_19N))

end R_19

/-- `PROP_000027` (stable range 1) fails for `RING_000019`. -/
@[dart_ring_property]
theorem not_P_27_R_19 : ¬ P_27 R_19 := by
  have key : ∀ y : ℤ, ¬ IsUnit (R_19.toInt (5 : R_19) + y * R_19.toInt (26 : R_19)) := by
    intro y hy
    simp only [map_ofNat] at hy
    rw [Int.isUnit_iff] at hy
    omega
  have hx : (-5 : R_19) * 5 + 26 = 1 := by norm_num
  exact StableRangeRefute.not_isStableRange1_of_hom R_19.toInt (5 : R_19) 26 (-5) hx key

end

section

/-- **`PROP_000051` for `RING_000019`** (`[[ℤ, ℚ], [0, ℚ]]`), DART's `has_on_left = true`.

DART's reason is *"satisfies `(xy-yx)²`"*: both corners `ℤ` and `ℚ` are commutative, so a
commutator of `R_19` is an off-diagonal matrix, and a product of two off-diagonal matrices is `0`.
That is `Triangular.P_51`, the generic version in `DartLean/Slop/Triangular/TriangularCommCorners.lean`. -/
@[dart_ring_property]
theorem P_51_R_19 : P_51 R_19 :=
  Triangular.P_51 (A := ℤ) (B := ℚ) (N := R_19N) Int.mul_comm (fun _ _ => mul_comm _ _)

end

section

/-! ### `RING_000019` is not semi-Noetherian

DART records `PROP_000176` for `[[ℤ, ℚ], [0, ℚ]]` as `has_on_left = false`, with the reason
*"the left ideal `[[0, ℚ], [0, 0]]` has no maximal submodule: it's the same as `_ℤℚ`"*.

The left ideal `N = [[0, ℚ], [0, 0]]` is `ℚ` with `R_19` acting through its integer entry, so its
`R_19`-submodules are exactly the `ℤ`-submodules of `ℚ`, and `ℚ` has no maximal proper
`ℤ`-submodule.  The elementary proof used here avoids classifying simple `ℤ`-modules: if `M` were
maximal and `q ∉ M`, then `M + ℤq = ℚ`, so writing `q/2 = s + kq` gives `d q ∈ M` for the odd
`d = 1 - 2k`, and writing `q/d = s' + k'q` gives `e q ∈ M` for `e = 1 - d k'`; but `e ≡ 1 (mod d)`,
so `d` and `e` are coprime and Bézout puts `q` itself in `M`.
-/

namespace R_19

theorem diag_mul_off (a : ℤ) (q : ℚ) : mk a 0 0 * mk 0 0 q = mk 0 0 ((a : ℚ) * q) := by
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

theorem mul_off (x : R_19) (q : ℚ) : x * mk 0 0 q = mk 0 0 ((x.fst.1 : ℚ) * q) := by
  conv_lhs => rw [← mk_fst_entry x]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

/-- The left ideal `[[0, ℚ], [0, 0]]` of `R_19`. -/
def offIdeal : Ideal R_19 where
  carrier := {x | ∃ q : ℚ, x = mk 0 0 q}
  zero_mem' := ⟨0, mk_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
    exact ⟨q + q', by rw [mk_add_mk, add_zero, add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨q, rfl⟩
    exact ⟨(c.fst.1 : ℚ) * q, by rw [smul_eq_mul, mul_off]⟩

@[simp] theorem mem_offIdeal {x : R_19} : x ∈ offIdeal ↔ ∃ q : ℚ, x = mk 0 0 q := Iff.rfl

end R_19

@[dart_ring_property]
theorem not_P_176_left_R_19 : ¬ P_176.left R_19 := by
  intro h
  have hN : R_19.offIdeal ≠ ⊥ := by
    intro hc
    have h1 : R_19.mk 0 0 1 ∈ R_19.offIdeal := ⟨1, rfl⟩
    rw [hc, Ideal.mem_bot, ← R_19.mk_zero] at h1
    exact absurd (R_19.mk_eq_mk_iff.mp h1).2.2 (by norm_num)
  obtain ⟨M, hMN, hMne, hmax⟩ := h R_19.offIdeal hN
  -- `M` is a `ℤ`-submodule of `ℚ`, written through `off`.
  have hsmul : ∀ (a : ℤ) (q : ℚ), R_19.mk 0 0 q ∈ M → R_19.mk 0 0 ((a : ℚ) * q) ∈ M := by
    intro a q hq
    have := M.mul_mem_left (R_19.mk a 0 0) hq
    rwa [R_19.diag_mul_off] at this
  have hadd : ∀ q q' : ℚ, R_19.mk 0 0 q ∈ M → R_19.mk 0 0 q' ∈ M →
      R_19.mk 0 0 (q + q') ∈ M := by
    intro q q' hq hq'
    have := M.add_mem hq hq'
    rwa [R_19.mk_add_mk, add_zero, add_zero] at this
  -- pick `q₀ ∈ N \ M`
  obtain ⟨x, hxN, hxM⟩ : ∃ x ∈ R_19.offIdeal, x ∉ M := by
    by_contra hc
    push Not at hc
    exact hMne (le_antisymm hMN hc)
  obtain ⟨q₀, rfl⟩ := hxN
  -- `M + R·off q₀ = N`
  have hsup : M ⊔ Ideal.span {R_19.mk 0 0 q₀} = R_19.offIdeal := by
    have hle1 : M ≤ M ⊔ Ideal.span {R_19.mk 0 0 q₀} := le_sup_left
    have hle2 : M ⊔ Ideal.span {R_19.mk 0 0 q₀} ≤ R_19.offIdeal :=
      sup_le hMN (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨q₀, rfl⟩))
    rcases hmax _ hle1 hle2 with hc | hc
    · exact absurd (hc ▸ (le_sup_right : Ideal.span {R_19.mk 0 0 q₀} ≤ _)
        (Ideal.subset_span rfl)) hxM
    · exact hc
  -- every rational is `s + k q₀` with `off s ∈ M`
  have hrep : ∀ y : ℚ, ∃ (s : ℚ) (k : ℤ), R_19.mk 0 0 s ∈ M ∧ y = s + (k : ℚ) * q₀ := by
    intro y
    have hy : R_19.mk 0 0 y ∈ M ⊔ Ideal.span {R_19.mk 0 0 q₀} := by
      rw [hsup]; exact ⟨y, rfl⟩
    obtain ⟨m, hm, z, hz, hmz⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := hMN hm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
    rw [smul_eq_mul, R_19.mul_off] at hr
    subst hr
    rw [R_19.mk_add_mk, add_zero, add_zero] at hmz
    exact ⟨s, r.fst.1, hm, ((R_19.mk_eq_mk_iff.mp hmz).2.2).symm⟩
  -- `d q₀ ∈ M` for an odd `d`
  obtain ⟨s, k, hsM, hs⟩ := hrep (q₀ / 2)
  set d : ℤ := 1 - 2 * k with hd
  have hd0 : d ≠ 0 := by omega
  have hs2 : q₀ = 2 * s + 2 * (k : ℚ) * q₀ := by
    have h := congrArg (fun z : ℚ => 2 * z) hs
    simp only [mul_div_cancel₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h
    linear_combination h
  have hdq : R_19.mk 0 0 ((d : ℚ) * q₀) ∈ M := by
    have h2s : R_19.mk 0 0 (((2 : ℤ) : ℚ) * s) ∈ M := hsmul 2 s hsM
    have hcast : ((d : ℚ)) * q₀ = ((2 : ℤ) : ℚ) * s := by
      rw [hd]
      push_cast
      linear_combination hs2
    rwa [hcast]
  -- `e q₀ ∈ M` with `e ≡ 1 (mod d)`
  obtain ⟨s', k', hs'M, hs'⟩ := hrep (q₀ / (d : ℚ))
  set e : ℤ := 1 - d * k' with he
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hs2' : q₀ = (d : ℚ) * s' + (d : ℚ) * (k' : ℚ) * q₀ := by
    have h := congrArg (fun z : ℚ => (d : ℚ) * z) hs'
    simp only [mul_div_cancel₀ _ hdQ] at h
    linear_combination h
  have heq : R_19.mk 0 0 ((e : ℚ) * q₀) ∈ M := by
    have hds : R_19.mk 0 0 ((d : ℚ) * s') ∈ M := hsmul d s' hs'M
    have hcast : ((e : ℚ)) * q₀ = (d : ℚ) * s' := by
      rw [he]
      push_cast
      linear_combination hs2'
    rwa [hcast]
  -- Bézout
  have hcop : IsCoprime d e := by
    have h1 : IsCoprime d (1 : ℤ) := isCoprime_one_right
    have := h1.add_mul_left_right (-k')
    rwa [show (1 : ℤ) + d * -k' = e from by rw [he]; ring] at this
  obtain ⟨u, v, huv⟩ := hcop
  refine hxM ?_
  have hu : R_19.mk 0 0 ((u : ℚ) * ((d : ℚ) * q₀)) ∈ M := hsmul u _ hdq
  have hv : R_19.mk 0 0 ((v : ℚ) * ((e : ℚ) * q₀)) ∈ M := hsmul v _ heq
  have := hadd _ _ hu hv
  have hq : (u : ℚ) * ((d : ℚ) * q₀) + (v : ℚ) * ((e : ℚ) * q₀) = q₀ := by
    have hb : ((u * d + v * e : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by rw [huv]
    push_cast at hb
    linear_combination q₀ * hb
  rwa [hq] at this

end

section

/-! ### `RING_000019` is right but not left Noetherian

DART records `PROP_000064` for `[[ℤ, ℚ], [0, ℚ]]` as `has_on_left = false`,
`has_on_right = true`, both directly input (Lam, *A First Course in Noncommutative Rings*, p. 20).

**Left.**  The left ideal `[[0, ℚ], [0, 0]]` is `ℚ` with `R_19` acting through its integer entry,
so a finite generating set for it would make `ℚ` a finitely generated `ℤ`-module — impossible,
since `ℤ` is integrally closed in `ℚ` and `1/2` is not an integer.

**Right.**  As a *right* module over its diagonal `ℤ × ℚ` the ring is `(ℤ × ℚ) ⊕ ℚ`, with `ℤ × ℚ`
Noetherian and `ℚ` simple; every right ideal is in particular a right `(ℤ × ℚ)`-submodule, so a
finite `(ℤ × ℚ)`-generating set generates it as a right ideal too.  That is
`isNoetherianRing_op_trivSqZeroExt` (`DartLean/Slop/Idealization/TrivialExtension.lean`), fed by
`TriBimod.isSimpleModule_diagOp`.
-/

/-- `ℚ` is not a finitely generated `ℤ`-module. -/
theorem not_module_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro h
  have hint : Algebra.IsIntegral ℤ ℚ := Algebra.IsIntegral.of_finite ℤ ℚ
  have h2 : IsIntegral ℤ ((1 : ℚ) / 2) := Algebra.IsIntegral.isIntegral _
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have hy' : (y : ℚ) = 1 / 2 := hy
  have h4 : ((2 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; rw [hy']; ring
  have h5 : (2 * y : ℤ) = 1 := by exact_mod_cast h4
  omega

namespace R_19

theorem entry_add (p q : R_19) : (p + q).entry = p.entry + q.entry := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [mk_add_mk, entry_mk, entry_mk, entry_mk]

end R_19

/-- The left ideal `[[0, ℚ], [0, 0]]` of `R_19` is not finitely generated. -/
theorem R_19_offIdeal_not_fg : ¬ R_19.offIdeal.FG := by
  classical
  rintro ⟨S, hS⟩
  set T : Finset ℚ := S.image R_19.entry with hT
  have hkey : ∀ x ∈ Ideal.span (S : Set R_19),
      x.entry ∈ Submodule.span ℤ (T : Set ℚ) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        exact Submodule.subset_span (by
          rw [hT, Finset.coe_image]
          exact ⟨y, hy, rfl⟩)
    | zero =>
        rw [show (0 : R_19).entry = 0 from rfl]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [R_19.entry_add]; exact Submodule.add_mem _ ha hb
    | smul r a ha iha =>
        have hao : a ∈ R_19.offIdeal := by rw [← hS]; exact ha
        obtain ⟨q, rfl⟩ := hao
        rw [smul_eq_mul, R_19.mul_off, R_19.entry_mk]
        rw [R_19.entry_mk] at iha
        have := Submodule.smul_mem (Submodule.span ℤ (T : Set ℚ)) r.fst.1 iha
        rwa [zsmul_eq_mul] at this
  have htop : (⊤ : Submodule ℤ ℚ) = Submodule.span ℤ (T : Set ℚ) := by
    refine le_antisymm (fun q _ => ?_) le_top
    have hq : R_19.mk 0 0 q ∈ Ideal.span (S : Set R_19) := by rw [hS]; exact ⟨q, rfl⟩
    have := hkey _ hq
    rwa [R_19.entry_mk] at this
  exact not_module_finite_int_rat ⟨⟨T, htop.symm⟩⟩

/-- **`RING_000019` is not left Noetherian** (`PROP_000064`, `has_on_left = false`): the left
ideal `[[0, ℚ], [0, 0]]` is not finitely generated. -/
@[dart_ring_property]
theorem not_P_64_left_R_19 : ¬ P_64.left R_19 := by
  intro h
  exact R_19_offIdeal_not_fg ((isNoetherian_def.mp h) R_19.offIdeal)

/-- **`RING_000019` is right Noetherian** (`PROP_000064`, `has_on_right = true`). -/
@[dart_ring_property]
theorem P_64_right_R_19 : P_64.right R_19 := by
  have hZQ : IsNoetherianRing (ℤ × ℚ)ᵐᵒᵖ :=
    isNoetherianRing_of_surjective (ℤ × ℚ) ((ℤ × ℚ)ᵐᵒᵖ)
      (RingEquiv.toOpposite (ℤ × ℚ)).toRingHom (RingEquiv.toOpposite (ℤ × ℚ)).surjective
  have hsimpleB : IsSimpleModule ℚᵐᵒᵖ (TriBimod ℤ ℚ R_19N) := isSimpleModule_op_self ℚ
  have hsimple : IsSimpleModule (ℤ × ℚ)ᵐᵒᵖ (TriBimod ℤ ℚ R_19N) :=
    TriBimod.isSimpleModule_diagOp hsimpleB
  exact isNoetherianRing_op_trivSqZeroExt hsimple

end

section

/-! ### `RING_000019` is right but not left hereditary

DART records `PROP_000070` for `[[ℤ, ℚ], [0, ℚ]]` as `has_on_left = false`,
`has_on_right = true`, both directly input (T. Y. Lam, *Lectures on Modules and Rings*, p. 46).

**Left (proved).**  The left ideal `N = [[0, ℚ], [0, 0]]` is not projective.  Suppose it were, with
splitting `s : N →ₗ[R] (N →₀ R)`.  Put `p = [[0,1],[0,0]] ∈ N`.  For every `n` we have
`p = [[2ⁿ,0],[0,0]] · [[0, 2⁻ⁿ],[0,0]]`, so every coefficient of `s p` is
`[[2ⁿ,0],[0,0]] · (something)`, whose `(1,1)` entry lies in `2ⁿℤ` and whose `(2,2)` entry is `0`.
Hence every coefficient of `s p` has zero diagonal, i.e. is itself off-diagonal — and a product of
two off-diagonal matrices is `0`, so the splitting relation
`Σ (s p) i • i = p` reads `0 = p`, a contradiction.  (This is exactly "`ℚ` is not a projective
`ℤ`-module", carried out inside `R` so that no base-change lemma is needed.)

**Right (proved).**  `P_70_right_R_19` of `DartLean/Slop/Rings/R_19/RightHereditary.lean`, by an
explicit classification of the right ideals: writing `dℤ` for the ideal of `(1,1)`-entries of a
right ideal `L`, either `d = 0` and `L` is a `ℚ`-subspace of `[[0,ℚ],[0,ℚ]] ≅ ℚ²` (a retract of
`R ⊕ R`), or `d ≠ 0` and `L ≅ R` or `L ≅ eR` according to whether `[[0,0],[0,1]] ∈ L`.
-/

namespace R_19

theorem two_pow_mul_off (n : ℕ) (y : R_19) :
    mk ((2 : ℤ) ^ n) 0 0 * y = mk ((2 : ℤ) ^ n * y.fst.1) 0 (((2 : ℤ) ^ n : ℚ) * y.entry) := by
  conv_lhs => rw [← mk_fst_entry y]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨rfl, by ring, by push_cast; ring⟩

end R_19

/-- An integer divisible by every power of `2` is `0`. -/
theorem int_eq_zero_of_forall_two_pow_dvd {z : ℤ} (h : ∀ n : ℕ, (2 : ℤ) ^ n ∣ z) : z = 0 := by
  by_contra hz
  have hk : (2 : ℤ) ^ z.natAbs ≤ |z| :=
    Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr (h z.natAbs))
  have h1 : (z.natAbs : ℤ) < (2 : ℤ) ^ z.natAbs := by
    have hh := Nat.lt_two_pow_self (n := z.natAbs)
    exact_mod_cast hh
  have h2 : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
  omega

/-- **The left ideal `[[0, ℚ], [0, 0]]` of `R_19` is not projective.** -/
theorem R_19_offIdeal_not_projective : ¬ Module.Projective R_19 R_19.offIdeal := by
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  set p : R_19.offIdeal := ⟨R_19.mk 0 0 1, ⟨1, rfl⟩⟩ with hp
  -- every coefficient of `s p` is off-diagonal
  have hcoeff : ∀ i : R_19.offIdeal, ((s p) i).fst = 0 := by
    intro i
    have hstep : ∀ n : ℕ, (2 : ℤ) ^ n ∣ ((s p) i).fst.1 ∧ ((s p) i).fst.2 = 0 := by
      intro n
      have h2 : ((2 : ℚ)) ^ n ≠ 0 := by positivity
      set q : R_19.offIdeal := ⟨R_19.mk 0 0 (((2 : ℚ) ^ n)⁻¹), ⟨_, rfl⟩⟩ with hq
      have hpq : p = R_19.mk ((2 : ℤ) ^ n) 0 0 • q := by
        refine Subtype.ext ?_
        change R_19.mk 0 0 1 = R_19.mk ((2 : ℤ) ^ n) 0 0 * R_19.mk 0 0 (((2 : ℚ) ^ n)⁻¹)
        rw [R_19.mk_mul_mk]
        refine R_19.mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
        rw [zero_mul, add_zero]
        push_cast
        field_simp
      have hsm : (s p) i = R_19.mk ((2 : ℤ) ^ n) 0 0 * ((s q) i) := by
        conv_lhs => rw [hpq]
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hsm, R_19.two_pow_mul_off, R_19.fst_mk]
      exact ⟨⟨((s q) i).fst.1, rfl⟩, rfl⟩
    refine Prod.ext ?_ (hstep 0).2
    exact int_eq_zero_of_forall_two_pow_dvd fun n => (hstep n).1
  -- so the splitting sum vanishes
  have hsum : (Finsupp.linearCombination R_19 (id : R_19.offIdeal → R_19.offIdeal)) (s p) = p :=
    congrFun (congrArg DFunLike.coe hs) p
  rw [Finsupp.linearCombination_apply] at hsum
  have hzero : (s p).sum (fun i r => r • (id i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Subtype.ext ?_
    change ((s p) i) * (i : R_19) = 0
    obtain ⟨qq, hqq⟩ := i.property
    have hoff : (s p) i = R_19.mk 0 0 ((s p) i).entry := by
      conv_lhs => rw [← R_19.mk_fst_entry ((s p) i)]
      rw [hcoeff i]
      rfl
    rw [hoff, hqq, R_19.mk_mul_mk, ← R_19.mk_zero]
    exact R_19.mk_eq_mk_iff.mpr ⟨by ring, by ring, by push_cast; ring⟩
  rw [hzero] at hsum
  have hcontra : (0 : R_19) = R_19.mk 0 0 1 := congrArg Subtype.val hsum
  rw [← R_19.mk_zero] at hcontra
  exact absurd (R_19.mk_eq_mk_iff.mp hcontra).2.2 (by norm_num)

/-! **`PROP_000070` (hereditary) for `RING_000019`**: false on the left, true on the right. -/

/-- `PROP_000070` for `RING_000019`, **left** — see the note above. -/
@[dart_ring_property]
theorem not_P_70_left_R_19 : ¬ P_70.left R_19 := fun h => R_19_offIdeal_not_projective (h R_19.offIdeal)

/-- `PROP_000070` for `RING_000019`, **right** (Lam, *Lectures on Modules and Rings*, GTM 189,
p. 46).  `P_70.right R_19` is by definition `P_70.left R_19ᵐᵒᵖ`, i.e. every left ideal of
`S = R_19ᵐᵒᵖ` is projective — `R_19.Op.projective_ideal` in `RightHereditary.lean`. -/
@[dart_ring_property]
theorem P_70_right_R_19 : P_70.right R_19 := fun I ↦ R_19.Op.projective_ideal I

end

section

/-- **`PROP_000071` (semihereditary) for `RING_000019`, right-hand cell.**  Free from
`P_70_right_R_19`: `R_19` is right *hereditary*, so a fortiori every finitely generated right
ideal is projective. -/
@[dart_ring_property]
theorem P_71_right_R_19 : P_71.right R_19 := fun I _ ↦ P_70_right_R_19 I

/-- **`PROP_000071` (semihereditary) for `RING_000019`** (`[[ℤ, ℚ], [0, ℚ]]`), DART's
`has_on_left = true` (T. Y. Lam, *Lectures on Modules and Rings*, p. 46): every finitely
generated left ideal is projective.

Rather than classifying the finitely generated left ideals by hand, this goes through **Small's
theorem** (Lam (7.64), `isLeftSemihereditaryRing_of_op_of_orthogonallyFinite`): for a ring all of
whose matrix rings are orthogonally finite, right semihereditary implies left semihereditary.

* right semihereditary is free: `R_19` is right *hereditary* (`P_71_right_R_19` above);
* orthogonal finiteness of every `Mₙ(R_19)` follows from the left uniform dimension of `R_19`
  being finite — it is `2`, the Peirce decomposition `[[ℤ,0],[0,0]] ⊕ [[0,ℚ],[0,ℚ]]` having two
  uniform summands (`R_19_hasFiniteUniformDimension`, `Rings/R_19/Uniform.lean`).

This is the positive companion of `not_P_70_left_R_19`: `R_19` is left semihereditary but not left
hereditary, the failure being the non-finitely-generated left ideal `[[0, ℚ], [0, 0]]`. -/
@[dart_ring_property]
theorem P_71_left_R_19 : P_71.left R_19 :=
  isLeftSemihereditaryRing_of_op_of_orthogonallyFinite (R := R_19) P_71_right_R_19
    (orthogonallyFinite_matrix_of_hasFiniteUniformDimension R_19_hasFiniteUniformDimension)

end

section

/-! ### `RING_000019 = [[ℤ, ℚ], [0, ℚ]]` lacks ACC on principal left ideals (`PROP_000088`)

`mk a b n * mk 0 0 q = mk 0 0 (a q)`, so the principal left ideal generated by
`z_k = mk 0 0 (1/2^k)` is `{mk 0 0 (m / 2^k) : m ∈ ℤ}`; these form a strictly ascending chain. -/

namespace R_19

/-- `mk 0 0 (1/2^k)`. -/
def z (k : ℕ) : R_19 := R_19.mk 0 0 (1 / 2 ^ k)

theorem mul_z (a : ℤ) (b n : ℚ) (k : ℕ) :
    R_19.mk a b n * z k = R_19.mk 0 0 ((a : ℚ) * (1 / 2 ^ k)) := by
  simp [z, R_19.mk_mul_mk]

end R_19

/-- `PROP_000088` (left ACC on principal ideals) fails for `RING_000019`. -/
@[dart_ring_property]
theorem not_P_88_left_R_19 : ¬ P_88.left R_19 := by
  intro h
  let c : ℕ → {I : Ideal R_19 // I.IsPrincipal} :=
    fun k => ⟨Ideal.span {R_19.z k}, ⟨⟨R_19.z k, rfl⟩⟩⟩
  have hlt : ∀ k, c k < c (k + 1) := by
    intro k
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · change Ideal.span {R_19.z k} ≤ Ideal.span {R_19.z (k + 1)}
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
      refine ⟨R_19.mk 2 0 0, ?_⟩
      rw [R_19.mul_z]
      simp only [R_19.z, R_19.mk_eq_mk_iff]
      refine ⟨trivial, trivial, ?_⟩
      push_cast
      rw [pow_succ]
      field_simp
    · have hmem : R_19.z (k + 1) ∈ Ideal.span {R_19.z k} := by
        have := congrArg Subtype.val heq
        change Ideal.span {R_19.z k} = Ideal.span {R_19.z (k + 1)} at this
        rw [this]; exact Ideal.mem_span_singleton_self _
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
      obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk r
      rw [R_19.mul_z] at hr
      simp only [R_19.z, R_19.mk_eq_mk_iff] at hr
      have h3 := hr.2.2
      rw [pow_succ] at h3
      field_simp at h3
      have h4 : (1 : ℚ) = a * 2 := by linarith
      have h5 : (1 : ℤ) = a * 2 := by exact_mod_cast h4
      omega
  exact (wellFounded_iff_isEmpty_descending_chain.mp h).elim ⟨c, hlt⟩

end

section

/-! **`PROP_000096` (quasi-duo) for `RING_000019`** (`[[ℤ, ℚ], [0, ℚ]]`), DART's
`has_on_left = has_on_right = true`.

DART's reason on both sides is *"`R/J(R)` is a commutative ring"*: the corners `ℤ` and `ℚ` are
commutative, so every commutator lands in the off-diagonal ideal, which is inside `J(R_19)`; hence
every maximal one-sided ideal — which contains `J` — is two-sided.  The right-hand conjunct is the
same statement for `R_19ᵐᵒᵖ = [[ℚ, ℚ], [0, ℤ]]`, again triangular with commutative corners. -/

/-- **`PROP_000096` (quasi-duo) for `RING_000019`, left**, DART's `has_on_left = true`. -/
@[dart_ring_property]
theorem P_96_left_R_19 : P_96.left R_19 :=
  Triangular.P_96 (A := ℤ) (B := ℚ) (N := R_19N) Int.mul_comm (fun _ _ => mul_comm _ _)

/-- **`PROP_000096` (quasi-duo) for `RING_000019`, right**, DART's `has_on_right = true`. -/
@[dart_ring_property]
theorem P_96_right_R_19 : P_96.right R_19 := by
  refine P_96_of_commutator_mem_jacobson fun X Y => ?_
  have h : (X * Y - Y * X : R_19ᵐᵒᵖ)
      = MulOpposite.op (Y.unop * X.unop - X.unop * Y.unop) := rfl
  rw [h]
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
    (Triangular.commutator_mem_jacobson (A := ℤ) (B := ℚ) (N := R_19N) Int.mul_comm
      (fun _ _ => mul_comm _ _) Y.unop X.unop)

end

section

/-! ### `PROP_000101` (essential socle) for `RING_000019`

DART records `has_on_left = false` (*"zero socle on left"*) and `has_on_right = true`
(*"right socle is the subset with the integer entry zero"*), both directly input, so the fact is
the conjunction of the two.

The left half is immediate from `R_19_socle_eq`: `⊥` cannot meet `⊤ ≠ ⊥`.

For the right half, the right socle is `[[0, ℚ], [0, ℚ]] = {X | X.unop.fst.1 = 0}`
(`R_19_socle_op_eq`).  Given a nonzero right ideal, take `0 ≠ x = [[a, n], [0, b]]` in it.
If `a = 0` then `x` is already in the socle.  Otherwise
`x · [[0, 1], [0, 0]] = [[0, a], [0, 0]] ≠ 0` is a nonzero element of the right ideal with zero
integer entry.
-/

/-- `[[a, n], [0, b]] * [[0, 1], [0, 0]] = [[0, a], [0, 0]]`. -/
theorem R_19.mul_off_one (p : R_19) : p * mk 0 0 1 = mk 0 0 (p.fst.1 : ℚ) := by
  conv_lhs => rw [← mk_fst_entry p]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

/-- **`RING_000019` has zero left socle** (`PROP_000101`, `has_on_left = false`). -/
@[dart_ring_property]
theorem not_P_101_left_R_19 : ¬ P_101.left R_19 := by
  intro h
  refine h ⊤ (by simp) ?_
  rw [R_19_socle_eq, bot_inf_eq]

/-- **`RING_000019` has essential right socle** (`PROP_000101`, `has_on_right = true`): the right
socle is the subset with the integer entry zero. -/
@[dart_ring_property]
theorem P_101_right_R_19 : P_101.right R_19 := by
  intro K hK
  obtain ⟨X, hXK, hX0⟩ := (Submodule.ne_bot_iff K).mp hK
  have hsoc : ∀ Y : R_19ᵐᵒᵖ, Y.unop.fst.1 = 0 → Y ∈ Ring.socle R_19ᵐᵒᵖ := by
    intro Y hY
    have h := R_19_socle_op_eq
    rw [Set.ext_iff] at h
    exact (h Y).mpr hY
  have key : ∀ Y : R_19ᵐᵒᵖ, Y ≠ 0 → Y ∈ K → Y ∈ Ring.socle R_19ᵐᵒᵖ →
      Ring.socle R_19ᵐᵒᵖ ⊓ K ≠ ⊥ := by
    intro Y hY0 hYK hYs hbot
    have hmem : Y ∈ Ring.socle R_19ᵐᵒᵖ ⊓ K := ⟨hYs, hYK⟩
    rw [hbot] at hmem
    exact hY0 ((Submodule.mem_bot _).mp hmem)
  by_cases ha : X.unop.fst.1 = 0
  · exact key X hX0 hXK (hsoc X ha)
  · set Y : R_19ᵐᵒᵖ := MulOpposite.op (R_19.mk 0 0 1) * X with hYdef
    have hYeq : Y = MulOpposite.op (R_19.mk 0 0 (X.unop.fst.1 : ℚ)) := by
      have h : Y = MulOpposite.op (X.unop * R_19.mk 0 0 1) := rfl
      rw [h, R_19.mul_off_one]
    have hY0 : Y ≠ 0 := by
      rw [hYeq]
      refine R_19.op_mk_ne_zero_iff.mpr ?_
      rintro ⟨-, -, h3⟩
      exact ha (by exact_mod_cast h3)
    exact key Y hY0 (K.smul_mem _ hXK) (hsoc Y (by rw [hYeq]; rfl))

end

section

/-! ### `RING_000019 = [[ℤ, ℚ], [0, ℚ]]` is not compressible (`PROP_000144`)

For `e = E₂₂`, `eRe = ℚ E₂₂` is commutative, so `Z(eRe) = ℚ E₂₂` contains `½ E₂₂`.  But a central
`z = [[a, m], [0, b]]` has `a = b` (compare `z · E₁₂` with `E₁₂ · z`), so `e z e = a E₂₂` with
`a ∈ ℤ`, and `e Z(R) e ⊆ ℤ E₂₂` does not contain `½ E₂₂`. -/

/-- `PROP_000144` (compressible) fails for `RING_000019`. -/
@[dart_ring_property]
theorem not_P_144_R_19 : ¬ P_144 R_19 := by
  intro h
  have hidem : IsIdempotentElem (R_19.mk 0 1 0 : R_19) := by
    unfold IsIdempotentElem
    rw [R_19.mk_mul_mk]
    simp
  have hx : (R_19.mk 0 (1 / 2) 0 : R_19) ∈ cornerCenter (R_19.mk 0 1 0 : R_19) := by
    refine ⟨⟨R_19.mk 0 (1 / 2) 0, ?_⟩, ?_⟩
    · simp only [R_19.mk_mul_mk, R_19.mk_eq_mk_iff]
      simp
    · rintro _ ⟨s, rfl⟩
      obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk s
      simp only [R_19.mk_mul_mk, R_19.mk_eq_mk_iff]
      simp
      ring
  rw [h _ hidem] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk z
  rw [Set.mem_center_iff, isMulCentral_iff] at hz
  have hc : R_19.mk a b n * R_19.mk 0 0 1 = R_19.mk 0 0 1 * R_19.mk a b n := hz.1 _
  simp only [R_19.mk_mul_mk, R_19.mk_eq_mk_iff] at hc
  simp only [R_19.mk_mul_mk, R_19.mk_eq_mk_iff] at hzx
  have h1 : (a : ℚ) = b := by simpa using hc
  have h2 : (1 / 2 : ℚ) = b := by
    have : b = 2⁻¹ := by simpa using hzx
    rw [this]; norm_num
  have h3 : (a : ℚ) = 1 / 2 := by rw [h1, h2]
  have h4 : (2 : ℚ) * a = 1 := by rw [h3]; norm_num
  have h5 : (2 : ℤ) * a = 1 := by exact_mod_cast h4
  omega

end

section

/-- `RING_000019` (`[[ℤ, ℚ], [0, ℚ]]`) is **countable** (`PROP_000149`). -/
@[dart_ring_property]
theorem P_149_R_19 : P_149 R_19 := by
  dsimp [P_149]
  infer_instance

end

section

/-! ### `RING_000019 = [[ℤ, ℚ], [0, ℚ]]` is subdirectly irreducible (`PROP_000178`)

The monolith is `H = [[0, ℚ], [0, 0]]`, the two-sided ideal generated by `mk 0 0 1`.  A nonzero
`x = [[a, m], [0, b]]` yields `mk 0 0 1`: if `a ≠ 0`, `x · mk 0 0 (1/a)`; if `b ≠ 0`,
`mk 0 0 (1/b) · x`; if `a = b = 0` then `m ≠ 0` and `x · mk 0 (1/m) 0`. -/

/-- `PROP_000178` (subdirectly irreducible) holds for `RING_000019`. -/
@[dart_ring_property]
theorem P_178_R_19 : P_178 R_19 := by
  have h01 : (R_19.mk 0 0 1 : R_19) ≠ 0 := by
    rw [← R_19.mk_zero]
    intro h
    have := (R_19.mk_eq_mk_iff.1 h).2.2
    norm_num at this
  refine ⟨TwoSidedIdeal.span {R_19.mk 0 0 1}, ?_, fun J hJ => ?_⟩
  · intro h
    have hmem := TwoSidedIdeal.subset_span (R := R_19) (s := {R_19.mk 0 0 1})
      (Set.mem_singleton _)
    rw [h] at hmem
    exact h01 ((TwoSidedIdeal.mem_bot _).1 hmem)
  · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hJ (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (h x hx))
    obtain ⟨a, b, m, rfl⟩ := R_19.exists_mk x
    change R_19.mk 0 0 1 ∈ J
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hm : m ≠ 0 := by
          rintro rfl
          apply hx0
          rw [ha, hb, ← R_19.mk_zero]
        have key : R_19.mk 0 0 1 = R_19.mk a b m * R_19.mk 0 (1 / m) 0 := by
          rw [ha, hb, R_19.mk_mul_mk, R_19.mk_eq_mk_iff]
          refine ⟨by simp, by simp, ?_⟩
          simp [hm]
        rw [key]
        exact J.mul_mem_right _ _ hxJ
      · have key : R_19.mk 0 0 1 = R_19.mk 0 0 (1 / b) * R_19.mk a b m := by
          rw [ha, R_19.mk_mul_mk, R_19.mk_eq_mk_iff]
          refine ⟨by simp, by simp, ?_⟩
          simp [hb]
        rw [key]
        exact J.mul_mem_left _ _ hxJ
    · have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
      have key : R_19.mk 0 0 1 = R_19.mk a b m * R_19.mk 0 0 (1 / (a : ℚ)) := by
        rw [R_19.mk_mul_mk, R_19.mk_eq_mk_iff]
        refine ⟨by simp, by simp, ?_⟩
        simp [ha']
      rw [key]
      exact J.mul_mem_right _ _ hxJ

end

end DartLean
