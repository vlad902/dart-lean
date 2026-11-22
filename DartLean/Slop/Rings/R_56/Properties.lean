module

public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Rings.R_56.TrivSqZeroExtRightIdeals
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.Slop.Socle.VRingSimpleInjective
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.Slop.Rings.R_56.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_56.SOpNoetherian
public import DartLean.Slop.Rings.R_56.RescoTensor
public import DartLean.Slop.Idealization.JohnsTrivialExtension
public import DartLean.Slop.PI.ExistentiallyClosedConjugacy
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.Rings.R_56.Subsets

@[expose] public section

/-! # `R_56`: ring-property facts

Proofs of `P_m` facts about `R_56` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000056` is neither left nor right Artinian

* **Left**: the left socle of `R = T(S, D)` is zero (`DartLean.R_56_socle_eq`, `LeftSocle.lean`), and a
  nonzero left Artinian ring has a minimal left ideal (`not_isArtinianRing_of_socle_eq_bot`).
* **Right** (DaRT: Nicholson–Yousif, *Quasi-Frobenius Rings*, Example 8.16, p. 212): right
  ideals of the domain `S` embed into right ideals of `R`, and a right Artinian domain is a
  division ring, while `S` is not (`R_56.not_isSimpleModule_S`) —
  `not_isArtinianRing_op_trivSqZeroExt`.
-/



universe u

/-- **`RING_000056` is not left Artinian** (its left socle is zero). -/
@[dart_ring_property]
theorem not_P_63_left_R_56 (prm : R_56.Param.{u}) : ¬ P_63.left (R_56 prm) :=
  not_isArtinianRing_of_socle_eq_bot (DartLean.R_56_socle_eq prm)

/-- **`RING_000056` is not right Artinian** (N&Y Example 8.16, p. 212). -/
@[dart_ring_property]
theorem not_P_63_right_R_56 (prm : R_56.Param.{u}) : ¬ P_63.right (R_56 prm) :=
  not_isArtinianRing_op_trivSqZeroExt (W := prm.D) (R_56.not_isSimpleModule_S prm)

end

section

universe u

/-- `RING_000056` is not left Bezout (`PROP_000067`, `lacks:2`): the f.g. left ideal
`R(0,1) + R(0,d)`, with `d` not commuting with `a`, is not principal. -/
@[dart_ring_property]
theorem not_P_67_left_R_56 (prm : R_56.Param.{u}) : ¬ P_67.left (R_56 prm) := by
  change ¬ IsBezout (TrivSqZeroExt (R_56.S prm) prm.D)
  intro hB
  obtain ⟨d, hd⟩ := R_56.exists_not_commute_a prm
  set L : Ideal (TrivSqZeroExt (R_56.S prm) prm.D) :=
    Ideal.span {TrivSqZeroExt.inr (1 : prm.D), TrivSqZeroExt.inr d} with hL
  have hfg : L.FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨_⟩ := IsBezout.isPrincipal_of_FG L hfg
  set x := Submodule.IsPrincipal.generator L with hx
  have hLx : Ideal.span {x} = L := Submodule.IsPrincipal.span_singleton_generator L
  have hxL : x ∈ L := hLx ▸ Ideal.mem_span_singleton_self x
  have hxfst : x.fst = 0 := by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxL
    rw [← hab]
    simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul]
  have hxeq : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext (by simpa using hxfst) (by simp)
  have h1 : (TrivSqZeroExt.inr (1 : prm.D) : TrivSqZeroExt (R_56.S prm) prm.D) ∈ Ideal.span {x} := by
    rw [hLx]; exact Ideal.subset_span (by simp)
  have h2 : (TrivSqZeroExt.inr d : TrivSqZeroExt (R_56.S prm) prm.D) ∈ Ideal.span {x} := by
    rw [hLx]; exact Ideal.subset_span (by simp)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h2
  rw [hxeq, mul_inr, R_56.smul_def] at ha hb
  have ha' : R_56.γ prm a.fst * x.snd = 1 := by simpa using congrArg TrivSqZeroExt.snd ha
  have hb' : R_56.γ prm b.fst * x.snd = d := by simpa using congrArg TrivSqZeroExt.snd hb
  have hv : x.snd = (R_56.γ prm a.fst)⁻¹ := eq_inv_of_mul_eq_one_right ha'
  have hdd : d = R_56.γ prm b.fst * (R_56.γ prm a.fst)⁻¹ := by rw [← hv, hb']
  have hcom : ∀ s : R_56.S prm, Commute prm.a (R_56.γ prm s) := fun s =>
    ((Subalgebra.mem_centralizer_iff _).mp (R_56.γC prm s).property prm.a rfl)
  have hc : Commute prm.a d := by
    rw [hdd]
    exact (hcom b.fst).mul_right (hcom a.fst).inv_right₀
  exact hd hc.eq.symm

end

section

/-! ### `RING_000056` is right dual

DaRT: the Faith–Menal ring `R = T(S, D)`, `S = D ⊗_F F(x)` with `D` countable existentially
closed over `F`, is right dual (every right ideal is a right annihilator) — it is a right Johns
ring.  C. Faith, P. Menal, *A counter example to a conjecture of Johns*, Proc. Amer. Math. Soc.
**116** (1992) 21–26, **Theorem 2.1** and **Corollary 2.3**.

Proof chain.
* (C) `D` has the conjugacy property (Cohn, *Skew Fields*, Th. 8.3.2) —
  `isExistentiallyClosed_hasConjugacyProperty`, via the matrix HNN extension
  `exists_matrix_conj` (`DartLean/Slop/FreeAlgebra/MatrixHNN.lean`).
* (B) Resco's Theorem (`R_56.RescoTensor.baer_and_unique`): so every simple right `S`-module is
  injective and any two are isomorphic; `S` is not a division ring (`not_isSimpleModule_op_S`).
* `D` is a simple right `S`-module (`isSimpleModule_op_D`), hence *the* simple right module.
* (A) Faith–Menal Th. 2.1 (`isRightJohns_trivSqZeroExt`): `T(S, D)` is right Johns, in particular
  right dual.
-/



universe u

open MulOpposite

namespace R_56

variable (prm : R_56.Param.{u})

/-- `S` is not a division ring on the right: `t` has no right inverse (`S` is a domain and `t` has
no left inverse). -/
theorem not_isSimpleModule_op_S : ¬ IsSimpleModule (S prm)ᵐᵒᵖ (S prm)ᵐᵒᵖ := by
  intro hs
  have hspan : Submodule.span (S prm)ᵐᵒᵖ {op (t prm)} = ⊤ :=
    (hs.eq_bot_or_eq_top _).resolve_left fun h0 =>
      t_ne_zero prm (op_injective (by simpa using Submodule.span_singleton_eq_bot.mp h0))
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := 1))
  have h1 : t prm * unop u = 1 := by simpa using congrArg unop hu
  have h2 : unop u * t prm = 1 := by
    have : t prm * (unop u * t prm - 1) = 0 := by
      rw [mul_sub, ← mul_assoc, h1, one_mul, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (t_ne_zero prm)
    · exact sub_eq_zero.mp h
  exact not_left_inv_t prm _ h2

end R_56

/-- **`RING_000056` is right dual** (Faith–Menal Cor. 2.3).  Depends on the unformalized
`isExistentiallyClosed_hasConjugacyProperty` (Cohn Th. 8.3.2). -/
@[dart_ring_property]
theorem P_91_right_R_56 (prm : R_56.Param.{u}) : P_91.right (R_56 prm) := by
  obtain ⟨hbaer, huniq⟩ := R_56.RescoTensor.baer_and_unique
    (isExistentiallyClosed_hasConjugacyProperty prm.existentiallyClosed)
    (R_56.not_isSimpleModule_op_S prm)
  have hW := R_56.isSimpleModule_op_D prm
  exact p91_right_of_isRightDualRing
    (isRightJohns_trivSqZeroExt hW (hbaer _ hW) fun M _ _ hM => huniq M prm.D hM hW).2

end

section

universe u

/-- `RING_000056` is right uniform (`PROP_000105`, `has_on_right = true`): the simple right ideal
`0 ⊕ D` is contained in every nonzero right ideal. -/
@[dart_ring_property]
theorem P_105_right_R_56 (prm : R_56.Param.{u}) : P_105.right (R_56 prm) := by
  change Nontrivial (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ ∧
    ∀ I J : Ideal (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥
  have hA := isAtom_sqZeroOp (R := R_56.S prm) (W := prm.D) (R_56.isSimpleModule_op_D prm)
  have key : ∀ I : Ideal (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ, I ≠ ⊥ →
      sqZeroOp (R_56.S prm) prm.D ≤ I := fun I hI => by
    have h := inf_sqZeroOp_ne_bot (W := prm.D) hI
    have := hA.le_iff.mp (inf_le_right : I ⊓ sqZeroOp (R_56.S prm) prm.D ≤ _)
    rcases this with h0 | h0
    · exact absurd h0 h
    · rw [← h0]; exact inf_le_left
  refine ⟨inferInstance, fun I J hI hJ h => hA.1 ?_⟩
  exact eq_bot_iff.mpr (h ▸ le_inf (key I hI) (key J hJ))

end

section

/-! ### `RING_000056` is right Ikeda–Nakayama

Nonzero right ideals of `R = T(S, D)` are `I₀ ⊕ D` (`I₀` a right ideal of `S`), with left
annihilator `0 ⊕ ann_D(I₀)`.  `D_S` is simple, hence injective by Resco's Theorem
(`R_56.RescoTensor.baer_and_unique`), which gives `ann_D(I₀ ∩ I₀') = ann_D(I₀) + ann_D(I₀')`
(`P_106_toPred_op_trivSqZeroExt`).
-/



universe u

/-- **`RING_000056` is right Ikeda–Nakayama** (`PROP_000106`, `has:3`). -/
@[dart_ring_property]
theorem P_106_right_R_56 (prm : R_56.Param.{u}) : P_106.right (R_56 prm) := by
  have hW := R_56.isSimpleModule_op_D prm
  have hbaer := (R_56.RescoTensor.baer_and_unique.{u, u, u, u, u}
    (isExistentiallyClosed_hasConjugacyProperty prm.existentiallyClosed)
    (R_56.not_isSimpleModule_op_S prm)).1 _ hW
  exact P_106_toPred_op_trivSqZeroExt hW hbaer

end

section

universe u

open MulOpposite

/-- **`RING_000056` is a right max ring** (`PROP_000148`, `has:3`; Faith–Menal Cor. 2.3).
Every simple right `S`-module is Baer (Resco), so `Sᵐᵒᵖ` is a left V ring (Villamayor), hence a
left max ring (`T_387`); the square-zero ideal `0 ⊕ D` is T-nilpotent, so the Koifman/Markov
reduction lifts this to `R`. -/
@[dart_ring_property]
theorem P_148_right_R_56 (prm : R_56.Param.{u}) : P_148.right (R_56 prm) := by
  have hbaer := (R_56.RescoTensor.baer_and_unique.{u, u, u, u, u}
    (isExistentiallyClosed_hasConjugacyProperty prm.existentiallyClosed)
    (R_56.not_isSimpleModule_op_S prm)).1
  have hV : P_75.left (R_56.S prm)ᵐᵒᵖ := fun M _ _ =>
    sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ =>
      hbaer ((R_56.S prm)ᵐᵒᵖ ⧸ J)
        (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ))) M
  have hmax : P_148.left (R_56.S prm)ᵐᵒᵖ := T_387 hV
  let f : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ →+* (R_56.S prm)ᵐᵒᵖ :=
    RingHom.op (R_56.fstRingHom prm)
  have hsurj : Function.Surjective f := fun s => ⟨op (TrivSqZeroExt.inl s.unop), rfl⟩
  have hsq : ∀ x y : TrivSqZeroExt (R_56.S prm) prm.D, x.fst = 0 → y.fst = 0 → x * y = 0 := by
    intro x y hx hy
    ext
    · simp [hx]
    · simp [TrivSqZeroExt.snd_mul, hx, hy]
  change P_148.left (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ
  refine MarkovMaxPI.P_148_left_of_quotient_of_isLeftTNilpotent (RingHom.ker f)
    (P_148.well_defined (RingHom.quotientKerEquivOfSurjective hsurj).symm hmax) ?_
  intro g hg
  refine ⟨1, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have h0 : (g 0).unop.fst = 0 := by
    have := congrArg unop (hg 0)
    exact this
  have h1 : (g 1).unop.fst = 0 := by
    have := congrArg unop (hg 1)
    exact this
  exact unop_injective (by simp [hsq _ _ h1 h0])

end

section

universe u

/-- A tensor product of countable modules is countable. -/
theorem countable_tensorProduct {A M N : Type*} [CommSemiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module A M] [Module A N] [Countable M] [Countable N] :
    Countable (TensorProduct A M N) := by
  classical
  have : Countable (Finset (M × N)) := inferInstance
  refine Function.Surjective.countable
    (f := fun s : Finset (M × N) => ∑ x ∈ s, x.1 ⊗ₜ[A] x.2) fun z => ?_
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  exact ⟨s, hs.symm⟩

/-- `RING_000056` is countable (`PROP_000149`): `R = S × D` with `D` countable and `S = D ⊗ F(x)`
countable. -/
@[dart_ring_property]
theorem P_149_R_56 (prm : R_56.Param.{u}) : P_149 (R_56 prm) := by
  change Countable (TrivSqZeroExt (R_56.S prm) prm.D)
  have hF : Countable prm.F :=
    Function.Injective.countable (algebraMap prm.F prm.D).injective
  have hRF : Countable (RatFunc prm.F) := by
    have : Countable (Polynomial prm.F × Polynomial prm.F) := inferInstance
    refine Function.Surjective.countable
      (f := fun pq : Polynomial prm.F × Polynomial prm.F =>
        algebraMap (Polynomial prm.F) (RatFunc prm.F) pq.1 /
          algebraMap (Polynomial prm.F) (RatFunc prm.F) pq.2) fun z => ?_
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (A := Polynomial prm.F) z
    exact ⟨(x, y), h⟩
  have hS : Countable (R_56.S prm) := countable_tensorProduct
  have : Countable (R_56.S prm × prm.D) := inferInstance
  exact Function.Injective.countable (f := fun x : TrivSqZeroExt (R_56.S prm) prm.D =>
    (x.fst, x.snd)) fun x y h => by
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

end

section

/-! ### `RING_000056` has the unique generator property on both sides

Units of `R = T(S, D)` are the `(u, y)` with `u ∈ S^×` (`TrivSqZeroExt.isUnit_iff_isUnit_fst`).
If `Ra = Rb` (resp. `aR = bR`) with `a = (a₁, a₂)`, `a₁ ≠ 0`, then `a = r b`, `b = r' a` force
`r₁ r'₁ = 1` in the domain `S`, so `r` is a unit.  If `a₁ = 0` then `b₁ = 0`:
* on the left, `a₂ = γ(r₁ r'₁) a₂` gives `r₁ r'₁ = 1` (`γ` injective), and `a = (r₁, 0) b`;
* on the right, `a = b (d ⊗ 1, 0)` with `d = b₂⁻¹ a₂`, a unit of `S`.
-/



universe u

open MulOpposite _root_.TrivSqZeroExt TensorProduct

namespace R_56

variable (prm : R_56.Param.{u})

/-- `S` is Dedekind-finite (it is a domain). -/
theorem mul_eq_one_comm {x y : S prm} (h : x * y = 1) : y * x = 1 := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have : (y * x - 1) * y = 0 := by rw [sub_mul, mul_assoc, h, mul_one, one_mul, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hy)

theorem isUnit_of_mul_eq_one {x y : S prm} (h : x * y = 1) : IsUnit x :=
  ⟨⟨x, y, h, mul_eq_one_comm prm h⟩, rfl⟩

end R_56

/-- **`RING_000056` is left UGP** (`PROP_000157`, `has:2`). -/
@[dart_ring_property]
theorem P_157_left_R_56 (prm : R_56.Param.{u}) : P_157.left (R_56 prm) := by
  change ∀ a b : TrivSqZeroExt (R_56.S prm) prm.D, {x | ∃ r, x = r * a} = {x | ∃ r, x = r * b} →
    ∃ u, IsUnit u ∧ a = u * b
  intro a b hab
  have ha : a ∈ {x | ∃ r, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x | ∃ r, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨r, hr⟩ := ha
  obtain ⟨r', hr'⟩ := hb
  have h1 : a.fst = r.fst * b.fst := by rw [hr, fst_mul]
  have h2 : b.fst = r'.fst * a.fst := by rw [hr', fst_mul]
  by_cases ha1 : a.fst = 0
  · have hb1 : b.fst = 0 := by rw [h2, ha1, mul_zero]
    have h3 : a.snd = R_56.γ prm r.fst * b.snd := by
      rw [hr, snd_mul, hb1, op_zero, zero_smul, add_zero, R_56.smul_def]
    have h4 : b.snd = R_56.γ prm r'.fst * a.snd := by
      rw [hr', snd_mul, ha1, op_zero, zero_smul, add_zero, R_56.smul_def]
    by_cases ha2 : a.snd = 0
    · have hb2 : b.snd = 0 := by rw [h4, ha2, mul_zero]
      refine ⟨1, isUnit_one, ?_⟩
      rw [one_mul]
      ext
      · rw [ha1, hb1]
      · rw [ha2, hb2]
    · have hγ : R_56.γ prm (r.fst * r'.fst) = 1 := by
        rw [map_mul]
        refine mul_right_cancel₀ ha2 ?_
        rw [one_mul, mul_assoc, ← h4, ← h3]
      have hrr : r.fst * r'.fst = 1 :=
        R_56.γ_injective prm (hγ.trans (map_one _).symm)
      refine ⟨inl r.fst, isUnit_inl_iff.mpr (R_56.isUnit_of_mul_eq_one prm hrr), ?_⟩
      ext
      · rw [fst_mul, fst_inl, ha1, hb1, mul_zero]
      · rw [snd_mul, fst_inl, snd_inl, smul_zero, add_zero, R_56.smul_def, h3]
  · have hrr : r.fst * r'.fst = 1 := by
      refine mul_right_cancel₀ ha1 ?_
      rw [one_mul, mul_assoc, ← h2, ← h1]
    exact ⟨r, isUnit_iff_isUnit_fst.mpr (R_56.isUnit_of_mul_eq_one prm hrr), hr⟩

/-- **`RING_000056` is right UGP** (`PROP_000157`, `has:3`). -/
@[dart_ring_property]
theorem P_157_right_R_56 (prm : R_56.Param.{u}) : P_157.right (R_56 prm) := by
  change ∀ a b : (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ,
    {x | ∃ r, x = r * a} = {x | ∃ r, x = r * b} → ∃ u, IsUnit u ∧ a = u * b
  intro a b hab
  have ha : a ∈ {x | ∃ r, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x | ∃ r, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨r, hr⟩ := ha
  obtain ⟨r', hr'⟩ := hb
  have hr0 : a.unop = b.unop * r.unop := by rw [hr, unop_mul]
  have hr0' : b.unop = a.unop * r'.unop := by rw [hr', unop_mul]
  have h1 : a.unop.fst = b.unop.fst * r.unop.fst := by rw [hr0, fst_mul]
  have h2 : b.unop.fst = a.unop.fst * r'.unop.fst := by rw [hr0', fst_mul]
  by_cases ha1 : a.unop.fst = 0
  · have hb1 : b.unop.fst = 0 := by rw [h2, ha1, zero_mul]
    have h4 : b.unop.snd = op r'.unop.fst • a.unop.snd := by
      rw [hr0', snd_mul, ha1, zero_smul, zero_add]
    by_cases ha2 : a.unop.snd = 0
    · have hb2 : b.unop.snd = 0 := by rw [h4, ha2, smul_zero]
      refine ⟨1, isUnit_one, ?_⟩
      rw [one_mul]
      apply unop_injective
      ext
      · rw [ha1, hb1]
      · rw [ha2, hb2]
    · have hb2 : b.unop.snd ≠ 0 := by
        intro h
        have : a.unop.snd = 0 := by rw [hr0, snd_mul, hb1, h, smul_zero, zero_smul, add_zero]
        exact ha2 this
      set d : prm.D := (b.unop.snd)⁻¹ * a.unop.snd with hd
      have hd0 : d ≠ 0 := mul_ne_zero (inv_ne_zero hb2) ha2
      have hunit : IsUnit (d ⊗ₜ (1 : RatFunc prm.F) : R_56.S prm) :=
        ⟨⟨d ⊗ₜ 1, d⁻¹ ⊗ₜ 1, by simp [mul_inv_cancel₀ hd0, Algebra.TensorProduct.one_def],
          by simp [inv_mul_cancel₀ hd0, Algebra.TensorProduct.one_def]⟩, rfl⟩
      refine ⟨op (inl (d ⊗ₜ (1 : RatFunc prm.F))), (isUnit_inl_iff.mpr hunit).op, ?_⟩
      apply unop_injective
      rw [unop_mul, unop_op]
      ext
      · rw [fst_mul, fst_inl, ha1, hb1, zero_mul]
      · rw [snd_mul, snd_inl, smul_zero, zero_add, fst_inl, R_56.op_tmul_one_smul, hd,
          ← mul_assoc, mul_inv_cancel₀ hb2, one_mul]
  · have hrr : r'.unop.fst * r.unop.fst = 1 := by
      refine mul_left_cancel₀ ha1 ?_
      rw [mul_one, ← mul_assoc, ← h2, ← h1]
    have hu : IsUnit r.unop.fst :=
      ⟨⟨r.unop.fst, r'.unop.fst, R_56.mul_eq_one_comm prm hrr, hrr⟩, rfl⟩
    exact ⟨r, (isUnit_iff_isUnit_fst.mpr hu).op, hr⟩

end

end DartLean
