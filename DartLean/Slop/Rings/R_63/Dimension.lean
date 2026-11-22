module

public import DartLean.Slop.Rings.R_63.Properties
public import DartLean.Slop.Rings.R_63.Def
public import DartLean.Slop.Dimension.KrullDimNilKernel
public import DartLean.Slop.Rings.R_63.RegularLocus
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open TrivSqZeroExt

namespace DartLean

universe u

/-- DART's `DIM_000003` (cardinality) for `RING_000063`: **`ℵ₀`**.  `R_63 = ℤ ⋉ Pru₂` is
countable (`P_149_R_63`) and contains a copy of `ℤ` via `TrivSqZeroExt.inl`. -/
@[dart_ring_fact]
theorem R_63_card_eq : Cardinal.mk R_63.{u} = Cardinal.aleph0 := by
  have hc : Countable R_63.{u} := P_149_R_63
  have hi : Infinite R_63.{u} :=
    Infinite.of_injective (TrivSqZeroExt.inl (R := ℤ) (M := Pru2.PruferTwo.{u}))
      (fun a b h => by simpa using congrArg TrivSqZeroExt.fst h)
  exact Cardinal.mk_eq_aleph0 R_63.{u}

/-- DART's `DIM_000002` (composition length) for `RING_000063`: `∞`.  `R_63` is not semilocal
(`not_P_24_R_63`), and an Artinian ring is semilocal. -/
@[dart_ring_fact]
theorem R_63_length_eq : Module.length R_63.{u} R_63.{u} = ⊤ :=
  length_self_eq_top_of_not_P_24 not_P_24_R_63.{u}

/-- DART's `DIM_000002` (composition length) for `RING_000063`, **right** value: `∞`.
`R_63` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_63_length_op_eq : Module.length R_63.{u}ᵐᵒᵖ R_63.{u}ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_63.{u}]; exact R_63_length_eq.{u}

/-- The square-zero ideal `0 ⋉ ℤ(2^∞)` of `R_63` consists of nilpotents. -/
theorem R_63_kerIdeal_le_nilradical :
    (TrivSqZeroExt.kerIdeal ℤ Pru2.PruferTwo.{u} : Ideal (TrivSqZeroExt ℤ Pru2.PruferTwo.{u})) ≤
      nilradical (TrivSqZeroExt ℤ Pru2.PruferTwo.{u}) := by
  intro x hx
  refine ⟨2, ?_⟩
  have hfst : (TrivSqZeroExt.fst x : ℤ) = 0 := TrivInt.mem_kerIdeal_iff_fst.mp hx
  rw [sq]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hfst, zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_mul, hfst, zero_smul, MulOpposite.op_zero, zero_smul, add_zero,
      TrivSqZeroExt.snd_zero]

/-- **The classical Krull dimension of `RING_000063` is `1`**: the square-zero ideal `0 ⋉ ℤ(2^∞)`
is nil, so it does not change `Spec`, and the quotient is `ℤ` — a PID that is not a field.  (Same
argument as `R_43_krullDim_eq`, the other `ℤ`-trivial-extension in DART.) -/
@[dart_ring_fact]
theorem R_63_krullDim_eq : ringClassicalKrullDim R_63.{u} = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (TrivSqZeroExt ℤ Pru2.PruferTwo.{u}) = 1
  rw [← ringKrullDim_quotient_of_le_nilradical _ R_63_kerIdeal_le_nilradical,
    ringKrullDim_eq_of_ringEquiv (TrivInt.quotKerEquiv Pru2.PruferTwo.{u}),
    ringKrullDim_eq_of_ringEquiv (ULift.ringEquiv : ULift ℤ ≃+* ℤ)]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ (by simpa using Int.not_isField)

namespace R_63

open BadRelation

theorem two_smul_half : (2 : ℤ) • half.{u} = 0 := by
  apply Pru2.PruferTwo.equivPru.injective
  rw [map_zsmul, map_zero]
  exact Pru2.two_pow_smul_e_self 1

theorem even_smul_half {n : ℤ} (hn : Even n) : n • half.{u} = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, mul_comm, mul_smul, two_smul_half, smul_zero]

/-- The `2`-torsion of `ℤ(2^∞)` is `{0, 1/2}`. -/
theorem exists_smul_half_of_two_smul {m : Pru2.PruferTwo.{u}} (hm : (2 : ℤ) • m = 0) :
    ∃ n : ℤ, n • half.{u} = m := by
  rcases Pru2.PruferTwo.cyclic_comparable half m with h | ⟨d, hd⟩
  · exact h
  · rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine absurd ?_ half_ne_zero
      rw [← hd, ← two_mul, mul_comm, mul_smul, hm, smul_zero]
    · refine ⟨1, ?_⟩
      rw [one_smul, ← hd, add_smul, mul_comm, mul_smul, hm, smul_zero, zero_add, one_smul]

theorem ann_inl_two : ann (inl 2 : T.{u}) = Ideal.span {(inr half : T.{u})} := by
  ext x
  rw [mem_ann, Ideal.mem_span_singleton']
  constructor
  · intro hx
    have hf : x.fst = 0 := by
      have := congrArg TrivSqZeroExt.fst hx
      simp only [fst_mul, fst_inl, fst_zero] at this
      omega
    have hs : (2 : ℤ) • x.snd = 0 := by
      have := congrArg TrivSqZeroExt.snd hx
      rw [snd_mul', fst_inl, snd_inl, smul_zero, zero_add, snd_zero] at this
      exact this
    obtain ⟨n, hn⟩ := exists_smul_half_of_two_smul hs
    refine ⟨inl n, TrivSqZeroExt.ext ?_ ?_⟩
    · simp [hf]
    · rw [snd_mul', fst_inl, snd_inr, fst_inr, snd_inl, smul_zero, add_zero, hn]
  · rintro ⟨r, rfl⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · rw [snd_mul', snd_mul', fst_mul, fst_inl, snd_inl, fst_inr, snd_inr, smul_zero, zero_add,
        zero_smul, add_zero, smul_comm, two_smul_half, smul_zero, snd_zero]

theorem ann_inr_half : ann (inr half : T.{u}) = Ideal.span {(inl 2 : T.{u})} := by
  ext x
  rw [mem_ann, Ideal.mem_span_singleton']
  have hprod : x * inr half = inr (x.fst • half) := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · rw [snd_mul', fst_inr, snd_inr, zero_smul, add_zero, snd_inr]
  rw [hprod]
  constructor
  · intro hx
    have hx' : x.fst • half.{u} = 0 := by simpa using congrArg TrivSqZeroExt.snd hx
    have heven : Even x.fst := by
      rcases Int.even_or_odd x.fst with h | h
      · exact h
      · exact absurd hx' (odd_smul_half_ne_zero h)
    obtain ⟨k, hk⟩ := heven
    obtain ⟨z, hz⟩ := Pru2.PruferTwo.divisible 2 two_ne_zero x.snd
    refine ⟨inl k + inr z, TrivSqZeroExt.ext ?_ ?_⟩
    · simp [hk]; ring
    · rw [snd_mul', fst_inl, snd_inl, smul_zero, zero_add, snd_add, snd_inl, snd_inr, zero_add, hz]
  · rintro ⟨r, rfl⟩
    have : Even (r * inl 2 : T.{u}).fst := ⟨r.fst, by simp; ring⟩
    rw [even_smul_half this, inr_zero]

/-- `R_63 ↠ 𝔽₂`, `(n, m) ↦ n mod 2`. -/
noncomputable def chi2 : T.{u} →+* ZMod 2 :=
  (Int.castRingHom (ZMod 2)).comp (TrivSqZeroExt.fstHom ℤ ℤ Pru2.PruferTwo.{u}).toRingHom

theorem span_sup_ne_top :
    Ideal.span {(inl 2 : T.{u})} ⊔ Ideal.span {(inr half : T.{u})} ≠ ⊤ := by
  intro h
  have hle : Ideal.span {(inl 2 : T.{u})} ⊔ Ideal.span {(inr half : T.{u})} ≤
      RingHom.ker chi2.{u} := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_))
    · change ((2 : ℤ) : ZMod 2) = 0; decide
    · change ((0 : ℤ) : ZMod 2) = 0; exact Int.cast_zero
  rw [h, top_le_iff] at hle
  have : (1 : T.{u}) ∈ RingHom.ker chi2.{u} := hle ▸ Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at this
  exact one_ne_zero this

end R_63

open R_63 in
/-- **`DIM_000005` for `RING_000063`: weak global dimension `∞`.**  `a = (2, 0)` and `b = (0, ½)`
annihilate each other exactly: `ann a = b R`, `ann b = a R` (`ℤ(2^∞)` is divisible with `2`-torsion
`{0, ½}`), and `aR + bR ⊆ ker (R_63 ↠ 𝔽₂)`; so `R ⧸ aR` and `R ⧸ bR` are each other's syzygies and
neither is flat (Osofsky's "Case A", `GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair`). -/
@[dart_ring_fact]
theorem R_63_weakGlobalDim_eq : weakGlobalDim R_63.{u} = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_ann_pair (R := T.{u}) ann_inl_two ann_inr_half
    span_sup_ne_top

/-- **`DIM_000004` for `RING_000063`: global dimension `∞`** (both sides, `R_63` being
commutative). -/
@[dart_ring_fact]
theorem R_63_globalDimension_eq : globalDimension.{u} R_63.{u} = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_63_weakGlobalDim_eq

end DartLean
