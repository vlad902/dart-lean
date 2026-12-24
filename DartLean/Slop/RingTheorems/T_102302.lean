module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.Modules.SimpleModuleDensity
public import DartLean.Slop.Socle.ModuleSocle
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # `T_102302` — left mininjective, essential left socle and left McCoy imply stable finiteness

**Statement.** *"ring is mininjective on the left AND ring is essential socle on the left AND
ring is McCoy on the left ===> ring is stably finite"* (`T_102302/LOG.yaml`).

**Proof.**  No published source is known; the proof is this project's own.

1. *The two socles.*  In a left mininjective ring the left socle is contained in the right socle
   (`MinInjHelpers.op_mem_socle`).  Viewing the right socle as a two-sided (hence left) ideal `S`,
   essentiality of the left socle therefore makes `S` essential as a left ideal.
2. *Minimal right ideals have dimension one over their endomorphism division ring.*  Let `T` be a
   simple right ideal, `Δ = End_R(T)` (a division ring by Schur).  If `v,w ∈ T` are `Δ`-linearly
   independent, Jacobson–Chevalley density gives `p,c ∈ R` with `vp = w`, `wp = 0`, `wc = -v`.
   With `s = 1 + pc`, the nonzero polynomials `F = -C(vp) + C(v)X` and
   `G = C(p) + C(s)X` satisfy `F G = 0` (the coefficients of `C(v)FG` are
   `-v p²`, `vp - vps = -vp(pc)`, and `vs = v + vpc = 0`), while the constant left annihilator of
   `G` vanishes because `s - pc = 1`.  This contradicts left McCoy.  Hence `T` is one-dimensional
   over `Δ`, so the density/double-centralizer description gives that `R / ann_R(T)` is a division
   ring.
3. *Matrix defect.*  If `A B = 1` in `Mₙ(R)`, put `E = 1 - BA`.  Reducing modulo each
   `ann_R(T)` gives `BA = 1` in a division ring, so every entry of `E` is killed on the left by
   every minimal right ideal, hence by `S`.  If `E ≠ 0`, choose a nonzero row of `E`.  Essentiality
   of `S` scales it to a nonzero row with all entries in `S`.  Since `E² = E`, that row equals its
   product with `E`, but every term has a factor in `S` on the left and is therefore zero, a
   contradiction.  Thus `BA = 1`, proving stable finiteness.
-/

open Polynomial MulOpposite Matrix

namespace DartLean

universe u

variable {R : Type u} [Ring R]

namespace MininjMcCoyStablyFinite

/-- The left McCoy contradiction extracted from two `Δ`-linearly independent vectors in a simple
right ideal. -/
private theorem poly_contra (h156 : P_156.left R) (A B p c s : R)
    (hA0 : A ≠ 0) (hvp : A * p = B) (hwp : B * p = 0) (hwc : B * c = -A)
    (hs : s = 1 + p * c) : False := by
  set F : R[X] := - C (A * p) + C A * X with hF
  set G : R[X] := C p + C s * X with hG
  have hX : ∀ z : R, (X : R[X]) * C z = C z * X := fun z => X_mul_C z
  have hFG : F * G = - C (A * p * p) + C (A * p - A * p * s) * X + C (A * s) * X * X := by
    rw [hF, hG]
    simp only [map_sub, map_mul]
    rw [add_mul, mul_add, mul_add, mul_assoc (C A) X, hX, mul_assoc (C A) X,
      ← mul_assoc X, hX]
    noncomm_ring
  have h1 : A * p * p = 0 := by rw [hvp, hwp]
  have h2 : A * p - A * p * s = 0 := by
    rw [hs, mul_add, mul_one, hvp, ← mul_assoc B p c, hwp, zero_mul, add_zero, sub_self]
  have h3 : A * s = 0 := by
    rw [hs, mul_add, mul_one, ← mul_assoc, hvp, hwc, add_neg_cancel]
  have hFG0 : F * G = 0 := by rw [hFG, h1, h2, h3]; simp
  have hF0 : F ≠ 0 := by
    intro h
    have hc := congrArg (fun q : R[X] => q.coeff 1) h
    simp [hF] at hc
    apply hA0
    simpa using hc
  have hG0 : G ≠ 0 := by
    intro h
    have hc0 := congrArg (fun q : R[X] => q.coeff 0) h
    have hc1 := congrArg (fun q : R[X] => q.coeff 1) h
    have hc0' : p = 0 := by simpa [hG] using hc0
    have hc1' : s = 0 := by simpa [hG] using hc1
    have hs1 : s = 1 := by rw [hs, hc0', zero_mul, add_zero]
    have hAeq : A = 0 := by
      calc A = A * 1 := (mul_one A).symm
        _ = A * s := by rw [hs1]
        _ = A * 0 := by rw [hc1']
        _ = 0 := mul_zero A
    exact hA0 hAeq
  obtain ⟨r, hr, hrg⟩ := h156 F G hF0 hG0 hFG0
  have hrp : r * p = 0 := by
    have h := congrArg (fun q : R[X] => q.coeff 0) hrg
    simpa [hG, coeff_C_mul] using h
  have hrs : r * s = 0 := by
    have h := congrArg (fun q : R[X] => q.coeff 1) hrg
    simpa [hG, coeff_C_mul] using h
  apply hr
  have : r = r * s - r * p * c := by rw [hs]; noncomm_ring
  rw [this, hrs, hrp, zero_mul, sub_zero]

/-- A simple right ideal is free of rank one over its endomorphism division ring. -/
private theorem end_linearEquiv_self (h156 : P_156.left R) (T : Ideal Rᵐᵒᵖ)
    (hT : IsSimpleModule Rᵐᵒᵖ T) :
    Nonempty (Module.End Rᵐᵒᵖ T ≃ₗ[Module.End Rᵐᵒᵖ T] T) := by
  let : IsSimpleModule Rᵐᵒᵖ T := hT
  let D := Module.End Rᵐᵒᵖ T
  let : DivisionRing D := Module.End.instDivisionRing
  obtain ⟨v0, hv0⟩ : ∃ v0 : T, v0 ≠ 0 := @exists_ne T (IsSimpleModule.nontrivial Rᵐᵒᵖ T) 0
  have span_all : ∀ w : T, ∃ δ : D, δ • v0 = w := by
    intro w
    by_contra h
    push Not at h
    have hli : LinearIndependent D ![v0, w] := (LinearIndependent.pair_iff' hv0).mpr h
    obtain ⟨p, hp⟩ := hli.exists_smul_eq ![w, 0]
    obtain ⟨c, hc⟩ := hli.exists_smul_eq ![0, -v0]
    have hp0 := hp 0
    have hp1 := hp 1
    have hc1 := hc 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hc1
    set A : R := (v0 : Rᵐᵒᵖ).unop with hA
    set B : R := (w : Rᵐᵒᵖ).unop with hB
    have hvp : A * p.unop = B := by
      have := congrArg (fun t : T => (t : Rᵐᵒᵖ).unop) hp0
      simpa [hA, hB, Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul] using this
    have hwp : B * p.unop = 0 := by
      have := congrArg (fun t : T => (t : Rᵐᵒᵖ).unop) hp1
      simpa [hA, hB, Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul] using this
    have hwc : B * c.unop = -A := by
      have := congrArg (fun t : T => (t : Rᵐᵒᵖ).unop) hc1
      simp only [Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul] at this
      simpa [hA, hB] using this
    have hA0 : A ≠ 0 := by
      intro h0
      have hA' : (v0 : Rᵐᵒᵖ).unop = 0 := by simpa [hA] using h0
      have hv : (v0 : Rᵐᵒᵖ) = 0 := by simpa using congrArg MulOpposite.op hA'
      exact hv0 (Subtype.ext hv)
    exact poly_contra h156 A B p.unop c.unop (1 + p.unop * c.unop) hA0 hvp hwp hwc rfl
  have hinj : Function.Injective (LinearMap.toSpanSingleton D T v0) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha
    rw [Submodule.mem_bot]
    by_contra ha0
    obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr ha0
    have h2 := congrArg (fun x : T => (↑u⁻¹ : D) • x) ha
    have h2' : v0 = 0 := by simpa [smul_smul] using h2
    exact hv0 h2'
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton D T v0) := span_all
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩⟩

/-- The annihilator `ann_R(T) = {r : R | T r = 0}` of a right ideal `T`, as a left ideal of `R`. -/
private def rightAnn (T : Ideal Rᵐᵒᵖ) : Ideal R where
  carrier := {r : R | ∀ z ∈ T, z.unop * r = 0}
  zero_mem' := fun z _ => mul_zero _
  add_mem' := fun {a b} ha hb z hz => by rw [mul_add, ha z hz, hb z hz, add_zero]
  smul_mem' := fun c r hr z hz => by
    rw [smul_eq_mul, ← mul_assoc]
    exact hr (MulOpposite.op c * z) (T.mul_mem_left _ hz)

private instance rightAnn_isTwoSided (T : Ideal Rᵐᵒᵖ) : (rightAnn T).IsTwoSided where
  mul_mem_of_left := fun {r} a hr z hz => by
    rw [← mul_assoc, hr z hz, zero_mul]

private theorem mem_rightAnn {T : Ideal Rᵐᵒᵖ} {r : R} :
    r ∈ rightAnn T ↔ ∀ z ∈ T, z.unop * r = 0 := Iff.rfl

/-- `R / ann_R(T)` is a division ring for a simple right module `T`. -/
private theorem quotient_division (h156 : P_156.left R) (T : Ideal Rᵐᵒᵖ)
    (hT : IsSimpleModule Rᵐᵒᵖ T) :
    IsDivisionRing (R ⧸ rightAnn T) := by
  let : IsSimpleModule Rᵐᵒᵖ T := hT
  let D := Module.End Rᵐᵒᵖ T
  let : DivisionRing D := Module.End.instDivisionRing
  obtain ⟨e⟩ := end_linearEquiv_self h156 T hT
  have hfin : Module.Finite D T := Module.Finite.of_surjective e.toLinearMap e.surjective
  have : Module.Finite (Module.End Rᵐᵒᵖ T) T := hfin
  have : IsSimpleModule D T := by
    have : IsSimpleModule D D :=
      isSimpleModule_self_iff_isUnit.mpr ⟨inferInstance, fun x hx => isUnit_iff_ne_zero.mpr hx⟩
    exact IsSimpleModule.congr e.symm
  let : DivisionRing (Module.End D T) := Module.End.instDivisionRing
  have hdivEnd : IsDivisionRing (Module.End D T) :=
    ⟨inferInstance, fun a ha => isUnit_iff_ne_zero.mpr ha⟩
  let eQ := SimpleModuleDensity.annihilatorQuotientRingEquiv (A := Rᵐᵒᵖ) (U := T)
  have hdivQ : IsDivisionRing (Rᵐᵒᵖ ⧸ Module.annihilator Rᵐᵒᵖ T) := by
    refine ⟨@Equiv.nontrivial _ _ eQ.toEquiv hdivEnd.nontrivial, fun a ha => ?_⟩
    have hne : eQ a ≠ 0 := fun h => ha (eQ.injective (by simpa using h))
    have hu := hdivEnd.forall_isUnit (eQ a) hne
    exact (MulEquiv.isUnit_map eQ).mp hu
  let annA := Module.annihilator Rᵐᵒᵖ T
  let φ : R →+* (Rᵐᵒᵖ ⧸ annA)ᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op (Ideal.Quotient.mk annA (MulOpposite.op r))
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun a b => by simp [MulOpposite.op_add]
      map_mul' := fun a b => by
        simp only [MulOpposite.op_mul, map_mul] }
  have hker : RingHom.ker φ = rightAnn T := by
    ext r
    rw [RingHom.mem_ker]
    constructor
    · intro hr
      rw [mem_rightAnn]
      intro z hz
      have hmk : Ideal.Quotient.mk annA (MulOpposite.op r) = 0 := by
        have := congrArg MulOpposite.unop hr
        simpa [φ] using this
      have hop : MulOpposite.op r ∈ annA := Ideal.Quotient.eq_zero_iff_mem.mp hmk
      have hkill := Module.mem_annihilator.mp hop
      have h0 := hkill ⟨z, hz⟩
      have := congrArg (fun x : T => (x : Rᵐᵒᵖ).unop) h0
      simpa [Submodule.coe_smul, smul_eq_mul, MulOpposite.unop_mul] using this
    · intro hr
      rw [mem_rightAnn] at hr
      have hmk : Ideal.Quotient.mk annA (MulOpposite.op r) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
        intro z
        have hz := hr z z.property
        have hsub := congrArg (fun s : R => MulOpposite.op s) hz
        apply Subtype.ext
        simpa [Submodule.coe_smul, smul_eq_mul, MulOpposite.op_mul] using hsub
      change MulOpposite.op (Ideal.Quotient.mk annA (MulOpposite.op r)) = 0
      rw [hmk, MulOpposite.op_zero]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨q, rfl⟩ : ∃ q : Rᵐᵒᵖ ⧸ annA, y = MulOpposite.op q := ⟨MulOpposite.unop y, by simp⟩
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := annA) q
    refine ⟨a.unop, ?_⟩
    simp [φ, ha]
  let eR : (R ⧸ rightAnn T) ≃+* (Rᵐᵒᵖ ⧸ annA)ᵐᵒᵖ := by
    let e0 : (R ⧸ RingHom.ker φ) ≃+* (Rᵐᵒᵖ ⧸ annA)ᵐᵒᵖ := φ.quotientKerEquivOfSurjective hsurj
    exact (Ideal.quotEquivOfEq hker.symm).trans e0
  let : DivisionRing (Rᵐᵒᵖ ⧸ annA) := hdivQ.toDivisionRing
  have hdivOpp : IsDivisionRing (Rᵐᵒᵖ ⧸ annA)ᵐᵒᵖ := by
    refine ⟨inferInstance, fun a ha => ?_⟩
    have hne : a.unop ≠ 0 := fun h => ha (by simpa using congrArg MulOpposite.op h)
    exact isUnit_unop.mp (hdivQ.forall_isUnit a.unop hne)
  refine ⟨@Equiv.nontrivial _ _ eR.toEquiv hdivOpp.nontrivial, fun a ha => ?_⟩
  have hne : eR a ≠ 0 := fun h => ha (eR.injective (by simpa using h))
  exact (MulEquiv.isUnit_map eR).mp (hdivOpp.forall_isUnit (eR a) hne)

/-- Every entry of `1 - BA` is killed on the left by a simple right ideal `T`. -/
private theorem minimal_right_mul_entry_eq_zero
    (h156 : P_156.left R) (T : Ideal Rᵐᵒᵖ) (hT : IsSimpleModule Rᵐᵒᵖ T)
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) (i j : Fin n)
    {s : R} (hs : MulOpposite.op s ∈ T) :
    s * ((1 - B * A) i j) = 0 := by
  let : IsSimpleModule Rᵐᵒᵖ T := hT
  let Q := R ⧸ rightAnn T
  have hdiv : IsDivisionRing Q := quotient_division h156 T hT
  have hsf : IsStablyFiniteRing Q := isStablyFiniteRing_of_isDivisionRing hdiv
  let π : R →+* Q := Ideal.Quotient.mk (rightAnn T)
  have h1 : π.mapMatrix (m := Fin n) A * π.mapMatrix (m := Fin n) B = 1 := by
    rw [← map_mul, hAB, map_one]
  have hBA : π.mapMatrix (m := Fin n) B * π.mapMatrix (m := Fin n) A = 1 := by
    exact mul_eq_one_comm.mp h1
  have h2 : π.mapMatrix (m := Fin n) (B * A - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hBA, sub_self]
  have hentry : π ((B * A - 1) i j) = 0 := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) Q => M i j) h2
    simpa using this
  have hmem : ((B * A - 1) i j) ∈ rightAnn T := Ideal.Quotient.eq_zero_iff_mem.mp hentry
  have hkill := (mem_rightAnn.mp hmem) (MulOpposite.op s) hs
  have hk : s * ((B * A - 1) i j) = 0 := by simpa using hkill
  have hnegmat : (1 - B * A) = -(B * A - 1) := by abel
  rw [hnegmat, Matrix.neg_apply, mul_neg, hk, neg_zero]

/-- The right socle of `R`, as a two-sided (hence left) ideal. -/
private def rightSocle (R : Type u) [Ring R] : Ideal R where
  carrier := {x | MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ}
  add_mem' := fun {a b} ha hb => by
    simpa [MulOpposite.op_add] using (Ring.socle Rᵐᵒᵖ).add_mem ha hb
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    change MulOpposite.op (c * x) ∈ Ring.socle Rᵐᵒᵖ
    rw [MulOpposite.op_mul]
    exact Ideal.mul_mem_right _ _ hx

@[simp] private theorem mem_rightSocle {x : R} :
    x ∈ rightSocle R ↔ MulOpposite.op x ∈ Ring.socle Rᵐᵒᵖ := Iff.rfl

/-- Every entry of `1 - BA` is killed on the left by the right socle. -/
private theorem rightSocle_mul_entry_eq_zero (h156 : P_156.left R)
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) (i j : Fin n) :
    ∀ s ∈ rightSocle R, s * ((1 - B * A) i j) = 0 := by
  intro s hs
  rw [mem_rightSocle] at hs
  rw [Ring.socle_def, sSup_eq_iSup'] at hs
  refine Submodule.iSup_induction _
    (motive := fun z : Rᵐᵒᵖ => z.unop * ((1 - B * A) i j) = 0) hs ?_ ?_ ?_
  · intro T z hz
    exact minimal_right_mul_entry_eq_zero h156 T T.property hAB i j hz
  · simp
  · intro y z hy hz
    rw [MulOpposite.unop_add, add_mul, hy, hz, add_zero]

/-- An essential left ideal scales any nonzero row into a nonzero row with all entries in it. -/
private theorem exists_mul_mem_of_isEssential {I : Ideal R} (hI : IsEssential I)
    {n : ℕ} {v : Fin n → R} (hv : v ≠ 0) :
    ∃ r : R, (∃ j, r * v j ≠ 0) ∧ ∀ j, r * v j ∈ I := by
  have key : ∀ m : ℕ, ∃ r : R, (∃ j, r * v j ≠ 0) ∧
      ∀ j : Fin n, (j : ℕ) < m → r * v j ∈ I := by
    intro m
    induction m with
    | zero =>
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact ⟨1, ⟨j, by rwa [one_mul]⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨r, hr0, hrI⟩ := ih
      by_cases hm : m < n
      · by_cases hin : r * v ⟨m, hm⟩ ∈ I
        · refine ⟨r, hr0, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hrI j hj
          · have : j = ⟨m, hm⟩ := Fin.ext hj
            rw [this]; exact hin
        · have hx0 : r * v ⟨m, hm⟩ ≠ 0 := fun h => hin (h ▸ I.zero_mem)
          have hne := hI (Ideal.span {r * v ⟨m, hm⟩})
            (fun h => hx0 (Ideal.span_singleton_eq_bot.mp h))
          obtain ⟨z, ⟨hzI, hz⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz
          refine ⟨t * r, ⟨⟨m, hm⟩, by rwa [mul_assoc]⟩, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · rw [mul_assoc]; exact I.mul_mem_left t (hrI j hj)
          · have : j = ⟨m, hm⟩ := Fin.ext hj
            rw [this, mul_assoc]; exact hzI
      · exact ⟨r, hr0, fun j _ => hrI j (by omega)⟩
  obtain ⟨r, hr0, hrI⟩ := key n
  exact ⟨r, hr0, fun j => hrI j j.isLt⟩

/-- The right socle is an essential left ideal in a left mininjective ring with essential left
socle. -/
private theorem rightSocle_isEssential (hmi : P_179.left R) (h101 : P_101.left R) :
    IsEssential (rightSocle R) :=
  IsEssential.mono (fun _ hx => MinInjHelpers.op_mem_socle hmi hx) h101

end MininjMcCoyStablyFinite

open MininjMcCoyStablyFinite

/-- **`T_102302`** (`T_102302/LOG.yaml`, side codes `2:179 ∧ 2:101 ∧ 2:156 ⟹ 0:42`):
*left mininjective ∧ essential left socle ∧ left McCoy ⟹ stably finite.* -/
@[dart_ring_theorem]
theorem T_102302 : P_179.left R ∧ P_101.left R ∧ P_156.left R → P_42 R := by
  rintro ⟨hmi, h101, h156⟩
  change IsStablyFiniteRing R
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  set f := 1 - B * A with hfdef
  have hkill : ∀ s ∈ rightSocle R, ∀ i j, s * f i j = 0 := by
    intro s hs i j
    exact rightSocle_mul_entry_eq_zero h156 hAB i j s hs
  have hff : f * f = f := by
    rw [hfdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, mul_assoc B,
      ← mul_assoc A, hAB, one_mul]
    abel
  suffices hf0 : f = 0 by rw [hfdef, sub_eq_zero] at hf0; exact hf0.symm
  by_contra hf0
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (funext h)
  have hSess : IsEssential (rightSocle R) :=
    rightSocle_isEssential hmi h101
  obtain ⟨r, ⟨j, hj⟩, hrS⟩ := exists_mul_mem_of_isEssential hSess hi
  apply hj
  have hrow : f i j = ∑ l, f i l * f l j := by
    conv_lhs => rw [← hff]
    rw [Matrix.mul_apply]
  have hrrow : r * f i j = ∑ l, (r * f i l) * f l j := by
    rw [hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (mul_assoc r (f i l) (f l j)).symm
  rw [hrrow]
  refine Finset.sum_eq_zero fun l _ => ?_
  exact hkill (r * f i l) (hrS l) l j

/-- The mirror of `T_102302`: *right mininjective ∧ essential right socle ∧ right McCoy ⟹
stably finite.* -/
theorem T_102302_mirror : P_179.right R ∧ P_101.right R ∧ P_156.right R → P_42 R :=
  fun h => (SymmetricRingProperty.symmetric_iff' R P_42).mpr (T_102302 (R := Rᵐᵒᵖ) h)

end DartLean
