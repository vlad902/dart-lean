module

public import DartLean.Slop.PIRPrimaryOre.Deep
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.CSContinuous.GoldieCSSymmetry
public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentsNotNoetherian
public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF
public import DartLean.Slop.Distributive.PrimarySerialPIR
public import DartLean.Slop.Divisibility.PIRUniformFactors
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingProperties.P_87.Meta
public import DartLean.Slop.RingProperties.P_107.Meta

@[expose] public section

/-! # Left principal ideal rings that are right CS

Engine of `T_101213`, `T_101215`, `T_101217` and `T_101218`.  Let `R` be a left principal ideal
ring that is right CS.  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal
Rings*, LNM 123, Springer 1970, II.4.1–4.2; `PIRSocleFactor.exists_primary_decomposition`) `R` is
a finite product of left PIRs `B` with a nilpotent two-sided `W` and `B ⧸ W` prime, and right CS
passes to each factor.

**Core (`isArtinianRing_of_primary_of_cs`)**: such a factor with `W ≠ 0` is left Artinian.  Right
CS together with left Noetherianity gives finite right uniform dimension
(`CSOrthFinite.P_85_left_of_isCSRing`), so for `W² ≠ 0` this is
`PIRPrimaryOre.isArtinianRing_of_sq_ne_bot`.  For `W² = 0`, `W = B w`, `A = B ⧸ W`:

* `false_of_regular_ann` — no `c` with `c W = 0` is regular modulo `W`.  Take the CS closure `f B`
  of `W` and `g = 1 - f`.  Then `c B ∩ f B = 0`, so left multiplication by `π(g c)` is injective on
  `A`; its range is an essential right ideal of `A` inside `π(g) A`, so `π f = 0`, `f ∈ W`, `f = 0`
  and `W = 0`.
* `mem_of_forall_mul_eq_zero_left` — hence `ℓ(W) ⊆ W` (a nonzero `ℓ(W) / W` would contain a
  regular element of the prime left Goldie ring `A`).
* `eq_zero_of_regular_mul` — for `π c` regular, left multiplication by `c` is injective on `W`:
  the CS closure `f B` of `K = {u ∈ W | c u = 0}` satisfies `c f W = 0` (for `u ∈ f W` the right
  ideal `{π a | c u a = 0}` of `A` is essential, so contains a regular `π d`, and right
  multiplication by `d` is injective), so `c f ∈ ℓ(W) ⊆ W`, `f ∈ W`, `f = 0`.
* `isArtinianRing_of_sq_eq_bot` — so no `z` with `z w = 0` is regular modulo `W`, the rank trick
  gives `ℓ(w) ⊆ W` (`PIRPrimaryOre.mem_of_mul_eq_zero_of_forall_notMem`), and Steps 2–4 of
  `PIRPrimaryOre` (with `k = 1`) make every regular element of `A` a unit.

This replaces Jategaonkar-style matrix-unit arguments by uniform
dimension and the rank trick.

**Factors** (`factor_concl`).  If `W = 0`, `B` is a prime left Goldie ring: right CS gives left
CS and right Goldie (`GoldieCS`), right Goldie with left Bezout gives right Bezout
(`GoldieBezout` on `Bᵐᵒᵖ`), right CS with right nonsingularity makes every right annihilator
`r(a)` a summand, hence right coherent (`coherent_of_isBezout_of_fg_annihilator`); it is left
simple-injective (semiprime with f.g. left socle).  If `W ≠ 0`, `B` is left Artinian, hence
quasi-Frobenius (`PIRPrimaryQF.P_19_of_isCSRing_op`): left self-injective (so left CS and left
simple-injective), and right serial (`PIRSerial.P_77_left_of_dual`) with `B ⧸ J` simple, hence a
right PIR (`PrimarySerialPIR`), so right Bezout and right coherent.
-/

open MulOpposite Ideal

universe u

namespace DartLean.LeftPIRCS

/-! ### CS closures as `f B` -/

section Summand

variable {B : Type u} [Ring B]

/-- **A right CS closure, elementwise.**  For a right ideal `N` (a left ideal of `Bᵐᵒᵖ`) of a right
CS ring there is an idempotent `f` with `N ⊆ f B` and `N` essential in `f B`: every nonzero
`y ∈ f B` has a nonzero multiple `y r ∈ N`. -/
theorem exists_idem_of_cs (hcs : IsCSRing Bᵐᵒᵖ) (N : Ideal Bᵐᵒᵖ) :
    ∃ f : B, IsIdempotentElem f ∧ (∀ x ∈ N, f * unop x = unop x) ∧
      ∀ y : B, f * y = y → y ≠ 0 → ∃ r, op (y * r) ∈ N ∧ y * r ≠ 0 := by
  obtain ⟨D, ⟨D', hc⟩, hle, hess⟩ := hcs N
  obtain ⟨e, heD, hD⟩ := GoldieCS.exists_idem_of_isCompl hc
  have hD' : ∀ x, x ∈ D ↔ unop e * unop x = unop x := fun x => by
    rw [hD x]
    constructor
    · intro h
      simpa using congrArg unop h
    · intro h
      apply unop_injective
      simpa using h
  refine ⟨unop e, ?_, fun x hx => (hD' x).mp (hle hx), fun y hy hy0 => ?_⟩
  · have := congrArg unop ((hD e).mp heD)
    simpa [IsIdempotentElem] using this
  · have hyD : op y ∈ D := (hD' _).mpr (by simpa using hy)
    have hK : Ideal.span {op y} ≤ D := (Ideal.span_le).mpr (by simpa using hyD)
    have hK0 : (Ideal.span {op y} : Ideal Bᵐᵒᵖ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact fun h => hy0 (by simpa using congrArg unop h)
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hK hK0)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz.2
    refine ⟨unop a, by simpa using hz.1, fun h => hz0 ?_⟩
    apply unop_injective
    simpa using h

end Summand

/-! ### The square-zero case -/

section SquareZero

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B] (W : Ideal B) [W.IsTwoSided]

omit [IsPrincipalIdealRing B] [W.IsTwoSided] in
/-- An idempotent in a square-zero ideal is zero. -/
theorem eq_zero_of_idem_mem (hW2 : W ^ 2 = ⊥) {f : B} (hf : IsIdempotentElem f) (hfW : f ∈ W) :
    f = 0 := by
  have := PIRPrimaryOre.mul_eq_zero_of_sq_eq_bot W hW2 hfW hfW
  rwa [hf.eq] at this

variable (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
  (hW2 : W ^ 2 = ⊥) (hW0 : W ≠ ⊥) (hcs : IsCSRing Bᵐᵒᵖ) (h85 : P_85.right B)
include hprime hW2 hW0 hcs h85

/-- **No element killing `W` is regular modulo `W`.** -/
theorem false_of_regular_ann {c : B} (hcW : ∀ p ∈ W, c * p = 0)
    (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W)) : False := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have h85A : P_85.right (B ⧸ W) := PIRPrimaryOre.P_85_right_quotient W hprime hW2 hW0 h85
  set π := Ideal.Quotient.mk W with hπ
  have hcx : ∀ x, c * x ∈ W → x ∈ W := fun x h => by
    have : π c * π x = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hc).1 _ this)
  obtain ⟨f, hfi, hfW, hess⟩ := exists_idem_of_cs hcs (PIROre.opIdeal W)
  have hfp : ∀ p ∈ W, f * p = p := fun p hp => hfW (op p) hp
  have hess' : ∀ y, f * y = y → y ≠ 0 → ∃ r, y * r ∈ W ∧ y * r ≠ 0 := hess
  set g := 1 - f with hg
  have hfg : f * g = 0 := by rw [hg, mul_sub, mul_one, hfi.eq, sub_self]
  have hinj : ∀ x, g * c * x ∈ W → x ∈ W := by
    intro x hx
    have hv0 : g * c * x = 0 := by
      have h1 : f * (g * c * x) = 0 := by rw [← mul_assoc, ← mul_assoc, hfg, zero_mul, zero_mul]
      rwa [hfp _ hx] at h1
    have hy : f * (c * x) = c * x := by
      have e : c * x = f * (c * x) + g * c * x := by rw [hg, mul_assoc, sub_mul, one_mul]; abel
      rw [hv0, add_zero] at e
      exact e.symm
    by_contra hxW
    have hy0 : c * x ≠ 0 := fun h => hxW (hcx x (h ▸ W.zero_mem))
    obtain ⟨r, hr, hr0⟩ := hess' _ hy hy0
    rw [mul_assoc] at hr hr0
    exact hr0 (hcW _ (hcx _ hr))
  set a₀ : B ⧸ W := π (g * c) with ha₀
  let φ := LinearMap.mulRight (B ⧸ W)ᵐᵒᵖ (op a₀)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (unop x)
    have h1 : π (g * c * x₀) = 0 := by
      have := congrArg unop hx
      simp only [φ, LinearMap.mulRight_apply, unop_mul, unop_op, unop_zero] at this
      rw [map_mul, hx₀]
      exact this
    have h2 := hinj x₀ (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    apply unop_injective
    rw [← hx₀, unop_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have hess2 := PIRPrimaryOre.isEssential_range_of_injective h85A hφ
  have hf0 : π f ≠ 0 := by
    intro h
    have hf := eq_zero_of_idem_mem W hW2 hfi (Ideal.Quotient.eq_zero_iff_mem.mp h)
    apply hW0
    rw [eq_bot_iff]
    intro p hp
    rw [← hfp p hp, hf, zero_mul]
    exact Submodule.zero_mem _
  have hK0 : (Ideal.span {op (π f)} : Ideal (B ⧸ W)ᵐᵒᵖ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hf0 (by simpa using congrArg unop h)
  obtain ⟨z, ⟨⟨x, hx⟩, hzK⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess2 _ hK0)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hzK
  apply hz0
  have hx' : a₀ * unop x = π f * unop a := by
    simpa [φ] using congrArg unop hx
  have h1 : π f * (a₀ * unop x) = 0 := by
    rw [ha₀, ← mul_assoc, ← map_mul, ← mul_assoc, hfg, zero_mul, map_zero, zero_mul]
  rw [hx', ← mul_assoc, ← map_mul, hfi.eq] at h1
  apply unop_injective
  simpa using h1

/-- **`ℓ(W) ⊆ W`**: an element killing `W` lies in `W`. -/
theorem mem_of_forall_mul_eq_zero_left {y : B} (hy : ∀ p ∈ W, y * p = 0) : y ∈ W := by
  by_contra hyW
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := PIRPrimaryOre.prime_quotient W hprime
  set π := Ideal.Quotient.mk W with hπ
  let I : Ideal B :=
    { carrier := {x | ∀ p ∈ W, x * p = 0}
      add_mem' := fun {a b} ha hb p hp => by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [add_mul, ha p hp, hb p hp, add_zero]
      zero_mem' := fun p _ => zero_mul p
      smul_mem' := fun r x hx p hp => by
        simp only [Set.mem_ofPred_eq] at hx
        rw [smul_eq_mul, mul_assoc, hx p hp, mul_zero] }
  have hIr : ∀ x ∈ I, ∀ r, x * r ∈ I := fun x hx r p hp => by
    rw [mul_assoc]
    exact hx _ (W.mul_mem_left r hp)
  have hmem : ∀ a, a ∈ I.map π ↔ ∃ x ∈ I, π x = a := fun a =>
    Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective
  have hIr' : ∀ a ∈ I.map π, ∀ r, a * r ∈ I.map π := by
    intro a ha r
    obtain ⟨x, hx, rfl⟩ := (hmem a).mp ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (hmem _).mpr ⟨x * r, hIr x hx r, map_mul _ _ _⟩
  have hI0 : I.map π ≠ ⊥ := by
    intro h
    have : π y ∈ I.map π := (hmem _).mpr ⟨y, hy, rfl⟩
    rw [h, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hyW this
  have hessI := Goldie.isEssential_of_prime hprimeA hIr' hI0
  obtain ⟨c', hc'I, hc'⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime hprimeA) inferInstance hessI
  obtain ⟨c, hcI, rfl⟩ := (hmem _).mp hc'I
  exact false_of_regular_ann W hprime hW2 hW0 hcs h85 hcI hc'

/-- **Left multiplication by an element regular modulo `W` is injective on `W`.** -/
theorem eq_zero_of_regular_mul {c : B} (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W))
    {u : B} (huW : u ∈ W) (hcu : c * u = 0) : u = 0 := by
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := PIRPrimaryOre.prime_quotient W hprime
  have h85A : P_85.right (B ⧸ W) := PIRPrimaryOre.P_85_right_quotient W hprime hW2 hW0 h85
  have hsemiOp : ∀ a : (B ⧸ W)ᵐᵒᵖ, (∀ r, a * r * a = 0) → a = 0 :=
    (P_11.symmetric_iff (B ⧸ W)).mp (Goldie.semiprime_of_prime hprimeA)
  set π := Ideal.Quotient.mk W with hπ
  let K : Ideal Bᵐᵒᵖ :=
    { carrier := {x | unop x ∈ W ∧ c * unop x = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, unop_add] at ha hb ⊢
        exact ⟨W.add_mem ha.1 hb.1, by rw [mul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at hx ⊢
        exact ⟨W.mul_mem_right _ hx.1, by rw [← mul_assoc, hx.2, zero_mul]⟩ }
  obtain ⟨f, hfi, hfK, hess⟩ := exists_idem_of_cs hcs K
  have key : ∀ v ∈ W, c * (f * v) = 0 := by
    intro v hv
    set u' := f * v with hu'
    have hu'W : u' ∈ W := W.mul_mem_left f hv
    set t := c * u' with ht
    have hfu' : f * u' = u' := by rw [hu', ← mul_assoc, hfi.eq]
    let T : Submodule (B ⧸ W)ᵐᵒᵖ (B ⧸ W)ᵐᵒᵖ :=
      { carrier := {x | ∃ a, π a = unop x ∧ t * a = 0}
        add_mem' := by
          rintro x x' ⟨a, ha, hta⟩ ⟨a', ha', hta'⟩
          exact ⟨a + a', by rw [map_add, ha, ha', unop_add], by rw [mul_add, hta, hta', add_zero]⟩
        zero_mem' := ⟨0, by simp, mul_zero t⟩
        smul_mem' := by
          rintro r x ⟨a, ha, hta⟩
          obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (unop r)
          exact ⟨a * r₀, by rw [map_mul, ha, hr₀, smul_eq_mul, unop_mul],
            by rw [← mul_assoc, hta, zero_mul]⟩ }
    have hTess : IsEssential T := by
      intro J hJ hcon
      obtain ⟨j, hjJ, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (unop j)
      by_cases huy : u' * y = 0
      · have hm : j ∈ T ⊓ J := ⟨⟨y, hy, by rw [ht, mul_assoc, huy, mul_zero]⟩, hjJ⟩
        rw [hcon, Submodule.mem_bot] at hm
        exact hj0 hm
      · have hfy : f * (u' * y) = u' * y := by rw [← mul_assoc, hfu']
        obtain ⟨r, ⟨-, hrc⟩, hr0⟩ := hess _ hfy huy
        simp only [unop_op] at hrc
        have hm : op (π r) • j ∈ T ⊓ J := by
          refine ⟨⟨y * r, ?_, ?_⟩, J.smul_mem _ hjJ⟩
          · rw [map_mul, hy, smul_eq_mul, unop_mul, unop_op]
          · rw [ht, mul_assoc, ← mul_assoc u']
            exact hrc
        rw [hcon, Submodule.mem_bot, smul_eq_mul] at hm
        apply hr0
        have h1 : π (y * r) = 0 := by
          have := congrArg unop hm
          rwa [unop_mul, unop_op, unop_zero, ← hy, ← map_mul] at this
        rw [mul_assoc]
        exact PIRPrimaryOre.mul_eq_zero_of_sq_eq_bot W hW2 hu'W
          (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    obtain ⟨δ, ⟨a, ha, hta⟩, hδ⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemiOp
      (PIRPrimaryOre.isLeftNonsingular_op hprimeA) h85A hTess
    have hareg : π a ∈ nonZeroDivisors (B ⧸ W) := ha ▸ PIROre.unop_mem_nonZeroDivisors' hδ
    exact (PIRPrimaryOre.le_span_and_mul_eq_zero W hW2 hareg).2 t hta
  have hcf : c * f ∈ W :=
    mem_of_forall_mul_eq_zero_left W hprime hW2 hW0 hcs h85 fun p hp => by
      rw [mul_assoc]
      exact key p hp
  have hfW : f ∈ W := by
    have h1 : π c * π f = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hcf
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff.mp hc).1 _ h1)
  have hf0 := eq_zero_of_idem_mem W hW2 hfi hfW
  have := hfK (op u) ⟨huW, hcu⟩
  rw [hf0, zero_mul, unop_op] at this
  exact this.symm

/-- **The square-zero case**: a primary left PIR with `W² = 0 ≠ W`, right CS and of finite right
uniform dimension is left Artinian. -/
theorem isArtinianRing_of_sq_eq_bot : IsArtinianRing B := by
  obtain ⟨w, hw⟩ : ∃ w, W = span {w} := (IsPrincipalIdealRing.principal W).principal
  have hk : W ^ (1 + 1) = ⊥ := hW2
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  have hw0 : w ^ 1 ≠ 0 := by
    rw [pow_one]
    rintro rfl
    exact hW0 (by rw [hw, span_singleton_eq_bot])
  have hℓ : ∀ z, z * w = 0 → z ∈ W := fun z hz =>
    PIRPrimaryOre.mem_of_mul_eq_zero_of_forall_notMem W hprime hw hk (fun z hz hreg => by
      have := eq_zero_of_regular_mul W hprime hW2 hW0 hcs h85 hreg hwW hz
      exact hw0 (by rw [pow_one]; exact this)) hz
  obtain ⟨ρ, hρ, hρinj, hρunit⟩ := PIRPrimaryOre.exists_rho W hprime hw hk hw0 le_rfl hℓ
  have hS3 : ∀ y, w ^ (1 - 1) * y * w = 0 → y ∈ W := fun y hy =>
    hℓ y (by simpa using hy)
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := PIRPrimaryOre.prime_quotient W hprime
  have hss : IsSemisimpleRing (B ⧸ W) :=
    Goldie.isSemisimpleRing_of_forall_isUnit (Goldie.semiprime_of_prime hprimeA)
      (PIRPrimaryOre.isLeftNonsingular_of_prime hprimeA) hasFiniteUniformDimension_of_isNoetherian
      fun c hc => PIRPrimaryOre.isUnit_of_mem_nonZeroDivisors W hprime hw hk hw0 le_rfl h85 ρ hρ
        hρinj hρunit hS3 hc
  exact PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W hW2 hss

end SquareZero

/-! ### Primary factors -/

section Factor

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B]

/-- A right CS left Noetherian ring has finite right uniform dimension. -/
theorem P_85_right_of_cs (hcs : IsCSRing Bᵐᵒᵖ) : P_85.right B := by
  have h39 : P_39 B := fun ⟨e, he, hne⟩ =>
    not_isNoetherianRing_of_orthogonalIdempotents he hne inferInstance
  exact CSOrthFinite.P_85_left_of_isCSRing ((P_39.symmetric_iff B).mp h39) hcs

/-- **A primary left PIR that is right CS and not prime is left Artinian.** -/
theorem isArtinianRing_of_primary_of_cs (W : Ideal B) [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (hW0 : W ≠ ⊥)
    (hcs : IsCSRing Bᵐᵒᵖ) : IsArtinianRing B := by
  have h85 := P_85_right_of_cs hcs
  by_cases hW2 : W ^ 2 = ⊥
  · exact isArtinianRing_of_sq_eq_bot W hprime hW2 hW0 hcs h85
  · exact PIRPrimaryOre.isArtinianRing_of_sq_ne_bot W ht hprime h85 hW2

omit [IsPrincipalIdealRing B] in
/-- The conclusions hold in a trivial ring. -/
theorem concl_of_subsingleton [Subsingleton B] :
    P_87.right B ∧ P_67.right B ∧ P_110.left B ∧ P_107.left B := by
  have : IsPrincipalIdealRing Bᵐᵒᵖ := ⟨fun I => ⟨⟨0, by
    ext x
    simp [Subsingleton.elim x 0]⟩⟩⟩
  obtain ⟨h87, h67⟩ := PIRUniform.P_87_P_67_right_of_isPIR_op (T := B)
  refine ⟨h87, h67, fun I hI => absurd (Subsingleton.elim I ⊥) hI, fun T f hs => ?_⟩
  exact absurd (Subsingleton.elim (LinearMap.range f) ⊥) (isSimpleModule_iff_isAtom.mp hs).1

/-- **Prime factors.**  A prime left PIR that is right CS is right coherent, right Bezout, left CS
and left simple-injective. -/
theorem concl_of_prime (hprimeB : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (hcs : IsCSRing Bᵐᵒᵖ) : P_87.right B ∧ P_67.right B ∧ P_110.left B ∧ P_107.left B := by
  have h11 : P_11 B := Goldie.semiprime_of_prime hprimeB
  have h86 : P_86.left B := T_10 (inferInstance : IsNoetherianRing B)
  have h110r : P_110.right B := fun I _ => hcs I
  have h86r : P_86.right B := GoldieCS.P_86_right_of_goldie_of_cs h11 h86 h110r
  have hsemiOp : ∀ a : Bᵐᵒᵖ, (∀ r, a * r * a = 0) → a = 0 := (P_11.symmetric_iff B).mp h11
  have : IsBezout Bᵐᵒᵖᵐᵒᵖ :=
    IsBezout.of_bijective (RingEquiv.opOp B).toRingHom (RingEquiv.opOp B).bijective
  have hbez : IsBezout Bᵐᵒᵖ :=
    GoldieBezout.isBezout_of_isBezout_op hsemiOp h86r.2 h86r.1 inferInstance
  have hns : IsLeftNonsingular Bᵐᵒᵖ := PIRPrimaryOre.isLeftNonsingular_op hprimeB
  refine ⟨?_, hbez, GoldieCS.P_110_left_of_goldie_of_cs h11 h86 h110r,
    (SimpleInjectiveRules.P_107_left_and_right_of_semiprime h11 (IsNoetherian.noetherian _)).1⟩
  -- right coherent: every right annihilator `r(g)` is a summand `f B`
  refine coherent_of_isBezout_of_fg_annihilator (R := Bᵐᵒᵖ) fun g => ?_
  obtain ⟨f, hfi, hfN, hess⟩ := exists_idem_of_cs hcs (leftAnnihilator {g})
  have hmemN : ∀ x : Bᵐᵒᵖ, x ∈ leftAnnihilator {g} ↔ unop g * unop x = 0 := fun x => by
    simp only [leftAnnihilator, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h
      simpa using congrArg unop h
    · intro h
      apply unop_injective
      simpa using h
  have hgf : unop g * f = 0 := by
    have h0 := hns (op (unop g * f)) ?_
    · simpa using congrArg unop h0
    intro K hK hcon
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    by_cases hfx : f * unop x = 0
    · have hm : x ∈ leftAnnihilator {op (unop g * f)} ⊓ K := by
        refine ⟨fun y hy => ?_, hxK⟩
        rw [Set.mem_singleton_iff.mp hy]
        apply unop_injective
        simp [mul_assoc, hfx]
      rw [hcon] at hm
      exact hx0 hm
    · obtain ⟨r, hrN, hr0⟩ := hess (f * unop x) (by rw [← mul_assoc, hfi.eq]) hfx
      have hrN' := (hmemN _).mp hrN
      simp only [unop_op] at hrN'
      have hm : op r • x ∈ leftAnnihilator {op (unop g * f)} ⊓ K := by
        refine ⟨fun y hy => ?_, K.smul_mem _ hxK⟩
        rw [Set.mem_singleton_iff.mp hy]
        apply unop_injective
        simp only [smul_eq_mul, unop_mul, unop_op, unop_zero]
        rw [← hrN']
        simp only [mul_assoc]
      rw [hcon, Submodule.mem_bot] at hm
      apply hr0
      have := congrArg unop hm
      simp only [smul_eq_mul, unop_mul, unop_op, unop_zero] at this
      rw [mul_assoc, this, mul_zero]
  refine ⟨{op f}, ?_⟩
  rw [Finset.coe_singleton]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (hmemN _).mpr (by simpa using hgf)
  · intro x hx
    refine Ideal.mem_span_singleton'.mpr ⟨x, ?_⟩
    apply unop_injective
    simpa using hfN x hx

omit [IsPrincipalIdealRing B] in
/-- The Jacobson radical of a left Artinian primary ring is its nilpotent ideal `W`, and
`B ⧸ J` is simple Artinian. -/
theorem P_28_of_primary [IsArtinianRing B] (W : Ideal B) [W.IsTwoSided] {s : ℕ} (hs : W ^ s = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (hW1 : (1 : B) ∉ W) : P_28 B := by
  set π := Ideal.Quotient.mk W with hπ
  have hprimeA := PIRPrimaryOre.prime_quotient W hprime
  have hJW : Ring.jacobson B ≤ W := by
    obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson B) := IsSemiprimaryRing.isNilpotent
    have hJ' : (Ring.jacobson B).map π = ⊥ := by
      refine Goldie.eq_bot_of_isNilpotent (Goldie.semiprime_of_prime hprimeA) ⟨k, ?_⟩
      refine le_bot_iff.mp ((PIRSimpleInjective.map_pow_le_of_surjective π
        Ideal.Quotient.mk_surjective _ k).trans ?_)
      rw [hk, Submodule.zero_eq_bot, Ideal.map_bot]
    intro x hx
    have : π x ∈ (Ring.jacobson B).map π := Ideal.mem_map_of_mem _ hx
    rw [hJ', Submodule.mem_bot] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hWJ : W ≤ Ring.jacobson B := fun w hw => by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hz : (-(y * w)) ^ s ∈ (⊥ : Ideal B) :=
      hs ▸ pow_mem_pow (neg_mem (W.mul_mem_left y hw)) s
    obtain ⟨w', -, h2⟩ := PIROre.exists_mul_one_sub_mem hz
    refine ⟨w', ?_⟩
    have e : w' * y * w + w' - 1 = w' * (1 - -(y * w)) - 1 := by noncomm_ring
    rw [e]
    exact h2
  have hJ : ∀ x, x ∈ Ring.jacobson B ↔ x ∈ W := fun x => ⟨fun h => hJW h, fun h => hWJ h⟩
  refine ⟨inferInstance, ?_⟩
  have : Nontrivial (B ⧸ Ring.jacobson B) := by
    refine nontrivial_of_ne 1 0 fun h => hW1 ?_
    rw [← map_one (Ideal.Quotient.mk (Ring.jacobson B)), Ideal.Quotient.eq_zero_iff_mem, hJ] at h
    exact h
  have : IsSemisimpleRing (B ⧸ Ring.jacobson B) := IsSemiprimaryRing.isSemisimpleRing
  refine T_214Aux.isSimpleRing_of_prime fun x y hxy => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [Ideal.Quotient.eq_zero_iff_mem, hJ]
  refine hprime x y fun r => ?_
  rw [← hJ, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
  exact hxy _

/-- **Non-prime factors.**  A left Artinian primary left PIR that is right CS is quasi-Frobenius
and a right principal ideal ring, so right coherent, right Bezout, left CS and left
simple-injective. -/
theorem concl_of_artinian [IsArtinianRing B] (W : Ideal B) [W.IsTwoSided] {s : ℕ}
    (hs : W ^ s = ⊥) (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    (hW1 : (1 : B) ∉ W) (hcs : IsCSRing Bᵐᵒᵖ) :
    P_87.right B ∧ P_67.right B ∧ P_110.left B ∧ P_107.left B := by
  have h19 : P_19 B :=
    PIRPrimaryQF.P_19_of_isCSRing_op (PIRPrimaryQF.setup_of_primary W hs hprime) hcs
  obtain ⟨⟨-, h63r⟩, ⟨h91l, h91r⟩⟩ := T_80.mp h19
  have hld := isLeftDualRing_iff.mp h91l
  have hrd := isRightDualRing_iff.mp h91r
  have : IsArtinianRing Bᵐᵒᵖ := h63r
  have : IsArtinianRing Bᵐᵒᵖᵐᵒᵖ := (RingEquiv.opOp B).isArtinianRing
  have : IsPrincipalIdealRing Bᵐᵒᵖᵐᵒᵖ :=
    IsPrincipalIdealRing.of_surjective (RingEquiv.opOp B).toRingHom (RingEquiv.opOp B).surjective
  have h77 : P_77.left Bᵐᵒᵖ :=
    PIRSerial.P_77_left_of_dual (isLeftDualRing_iff.mp ((RingProperty.right_iff_left_op B).mp h91r))
  have h28 : P_28 Bᵐᵒᵖ := (P_28.symmetric_iff B).mp (P_28_of_primary W hs hprime hW1)
  have : IsPrincipalIdealRing Bᵐᵒᵖ := PrimarySerialPIR.isPrincipalIdealRing_of_P_77_left h28 h77
  obtain ⟨h87, h67⟩ := PIRUniform.P_87_P_67_right_of_isPIR_op (T := B)
  exact ⟨h87, h67, fun I _ => isCSRing_of_dual hld hrd I, P_107_left_of_P_80_left h19.2⟩

/-- **A primary left PIR that is right CS** is right coherent, right Bezout, left CS and left
simple-injective. -/
theorem concl_factor (W : Ideal B) [W.IsTwoSided] {s : ℕ} (hs : W ^ s = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (hcs : IsCSRing Bᵐᵒᵖ) :
    P_87.right B ∧ P_67.right B ∧ P_110.left B ∧ P_107.left B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact concl_of_subsingleton
  by_cases hW0 : W = ⊥
  · subst hW0
    exact concl_of_prime (by simpa only [Submodule.mem_bot] using hprime) hcs
  have : IsArtinianRing B := isArtinianRing_of_primary_of_cs W hs hprime hW0 hcs
  have hW1 : (1 : B) ∉ W := fun h => one_ne_zero (by
    have := pow_mem_pow h s
    rwa [one_pow, hs, Submodule.mem_bot] at this)
  exact concl_of_artinian W hs hprime hW1 hcs

end Factor

/-! ### The theorem -/

/-- **Theorem.**  A left principal ideal ring that is right CS is right coherent, right Bezout,
left CS and left simple-injective. -/
theorem concl {R : Type u} [Ring R] [IsPrincipalIdealRing R] (hcs : IsCSRing Rᵐᵒᵖ) :
    P_87.right R ∧ P_67.right R ∧ P_110.left R ∧ P_107.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact concl_of_subsingleton
  obtain ⟨ι, _, T, _, ⟨φ⟩, hfac⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (φ.injective (Subsingleton.elim _ _))
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  have hfactor : ∀ i, P_87.right (R ⧸ T i) ∧ P_67.right (R ⧸ T i) ∧ P_110.left (R ⧸ T i) ∧
      P_107.left (R ⧸ T i) := by
    intro i
    have : IsPrincipalIdealRing (R ⧸ T i) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hcs' : IsCSRing (R ⧸ T i)ᵐᵒᵖ :=
      PIRPrimaryQF.isCSRing_of_pi (DartLean.isCSRing_of_ringEquiv' ψ hcs) i
    obtain ⟨W, hW, ⟨s, hs⟩, hWp⟩ := hfac i
    exact concl_factor W hs hWp hcs'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact P_87.well_defined ψ.symm (MP_5_P_87 (fun i => (R ⧸ T i)ᵐᵒᵖ) fun i => (hfactor i).1)
  · exact P_67.well_defined ψ.symm (MP_5_P_67 (fun i => (R ⧸ T i)ᵐᵒᵖ) fun i => (hfactor i).2.1)
  · exact P_110.well_defined φ.symm (MP_5_P_110 (fun i => R ⧸ T i) fun i => (hfactor i).2.2.1)
  · exact P_107.well_defined φ.symm (MP_5_P_107 (fun i => R ⧸ T i) fun i => (hfactor i).2.2.2)

end DartLean.LeftPIRCS
