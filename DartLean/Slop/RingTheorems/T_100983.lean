module

public import DartLean.Slop.RingTheorems.T_100762
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.Divisibility.PIRSerial


@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100983` — left principal ideal ring ∧ right finitely cogenerated ⟹ right Artinian

**Proof** (own; a search of the held literature found no statement of it).  Write `J = J(R)` and
`S_l = r(J) = Soc(_R R)`.

1. *`R` is left Artinian*: a right finitely cogenerated ring has essential right socle
   (`essSocle_of_finitelyCogenerated`), and `T_100762` (left PIR ∧ essential right socle ⟹ left
   Artinian) applies.  So `J` is nilpotent and `R/J` is semisimple.
2. *`S_l · J = 0`* (`PIRCogArtinian.mul_jacobson_eq_zero`).  Fix a complete set of orthogonal local
   idempotents.  By the block condition of left Artinian left PIRs
   (`PIRSerial.mul_jacobson_eq_zero_of_corner`) it suffices to show `z · eJe = 0` for a local `e`
   and `z ∈ S_l e`.  Here `R e` is uniserial and every left ideal below it has a generator `p`
   with simple top (`PIRSerial.chain_of_le_span`, `PIRSerial.exists_span_eq_topKer`); for
   `p ∈ r(J)` the top of `R p` is `R p` itself.  With `t ∈ eJe`: if `R p ≤ R (p t)` then
   `p = c p t = cᵏ p tᵏ = 0`; if `R (p t) ≤ R p` then `p t = d p`, and either `d p = 0` or
   (`R p` simple) `p ∈ R d p = R (p t)`, back in the first case.
3. *`S_l` is a right Artinian module*: it is killed by `J` on the right, so it is a semisimple
   right module, and finitely cogenerated (a right ideal of the right finitely cogenerated `R`),
   hence finitely generated and of finite length
   (`finite_of_isSemisimpleModule_of_isFinitelyCogenerated`).
4. *Length count*: `J = R j` (left PIR), and the right-linear map `λ : r ↦ j r` has kernel
   `r(j) = r(J) = S_l` and is nilpotent (`j ∈ J`).  A module with a nilpotent endomorphism with
   Artinian kernel is Artinian (`PIRCogArtinian.isArtinian_of_pow_eq_zero`: `ker λᵏ⁺¹` is an
   extension of a submodule of `ker λᵏ` by `ker λ`).  So `R_R` is Artinian.

Both hypotheses are needed as stated: `k[x;σ]/(x²)` with `[k : σ(k)] = ∞` (RING_110) is left
Artinian and a left PIR but not right Artinian (its right socle is not finitely generated), and
`k[x]` is a commutative PIR that is not Artinian (not finitely cogenerated).  Right finite
cogeneration is used exactly as "essential right socle" (step 1) plus "finitely generated right
socle" (step 3), i.e. as `T_212`'s two halves.
-/

variable {R : Type u} [Ring R]

namespace PIRCogArtinian

/-- **A module with a nilpotent endomorphism whose kernel is Artinian is Artinian.** -/
theorem isArtinian_of_pow_eq_zero {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (φ : M →ₗ[A] M) {m : ℕ} (hm : φ ^ m = 0) [IsArtinian A (LinearMap.ker φ)] :
    IsArtinian A M := by
  have key : ∀ k : ℕ, IsArtinian A (LinearMap.ker (φ ^ k)) := by
    intro k
    induction k with
    | zero =>
      have : Subsingleton (LinearMap.ker (φ ^ 0)) := by
        rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
        infer_instance
      infer_instance
    | succ k ih =>
      have hle : LinearMap.ker φ ≤ LinearMap.ker (φ ^ (k + 1)) := fun y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [pow_succ, mul_apply_eq_comp, hy, map_zero]
      have hmaps : ∀ y ∈ LinearMap.ker (φ ^ (k + 1)), φ y ∈ LinearMap.ker (φ ^ k) := fun y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rwa [pow_succ, mul_apply_eq_comp] at hy
      refine isArtinian_of_range_eq_ker (Submodule.inclusion hle) (φ.restrict hmaps) ?_
      ext ⟨y, hy⟩
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨z, hz⟩, hzy⟩
        have : z = y := congrArg Subtype.val hzy
        subst this
        exact Subtype.ext (by simpa using hz)
      · intro h
        refine ⟨⟨y, ?_⟩, rfl⟩
        have := congrArg Subtype.val h
        simpa [LinearMap.restrict_apply] using this
  have := key m
  rw [hm, LinearMap.ker_zero] at this
  exact (Submodule.topEquiv (R := A) (M := M)).isArtinian_iff.mp this

/-- `p = c (p t)` with `t ∈ J` forces `p = 0` (in a ring with nilpotent `J`). -/
theorem eq_zero_of_eq_mul_mul [IsArtinianRing R] {p c t : R} (ht : t ∈ Ring.jacobson R)
    (h : p = c * (p * t)) : p = 0 := by
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have htm : t ^ m = 0 := by
    have := Ideal.pow_mem_pow ht m
    rwa [hm, Submodule.zero_eq_bot, Ideal.mem_bot] at this
  have hk : ∀ k : ℕ, p = c ^ k * p * t ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc p = c ^ k * p * t ^ k := ih
        _ = c ^ k * (c * (p * t)) * t ^ k := by rw [← h]
        _ = c ^ (k + 1) * p * t ^ (k + 1) := by
          rw [pow_succ c, pow_succ' t]; simp only [mul_assoc]
  rw [hk m, htm, mul_zero]

variable [IsArtinianRing R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
theorem length_quotient_jacobson_ne_top : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,
    inferInstance⟩)

/-- **The local case.**  For a local idempotent `e`, `z ∈ R e` with `J z = 0` and `t ∈ J` with
`t e = t`, we have `z t = 0`. -/
theorem mul_eq_zero_of_local {e z t : R} (he : IsLocalIdempotent e) (hze : z * e = z)
    (hz : ∀ j ∈ Ring.jacobson R, j * z = 0) (ht : t ∈ Ring.jacobson R) (hte : t * e = t) :
    z * t = 0 := by
  have hfin := length_quotient_jacobson_ne_top (R := R)
  have hmax := isMaximal_topKernel_of_isLocalIdempotent he
  have hzle : Ideal.span {z} ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem]
    exact hze
  obtain ⟨p, hp, hL⟩ := PIRSerial.exists_span_eq_topKer hfin he.isIdempotentElem hmax hzle
  obtain ⟨a, rfl⟩ : ∃ a, a * p = z :=
    Ideal.mem_span_singleton'.mp (hp ▸ Ideal.mem_span_singleton_self z)
  obtain ⟨b, hb⟩ : ∃ b, b * (a * p) = p :=
    Ideal.mem_span_singleton'.mp (hp ▸ Ideal.mem_span_singleton_self p)
  have hpJ : ∀ j ∈ Ring.jacobson R, j * p = 0 := fun j hj => by
    rw [← hb, ← mul_assoc]; exact hz _ ((Ring.jacobson R).mul_mem_right _ hj)
  have hpe : p * e = p := by
    rw [← TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem]
    exact (hp ▸ hzle) (Ideal.mem_span_singleton_self p)
  suffices hpt : p * t = 0 by rw [mul_assoc, hpt, mul_zero]
  have hkerp : ∀ r, r ∈ PIRSerial.topKer p → r * p = 0 := fun r ⟨j, hj, hrj⟩ => by
    rw [hrj, hpJ j hj]
  have hP : Ideal.span {p} ≤ Ideal.span {e} := hp ▸ hzle
  have hV : Ideal.span {p * t} ≤ Ideal.span {e} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem, mul_assoc, hte]
  have hcase1 : ∀ c, p = c * (p * t) → p * t = 0 := fun c h => by
    rw [eq_zero_of_eq_mul_mul (p := p) ht h, zero_mul]
  rcases hL with htop | hmx
  · have h1 : (1 : R) ∈ PIRSerial.topKer p := htop ▸ Submodule.mem_top
    rw [PIRSerial.eq_zero_of_one_mem_topKer h1, zero_mul]
  rcases PIRSerial.chain_of_le_span hfin he.isIdempotentElem hmax _ _ hP hV with h1 | h2
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h1 (Ideal.mem_span_singleton_self p))
    exact hcase1 c hc.symm
  · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (h2 (Ideal.mem_span_singleton_self (p * t)))
    by_cases hdk : d ∈ PIRSerial.topKer p
    · rw [← hd, hkerp d hdk]
    · have h1 : (1 : R) ∈ PIRSerial.topKer p ⊔ Ideal.span {d} :=
        (Ideal.isMaximal_iff.mp hmx).2 _ d le_sup_left hdk
          (Submodule.mem_sup_right (Ideal.subset_span rfl))
      obtain ⟨l, hl, z', hz', hlz⟩ := Submodule.mem_sup.mp h1
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
      refine hcase1 c ?_
      calc p = (l + c * d) * p := by rw [hlz, one_mul]
        _ = c * (p * t) := by rw [add_mul, hkerp l hl, zero_add, mul_assoc, hd]

/-- **`S_l · J = 0`** in a left Artinian left PIR: if `J x = 0` then `x J = 0`. -/
theorem mul_jacobson_eq_zero {x : R} (hx : ∀ j ∈ Ring.jacobson R, j * x = 0) :
    ∀ y ∈ Ring.jacobson R, x * y = 0 := by
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, c, hc, hcl⟩ := FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
    IsSemiprimaryRing.isSemisimpleRing fun y hy => ⟨m, by
      have := Ideal.pow_mem_pow hy m
      rwa [hm, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
  have hB : PIRSerial.BlockCond R := PIRSerial.blockCond_of_isPrincipalIdealRing
  intro y hy
  have hsum : x * y = ∑ i, x * c i * y := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hc.complete, mul_one]
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hze : x * c i * c i = x * c i := by rw [mul_assoc, (hc.idem i).eq]
  have hzJ : ∀ j ∈ Ring.jacobson R, j * (x * c i) = 0 := fun j hj => by
    rw [← mul_assoc, hx j hj, zero_mul]
  refine PIRSerial.mul_jacobson_eq_zero_of_corner hB hc.complete hcl (hcl i) hze
    (fun j hj => mul_eq_zero_of_local (hcl i) hze hzJ
      ((Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_left _ hj))
      (by rw [mul_assoc, (hc.idem i).eq])) y hy

/-- **The main count**: a left Artinian left PIR that is right finitely cogenerated is right
Artinian. -/
theorem isArtinianRing_op (hfc : P_103.right R) : IsArtinianRing Rᵐᵒᵖ := by
  obtain ⟨m, hm⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  obtain ⟨j, hj⟩ := (IsPrincipalIdealRing.principal (Ring.jacobson R)).principal
  have hjJ : j ∈ Ring.jacobson R := hj ▸ Ideal.mem_span_singleton_self j
  have hjm : j ^ m = 0 := by
    have := Ideal.pow_mem_pow hjJ m
    rwa [hm, Submodule.zero_eq_bot, Ideal.mem_bot] at this
  let φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op j)
  have hφk : ∀ (k : ℕ) (y : Rᵐᵒᵖ), (φ ^ k) y = y * op j ^ k := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ', ← mul_assoc]
      simp [φ, LinearMap.toSpanSingleton_apply]
  have hφm : φ ^ m = 0 := by
    refine LinearMap.ext fun y => ?_
    rw [hφk, ← op_pow, hjm, op_zero, mul_zero, LinearMap.zero_apply]
  set K := LinearMap.ker φ with hK
  -- elements of `K` are (opposites of) elements `x` with `J x = 0`, hence `x J = 0`
  have hKJ : ∀ y ∈ K, ∀ t ∈ Ring.jacobson R, unop y * t = 0 := by
    intro y hy t ht
    have hy' : j * unop y = 0 := by
      have : y * op j = 0 := hy
      simpa using congrArg unop this
    refine mul_jacobson_eq_zero (fun t' ht' => ?_) t ht
    rw [hj] at ht'
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ht'
    rw [mul_assoc, hy', mul_zero]
  have htors : Module.IsTorsionBySet Rᵐᵒᵖ K (Ring.jacobson Rᵐᵒᵖ : Set Rᵐᵒᵖ) := by
    rintro ⟨y, hy⟩ ⟨a, ha⟩
    apply Subtype.ext
    change a * y = 0
    have ha' : unop a ∈ Ring.jacobson R := by
      rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, op_unop]; exact ha
    apply unop_injective
    simpa using hKJ y hy _ ha'
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    (TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mpr
      IsSemiprimaryRing.isSemisimpleRing
  let _ := htors.module
  have : IsSemisimpleModule Rᵐᵒᵖ K := htors.isSemisimpleModule_iff.mp inferInstance
  have hfcK : IsFinitelyCogenerated Rᵐᵒᵖ K :=
    IsFinitelyCogenerated.submodule ((P_103_left_iff_isFinitelyCogenerated Rᵐᵒᵖ).mp hfc) K
  have : Module.Finite Rᵐᵒᵖ K := finite_of_isSemisimpleModule_of_isFinitelyCogenerated hfcK
  have : IsArtinian Rᵐᵒᵖ K := inferInstance
  exact isArtinian_of_pow_eq_zero φ hφm

end PIRCogArtinian

/-- **T_100983** (matching `T_100983/LOG.yaml`, side codes `2:66 ∧ 3:103 ⟹ 3:63`): *a left principal
ideal ring that is right finitely cogenerated is right Artinian.* -/
@[dart_ring_theorem]
theorem T_100983 : P_66.left R ∧ P_103.right R → P_63.right R := by
  rintro ⟨h66, h103⟩
  have h63 : P_63.left R := T_100762 ⟨h66, essSocle_of_finitelyCogenerated (R := Rᵐᵒᵖ) h103⟩
  change IsArtinianRing R at h63
  change IsPrincipalIdealRing R at h66
  exact PIRCogArtinian.isArtinianRing_op h103

/-- **T_100983, mirror** (`3:66 ∧ 2:103 ⟹ 2:63`). -/
theorem T_100983_mirror : P_66.right R ∧ P_103.left R → P_63.left R := fun ⟨h66, h103⟩ => by
  have : IsArtinianRing Rᵐᵒᵖᵐᵒᵖ :=
    T_100983 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h103⟩
  exact (RingEquiv.opOp R).symm.isArtinianRing

end DartLean
