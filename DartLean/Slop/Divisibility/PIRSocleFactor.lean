module

public import DartLean.Slop.Divisibility.PIRGoldieDecomposition
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Injectivity.MininjectiveSemiprimary
public import DartLean.Slop.Distributive.DistributiveNoetherianDuo
public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.Products.PiIdealExtension

@[expose] public section

/-! # The socle factors of a left principal ideal ring

Let `R` be a left principal ideal ring.  By Johnson's decomposition (A. V. Jategaonkar, *Left
Principal Ideal Rings*, LNM 123, Springer 1970, Ch. II Thms 4.1, 4.2; here
`exists_primary_decomposition`, assembled from `PIRJohnson`, `PIRSemiprimeSplit` and the
noncommutative CRT of `PIRGoldieDecomposition`), `R ≅ ∏ R ⧸ T i` is a finite product of
*primary* left PIRs: each factor `B` has a nilpotent two-sided `W` with `B ⧸ W` prime.

* `isArtinianRing_of_primary` — **a primary left PIR with nonzero right socle is left Artinian.**
  With `S = Soc(B_B) = B s₀` and `r(s₀) = B t` (a two-sided ideal), `s₀ t = 0` with `s₀ ≠ 0`, so
  `t` is not left regular, hence nilpotent by Johnson's third theorem
  (`PIRJohnson.johnson_third`).  Then `B t` is a nilpotent ideal and `B ⧸ B t ≅ s₀ B ⊆ S` is
  semisimple on the right, so `B` is semiprimary, hence left Artinian (Hopkins–Levitzki).  This is
  the argument of `T_100762` with essentiality of the socle replaced by Johnson's theorem.
* `P_107_right_of_factors` — **right simple-injectivity of a left PIR is decided on its left
  Artinian primary factors with nonzero right socle**: the other factors have zero right socle
  (vacuously right simple-injective), and `P_107` passes to products (`P_107_left_pi`).
* `P_107_right_of_P_107_left` — a left Artinian left simple-injective ring is QF
  (`MinInjSemiprimary.P_19_of_P_107_left`), hence right simple-injective.
* `P_107_left_of_P_98_right` — a left Artinian left PIR with simple right socle is local, and
  every minimal left ideal `R b` has `b` in the right socle; as the right socle lies in every
  `a R` with `a ≠ 0`, `R` is left simple-injective (`PIRSimpleInjective.P_107_left_of_elemSI`).

Transfer along the decomposition: `P_107_left_of_pi` (left simple-injectivity passes to a factor
of a product) and `P_98_left_of_pi` (a simple socle restricts to a factor with nonzero socle).
-/

namespace DartLean

namespace PIRSocleFactor

universe u

open MulOpposite _root_.Ideal

variable {R : Type u} [Ring R]

/-! ### The right socle as a left ideal -/

/-- The right socle `Soc(R_R)`, a two-sided ideal, viewed as a left ideal of `R`. -/
def rightSocle (R : Type u) [Ring R] : Ideal R where
  carrier := {x | op x ∈ Ring.socle Rᵐᵒᵖ}
  add_mem' := fun {a b} ha hb => by
    simpa [Set.mem_ofPred_eq, op_add] using add_mem ha hb
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    change op (c * x) ∈ Ring.socle Rᵐᵒᵖ
    rw [op_mul]
    exact Ideal.mul_mem_right _ _ hx

theorem mem_rightSocle {x : R} : x ∈ rightSocle R ↔ op x ∈ Ring.socle Rᵐᵒᵖ := Iff.rfl

/-! ### Primary factors with nonzero right socle are left Artinian -/

/-- **A primary left PIR with nonzero right socle is left Artinian** (Jategaonkar, LNM 123,
Ch. II; here via Johnson's third theorem).  `W` is a nilpotent two-sided ideal with `R ⧸ W`
prime. -/
theorem isArtinianRing_of_primary [IsPrincipalIdealRing R] (W : Ideal R) [W.IsTwoSided] {k : ℕ}
    (hk : W ^ k = ⊥) (hprime : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    (h100 : P_100.right R) : IsArtinianRing R := by
  change Ring.socle Rᵐᵒᵖ ≠ ⊥ at h100
  obtain ⟨s₀, hs₀⟩ := (IsPrincipalIdealRing.principal (rightSocle R)).principal
  have hSmem : ∀ x : R, op x ∈ Ring.socle Rᵐᵒᵖ → ∃ a, a * s₀ = x := fun x hx => by
    have : x ∈ rightSocle R := hx
    rw [hs₀] at this
    exact Ideal.mem_span_singleton'.mp this
  have hs₀S : op s₀ ∈ Ring.socle Rᵐᵒᵖ := by
    have : s₀ ∈ rightSocle R := by rw [hs₀]; exact Ideal.mem_span_singleton_self s₀
    exact this
  have hSr : ∀ r : R, ∃ a, a * s₀ = s₀ * r := fun r =>
    hSmem _ (by rw [op_mul]; exact Submodule.smul_mem _ (op r) hs₀S)
  -- `T = r(s₀)`, a left ideal: `T = R t`.
  let T : Ideal R :=
    { carrier := {x | s₀ * x = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_add, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
        obtain ⟨a, ha⟩ := hSr c
        rw [← mul_assoc, ← ha, mul_assoc, hx, mul_zero] }
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal T).principal
  have hTmem : ∀ x : R, s₀ * x = 0 → ∃ a, a * t = x := fun x hx => by
    have : x ∈ T := hx
    rw [ht] at this
    exact Ideal.mem_span_singleton'.mp this
  have ht0 : s₀ * t = 0 := by
    have : t ∈ T := by rw [ht]; exact Ideal.mem_span_singleton_self t
    exact this
  have hnorm1 : ∀ r : R, ∃ c, t * r = c * t := fun r => by
    obtain ⟨c, hc⟩ := hTmem (t * r) (by rw [← mul_assoc, ht0, zero_mul])
    exact ⟨c, hc.symm⟩
  -- `t` is nilpotent: otherwise it is left regular (Johnson), but `s₀ t = 0` with `s₀ ≠ 0`.
  have hs₀ne : s₀ ≠ 0 := by
    rintro rfl
    apply h100
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨a, ha⟩ := hSmem z.unop (by simpa using hz)
    rw [mul_zero] at ha
    rw [Submodule.mem_bot, ← op_unop z, ← ha, op_zero]
  obtain ⟨n, htn⟩ : IsNilpotent t := by
    by_contra hnil
    have : (span {t}).IsTwoSided := PIRJohnson.isTwoSided_span_singleton_of t hnorm1
    obtain ⟨-, hreg⟩ := PIRJohnson.johnson_third W hprime ⟨k, hk⟩ t hnil
    exact hs₀ne (hreg s₀ ht0)
  -- On the opposite side: `N = ker (a ↦ a · op s₀) = op T`.
  let N : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op s₀))
  have hNmem : ∀ a : Rᵐᵒᵖ, a ∈ N ↔ s₀ * a.unop = 0 := fun a => by
    simp only [N, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [← op_unop a, ← op_mul, op_eq_zero_iff, unop_op]
  have : N.IsTwoSided := ⟨fun {a} b ha => by
    rw [hNmem] at ha ⊢
    obtain ⟨c, hc⟩ := hSr b.unop
    rw [unop_mul, ← mul_assoc, ← hc, mul_assoc, ha, mul_zero]⟩
  -- `N ^ j ⊆ {a | unop a ∈ R tʲ}`.
  have hnorm : ∀ (j : ℕ) (r : R), ∃ c, t ^ j * r = c * t ^ j := by
    intro j
    induction j with
    | zero => intro r; exact ⟨r, by simp⟩
    | succ j ih =>
      intro r
      obtain ⟨c₁, hc₁⟩ := hnorm1 r
      obtain ⟨c₂, hc₂⟩ := ih c₁
      exact ⟨c₂, by rw [pow_succ, mul_assoc, hc₁, ← mul_assoc, hc₂, mul_assoc]⟩
  let P : ℕ → Submodule Rᵐᵒᵖ Rᵐᵒᵖ := fun j =>
    { carrier := {a | ∃ c, a.unop = c * t ^ j}
      add_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [unop_add, hc, hd, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun b a ⟨c, hc⟩ => by
        obtain ⟨c', hc'⟩ := hnorm j b.unop
        exact ⟨c * c', by rw [smul_eq_mul, unop_mul, hc, mul_assoc, hc', mul_assoc]⟩ }
  have hNpow : ∀ j, N ^ j ≤ P j := by
    intro j
    induction j with
    | zero => intro a _; exact ⟨a.unop, by simp⟩
    | succ j ih =>
      rw [Submodule.pow_succ]
      refine Submodule.mul_le.mpr fun m hm n' hn' => ?_
      obtain ⟨c, hc⟩ := ih hm
      obtain ⟨d, hd⟩ := hTmem _ ((hNmem n').mp hn')
      obtain ⟨c', hc'⟩ := hnorm1 c
      exact ⟨d * c', by
        rw [unop_mul, hc, ← hd, mul_assoc, ← mul_assoc t, hc', pow_succ', mul_assoc,
          mul_assoc]⟩
  have hNnil : N ^ n = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    obtain ⟨c, hc⟩ := hNpow n ha
    rw [htn, mul_zero] at hc
    rw [Submodule.mem_bot, ← op_unop a, hc, op_zero]
  -- `Rᵐᵒᵖ ⧸ N ≅ s₀ R ⊆ Soc(R_R)` is semisimple.
  have hss : IsSemisimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ N) := by
    let φ := LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op s₀)
    have hle : LinearMap.range φ ≤ Ring.socle Rᵐᵒᵖ := by
      rintro _ ⟨a, rfl⟩
      exact Submodule.smul_mem _ a hs₀S
    have : IsSemisimpleModule Rᵐᵒᵖ (LinearMap.range φ) :=
      IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact IsSemisimpleModule.congr φ.quotKerEquivRange
  have hssR : IsSemisimpleRing (Rᵐᵒᵖ ⧸ N) := by
    rw [IsSemisimpleRing, isSemisimpleModule_iff,
      ← (Lenagan.quotientSubmoduleOrderIso N).complementedLattice_iff, ← isSemisimpleModule_iff]
    exact hss
  have : IsSemiprimaryRing Rᵐᵒᵖ := FPFNoeth.isSemiprimaryRing_of hNnil hssR
  have : IsSemiprimaryRing R := (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := R)).mp this
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance

/-! ### Johnson's decomposition into primary factors -/

/-- **Johnson's decomposition** (Jategaonkar, LNM 123, Ch. II Thms 4.1, 4.2): a nontrivial left
principal ideal ring is a finite product of primary left PIRs `R ⧸ T i`, i.e. each has a nilpotent
two-sided ideal `W` with prime quotient. -/
theorem exists_primary_decomposition [Nontrivial R] [IsPrincipalIdealRing R] :
    ∃ (ι : Type u) (_ : Finite ι) (T : ι → Ideal R) (_ : ∀ i, (T i).IsTwoSided),
      Nonempty (R ≃+* ∀ i, R ⧸ T i) ∧
      ∀ i, ∃ W : Ideal (R ⧸ T i), W.IsTwoSided ∧ (∃ s, W ^ s = ⊥) ∧
        ∀ x y : R ⧸ T i, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W := by
  obtain ⟨N, hN2, ⟨k, hk⟩, -, hsemi⟩ := PIRJohnson.exists_largest_nilpotent (R := R)
  have hNtop : N ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ N ^ k := by
      rw [h, Ideal.top_pow]
      exact Submodule.mem_top
    rw [hk, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨m, P, hP2, hNP, -, hPprime, hcom, hinf⟩ :=
    PIRSemiprimeSplit.exists_prime_split N hNtop hsemi
  have := hP2
  obtain ⟨s, hs⟩ :=
    NCAdicCompletion.PrincipalReduction.exists_iInf_pow_eq_bot N hk P hNP hcom hinf.le
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply (top_ne_bot : (⊤ : Ideal R) ≠ ⊥)
    rw [← hs]
    simp only [Submodule.pow_zero, Ideal.one_eq_top, iInf_top]
  have hs' : (⨅ i : ULift.{u} (Fin m), P i.down ^ s) = ⊥ := by
    rw [← hs]
    exact (Equiv.ulift.iInf_comp (g := fun i => P i ^ s))
  refine ⟨ULift.{u} (Fin m), inferInstance, fun i => P i.down ^ s, fun i => inferInstance,
    ⟨PIRGoldieDecomposition.ringEquivPiOfPairwiseSup _
      (fun i j hij => pow_sup_pow_eq_top (hcom _ _ fun h => hij (ULift.ext h))) hs'⟩,
    fun i => ?_⟩
  obtain ⟨j⟩ := i
  set T : Ideal R := P j ^ s with hTdef
  have hTP : T ≤ P j := Ideal.pow_le_self hs0
  set π := Ideal.Quotient.mk T
  set W : Ideal (R ⧸ T) := (P j).map π
  have hmemW : ∀ z : R, π z ∈ W ↔ z ∈ P j := by
    intro z
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
    obtain ⟨p, hp, hpz⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h
    have hpz' : p - z ∈ T := Ideal.Quotient.eq.mp hpz
    have := sub_mem hp (hTP hpz')
    rwa [sub_sub_cancel] at this
  have hWs : W ^ s = ⊥ := by
    refine le_bot_iff.mp ((PIRSimpleInjective.map_pow_le_of_surjective π
      Ideal.Quotient.mk_surjective (P j) s).trans ?_)
    rw [Ideal.map_quotient_self]
  refine ⟨W, inferInstance, ⟨s, hWs⟩, fun x y h => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [hmemW, hmemW]
  exact hPprime j x y fun r => (hmemW _).mp (by simpa only [map_mul] using h (π r))

/-! ### Simple-injectivity and products -/

/-- An arbitrary product of left simple-injective rings is left simple-injective (`MP_6_P_107`,
with no universe constraint on the index type). -/
theorem P_107_left_pi {ι : Type u} (B : ι → Type u) [∀ i, Ring (B i)]
    (hB : ∀ i, P_107.left (B i)) : P_107.left (∀ i, B i) := by
  intro T f hsimple
  refine PiExt.extends_of_descend B f fun i => ?_
  rcases eq_or_ne (PiIdeal.proj (LinearMap.range f) i) ⊥ with hb | hb
  · refine ⟨0, fun x hx => ?_⟩
    have hmem : PiExt.descend B f i ⟨x, hx⟩ ∈ LinearMap.range (PiExt.descend B f i) :=
      ⟨⟨x, hx⟩, rfl⟩
    rw [PiExt.range_descend, hb, Ideal.mem_bot] at hmem
    simp [hmem]
  · have hatom : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hsimple
    obtain ⟨i₀, a, ha, heq⟩ := PiSocle.exists_eq_singleI_of_isAtom hatom
    have hi : i = i₀ := by
      by_contra hne
      exact hb (by rw [heq]; exact PiExt.proj_singleI_of_ne B hne a)
    subst hi
    refine hB i _ _ (isSimpleModule_iff_isAtom.mpr ?_)
    rw [PiExt.range_descend, heq, PiSocle.proj_singleI]
    exact ha

/-- **Left simple-injectivity passes to a factor of a product.** -/
theorem P_107_left_of_pi {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]
    (h : P_107.left (∀ j, B j)) (i : ι) : P_107.left (B i) := by
  classical
  rw [P_107_left_iff] at h ⊢
  intro K f hsimple
  let K' : Ideal (∀ j, B j) := Ideal.comap (Pi.evalRingHom B i) K
  let f' : K' →ₗ[∀ j, B j] ∀ j, B j :=
    { toFun := fun x => Pi.single i (f ⟨x.val i, x.property⟩)
      map_add' := fun x y => by
        rw [← Pi.single_add]
        congr 1
        rw [← map_add]
        rfl
      map_smul' := fun r x => by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.single_eq_same, RingHom.id_apply, smul_eq_mul, Pi.mul_apply]
          rw [← smul_eq_mul, ← map_smul]
          rfl
        · simp [Pi.single_eq_of_ne hj] }
  have hrange : LinearMap.range f' = PiSocle.singleI i (LinearMap.range f) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨by simp [f'], fun j hj => by simp [f', Pi.single_eq_of_ne hj]⟩
    · rintro ⟨⟨z, hz⟩, hx⟩
      refine ⟨⟨Pi.single i z.val, by
        change (Pi.single i (z : B i) : ∀ j, B j) i ∈ K
        rw [Pi.single_eq_same]; exact z.property⟩, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [f', LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
        rw [← hz]
      · simp [f', Pi.single_eq_of_ne hj, hx j hj]
  obtain ⟨c, hc⟩ := h K' f' (isSimpleModule_iff_isAtom.mpr
    (hrange ▸ PiSocle.isAtom_singleI (isSimpleModule_iff_isAtom.mp hsimple)))
  refine ⟨c i, fun x hx => ?_⟩
  have hmem : (Pi.single i x : ∀ j, B j) ∈ K' := by simpa [K'] using hx
  have := congrFun (hc _ hmem) i
  simp only [f', LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, Pi.mul_apply] at this
  rw [← this]

/-- **A simple socle restricts to a factor with nonzero socle.** -/
theorem P_98_left_of_pi {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]
    (h : P_98.left (∀ j, B j)) (i : ι) (hi : Ring.socle (B i) ≠ ⊥) : P_98.left (B i) := by
  change IsSimpleModule _ _ at h ⊢
  rw [isSimpleModule_iff_isAtom] at h ⊢
  have hle : PiSocle.singleI i (Ring.socle (B i)) ≤ Ring.socle (∀ j, B j) :=
    PiSocle.singleI_socle_le i
  have heq : PiSocle.singleI i (Ring.socle (B i)) = Ring.socle (∀ j, B j) :=
    (h.le_iff.mp hle).resolve_left (PiSocle.singleI_ne_bot hi)
  refine ⟨hi, fun a ha => ?_⟩
  have hle' : PiSocle.singleI i a ≤ Ring.socle (∀ j, B j) :=
    heq ▸ PiSocle.singleI_mono i ha.le
  rcases h.le_iff.mp hle' with h0 | h1
  · rw [← PiSocle.proj_singleI (R := B) i a, h0]
    simp [PiIdeal.proj]
  · exfalso
    apply ha.ne
    rw [← PiSocle.proj_singleI (R := B) i a, ← PiSocle.proj_singleI (R := B) i (Ring.socle (B i)),
      h1, heq]

/-! ### The reduction to socle factors -/

/-- **Right simple-injectivity of a left PIR is decided on its socle factors.**  If every left
Artinian primary factor `R ⧸ T i` of a Johnson decomposition `φ : R ≃+* ∏ R ⧸ T i` that has
nonzero right socle is right simple-injective, then so is `R`. -/
theorem P_107_right_of_factors [IsPrincipalIdealRing R]
    (H : ∀ (ι : Type u) [Finite ι] (T : ι → Ideal R) [∀ i, (T i).IsTwoSided]
      (_ : R ≃+* ∀ i, R ⧸ T i) (i : ι) (W : Ideal (R ⧸ T i)) [W.IsTwoSided] (s : ℕ), W ^ s = ⊥ →
      (∀ x y : R ⧸ T i, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) →
      IsArtinianRing (R ⧸ T i) → P_100.right (R ⧸ T i) → P_107.right (R ⧸ T i)) :
    P_107.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · apply P_107_left_of_socle_eq_bot (R := Rᵐᵒᵖ)
    have : Subsingleton Rᵐᵒᵖ := MulOpposite.op_injective.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨ι, hι, T, hT2, ⟨φ⟩, hprim⟩ := exists_primary_decomposition (R := R)
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  refine P_107.well_defined ψ.symm (P_107_left_pi _ fun i => ?_)
  obtain ⟨W, hW2, ⟨s, hs⟩, hWp⟩ := hprim i
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  by_cases h100 : P_100.right (R ⧸ T i)
  · exact H ι T φ i W s hs hWp (isArtinianRing_of_primary W hs hWp h100) h100
  · exact P_107_left_of_socle_eq_bot (R := (R ⧸ T i)ᵐᵒᵖ) (not_not.mp h100)

/-! ### Left Artinian factors -/

/-- **A left Artinian left simple-injective ring is QF**, hence right simple-injective. -/
theorem P_107_right_of_P_107_left [IsArtinianRing R] (h : P_107.left R) : P_107.right R := by
  have : IsNoetherianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr inferInstance
  have h89 : P_89.left R := DistributiveNoetherianDuo.P_89_left_of_noetherian inferInstance
  have h101 : P_101.left R := NY422.isEssential_socle
  have h19 : P_19 R := MinInjSemiprimary.P_19_of_P_107_left h h89 h101
  exact P_107_left_of_P_80_left (R := Rᵐᵒᵖ) (P_19.symmetric h19).2

/-- In a left Artinian ring with simple right socle, the right socle lies in `a R` for every
`a ≠ 0`. -/
theorem exists_eq_mul_of_mem_rightSocle [IsArtinianRing R] (h98 : P_98.right R) {a : R}
    (ha : a ≠ 0) {s : R} (hs : op s ∈ Ring.socle Rᵐᵒᵖ) : ∃ c, s = a * c := by
  change IsSimpleModule _ _ at h98
  rw [isSimpleModule_iff_isAtom] at h98
  have : IsSemiprimaryRing Rᵐᵒᵖ := (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := R)).mpr
    inferInstance
  have hess : IsEssential (Ring.socle Rᵐᵒᵖ) := NY422.isEssential_socle
  have hK : Ideal.span {op a} ≠ (⊥ : Ideal Rᵐᵒᵖ) := by
    exact fun h => ha (by simpa using Ideal.span_singleton_eq_bot.mp h)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hK)
  obtain ⟨hzS, hzK⟩ := Submodule.mem_inf.mp hz
  have hspan : Ideal.span {z} = Ring.socle Rᵐᵒᵖ :=
    (h98.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hzS)).resolve_left
      (fun h => hz0 (Ideal.span_singleton_eq_bot.mp h))
  have hle : Ring.socle Rᵐᵒᵖ ≤ Ideal.span {op a} := by
    rw [← hspan, Ideal.span_singleton_le_iff_mem]; exact hzK
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hle hs)
  refine ⟨c.unop, ?_⟩
  apply op_injective
  rw [← hc, op_mul, op_unop]

/-- A left Artinian ring with simple right socle has only the trivial idempotents. -/
theorem eq_zero_or_eq_one_of_P_98_right [IsArtinianRing R] (h98 : P_98.right R) {e : R}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨he0, he1⟩ := hne
  have hsoc : Ring.socle Rᵐᵒᵖ ≠ ⊥ := (isSimpleModule_iff_isAtom.mp h98).1
  obtain ⟨z, hzS, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc
  have hzS' : op z.unop ∈ Ring.socle Rᵐᵒᵖ := by simpa using hzS
  obtain ⟨c₁, hc₁⟩ := exists_eq_mul_of_mem_rightSocle h98 he0 hzS'
  obtain ⟨c₂, hc₂⟩ := exists_eq_mul_of_mem_rightSocle h98 (sub_ne_zero.mpr he1.symm) hzS'
  have h1 : e * z.unop = z.unop := by rw [hc₁, ← mul_assoc, he.eq]
  have h2 : e * z.unop = 0 := by
    rw [hc₂, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
  apply hz0
  rw [← op_unop z, ← h1, h2, op_zero]

/-- **Fitting**: in a left Artinian ring with only trivial idempotents every element is a unit or
nilpotent, and the ring is local. -/
theorem isUnit_or_isNilpotent_of_idempotents [IsArtinianRing R] [Nontrivial R]
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (x : R) :
    (∃ y, y * x = 1) ∨ IsNilpotent x := by
  have : IsNoetherianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr inferInstance
  have hind : TauCeti.IsIndecomposableModule R R := by
    refine TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl.mpr
      ⟨inferInstance, fun N P hNP => ?_⟩
    obtain ⟨n, hn, p, hp, hnp⟩ := Submodule.mem_sup.mp (hNP.sup_eq_top ▸ Submodule.mem_top :
      (1 : R) ∈ N ⊔ P)
    have hdisj : ∀ z, z ∈ N → z ∈ P → z = 0 := fun z h1 h2 => by
      have : z ∈ N ⊓ P := ⟨h1, h2⟩
      rwa [hNP.inf_eq_bot, Submodule.mem_bot] at this
    -- `x = x n + x p` splits along `N ⊕ P`.
    have hsplitN : ∀ z ∈ N, z * n = z := fun z hz => by
      have hzp : z * p ∈ P := Ideal.mul_mem_left P z hp
      have e : z * p = z - z * n := by
        rw [eq_sub_iff_add_eq, add_comm, ← mul_add, hnp, mul_one]
      have h0 : z * p = 0 := hdisj _ (e ▸ sub_mem hz (Ideal.mul_mem_left N z hn)) hzp
      rw [h0, eq_comm, sub_eq_zero] at e
      exact e.symm
    have hsplitP : ∀ z ∈ P, z * n = 0 := fun z hz => by
      have hzn : z * n ∈ N := Ideal.mul_mem_left N z hn
      have e : z * n = z - z * p := by rw [eq_sub_iff_add_eq, ← mul_add, hnp, mul_one]
      exact hdisj _ hzn (e ▸ sub_mem hz (Ideal.mul_mem_left P z hp))
    have hn2 : IsIdempotentElem n := hsplitN n hn
    rcases hid n hn2 with h0 | h1
    · left
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot, ← hsplitN z hz, h0, mul_zero]
    · right
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot, ← mul_one z, ← h1, hsplitP z hz]
  rcases hind.isNilpotent_or_bijective (LinearMap.toSpanSingleton R R x) with ⟨k, hk⟩ | hbij
  · right
    refine ⟨k, ?_⟩
    have key : ∀ j : ℕ, (LinearMap.toSpanSingleton R R x ^ j) 1 = x ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.toSpanSingleton_apply, smul_eq_mul,
          pow_succ]
    rw [← key, hk, LinearMap.zero_apply]
  · left
    obtain ⟨y, hy⟩ := hbij.2 1
    exact ⟨y, by simpa using hy⟩

/-- A left Artinian ring with only trivial idempotents is local. -/
theorem isLocalRing_of_idempotents [IsArtinianRing R] [Nontrivial R]
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing R := by
  have hpow : ∀ {y a : R} (n : ℕ), y * a = 1 → y ^ n * a ^ n = 1 := by
    intro y a n h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc y, h, one_mul, ih]
  have hunit : ∀ a : R, ¬ IsNilpotent a → IsUnit a := by
    intro a ha
    obtain ⟨y, hy⟩ := (isUnit_or_isNilpotent_of_idempotents hid a).resolve_right ha
    have hyn : ¬ IsNilpotent y := by
      rintro ⟨n, hn⟩
      have := hpow n hy
      rw [hn, zero_mul] at this
      exact zero_ne_one this
    obtain ⟨z, hz⟩ := (isUnit_or_isNilpotent_of_idempotents hid y).resolve_right hyn
    have hza : z = a := by
      calc z = z * (y * a) := by rw [hy, mul_one]
        _ = a := by rw [← mul_assoc, hz, one_mul]
    subst hza
    exact ⟨⟨z, y, hz, hy⟩, rfl⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsNilpotent a
  · exact Or.inr ha.isUnit_one_sub
  · exact Or.inl (hunit a ha)

/-- **A left Artinian left PIR with simple right socle is left simple-injective.**  It is local
(`isLocalRing_of_idempotents`); a minimal left ideal `R b` satisfies `b J = 0` (via the principal
two-sided ideal `r(J) = R w` and nilpotency of `J`), so `b R` is the simple right socle, which lies
in every `a R` with `a ≠ 0`. -/
theorem P_107_left_of_P_98_right [IsArtinianRing R] [IsPrincipalIdealRing R]
    (h98 : P_98.right R) : P_107.left R := by
  have hsoc : Ring.socle Rᵐᵒᵖ ≠ ⊥ := (isSimpleModule_iff_isAtom.mp h98).1
  have : Nontrivial R := by
    obtain ⟨z, -, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc
    exact ⟨⟨z.unop, 0, fun h => hz0 (by rw [← op_unop z, h, op_zero])⟩⟩
  have : IsLocalRing R := isLocalRing_of_idempotents fun e he =>
    eq_zero_or_eq_one_of_P_98_right h98 he
  have hnil : ∀ j : R, ¬ IsUnit j → IsNilpotent j := fun j hj =>
    ((isUnit_or_isNilpotent_of_idempotents (fun e he => eq_zero_or_eq_one_of_P_98_right h98 he)
      j).resolve_left fun ⟨y, hy⟩ => hj (IsLocalRing.isUnit_of_mul_eq_one_left hy))
  have hnu_mul : ∀ j c : R, ¬ IsUnit j → ¬ IsUnit (j * c) := fun j c hj h =>
    hj (IsLocalRing.isUnit_left_of_isUnit_mul h)
  have hmul_nu : ∀ j c : R, ¬ IsUnit j → ¬ IsUnit (c * j) := fun j c hj h =>
    hj (IsLocalRing.isUnit_right_of_isUnit_mul h)
  have hone_sub : ∀ j : R, ¬ IsUnit j → IsUnit (1 - j) := fun j hj =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self j).resolve_left hj
  -- `Z = r(J)`, the elements killed on the left by every non-unit: a two-sided ideal `R w`.
  let Z : Ideal R :=
    { carrier := {x | ∀ j : R, ¬ IsUnit j → j * x = 0}
      add_mem' := fun {a b} ha hb j hj => by
        simp only [Set.mem_ofPred_eq] at ha hb; rw [mul_add, ha j hj, hb j hj, add_zero]
      zero_mem' := fun j _ => mul_zero j
      smul_mem' := fun c x hx j hj => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
        rw [← mul_assoc]; exact hx _ (hnu_mul j c hj) }
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal Z).principal
  have hwZ : ∀ j : R, ¬ IsUnit j → j * w = 0 := by
    have : w ∈ Z := by rw [hw]; exact Ideal.mem_span_singleton_self w
    exact this
  have hZw : ∀ x : R, (∀ j : R, ¬ IsUnit j → j * x = 0) → ∃ c, c * w = x := fun x hx => by
    have : x ∈ Z := hx
    rw [hw] at this
    exact Ideal.mem_span_singleton'.mp this
  apply PIRSimpleInjective.P_107_left_of_elemSI
  intro a b hb hab
  have hb0 : b ≠ 0 := fun h => hb.1 (by rw [h, Ideal.span_singleton_eq_bot])
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hb0 (by simpa using hab 1 (mul_zero 1))
  -- `J b = 0`.
  have hJb : ∀ j : R, ¬ IsUnit j → j * b = 0 := by
    intro j hj
    by_contra hjb
    have hspan : Ideal.span {j * b} = Ideal.span {b} :=
      SimpleInjectiveRules.eq_span_of_isAtom hb
        (Ideal.mul_mem_left _ j (Ideal.mem_span_singleton_self b)) hjb |>.symm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Ideal.mem_span_singleton_self b)
    have : (1 - c * j) * b = 0 := by rw [sub_mul, one_mul, mul_assoc, hc, sub_self]
    exact hb0 (((hone_sub _ (hmul_nu j c hj)).mul_right_eq_zero).mp this)
  -- `b = c w` with `c` a unit, and `b R ⊆ R b`.
  obtain ⟨c, hc⟩ := hZw b hJb
  have hcu : IsUnit c := by
    by_contra hcn
    exact hb0 (by rw [← hc, hwZ c hcn])
  have hbr : ∀ r : R, ∃ d, b * r = d * b := by
    intro r
    obtain ⟨c', hc'⟩ := hZw (w * r) fun j hj => by rw [← mul_assoc, hwZ j hj, zero_mul]
    obtain ⟨u, rfl⟩ := hcu
    refine ⟨u * c' * ↑u⁻¹, ?_⟩
    rw [← hc, mul_assoc, ← hc', mul_assoc, mul_assoc, Units.inv_mul_cancel_left]
  -- `b J = 0`.
  have hbJ : ∀ j : R, ¬ IsUnit j → b * j = 0 := by
    intro j hj
    obtain ⟨d, hd⟩ := hbr j
    by_cases hdu : IsUnit d
    · exfalso
      obtain ⟨n, hn⟩ := hnil j hj
      have key : ∀ k : ℕ, b * j ^ k = d ^ k * b := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ← mul_assoc, hd, mul_assoc, ih, ← mul_assoc, ← pow_succ']
      have := key n
      rw [hn, mul_zero] at this
      exact hb0 ((hdu.pow n).mul_right_eq_zero.mp this.symm)
    · rw [hd, hJb d hdu]
  -- so `b R` is a minimal right ideal, i.e. `b` lies in the right socle.
  have hbS : op b ∈ Ring.socle Rᵐᵒᵖ := by
    have hatom : IsAtom (Ideal.span {op b} : Ideal Rᵐᵒᵖ) := by
      refine ⟨fun h => hb0 (by simpa using Ideal.span_singleton_eq_bot.mp h),
        fun K hK => ?_⟩
      by_contra hK0
      obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hK.le hyK)
      have hbr0 : b * r.unop ≠ 0 := fun h => hy0 (by rw [← hr, ← op_unop r, ← op_mul, h, op_zero])
      have hru : IsUnit r.unop := by
        by_contra hrn
        exact hbr0 (hbJ _ hrn)
      obtain ⟨u, hu⟩ := hru
      have hbK : op b ∈ K := by
        have : op b = op (↑u⁻¹ : R) * y := by
          rw [← hr, ← op_unop r, ← op_mul, ← op_mul, ← hu, Units.mul_inv_cancel_right]
        rw [this]
        exact K.mul_mem_left _ hyK
      exact hK.not_ge ((Ideal.span_singleton_le_iff_mem K).mpr hbK)
    exact TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom) (Ideal.mem_span_singleton_self _)
  exact exists_eq_mul_of_mem_rightSocle h98 ha0 hbS

end PIRSocleFactor

end DartLean
