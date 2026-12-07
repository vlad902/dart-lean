module

public import DartLean.Slop.Injectivity.SimpleInjectiveGoldieQF
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

universe u

namespace DartLean

/-! # Semiperfect mininjective rings with essential socle

Groundwork for the results of W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius
Rings*, Cambridge Tracts in Math. 158 (2003), Theorem 6.16 and Theorem 3.12, all left-handed
(the mirror of the book).

* `exists_isIdempotentElem_mem` — in a semiperfect ring every left ideal `I` contains an idempotent
  `f` with `x ≡ xf (mod J)` on `I` ("every one-sided ideal lies over a summand").
* `P_110_left_of_P_25` — **N-Y Lemma 4.2(1) with Theorem 6.16(3) (mirrored)**: semiperfect, left
  dual and `l(J)` essential ⟹ left CS.
* `exists_isAtom_rightAnn_eq` — in a semiperfect, left mininjective ring with essential left socle,
  every maximal right ideal is `r(k)` for a minimal left ideal `Rk`.
* `P_81_left_of_P_24_of_rightAnn` — the counting argument behind `P_81_left_of_P_25`, needing only
  `P_24` and the conclusion of `exists_isAtom_rightAnn_eq` (shared with `DualKaschSocle`).
* `P_81_left_of_P_25` — **N-Y Theorem 3.12(1) (mirrored), left Kasch half**: semiperfect, left
  mininjective, essential left socle ⟹ left Kasch.  N-Y count isomorphism classes along a basic
  set of local idempotents; here the count is again on annihilators (maximal two-sided ideals).
* `P_103_left_of_le_iSup` — essential socle contained in a finite sum of minimal left ideals ⟹
  finitely cogenerated.
-/

namespace MinInjKasch

open MulOpposite SimpleInjectiveQF

variable {R : Type u} [Ring R]

/-- **In a semiperfect ring every left ideal lies over a summand**: it contains an idempotent `f`
with `x ≡ xf (mod J)` for all its elements.  Take `f₀ ∈ I` from `exists_idem_mod_jacobson`, lift it
to an idempotent `e`, and conjugate by the unit `u = 1 - e + e f₀ ≡ 1`: `f = u⁻¹ e u = u⁻¹ e f₀ ∈ I`.
-/
theorem exists_isIdempotentElem_mem (h25 : P_25 R) (I : Ideal R) :
    ∃ f ∈ I, IsIdempotentElem f ∧ ∀ x ∈ I, x - x * f ∈ Ring.jacobson R := by
  set J := Ring.jacobson R
  obtain ⟨f₀, hf₀I, hff, hfix⟩ := exists_idem_mod_jacobson h25.1 I
  obtain ⟨e, he, hef⟩ := P25.liftRad_iff.1 h25.2 f₀ hff
  set u : R := 1 - e + e * f₀ with hu
  have hu1 : u - 1 ∈ J := by
    have : u - 1 = -(e * (e - f₀)) := by rw [hu, mul_sub, he]; noncomm_ring
    rw [this]; exact J.neg_mem (J.mul_mem_left e hef)
  have hunit : IsUnit u := by
    have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hu1) 1
    simpa using this
  obtain ⟨v, hv⟩ := hunit
  have heu : e * u = e * f₀ := by
    rw [hu, mul_add, mul_sub, mul_one, he, ← mul_assoc, he, sub_self, zero_add]
  have hvu : (↑v⁻¹ : R) * u = 1 := by rw [← hv]; simp
  have huv : u * (↑v⁻¹ : R) = 1 := by rw [← hv]; simp
  refine ⟨↑v⁻¹ * e * u, ?_, ?_, fun x hx => ?_⟩
  · rw [mul_assoc, heu, ← mul_assoc]; exact I.mul_mem_left _ hf₀I
  · calc ↑v⁻¹ * e * u * (↑v⁻¹ * e * u) = ↑v⁻¹ * e * (u * ↑v⁻¹) * e * u := by noncomm_ring
      _ = ↑v⁻¹ * e * u := by rw [huv, mul_one, mul_assoc (↑v⁻¹ : R) e e, he]
  · -- `v⁻¹ - 1 ∈ J`
    have hv1 : (↑v⁻¹ : R) - 1 ∈ J := by
      have : (↑v⁻¹ : R) - 1 = -(↑v⁻¹ * (u - 1)) := by
        rw [mul_sub, hvu]; noncomm_ring
      rw [this]; exact J.neg_mem (J.mul_mem_left _ hu1)
    have e1 : x - x * (↑v⁻¹ * e * u) = (x - x * f₀) + x * (f₀ - e)
        - x * (↑v⁻¹ * e * (u - 1)) - x * (((↑v⁻¹ : R) - 1) * e) := by noncomm_ring
    rw [e1]
    refine J.sub_mem (J.sub_mem (J.add_mem (hfix x hx) (J.mul_mem_left x ?_))
      (J.mul_mem_left x (J.mul_mem_left _ hu1))) (J.mul_mem_left x (Ideal.mul_mem_right _ _ hv1))
    have := J.neg_mem hef
    rwa [neg_sub] at this

/-- **N-Y Lemma 4.2(1) + Theorem 6.16(3) (mirrored)**: a semiperfect, left dual ring in which
`l(J)` is essential as a left ideal is left CS.  For a left ideal `I`, `r(I)` lies over a summand
`fR` (`exists_isIdempotentElem_mem` in `Rᵐᵒᵖ`), `I ⊆ R(1 - f)`, and `l(J) ∩ R(1-f) ⊆ lr(I) = I`.
-/
theorem P_110_left_of_P_25 (h25 : P_25 R) (h91 : P_91.left R)
    (hlJ : IsEssential (leftAnnihilator (Ring.jacobson R : Set R))) : P_110.left R := by
  intro I hI
  let X : Ideal Rᵐᵒᵖ :=
    { carrier := {y | ∀ b ∈ I, b * y.unop = 0}
      zero_mem' := fun b _ => by simp
      add_mem' := fun {a c} ha hc b hb => by rw [unop_add, mul_add, ha b hb, hc b hb, add_zero]
      smul_mem' := fun c y hy b hb => by
        rw [smul_eq_mul, unop_mul, ← mul_assoc, hy b hb, zero_mul] }
  obtain ⟨f', hf'X, hf'idem, hfix⟩ :=
    exists_isIdempotentElem_mem (P_25.symmetric h25) X
  set f : R := f'.unop
  have hIf : ∀ b ∈ I, b * f = 0 := hf'X
  have hidem : IsIdempotentElem f := by
    have := congrArg unop hf'idem.eq
    simpa [IsIdempotentElem] using this
  have hy : ∀ y : R, (∀ b ∈ I, b * y = 0) → y - f * y ∈ Ring.jacobson R := fun y hy => by
    have := hfix (op y) hy
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff] at this
    simpa using this
  refine ⟨Ideal.span {1 - f}, ⟨Ideal.span {f}, (IsIdempotentElem.isCompl_span_singleton_one_sub hidem).symm⟩,
    fun b hb => mem_span_singleton_iff.2 ⟨b, by rw [mul_sub, mul_one, hIf b hb, sub_zero]⟩,
    fun K hK hK0 => ?_⟩
  intro hbot
  refine hlJ K hK0 (eq_bot_iff.2 fun z hz => ?_)
  obtain ⟨hzJ, hzK⟩ := Submodule.mem_inf.1 hz
  obtain ⟨r, rfl⟩ := mem_span_singleton_iff.1 (hK hzK)
  have hzI : r * (1 - f) ∈ I := by
    have hset := h91 I
    rw [Set.ext_iff] at hset
    refine (hset _).1 fun y hy0 => ?_
    have hzf : r * (1 - f) * f = 0 := by rw [mul_assoc, sub_mul, one_mul, hidem.eq, sub_self,
      mul_zero]
    calc r * (1 - f) * y = r * (1 - f) * f * y + r * (1 - f) * (y - f * y) := by noncomm_ring
      _ = 0 := by rw [hzf, zero_mul, zero_add, hzJ _ (hy y hy0)]
  have : r * (1 - f) ∈ I ⊓ K := Submodule.mem_inf.2 ⟨hzI, hzK⟩
  rw [hbot] at this
  exact this

/-- In a semiperfect, left mininjective ring with essential left socle, every maximal right ideal
`T` is `r(k)` for some minimal left ideal `Rk`.  Write `T = {y | ey ∈ J}` with `e` idempotent; a
minimal left ideal `Rk ⊆ Re` (essential socle) has `kJ = 0` (`socle_mul_eq_zero`), so
`T ⊆ r(k) ≠ R`. -/
theorem exists_isAtom_rightAnn_eq (h25 : P_25 R) (hmi : MinInjective R) (h101 : P_101.left R)
    {T : Ideal Rᵐᵒᵖ} (hT : T.IsMaximal) :
    ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ y : R, k * y = 0 ↔ op y ∈ T := by
  set J := Ring.jacobson R
  obtain ⟨f', hf'T, hf'idem, hfix⟩ := exists_isIdempotentElem_mem (P_25.symmetric h25) T
  set f : R := f'.unop
  have hfidem : f * f = f := by
    have := congrArg unop hf'idem.eq
    simpa using this
  set e : R := 1 - f
  have heidem : e * e = e := by simp only [e]; rw [sub_mul, mul_sub, mul_sub, hfidem]; noncomm_ring
  have hJT : ∀ j ∈ J, op j ∈ T := fun j hj => by
    have := hT
    exact Ring.jacobson_le_of_isMaximal T (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj)
  have hTiff : ∀ y : R, op y ∈ T ↔ e * y ∈ J := by
    intro y
    constructor
    · intro hy
      have := hfix (op y) hy
      rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff] at this
      simpa [e, sub_mul] using this
    · intro hy
      have h1 : op (f * y) ∈ T := by
        rw [op_mul]; exact Ideal.mul_mem_left T _ hf'T
      have : op y = op (e * y) + op (f * y) := by simp [e, sub_mul]
      rw [this]
      exact T.add_mem (hJT _ hy) h1
  have he0 : Ideal.span ({e} : Set R) ≠ ⊥ := by
    refine span_singleton_ne_bot fun he => hT.ne_top ((Ideal.eq_top_iff_one T).2 ?_)
    have : (1 : Rᵐᵒᵖ) = op 1 := rfl
    rw [this, hTiff, he, zero_mul]
    exact J.zero_mem
  -- a minimal left ideal inside `Re`
  have hN : Ring.socle R ⊓ Ideal.span {e} ≠ ⊥ := h101 _ he0
  have hNs : IsSemisimpleModule R ↥(Ring.socle R ⊓ Ideal.span ({e} : Set R)) :=
    isSemisimpleModule_of_le_socle inf_le_left
  have : Nontrivial ↥(Ring.socle R ⊓ Ideal.span ({e} : Set R)) := Submodule.nontrivial_iff_ne_bot.2 hN
  obtain ⟨m, hm⟩ := IsSemisimpleModule.exists_simple_submodule R ↥(Ring.socle R ⊓ Ideal.span {e})
  set A : Ideal R := m.map (Ring.socle R ⊓ Ideal.span {e}).subtype
  have hA : IsAtom A := by
    rw [← isSimpleModule_iff_isAtom]
    exact IsSimpleModule.congr (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) m).symm
  have hAN : A ≤ Ring.socle R ⊓ Ideal.span {e} := by
    rintro _ ⟨z, -, rfl⟩; exact z.property
  obtain ⟨k, hkA, hk0⟩ := (Submodule.ne_bot_iff A).1 hA.1
  have hkspan : Ideal.span ({k} : Set R) = A :=
    (hA.le_iff.1 (span_singleton_le_iff.2 hkA)).resolve_left (span_singleton_ne_bot hk0)
  have hkS : k ∈ Ring.socle R := (hAN hkA).1
  have hke : k * e = k := by
    obtain ⟨r, hr⟩ := mem_span_singleton_iff.1 (hAN hkA).2
    rw [← hr, mul_assoc, heidem]
  refine ⟨k, hkspan ▸ hA, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · -- `r(k) ⊇ T` and `r(k) ≠ R`, so `r(k) = T`
    have hle : T ≤ leftAnnihilator ({op k} : Set Rᵐᵒᵖ) := by
      intro z hz
      simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
      have hz' := (hTiff z.unop).1 (by simpa using hz)
      have := socle_mul_eq_zero hmi hz' hkS
      rw [← mul_assoc, hke] at this
      rw [← op_unop z, ← op_mul, this, op_zero]
    have hne : leftAnnihilator ({op k} : Set Rᵐᵒᵖ) ≠ ⊤ := fun htop => by
      have : (1 : Rᵐᵒᵖ) ∈ leftAnnihilator ({op k} : Set Rᵐᵒᵖ) := htop ▸ trivial
      simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, one_mul] at this
      exact hk0 (op_injective (this.trans op_zero.symm))
    rw [hT.eq_of_le hne hle]
    simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    rw [← op_mul, hy, op_zero]
  · have := socle_mul_eq_zero hmi ((hTiff y).1 hy) hkS
    rwa [← mul_assoc, hke] at this

/-- The counting half of `MinInjKasch.P_81_left_of_P_25` (N-Y Theorem 3.12(1), mirrored): a
semilocal left mininjective ring in which every maximal right ideal is `r(k)` for a minimal left
ideal `Rk` is left Kasch.  (`P_81_left_of_P_25` gets `hex` from semiperfectness and essential
left socle; the counting itself only needs `P_24`.) -/
theorem P_81_left_of_P_24_of_rightAnn (h24 : P_24 R) (hmi : MinInjective R)
    (hex : ∀ T : Ideal Rᵐᵒᵖ, T.IsMaximal →
      ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ y : R, k * y = 0 ↔ op y ∈ T) :
    P_81.left R := by
  classical
  let cR : Ideal Rᵐᵒᵖ → Set R := fun T => {x | ∀ r : Rᵐᵒᵖ, op x * r ∈ T}
  let tL : R → Set R := fun k => {x | ∀ r, x * r * k = 0}
  let X : Set (Set R) := {P | ∃ T : Ideal Rᵐᵒᵖ, T.IsMaximal ∧ P = cR T}
  let L : Set (Set R) := {P | ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ P = tL k}
  have hXfin : X.Finite := by
    refine (finite_setOf_coreL h24).subset ?_
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨m, hm, hmT⟩ := exists_isMaximal_coreL_eq h24 hT
    exact ⟨m, hm, Set.ext fun x => (hmT x).symm⟩
  have hLX : L ⊆ X := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨T, hT, hmT⟩ := exists_isMaximal_coreR_eq h24 (isMaximal_leftAnnihilator_of_isAtom hk)
    refine ⟨T, hT, Set.ext fun x => ?_⟩
    change (∀ r, x * r * k = 0) ↔ ∀ r : Rᵐᵒᵖ, op x * r ∈ T
    rw [← hmT x]
    simp [mul_assoc]
  have hch : ∀ P : L, ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ (P : Set R) = tL k :=
    fun P => P.property
  choose κ hκa hκ using hch
  -- `typeR` of a minimal-left-ideal generator, as a point of `X`
  have htR : ∀ k : R, IsAtom (Ideal.span ({k} : Set R)) →
      {x : R | ∀ r, k * r * x = 0} ∈ X := by
    intro k hk
    refine ⟨leftAnnihilator ({op k} : Set Rᵐᵒᵖ),
      isMaximal_leftAnnihilator_of_isAtom (isAtom_op hmi hk), Set.ext fun x => ?_⟩
    simp only [cR, Set.mem_ofPred_eq, mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hx r => ?_, fun hx r => ?_⟩
    · rw [← op_unop r, ← op_mul, ← op_mul, ← mul_assoc, hx, op_zero]
    · simpa [← op_mul, mul_assoc] using hx (op r)
  let g : L → X := fun P => ⟨_, htR _ (hκa P)⟩
  have hgsurj : Function.Surjective g := by
    rintro ⟨_, T, hT, rfl⟩
    obtain ⟨k, hk, hkT⟩ := hex T hT
    refine ⟨⟨tL k, k, hk, rfl⟩, Subtype.ext (Set.ext fun x => ?_)⟩
    set P : L := ⟨tL k, k, hk, rfl⟩
    have hsame : ∀ y : R, (∀ r, y * r * κ P = 0) ↔ ∀ r, y * r * k = 0 := fun y => by
      have := congrArg (fun S : Set R => y ∈ S) (hκ P)
      simp only [P, tL, Set.mem_ofPred_eq] at this
      exact Iff.of_eq this.symm
    have key := typeR_eq_of_typeL_eq hmi h24 (hκa P) hk hsame x
    simp only [g, cR, Set.mem_ofPred_eq]
    rw [key]
    refine ⟨fun hx r => ?_, fun hx r => ?_⟩
    · rw [← op_unop r, ← op_unop (op x * op r.unop), ← hkT]
      simpa [mul_assoc] using hx r.unop
    · have := (hkT (r * x)).2 (by simpa [mul_assoc] using hx (op r))
      rwa [← mul_assoc] at this
  have : Finite X := hXfin.to_subtype
  have hLeq : L = X := by
    refine Set.eq_of_subset_of_ncard_le hLX ?_ hXfin
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have : Finite L := (hXfin.subset hLX).to_subtype
    exact Nat.card_le_card_of_surjective g hgsurj
  -- every simple left module embeds
  intro M _ _ hM
  have := IsSimpleModule.nontrivial R M
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : M)
  set m : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M w₀)
  have hφ : Function.Surjective (LinearMap.toSpanSingleton R M w₀) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
    exact (eq_bot_or_eq_top _).resolve_left (by simpa using hw₀)
  have hm : m.IsMaximal := by
    have : IsSimpleModule R (R ⧸ m) :=
      IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective _ hφ)
    exact ⟨isSimpleModule_iff_isCoatom.1 this⟩
  obtain ⟨T, hT, hmT⟩ := exists_isMaximal_coreR_eq h24 hm
  have hmem : cR T ∈ L := hLeq ▸ ⟨T, hT, rfl⟩
  obtain ⟨k, hk, hkeq⟩ := hmem
  obtain ⟨w, hw, hw0, hwm⟩ := exists_mem_span_leftAnn_eq h24 hm hk fun x => by
    rw [hmT x]
    have := congrArg (fun S : Set R => x ∈ S) hkeq
    simpa [cR, tL] using this
  have hwatom : IsAtom (Ideal.span ({w} : Set R)) := by
    rw [le_antisymm (span_singleton_le_iff.2 hw)
      (span_singleton_le_iff.2 (mem_span_of_isAtom hk hw hw0))]
    exact hk
  refine ⟨_, isSimpleModule_iff_isAtom.2 hwatom, nonempty_linearEquiv_span hw₀ fun y => ?_⟩
  rw [hwm]
  simp [m]

/-- **N-Y Theorem 3.12(1) (mirrored), left Kasch half**: a semiperfect, left mininjective ring
with essential left socle is left Kasch.

Annihilators of simple right modules (`X`, finitely many maximal two-sided ideals) are all
annihilators of minimal right ideals `kR` with `Rk` minimal (`exists_isAtom_rightAnn_eq`).
`typeL k ↦ typeR k` is well defined on the annihilators `L` of minimal left ideals
(`typeR_eq_of_typeL_eq`), so it maps `L ⊆ X` onto `X`; hence `L = X`, and every simple left
module, whose annihilator lies in `X`, is isomorphic to a minimal left ideal. -/
theorem P_81_left_of_P_25 (h25 : P_25 R) (hmi : MinInjective R) (h101 : P_101.left R) :
    P_81.left R :=
  P_81_left_of_P_24_of_rightAnn h25.1 hmi
    (fun _T hT => exists_isAtom_rightAnn_eq h25 hmi h101 hT)

/-- **N-Y Theorem 3.12(1) (mirrored), right Kasch half**: a semiperfect, left mininjective ring
with essential left socle is right Kasch (`exists_isAtom_rightAnn_eq`: `R ⧸ T ≅ kR`). -/
theorem P_81_right_of_P_25 (h25 : P_25 R) (hmi : MinInjective R) (h101 : P_101.left R) :
    P_81.right R := by
  intro M _ _ hM
  have := IsSimpleModule.nontrivial Rᵐᵒᵖ M
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : M)
  set T : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ M w₀)
  have hφ : Function.Surjective (LinearMap.toSpanSingleton Rᵐᵒᵖ M w₀) := by
    rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range]
    exact (eq_bot_or_eq_top _).resolve_left (by simpa using hw₀)
  have hT : T.IsMaximal := by
    have : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ T) :=
      IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective _ hφ)
    exact ⟨isSimpleModule_iff_isCoatom.1 this⟩
  obtain ⟨k, hk, hkT⟩ := exists_isAtom_rightAnn_eq h25 hmi h101 hT
  refine ⟨_, isSimpleModule_iff_isAtom.2 (isAtom_op hmi hk),
    nonempty_linearEquiv_span hw₀ fun y => ?_⟩
  rw [← op_unop y, ← op_mul, op_eq_zero_iff, hkT]
  simp [T]

/-- **An essential finite sum of minimal left ideals ⟹ finitely cogenerated.**  The
finite sum `S'` is semisimple and finitely generated, hence Artinian, so a family of left ideals
with zero intersection already has a finite subfamily meeting `S'` in zero; `S'` is essential. -/
theorem P_103_left_of_le_iSup (s : Finset (Ideal R)) (hs : ∀ A ∈ s, IsAtom A ∨ A = ⊥)
    (hess : IsEssential (⨆ A ∈ s, A)) : P_103.left R := by
  classical
  set S' : Ideal R := ⨆ A ∈ s, A
  have hS'le : S' ≤ Ring.socle R := iSup₂_le fun A hA => by
    rcases hs A hA with h | h
    · exact TauCeti.le_socle (isSimpleModule_iff_isAtom.2 h)
    · rw [h]; exact bot_le
  have hfg : S'.FG := Submodule.fg_biSup s _ fun A hA => by
    rcases hs A hA with h | h
    · exact fg_of_isSimpleModule A (isSimpleModule_iff_isAtom.2 h)
    · rw [h]; exact Submodule.fg_bot
  have : IsSemisimpleModule R S' := isSemisimpleModule_of_le_socle hS'le
  have : Module.Finite R S' := Module.Finite.iff_fg.2 hfg
  have : IsArtinian R S' := inferInstance
  intro ι N hN
  obtain ⟨t, ht⟩ := isFinitelyCogenerated_of_isArtinian (M := S')
    (fun i => Submodule.comap (Submodule.subtype S') (N i)) (by
      rw [← Submodule.comap_iInf, hN, Submodule.comap_bot, Submodule.ker_subtype])
  refine ⟨t, ?_⟩
  by_contra hne
  refine hess _ hne (eq_bot_iff.2 fun x hx => ?_)
  obtain ⟨hxS, hxN⟩ := Submodule.mem_inf.1 hx
  have : (⟨x, hxS⟩ : S') ∈ ⨅ i ∈ t, Submodule.comap (Submodule.subtype S') (N i) := by
    simp only [Submodule.mem_iInf, Submodule.mem_comap, Submodule.subtype_apply] at hxN ⊢
    exact hxN
  rw [ht, Submodule.mem_bot] at this
  simpa using congrArg Subtype.val this

end MinInjKasch

end DartLean
