module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch


@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100663` — right principally injective ∧ right finitely cogenerated ⟹ left and right Kasch

*Ring is principally injective on the right AND ring is finitely cogenerated on the right ===> ring
is Kasch on the left and right.*

**Citation, left Kasch** (`T_100663/CITE.yaml`): W. K. Nicholson, M. F. Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158 (2003), Lemma 8.1
(right finitely cogenerated ∧ `S_r ⊆ S_l` ∧ `Z_r ⊆ J` ⟹ left Kasch), with `S_r ⊆ S_l` and `Z_r ⊆ J` from right P-injectivity
(N–Y Theorem 2.21 and Proposition 5.10).

**Citation, right Kasch.**  No published source is known for the general (semilocal) case; the
semiperfect case is Nicholson–Yousif (`T_100144`).

**Proof, left Kasch** (self-contained).
1. Right fcog: the right socle is essential and a finite sum `g₁R + ⋯ + gₙR` of minimal right
   ideals (compactness of the finitely generated socle of `Rᵐᵒᵖ`).  If `x gᵢ = 0` for all `i`,
   then `r(x)` contains the essential right socle, so `x ∈ Z_r ⊆ J` (right P-injectivity).
2. Right P-injectivity (`l r(a) = R a`) makes each `R gᵢ` a *minimal left* ideal: for
   `t gᵢ ≠ 0`, `r(t gᵢ) = r(gᵢ)` because `gᵢ R` is minimal, so `gᵢ ∈ R t gᵢ`.  Hence `J gᵢ = 0`
   and `J = l{g₁, …, gₙ}`.
3. `R ⧸ J ↪ ⨁ R gᵢ`, `r̄ ↦ (r gᵢ)`, so `R ⧸ J` is a semisimple left module.  For a maximal left
   ideal `m`, write `1̄ = ā + r̄₀` along `R ⧸ J = m ⧸ J ⊕ C`; then `r₀ ∉ J` and `m r₀ ⊆ J`; some
   `a = r₀ gᵢ ≠ 0`, and `m a ⊆ J gᵢ = 0`: `R ⧸ m ≅ R a`.

**Proof, right Kasch** (in `Rᵐᵒᵖ`, `PInjFcogKaschLeft`: a *left* P-injective, left finitely
cogenerated ring is left Kasch).  Let `R` be left P-injective (so left mininjective) and left
finitely cogenerated.
1. (`PInjFcogKasch.exists_minimal_family`.)  The left socle is `R x₁ + ⋯ + R xₙ` with `R xᵢ`
   minimal, and `xᵢ z = 0` for all `i` forces `z ∈ J`.  Each `xᵢ R` is a minimal right ideal
   (N–Y 2.21(a)), so `xᵢ J = 0` and the maximal right ideals `r(xᵢ)` meet in `J`: `R` is
   semilocal.
2. *Types.*  The cores `{y | y R ⊆ m}` of maximal left ideals form a finite set `C` of maximal
   two-sided ideals, which are also exactly the cores `{y | R y ⊆ T}` of maximal right ideals
   (semilocal).  Let `A ⊆ C` be the left types `l(R k)` of minimal left ideals `R k`.
3. *A map `A → C`.*  Send `l(R k)` to the right type `r(k R)`; it is well defined by N–Y
   2.21(b) (`typeR_eq_of_typeL_eq`, left mininjective + semilocal).
4. *Onto.*  Let `T` be a maximal right ideal.  Semilocality gives `f ∈ T` with `(1 - f) T ⊆ J`
   and `r₀ = 1 - f ∉ J`, so `a = xᵢ r₀ ≠ 0` for some `i`, and `a T ⊆ xᵢ J = 0`: `r(a) = T`.
   As `a R = xᵢ R`, the right type of `xᵢ` is the core of `T`.
5. `A ⊆ C` finite with a surjection `A → C`, so `A = C`: every maximal left ideal `m` has the
   type of some minimal left ideal `R k`, and over a semilocal ring this gives `0 ≠ w ∈ R k`
   with `l(w) = m` (`exists_mem_span_leftAnn_eq`).  So `R` is left Kasch. -/

namespace PInjFcogKasch

open ContKasch

variable {R : Type u} [Ring R]

/-- **Steps 2–3**, native form.  `hE1` is right P-injectivity, the `g i` generate minimal right
ideals, and `l{g i} ⊆ J`. -/
theorem exists_ann {ι : Type*} (s : Finset ι) (g : ι → R)
    (hE1 : ∀ a b : R, (∀ t, a * t = 0 → b * t = 0) → ∃ c, b = c * a)
    (hmin : ∀ i ∈ s, g i ≠ 0 ∧ ∀ t, g i * t ≠ 0 → ∃ u, g i * t * u = g i)
    (hJ : ∀ x, (∀ i ∈ s, x * g i = 0) → x ∈ Ring.jacobson R)
    (m : Ideal R) (hm : m.IsMaximal) : ∃ a : R, a ≠ 0 ∧ ∀ x ∈ m, x * a = 0 := by
  classical
  -- Step 2: each `R gᵢ` is minimal.
  have hmin' : ∀ i ∈ s, IsMinElt (g i) := by
    intro i hi
    refine ⟨(hmin i hi).1, fun t ht => ?_⟩
    obtain ⟨c, hc⟩ := hE1 (t * g i) (g i) fun x hx => by
      by_contra hne
      obtain ⟨u, hu⟩ := (hmin i hi).2 x hne
      apply ht
      rw [← hu]; simp only [← mul_assoc]; rw [hx, zero_mul]
    exact ⟨c, hc.symm⟩
  set J := Ring.jacobson R with hJdef
  -- Step 3: `R ⧸ J` is semisimple.
  let ψ : R →ₗ[R] (∀ i : s, Ideal.span {g i}) := LinearMap.pi fun i =>
    (LinearMap.toSpanSingleton R R (g i)).codRestrict _ fun r =>
      Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  have hker : LinearMap.ker ψ = J := by
    ext r
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      refine hJ r fun i hi => ?_
      have := congrArg (fun f => ((f ⟨i, hi⟩ : Ideal.span {g i}) : R)) h
      simpa [ψ] using this
    · intro hr
      funext i
      exact Subtype.ext (by simpa [ψ] using (hmin' i i.property).jac_mul hr)
  have : ∀ i : s, IsSimpleModule R (Ideal.span {g i}) := fun i =>
    isSimpleModule_iff_isAtom.mpr (hmin' i i.property).isAtom
  have hss : IsSemisimpleModule R (R ⧸ J) := by
    refine IsSemisimpleModule.of_injective (J.liftQ ψ hker.ge) ?_
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  -- the complement of `m ⧸ J`
  have hJm : J ≤ m := Ring.jacobson_le_of_isMaximal m
  obtain ⟨C, hC⟩ := exists_isCompl (Submodule.map J.mkQ m)
  have h1 : J.mkQ 1 ∈ Submodule.map J.mkQ m ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a', ha', c, hcC, hac⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r₀, rfl⟩ := J.mkQ_surjective c
  have hr₀ : r₀ ∉ J := by
    intro h
    have hc0 : J.mkQ r₀ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h
    rw [hc0, add_zero] at hac
    rw [hac, Submodule.mem_map] at ha'
    obtain ⟨y, hy, hy1⟩ := ha'
    have : 1 - y ∈ J := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      change J.mkQ 1 - J.mkQ y = 0
      rw [hy1, sub_self]
    apply hm.ne_top
    rw [Ideal.eq_top_iff_one]
    have := m.add_mem hy (hJm this)
    simpa using this
  have hmr : ∀ x ∈ m, x * r₀ ∈ J := by
    intro x hx
    have h1 : x • J.mkQ r₀ ∈ C := C.smul_mem x hcC
    have heq : x • J.mkQ r₀ = J.mkQ x - x • a' := by
      rw [eq_sub_iff_add_eq, ← smul_add, add_comm, hac, ← map_smul, smul_eq_mul, mul_one]
    have h2 : x • J.mkQ r₀ ∈ Submodule.map J.mkQ m := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_map_of_mem hx) (Submodule.smul_mem _ x ha')
    have h3 : x • J.mkQ r₀ ∈ Submodule.map J.mkQ m ⊓ C := ⟨h2, h1⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h3
    exact h3
  have : ∃ i ∈ s, r₀ * g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hr₀ (hJ r₀ hcon)
  obtain ⟨i, hi, hne⟩ := this
  exact ⟨r₀ * g i, hne, fun x hx => by rw [← mul_assoc]; exact (hmin' i hi).jac_mul (hmr x hx)⟩

/-- **Step 1** (in `A = Rᵐᵒᵖ`): a left finitely cogenerated, left P-injective ring has finitely
many minimal left ideals `A xₚ` whose sum contains the socle, and `l(z) ⊇ {xₚ}` forces
`z ∈ J`. -/
theorem exists_minimal_family {A : Type u} [Ring A] (hpi : P_95.left A) (hfc : P_103.left A) :
    ∃ (s : Finset {p : Ideal A // IsAtom p}) (x : {p : Ideal A // IsAtom p} → A),
      (∀ p, IsMinElt (x p)) ∧
      ∀ z : A, (∀ p ∈ s, x p * z = 0) → z ∈ Ring.jacobson A := by
  classical
  have hfg := fg_socle_of_P_103 hfc
  have hess : IsEssential (Ring.socle A) := essSocle_of_finitelyCogenerated hfc
  have hcpt := (Submodule.fg_iff_compact _).mp hfg
  have hle : Ring.socle A ≤ ⨆ p : {p : Ideal A // IsAtom p}, p.val := by
    rw [socle_eq_sSup_atoms, sSup_eq_iSup']; rfl
  obtain ⟨s, hs⟩ := hcpt.exists_finset_of_le_iSup _ hle
  have hx : ∀ p : {p : Ideal A // IsAtom p}, ∃ y ∈ p.val, y ≠ 0 := fun p =>
    Submodule.exists_mem_ne_zero_of_ne_bot p.property.1
  choose x hxp hx0 using hx
  refine ⟨s, x, fun p => isMinElt_of_isAtom p.property (hxp p) (hx0 p), fun z hz => ?_⟩
  refine mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi (hess.mono ?_)
  refine hs.trans (iSup₂_le fun p hp => ?_)
  intro y hy
  rw [mem_leftAnnihilator_singleton]
  have hspan : p.val = Ideal.span {x p} :=
    ((p.property.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr (hxp p))).resolve_left
      (fun h => hx0 p (Ideal.span_singleton_eq_bot.mp h))).symm
  rw [hspan] at hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [mul_assoc, hz p hp, mul_zero]

/-- **T_100663, core** (left Kasch from right P-injective + right fcog). -/
theorem P_81_left (hp : P_95.right R) (hfc : P_103.right R) : P_81.left R := by
  obtain ⟨s, x, hx, hJ⟩ := exists_minimal_family (A := Rᵐᵒᵖ) hp hfc
  refine p81_left_of_forall_isMaximal_ann fun m hm => exists_ann s (fun p => (x p).unop)
    (fun a b hab => ?_) (fun p _ => ⟨?_, fun t ht => ?_⟩) (fun z hz => ?_) m hm
  · obtain ⟨c, hc⟩ := (P_95_iff Rᵐᵒᵖ).mp hp (op a) (op b) fun y hy => by
      have : a * y.unop = 0 := by simpa using congrArg unop hy
      simpa using congrArg op (hab _ this)
    exact ⟨c.unop, by simpa using congrArg unop hc⟩
  · intro h0
    exact (hx p).1 (by simpa using congrArg op h0)
  · have hne : op t * x p ≠ 0 := by
      intro h0
      apply ht
      simpa using congrArg unop h0
    obtain ⟨u, hu⟩ := (hx p).2 (op t) hne
    refine ⟨u.unop, ?_⟩
    simpa [mul_assoc] using congrArg unop hu
  · rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    refine hJ (op z) fun p hp => ?_
    simpa using congrArg op (hz p hp)

end PInjFcogKasch

namespace PInjFcogKaschLeft

open MinInjKasch ContKasch PInjFcogKasch

variable {R : Type u} [Ring R]

/-- **T_100663, right-Kasch core** (stated in `Rᵐᵒᵖ`): left P-injective ∧ left fcog ⟹ left
Kasch. -/
theorem P_81_left (hpi : P_95.left R) (hfc : P_103.left R) : P_81.left R := by
  classical
  have hmi : MinInjective R := minInjective_of_P_95 hpi
  obtain ⟨s, x, hx, hJ⟩ := exists_minimal_family (A := R) hpi hfc
  -- `xᵢ R` is minimal, so `xᵢ J = 0`
  have hxJ : ∀ p, ∀ j ∈ Ring.jacobson R, x p * j = 0 := by
    intro p j hj
    have := jacobson_mul_eq_zero_of_isAtom (R := Rᵐᵒᵖ)
      (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 hj) (isAtom_op hmi (hx p).isAtom)
    simpa using congrArg unop this
  -- Step 1: semilocal
  have h24op : P_24 Rᵐᵒᵖ := by
    have := Fintype.ofFinite s
    let e := Fintype.equivFin s
    refine P_24_of_finite_maximal (R := Rᵐᵒᵖ)
      (fun i => leftAnnihilator ({op (x (e.symm i).val)} : Set Rᵐᵒᵖ))
      (fun i => isMaximal_leftAnnihilator_of_isAtom (isAtom_op hmi (hx _).isAtom)) fun z hz => ?_
    rw [← op_unop z, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    refine hJ _ fun p hp => ?_
    have := hz (e ⟨p, hp⟩)
    simp only [Equiv.symm_apply_apply, mem_leftAnnihilator, Set.mem_singleton_iff,
      forall_eq] at this
    simpa using congrArg unop this
  have h24 : P_24 R := (SymmetricRingProperty.symmetric_iff' R P_24).2 h24op
  -- Step 2: types
  let tL : R → Set R := fun k => {y | ∀ r, y * r * k = 0}
  let tR : R → Set R := fun k => {y | ∀ r, k * r * y = 0}
  let C : Set (Set R) := {P | ∃ m : Ideal R, m.IsMaximal ∧ P = {y | ∀ r, y * r ∈ m}}
  let A : Set (Set R) := {P | ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ P = tL k}
  have hCfin : C.Finite := finite_setOf_coreL h24
  have hAC : A ⊆ C := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨_, isMaximal_leftAnnihilator_of_isAtom hk, Set.ext fun y => ?_⟩
    simp [tL]
  have hch : ∀ P : A, ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ (P : Set R) = tL k :=
    fun P => P.property
  choose κ hκa hκ using hch
  -- Step 3: the map on types
  let G : A → Set R := fun P => tR (κ P)
  have hwd : ∀ k k' : R, IsAtom (Ideal.span ({k} : Set R)) → IsAtom (Ideal.span ({k'} : Set R)) →
      tL k = tL k' → tR k = tR k' := by
    intro k k' hk hk' h
    ext y
    exact typeR_eq_of_typeL_eq hmi h24 hk hk' (fun z => by
      have := congrArg (z ∈ ·) h
      simpa [tL] using this) y
  -- Step 4: onto
  have hCG : ∀ Q ∈ C, ∃ P : A, G P = Q := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨T, hT, hmT⟩ := exists_isMaximal_coreR_eq h24 hm
    obtain ⟨f, hfT, -, hfix⟩ := exists_idem_mod_jacobson h24op T
    set r₀ : R := 1 - unop f with hr₀def
    have hr₀J : r₀ ∉ Ring.jacobson R := by
      intro h
      have h' : op r₀ ∈ T := Ring.jacobson_le_of_isMaximal T
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.2 h)
      apply hT.ne_top
      rw [Ideal.eq_top_iff_one]
      have := T.add_mem h' hfT
      simpa [r₀] using this
    have hr₀T : ∀ t ∈ T, r₀ * unop t ∈ Ring.jacobson R := by
      intro t ht
      have e : op (r₀ * unop t) = t - t * f := by
        apply unop_injective
        simp [r₀, sub_mul]
      rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, e]
      exact hfix t ht
    obtain ⟨p, -, hne⟩ : ∃ p ∈ s, x p * r₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hr₀J (hJ r₀ hcon)
    obtain ⟨c, hc⟩ := eq_mul_mul_of_isAtom hmi (hx p).isAtom hne
    set a := x p * r₀ with ha
    -- `r(a) = T`
    have hTa : T = leftAnnihilator ({op a} : Set Rᵐᵒᵖ) := by
      refine hT.eq_of_le (fun h => ?_) fun t ht => ?_
      · have : (1 : Rᵐᵒᵖ) ∈ leftAnnihilator ({op a} : Set Rᵐᵒᵖ) := h ▸ Submodule.mem_top
        simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, one_mul] at this
        exact hne (by simpa using this)
      · simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
        apply unop_injective
        simp only [unop_mul, unop_op, unop_zero, ha, mul_assoc]
        exact hxJ p _ (hr₀T t ht)
    have hmemT : ∀ t : Rᵐᵒᵖ, t ∈ T ↔ a * unop t = 0 := fun t => by
      rw [hTa]
      simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
      constructor
      · intro h; simpa using congrArg unop h
      · intro h; apply unop_injective; simpa using h
    let P : A := ⟨tL (x p), x p, (hx p).isAtom, rfl⟩
    refine ⟨P, ?_⟩
    have hGP : G P = tR (x p) := hwd _ _ (hκa P) (hx p).isAtom (hκ P).symm
    rw [hGP]
    ext y
    simp only [tR, Set.mem_ofPred_eq, hmT, hmemT, unop_mul, unop_op]
    constructor
    · intro hy r
      calc a * (unop r * y) = x p * (r₀ * unop r) * y := by rw [ha]; noncomm_ring
        _ = 0 := hy _
    · intro hy r
      calc x p * r * y = a * (unop (op (c * r)) * y) := by
            rw [unop_op]; conv_lhs => rw [hc]
            rw [ha]; noncomm_ring
        _ = 0 := hy _
  -- Step 5: counting
  have : Finite C := hCfin.to_subtype
  have : Finite A := (hCfin.subset hAC).to_subtype
  let ι : A → C := fun P => ⟨P.val, hAC P.property⟩
  have hι : Function.Injective ι := fun P Q h => Subtype.ext (congrArg Subtype.val h :)
  have hsec : ∀ Q : C, ∃ P : A, G P = Q.val := fun Q => hCG Q.val Q.property
  choose σ hσ using hsec
  have hσinj : Function.Injective σ := fun Q Q' h =>
    Subtype.ext (by rw [← hσ Q, ← hσ Q', h])
  have hιsurj : Function.Surjective ι :=
    (hι.bijective_of_nat_card_le (Nat.card_le_card_of_injective σ hσinj)).2
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  obtain ⟨⟨_, k, hk, rfl⟩, hP⟩ := hιsurj ⟨{y | ∀ r, y * r ∈ m}, m, hm, rfl⟩
  have hP' : tL k = {y | ∀ r, y * r ∈ m} := congrArg Subtype.val hP
  obtain ⟨w, -, hw0, hw⟩ := exists_mem_span_leftAnn_eq h24 hm hk fun y => by
    have := congrArg (y ∈ ·) hP'
    simpa [tL] using this.symm
  exact ⟨w, hw0, fun y hy => (hw y).2 hy⟩

end PInjFcogKaschLeft

variable {R : Type u} [Ring R]

/-- **T_100663** (matching `T_100663/LOG.yaml`, side codes `3:95 ∧ 3:103 ⟹ 1:81`):
*right principally injective ∧ right finitely cogenerated ⟹ left and right Kasch.* -/
@[dart_ring_theorem]
theorem T_100663 : P_95.right R ∧ P_103.right R → P_81.left R ∧ P_81.right R :=
  fun ⟨hp, hfc⟩ => ⟨PInjFcogKasch.P_81_left hp hfc,
    PInjFcogKaschLeft.P_81_left (R := Rᵐᵒᵖ) hp hfc⟩

/-- **T_100663, mirror** (`2:95 ∧ 2:103 ⟹ 1:81`). -/
theorem T_100663_mirror : P_95.left R ∧ P_103.left R → P_81.left R ∧ P_81.right R :=
  fun ⟨hp, hfc⟩ => ⟨PInjFcogKaschLeft.P_81_left hp hfc, PInjFcogKasch.P_81_left (R := Rᵐᵒᵖ)
    (RingProperty.right_op_of_left R hp) (RingProperty.right_op_of_left R hfc)⟩

end DartLean
