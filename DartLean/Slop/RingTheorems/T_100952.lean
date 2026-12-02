module

public import DartLean.Slop.RingTheorems.T_100980
public import DartLean.Slop.RingTheorems.T_217
public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.RingTheorems.T_100144
public import DartLean.Slop.RingTheorems.T_82
public import DartLean.Slop.RingTheorems.T_88
public import DartLean.Slop.RingTheorems.T_90

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_100952` — left FPF ∧ right Kasch ∧ f.g. right socle ⟹ left PF

**Citation.**  None: this project's own proof.  The closest published statement is the
mirror of Faticoni 1987 Thm 5.1 (c′)⟹(a), which assumes semiperfect, rests on the flawed Thm 3.3
and does not argue its last step, so it cannot be cited.

**Proof** (left modules unless said otherwise).
1. `R` is semilocal (`T_100980`), the opposite-sided Kasch condition makes it left self-injective; Utumi (`T_217`, mirrored) makes it
   semiperfect.  Faith–Page 2.1A (`DartLean.PageFPF.exists_decomposition`): `1 = ∑ εᵢ` with local
   `εᵢ` and uniform `R εᵢ`.
2. *Boundedness* (`FPFKaschSocleFG.bounded`).  Fix `e = εᵢ` and let `f` be the sum of the `εⱼ` with
   `R εⱼ ≇ R e`.  For `0 ≠ x ∈ R e`, the f.g. module `R ⧸ (R x + R(1 - e)) × R f` is not faithful:
   otherwise left FPF splits `R e` off one factor, which forces `x = 0` or `R e ≅ R εⱼ` for some
   `εⱼ` in `f`.  A nonzero annihilator `r` has `r R e ⊆ R x` and `r f = 0`, so
   `r = ∑ⱼ r aⱼ e bⱼ` (each `εⱼ ∉ f` factors through `R e`).
3. *Lemma MI, relative to `e`* (`FPFKaschSocleFG.exists_isMinElt`).  Let `𝒞` be the two-sided
   ideals `T` inside the right socle `W` with `T e ≠ 0`.  Right Kasch puts some `0 ≠ y = y e` in `W`
   (the top of `e R` embeds in `R_R`), and step 2 for `y` gives `RrR ∈ 𝒞`.  `W` is f.g. semisimple
   as a right module, hence Artinian, so `𝒞` has a minimal member `T₀`.  For `0 ≠ w ∈ T₀ e`,
   step 2 for `w` gives `RrR ⊆ T₀` in `𝒞`, so `RrR = T₀`, and then `T₀ e ⊆ R w`.  So `T₀ e` is a
   minimal left ideal inside `R e`.
4. Each uniform `R εᵢ` contains a minimal left ideal, so the left socle is essential; with
   left self-injectivity and semilocal, `R` is left PF (`T_86`).

The converse holds too (`T_100952_mpr`): a left PF ring is semiperfect (`T_88`), left FPF
(`T_82`), left P-injective with essential left socle, hence right Kasch and right finitely
cogenerated (`gpf_left_of_ext`), so its right socle is f.g. (`T_212`).  The f.g. right socle is used only in step 3 (DCC on ideals inside `W`).
-/

namespace FPFKaschSocleFG

variable {R : Type u} [Ring R]

/-- In a uniform `R ε`, a minimal `R x` lies in every nonzero cyclic `R y`. -/
theorem exists_mul_eq_of_uniform {ε x y : R} (hu : IsUniformSubmodule (Ideal.span {ε} :
    Submodule R R)) (hx : ContKasch.IsMinElt x) (hxε : x * ε = x) (hy0 : y ≠ 0)
    (hyε : y * ε = y) : ∃ v : R, v * y = x := by
  have hle : ∀ z : R, z * ε = z → Ideal.span {z} ≤ Ideal.span {ε} := fun z hz => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hz]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ε)
  have hne := hu.2 _ _ (hle x hxε) (hle y hyε)
    (fun h => hx.1 (Ideal.span_singleton_eq_bot.mp h))
    (fun h => hy0 (Ideal.span_singleton_eq_bot.mp h))
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hz2
  obtain ⟨w, hw⟩ := hx.2 p hz0
  exact ⟨w * q, by rw [mul_assoc, hq, hw]⟩

/-- The right socle of `R`, as a two-sided ideal. -/
def rSoc (R : Type u) [Ring R] : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {s | op s ∈ Ring.socle Rᵐᵒᵖ}
    (by simp only [Set.mem_ofPred_eq, op_zero]; exact zero_mem _)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq, op_add] at *; exact add_mem hx hy)
    (fun {x} hx => by
      simp only [Set.mem_ofPred_eq, op_neg] at *; exact neg_mem hx)
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq, op_mul] at *
      exact Ideal.mul_mem_right _ _ hy)
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq, op_mul] at *
      exact Ideal.mul_mem_left _ _ hx)

theorem mem_rSoc {x : R} : x ∈ rSoc R ↔ op x ∈ Ring.socle Rᵐᵒᵖ := by
  simp [rSoc]

/-- The two-sided ideal `{t | ∀ s, t s e ∈ R w}`. -/
def colon (e w : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {t | ∀ s, t * s * e ∈ Ideal.span {w}}
    (fun s => by simp)
    (fun {x y} hx hy s => by simpa [add_mul] using Ideal.add_mem _ (hx s) (hy s))
    (fun {x} hx s => by simpa [neg_mul] using (Ideal.span {w}).neg_mem (hx s))
    (fun {x y} hy s => by
      simpa [mul_assoc] using Ideal.mul_mem_left _ x (hy s))
    (fun {x y} hx s => by simpa [mul_assoc] using hx (y * s))

theorem mem_colon {e w t : R} : t ∈ colon e w ↔ ∀ s, t * s * e ∈ Ideal.span {w} := by
  simp [colon]

/-- **Boundedness relative to a local idempotent** (step 2).  In a left FPF ring with a complete
orthogonal family of local idempotents, every nonzero `x ∈ R εᵢ` admits a nonzero `r` with
`r R εᵢ ⊆ R x` that factors through `R εᵢ` on the right. -/
theorem bounded (hFPF : P_79.{u}.left R) {n : ℕ} {ε : Fin n → R}
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ i, IsLocalIdempotent (ε i)) (i : Fin n)
    {x : R} (hx : x * ε i = x) (hx0 : x ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ (∀ s, r * s * ε i ∈ Ideal.span {x}) ∧
      ∀ j, ∃ a b : R, r * ε j = r * a * ε i * b := by
  classical
  set e := ε i with hedef
  have hei := (hloc i).isIdempotentElem
  set S : Finset (Fin n) := Finset.univ.filter
    (fun j => IsEmpty (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e} : Set R)))) with hS
  set f : R := ∑ j ∈ S, ε j with hfdef
  have hf : IsIdempotentElem f := hc.toOrthogonalIdempotents.isIdempotentElem_sum
  have hfε : ∀ j ∈ S, f * ε j = ε j := fun j hj => by
    simp [hfdef, Finset.sum_mul, hc.toOrthogonalIdempotents.mul_eq, hj]
  have hεf : ∀ j ∈ S, ε j * f = ε j := fun j hj => hc.toOrthogonalIdempotents.mul_sum_of_mem hj
  -- `r f = 0` makes `r` factor through `R e` on the right
  have hdec : ∀ r : R, r * f = 0 → ∀ j, ∃ a b : R, r * ε j = r * a * e * b := by
    intro r hrf j
    by_cases hj : j ∈ S
    · exact ⟨0, 0, by rw [← hfε j hj, ← mul_assoc, hrf]; simp⟩
    · have hne : Nonempty
          (↥(Ideal.span ({ε j} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e} : Set R))) := by
        by_contra hcon
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_nonempty_iff.mp hcon⟩)
      obtain ⟨φ⟩ := hne
      set a : R := (φ ⟨ε j, Ideal.mem_span_singleton_self _⟩ : R) with hadef
      have hae : a * e = a := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp (φ _).property
      have hab : ε j = a * (φ.symm ⟨e, Ideal.mem_span_singleton_self _⟩ : R) := by
        have h0 : φ ⟨ε j, Ideal.mem_span_singleton_self _⟩ = a • ⟨e, Ideal.mem_span_singleton_self _⟩ :=
          Subtype.ext (by change a = a * e; exact hae.symm)
        have := congrArg Subtype.val (φ.symm_apply_apply ⟨ε j, Ideal.mem_span_singleton_self _⟩)
        rw [h0, map_smul] at this
        exact this.symm
      exact ⟨a, _, by rw [hab, mul_assoc r a e, hae, mul_assoc]⟩
  by_contra hcon
  have hzero : ∀ r : R, r * f = 0 → (∀ s, r * s * e ∈ Ideal.span {x}) → r = 0 := by
    intro r hrf hrs
    by_contra hr0
    exact hcon ⟨r, hr0, hrs, hdec r hrf⟩
  set I : Ideal R := Ideal.span {x}
  have hI : ∀ y ∈ I, y * e = y := fun y hy => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    rw [mul_assoc, hx]
  set L₁ : Ideal R := I ⊔ Ideal.span {1 - e}
  have h1 : 1 - e ∈ L₁ := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hproj : ∀ z ∈ L₁, z * e ∈ I := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    rw [add_mul, hI y hy, mul_assoc, sub_mul, one_mul, hei.eq, sub_self, mul_zero, add_zero]
    exact hy
  set M := (R ⧸ L₁) × ↥(Ideal.span ({f} : Set R))
  have hF : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hz : ∀ m : M, r • m = 0 := fun m => by rw [sub_smul, hr m, sub_self]
    have hr1 : ∀ s, r * s ∈ L₁ := fun s => by
      have := congrArg Prod.fst (hz (Submodule.Quotient.mk s, 0))
      change r • (Submodule.Quotient.mk s : R ⧸ L₁) = 0 at this
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    have hrf : r * f = 0 := by
      have := congrArg (fun m : M => (m.2 : R)) (hz (0, ⟨f, Ideal.mem_span_singleton_self _⟩))
      exact this
    exact hzero r hrf fun s => hproj _ (hr1 s)
  obtain ⟨θ, ρ, hρθ⟩ := FaithPage.exists_split_of_trace (hloc i)
    (FaithPage.exists_trace_eq_one (hFPF M inferInstance hF))
  rcases FaithPage.exists_split_prod (hloc i) θ ρ hρθ with ⟨θ', ρ', h'⟩ | ⟨θ', ρ', h'⟩
  · apply hx0
    rw [← hx]
    exact SPFPF.mul_eq_zero_of_split (hloc i) h1 θ' ρ' h'
      (Submodule.mem_sup_left (Ideal.mem_span_singleton_self x))
  · obtain ⟨j, θ₃, ρ₃, h₃⟩ := FaithPage.exists_split_of_sum_idem (hloc i) hf
      (u := fun j : S => ε j) (fun j => hc.toOrthogonalIdempotents.idem j) (fun j => hεf j j.property)
      (by rw [Finset.sum_coe_sort S ε]) θ' ρ' h'
    obtain ⟨ψ⟩ := FaithPage.nonempty_linearEquiv_of_split (hloc i) (hloc j) θ₃ ρ₃ h₃
    exact (Finset.mem_filter.mp j.property).2.false ψ.symm

/-- An `r` as in `bounded` lies in every two-sided ideal containing `r R εᵢ`, and some `r a εᵢ`
is nonzero. -/
theorem mem_of_bounded {n : ℕ} {ε : Fin n → R} (hc : CompleteOrthogonalIdempotents ε) {i : Fin n}
    {r : R} (hdec : ∀ j, ∃ a b : R, r * ε j = r * a * ε i * b) {T : TwoSidedIdeal R}
    (hT : ∀ a, r * a * ε i ∈ T) : r ∈ T := by
  choose a b hab using hdec
  rw [← mul_one r, ← hc.complete, Finset.mul_sum]
  exact Finset.sum_induction _ (· ∈ T) (fun _ _ h1 h2 => T.add_mem h1 h2) T.zero_mem
    fun j _ => by rw [hab j]; exact T.mul_mem_right _ _ (hT (a j))

theorem exists_mul_ne_zero_of_bounded {n : ℕ} {ε : Fin n → R}
    (hc : CompleteOrthogonalIdempotents ε) {i : Fin n} {r : R} (hr0 : r ≠ 0)
    (hdec : ∀ j, ∃ a b : R, r * ε j = r * a * ε i * b) : ∃ a, r * a * ε i ≠ 0 := by
  by_contra h
  push Not at h
  apply hr0
  choose a b hab using hdec
  rw [← mul_one r, ← hc.complete, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [hab j, h (a j), zero_mul]

/-- **Step 3.**  Over a left FPF ring with right Kasch and f.g. right socle, every `R εᵢ` of a
complete orthogonal family of local idempotents contains a minimal left ideal. -/
theorem exists_isMinElt (hFPF : P_79.{u}.left R) (hK : P_81.right R) (h99 : P_99.right R)
    {n : ℕ} {ε : Fin n → R} (hc : CompleteOrthogonalIdempotents ε)
    (hloc : ∀ i, IsLocalIdempotent (ε i)) (i : Fin n) :
    ∃ y : R, ContKasch.IsMinElt y ∧ y * ε i = y := by
  classical
  set e := ε i with hedef
  have hei := (hloc i).isIdempotentElem
  -- a nonzero `y = y e` in the right socle (right Kasch)
  obtain ⟨y, hy0, hye, hyW⟩ : ∃ y : R, y ≠ 0 ∧ y * e = y ∧ y ∈ rSoc R := by
    have hidem : IsIdempotentElem (op e) := by
      rw [IsIdempotentElem, ← op_mul, hei.eq]
    have hne : op e ≠ 0 := by simpa using (hloc i).ne_zero
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (ContKasch.span_one_sub_ne_top hidem hne)
    obtain ⟨a, ha0, hann⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch (R := Rᵐᵒᵖ) hK hm
    have ha := ContKasch.isMinElt_of_ann hm ha0 hann
    have hea : op e * a = a := by
      have := hann _ (hle (Ideal.mem_span_singleton_self _))
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this.symm
    refine ⟨unop a, by simpa using ha0, ?_, mem_rSoc.mpr (by simpa using ha.mem_socle)⟩
    have := congrArg unop hea
    simpa using this
  -- the family `𝒞` and its DCC
  set 𝒞 : Set (TwoSidedIdeal R) := {T | T ≤ rSoc R ∧ ∃ t ∈ T, t * e ≠ 0} with h𝒞
  have hspan : ∀ {w r : R}, w ∈ rSoc R → r ≠ 0 → (∀ s, r * s * e ∈ Ideal.span {w}) →
      (∀ j, ∃ a b : R, r * ε j = r * a * e * b) → {T : TwoSidedIdeal R} →
      (∀ c, c * w ∈ T) → TwoSidedIdeal.span {r} ≤ T ∧ TwoSidedIdeal.span {r} ∈ {T' | ∃ t ∈ T',
        t * e ≠ 0} := by
    intro w r hw hr0 hrs hdec T hT
    refine ⟨?_, ?_⟩
    · rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
      refine mem_of_bounded hc hdec fun a => ?_
      obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (hrs a)
      rw [← hc']
      exact hT c
    · obtain ⟨a, ha⟩ := exists_mul_ne_zero_of_bounded hc hr0 hdec
      exact ⟨r * a, TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl), ha⟩
  set W : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Ring.socle Rᵐᵒᵖ
  have hfin : Module.Finite Rᵐᵒᵖ W := Module.Finite.iff_fg.mpr h99
  have hart : IsArtinian Rᵐᵒᵖ W := inferInstance
  let g : TwoSidedIdeal R → Submodule Rᵐᵒᵖ W := fun T => Submodule.comap W.subtype (TwoSidedIdeal.asIdealOpposite T)
  have hg_mono : ∀ {T T'}, T ≤ T' → g T ≤ g T' := fun h x hx => by
    simp only [g, Submodule.mem_comap, TwoSidedIdeal.mem_asIdealOpposite] at hx ⊢
    exact h hx
  have hg_inj : ∀ {T T'}, T ≤ T' → T' ≤ rSoc R → g T' ≤ g T → T' = T := by
    intro T T' hle hW hge
    refine le_antisymm (fun t ht => ?_) hle
    have hmem : (⟨op t, mem_rSoc.mp (hW ht)⟩ : W) ∈ g T' := by
      simpa [g, TwoSidedIdeal.mem_asIdealOpposite] using ht
    simpa [g, TwoSidedIdeal.mem_asIdealOpposite] using hge hmem
  -- `𝒞` is nonempty
  obtain ⟨r, hr0, hrs, hdec⟩ := bounded hFPF hc hloc i hye hy0
  have hne : (g '' 𝒞).Nonempty := by
    have := hspan hyW hr0 hrs hdec (T := rSoc R) fun c => (rSoc R).mul_mem_left _ _ hyW
    exact ⟨_, _, ⟨this.1, this.2⟩, rfl⟩
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt _ hne
  obtain ⟨t₀, ht₀, hz0⟩ := hT₀.2
  refine ⟨t₀ * e, ⟨hz0, fun p hp => ?_⟩, by rw [mul_assoc, hei.eq]⟩
  -- `w = p t₀ e ∈ T₀ e`, and `T₀ e ⊆ R w`
  set w := p * (t₀ * e) with hwdef
  have hwT : w ∈ T₀ := T₀.mul_mem_left _ _ (T₀.mul_mem_right _ _ ht₀)
  have hwe : w * e = w := by rw [hwdef, mul_assoc, mul_assoc, hei.eq]
  obtain ⟨r', hr'0, hr's, hdec'⟩ := bounded hFPF hc hloc i hwe hp
  have h' := hspan (hT₀.1 hwT) hr'0 hr's hdec' (T := T₀) fun c => T₀.mul_mem_left _ _ hwT
  have hT' : TwoSidedIdeal.span {r'} ∈ 𝒞 := ⟨h'.1.trans hT₀.1, h'.2⟩
  have heq : T₀ = TwoSidedIdeal.span {r'} := by
    refine hg_inj h'.1 hT₀.1 ?_
    by_contra hlt
    exact hmin _ ⟨_, hT', rfl⟩ (lt_of_le_of_ne (hg_mono h'.1) fun h => hlt h.ge)
  have hcolon : TwoSidedIdeal.span {r'} ≤ colon e w := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    exact mem_colon.mpr hr's
  have := mem_colon.mp (hcolon (heq ▸ ht₀)) 1
  rw [mul_one] at this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp this
  exact ⟨u, hu⟩

/-- **Essential left socle** from a minimal left ideal in each uniform `R εᵢ`: push a nonzero
element into the socle one summand `R εᵢ` at a time. -/
theorem P_101_left_of_forall_isMinElt {n : ℕ} {ε : Fin n → R}
    (hcoi : CompleteOrthogonalIdempotents ε)
    (hu : ∀ i, IsUniformSubmodule (Ideal.span {ε i} : Submodule R R))
    (hmin : ∀ i, ∃ y : R, ContKasch.IsMinElt y ∧ y * ε i = y) : P_101.left R := by
  classical
  have hsum : ∑ i, ε i = 1 := hcoi.complete
  choose Y hY hYε using hmin
  refine isEssential_of_forall_exists_smul fun x hx0 => ?_
  have key : ∀ S : Finset (Fin n), ∃ r : R, r * x ≠ 0 ∧ ∀ i ∈ S, r * x * ε i ∈ Ring.socle R := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by rwa [one_mul], fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i S hiS ih =>
      obtain ⟨r, hr0, hrS⟩ := ih
      by_cases hz : r * x * ε i = 0
      · refine ⟨r, hr0, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hz]; exact Submodule.zero_mem _
        · exact hrS j hj
      · obtain ⟨v, hv⟩ := exists_mul_eq_of_uniform (hu i) (hY i) (hYε i) hz
          (by rw [mul_assoc, (hcoi.idem i).eq])
        refine ⟨v * r, fun h0 => (hY i).1 ?_, fun j hj => ?_⟩
        · rw [← hv, show v * (r * x * ε i) = v * r * x * ε i by simp only [mul_assoc], h0,
            zero_mul]
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [show v * r * x * ε j = v * (r * x * ε j) by simp only [mul_assoc], hv]
            exact (hY j).mem_socle
          · rw [show v * r * x * ε j = v * (r * x * ε j) by simp only [mul_assoc]]
            exact Ideal.mul_mem_left _ v (hrS j hj)
  obtain ⟨r, hr0, hrS⟩ := key Finset.univ
  refine ⟨r, hr0, ?_⟩
  rw [smul_eq_mul, ← mul_one (r * x), ← hsum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun i _ => hrS i (Finset.mem_univ i)

/-- Semiperfect ∧ left FPF ∧ right Kasch ∧ f.g. right socle ⟹ essential left socle. -/
theorem P_101_left (h25 : P_25 R) (hFPF : P_79.{u}.left R) (hK : P_81.right R)
    (h99 : P_99.right R) : P_101.left R := by
  obtain ⟨n, ε, hcoi, hloc, hu⟩ := DartLean.PageFPF.exists_decomposition h25 hFPF
  exact P_101_left_of_forall_isMinElt hcoi hu fun i => exists_isMinElt hFPF hK h99 hcoi hloc i

end FPFKaschSocleFG

variable {R : Type u} [Ring R]

/-- Forward direction of **T_100952**: *left FPF ∧ right Kasch ∧ f.g. right socle ⟹ left PF.*
Semilocal follows from left FPF ∧ right Kasch (`T_100980`). -/
theorem T_100952_mp : P_79.{u}.left R ∧ P_81.right R ∧ P_99.right R → P_78.left R := by
  rintro ⟨hFPF, hK, h99⟩
  have h24 : P_24 R := T_100980 ⟨hFPF, hK⟩
  have h80 : P_80.left R := FPFKasch.injective_of_P_81_right hFPF (T_100980 ⟨hFPF, hK⟩) hK
  have h25 : P_25 R := (SymmetricRingProperty.symmetric_iff R P_25).mpr
    (T_217 (R := Rᵐᵒᵖ) ⟨P_80.well_defined (RingEquiv.opOp R) h80, P_24.symmetric h24⟩)
  exact T_86.mpr ⟨FPFKaschSocleFG.P_101_left h25 hFPF hK h99, h80, h24⟩

/-- Converse of **T_100952**: a left PF ring is left FPF (`T_82`), right Kasch and has f.g. right
socle (Nicholson–Yousif's GPF route, `gpf_left_of_ext`, then `T_212` on `Rᵐᵒᵖ`). -/
theorem T_100952_mpr : P_78.left R → P_79.{u}.left R ∧ P_81.right R ∧ P_99.right R := by
  intro h78
  have h25 : P_25 R := T_88 h78
  have h95 : P_95.left R := T_90_mirror h78.1
  obtain ⟨-, h81, -, h103⟩ := gpf_left_of_ext (MinInjKasch.minInjective_of_P_95 h95)
    (fun b k _ hl => (P_95_iff R).1 h95 b k hl) h25 (p101_of_p78 h78)
  exact ⟨T_82 h78, h81, ((T_212 (R := Rᵐᵒᵖ)).mp h103).2⟩

/-- **T_100952** (matching `T_100952/LOG.yaml`, side codes `2:79 ∧ 3:81 ∧ 3:99 ⟺ 2:78`):
*ring is finitely pseudo-Frobenius on the left AND ring is Kasch on the right AND ring is finitely
generated socle on the right <==> ring is pseudo-Frobenius on the left.* -/
@[dart_ring_theorem]
theorem T_100952 : P_79.{u}.left R ∧ P_81.right R ∧ P_99.right R ↔ P_78.left R :=
  ⟨T_100952_mp, T_100952_mpr⟩

/-- Mirror of **T_100952**: *right FPF ∧ left Kasch ∧ f.g. left socle ⟺ right PF.* -/
theorem T_100952_right :
    P_79.{u}.right R ∧ P_81.left R ∧ P_99.left R ↔ P_78.right R := by
  refine Iff.trans ?_ (T_100952 (R := Rᵐᵒᵖ))
  refine ⟨fun ⟨hFPF, hK, h99⟩ => ⟨hFPF,
    P_81.well_defined (RingEquiv.opOp R) hK, P_99.well_defined (RingEquiv.opOp R) h99⟩,
    fun ⟨hFPF, hK, h99⟩ => ⟨hFPF,
    P_81.well_defined (RingEquiv.opOp R).symm hK, P_99.well_defined (RingEquiv.opOp R).symm h99⟩⟩

end DartLean
