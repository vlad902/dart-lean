module

public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.RingProperties.P_38.Def

@[expose] public section

/-! # Directly irreducible, non-semiprime Noetherian FPF rings: the nil radical is divisible

Infrastructure for `FPFNoeth.P_19_of_P_38_of_not_P_11` (Faticoni, *FPF rings I: The Noetherian
case*, Comm. Algebra **13** (1985) 2119–2136, Theorem 2.4).  `R` is FPF and Noetherian on both
sides, `N` its largest nilpotent ideal; everything is left-handed.

* `isEssential_of_P_38` — **the nil radical is an essential left ideal** of a directly
  irreducible, non-semiprime ring that is FPF on both sides and Noetherian (the Faith–Page
  splitting theorem, C. Faith and S. Page, *FPF Ring Theory*, LMS LN 88 (1984), Theorem 5.1,
  specialised to a directly irreducible ring, with `A` the closure of `N` instead of `Z_r`).
* `mem_of_mul_mem_of_reg`, `mem_of_mul_mem_of_reg'` — regular elements are regular modulo `N`
  (Small's reduced-rank argument), one side each.
* `rAnn`, `exists_mul_ne_zero_mem_rAnn` — `r(N)` is an essential left ideal (Faticoni 1.1(b)).
* `exists_regMod_mul_mem` — `W ⊇ E` essential, `N W = 0`: `W ⧸ E` is `C(N)`-torsion.
* `isEssentialIn_map_mulRight` — `W c` is essential in `W` (Noetherian, `c` regular).
* `isEssentialIn_core` — **essential boundedness inside `W`** (Faticoni Cor. 2.2, without the
  quotient ring): the largest two-sided ideal in a left ideal `L` essential in `W` is essential
  in `W`.
* `exists_reg_mul_eq` — for regular `c` there is a regular `d` with `d W ⊆ W c`.
* `mem_range_of_overring` — the overring lemma (right FPF): an overring `O` of `R` in the
  classical quotient ring with `c O ⊆ R` (`c` regular) is `R`.
* `exists_eq_mul_of_overring` — `W ⊆ N` and `d W ⊆ W c` give `W ⊆ R c`.
* `isUnit_of_divisible` — `W = W c` with `r(W) ⊆ N` makes `c` a unit.
-/

namespace DartLean

namespace FPFNoeth

universe u

open MulOpposite NilRank

variable {R : Type u} [Ring R]

/-! ### The closure of `N` -/

section Clos

variable (N : Ideal R)

variable [N.IsTwoSided]

/-- The **closure** of `N`: the `x` with `{r | r x ∈ N}` essential. -/
def clos : Ideal R where
  carrier := {x | IsEssential (DartLean.PIRJohnson.lannRel N x)}
  zero_mem' := isEssential_top.mono fun r _ => PIRJohnson.mem_lannRel.mpr (by simp)
  add_mem' := fun {a b} ha hb => (essential_inf ha hb).mono fun r hr => PIRJohnson.mem_lannRel.mpr (by
    rw [mul_add]; exact N.add_mem (PIRJohnson.mem_lannRel.mp hr.1) (PIRJohnson.mem_lannRel.mp hr.2))
  smul_mem' := fun s x hx => (essential_comap (LinearMap.toSpanSingleton R R s) hx).mono
    fun r hr => PIRJohnson.mem_lannRel.mpr (by
      have := PIRJohnson.mem_lannRel.mp (show r * s ∈ DartLean.PIRJohnson.lannRel N x from by simpa using hr)
      rwa [smul_eq_mul, ← mul_assoc])

instance : (clos N).IsTwoSided :=
  ⟨fun {_} s hx => hx.mono fun r hr => PIRJohnson.mem_lannRel.mpr (by
    rw [← mul_assoc]; exact N.mul_mem_right s (PIRJohnson.mem_lannRel.mp hr))⟩

omit [N.IsTwoSided] in
theorem mem_clos_iff {x : R} : x ∈ clos N ↔ IsEssential (DartLean.PIRJohnson.lannRel N x) := Iff.rfl

omit [N.IsTwoSided] in
theorem le_clos : N ≤ clos N := fun _ hx =>
  isEssential_top.mono fun r _ => PIRJohnson.mem_lannRel.mpr (N.mul_mem_left r hx)

variable {N}

theorem exists_mul_mem_of_colon [IsNoetherianRing R]
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) {u x : R} (hu : u ≠ 0)
    (h : IsEssential (DartLean.PIRJohnson.lannRel N (u * x))) : ∃ g, g * u ≠ 0 ∧ g * u * x ∈ N := by
  by_cases hl : IsEssential (leftAnnihilator ({u} : Set R))
  · exact ⟨1, by simpa using hu, by simpa using N.mul_mem_right x (mem_of_isEssential hsemi hl)⟩
  · simp only [IsEssential, not_forall, not_not, exists_prop] at hl
    obtain ⟨K, hK, hKl⟩ := hl
    obtain ⟨g, ⟨hgc, hgK⟩, hg0⟩ := (Submodule.ne_bot_iff _).mp (h K hK)
    refine ⟨g, fun hgu => hg0 ?_, by rw [mul_assoc]; exact PIRJohnson.mem_lannRel.mp hgc⟩
    have : g ∈ leftAnnihilator ({u} : Set R) ⊓ K := ⟨by simpa using hgu, hgK⟩
    rwa [hKl, Submodule.mem_bot] at this

/-- `clos N` is **closed**: if `{r | r x ∈ clos N}` is essential, `x ∈ clos N`. -/
theorem mem_clos_of [IsNoetherianRing R] (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N)
    {x : R} (h : IsEssential (DartLean.PIRJohnson.lannRel (clos N) x)) : x ∈ clos N := by
  refine isEssential_of_forall_exists_mul fun y hy => ?_
  obtain ⟨K, hK0⟩ : ∃ K : Ideal R, K = Submodule.span R {y} := ⟨_, rfl⟩
  have hK : K ≠ ⊥ := by
    rw [hK0]; simpa [Submodule.span_singleton_eq_bot] using hy
  obtain ⟨z, ⟨hzc, hzK⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (h K hK)
  have hzK' : z ∈ Submodule.span R {y} := hK0 ▸ hzK
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzK'
  rw [smul_eq_mul] at hz0 hzc
  have hzc' : r * y * x ∈ clos N := PIRJohnson.mem_lannRel.mp hzc
  obtain ⟨g, hg0, hgN⟩ := exists_mul_mem_of_colon hsemi hz0 (by
    rw [mem_clos_iff] at hzc'; exact hzc')
  refine ⟨g * r, by rwa [← mul_assoc] at hg0, PIRJohnson.mem_lannRel.mpr ?_⟩
  simpa [mul_assoc] using hgN

end Clos

/-! ### D1: the nil radical is essential -/

/-- The left annihilator of a two-sided ideal is two-sided. -/
theorem isTwoSided_leftAnnihilator (A : Ideal R) [A.IsTwoSided] :
    (leftAnnihilator (A : Set R)).IsTwoSided :=
  ⟨fun {y} s hy x hx => by rw [mul_assoc]; exact hy _ (A.mul_mem_left s hx)⟩

/-- **The nil radical of a directly irreducible, non-semiprime, two-sided FPF, Noetherian ring
is an essential left ideal** (Faith–Page 5.1 specialised). -/
theorem isEssential_of_P_38 [IsNoetherianRing R] (h38 : P_38 R) (h79l : P_79.left R)
    (h79r : P_79.right R) {N : Ideal R} [N.IsTwoSided]
    (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) (hN0 : N ≠ ⊥) : IsEssential N := by
  classical
  set A := clos N with hA
  -- Step 1: `R ⧸ A ⊕ R ⧸ B` is faithful for a complement `B` of `A`.
  obtain ⟨B, hdisj, hess⟩ := exists_disjoint_sup_essential A
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ := FPFRegular.exists_sum_eq_one_of_faithful h79l A B
    (fun r hA' hB' => by
      have h1 := hA' 1; have h2 := hB' 1
      rw [mul_one] at h1 h2
      exact (Submodule.disjoint_def.mp hdisj) r h1 h2)
  have hz₂A : ∀ i, z₂ i ∈ A := fun i => mem_clos_of hsemi (hess.mono (sup_le
    (fun a ha => PIRJohnson.mem_lannRel.mpr (A.mul_mem_right _ ha))
    (fun b hb => PIRJohnson.mem_lannRel.mpr (by rw [hz₂ i b hb]; exact A.zero_mem))))
  set a := ∑ i, s₂ i * z₂ i with ha_def
  set a' := ∑ i, s₁ i * z₁ i with ha'_def
  have haA : a ∈ A := A.sum_mem fun i _ => A.mul_mem_left _ (hz₂A i)
  have ha' : ∀ x ∈ A, x * a' = 0 := fun x hx => by
    rw [ha'_def, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← mul_assoc]; exact hz₁ i _ (A.mul_mem_right _ hx)
  have h1 : a' + a = 1 := by rw [← hsum, Finset.sum_add_distrib]
  have hxa : ∀ x ∈ A, x * a = x := fun x hx => by
    have := congrArg (x * ·) h1
    simp only [mul_add, mul_one, ha' x hx, zero_add] at this
    exact this
  -- Step 2: `A ∩ ℓ(A) = 0`, and right FPF splits `R = ℓ(A) + ℓ(ℓ(A))`.
  set L := leftAnnihilator (A : Set R) with hL
  have hL2 : L.IsTwoSided := isTwoSided_leftAnnihilator A
  set LL := leftAnnihilator (L : Set R) with hLL
  have hLL2 : LL.IsTwoSided := isTwoSided_leftAnnihilator L
  have hAL : ∀ x, x ∈ A → x ∈ L → x = 0 := fun x hx hxL => by
    rw [← hxa x hx]; exact hxL a haA
  obtain ⟨m, t₁, y₁, t₂, y₂, hy₁, hy₂, hsum'⟩ := FPFRegular.exists_sum_eq_one_of_faithful
    (R := Rᵐᵒᵖ) h79r (PIROre.opIdeal A) (PIROre.opIdeal L) (fun r hA' hB' => by
      have h1 := hA' 1; have h2 := hB' 1
      rw [mul_one] at h1 h2
      exact unop_injective (hAL _ h1 h2))
  have hy₁L : ∀ i, unop (y₁ i) ∈ L := fun i x hx => by
    have := hy₁ i (op x) hx
    simpa using congrArg unop this
  have hy₂LL : ∀ i, unop (y₂ i) ∈ LL := fun i x hx => by
    have := hy₂ i (op x) hx
    simpa using congrArg unop this
  set f := ∑ i, unop (y₁ i) * unop (t₁ i) with hf_def
  set g := ∑ i, unop (y₂ i) * unop (t₂ i) with hg_def
  have hfL : f ∈ L := L.sum_mem fun i _ => hL2.mul_mem_of_left _ (hy₁L i)
  have hgLL : g ∈ LL := LL.sum_mem fun i _ => hLL2.mul_mem_of_left _ (hy₂LL i)
  have hfg : f + g = 1 := by
    have := congrArg unop hsum'
    simp only [Finset.unop_sum, unop_add, unop_mul, unop_one] at this
    rw [← this, Finset.sum_add_distrib]
  -- Step 3: `ℓ(ℓ(A)) ∩ ℓ(A) = 0`, so `g` is a central idempotent.
  have hY : ∀ y, y ∈ LL → y ∈ L → y = 0 := fun y hyLL hyL => by
    have hyN : y ∈ N := hsemi y fun r => by
      rw [mul_assoc, hyLL _ (L.mul_mem_left r hyL)]; exact N.zero_mem
    exact hAL y (le_clos N hyN) hyL
  have hcomm : ∀ x : R, g * x = x * g := fun x => by
    have e1 : x = x * f + x * g := by rw [← mul_add, hfg, mul_one]
    have e2 : x = f * x + g * x := by rw [← add_mul, hfg, one_mul]
    have hD : x * g - g * x = f * x - x * f := by
      have : x * f + x * g = f * x + g * x := e1.symm.trans e2
      rw [sub_eq_sub_iff_add_eq_add, add_comm (x * g)]
      exact this
    have h0 := hY (x * g - g * x) (LL.sub_mem (LL.mul_mem_left x hgLL)
      (hLL2.mul_mem_of_left x hgLL)) (by
        rw [hD]; exact L.sub_mem (hL2.mul_mem_of_left x hfL) (L.mul_mem_left x hfL))
    exact (sub_eq_zero.mp h0).symm
  have hidem : IsIdempotentElem g := by
    have hgf : g * f = 0 := hY _ (hLL2.mul_mem_of_left f hgLL) (L.mul_mem_left g hfL)
    have : g = g * f + g * g := by rw [← mul_add, hfg, mul_one]
    rw [hgf, zero_add] at this
    exact this.symm
  rcases h38 g hidem hcomm with hg0 | hg1
  · -- `g = 0`: then `1 ∈ ℓ(A)`, so `A = 0` and `N = 0`.
    exfalso
    rw [hg0, add_zero] at hfg
    refine hN0 (eq_bot_iff.mpr fun x hx => ?_)
    have := hfL x (le_clos N hx)
    rw [hfg, one_mul] at this
    exact (Submodule.mem_bot R).mpr this
  -- `g = 1`: `ℓ(A) = 0`, so `A = R a` is a faithful left module; left FPF makes it `R`.
  have hL0 : ∀ y ∈ L, y = 0 := fun y hy => by
    have := hgLL y hy
    rwa [hg1, one_mul] at this
  have hfin : Module.Finite R A := inferInstance
  have hfaith : FaithfulSMul R A := ⟨fun {r₁ r₂} h => by
    refine sub_eq_zero.mp (hL0 _ fun x hx => ?_)
    have := congrArg Subtype.val (h ⟨x, hx⟩)
    simp only [Submodule.coe_smul, smul_eq_mul] at this
    rw [sub_mul, this, sub_self]⟩
  obtain ⟨k, F, hF⟩ := h79l A hfin hfaith
  obtain ⟨v, hv⟩ := hF 1
  have hsum1 : (1 : R) = ∑ j, F (Pi.single j (v j)) := by
    rw [← hv, ← map_sum]; congr 1; exact (Finset.univ_sum_single v).symm
  have h1A : (1 : R) ∈ A := by
    rw [hsum1]
    refine A.sum_mem fun j _ => ?_
    have hvj : v j = (v j : R) • (⟨a, haA⟩ : A) := Subtype.ext (by
      simp only [Submodule.coe_smul, smul_eq_mul]; exact (hxa _ (v j).property).symm)
    rw [hvj, Pi.single_smul', map_smul, smul_eq_mul]
    exact Ideal.IsTwoSided.mul_mem_of_left _ (v j).property
  have := (mem_clos_iff N).mp h1A
  exact this.mono fun r hr => by simpa using PIRJohnson.mem_lannRel.mp hr


/-! ### Regular elements are regular modulo `N` (one side) -/

/-- In a left Noetherian ring with `N` nilpotent and `R ⧸ N` semiprime, a regular `s` is left
regular modulo `N`: `s y ∈ N ⟹ y ∈ N`.  (Small's argument: `R s ≅ R`, so `R ⧸ R s` has reduced
rank `0` and is `C(N)`-torsion; `c = a s` with `c ∈ C(N)`.) -/
theorem mem_of_mul_mem_of_reg [IsNoetherianRing R] {N : Ideal R} [N.IsTwoSided] {K : ℕ}
    (hK : N ^ K = ⊥) (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) {s : R}
    (hs : s ∈ nonZeroDivisors R) {y : R} (hy : s * y ∈ N) : y ∈ N := by
  have hN := NilRank.hyp_of_semiprime hsemi
  have hs' : ∀ x : R, x * s = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hs).2
  have h1 := NilRank.rho_add (X := R) hN hK (Ideal.span {s})
  have h2 : NilRank.rho N K (Ideal.span {s} : Submodule R R) = NilRank.rho N K R :=
    (NilRank.rho_congr (linearEquivSpanSingleton hs')).symm
  have h3 : NilRank.rk N K (Ideal.span {s}) ⊤ = 0 := by
    rw [NilRank.rk_top_eq_rho]; omega
  obtain ⟨c, hc, hcr⟩ := (NilRank.rk_eq_zero_iff hN K (Ideal.span {s}) ⊤ le_top
    ((NilRank.npow_eq_bot hK ⊤).le.trans bot_le)).mp h3 1 Submodule.mem_top
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (by simpa using hcr)
  refine hc.1 y ?_
  rw [← ha, mul_assoc]
  exact N.mul_mem_left a hy

/-- The right-handed half, from `Rᵐᵒᵖ`: a regular `s` with `y s ∈ N` forces `y ∈ N`. -/
theorem mem_of_mul_mem_of_reg' (hrn : IsNoetherianRing Rᵐᵒᵖ) {N : Ideal R} [N.IsTwoSided]
    {K : ℕ} (hK : N ^ K = ⊥) (hsemi : ∀ x : R, (∀ r, x * r * x ∈ N) → x ∈ N) {s : R}
    (hs : s ∈ nonZeroDivisors R) {y : R} (hy : y * s ∈ N) : y ∈ N := by
  have : IsNoetherianRing Rᵐᵒᵖ := hrn
  have hs' : op s ∈ nonZeroDivisors Rᵐᵒᵖ := by
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).2 x.unop (by
        simpa using congrArg unop hx))
    · exact unop_injective ((mem_nonZeroDivisors_iff.mp hs).1 x.unop (by
        simpa using congrArg unop hx))
  exact mem_of_mul_mem_of_reg (R := Rᵐᵒᵖ) (N := PIROre.opIdeal N) (opIdeal_pow_eq_bot hK)
    (semiprime_opIdeal hsemi) hs' (y := op y) (by simpa [PIROre.mem_opIdeal] using hy)

/-! ### The right annihilator of `N` -/

/-- `r(N) = {x | N x = 0}`, a two-sided ideal. -/
def rAnn (N : Ideal R) [N.IsTwoSided] : Ideal R where
  carrier := {x | ∀ n ∈ N, n * x = 0}
  zero_mem' := fun n _ => mul_zero n
  add_mem' := fun ha hb n hn => by rw [mul_add, ha n hn, hb n hn, add_zero]
  smul_mem' := fun s x hx n hn => by
    rw [smul_eq_mul, ← mul_assoc]; exact hx _ (Ideal.IsTwoSided.mul_mem_of_left s hn)

instance (N : Ideal R) [N.IsTwoSided] : (rAnn N).IsTwoSided :=
  ⟨fun {x} s hx n hn => by rw [← mul_assoc, hx n hn, zero_mul]⟩

theorem mem_rAnn {N : Ideal R} [N.IsTwoSided] {x : R} : x ∈ rAnn N ↔ ∀ n ∈ N, n * x = 0 :=
  Iff.rfl

/-- **Faticoni 1.1(b)**: the right annihilator of a nilpotent ideal is an essential left ideal. -/
theorem exists_mul_ne_zero_mem_rAnn {N : Ideal R} [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥)
    {y : R} (hy : y ≠ 0) : ∃ t, t * y ≠ 0 ∧ t * y ∈ rAnn N := by
  classical
  have hex : ∃ j, ∀ t ∈ N ^ j, t * y = 0 :=
    ⟨K, fun t ht => by rw [hK, Submodule.mem_bot R] at ht; simp [ht]⟩
  have hj : ∀ t ∈ N ^ Nat.find hex, t * y = 0 := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    have := hj 1 (by rw [h0, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    exact hy (by simpa using this)
  obtain ⟨j, hjj⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hnot := Nat.find_min hex (show j < Nat.find hex by omega)
  push Not at hnot
  obtain ⟨t, ht, hty⟩ := hnot
  refine ⟨t, hty, fun n hn => ?_⟩
  rw [← mul_assoc]
  refine hj _ ?_
  rw [hjj, Nat.succ_eq_add_one]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact (Submodule.pow_one N).ge (N.mul_mem_right t hn)
  · exact (Submodule.pow_succ' N hjpos.ne').ge (Submodule.mul_mem_mul hn ht)

/-! ### Torsion, common left multiples -/

/-- **Torsion**: if `W` is killed by `N` on the left and `E` is essential in `W`, every `w ∈ W`
has `c w ∈ E` for some `c ∈ C(N)` (Goldie's theorem for `R ⧸ N`, lifted: `NilRank.Hyp`). -/
theorem exists_regMod_mul_mem {N : Ideal R} [N.IsTwoSided] (hN : NilRank.Hyp N) {W E : Ideal R}
    (hNW : ∀ n ∈ N, ∀ w ∈ W, n * w = 0) (hEW : IsEssentialIn E W) {w : R} (hw : w ∈ W) :
    ∃ c, NilRank.IsRegMod N c ∧ c * w ∈ E := by
  set L := DartLean.PIRJohnson.lannRel E w
  have hNL : N ≤ L := fun n hn => PIRJohnson.mem_lannRel.mpr (by rw [hNW n hn w hw]; exact E.zero_mem)
  obtain ⟨c, hcL, hc⟩ := hN.goldie L hNL fun B _ hLB b hb => by
    by_contra hbN
    have hbw : b * w ≠ 0 := fun h0 => hbN (hLB ⟨PIRJohnson.mem_lannRel.mpr (by rw [h0]; exact E.zero_mem), hb⟩)
    have hK0 : Submodule.span R {b * w} ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hbw
    have hKW : Submodule.span R {b * w} ≤ W :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (W.mul_mem_left b hw)
    obtain ⟨z, ⟨hzE, hzK⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hEW.2 _ hKW hK0)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzK
    rw [smul_eq_mul, ← mul_assoc] at hzE hz0
    have hrb : r * b ∈ N := hLB ⟨PIRJohnson.mem_lannRel.mpr hzE, B.mul_mem_left r hb⟩
    exact hz0 (hNW _ hrb w hw)
  exact ⟨c, hc, PIRJohnson.mem_lannRel.mp hcL⟩

section Ore

variable [OreLocalization.OreSet (nonZeroDivisors R)]

/-- Two regular elements have a common regular left multiple. -/
theorem exists_common_left {d₁ d₂ : R} (h₁ : d₁ ∈ nonZeroDivisors R)
    (h₂ : d₂ ∈ nonZeroDivisors R) :
    ∃ d ∈ nonZeroDivisors R, ∃ u v : R, d = u * d₁ ∧ d = v * d₂ := by
  have hore := OreLocalization.ore_eq d₁ ⟨d₂, h₂⟩
  refine ⟨(OreLocalization.oreDenom d₁ ⟨d₂, h₂⟩ : R) * d₁,
    Submonoid.mul_mem _ (OreLocalization.oreDenom d₁ ⟨d₂, h₂⟩).property h₁, _, _, rfl, hore⟩

/-- `{x | d x ∈ B for some regular d}` is closed under addition. -/
theorem exists_reg_mul_mem_add {B : Ideal R} {x y : R}
    (hx : ∃ d ∈ nonZeroDivisors R, d * x ∈ B) (hy : ∃ d ∈ nonZeroDivisors R, d * y ∈ B) :
    ∃ d ∈ nonZeroDivisors R, d * (x + y) ∈ B := by
  obtain ⟨d₁, h₁, hx⟩ := hx
  obtain ⟨d₂, h₂, hy⟩ := hy
  obtain ⟨d, hd, u, v, hu, hv⟩ := exists_common_left h₁ h₂
  refine ⟨d, hd, ?_⟩
  have e : d * (x + y) = u * (d₁ * x) + v * (d₂ * y) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hu, ← hv]
  rw [e]
  exact B.add_mem (B.mul_mem_left _ hx) (B.mul_mem_left _ hy)

theorem exists_reg_mul_mem_sum {B : Ideal R} {ι : Type*} (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, ∃ d ∈ nonZeroDivisors R, d * x i ∈ B) :
    ∃ d ∈ nonZeroDivisors R, d * ∑ i ∈ s, x i ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Submonoid.one_mem _, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact exists_reg_mul_mem_add (hx a (Finset.mem_insert_self a s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

/-- A common regular left multiple for finitely many elements. -/
theorem exists_reg_mul_mem_forall {B : Ideal R} {ι : Type*} (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, ∃ d ∈ nonZeroDivisors R, d * x i ∈ B) :
    ∃ d ∈ nonZeroDivisors R, ∀ i ∈ s, d * x i ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Submonoid.one_mem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d₁, h₁, hd₁⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨d₂, h₂, hd₂⟩ := hx a (Finset.mem_insert_self a s)
    obtain ⟨d, hd, u, v, hu, hv⟩ := exists_common_left h₁ h₂
    refine ⟨d, hd, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hv, mul_assoc]; exact B.mul_mem_left _ hd₂
    · rw [hu, mul_assoc]; exact B.mul_mem_left _ (hd₁ i hi)

end Ore

/-! ### `W c` is essential in `W` -/

/-- `I c = {x c | x ∈ I}`, a left ideal. -/
abbrev rmul (c : R) (I : Ideal R) : Ideal R := Submodule.map (LinearMap.toSpanSingleton R R c) I

theorem mem_rmul {c : R} {I : Ideal R} {y : R} : y ∈ rmul c I ↔ ∃ x ∈ I, x * c = y := by
  simp [rmul, LinearMap.toSpanSingleton_apply]

/-- For a two-sided `W` in a left Noetherian ring and regular `c`, `W c` is essential in `W`:
otherwise `U ⊕ U c ⊕ U c² ⊕ ⋯` would be an infinite direct sum inside `W`. -/
theorem isEssentialIn_map_mulRight [IsNoetherianRing R] (W : Ideal R) [W.IsTwoSided] {c : R}
    (hc : c ∈ nonZeroDivisors R) :
    IsEssentialIn (rmul c W) W := by
  set Wc := rmul c W with hWc
  have hmemWc : ∀ w ∈ W, w * c ∈ Wc := fun w hw => mem_rmul.mpr ⟨w, hw, rfl⟩
  have hWcW : Wc ≤ W := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hy
    exact Ideal.IsTwoSided.mul_mem_of_left c hw
  refine ⟨hWcW, fun U hUW hU0 hcon => ?_⟩
  have hdisj : ∀ x, x ∈ U → x ∈ Wc → x = 0 := fun x hxU hxWc => by
    have : x ∈ Wc ⊓ U := ⟨hxWc, hxU⟩
    rwa [hcon, Submodule.mem_bot] at this
  let S : ℕ → Ideal R := fun k => Nat.rec U (fun _ T => U ⊔ rmul c T) k
  have hS0 : S 0 = U := rfl
  have hSs : ∀ k, S (k + 1) = U ⊔ rmul c (S k) := fun _ => rfl
  have hSW : ∀ k, S k ≤ W := by
    intro k
    induction k with
    | zero => exact hUW
    | succ k ih =>
      rw [hSs]
      refine sup_le hUW fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hy
      exact Ideal.IsTwoSided.mul_mem_of_left c (ih hw)
  have hmono : Monotone S := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k with
    | zero => exact le_sup_left
    | succ k ih => rw [hSs (k + 1), hSs k]; exact sup_le_sup_left (Submodule.map_mono ih) _
  have hUc : ∀ k, ∀ u ∈ U, u * c ^ k ∈ S k := by
    intro k
    induction k with
    | zero => intro u hu; rw [pow_zero, mul_one]; exact hu
    | succ k ih =>
      intro u hu
      rw [hSs, pow_succ, ← mul_assoc]
      exact Submodule.mem_sup_right (mem_rmul.mpr ⟨_, ih u hu, rfl⟩)
  have hcancel : ∀ x y : R, x * c = y * c → x = y := fun x y h =>
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hc).2 _ (by rw [sub_mul, h, sub_self]))
  have hP : ∀ k, ∀ u ∈ U, u * c ^ (k + 1) ∈ S k → u * c ^ (k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      intro u hu h
      rw [zero_add, pow_one] at h ⊢
      exact hdisj _ h (hmemWc u (hUW hu))
    | succ k ih =>
      intro u hu h
      rw [hSs] at h
      obtain ⟨u₀, hu₀, z, hz, hsum⟩ := Submodule.mem_sup.mp h
      obtain ⟨s, hs, rfl⟩ := mem_rmul.mp hz
      have hu₀0 : u₀ = 0 := by
        refine hdisj u₀ hu₀ ?_
        have : u₀ = (u * c ^ (k + 1) - s) * c := by
          rw [sub_mul, mul_assoc, ← pow_succ, ← hsum]; abel
        rw [this]
        exact hmemWc _ (W.sub_mem (Ideal.IsTwoSided.mul_mem_of_left _ (hUW hu)) (hSW k hs))
      rw [hu₀0, zero_add, pow_succ, ← mul_assoc] at hsum
      have hs' : u * c ^ (k + 1) = s := hcancel _ _ hsum.symm
      rw [pow_succ, ← mul_assoc, ih u hu (hs' ▸ hs), zero_mul]
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    ⟨S, hmono⟩
  refine hU0 (eq_bot_iff.mpr fun u hu => ?_)
  have h1 : u * c ^ (n + 1) ∈ S n := by
    have := hUc (n + 1) u hu
    have hnn : S n = S (n + 1) := hn (n + 1) (Nat.le_succ n)
    rwa [← hnn] at this
  have h2 := hP n u hu h1
  have hreg : c ^ (n + 1) ∈ nonZeroDivisors R := pow_mem hc _
  exact (Submodule.mem_bot R).mpr ((mem_nonZeroDivisors_iff.mp hreg).2 _ h2)


/-! ### The core of a left ideal, and the divisibility bound -/

/-- The **core** of a left ideal `L`: the largest two-sided ideal inside `L`. -/
def core (L : Ideal R) : Ideal R where
  carrier := {x | ∀ a b, a * x * b ∈ L}
  zero_mem' := fun a b => by simp
  add_mem' := fun ha hb a b => by rw [mul_add, add_mul]; exact L.add_mem (ha a b) (hb a b)
  smul_mem' := fun s x hx a b => by rw [smul_eq_mul, ← mul_assoc a]; exact hx _ _

instance (L : Ideal R) : (core L).IsTwoSided :=
  ⟨fun {x} s hx a b => by simpa [mul_assoc] using hx a (s * b)⟩

theorem core_le (L : Ideal R) : core L ≤ L := fun x hx => by simpa using hx 1 1

/-- **Faticoni, Corollary 2.2 (essential boundedness), done inside `R`**: if `W` is a two-sided
ideal killed on the left by `N`, then for every left ideal `L` essential in `W`, the core of `L`
is still essential in `W`.  A complement `M'` of the core inside `L` has zero core, so `R ⧸ M'`
is faithful and (left FPF) `1 = ∑ rⱼ zⱼ` with `M' zⱼ = 0`; for `m ∈ M'` each `m rⱼ ∈ W` has a
regular left multiple in `core L ⊕ M'`, which `zⱼ` pushes into the core, so `m = 0`. -/
theorem isEssentialIn_core [IsNoetherianRing R] [OreLocalization.OreSet (nonZeroDivisors R)]
    (h79l : P_79.left R) {N : Ideal R} [N.IsTwoSided] (hN : NilRank.Hyp N)
    (hreg : ∀ c, NilRank.IsRegMod N c → c ∈ nonZeroDivisors R) {W L : Ideal R} [W.IsTwoSided]
    (hNW : ∀ n ∈ N, ∀ w ∈ W, n * w = 0) (hLW : IsEssentialIn L W) :
    IsEssentialIn (core L) W := by
  classical
  set B := core L with hB
  have hBL : B ≤ L := core_le L
  obtain ⟨M'', -, hmax⟩ := exists_maximal_disjoint_of_le (a := ⊥) (b := B) (by simp)
  have hess : IsEssential (B ⊔ M'') := isEssential_sup_of_maximal_disjoint hmax
  have hdisj : Disjoint B M'' := hmax.1
  set M' : Ideal R := M'' ⊓ L with hM'
  have hEL : IsEssentialIn (B ⊔ M') L := by
    refine ⟨sup_le hBL inf_le_right, fun K hKL hK0 => ?_⟩
    have e : (B ⊔ M') ⊓ K = (B ⊔ M'') ⊓ K := by
      rw [hM', ← sup_inf_assoc_of_le M'' hBL, inf_assoc, inf_eq_right.mpr hKL]
    rw [e]; exact hess K hK0
  have hEW : IsEssentialIn (B ⊔ M') W := hEL.trans hLW
  have hM'0 : M' = ⊥ := by
    obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ := FPFRegular.exists_sum_eq_one_of_faithful h79l
      M' M' (fun r hr _ => by
        have hrB : r ∈ B := fun a b => by
          rw [mul_assoc]; exact (Submodule.mem_inf.mp (M'.mul_mem_left a (hr b))).2
        have h1 : r ∈ M' := by simpa using hr 1
        have hrM : r ∈ M'' := (Submodule.mem_inf.mp h1).1
        exact (Submodule.disjoint_def.mp hdisj) r hrB hrM)
    have hterm : ∀ m ∈ M', ∀ s z : R, (∀ l ∈ M', l * z = 0) →
        ∃ d ∈ nonZeroDivisors R, d * (m * s * z) ∈ B := by
      intro m hm s z hz
      have hmsW : m * s ∈ W :=
        Ideal.IsTwoSided.mul_mem_of_left s (hLW.le (Submodule.mem_inf.mp hm).2)
      obtain ⟨c, hc, hcE⟩ := exists_regMod_mul_mem hN hNW hEW hmsW
      obtain ⟨b, hb, m'', hm'', he⟩ := Submodule.mem_sup.mp hcE
      refine ⟨c, hreg c hc, ?_⟩
      have : c * (m * s * z) = b * z := by
        calc c * (m * s * z) = (c * (m * s)) * z := by simp only [mul_assoc]
          _ = b * z := by rw [← he, add_mul, hz m'' hm'', add_zero]
      rw [this]
      exact Ideal.IsTwoSided.mul_mem_of_left z hb
    refine eq_bot_iff.mpr fun m hm => ?_
    have hm1 : m = ∑ i, (m * s₁ i * z₁ i + m * s₂ i * z₂ i) := by
      conv_lhs => rw [← mul_one m, ← hsum]
      rw [Finset.mul_sum]
      simp only [mul_add, mul_assoc]
    obtain ⟨d, hd, hdB⟩ := exists_reg_mul_mem_sum Finset.univ
      (fun i => m * s₁ i * z₁ i + m * s₂ i * z₂ i) fun i _ =>
        exists_reg_mul_mem_add (hterm m hm _ _ (hz₁ i)) (hterm m hm _ _ (hz₂ i))
    rw [← hm1] at hdB
    have hdM : d * m ∈ M'' := (Submodule.mem_inf.mp (M'.mul_mem_left d hm)).1
    have h0 : d * m = 0 := (Submodule.disjoint_def.mp hdisj) _ hdB hdM
    exact (Submodule.mem_bot R).mpr ((mem_nonZeroDivisors_iff.mp hd).1 m h0)
  rw [hM'0, sup_bot_eq] at hEW
  exact hEW

/-- **The divisibility bound**: for `W` two-sided, killed on the left by `N`, and `c` regular,
some regular `d` has `d W ⊆ W c`. -/
theorem exists_reg_mul_eq [IsNoetherianRing R] (hrn : IsNoetherianRing Rᵐᵒᵖ)
    [OreLocalization.OreSet (nonZeroDivisors R)] (h79l : P_79.left R) {N : Ideal R}
    [N.IsTwoSided] (hN : NilRank.Hyp N)
    (hreg : ∀ c, NilRank.IsRegMod N c → c ∈ nonZeroDivisors R) {W : Ideal R} [W.IsTwoSided]
    (hNW : ∀ n ∈ N, ∀ w ∈ W, n * w = 0) {c : R} (hc : c ∈ nonZeroDivisors R) :
    ∃ d ∈ nonZeroDivisors R, ∀ w ∈ W, ∃ y ∈ W, d * w = y * c := by
  classical
  have : IsNoetherianRing Rᵐᵒᵖ := hrn
  have hB := isEssentialIn_core h79l hN hreg hNW (isEssentialIn_map_mulRight W hc)
  set B := core (rmul c W)
  obtain ⟨s, hs⟩ : (PIROre.opIdeal W).FG := IsNoetherian.noetherian _
  have hsW : ∀ a ∈ s, unop a ∈ W := fun a ha => by
    have : a ∈ PIROre.opIdeal W := hs ▸ Submodule.subset_span ha
    exact this
  obtain ⟨d, hd, hdB⟩ := exists_reg_mul_mem_forall (B := B) s (fun a => unop a) fun a ha => by
    obtain ⟨c', hc', h⟩ := exists_regMod_mul_mem hN hNW hB (hsW a ha)
    exact ⟨c', hreg c' hc', h⟩
  have hall : ∀ w ∈ W, d * w ∈ B := by
    intro w hw
    have hw' : op w ∈ Submodule.span Rᵐᵒᵖ (s : Set Rᵐᵒᵖ) := by
      change op w ∈ Ideal.span (s : Set Rᵐᵒᵖ); rw [hs]; exact hw
    refine Submodule.span_induction (p := fun z _ => d * unop z ∈ B) (fun a ha => hdB a ha)
      (by simp) (fun x y _ _ hx hy => by rw [unop_add, mul_add]; exact B.add_mem hx hy)
      (fun r x _ hx => ?_) hw'
    rw [smul_eq_mul, unop_mul, ← mul_assoc]
    exact Ideal.IsTwoSided.mul_mem_of_left _ hx
  refine ⟨d, hd, fun w hw => ?_⟩
  obtain ⟨y, hy, hyc⟩ := mem_rmul.mp (core_le _ (hall w hw))
  exact ⟨y, hy, hyc.symm⟩


/-! ### The overring argument (right FPF) in the classical quotient ring -/

section Quot

variable [OreLocalization.OreSet (nonZeroDivisors R)]

local notation "Q" => OreLocalization (nonZeroDivisors R) R
local notation "ι" => (GoldieQuotient.ι : R →+* OreLocalization (nonZeroDivisors R) R)

/-- **Right-linear maps out of a right ideal containing a regular element are left
multiplications** by elements of `Q` (given the right Ore condition). -/
theorem exists_mul_eq_of_linearMap'
    (hore : ∀ (x : R) {s : R}, s ∈ nonZeroDivisors R → ∃ u ∈ nonZeroDivisors R, ∃ v : R,
      x * u = s * v)
    (J : Ideal Rᵐᵒᵖ) {c : R} (hcJ : op c ∈ J) (hc : c ∈ nonZeroDivisors R)
    (g : J →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) :
    ∃ p : Q, ∀ y : J, p * ι (y : Rᵐᵒᵖ).unop = ι (g y).unop := by
  have hu : IsUnit (ι c) := GoldieQuotient.isUnit_ι ⟨c, hc⟩
  refine ⟨ι (g ⟨op c, hcJ⟩).unop * ↑hu.unit⁻¹, fun y => ?_⟩
  obtain ⟨u, hu', v, huv⟩ := hore (y : Rᵐᵒᵖ).unop hc
  have hu2 : IsUnit (ι u) := GoldieQuotient.isUnit_ι ⟨u, hu'⟩
  refine hu2.mul_right_cancel ?_
  have hyuv : op u • y = op v • (⟨op c, hcJ⟩ : J) := Subtype.ext (by
    apply unop_injective; simpa using huv)
  have hg := congrArg (fun z : Rᵐᵒᵖ => z.unop) (congrArg g hyuv)
  simp only [map_smul, smul_eq_mul, unop_mul, unop_op] at hg
  rw [mul_assoc, ← map_mul, huv, map_mul, ← mul_assoc, mul_assoc _ _ (ι c),
    IsUnit.val_inv_mul, mul_one, ← map_mul, ← hg, map_mul]

/-- **Right FPF**: for a right ideal `X` containing a regular element, `1 ∈ X*·X` with
`X* = {p ∈ Q | p X ⊆ R}`. -/
theorem one_mem_trace' [IsNoetherianRing Rᵐᵒᵖ] (hfpf : P_79.{u}.right R)
    (hore : ∀ (x : R) {s : R}, s ∈ nonZeroDivisors R → ∃ u ∈ nonZeroDivisors R, ∃ v : R,
      x * u = s * v)
    (X : Set R) (h0 : (0 : R) ∈ X)
    (hadd : ∀ a b, a ∈ X → b ∈ X → a + b ∈ X) (hmul : ∀ a t, a ∈ X → a * t ∈ X) {c : R}
    (hcX : c ∈ X) (hc : c ∈ nonZeroDivisors R) :
    (1 : Q) ∈ AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y ∈ X, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ X, z = p * ι y} := by
  set J := FPFNoetherianPrime.rightIdealOf X h0 hadd hmul
  have hcJ : op c ∈ J := hcX
  have hfin : Module.Finite Rᵐᵒᵖ J := inferInstance
  have hfaith : FaithfulSMul Rᵐᵒᵖ J := ⟨fun {a b} h => by
    have := congrArg (fun z : J => (z : Rᵐᵒᵖ).unop) (h ⟨op c, hcJ⟩)
    simp only [Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op] at this
    exact unop_injective ((mem_nonZeroDivisors_iff.mp hc).1 _ (by rw [mul_sub, this, sub_self])
      |> sub_eq_zero.mp)⟩
  obtain ⟨n, f, hf⟩ := hfpf J hfin hfaith
  obtain ⟨v, hv⟩ := hf 1
  have hsum : (1 : Rᵐᵒᵖ) = ∑ k, f (Pi.single k (v k)) := by
    rw [← hv, ← map_sum]; congr 1; exact (Finset.univ_sum_single v).symm
  choose p hp using fun k => exists_mul_eq_of_linearMap' hore J hcJ hc
    (f ∘ₗ LinearMap.single Rᵐᵒᵖ (fun _ => J) k)
  have h1 : (1 : Q) = ∑ k, p k * ι (v k : Rᵐᵒᵖ).unop := by
    have := congrArg (fun z : Rᵐᵒᵖ => ι z.unop) hsum
    simp only [unop_one, map_one, Finset.unop_sum, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hp k (v k)]
    rfl
  rw [h1]
  exact AddSubgroup.sum_mem _ fun k _ => AddSubgroup.subset_closure
    ⟨p k, fun y hy => ⟨_, (hp k ⟨op y, hy⟩).symm⟩, (v k : Rᵐᵒᵖ).unop, (v k).property, rfl⟩

/-- **The overring lemma** (Faith–Page 4.4, Faticoni Thm 2.4): under right FPF, a subring `O`
of `Q` containing `R`, closed under right multiplication by `R`, with `c O ⊆ R` for a regular
`c` (so `O` is a finitely generated right `R`-module), is `R`. -/
theorem mem_range_of_overring [IsNoetherianRing Rᵐᵒᵖ] (hfpf : P_79.{u}.right R)
    (hore : ∀ (x : R) {s : R}, s ∈ nonZeroDivisors R → ∃ u ∈ nonZeroDivisors R, ∃ v : R,
      x * u = s * v)
    (O : Set Q) (h0 : (0 : Q) ∈ O) (h1 : (1 : Q) ∈ O) (hadd : ∀ q ∈ O, ∀ q' ∈ O, q + q' ∈ O)
    (hmul : ∀ q ∈ O, ∀ q' ∈ O, q * q' ∈ O) (hι : ∀ q ∈ O, ∀ t : R, q * ι t ∈ O) {c : R}
    (hc : c ∈ nonZeroDivisors R) (hcO : ∀ q ∈ O, ι c * q ∈ Set.range ι) :
    ∀ q ∈ O, q ∈ Set.range ι := by
  let X : Set R := {r | ∃ q ∈ O, ι r = ι c * q}
  have h0X : (0 : R) ∈ X := ⟨0, h0, by simp⟩
  have haddX : ∀ a b, a ∈ X → b ∈ X → a + b ∈ X := by
    rintro a b ⟨q, hq, ha⟩ ⟨q', hq', hb⟩
    exact ⟨q + q', hadd q hq q' hq', by rw [map_add, ha, hb, mul_add]⟩
  have hmulX : ∀ a t, a ∈ X → a * t ∈ X := by
    rintro a t ⟨q, hq, ha⟩
    exact ⟨q * ι t, hι q hq t, by rw [map_mul, ha, mul_assoc]⟩
  have htr := one_mem_trace' hfpf hore X h0X haddX hmulX (c := c) ⟨1, h1, by simp⟩ hc
  intro q hq
  let K : AddSubgroup Q := ((RingHom.range ι).toAddSubgroup).comap (AddMonoidHom.mulRight q)
  have hle : AddSubgroup.closure {z : Q | ∃ p : Q,
      (∀ y ∈ X, p * ι y ∈ Set.range ι) ∧ ∃ y ∈ X, z = p * ι y} ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨p, hp, y, ⟨qy, hqy, hy⟩, rfl⟩
    obtain ⟨y', hy'⟩ := hcO _ (hmul qy hqy q hq)
    obtain ⟨r, hr⟩ := hp y' ⟨qy * q, hmul qy hqy q hq, hy'⟩
    change p * ι y * q ∈ RingHom.range ι
    rw [hy, mul_assoc p, mul_assoc (ι c), ← hy', ← hr]
    exact ⟨r, rfl⟩
  have := hle htr
  change 1 * q ∈ RingHom.range ι at this
  rwa [one_mul] at this

/-- An additive subgroup generated by a set closed under products (up to the subgroup) is closed
under products. -/
theorem mul_mem_closure {G : Set Q}
    (hG : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ AddSubgroup.closure G) {x y : Q}
    (hx : x ∈ AddSubgroup.closure G) (hy : y ∈ AddSubgroup.closure G) :
    x * y ∈ AddSubgroup.closure G := by
  induction hy using AddSubgroup.closure_induction with
  | mem b hb =>
    induction hx using AddSubgroup.closure_induction with
    | mem a ha => exact hG a ha b hb
    | zero => simp
    | add a a' _ _ ha ha' => rw [add_mul]; exact AddSubgroup.add_mem _ ha ha'
    | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
  | zero => simp
  | add b b' _ _ hb hb' => rw [mul_add]; exact AddSubgroup.add_mem _ hb hb'
  | neg b _ hb => rw [mul_neg]; exact AddSubgroup.neg_mem _ hb

/-- **Divisibility**: if `W ⊆ N` is killed on the left by `N`, `c` is regular (and right regular
modulo `N`), and some regular `d` has `d W ⊆ W c`, then `W ⊆ R c` — by the overring lemma
applied to `R + W c⁻¹ R` (a ring, since `W c⁻¹ W = 0`). -/
theorem exists_eq_mul_of_overring [IsNoetherianRing Rᵐᵒᵖ] (hfpf : P_79.{u}.right R)
    (hore : ∀ (x : R) {s : R}, s ∈ nonZeroDivisors R → ∃ u ∈ nonZeroDivisors R, ∃ v : R,
      x * u = s * v)
    {N W : Ideal R} [W.IsTwoSided] (hWN : W ≤ N) (hNW : ∀ n ∈ N, ∀ w ∈ W, n * w = 0) {c : R}
    (hc : c ∈ nonZeroDivisors R) (hcN : ∀ x, x * c ∈ N → x ∈ N) {d : R}
    (hd : d ∈ nonZeroDivisors R) (hdW : ∀ w ∈ W, ∃ y ∈ W, d * w = y * c) :
    ∀ w ∈ W, ∃ y, w = y * c := by
  have hu : IsUnit (ι c) := GoldieQuotient.isUnit_ι ⟨c, hc⟩
  set ci : Q := ↑hu.unit⁻¹ with hci
  have hcci : ι c * ci = 1 := IsUnit.mul_val_inv hu
  -- `W c⁻¹ W = 0`.
  have hZ : ∀ w ∈ W, ∀ w' ∈ W, ι w * ci * ι w' = 0 := by
    intro w hw w' hw'
    have hore' := OreLocalization.ore_eq w ⟨c, hc⟩
    set u := OreLocalization.oreDenom w ⟨c, hc⟩
    set v := OreLocalization.oreNum w ⟨c, hc⟩
    have hvN : v ∈ N := hcN v (by rw [← hore']; exact N.mul_mem_left _ (hWN hw))
    have hu' : IsUnit (ι (u : R)) := GoldieQuotient.isUnit_ι u
    refine hu'.mul_right_eq_zero.mp ?_
    have : ι (u : R) * (ι w * ci) = ι v := by
      rw [← mul_assoc, ← map_mul, hore', map_mul, mul_assoc, hcci, mul_one]
    rw [← mul_assoc, this, ← map_mul, hNW v hvN w' hw', map_zero]
  let G : Set Q := Set.range ι ∪ {q | ∃ w ∈ W, ∃ t : R, q = ι w * ci * ι t}
  have hG : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ AddSubgroup.closure G := by
    rintro a (⟨r, rfl⟩ | ⟨w, hw, t, rfl⟩) b (⟨r', rfl⟩ | ⟨w', hw', t', rfl⟩)
    · exact AddSubgroup.subset_closure (Or.inl ⟨r * r', map_mul _ _ _⟩)
    · refine AddSubgroup.subset_closure (Or.inr ⟨r * w', W.mul_mem_left r hw', t', ?_⟩)
      rw [map_mul]; simp only [mul_assoc]
    · refine AddSubgroup.subset_closure (Or.inr ⟨w, hw, t * r', ?_⟩)
      rw [map_mul]; simp only [mul_assoc]
    · have : ι w * ci * ι t * (ι w' * ci * ι t') = (ι w * ci * ι (t * w')) * ci * ι t' := by
        rw [map_mul]; simp only [mul_assoc]
      rw [this, hZ w hw _ (W.mul_mem_left t hw'), zero_mul, zero_mul]
      exact AddSubgroup.zero_mem _
  set O : Set Q := (AddSubgroup.closure G : Set Q)
  have hιO : ∀ t : R, ι t ∈ O := fun t => AddSubgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have hdO : ∀ q ∈ O, ι d * q ∈ Set.range ι := by
    intro q hq
    change ι d * q ∈ (RingHom.range ι : Set Q)
    induction hq using AddSubgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨r, rfl⟩ | ⟨w, hw, t, rfl⟩
      · exact ⟨d * r, map_mul _ _ _⟩
      · obtain ⟨y, -, hy⟩ := hdW w hw
        refine ⟨y * t, ?_⟩
        rw [map_mul ι y t, ← mul_assoc, ← mul_assoc, ← map_mul ι d w, hy, map_mul ι y c,
          mul_assoc (ι y) (ι c) ci, hcci, mul_one]
    | zero => rw [mul_zero]; exact (RingHom.range ι).zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact (RingHom.range ι).add_mem ha hb
    | neg a _ ha => rw [mul_neg]; exact (RingHom.range ι).neg_mem ha
  have hall := mem_range_of_overring hfpf hore O (AddSubgroup.zero_mem _)
    (by rw [← map_one ι]; exact hιO 1) (fun q hq q' hq' => AddSubgroup.add_mem _ hq hq')
    (fun q hq q' hq' => mul_mem_closure hG hq hq')
    (fun q hq t => mul_mem_closure hG hq (hιO t)) hd hdO
  intro w hw
  obtain ⟨y, hy⟩ := hall (ι w * ci) (AddSubgroup.subset_closure (Or.inr ⟨w, hw, 1, by rw [map_one, mul_one]⟩))
  refine ⟨y, GoldieQuotient.ι_injective ?_⟩
  rw [map_mul, hy, mul_assoc, IsUnit.val_inv_mul, mul_one]

end Quot


/-! ### Divisibility forces units -/

/-- **A regular element dividing a faithful-enough left ideal is a unit.**  Let `W` be a left
ideal with `r(W) ⊆ N` and `W = W c`.  Choosing `c`-th roots of the generators of `W` repeatedly
gives tuples `x₀, x₁, …` (`x_{i+1} c = x_i`); the right submodules they span in `Rⁿ` stabilise
(`R` right Noetherian), so `x_{n+1} = ∑ xᵢ rᵢ`, whence `u = u s c` for every `u ∈ W`, i.e.
`1 - s c ∈ r(W) ⊆ N`, and `c` has a left inverse. -/
theorem isUnit_of_divisible [IsNoetherianRing R] (hrn : IsNoetherianRing Rᵐᵒᵖ) {N : Ideal R}
    [N.IsTwoSided] {K : ℕ} (hK : N ^ K = ⊥) {W : Ideal R} [W.IsTwoSided]
    (hW : ∀ x : R, (∀ w ∈ W, w * x = 0) → x ∈ N) {c : R} (hc : c ∈ nonZeroDivisors R)
    (hdiv : ∀ w ∈ W, ∃ y ∈ W, w = y * c) : IsUnit c := by
  classical
  have : IsNoetherianRing Rᵐᵒᵖ := hrn
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
  have hcancel : ∀ {k : ℕ} {x y : R}, x * c ^ k = y * c ^ k → x = y := fun {k x y} h =>
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (pow_mem hc k)).2 _ (by rw [sub_mul, h, sub_self]))
  obtain ⟨gs, hgs⟩ : W.FG := IsNoetherian.noetherian W
  let T := {x : gs → R // ∀ j, x j ∈ W}
  have step : ∀ x : T, ∃ x' : T, ∀ j, x'.val j * c = x.val j := fun x =>
    ⟨⟨fun j => (hdiv _ (x.property j)).choose, fun j => (hdiv _ (x.property j)).choose_spec.1⟩,
      fun j => (hdiv _ (x.property j)).choose_spec.2.symm⟩
  choose nxt hnxt using step
  let x₀ : T := ⟨fun j => j.val, fun j => hgs ▸ Submodule.subset_span j.property⟩
  let seq : ℕ → T := fun k => Nat.rec x₀ (fun _ x => nxt x) k
  have hseq : ∀ k j, (seq (k + 1)).val j * c = (seq k).val j := fun k j => hnxt (seq k) j
  let M : ℕ →o Submodule Rᵐᵒᵖ (gs → R) :=
    ⟨fun k => Submodule.span Rᵐᵒᵖ (Set.range fun i : Fin (k + 1) => (seq i).val), fun k k' hk =>
      Submodule.span_mono (by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i, by omega⟩, rfl⟩)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance M
  have h1 : (seq (n + 1)).val ∈ M n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Submodule.subset_span ⟨Fin.last (n + 1), rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Rᵐᵒᵖ).mp h1
  have hrel : ∀ j, (seq (n + 1)).val j = ∑ i : Fin (n + 1), (seq i).val j * unop (a i) := by
    intro j
    rw [← ha, Finset.sum_apply]
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop]
  set s := ∑ i : Fin (n + 1), c ^ (n - (i : ℕ)) * unop (a i) with hs
  have hu : ∀ u ∈ W, u * (1 - s * c) = 0 := by
    intro u hu
    have hw : u * c ^ n ∈ Submodule.span R (gs : Set R) := by
      change u * c ^ n ∈ Ideal.span (gs : Set R); rw [hgs]
      exact Ideal.IsTwoSided.mul_mem_of_left _ hu
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hw
    let Y : ℕ → R := fun i => ∑ g : gs, f g * (seq i).val g
    have hY0 : Y 0 = u * c ^ n := by
      rw [← hf]
      simp only [Y, smul_eq_mul]
      exact Finset.sum_coe_sort gs (fun g => f g * g)
    have hYs : ∀ i, Y (i + 1) * c = Y i := fun i => by
      simp only [Y, Finset.sum_mul, mul_assoc, hseq]
    have hYpow : ∀ i, Y i * c ^ i = u * c ^ n := by
      intro i
      induction i with
      | zero => rw [pow_zero, mul_one, hY0]
      | succ i ih => rw [pow_succ', ← mul_assoc, hYs, ih]
    have hYi : ∀ i ≤ n, Y i = u * c ^ (n - i) := fun i hi => hcancel (k := i) (by
      rw [hYpow, mul_assoc, ← pow_add, Nat.sub_add_cancel hi])
    have hYlast : Y (n + 1) * c = u := hcancel (k := n) (by
      rw [mul_assoc, ← pow_succ']; exact hYpow (n + 1))
    have hYrel : Y (n + 1) = u * s := by
      simp only [Y, hrel, Finset.mul_sum, hs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (∑ x : gs, f x * ((seq i).val x * unop (a i))) = Y i * unop (a i) := by
        simp only [Y, Finset.sum_mul, mul_assoc]
      rw [e, hYi i (Nat.lt_succ_iff.mp i.isLt), mul_assoc]
    rw [mul_sub, mul_one, ← mul_assoc, ← hYrel, hYlast, sub_self]
  have hN' : 1 - s * c ∈ N := hW _ hu
  have hunit : IsUnit (s * c) := by
    have := isUnit_one_sub_of_mem hK hN'
    rwa [sub_sub_cancel] at this
  obtain ⟨v, hv⟩ := hunit
  have hl : (↑v⁻¹ * s) * c = 1 := by rw [mul_assoc, ← hv, Units.inv_mul]
  exact ⟨⟨c, ↑v⁻¹ * s, IsDedekindFiniteMonoid.mul_eq_one_symm hl, hl⟩, rfl⟩

end FPFNoeth

end DartLean
