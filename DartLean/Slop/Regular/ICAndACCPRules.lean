module

public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.Injectivity.PCI

@[expose] public section

universe u

namespace DartLean

namespace ICAndACCP

/-! # Internal cancellation modulo an abelian factor, and ACCP for PCI rings

Shared theory for `T_100434` (NI ⟹ IC), `T_100435` (quasi-duo ⟹ IC) and `T_100437`
(right PCI ⟹ left ACCP).

* `exists_unit_of_isUnit_idempotent_conj` — if `a y a = a`, `y a y = y` and
  `w = e f + (1 - e)(1 - f)` is a unit for `e = y a`, `f = a y`, then `a` is unit-regular.
* `p158_of_abelian_mod` — **IC modulo an abelian factor** (the case of D. Khurana and T. Y. Lam,
  *Rings with internal cancellation*, J. Algebra 284 (2005), Prop. 5.2(1), that these rules
  need): if `p` is (the membership predicate of) a two-sided ideal `I` with `1 + I ⊆ Rˣ` and
  `R / I` is Abelian (`g r - r g ∈ I` for idempotent `g`), then `R` is IC. Proved directly via
  "every regular element is unit-regular" (`P158.RegUReg`), without a quotient ring.
* `p158_of_p33`, `p158_of_p96_left` — the NI and the (left) quasi-duo instances.
* `p88_right_of_isDomain_of_isArtinian` — a domain in which every `R ⧸ R c` (`c ≠ 0`) is an
  Artinian left module has ACC on principal **right** ideals.
* `p88_right_of_isLeftPCIRing` — a left PCI ring has ACC on principal right ideals.
-/

variable {R : Type u} [Ring R]

/-- **Unit-regularity from conjugate idempotents.** If `a y a = a`, `y a y = y` and the element
`e f + (1 - e)(1 - f)` (`e = y a`, `f = a y`) is a unit `w`, then `e w = w f`, `w` carries
`(1 - f)` onto `(1 - e)`, and `u = y + (1 - e) w` is a unit with `a u a = a`. -/
theorem exists_unit_of_isUnit_idempotent_conj {a y e f : R} (haya : a * y * a = a)
    (hyay : y * a * y = y) (he : y * a = e) (hf : a * y = f)
    (hW : IsUnit (e * f + (1 - e) * (1 - f))) : ∃ u : Rˣ, a * u * a = a := by
  have hee : e * e = e := by rw [← he, ← mul_assoc, hyay]
  have hae : a * e = a := by rw [← he, ← mul_assoc, haya]
  have hey : e * y = y := by rw [← he, hyay]
  have hfa : f * a = a := by rw [← hf, haya]
  have hyf : y * f = y := by rw [← hf, ← mul_assoc, hyay]
  have hff : f * f = f := by rw [← hf, ← mul_assoc, haya]
  obtain ⟨W, hWdef⟩ := hW
  set w : R := (W : R) with hw
  set v : R := ((W⁻¹ : Rˣ) : R) with hv
  have hvw : v * w = 1 := W.inv_mul
  have hwv : w * v = 1 := W.mul_inv
  have hew : e * w = w * f := by
    rw [hWdef]
    have h1 : e * (e * f + (1 - e) * (1 - f)) = e * e * f + (e - e * e) * (1 - f) := by
      noncomm_ring
    have h2 : (e * f + (1 - e) * (1 - f)) * f = e * (f * f) + (1 - e) * (f - f * f) := by
      noncomm_ring
    rw [h1, h2, hee, hff, sub_self, sub_self, zero_mul, mul_zero, add_zero]
  have hew' : (1 - e) * w = w * (1 - f) := by rw [sub_mul, mul_sub, hew, one_mul, mul_one]
  have hve : v * (1 - e) = (1 - f) * v := by
    calc v * (1 - e) = v * ((1 - e) * w) * v := by
          rw [show v * ((1 - e) * w) * v = v * ((1 - e) * (w * v)) by noncomm_ring, hwv, mul_one]
      _ = (1 - f) * v := by
          rw [hew', show v * (w * (1 - f)) * v = (v * w) * (1 - f) * v by noncomm_ring, hvw,
            one_mul]
  have hts : (y + (1 - e) * w) * (a + v * (1 - e)) = 1 := by
    have h1 : (y + (1 - e) * w) * (a + v * (1 - e)) =
        y * a + (y * v) * (1 - e) + ((1 - e) * w) * a + (1 - e) * (w * v) * (1 - e) := by
      noncomm_ring
    rw [h1, hwv, mul_one, mul_assoc y v, hve, ← mul_assoc y, mul_sub, mul_one, hyf, sub_self,
      zero_mul, hew', mul_assoc, sub_mul, one_mul, hfa, sub_self, mul_zero, he]
    rw [sub_mul, one_mul, mul_sub, mul_one, hee]
    abel
  have hst : (a + v * (1 - e)) * (y + (1 - e) * w) = 1 := by
    have h1 : (a + v * (1 - e)) * (y + (1 - e) * w) =
        a * y + a * (1 - e) * w + v * ((1 - e) * y) + v * ((1 - e) * ((1 - e) * w)) := by
      noncomm_ring
    have : (1 - f) * (1 - f) = 1 - f := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hff]; abel
    rw [h1, mul_sub, mul_one, hae, sub_self, zero_mul, sub_mul, one_mul, hey, sub_self,
      mul_zero, hew', ← mul_assoc (1 - e), hew', mul_assoc w]
    rw [← mul_assoc v w, hvw, one_mul, hf, this]
    abel
  refine ⟨⟨y + (1 - e) * w, a + v * (1 - e), hts, hst⟩, ?_⟩
  change a * (y + (1 - e) * w) * a = a
  rw [mul_add, add_mul, haya, ← mul_assoc, mul_sub, mul_one, hae, sub_self, zero_mul, zero_mul,
    add_zero]

/-- `RegUReg` for the ring itself gives internal cancellation (`IC R ⟺ RegUReg (End R)`,
and `End R ≅ Rᵐᵒᵖ`). -/
theorem p158_of_regUReg (h : P158.RegUReg R) : P_158 R := by
  have h1 : P158.RegUReg Rᵐᵒᵖ := h.op
  have h2 : P158.RegUReg (Module.End R R) :=
    P158.RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).toMulEquiv h1
  exact h2.icMod

/-- **Internal cancellation modulo an Abelian factor.** Let `p` be closed under addition and
under multiplication by ring elements on both sides (the membership predicate of a two-sided
ideal `I`), with `1 + x` a unit for every `x` satisfying `p` (so `I ⊆ J(R)`), and suppose
`R / I` is Abelian, i.e. `g r - r g ∈ I` for every idempotent `g`. Then `R` is IC.

This is the instance of Khurana–Lam, *Rings with internal cancellation*, J. Algebra 284 (2005),
Prop. 5.2(1) ("IC lifts modulo an ideal inside `J`") in which `R / I` is Abelian, proved
elementwise: for `a = a y a`, `y = y a y`, the idempotents `e = y a` and `f = a y` agree
modulo `I`, so `e f + (1 - e)(1 - f) ∈ 1 + I` is a unit conjugating `f` to `e`. -/
theorem p158_of_abelian_mod (p : R → Prop) (hadd : ∀ x y, p x → p y → p (x + y))
    (hl : ∀ x r, p x → p (r * x)) (hr : ∀ x r, p x → p (x * r))
    (hcomm : ∀ g r, IsIdempotentElem g → p (g * r - r * g))
    (hunit : ∀ x, p x → IsUnit (1 + x)) : P_158 R := by
  have hneg : ∀ x, p x → p (-x) := fun x hx => by simpa using hl x (-1) hx
  have hsub : ∀ x y, p x → p y → p (x - y) := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact hadd _ _ hx (hneg _ hy)
  have hcongr : ∀ x y, x = y → p x → p y := fun x y h hx => h ▸ hx
  apply p158_of_regUReg
  rintro a ⟨x, hx⟩
  -- normalise the inner inverse
  have haya : a * (x * a * x) * a = a := by
    rw [← mul_assoc, ← mul_assoc, hx, hx]
  have hyay : x * a * x * a * (x * a * x) = x * a * x := by
    calc x * a * x * a * (x * a * x) = x * (a * x * a) * x * a * x := by noncomm_ring
      _ = x * a * x * a * x := by rw [hx]
      _ = x * (a * x * a) * x := by noncomm_ring
      _ = x * a * x := by rw [hx]
  generalize hydef : x * a * x = y at haya hyay
  obtain ⟨e, hedef⟩ : ∃ e, e = y * a := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = a * y := ⟨_, rfl⟩
  have hee : IsIdempotentElem e := by
    rw [IsIdempotentElem, hedef, ← mul_assoc, hyay]
  have hff : IsIdempotentElem f := by
    rw [IsIdempotentElem, hfdef, ← mul_assoc, haya]
  -- `e ≡ f` modulo `I`
  have hA : p (f * e - e) := by
    refine hcongr _ _ ?_ (hr _ a (hcomm f y hff))
    have h1 : e = y * f * a := by
      rw [hedef, hfdef, ← mul_assoc, hyay]
    rw [sub_mul]
    nth_rewrite 2 [h1]
    rw [hedef]
    noncomm_ring
  have hB : p (e * f - f) := by
    refine hcongr _ _ ?_ (hr _ y (hcomm e a hee))
    have h1 : f = a * e * y := by
      rw [hedef, hfdef, ← mul_assoc, haya]
    rw [sub_mul]
    nth_rewrite 2 [h1]
    rw [hedef, hfdef]
    noncomm_ring
  have hC : p (e * f - f * e) := hcomm e f hee
  have hef : p (f - e) := by
    have : f - e = (f * e - e) - (e * f - f) + (e * f - f * e) := by noncomm_ring
    rw [this]
    exact hadd _ _ (hsub _ _ hA hB) hC
  have hW : IsUnit (e * f + (1 - e) * (1 - f)) := by
    have h1 : e * f + (1 - e) * (1 - f) = 1 + (2 * e - 1) * (f - e) + 2 * (e * e - e) := by
      noncomm_ring
    rw [h1, hee.eq, sub_self, mul_zero, add_zero]
    exact hunit _ (hl _ _ hef)
  exact exists_unit_of_isUnit_idempotent_conj haya hyay hedef.symm hfdef.symm hW

/-- For an idempotent `g`, `g r - r g` is the difference of the two square-zero elements
`g r (1 - g)` and `(1 - g) r g`. -/
theorem comm_eq_sub_of_isIdempotentElem {g : R} (hg : IsIdempotentElem g) (r : R) :
    g * r - r * g = g * r * (1 - g) - (1 - g) * r * g ∧
      (g * r * (1 - g)) * (g * r * (1 - g)) = 0 ∧ ((1 - g) * r * g) * ((1 - g) * r * g) = 0 := by
  have h0 : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hg.eq, sub_self]
  refine ⟨by noncomm_ring, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (1 - g), ← mul_assoc (1 - g), h0]; simp
  · rw [mul_assoc, ← mul_assoc g, ← mul_assoc g, show g * (1 - g) = 0 by
      rw [mul_sub, mul_one, hg.eq, sub_self]]; simp

/-- Variant of `p158_of_abelian_mod`: it suffices that `p` contain every square-zero element. -/
theorem p158_of_sqZero_mod (p : R → Prop) (hadd : ∀ x y, p x → p y → p (x + y))
    (hl : ∀ x r, p x → p (r * x)) (hr : ∀ x r, p x → p (x * r))
    (hsq : ∀ x, x * x = 0 → p x) (hunit : ∀ x, p x → IsUnit (1 + x)) : P_158 R := by
  refine p158_of_abelian_mod p hadd hl hr (fun g r hg => ?_) hunit
  obtain ⟨h, h1, h2⟩ := comm_eq_sub_of_isIdempotentElem hg r
  rw [h, sub_eq_add_neg]
  exact hadd _ _ (hsq _ h1) (by simpa using hl _ (-1) (hsq _ h2))

/-- **NI ⟹ IC** (`T_100434`). -/
theorem p158_of_p33 (h : P_33 R) : P_158 R := by
  obtain ⟨hadd, hl, hr⟩ := h
  exact p158_of_sqZero_mod IsNilpotent hadd (fun x r hx => hl x r hx) (fun x r hx => hr x r hx)
    (fun x hx => ⟨2, by rw [pow_two, hx]⟩) (fun x hx => hx.isUnit_one_add)

/-- **Left quasi-duo ⟹ IC** (`T_100435`, left-handed core). -/
theorem p158_of_p96_left (h : P_96.left R) : P_158 R :=
  p158_of_sqZero_mod (· ∈ Ring.jacobson R) (fun _ _ hx hy => add_mem hx hy)
    (fun x r hx => (Ring.jacobson R).mul_mem_left r hx)
    (fun x r hx => (Ring.jacobson R).mul_mem_right r hx)
    (fun x hx => YuQD.isNilpotent_mem_jacobson_of_P_96_left h ⟨2, by rw [pow_two, hx]⟩)
    (fun x hx => by
      simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) 1)


/-! ### ACC on principal right ideals -/

/-- **The strict-descent step.** In a domain, if `a₁ = a b = a' b'` with `a₁ ≠ 0` and the
principal right ideal `a R` is strictly inside `a' R` (spelled as left ideals of `Rᵐᵒᵖ`), then
`R b' ⊊ R b`. (`a = a' r` gives `b' = r b`; if `R b' = R b` then `s r = 1`, hence `r s = 1` in a
domain, and `a' = a s ∈ a R`.) -/
theorem span_lt_of_span_op_lt [IsDomain R] {a₁ a b a' b' : R} (h₁ : a₁ ≠ 0)
    (hb : a₁ = a * b) (hb' : a₁ = a' * b')
    (hlt : Ideal.span {MulOpposite.op a} < Ideal.span {MulOpposite.op a'}) :
    Ideal.span {b'} < Ideal.span {b} := by
  have hmem : MulOpposite.op a ∈ Ideal.span {MulOpposite.op a'} :=
    hlt.le (Ideal.subset_span rfl)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
  have har : a = a' * t.unop := by
    have := congrArg MulOpposite.unop ht
    simpa using this.symm
  have ha' : a' ≠ 0 := by rintro rfl; exact h₁ (by rw [hb', zero_mul])
  have hbr : b' = t.unop * b :=
    mul_left_cancel₀ ha' (by rw [← hb', ← mul_assoc, ← har, hb])
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨t.unop, hbr.symm⟩
  · have hbm : b ∈ Ideal.span {b'} := heq ▸ Ideal.subset_span rfl
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hbm
    have hb0 : b ≠ 0 := by rintro rfl; exact h₁ (by rw [hb, mul_zero])
    have hsr : s * t.unop = 1 :=
      mul_right_cancel₀ hb0 (by rw [mul_assoc, ← hbr, hs, one_mul])
    have hr0 : t.unop ≠ 0 := by rintro h; rw [h, mul_zero] at hsr; exact zero_ne_one hsr
    have hrs : t.unop * s = 1 := by
      have : (t.unop * s - 1) * t.unop = 0 := by
        rw [sub_mul, mul_assoc, hsr, mul_one, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hr0)
    refine hlt.not_ge ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op s, ?_⟩
    rw [← MulOpposite.op_mul, har, mul_assoc, hrs, mul_one]

/-- **ACCP on the right from Artinian cyclic left modules.** A domain in which every `R ⧸ R c`
(`c ≠ 0`) is an Artinian left module has ACC on principal *right* ideals (`P_88.right`).

Given `a₁ R ⊊ a₂ R ⊊ ⋯` write `a₁ = aₙ bₙ`; then `R bₙ` strictly descends
(`span_lt_of_span_op_lt`) in the interval `[R a₁, R]`, i.e. in the submodule lattice of
`R ⧸ R a₁`. -/
theorem p88_right_of_isDomain_of_isArtinian [IsDomain R]
    (hart : ∀ c : R, c ≠ 0 → IsArtinian R (R ⧸ Ideal.span {c})) : P_88.right R := by
  change WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}
  unfold WellFoundedGT
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun x => ?_⟩
  obtain ⟨P, hP⟩ := x
  have hPmono : StrictMono P := strictMono_nat_of_lt_succ hP
  -- generators
  have hgen : ∀ n, ∃ x : Rᵐᵒᵖ, (P n).val = Ideal.span {x} := fun n => (P n).property.principal
  choose g hg using hgen
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : R, a₁ = (g 1).unop := ⟨_, rfl⟩
  have ha₁0 : a₁ ≠ 0 := by
    intro h0
    have h01 : (P 0).val < (P 1).val := hPmono (by norm_num)
    rw [hg 1, show g 1 = 0 by rw [← MulOpposite.op_unop (g 1), ← ha₁, h0, MulOpposite.op_zero],
      Ideal.span_singleton_eq_bot.mpr rfl] at h01
    exact not_lt_bot h01
  -- `a₁ = a_{n+1} b_n`
  have hdiv : ∀ n, ∃ b : R, a₁ = (g (n + 1)).unop * b := fun n => by
    have hle : (P 1).val ≤ (P (n + 1)).val := hPmono.monotone (by omega)
    have hmem : g 1 ∈ (P (n + 1)).val := hle (by rw [hg 1]; exact Ideal.subset_span rfl)
    rw [hg] at hmem
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨t.unop, by rw [ha₁, ← ht, MulOpposite.unop_mul]⟩
  choose b hb using hdiv
  have hspan : ∀ n, (P (n + 1)).val = Ideal.span {MulOpposite.op (g (n + 1)).unop} := fun n => by
    rw [MulOpposite.op_unop]; exact hg _
  have hle : ∀ n, Ideal.span {a₁} ≤ Ideal.span {b n} := fun n => by
    rw [Ideal.span_le, Set.singleton_subset_iff, hb n]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hlt : ∀ n, Ideal.span {b (n + 1)} < Ideal.span {b n} := fun n => by
    refine span_lt_of_span_op_lt ha₁0 (hb n) (hb (n + 1)) ?_
    rw [← hspan n, ← hspan (n + 1)]
    exact hP (n + 1)
  have := hart a₁ ha₁0
  let e := (Submodule.comapMkQRelIso (Ideal.span {a₁})).symm
  have hwf : WellFounded (fun x y : Submodule R (R ⧸ Ideal.span {a₁}) => x < y) := wellFounded_lt
  refine (wellFounded_iff_isEmpty_descending_chain.mp hwf).false
    ⟨fun n => e ⟨Ideal.span {b n}, hle n⟩, fun n => ?_⟩
  exact e.lt_iff_lt.mpr (hlt n)

/-- **A left PCI ring has ACC on principal right ideals.** Faith's Theorem 14 with Damiano's
theorem (`Damiano.thm1`): a left PCI ring is semisimple (then right Noetherian) or a simple left
Noetherian domain; in the non-semisimple domain case every nonzero left ideal is essential
(`Damiano.isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain`), so `R ⧸ R c` is semisimple
(`Damiano.isSemisimpleModule_quotient_of_isEssential`, Faith Prop. 19.3) and cyclic, hence
Artinian, and `p88_right_of_isDomain_of_isArtinian` applies. -/
theorem p88_right_of_isLeftPCIRing (h : IsLeftPCIRing R) : P_88.right R := by
  by_cases hss : IsSemisimpleRing R
  · have : IsNoetherianRing Rᵐᵒᵖ := inferInstance
    change WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal}
    infer_instance
  rcases Damiano.thm1 h with hss' | ⟨hd, hs, -, -⟩
  · exact absurd hss' hss
  have := hd
  refine p88_right_of_isDomain_of_isArtinian fun c hc => ?_
  have hess := Damiano.isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain h hs hd hss
    (I := Ideal.span {c}) (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
  have := Damiano.isSemisimpleModule_quotient_of_isEssential h hess
  infer_instance

end ICAndACCP

end DartLean
