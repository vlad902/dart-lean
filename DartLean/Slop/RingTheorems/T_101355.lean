module

public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.RingTheorems.T_138
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_101355` — serial (L) ∧ serial (R) ∧ continuous (R) ⟹ principally injective (R)

**Citation** (`T_101355/CITE.yaml`): G. Puninski, R. Wisbauer, M. Yousif, *On p-injective
rings*, Glasgow Math. J. 37 (1995) 373–378, Theorem 2.1 ((c) ⟹ (a): a serial ring with
`J(R) = Z(R_R)` is right p-injective), together with Utumi's `J(R) = Z(R_R)` for right continuous
rings.  PWY's (d) ⟹ (a) goes through pure-injective envelopes (model theory); the proof here is
elementary and uses continuity directly.

**Proof** (mirrored: `S := Rᵐᵒᵖ` is left continuous; `1 = ∑ eᵢ` with every `S eᵢ` uniserial
(columns) and `1 = ∑ f_l` with every `f_l S` uniserial (rows); show `l(a) ⊆ l(b) ⟹ b ∈ aS`).

* *Column case* (`col`): `a, b ∈ S e`, `S e` uniserial.  The left ideals `S f_l a ⊆ S e` form a
  chain; with `S f_m a` largest, `a = z f_m a`, so `(1 - z f_m) a = 0` and `b = z f_m b`.  Compare
  `f_m a S` and `f_m b S` in the uniserial `f_m S`.  If `f_m b = f_m a r`, then `b = a r`.
  Otherwise `f_m a = f_m b t` with `t ∈ eSe`.  If `·t` is injective on `S e`, C2 makes `S t ≅ S e`
  a summand inside the indecomposable `S e`, so `S t = S e`, `t d = e` (`NoethSerial.left_inv'`)
  and `b = a d`.  Otherwise `l(t)` meets the uniform `S e` and contains `S(1 - e)`, so it is
  essential, and a nonzero `r f_m b` with `r f_m b t = 0` gives `r f_m ∈ l(a) ⊆ l(b)`, absurd.
* *Reduction to a column*: `S e` is `S(1 - e)`-injective (`QuasiContIC.relInj_of_isSummand`,
  Mohamed–Müller 2.10; continuous ⟹ quasi-continuous, `T_138`).  Extending `x a ↦ x b e` from
  `Sa ∩ S(1 - e)` gives `p ∈ S e` with `x b e = x a p` whenever `x a e = 0`; the column case for
  `a e` and `b e - a p` gives `b e ∈ aS`.  Sum over `e = eᵢ`. -/

namespace SerialContPInj

open MulOpposite NoethSerial QuasiContIC

variable {S : Type u} [Ring S]

/-- If `l(a) ⊆ l(c)`, then `x a ↦ x c` is a well-defined map `S a → S`. -/
theorem exists_map (a c : S) (h : ∀ x : S, x * a = 0 → x * c = 0) :
    ∃ φ : (Ideal.span {a} : Ideal S) →ₗ[S] S,
      ∀ (y : (Ideal.span {a} : Ideal S)) (r : S), (y : S) = r * a → φ y = r * c := by
  have hker : LinearMap.ker (LinearMap.mulRight S a) ≤ LinearMap.ker (LinearMap.mulRight S c) :=
    fun x hx => h x hx
  let φ : (Ideal.span {a} : Ideal S) →ₗ[S] S :=
    (LinearMap.ker (LinearMap.mulRight S a)).liftQ (LinearMap.mulRight S c) hker ∘ₗ
      ((LinearMap.mulRight S a).quotKerEquivRange.symm : _ →ₗ[S] _) ∘ₗ
      (LinearEquiv.ofEq _ _ (range_mulRight a).symm).toLinearMap
  refine ⟨φ, fun y r hy => ?_⟩
  have hmem : LinearMap.mulRight S a r ∈ LinearMap.range (LinearMap.mulRight S a) := ⟨r, rfl⟩
  have he : (LinearEquiv.ofEq _ _ (range_mulRight a).symm) y
      = ⟨LinearMap.mulRight S a r, hmem⟩ := Subtype.ext (by simp [hy])
  simp only [φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he,
    LinearMap.quotKerEquivRange_symm_apply_image]
  simp

/-- **Column case.** -/
theorem col {ι : Type*} [Fintype ι] {f : ι → S} (hfi : ∀ l, IsIdempotentElem (f l))
    (hfs : ∑ l, f l = 1) (hru : ∀ l, RU (f l)) (hC2 : IsC2Ring S) {e : S}
    (he : IsIdempotentElem e) (hcu : CU e) {a b : S} (hae : a * e = a) (hbe : b * e = b)
    (hl : ∀ x : S, x * a = 0 → x * b = 0) : ∃ c, b = a * c := by
  classical
  by_cases he0 : e = 0
  · exact ⟨0, by rw [← hbe, he0, mul_zero, mul_zero]⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h10 : (1 : S) = 0 := by rw [← hfs, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨0, by rw [← mul_one b, h10, mul_zero, mul_zero]⟩
  -- the largest column
  have hmax : ∀ s : Finset ι, s.Nonempty → ∃ m, ∀ k ∈ s, ∃ r, f k * a = r * (f m * a) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j => exact ⟨j, fun k hk => ⟨1, by rw [Finset.mem_singleton.mp hk, one_mul]⟩⟩
    | cons j s hj hs ih =>
      obtain ⟨m, hm⟩ := ih
      rcases hcu (f j * a) (f m * a) (by rw [mul_assoc, hae]) (by rw [mul_assoc, hae]) with
        ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨m, fun k hk => ?_⟩
        rcases Finset.mem_cons.mp hk with rfl | hk
        · exact ⟨r, hr⟩
        · exact hm k hk
      · refine ⟨j, fun k hk => ?_⟩
        rcases Finset.mem_cons.mp hk with rfl | hk
        · exact ⟨1, by rw [one_mul]⟩
        · obtain ⟨r', hr'⟩ := hm k hk
          exact ⟨r' * r, by rw [hr', hr, mul_assoc]⟩
  obtain ⟨m, hm⟩ := hmax Finset.univ Finset.univ_nonempty
  choose r hr using fun k => hm k (Finset.mem_univ k)
  have ha : a = (∑ k, r k) * (f m * a) := by
    calc a = (∑ k, f k) * a := by rw [hfs, one_mul]
      _ = ∑ k, r k * (f m * a) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => hr k
      _ = _ := by rw [Finset.sum_mul]
  set z := ∑ k, r k
  have hb : b = z * (f m * b) := by
    have h0 : (1 - z * f m) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, ← ha, sub_self]
    have h1 := hl _ h0
    rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at h1
    exact h1
  have hfm : IsIdempotentElem (f m) := hfi m
  rcases hru m (f m * a) (f m * b) (by rw [← mul_assoc, hfm.eq]) (by rw [← mul_assoc, hfm.eq])
    with ⟨r0, hr0⟩ | ⟨r0, hr0⟩
  swap
  · exact ⟨r0, by rw [hb, hr0, ← mul_assoc, ← ha]⟩
  set t := e * r0 * e with htdef
  have het : e * t = t := by simp only [htdef, ← mul_assoc, he.eq]
  have hfa : f m * a = f m * b * t := by
    calc f m * a = f m * a * e := by rw [mul_assoc, hae]
      _ = f m * b * r0 * e := by rw [hr0]
      _ = f m * (b * e) * r0 * e := by rw [hbe]
      _ = f m * b * t := by simp only [htdef, mul_assoc]
  by_cases hinj : ∀ y : S, y * e = y → y * t = 0 → y = 0
  · -- `S t ≅ S e` is a summand, hence `S t = S e`
    have hD : IsCompl (Ideal.span {e} : Ideal S) (Ideal.span {1 - e}) :=
      isCompl_span_singleton_idempotent he
    let F := (LinearMap.mulRight S t).domRestrict (Ideal.span {e} : Ideal S)
    have hFinj : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨y, hy⟩ hy0
      have hye : y * e = y := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hy
      exact Subtype.ext (hinj y hye (by simpa [F] using hy0))
    have hrange : LinearMap.range F = Ideal.span {t} := by
      rw [LinearMap.range_domRestrict]
      ext x
      simp only [Submodule.mem_map, LinearMap.mulRight_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        rw [mul_assoc, het]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self t)
      · intro hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact ⟨c * e, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e), by
          rw [mul_assoc, het]⟩
    obtain ⟨I', hI'⟩ := hC2 (Ideal.span {t}) (Ideal.span {e}) ⟨_, hD⟩
      ⟨((LinearEquiv.ofInjective F hFinj).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩
    obtain ⟨q, hq, hspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI'
    have hqt : q ∈ (Ideal.span {t} : Ideal S) := by rw [hspan]; exact Ideal.mem_span_singleton_self q
    obtain ⟨y1, hy1⟩ := Ideal.mem_span_singleton'.mp hqt
    have hte : t * e = t := by simp only [htdef, mul_assoc, he.eq]
    have hqe : q * e = q := by rw [← hy1, mul_assoc, hte]
    have h1 : (e - e * q) * e = e - e * q := by rw [sub_mul, he.eq, mul_assoc, hqe]
    have h0 : (e - e * q) * q = 0 := by rw [sub_mul, mul_assoc, hq.eq, sub_self]
    have hemem : e ∈ (Ideal.span {t} : Ideal S) := by
      rcases hcu (e - e * q) q h1 hqe with ⟨r1, hr1⟩ | ⟨r1, hr1⟩
      · have : e - e * q = 0 := by
          calc e - e * q = r1 * q * q := by rw [mul_assoc, hq.eq, hr1]
            _ = 0 := by rw [← hr1, h0]
        rw [sub_eq_zero.mp this, hspan]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self q)
      · exfalso
        have hq0 : q = 0 := by
          calc q = q * q := hq.eq.symm
            _ = 0 := by nth_rewrite 1 [hr1]; rw [mul_assoc, h0, mul_zero]
        have ht0 : t = 0 := by
          have : t ∈ (Ideal.span {q} : Ideal S) := hspan ▸ Ideal.mem_span_singleton_self t
          rwa [hq0, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
        exact he0 (hinj e he.eq (by rw [ht0, mul_zero]))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hemem
    obtain ⟨d, hd⟩ := left_inv' he hcu he0 het hy
    have h3 : f m * b = f m * a * d := by rw [hfa, mul_assoc _ t d, hd, mul_assoc, hbe]
    exact ⟨d, by rw [hb, h3, ← mul_assoc, ← ha]⟩
  · push Not at hinj
    obtain ⟨y0, hy0e, hy0t, hy0⟩ := hinj
    have hess : IsEssential (leftAnnihilator {t}) := by
      refine isEssential_of_forall_exists_mul fun x hx => ?_
      by_cases hxe : x * e = 0
      · exact ⟨1, by rwa [one_mul], mem_leftAnnihilator_singleton.mpr
          (by rw [one_mul, ← het, ← mul_assoc, hxe, zero_mul])⟩
      · rcases hcu (x * e) y0 (by rw [mul_assoc, he.eq]) hy0e with ⟨r1, hr1⟩ | ⟨r1, hr1⟩
        · exact ⟨1, by rwa [one_mul], mem_leftAnnihilator_singleton.mpr
            (by rw [one_mul, ← het, ← mul_assoc, hr1, mul_assoc, hy0t, mul_zero])⟩
        · refine ⟨r1, fun h0 => hy0 (by rw [hr1, ← mul_assoc, h0, zero_mul]),
            mem_leftAnnihilator_singleton.mpr ?_⟩
          rw [← het, ← mul_assoc, mul_assoc r1 x e, ← hr1, hy0t]
    by_cases hfb : f m * b = 0
    · exact ⟨0, by rw [hb, hfb, mul_zero, mul_zero]⟩
    exfalso
    have hspan : (Ideal.span {f m * b} : Ideal S) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨w, ⟨hw1, hw2⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hspan)
    obtain ⟨r1, rfl⟩ := Ideal.mem_span_singleton'.mp hw2
    have h1 : r1 * (f m * b) * t = 0 := mem_leftAnnihilator_singleton.mp hw1
    have h2 : r1 * f m * a = 0 := by rw [mul_assoc, hfa, ← h1]; simp only [mul_assoc]
    exact hw0 (by rw [← mul_assoc]; exact hl _ h2)

/-- **Core (mirrored).**  A left continuous ring with uniserial columns `S eᵢ` and uniserial rows
`f_l S` is left P-injective, elementwise. -/
theorem core {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → S}
    (hfi : ∀ l, IsIdempotentElem (f l)) (hfs : ∑ l, f l = 1) (hru : ∀ l, RU (f l))
    {e : κ → S} (he : CompleteOrthogonalIdempotents e) (hcu : ∀ i, CU (e i))
    (h92 : P_92.left S) (a b : S) (hl : ∀ x : S, x * a = 0 → x * b = 0) :
    ∃ c, b = a * c := by
  obtain ⟨-, hC2⟩ := (p92_left_iff S).mp h92
  have hQC : IsQC S S := isQC_of_P_109 (T_138 h92)
  have key : ∀ i, ∃ c, b * e i = a * c := by
    intro i
    have hε : IsIdempotentElem (e i) := he.idem i
    have hD := isCompl_span_singleton_idempotent hε
    have hRI := relInj_of_isSummand hQC (A := Ideal.span {1 - e i}) (B := Ideal.span {e i})
      ⟨_, hD⟩ hD.disjoint.symm
    obtain ⟨φ, hφ⟩ := exists_map a (b * e i)
      (fun x hx => by rw [← mul_assoc, hl x hx, zero_mul])
    have hle : (Ideal.span {a} : Ideal S) ⊓ Ideal.span {1 - e i} ≤ Ideal.span {a} := inf_le_left
    have hφX : ∀ y : ↥((Ideal.span {a} : Ideal S) ⊓ Ideal.span {1 - e i}),
        φ (Submodule.inclusion hle y) ∈ (Ideal.span {e i} : Ideal S) := by
      rintro ⟨y, hya, -⟩
      obtain ⟨r1, rfl⟩ := Ideal.mem_span_singleton'.mp hya
      rw [hφ _ r1 rfl, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    let fX := LinearMap.codRestrict (Ideal.span {e i} : Ideal S) (φ ∘ₗ Submodule.inclusion hle) hφX
    obtain ⟨g, hg⟩ := hRI _ inf_le_right fX
    set p : S := (g ⟨1 - e i, Ideal.mem_span_singleton_self _⟩ : S) with hpdef
    have hpε : p * e i = p :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hε).mp (g _).property
    have hcond : ∀ x : S, x * (a * e i) = 0 → x * (b * e i) = x * a * p := by
      intro x hx
      have hy1 : x * a ∈ (Ideal.span {a} : Ideal S) :=
        Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)
      have hxa : x * a * (1 - e i) = x * a := by
        rw [mul_sub, mul_one, mul_assoc, hx, sub_zero]
      have hy2 : x * a ∈ (Ideal.span {1 - e i} : Ideal S) := by
        rw [← hxa]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      have h := congrArg Subtype.val (hg ⟨x * a, hy1, hy2⟩)
      have hsm : (Submodule.inclusion inf_le_right ⟨x * a, hy1, hy2⟩ :
          ↥(Ideal.span {1 - e i} : Ideal S)) =
          (x * a) • ⟨1 - e i, Ideal.mem_span_singleton_self _⟩ :=
        Subtype.ext (by simp [smul_eq_mul, hxa])
      rw [hsm, map_smul] at h
      have hφv : φ (Submodule.inclusion hle ⟨x * a, hy1, hy2⟩) = x * (b * e i) :=
        hφ _ x rfl
      simp only [fX, LinearMap.codRestrict_apply, LinearMap.comp_apply, hφv,
        SetLike.val_smul, smul_eq_mul] at h
      rw [← h, hpdef]
    have hb' : (b * e i - a * p) * e i = b * e i - a * p := by
      rw [sub_mul, mul_assoc b, hε.eq, mul_assoc, hpε]
    obtain ⟨c, hc⟩ := col (a := a * e i) hfi hfs hru hC2 hε (hcu i)
      (by rw [mul_assoc, hε.eq]) hb'
      (fun x hx => by rw [mul_sub, hcond x hx, ← mul_assoc, sub_self])
    exact ⟨p + e i * c, by rw [mul_add, ← mul_assoc, ← hc]; abel⟩
  choose c hc using key
  refine ⟨∑ i, c i, ?_⟩
  calc b = b * (∑ i, e i) := by rw [he.complete, mul_one]
    _ = a * (∑ i, c i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hc i)

end SerialContPInj

open MulOpposite NoethSerial SerialContPInj in
/-- Left-handed (dual) form: serial ∧ left continuous ⟹ left P-injective. -/
theorem T_101355_left (R : Type u) [Ring R] :
    P_77.left R ∧ P_77.right R ∧ P_92.left R → P_95.left R := by
  rintro ⟨h77l, h77r, h92⟩
  obtain ⟨κ, _, e, he, hcu⟩ := exists_family_left h77l
  obtain ⟨ι, _, x, hx, hxcu⟩ := exists_family_left (R := Rᵐᵒᵖ) h77r
  refine (P_95_iff R).mpr fun a b hl => ?_
  refine core (f := fun l => unop (x l)) (fun l => ?_) ?_ (fun l => ru_unop (hxcu l)) he hcu h92
    a b hl
  · have := (hx.idem l).eq
    change unop (x l) * unop (x l) = unop (x l)
    rw [← unop_mul, this]
  · simpa using congrArg unop hx.complete

open MulOpposite NoethSerial SerialContPInj in
/-- **T_101355**: serial (L) ∧ serial (R) ∧ continuous (R) ⟹ principally injective (R) (side
codes `2 ∧ 3 ∧ 3 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T_101355 (R : Type u) [Ring R] :
    P_77.left R ∧ P_77.right R ∧ P_92.right R → P_95.right R := by
  rintro ⟨h77l, h77r, h92⟩
  obtain ⟨κ, _, e, he, hcu⟩ := exists_family_left (R := Rᵐᵒᵖ) h77r
  obtain ⟨ι, _, x, hx, hxcu⟩ := exists_family_left h77l
  refine (P_95_iff Rᵐᵒᵖ).mpr fun a b hl => ?_
  refine core (f := fun l => op (x l)) (fun l => ?_) ?_ (fun l => ru_op (hxcu l)) he hcu h92
    a b hl
  · have := (hx.idem l).eq
    change op (x l) * op (x l) = op (x l)
    rw [← op_mul, this]
  · simpa using congrArg op hx.complete

end DartLean
