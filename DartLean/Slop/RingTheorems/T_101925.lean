module

public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.RingTheorems.T_138

@[expose] public section

universe u

namespace DartLean

/-! # `T_101925` — serial (L) ∧ continuous (R) ⟹ mininjective (R)

No published source is known; the proof is this project's own.

**Proof** (mirrored: `S := Rᵐᵒᵖ` is left continuous and has `1 = ∑ f_b` with every row `f_b S`
uniserial; show every map `φ : T → S` from a minimal left ideal `T` is a right multiplication).
It suffices to find, for each row idempotent `e = f_l`, some `c` with `φ(x) e = x c` on `T`; then
`φ` is right multiplication by `∑ c_l`.

* *Row step* (`row_step`): if `a e = a` and `l(k) ⊆ l(a)`, then for every row `f`
  there is `s` with `f a = f k s`.  Compare `f a`, `f k` in the uniserial `f S`.  If
  `f k = f a t` with `t = e r` and `t` has no right inverse `t c = e`, then `t ∈ J(S)`
  (`eS` is uniserial), so `l(t)` is essential (Utumi, `isEssential_ker_of_mem_jacobson`, left
  CS + C2); a nonzero `y f a` with `y f a t = 0` has `y f k = 0`, so `y f ∈ l(k) ⊆ l(a)`, absurd.
* *`T e ≠ 0`*: `T = S x₀` with `k := x₀ e ≠ 0`, and `l(k) = l(x₀) ⊆ l(φ x₀ e) =: l(a)` because
  `z ↦ z e` is injective on the simple `T`.  Pick a row `f` with `f k ≠ 0` and `s` from the row
  step.  `d := a - k s` has `l(k) ⊆ l(d)` and `f d = 0`; as `x₀ = u f x₀` for some `u`,
  `(1 - u f) k = 0` forces `d = u f d = 0`.  So `φ(y x₀) e = y x₀ e s`.
* *`T e = 0`*: `T ⊆ S(1 - e)`, and `S e` is `S(1 - e)`-injective (`relInj_of_isSummand`,
  Mohamed–Müller 2.10; continuous ⟹ quasi-continuous, `T_138`), so `z ↦ φ(z) e` extends to
  `S(1 - e)`, i.e. is right multiplication by the image `p` of `1 - e`. -/

namespace SerialContMinInj

open MulOpposite NoethSerial QuasiContIC

variable {S : Type u} [Ring S]

/-- **Row step.**  In a left CS, left C2 ring, if `a e = a` (`eS` uniserial) and
`l(k) ⊆ l(a)`, then `f a ∈ f k S` for every idempotent `f` with `fS` uniserial. -/
theorem row_step (hcs : IsCSRing S) (hC2 : IsC2Ring S) {e f : S} (he : IsIdempotentElem e)
    (hrue : RU e) (hf : IsIdempotentElem f) (hruf : RU f) {k a : S}
    (ha : a * e = a) (hl : ∀ y : S, y * k = 0 → y * a = 0) : ∃ s, f * a = f * k * s := by
  rcases hruf (f * a) (f * k) (by rw [← mul_assoc, hf.eq]) (by rw [← mul_assoc, hf.eq]) with
    ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, hr⟩
  set t := e * r with ht
  have hfat : f * k = f * a * t := by rw [hr, ht, ← mul_assoc, mul_assoc f a e, ha]
  by_cases hc : ∃ c, t * c = e
  · obtain ⟨c, hc⟩ := hc
    exact ⟨c, by rw [hfat, mul_assoc _ t c, hc, mul_assoc, ha]⟩
  push Not at hc
  have he' : IsIdempotentElem (op e) := by
    change op e * op e = op e
    rw [← op_mul, he.eq]
  have hopJ : op t ∈ Ring.jacobson Sᵐᵒᵖ :=
    SerialHelpers.mem_jacobson_of_cu he' (cu_op hrue)
      (by rw [← op_mul, ht, ← mul_assoc, he.eq])
      (fun c h => hc (unop c) (op_injective (by rw [op_mul, op_unop, h])))
  have htJ : t ∈ Ring.jacobson S := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hopJ
  have hess := ContKasch.isEssential_ker_of_mem_jacobson hcs hC2 htJ
  by_cases hfa0 : f * a = 0
  · exact ⟨0, by rw [hfa0, mul_zero]⟩
  exfalso
  have hspan : (Ideal.span {f * a} : Ideal S) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨w, ⟨hw1, hw2⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hspan)
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hw2
  have h1 : y * (f * a) * t = 0 := by
    simpa [LinearMap.toSpanSingleton_apply, smul_eq_mul] using hw1
  have h2 : y * f * k = 0 := by rw [mul_assoc, hfat, ← h1]; simp only [mul_assoc]
  exact hw0 (by rw [← mul_assoc]; exact hl _ h2)

/-- In a minimal left ideal `T ∋ x₀`, a nonzero multiple `y x₀` regenerates `x₀`. -/
theorem exists_regen {T : Ideal S} (hT : IsAtom T) {x₀ y : S} (hx₀ : x₀ ∈ T) (hy : y * x₀ ≠ 0) :
    ∃ u, u * (y * x₀) = x₀ := by
  have hle : (Ideal.span {y * x₀} : Ideal S) ≤ T :=
    (Ideal.span_singleton_le_iff_mem _).mpr (T.mul_mem_left y hx₀)
  rcases hT.le_iff.mp hle with h | h
  · exact absurd (Ideal.span_singleton_eq_bot.mp h) hy
  · have : x₀ ∈ (Ideal.span {y * x₀} : Ideal S) := h ▸ hx₀
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨u, hu⟩

/-- **One row.**  For a minimal left ideal `T`, a map `φ : T → S` and a row idempotent `e`
(`eS` uniserial), `z ↦ φ(z) e` is a right multiplication. -/
theorem exists_row {ι : Type*} [Fintype ι] {f : ι → S} (hfi : ∀ b, IsIdempotentElem (f b))
    (hfs : ∑ b, f b = 1) (hru : ∀ b, RU (f b)) (hcs : IsCSRing S) (hC2 : IsC2Ring S)
    (hQC : IsQC S S) {e : S} (he : IsIdempotentElem e) (hrue : RU e) {T : Ideal S}
    (hT : IsAtom T) (φ : T →ₗ[S] S) : ∃ c, ∀ (x : S) (hx : x ∈ T), φ ⟨x, hx⟩ * e = x * c := by
  by_cases hA : ∃ x₀ ∈ T, x₀ * e ≠ 0
  · obtain ⟨x₀, hx₀, hk0⟩ := hA
    have hφ : ∀ (y : S) (hy : y * x₀ ∈ T), φ ⟨y * x₀, hy⟩ = y * φ ⟨x₀, hx₀⟩ := by
      intro y hy
      have : (⟨y * x₀, hy⟩ : T) = y • ⟨x₀, hx₀⟩ := Subtype.ext (by simp [smul_eq_mul])
      rw [this, map_smul, smul_eq_mul]
    have hl : ∀ y : S, y * (x₀ * e) = 0 → y * (φ ⟨x₀, hx₀⟩ * e) = 0 := by
      intro y hy
      have hyx : y * x₀ = 0 := by
        by_contra hne
        obtain ⟨u, hu⟩ := exists_regen hT hx₀ hne
        apply hk0
        calc x₀ * e = u * (y * x₀) * e := by rw [hu]
          _ = u * (y * (x₀ * e)) := by simp only [mul_assoc]
          _ = 0 := by rw [hy, mul_zero]
      have hmem : y * x₀ ∈ T := T.mul_mem_left y hx₀
      have h0 := hφ y hmem
      have : (⟨y * x₀, hmem⟩ : T) = 0 := Subtype.ext hyx
      rw [this, map_zero] at h0
      rw [← mul_assoc, ← h0, zero_mul]
    -- a row seeing `x₀ e`
    obtain ⟨b, hb⟩ : ∃ b, f b * (x₀ * e) ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hk0
      calc x₀ * e = (∑ b, f b) * (x₀ * e) := by rw [hfs, one_mul]
        _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun b _ => hne b
    obtain ⟨s, hs⟩ := row_step hcs hC2 he hrue (hfi b) (hru b)
      (by rw [mul_assoc, he.eq]) hl
    have hfx : f b * x₀ ≠ 0 := fun h => hb (by rw [← mul_assoc, h, zero_mul])
    obtain ⟨u, hu⟩ := exists_regen hT hx₀ hfx
    have hd : φ ⟨x₀, hx₀⟩ * e = x₀ * e * s := by
      have h1 : (1 - u * f b) * (x₀ * e) = 0 := by
        have : (1 - u * f b) * x₀ = 0 := by
          rw [sub_mul, one_mul, mul_assoc u, hu, sub_self]
        rw [← mul_assoc, this, zero_mul]
      have h2 := hl _ h1
      have h3 : (1 - u * f b) * (x₀ * e * s) = 0 := by rw [← mul_assoc, h1, zero_mul]
      have h5 : f b * (φ ⟨x₀, hx₀⟩ * e - x₀ * e * s) = 0 := by
        rw [mul_sub, hs]; simp only [mul_assoc, sub_self]
      have h4 : (1 - u * f b) * (φ ⟨x₀, hx₀⟩ * e - x₀ * e * s) = 0 := by
        rw [mul_sub, h2, h3, sub_zero]
      have h6 : φ ⟨x₀, hx₀⟩ * e - x₀ * e * s = u * (f b * (φ ⟨x₀, hx₀⟩ * e - x₀ * e * s)) := by
        rw [sub_mul (1 : S), one_mul, sub_eq_zero] at h4
        rw [← mul_assoc]; exact h4
      rw [h5, mul_zero] at h6
      exact sub_eq_zero.mp h6
    refine ⟨e * s, fun x hx => ?_⟩
    have hT' : T = Ideal.span {x₀} := by
      rcases hT.le_iff.mp ((Ideal.span_singleton_le_iff_mem T).mpr hx₀) with h | h
      · exact absurd (Ideal.span_singleton_eq_bot.mp h) (fun h0 => hk0 (by rw [h0, zero_mul]))
      · exact h.symm
    have hx' : x ∈ (Ideal.span {x₀} : Ideal S) := hT' ▸ hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
    rw [hφ y hx, mul_assoc, hd]
    simp only [mul_assoc]
  · push Not at hA
    have hD : IsCompl (Ideal.span {e} : Ideal S) (Ideal.span {1 - e}) :=
      IsIdempotentElem.isCompl_span_singleton_one_sub he
    have hRI := relInj_of_isSummand hQC (A := Ideal.span {1 - e}) (B := Ideal.span {e})
      ⟨_, hD⟩ hD.disjoint.symm
    have hx1 : ∀ x ∈ T, x * (1 - e) = x := fun x hx => by
      rw [mul_sub, mul_one, hA x hx, sub_zero]
    have hTle : T ≤ Ideal.span {1 - e} := fun x hx => by
      rw [← hx1 x hx]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hφX : ∀ y : T, φ y * e ∈ (Ideal.span {e} : Ideal S) := fun y =>
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    let fX : T →ₗ[S] (Ideal.span {e} : Ideal S) :=
      LinearMap.codRestrict _ ((LinearMap.mulRight S e) ∘ₗ φ) hφX
    obtain ⟨g, hg⟩ := hRI T hTle fX
    refine ⟨(g ⟨1 - e, Ideal.mem_span_singleton_self _⟩ : S), fun x hx => ?_⟩
    have h := congrArg Subtype.val (hg ⟨x, hx⟩)
    have hsm : (Submodule.inclusion hTle ⟨x, hx⟩ : ↥(Ideal.span {1 - e} : Ideal S)) =
        x • ⟨1 - e, Ideal.mem_span_singleton_self _⟩ :=
      Subtype.ext (by simp [smul_eq_mul, hx1 x hx])
    rw [hsm, map_smul] at h
    exact h.symm

/-- **Core (mirrored).**  A left continuous ring with uniserial rows `f_b S` is left
mininjective. -/
theorem core {ι : Type*} [Fintype ι] {f : ι → S} (hfi : ∀ b, IsIdempotentElem (f b))
    (hfs : ∑ b, f b = 1) (hru : ∀ b, RU (f b)) (h92 : P_92.left S) : P_179.left S := by
  obtain ⟨hcs, hC2⟩ := (p92_left_iff S).mp h92
  have hQC : IsQC S S := isQC_of_P_109 (T_138 h92)
  intro T hT φ
  choose c hc using fun l => exists_row hfi hfs hru hcs hC2 hQC (hfi l) (hru l) hT φ
  refine ⟨LinearMap.mulRight S (∑ l, c l), fun x hx => ?_⟩
  rw [LinearMap.mulRight_apply, Finset.mul_sum]
  calc ∑ l, x * c l = ∑ l, φ ⟨x, hx⟩ * f l := Finset.sum_congr rfl fun l _ => (hc l x hx).symm
    _ = φ ⟨x, hx⟩ := by rw [← Finset.mul_sum, hfs, mul_one]

end SerialContMinInj

open MulOpposite NoethSerial SerialContMinInj in
/-- Left-handed (mirror) form: serial (R) ∧ continuous (L) ⟹ mininjective (L). -/
theorem T_101925_left (R : Type u) [Ring R] :
    P_77.right R ∧ P_92.left R → P_179.left R := by
  rintro ⟨h77r, h92⟩
  obtain ⟨ι, _, x, hx, hxcu⟩ := exists_family_left (R := Rᵐᵒᵖ) h77r
  refine core (f := fun l => unop (x l)) (fun l => ?_) ?_ (fun l => ru_unop (hxcu l)) h92
  · have := (hx.idem l).eq
    change unop (x l) * unop (x l) = unop (x l)
    rw [← unop_mul, this]
  · simpa using congrArg unop hx.complete

open MulOpposite NoethSerial SerialContMinInj in
/-- **T_101925**: serial (L) ∧ continuous (R) ⟹ mininjective (R) (side codes `2 ∧ 3 ⟹ 3`). -/
@[dart_ring_theorem]
theorem T_101925 (R : Type u) [Ring R] :
    P_77.left R ∧ P_92.right R → P_179.right R := by
  rintro ⟨h77l, h92⟩
  obtain ⟨ι, _, x, hx, hxcu⟩ := exists_family_left h77l
  refine core (f := fun l => op (x l)) (fun l => ?_) ?_ (fun l => ru_op (hxcu l)) h92
  · have := (hx.idem l).eq
    change op (x l) * op (x l) = op (x l)
    rw [← op_mul, this]
  · simpa using congrArg op hx.complete

end DartLean
