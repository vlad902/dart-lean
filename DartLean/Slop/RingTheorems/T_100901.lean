module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Annihilators.ArmendarizAbelian
public import DartLean.Slop.Injectivity.IkedaDuality

@[expose] public section

universe u

namespace DartLean

/-! # `T_100901` — Armendariz ∧ right P-injective ∧ right CS ⟹ left Bezout ∧ left distributive

**Citation.** None; the argument is this project's own.

**Proof.** Write `r(x) = {t | x t = 0}`.
0. Armendariz rings are abelian (`P155.commute_of_P_155`).
1. For `a, b`: `a·r(b) ∩ b·r(a) = 0`.  If `z = a d = b c'` with `b d = 0`, `a c' = 0`, then
   `(a + b X)(-c' + d X) = 0`, and Armendariz gives `a d = 0`.
2. By right CS, the right ideal `I = a·r(b)` is essential in a summand `eR` (`e` idempotent,
   central by 0; `e = 0` if `I = 0`), and `J = b·r(a)` in `fR`.  If `ef ≠ 0`, essentiality twice
   produces a nonzero element of `I ∩ J`, against 1; so `ef = 0`.  Put `g = 1 - e - f`.
3. `I ⊆ eR` gives `r((1-e)b) ⊆ r((1-e)a)`, so by right P-injectivity
   (`exists_eq_mul_of_rightAnn_le`) `(1-e)a ∈ R(1-e)b`; likewise `(1-f)b ∈ R(1-f)a`.
   Multiplying by central idempotents: `eb ∈ R·ea`, `fa ∈ R·fb`, `ga ∈ R·gb`, `gb ∈ R·ga`.
4. (Left Bezout.) `c = ea + fb + ga` has `Ra + Rb = Rc`.
5. (Left distributive.) `e + g` and `f` sum to `1` with `(e+g)b ∈ Ra` and `fa ∈ Rb`; for
   `x = j + k ∈ L ⊓ (J ⊔ K)` take `a = j`, `b = k`: `x = (e+g)x + fx` with `(e+g)x ∈ L ⊓ J`,
   `fx ∈ L ⊓ K`.

The sides do not mirror within the statement: right-sided injectivity controls principal *left*
ideals.  The mirror `T_100901_right` is the same theorem for `Rᵐᵒᵖ`. -/

namespace T_100901

open Polynomial MulOpposite

variable {R : Type u} [Ring R]

/-- Linear Armendariz: `(a + bX)(c + dX) = 0` forces `a d = 0`. -/
theorem mul_eq_zero_of_linear (h : P_155 R) {a b c d : R} (h0 : a * c = 0)
    (h1 : a * d + b * c = 0) (h2 : b * d = 0) : a * d = 0 := by
  have hfg : (C a + C b * X) * (C c + C d * X) = 0 := by
    have : (C a + C b * X) * (C c + C d * X) =
        C (a * c) + C (a * d + b * c) * X + C (b * d) * X ^ 2 := by
      simp only [add_mul, mul_add, C_add, C_mul, pow_two, mul_assoc, X_mul_C]
      rw [← mul_assoc X (C d) X, X_mul_C, mul_assoc]
      abel
    rw [this, h0, h1, h2]
    simp
  have := h _ _ hfg 0 1
  simpa using this

/-- Step 1: `a·r(b) ∩ b·r(a) = 0`. -/
theorem eq_zero_of_mem_inter (h : P_155 R) {a b d c' : R} (hbd : b * d = 0) (hac : a * c' = 0)
    (hz : a * d = b * c') : a * d = 0 :=
  mul_eq_zero_of_linear h (c := -c') (b := b) (by simp [hac])
    (by rw [hz, mul_neg, add_neg_cancel]) hbd

/-- The right ideal `a·r(b)`, as a left ideal of `Rᵐᵒᵖ`. -/
def annIdeal (a b : R) : Ideal Rᵐᵒᵖ where
  carrier := {x | ∃ d : R, b * d = 0 ∧ x.unop = a * d}
  add_mem' := by
    rintro x y ⟨d, hd, hx⟩ ⟨d', hd', hy⟩
    exact ⟨d + d', by rw [mul_add, hd, hd', add_zero], by
      rw [unop_add, hx, hy, mul_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro s x ⟨d, hd, hx⟩
    exact ⟨d * s.unop, by rw [← mul_assoc, hd, zero_mul], by
      rw [smul_eq_mul, unop_mul, hx, mul_assoc]⟩

theorem op_mem_annIdeal {a b d : R} (hd : b * d = 0) : op (a * d) ∈ annIdeal a b :=
  ⟨d, hd, rfl⟩

/-- Right CS, elementwise: every right ideal `I` lies in some `eR` (`e` idempotent) in which it
is essential. -/
theorem exists_idempotent_of_P_110_right (hcs : P_110.right R) (I : Ideal Rᵐᵒᵖ) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ x ∈ I, e * x.unop = x.unop) ∧
      ∀ z : R, e * z = z → z ≠ 0 → ∃ t : R, op (z * t) ∈ I ∧ z * t ≠ 0 := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · refine ⟨0, IsIdempotentElem.zero, fun x hx => ?_, fun z hz hz0 => ?_⟩
    · rw [Submodule.mem_bot] at hx; simp [hx]
    · exact absurd (by simpa using hz.symm) hz0
  obtain ⟨D, ⟨D', hc⟩, hID, hess⟩ := hcs I hI
  obtain ⟨ε, hε, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hc
  have hmem : ∀ y : Rᵐᵒᵖ, y ∈ Ideal.span {ε} ↔ ε.unop * y.unop = y.unop := by
    intro y
    refine ⟨fun hy => ?_, fun hy => Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩⟩
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      rw [unop_mul, ← mul_assoc, ← unop_mul, hε.eq]
    · apply unop_injective; rw [unop_mul, hy]
  refine ⟨ε.unop, by rw [IsIdempotentElem, ← unop_mul, hε.eq], fun x hx => (hmem x).mp (hID hx),
    fun z hz hz0 => ?_⟩
  have hK : Ideal.span {op z} ≤ Ideal.span {ε} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hmem (op z)).mpr hz
  have hK0 : Ideal.span {op z} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact fun h => hz0 (op_injective h)
  obtain ⟨y, ⟨hyI, hyK⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hK hK0)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hyK
  refine ⟨s.unop, hyI, fun h => hy0 ?_⟩
  apply unop_injective
  simpa using h

/-- Step 3: with `e` central idempotent and `a·r(b) ⊆ eR`, `(1-e)a ∈ R(1-e)b`. -/
theorem exists_one_sub_mul (hp : P_95.right R) {e : R} (he : IsIdempotentElem e)
    (hc : ∀ r : R, e * r = r * e) {a b : R}
    (hI : ∀ d : R, b * d = 0 → e * (a * d) = a * d) :
    ∃ c : R, (1 - e) * a = c * ((1 - e) * b) := by
  have hc' : ∀ r : R, (1 - e) * r = r * (1 - e) := fun r => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  refine exists_eq_mul_of_rightAnn_le hp fun t ht => ?_
  have hb : b * ((1 - e) * t) = 0 := by rw [← mul_assoc, ← hc', ht]
  have hy := hI _ hb
  set y := a * ((1 - e) * t) with hy_def
  have key : (1 - e) * a = a * (1 - e) := hc' a
  have hy1 : (1 - e) * y = y := by
    rw [hy_def, ← mul_assoc, key, mul_assoc, ← mul_assoc (1 - e) (1 - e) t, he'.eq]
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hy0 : y = 0 :=
    calc y = e * y := hy.symm
      _ = e * ((1 - e) * y) := by rw [hy1]
      _ = 0 := by rw [← mul_assoc, h0, zero_mul]
  rw [key, mul_assoc]; exact hy0

/-- Steps 0–3: the idempotent decomposition attached to a pair `a, b`. -/
theorem exists_split (h155 : P_155 R) (hp : P_95.right R) (hcs : P_110.right R) (a b : R) :
    ∃ e f : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧ e * f = 0 ∧
      (∀ r, e * r = r * e) ∧ (∀ r, f * r = r * f) ∧
      (∃ c, (1 - e) * a = c * ((1 - e) * b)) ∧ (∃ c, (1 - f) * b = c * ((1 - f) * a)) := by
  obtain ⟨e, he, heI, heE⟩ := exists_idempotent_of_P_110_right hcs (annIdeal a b)
  obtain ⟨f, hf, hfJ, hfE⟩ := exists_idempotent_of_P_110_right hcs (annIdeal b a)
  have hce : ∀ r, e * r = r * e := P155.commute_of_P_155 h155 he
  have hcf : ∀ r, f * r = r * f := P155.commute_of_P_155 h155 hf
  -- `I ∩ J = 0`
  have hIJ : ∀ x : R, op x ∈ annIdeal a b → op x ∈ annIdeal b a → x = 0 := by
    rintro x ⟨d, hd, hx⟩ ⟨c', hc', hx'⟩
    simp only [unop_op] at hx hx'
    rw [hx]
    exact eq_zero_of_mem_inter h155 hd hc' (hx ▸ hx')
  have hef : e * f = 0 := by
    by_contra hne
    obtain ⟨t, htI, ht0⟩ := heE (e * f) (by rw [← mul_assoc, he.eq]) hne
    have hw : f * (e * f * t) = e * f * t := by
      rw [← mul_assoc, ← mul_assoc, ← hce f, mul_assoc e f f, hf.eq]
    obtain ⟨t', htJ, ht'0⟩ := hfE _ hw ht0
    have hI' : op (e * f * t * t') ∈ annIdeal a b := by
      have := (annIdeal a b).smul_mem (op t') htI
      simpa [smul_eq_mul] using this
    exact ht'0 (hIJ _ hI' htJ)
  refine ⟨e, f, he, hf, hef, hce, hcf, exists_one_sub_mul hp he hce fun d hd => ?_,
    exists_one_sub_mul hp hf hcf fun d hd => ?_⟩
  · exact heI _ (op_mem_annIdeal hd)
  · exact hfJ _ (op_mem_annIdeal hd)

/-- Steps 4–5 in elementwise form: for every `a, b` there are `c`, `s` with `Ra + Rb = Rc`,
`s b ∈ Ra` and `(1 - s) a ∈ Rb`. -/
theorem exists_bezout_stephenson (h155 : P_155 R) (hp : P_95.right R) (hcs : P_110.right R)
    (a b : R) :
    ∃ c s : R, a ∈ Ideal.span {c} ∧ b ∈ Ideal.span {c} ∧ c ∈ Ideal.span {a} ⊔ Ideal.span {b} ∧
      s * b ∈ Ideal.span {a} ∧ (1 - s) * a ∈ Ideal.span {b} := by
  obtain ⟨e, f, he, hf, hef, hce, hcf, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := exists_split h155 hp hcs a b
  set g := 1 - e - f with hg
  have hge : g * e = 0 := by rw [hg, sub_mul, sub_mul, one_mul, he.eq, sub_self, hcf e, hef,
    sub_zero]
  have hgf : g * f = 0 := by rw [hg, sub_mul, sub_mul, one_mul, hf.eq, hef, sub_zero, sub_self]
  have hcg : ∀ r, g * r = r * g := fun r => by
    rw [hg, sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hce, hcf]
  have hfe : f * e = 0 := by rw [hcf, hef]
  have hg1e : g * (1 - e) = g := by rw [mul_sub, mul_one, hge, sub_zero]
  have hf1e : f * (1 - e) = f := by rw [mul_sub, mul_one, hfe, sub_zero]
  have hg1f : g * (1 - f) = g := by rw [mul_sub, mul_one, hgf, sub_zero]
  have he1f : e * (1 - f) = e := by rw [mul_sub, mul_one, hef, sub_zero]
  -- `ga = c₁ g b`, `fa = c₁ f b`, `gb = c₂ g a`, `eb = c₂ e a`
  have hga : g * a = c₁ * (g * b) := by
    rw [← hg1e, mul_assoc, hc₁, ← mul_assoc, hcg, mul_assoc, ← mul_assoc g, hg1e]
  have hfa : f * a = c₁ * (f * b) := by
    rw [← hf1e, mul_assoc, hc₁, ← mul_assoc, hcf, mul_assoc, ← mul_assoc f, hf1e]
  have hgb : g * b = c₂ * (g * a) := by
    rw [← hg1f, mul_assoc, hc₂, ← mul_assoc, hcg, mul_assoc, ← mul_assoc g, hg1f]
  have heb : e * b = c₂ * (e * a) := by
    rw [← he1f, mul_assoc, hc₂, ← mul_assoc, hce, mul_assoc, ← mul_assoc e, he1f]
  have hsum : e + f + g = 1 := by rw [hg]; abel
  have hsplit : ∀ x : R, x = e * x + f * x + g * x := fun x => by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  set c := e * a + f * b + g * a with hc
  have hec : e * c = e * a := by
    rw [hc, mul_add, mul_add, ← mul_assoc, he.eq, ← mul_assoc, hef, zero_mul, ← mul_assoc,
      hce g, hge, zero_mul, add_zero, add_zero]
  have hfc : f * c = f * b := by
    rw [hc, mul_add, mul_add, ← mul_assoc, hfe, zero_mul, ← mul_assoc, hf.eq, ← mul_assoc,
      hcf g, hgf, zero_mul, zero_add, add_zero]
  have hgc : g * c = g * a := by
    have hgg : g * g = g := by
      have : IsIdempotentElem g := by
        rw [hg, sub_sub]
        refine IsIdempotentElem.one_sub ?_
        exact he.add hf (by rw [hef, hfe, add_zero])
      exact this.eq
    rw [hc, mul_add, mul_add, ← mul_assoc, hge, zero_mul, ← mul_assoc, hgf, zero_mul, ← mul_assoc,
      hgg]
    simp
  have mem_c : ∀ r : R, r * c ∈ Ideal.span {c} := fun r => Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  refine ⟨c, e + g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit a]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · rw [← hec]; exact mem_c _
    · rw [hfa, ← hfc, ← mul_assoc]; exact mem_c _
    · rw [← hgc]; exact mem_c _
  · rw [hsplit b]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · rw [heb, ← hec, ← mul_assoc]; exact mem_c _
    · rw [← hfc]; exact mem_c _
    · rw [hgb, ← hgc, ← mul_assoc]; exact mem_c _
  · refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨e, rfl⟩)
    · exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨f, rfl⟩)
    · exact Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨g, rfl⟩)
  · rw [add_mul, heb, hgb, ← mul_assoc, ← mul_assoc]
    exact Ideal.add_mem _ (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
      (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)
  · have : 1 - (e + g) = f := by rw [← hsum]; abel
    rw [this, hfa, ← mul_assoc]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩

theorem P_67_left (h155 : P_155 R) (hp : P_95.right R) (hcs : P_110.right R) : P_67.left R :=
  IsBezout.of_span_pair_isPrincipal fun a b => by
    obtain ⟨c, -, ha, hb, hc, -, -⟩ := exists_bezout_stephenson h155 hp hcs a b
    refine ⟨⟨c, le_antisymm ?_ ?_⟩⟩
    · exact Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩)
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      rw [Ideal.span_insert]
      exact hc

theorem P_104_left (h155 : P_155 R) (hp : P_95.right R) (hcs : P_110.right R) :
    P_104.left R := by
  intro L J K
  refine le_antisymm (fun x ⟨hxL, hxJK⟩ => ?_)
    (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hxJK
  obtain ⟨-, s, -, -, -, hs, hs'⟩ := exists_bezout_stephenson h155 hp hcs j k
  have hsJ : s * (j + k) ∈ J := by
    rw [mul_add]
    refine J.add_mem (J.smul_mem s hj) ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hs
    rw [← hr]; exact J.smul_mem r hj
  have hsK : (1 - s) * (j + k) ∈ K := by
    rw [mul_add]
    refine K.add_mem ?_ (K.smul_mem _ hk)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hs'
    rw [← hr]; exact K.smul_mem r hk
  have hx : j + k = s * (j + k) + (1 - s) * (j + k) := by rw [← add_mul]; simp
  rw [hx]
  exact Submodule.add_mem_sup ⟨L.smul_mem s hxL, hsJ⟩ ⟨L.smul_mem _ hxL, hsK⟩

end T_100901

/-- **`T_100901`**: Armendariz ∧ right P-injective ∧ right CS ⟹ left Bezout ∧ left
distributive. -/
@[dart_ring_theorem]
theorem T_100901 {R : Type u} [Ring R] (h : P_155 R ∧ P_95.right R ∧ P_110.right R) :
    P_67.left R ∧ P_104.left R :=
  ⟨T_100901.P_67_left h.1 h.2.1 h.2.2, T_100901.P_104_left h.1 h.2.1 h.2.2⟩

/-- The mirror of `T_100901`: Armendariz ∧ left P-injective ∧ left CS ⟹ right Bezout ∧ right
distributive. -/
theorem T_100901_right {R : Type u} [Ring R] (h : P_155 R ∧ P_95.left R ∧ P_110.left R) :
    P_67.right R ∧ P_104.right R := by
  obtain ⟨h155, hp, hcs⟩ := h
  have := T_100901 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_155).mp h155,
    (RingProperty.left_iff_right_op R).mp hp, (RingProperty.left_iff_right_op R).mp hcs⟩
  exact ⟨(RingProperty.right_iff_left_op R).mpr this.1, (RingProperty.right_iff_left_op R).mpr this.2⟩

end DartLean
