module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Socle.TopSimpleSocleHelpers
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101353` — top simple ∧ left FI-injective ∧ ¬left uniform ⟹ left self-injective

**Strengthened** from the pending form *top simple ∧ FI (L) ∧ ¬local ⟹ SI (L)*: the hypothesis
`¬ local` is replaced by the weaker `¬ uniform (L)` (`P_105.left`).  A left P-injective, left
uniform ring is local (already a consequence of the rule base), so `¬ local` implies
`¬ uniform (L)` for these rings.  Equivalently: a top simple left FI-injective ring is left uniform
or left self-injective.

**Proof** (no published source is known).  Left-handed throughout: `Ideal R` is the lattice of
left ideals and `P_108.left R` makes every left-linear map out of a left ideal with finitely
generated image a right multiplication.

1. *Fullness* (`exists_sum_mul_mul_eq_one_of_P_29`): every `x ∉ J` satisfies `1 = ∑ sᵢ x tᵢ`.
2. *Projection closure* (`exists_not_mem_jacobson_disjoint`).  Let `a ≠ 0` and `Y` a left ideal
   with `R a ∩ Y = 0`.  Take `K ⊇ Y` maximal with `K ∩ R a = 0`; FI on the projection
   `K ⊕ R a → R a` gives `e` with `K e = 0`, `a e = a`.  Then `e ∉ J` (else `a (1 - e) = 0` with
   `1 - e` a unit), and `R e ∩ K = 0`: if `r e ∈ K`, every `p = k + s r ∈ R a ∩ (K + R r)` has
   `p = p e = s r e ∈ K`, so `p = 0`; maximality puts `r ∈ K`, whence `r e = 0`.
3. *Two independent full elements.*  A non-uniform `R` has `R a ∩ R b = 0` with `a, b ≠ 0`.  Step 2
   for `(a, R b)` gives `e ∉ J` with `R e ∩ R b = 0`, then for `(b, R e)` gives `g ∉ J` with
   `R g ∩ R e = 0`.
4. *Graph trick* (`exists_mul_of_disjoint_span`).  Let `R w ∩ R g = 0`, `1 = ∑ aᵢ g bᵢ`, and
   `φ : T → R` with `φ t = 0` whenever `t w = 0`.  The graph `Γᵢ = {t w + φ(t) aᵢ g}` meets `R g`
   trivially, so FI on `Γᵢ ⊕ R g → R g` gives `cᵢ` with `t w cᵢ = -φ(t) aᵢ g`; hence
   `φ(t) = ∑ φ(t) aᵢ g bᵢ = t w d` with `d = -∑ cᵢ bᵢ`.
5. *Baer, by induction* (`exists_mul_of_list`).  For `1 = ∑ uⱼ e vⱼ` put `wⱼ = uⱼ e`, so
   `R wⱼ ∩ R g = 0` and `t = ∑ t wⱼ vⱼ`.  Induct on the list of `wⱼ`: a map `φ : T → R` vanishing
   on `{t | t wⱼ = 0 ∀ j}` is a right multiplication.  For `w :: L`, the induction hypothesis on
   `T₁ = {t ∈ T | t w = 0}` gives `φ = (· c₁)` on `T₁`, and step 4 applied to `φ - (· c₁)` gives
   `φ(t) = t (c₁ + w d)`.  With the full list the vanishing hypothesis is automatic, so Baer's
   criterion makes `R` left self-injective.
-/

namespace TopSimpleFI

variable {R : Type u} [Ring R]

/-- **Projection closure.**  In a left FI-injective ring, for `a ≠ 0` and a left ideal `Y` with
`R a ∩ Y = 0` there is `e ∉ J(R)` with `R e ∩ Y = 0`. -/
theorem exists_not_mem_jacobson_disjoint (h : P_108.left R) {a : R} (ha : a ≠ 0) {Y : Ideal R}
    (hY : Disjoint (Ideal.span {a}) Y) :
    ∃ e : R, e ∉ Ring.jacobson R ∧ Disjoint (Ideal.span {e}) Y := by
  obtain ⟨K, hYK, hmax⟩ := exists_maximal_disjoint_of_le hY
  obtain ⟨e, hKe, hae⟩ := FIInjective.exists_mul_of_disjoint h hmax.1.symm
    (Submodule.fg_span_singleton a)
  have hae' : a * e = a := hae a (Ideal.mem_span_singleton_self a)
  refine ⟨e, fun heJ => ha ?_, ?_⟩
  · have h0 : a * (1 - e) = 0 := by rw [mul_sub, mul_one, hae', sub_self]
    exact (isUnit_one_sub_of_mem_jacobson heJ).mul_left_eq_zero.mp h0
  · refine Disjoint.mono_right hYK (Submodule.disjoint_def.mpr fun x hxe hxK => ?_)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxe
    have hdisj : Disjoint (Ideal.span {a}) (K ⊔ Ideal.span {r}) := by
      refine Submodule.disjoint_def.mpr fun p hpa hpKr => ?_
      obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.mp hpKr
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      have hpe : (k + s * r) * e = k + s * r := hae _ hpa
      have hmem : k + s * r ∈ K := by
        rw [← hpe, add_mul, hKe k hk, zero_add, mul_assoc]
        exact Ideal.mul_mem_left K s hxK
      exact Submodule.disjoint_def.mp hmax.1 _ hpa hmem
    have hrK : r ∈ K := hmax.2 hdisj le_sup_left
      (Submodule.mem_sup_right (Ideal.mem_span_singleton_self r))
    exact hKe r hrK

/-- **Graph trick.**  In a left FI-injective ring, let `R w ∩ R g = 0` with `g` full
(`1 = ∑ aᵢ g bᵢ`).  A left-linear `φ : T → R` that vanishes wherever `t w = 0` is
`t ↦ t w d` for some `d`. -/
theorem exists_mul_of_disjoint_span (h : P_108.left R) {g w : R}
    (hgw : Disjoint (Ideal.span {w}) (Ideal.span {g})) {n : ℕ} (a b : Fin n → R)
    (hab : ∑ i, a i * g * b i = 1) (T : Ideal R) (φ : T →ₗ[R] R)
    (hφ : ∀ t : T, (t : R) * w = 0 → φ t = 0) : ∃ d : R, ∀ t : T, φ t = t * w * d := by
  -- the graph maps `t ↦ t w + φ(t) aᵢ g`
  let f : Fin n → (T →ₗ[R] R) := fun i =>
    (LinearMap.toSpanSingleton R R w).comp T.subtype +
      (LinearMap.toSpanSingleton R R (a i * g)).comp φ
  have hf : ∀ i (t : T), f i t = t * w + φ t * (a i * g) := fun i t => rfl
  have hdisj : ∀ i, Disjoint (LinearMap.range (f i)) (Ideal.span {g}) := by
    intro i
    refine Submodule.disjoint_def.mpr fun x hx hxg => ?_
    obtain ⟨t, rfl⟩ := hx
    rw [hf] at hxg ⊢
    have htw : (t : R) * w ∈ Ideal.span {g} := by
      have hm : φ t * (a i * g) ∈ Ideal.span {g} := by
        rw [← mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
      simpa using sub_mem hxg hm
    have h0 : (t : R) * w = 0 := Submodule.disjoint_def.mp hgw _
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w)) htw
    rw [h0, hφ t h0, zero_mul, zero_add]
  choose c hc using fun i => FIInjective.exists_mul_of_disjoint h (hdisj i)
    (Submodule.fg_span_singleton g)
  refine ⟨-∑ i, c i * b i, fun t => ?_⟩
  have key : ∀ i, φ t * a i * g = -((t : R) * w * c i) := by
    intro i
    have h1 := (hc i).1 _ ⟨t, rfl⟩
    have h2 : φ t * (a i * g) * c i = φ t * (a i * g) := (hc i).2 _ (by
      rw [← mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g))
    rw [hf, add_mul, h2] at h1
    rw [mul_assoc (φ t)]
    exact eq_neg_of_add_eq_zero_right h1
  calc φ t = φ t * ∑ i, a i * g * b i := by rw [hab, mul_one]
    _ = ∑ i, φ t * a i * g * b i := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = ∑ i, -((t : R) * w * c i) * b i := by simp only [key]
    _ = t * w * -∑ i, c i * b i := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [neg_mul, mul_assoc]

/-- **Induction over a list of elements independent from a full `g`.**  If every `R w` (`w ∈ L`)
meets `R g` trivially, a left-linear `φ : T → R` vanishing on `{t | t w = 0 ∀ w ∈ L}` is a right
multiplication. -/
theorem exists_mul_of_list (h : P_108.left R) {g : R} {n : ℕ} (a b : Fin n → R)
    (hab : ∑ i, a i * g * b i = 1) (L : List R)
    (hL : ∀ w ∈ L, Disjoint (Ideal.span {w}) (Ideal.span {g})) :
    ∀ (T : Ideal R) (φ : T →ₗ[R] R), (∀ t : T, (∀ w ∈ L, (t : R) * w = 0) → φ t = 0) →
      ∃ c : R, ∀ t : T, φ t = t * c := by
  induction L with
  | nil => exact fun T φ hφ => ⟨0, fun t => by rw [hφ t (by simp), mul_zero]⟩
  | cons w L ih =>
    intro T φ hφ
    let T₁ : Ideal R := T ⊓ LinearMap.ker (LinearMap.toSpanSingleton R R w)
    have hT₁ : ∀ x : T₁, (x : R) * w = 0 := fun x => x.property.2
    let φ₁ : T₁ →ₗ[R] R := φ.comp (Submodule.inclusion inf_le_left)
    obtain ⟨c₁, hc₁⟩ := ih (fun w' hw' => hL w' (List.mem_cons_of_mem w hw')) T₁ φ₁
      fun x hx => hφ _ fun w' hw' => by
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact hT₁ x
        · exact hx w' hw'
    let ψ : T →ₗ[R] R := φ - (LinearMap.toSpanSingleton R R c₁).comp T.subtype
    have hψ : ∀ t : T, ψ t = φ t - t * c₁ := fun t => rfl
    obtain ⟨d, hd⟩ := exists_mul_of_disjoint_span h (hL w List.mem_cons_self) a b hab T ψ
      fun t htw => by
        rw [hψ]
        have hmem : (t : R) ∈ T₁ := ⟨t.property, htw⟩
        have := hc₁ ⟨t, hmem⟩
        change φ (Submodule.inclusion inf_le_left ⟨(t : R), hmem⟩) = _ at this
        rw [show Submodule.inclusion inf_le_left ⟨(t : R), hmem⟩ = t from rfl] at this
        rw [this, sub_self]
    refine ⟨c₁ + w * d, fun t => ?_⟩
    have := hd t
    rw [hψ, sub_eq_iff_eq_add] at this
    rw [this, mul_add, mul_assoc]
    abel

/-- **The engine.**  A left FI-injective ring with full elements `e, g` (`R e R = R g R = R`)
such that `R e ∩ R g = 0` is left self-injective. -/
theorem injective_of_disjoint_full (h : P_108.left R) {e g : R}
    (heg : Disjoint (Ideal.span {e}) (Ideal.span {g})) {n m : ℕ} (a b : Fin n → R)
    (hab : ∑ i, a i * g * b i = 1) (u v : Fin m → R) (huv : ∑ j, u j * e * v j = 1) :
    Module.Injective R R := by
  refine Module.Baer.injective fun T φ => ?_
  have hL : ∀ w ∈ List.ofFn (fun j => u j * e),
      Disjoint (Ideal.span {w}) (Ideal.span {g}) := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    refine heg.mono_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
  obtain ⟨c, hc⟩ := exists_mul_of_list h a b hab _ hL T φ fun t ht => by
    have ht0 : (t : R) = 0 := by
      calc (t : R) = t * ∑ j, u j * e * v j := by rw [huv, mul_one]
        _ = ∑ j, t * (u j * e) * v j := by rw [Finset.mul_sum]; simp only [mul_assoc]
        _ = 0 := Finset.sum_eq_zero fun j _ => by
          rw [ht _ (List.mem_ofFn.mpr ⟨j, rfl⟩), zero_mul]
    rw [show t = 0 from Subtype.ext ht0, map_zero]
  exact ⟨LinearMap.toSpanSingleton R R c, fun x hx => (hc ⟨x, hx⟩).symm⟩

/-- **Top simple ∧ left FI-injective ∧ ¬ left uniform ⟹ left self-injective.** -/
theorem injective_of_P_29 (h29 : P_29 R) (h : P_108.left R) (h105 : ¬ P_105.left R) :
    Module.Injective R R := by
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hnt : Nontrivial R := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact not_subsingleton (R ⧸ Ring.jacobson R) Ideal.Quotient.mk_surjective.subsingleton
  obtain ⟨I, J, hI, hJ, hIJ⟩ : ∃ I J : Ideal R, I ≠ ⊥ ∧ J ≠ ⊥ ∧ I ⊓ J = ⊥ := by
    by_contra hcon
    push Not at hcon
    exact h105 ⟨hnt, hcon⟩
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨y, hyJ, hy0⟩ := (Submodule.ne_bot_iff J).mp hJ
  have hxy : Disjoint (Ideal.span {x}) (Ideal.span {y}) :=
    (disjoint_iff.mpr hIJ).mono ((Ideal.span_singleton_le_iff_mem _).mpr hxI)
      ((Ideal.span_singleton_le_iff_mem _).mpr hyJ)
  obtain ⟨e, heJ, hey⟩ := exists_not_mem_jacobson_disjoint h hx0 hxy
  obtain ⟨g, hgJ, hge⟩ := exists_not_mem_jacobson_disjoint h hy0 hey.symm
  obtain ⟨n, a, b, hab⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 hgJ
  obtain ⟨m, u, v, huv⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 heJ
  exact injective_of_disjoint_full h hge.symm a b hab u v huv

end TopSimpleFI

/-- `T_101353`: top simple ∧ FI-injective (L) ∧ ¬ uniform (L) ⟹ self-injective (L). -/
@[dart_ring_theorem]
theorem T_101353 {R : Type u} [Ring R] :
    P_29 R ∧ P_108.left R ∧ ¬ P_105.left R → P_80.left R :=
  fun ⟨h29, h, h105⟩ => TopSimpleFI.injective_of_P_29 h29 h h105

end DartLean
