module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101347` — reversible ∧ right FI-injective ⟹ left simple-injective

**Proof** (no published source is known).  Let `R` be reversible (`a b = 0 ⟹ b a = 0`) and
right FI-injective.

0. *Graph form of right FI.*  If `P ⊆ R × R` is a right submodule that is the graph of a
   function (`(0, b) ∈ P ⟹ b = 0`) with image exactly `c R`, there is `e` with `b = e a` on `P`.
1. Reversible rings are semicommutative, so `a y = 0 ⟹ a r y = 0`; with (0) on the graph
   `{(a r, a r' r)}` this gives `a r' ∈ R a`: every left ideal is two-sided.
2. Let `T` be a left ideal and `f : T → R` left-linear with simple image; pick `u ∈ T` with
   `s = f u ≠ 0`, so `f(T) = R s`.  If `s y ≠ 0` then `s = s y q` for some `q` (reversibility
   and simplicity of `R s`).  Hence `s ∈ u R`: otherwise `u R ∩ s R = 0`, and (0) on the graph
   `{(u x + s y, s y)}` gives `d` with `d u = 0`, `d s = s`, so `s = d f(u) = f(d u) = 0`.
   Fix `c₀` with `u c₀ = s`.
3. For `y ∈ u R ∩ ker f`, `y = r u` by (1) and `y c₀ = r s = f y = 0`, so `c₀ y = 0`.  So (0)
   applies to the graph `{(u x + k, c₀ u x) : k ∈ ker f}` and gives `e` with `e u = c₀ u`,
   `e (ker f) = 0`; by reversibility `u e = s` and `(ker f) e = 0`.
4. For `t ∈ T` write `f t = r s`; then `k = t - r u ∈ ker f` and `t e = r s + k e = f t`. ∎ -/

namespace ReversibleFISimpleInjective

open MulOpposite IdealHomExtension

variable {R : Type u} [Ring R]

/-- **Graph form of right FI-injectivity.** -/
theorem exists_of_graph (h108 : P_108.right R) (P : Set (R × R))
    (h0 : ((0 : R), (0 : R)) ∈ P)
    (hadd : ∀ p ∈ P, ∀ q ∈ P, p + q ∈ P) (hmul : ∀ p ∈ P, ∀ r : R, (p.1 * r, p.2 * r) ∈ P)
    (hfun : ∀ b : R, ((0 : R), b) ∈ P → b = 0) (c : R) (hc : ∀ p ∈ P, ∃ r, p.2 = c * r)
    (a₀ : R) (ha₀ : (a₀, c) ∈ P) : ∃ e : R, ∀ p ∈ P, p.2 = e * p.1 := by
  classical
  have hneg : ∀ p ∈ P, (p.1 * (-1), p.2 * (-1)) ∈ P := fun p hp => hmul p hp (-1)
  have huniq : ∀ a b b' : R, (a, b) ∈ P → (a, b') ∈ P → b = b' := by
    intro a b b' hb hb'
    have := hfun (b + b' * (-1)) (by
      have h := hadd _ hb _ (hneg _ hb')
      simpa using h)
    simpa [sub_eq_zero] using (show b - b' = 0 by simpa [sub_eq_add_neg] using this)
  let T : Ideal Rᵐᵒᵖ :=
    { carrier := {x | ∃ b, (unop x, b) ∈ P}
      add_mem' := by
        rintro x y ⟨b, hb⟩ ⟨b', hb'⟩
        exact ⟨b + b', by simpa using hadd _ hb _ hb'⟩
      zero_mem' := ⟨0, by simpa using h0⟩
      smul_mem' := by
        rintro r x ⟨b, hb⟩
        exact ⟨b * unop r, by simpa using hmul _ hb (unop r)⟩ }
  have hT : ∀ x : T, (unop (x : Rᵐᵒᵖ), Classical.choose x.property) ∈ P := fun x => Classical.choose_spec x.property
  let f : T →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun x => op (Classical.choose x.property)
      map_add' := by
        intro x y
        rw [← op_add]
        congr 1
        refine huniq _ _ _ (hT (x + y)) ?_
        simpa using hadd _ (hT x) _ (hT y)
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← op_unop r, ← op_mul]
        congr 1
        refine huniq _ _ _ (hT (r • x)) ?_
        simpa using hmul _ (hT x) (unop r) }
  have hf : ∀ x : T, unop (f x) = Classical.choose x.property := fun _ => rfl
  have hrange : LinearMap.range f = Ideal.span {op c} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨r, hr⟩ := hc _ (hT x)
      refine Ideal.mem_span_singleton'.mpr ⟨op r, ?_⟩
      apply unop_injective
      rw [unop_mul, unop_op, hf]
      exact (by simpa using hr.symm)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine ⟨⟨op a₀, c, by simpa using ha₀⟩, ?_⟩
      apply unop_injective
      rw [hf]
      exact huniq _ _ _ (hT _) (by simpa using ha₀)
  obtain ⟨G, hG⟩ := h108 T f (by rw [hrange]; exact Submodule.fg_span_singleton _)
  refine ⟨unop (G 1), fun p hp => ?_⟩
  have hmem : op p.1 ∈ T := ⟨p.2, by simpa using hp⟩
  have h1 := hG (op p.1) hmem
  have h2 : G (op p.1) = op p.1 * G 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h3 : unop (f ⟨op p.1, hmem⟩) = p.2 :=
    huniq _ _ _ (hT ⟨op p.1, hmem⟩) (by simpa using hp)
  rw [← h3, ← h1, h2, unop_mul, unop_op]

/-- Reversible rings are semicommutative. -/
theorem mul_mul_eq_zero (h35 : P_35 R) {a y : R} (r : R) (h : a * y = 0) : a * r * y = 0 :=
  h35 y (a * r) (by rw [← mul_assoc, h35 a y h, zero_mul])

/-- **Every left ideal is two-sided**: `a r' ∈ R a`. -/
theorem exists_mul_eq (h35 : P_35 R) (h108 : P_108.right R) (a r' : R) :
    ∃ e : R, a * r' = e * a := by
  obtain ⟨e, he⟩ := exists_of_graph h108 {p | ∃ r, p = (a * r, a * r' * r)}
    ⟨0, by simp⟩
    (by rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩; exact ⟨r + r', by simp [mul_add]⟩)
    (by rintro _ ⟨r, rfl⟩ t; exact ⟨r * t, by simp [mul_assoc]⟩)
    (by rintro b ⟨r, hr⟩; simp only [Prod.mk.injEq] at hr
        rw [hr.2]; exact mul_mul_eq_zero h35 r' hr.1.symm)
    (a * r') (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩) a ⟨1, by simp⟩
  exact ⟨e, by simpa using he (a * 1, a * r' * 1) ⟨1, rfl⟩⟩

theorem main (h35 : P_35 R) (h108 : P_108.right R) : P_107.left R := by
  intro T f hsimp
  -- simplicity of the range
  have hcyc : ∀ x ∈ LinearMap.range f, ∀ y ∈ LinearMap.range f, x ≠ 0 → ∃ q : R, y = q * x := by
    intro x hx y hy hx0
    let N : Submodule R (LinearMap.range f) := Submodule.span R {⟨x, hx⟩}
    have hN : N ≠ ⊥ := by
      rw [Ne, Submodule.span_singleton_eq_bot]
      exact fun h => hx0 (congrArg Subtype.val h)
    have hNt : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hN
    have hmem : (⟨y, hy⟩ : LinearMap.range f) ∈ N := hNt ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨q, (congrArg Subtype.val hq).symm⟩
  have : Nontrivial (LinearMap.range f) := IsSimpleModule.nontrivial R _
  obtain ⟨⟨s, hs⟩, hne⟩ := exists_ne (0 : LinearMap.range f)
  have hs0 : s ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨u, hu⟩ := hs
  have hmapsmul : ∀ (r : R) (t : T), f (r • t) = r * f t := fun r t => by
    rw [map_smul, smul_eq_mul]
  -- `s y ≠ 0 ⟹ s = s y q`
  have key : ∀ y : R, s * y ≠ 0 → ∃ q, s = s * y * q := by
    intro y hy
    have hys : y * s ≠ 0 := fun h => hy (h35 _ _ h)
    obtain ⟨q, hq⟩ := hcyc (y * s) ⟨y • u, by rw [hmapsmul, hu]⟩ s ⟨u, hu⟩ hys
    have ha : s * (1 - q * y) = 0 := h35 _ _ (by
      rw [sub_mul, one_mul, mul_assoc, ← hq, sub_self])
    have ha' : s = s * q * y := by
      rw [mul_sub, mul_one, sub_eq_zero] at ha; rw [mul_assoc]; exact ha
    have hqs : q * s ≠ 0 := by
      intro h
      apply hs0
      rw [ha', h35 _ _ h, zero_mul]
    obtain ⟨p, hp⟩ := hcyc (q * s) ⟨q • u, by rw [hmapsmul, hu]⟩ s ⟨u, hu⟩ hqs
    have hb : s * (1 - p * q) = 0 := h35 _ _ (by
      rw [sub_mul, one_mul, mul_assoc, ← hp, sub_self])
    have hb' : s = s * p * q := by
      rw [mul_sub, mul_one, sub_eq_zero] at hb; rw [mul_assoc]; exact hb
    have hc : s * p * (1 - q * y) = 0 := mul_mul_eq_zero h35 p ha
    have hsp : s * p = s * y := by
      rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at hc
      rw [hc, ← hb']
    exact ⟨q, by rw [← hsp]; exact hb'⟩
  -- `s ∈ u R`
  have hsu : ∃ c₀, (u : R) * c₀ = s := by
    by_contra hns
    push Not at hns
    obtain ⟨d, hd⟩ := exists_of_graph h108 {p | ∃ x y : R, p = ((u : R) * x + s * y, s * y)}
      ⟨0, 0, by simp⟩
      (by rintro _ ⟨x, y, rfl⟩ _ ⟨x', y', rfl⟩
          exact ⟨x + x', y + y', by simp only [Prod.mk_add_mk, mul_add]; ext <;> simp; abel⟩)
      (by rintro _ ⟨x, y, rfl⟩ t; exact ⟨x * t, y * t, by simp [add_mul, mul_assoc]⟩)
      (by
        rintro b ⟨x, y, hxy⟩
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨h1, rfl⟩ := hxy
        by_contra hsy
        obtain ⟨q, hq⟩ := key y hsy
        have hsy' : s * y = (u : R) * (-x) := by
          rw [mul_neg]; exact eq_neg_of_add_eq_zero_right h1.symm
        exact hns (-x * q) (by rw [← mul_assoc, ← hsy', ← hq]))
      s (by rintro _ ⟨x, y, rfl⟩; exact ⟨y, rfl⟩) s ⟨0, 1, by simp⟩
    have hdu : d * (u : R) = 0 := by simpa using (hd ((u : R), 0) ⟨1, 0, by simp⟩).symm
    have hds : s = d * s := by simpa using hd (s, s) ⟨0, 1, by simp⟩
    apply hs0
    rw [hds, ← hu, ← hmapsmul]
    have : d • u = 0 := Subtype.ext (by simpa using hdu)
    rw [this, map_zero]
  obtain ⟨c₀, hc₀⟩ := hsu
  -- left ideal `T` is two-sided, and the kernel too
  have hTmul : ∀ t ∈ T, ∀ r : R, ∃ e : R, t * r = e * t := fun t _ r => exists_mul_eq h35 h108 t r
  let K : R → Prop := fun k => ∃ hk : k ∈ T, f ⟨k, hk⟩ = 0
  have hKmul : ∀ k, K k → ∀ r : R, K (k * r) := by
    rintro k ⟨hk, hfk⟩ r
    obtain ⟨e, he⟩ := hTmul k hk r
    refine ⟨he ▸ T.smul_mem e hk, ?_⟩
    have : (⟨k * r, he ▸ T.smul_mem e hk⟩ : T) = e • ⟨k, hk⟩ := Subtype.ext (by simpa using he)
    rw [this, hmapsmul, hfk, mul_zero]
  have hKadd : ∀ k k', K k → K k' → K (k + k') := by
    rintro k k' ⟨hk, hfk⟩ ⟨hk', hfk'⟩
    refine ⟨T.add_mem hk hk', ?_⟩
    have : (⟨k + k', T.add_mem hk hk'⟩ : T) = ⟨k, hk⟩ + ⟨k', hk'⟩ := rfl
    rw [this, map_add, hfk, hfk', add_zero]
  have hK0 : K 0 := ⟨T.zero_mem, by
    have : (⟨0, T.zero_mem⟩ : T) = 0 := rfl
    rw [this, map_zero]⟩
  have hKneg : ∀ k, K k → K (-k) := fun k hk => by simpa using hKmul k hk (-1)
  -- `u R ∩ K` is killed by `c₀` on the left
  have hL3 : ∀ x : R, K ((u : R) * x) → c₀ * ((u : R) * x) = 0 := by
    rintro x ⟨hk, hfk⟩
    obtain ⟨e, he⟩ := hTmul u u.property x
    have h1 : (⟨(u : R) * x, hk⟩ : T) = e • u := Subtype.ext (by simpa using he)
    rw [h1, hmapsmul, hu] at hfk
    exact h35 _ _ (by rw [he, mul_assoc, hc₀, hfk])
  obtain ⟨e, he⟩ := exists_of_graph h108
    {p | ∃ x k : R, K k ∧ p = ((u : R) * x + k, c₀ * (u : R) * x)}
    ⟨0, 0, hK0, by simp⟩
    (by rintro _ ⟨x, k, hk, rfl⟩ _ ⟨x', k', hk', rfl⟩
        exact ⟨x + x', k + k', hKadd _ _ hk hk', by
          simp only [Prod.mk_add_mk, mul_add]; ext <;> simp; abel⟩)
    (by rintro _ ⟨x, k, hk, rfl⟩ t
        exact ⟨x * t, k * t, hKmul k hk t, by simp [add_mul, mul_assoc]⟩)
    (by
      rintro b ⟨x, k, hk, hxk⟩
      simp only [Prod.mk.injEq] at hxk
      obtain ⟨h1, rfl⟩ := hxk
      have : (u : R) * x = -k := eq_neg_of_add_eq_zero_left h1.symm
      have hK : K ((u : R) * x) := this ▸ hKneg k hk
      rw [mul_assoc]; exact hL3 x hK)
    (c₀ * (u : R)) (by rintro _ ⟨x, k, _, rfl⟩; exact ⟨x, rfl⟩) u ⟨1, 0, hK0, by simp⟩
  have heu : c₀ * (u : R) = e * u := by simpa using he ((u : R), c₀ * u) ⟨1, 0, hK0, by simp⟩
  have hek : ∀ k, K k → k * e = 0 := fun k hk =>
    h35 _ _ (by simpa using (he (k, 0) ⟨0, k, hk, by simp⟩).symm)
  have hue : (u : R) * e = s := by
    have : (e - c₀) * (u : R) = 0 := by rw [sub_mul, heu, sub_self]
    have h2 := h35 _ _ this
    rw [mul_sub, sub_eq_zero] at h2
    rw [h2, hc₀]
  refine ⟨{ toFun := fun x => x * e, map_add' := fun x y => add_mul x y e,
            map_smul' := fun r x => mul_assoc r x e }, fun t ht => ?_⟩
  change t * e = f ⟨t, ht⟩
  obtain ⟨r, hr⟩ := hcyc s ⟨u, hu⟩ (f ⟨t, ht⟩) ⟨⟨t, ht⟩, rfl⟩ hs0
  have hk : K (t - r * u) := by
    refine ⟨T.sub_mem ht (T.smul_mem r u.property), ?_⟩
    have : (⟨t - r * u, T.sub_mem ht (T.smul_mem r u.property)⟩ : T) = ⟨t, ht⟩ - r • u := rfl
    rw [this, map_sub, hmapsmul, hu, hr, sub_self]
  have := hek _ hk
  rw [sub_mul, mul_assoc, hue, sub_eq_zero] at this
  rw [this, hr]

end ReversibleFISimpleInjective

/-- **T_101347** (DaRT side codes `0, 3 ⟹ 2`): *reversible ∧ right FI-injective ⟹ left
simple-injective*. -/
@[dart_ring_theorem]
theorem T_101347 {R : Type u} [Ring R] : P_35 R ∧ P_108.right R → P_107.left R :=
  fun ⟨h35, h108⟩ => ReversibleFISimpleInjective.main h35 h108

end DartLean
