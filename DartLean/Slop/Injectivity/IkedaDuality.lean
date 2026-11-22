module

public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.Injectivity.Dieudonne

@[expose] public section

universe u

namespace DartLean

/-! # Ikeda's theorem: a two-sided Artinian, two-sided P-injective ring is dual

Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Theorem 2.30 (Ikeda), with two-sided
mininjectivity replaced by the stronger two-sided P-injectivity (`P_95` both sides).

The argument is the length count from the proof of N&Y Thm 2.30, packaged order-theoretically:

* `rAnn_wcovBy` / `lAnn_wcovBy` — if `K ⋖ L` are left ideals then `r(L) ⩿ r(K)` (left
  P-injectivity), and dually.  (`r(K)/r(L)` embeds in the dual of the simple `L/K`.)
* `IkedaDuality.galois_eq` — abstractly: for two finite-length lattices and antitone maps
  `f`, `g` sending covers to weak covers, `⊥ ↔ ⊤`, with `a ≤ g (f a)`, the function
  `height a + height (f a)` is monotone; comparing endpoints in both directions forces it to be
  constant, which yields `height (g (f a)) = height a`, hence `g (f a) = a`.
* `isLeftDualRing_of_pInjective` / `isRightDualRing_of_pInjective`.
-/

namespace IkedaDuality

open Order

/-- In a submodule lattice, a cover raises the height (= length) by exactly one. -/
theorem height_eq_add_one_of_covBy {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {N N' : Submodule A M} (h : N ⋖ N') : height N' = height N + 1 := by
  rw [← Module.length_submodule, ← Module.length_submodule]
  have hle := h.le
  have : IsSimpleModule A (N' ⧸ N.comap N'.subtype) := (covBy_iff_quot_is_simple hle).mp h
  rw [Module.length_eq_add_of_exact (Submodule.inclusion hle) (N.comap N'.subtype).mkQ
    (Submodule.inclusion_injective hle) (Submodule.mkQ_surjective _) ?_,
    Module.length_eq_one (R := A) (M := N' ⧸ N.comap N'.subtype)]
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- `a ↦ height a + height (f a)` is monotone when `f` sends covers to weak covers. -/
theorem height_add_height_mono [WellFoundedGT α] [IsStronglyAtomic α]
    (hα : ∀ a a' : α, a ⋖ a' → height a' = height a + 1)
    (hβ : ∀ b b' : β, b ⋖ b' → height b' = height b + 1)
    (f : α → β) (hf : ∀ a a' : α, a ⋖ a' → f a' ⩿ f a) :
    ∀ a a' : α, a ≤ a' → height a + height (f a) ≤ height a' + height (f a') := by
  intro a
  induction a using WellFoundedGT.induction with
  | _ a ih => ?_
  intro a' haa'
  rcases haa'.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hac, hca'⟩ := exists_covBy_le_of_lt hlt
  refine le_trans ?_ (ih c hac.lt a' hca')
  rw [hα a c hac]
  rcases wcovBy_iff_eq_or_covBy.mp (hf a c hac) with heq | hcov
  · rw [heq, add_right_comm]
    exact le_self_add
  · rw [hβ _ _ hcov]
    exact le_of_eq (by ac_rfl)

/-- **The abstract duality count.** -/
theorem galois_eq [BoundedOrder α] [BoundedOrder β] [WellFoundedGT α] [IsStronglyAtomic α]
    [WellFoundedGT β] [IsStronglyAtomic β]
    (hα : ∀ a a' : α, a ⋖ a' → height a' = height a + 1)
    (hβ : ∀ b b' : β, b ⋖ b' → height b' = height b + 1)
    (hαfin : ∀ a : α, height a ≠ ⊤) (hβfin : ∀ b : β, height b ≠ ⊤)
    (f : α → β) (g : β → α) (hf : ∀ a a', a ⋖ a' → f a' ⩿ f a)
    (hg : ∀ b b', b ⋖ b' → g b' ⩿ g b)
    (hf0 : f ⊥ = ⊤) (hf1 : f ⊤ = ⊥) (hg0 : g ⊥ = ⊤) (hg1 : g ⊤ = ⊥)
    (hgf : ∀ a, a ≤ g (f a)) (a : α) : g (f a) = a := by
  have mα := height_add_height_mono hα hβ f hf
  have mβ := height_add_height_mono hβ hα g hg
  have e1 := mα ⊥ ⊤ bot_le
  have e2 := mβ ⊥ ⊤ bot_le
  simp only [hf0, hf1, hg0, hg1, height_bot, zero_add, add_zero] at e1 e2
  have hn : height (⊤ : β) = height (⊤ : α) := le_antisymm e1 e2
  have φa : height a + height (f a) = height (⊤ : α) := by
    refine le_antisymm ?_ ?_
    · simpa [hf1] using mα a ⊤ le_top
    · simpa [hf0, hn] using mα ⊥ a bot_le
  have ψa : height (g (f a)) + height (f a) = height (⊤ : α) := by
    rw [add_comm]
    refine le_antisymm ?_ ?_
    · simpa [hg1, hn] using mβ (f a) ⊤ le_top
    · simpa [hg0] using mβ ⊥ (f a) bot_le
  have hh : height a = height (g (f a)) :=
    WithTop.add_right_cancel (hβfin (f a)) (φa.trans ψa.symm)
  by_contra hne
  have hlt : a < g (f a) := lt_of_le_of_ne (hgf a) (Ne.symm hne)
  exact (height_strictMono hlt (lt_top_iff_ne_top.mpr (hαfin a))).ne hh

end IkedaDuality

open IkedaDuality

variable {R : Type u} [Ring R]

/-- Every element of `L` lies in `K + R t` when `K ⋖ L`, `t ∈ L \ K`. -/
theorem mem_sup_span_of_covBy {K L : Ideal R} (h : K ⋖ L) {t : R} (htL : t ∈ L) (htK : t ∉ K)
    {w : R} (hw : w ∈ L) : ∃ k ∈ K, ∃ a : R, w = k + a * t := by
  have heq : K ⊔ Ideal.span {t} = L := by
    rcases h.eq_or_eq le_sup_left (sup_le h.le ((Ideal.span_singleton_le_iff_mem _).mpr htL))
      with h1 | h1
    · exact absurd (h1 ▸ (le_sup_right : Ideal.span {t} ≤ K ⊔ _) (Ideal.mem_span_singleton_self t))
        htK
    · exact h1
  rw [← heq] at hw
  obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  exact ⟨k, hk, a, rfl⟩

/-- **Left P-injective: right annihilators turn covers into weak covers.** -/
theorem rAnn_wcovBy (hp : P_95.left R) {K L : Ideal R} (h : K ⋖ L) : rAnn L ⩿ rAnn K := by
  refine ⟨rAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htL, htK⟩ := IsConcreteLE.exists_of_lt h.lt
  -- an element of `r(K)` killed by `t` lies in `r(L)`
  have key : ∀ w ∈ rAnn K, t * w = 0 → w ∈ rAnn L := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy h htL htK hx
    rw [add_mul, hw k hk, mul_assoc, htw, mul_zero, add_zero]
  obtain ⟨y, hyN, hyL⟩ := IsConcreteLE.exists_of_lt hLN
  have hyK : y ∈ rAnn K := hNK.le hyN
  have hty : t * y ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hp (t * y) (t * z) fun x hx => by
    by_cases hxt : x * t ∈ K
    · rw [← mul_assoc, hz _ hxt]
    · exfalso
      -- `t ∈ K + R x t`, so `t y = k y + a x t y = 0`
      have hcov : t ∈ K ⊔ Ideal.span {x * t} := by
        have hle : K ⊔ Ideal.span {x * t} ≤ L :=
          sup_le h.le ((Ideal.span_singleton_le_iff_mem _).mpr (L.mul_mem_left x htL))
        rcases h.eq_or_eq le_sup_left hle with h1 | h1
        · exact absurd (h1 ▸ (le_sup_right : Ideal.span {x * t} ≤ K ⊔ _)
            (Ideal.mem_span_singleton_self _)) hxt
        · rw [h1]; exact htL
      obtain ⟨k', hk', s, hs, hks⟩ := Submodule.mem_sup.mp hcov
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      apply hty
      rw [← hks, add_mul, hyK k' hk', zero_add]
      simp only [mul_assoc]
      rw [hx, mul_zero]
  have hyc : y * c ∈ N := by
    have := N.smul_mem (MulOpposite.op c) hyN
    rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  have hzyc : z - y * c ∈ rAnn L := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [mul_sub, hc, mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- Every element of `T'` lies in `T + t R` when `T ⋖ T'` (right ideals), `t ∈ T' \ T`. -/
theorem mem_sup_span_of_covBy_op {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') {t : R} (htT : t ∈ T')
    (htK : t ∉ T) {w : R} (hw : w ∈ T') : ∃ k ∈ T, ∃ a : R, w = k + t * a := by
  have heq : T ⊔ Submodule.span Rᵐᵒᵖ {t} = T' := by
    rcases h.eq_or_eq le_sup_left (sup_le h.le ((Submodule.span_singleton_le_iff_mem _ _).mpr htT))
      with h1 | h1
    · exact absurd (h1 ▸ (le_sup_right : Submodule.span Rᵐᵒᵖ {t} ≤ T ⊔ _)
        (Submodule.mem_span_singleton_self t)) htK
    · exact h1
  rw [← heq] at hw
  obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨k, hk, a.unop, by rw [MulOpposite.smul_eq_mul_unop]⟩

/-- Right P-injectivity, elementwise: `l(r(a)) = Ra`. -/
theorem exists_eq_mul_of_rightAnn_le (hp : P_95.right R) {a b : R}
    (hab : ∀ x : R, a * x = 0 → b * x = 0) : ∃ c : R, b = c * a := by
  obtain ⟨c, hc⟩ := (P_95_iff Rᵐᵒᵖ).mp hp (MulOpposite.op a) (MulOpposite.op b) fun x hx => by
    have : a * x.unop = 0 := by simpa using congrArg MulOpposite.unop hx
    simpa using congrArg MulOpposite.op (hab _ this)
  exact ⟨c.unop, by simpa using congrArg MulOpposite.unop hc⟩

/-- **Right P-injective: left annihilators turn covers of right ideals into weak covers.** -/
theorem lAnn_wcovBy (hp : P_95.right R) {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') :
    lAnn T' ⩿ lAnn T := by
  refine ⟨lAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htT, htK⟩ := IsConcreteLE.exists_of_lt h.lt
  have key : ∀ w ∈ lAnn T, w * t = 0 → w ∈ lAnn T' := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy_op h htT htK hx
    rw [mul_add, hw k hk, ← mul_assoc, htw, zero_mul, zero_add]
  obtain ⟨y, hyN, hyL⟩ := IsConcreteLE.exists_of_lt hLN
  have hyK : y ∈ lAnn T := hNK.le hyN
  have hty : y * t ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := exists_eq_mul_of_rightAnn_le hp (a := y * t) (b := z * t) fun x hx => by
    by_cases hxt : t * x ∈ T
    · rw [mul_assoc, hz _ hxt]
    · exfalso
      have hcov : t ∈ T ⊔ Submodule.span Rᵐᵒᵖ {t * x} := by
        have hmem : t * x ∈ T' := by
          have := T'.smul_mem (MulOpposite.op x) htT
          rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
        have hle : T ⊔ Submodule.span Rᵐᵒᵖ {t * x} ≤ T' :=
          sup_le h.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
        rcases h.eq_or_eq le_sup_left hle with h1 | h1
        · exact absurd (h1 ▸ (le_sup_right : Submodule.span Rᵐᵒᵖ {t * x} ≤ T ⊔ _)
            (Submodule.mem_span_singleton_self _)) hxt
        · rw [h1]; exact htT
      obtain ⟨k', hk', s, hs, hks⟩ := Submodule.mem_sup.mp hcov
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hs
      apply hty
      rw [← hks, mul_add, hyK k' hk', zero_add, MulOpposite.smul_eq_mul_unop]
      simp only [← mul_assoc]
      rw [hx, zero_mul]
  have hyc : c * y ∈ N := N.smul_mem c hyN
  have hzyc : z - c * y ∈ lAnn T' := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [sub_mul, hc, mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- **Ikeda (left half):** a left and right Artinian ring that is left and right P-injective is a
left dual ring, `l(r(L)) = L` for every left ideal `L`. -/
theorem isLeftDualRing_of_pInjective [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hp : P_95.left R) (hpr : P_95.right R) : IsLeftDualRing R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  intro L
  exact galois_eq (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
    (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
    (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
    rAnn lAnn (fun _ _ h => rAnn_wcovBy hp h) (fun _ _ h => lAnn_wcovBy hpr h)
    rAnn_bot rAnn_top lAnn_bot lAnn_top le_lAnn_rAnn L

/-- **Ikeda (right half):** `r(l(T)) = T` for every right ideal `T`. -/
theorem isRightDualRing_of_pInjective [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ]
    (hp : P_95.left R) (hpr : P_95.right R) : IsRightDualRing R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  intro T
  exact galois_eq (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
    (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
    (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
    lAnn rAnn (fun _ _ h => lAnn_wcovBy hpr h) (fun _ _ h => rAnn_wcovBy hp h)
    lAnn_bot lAnn_top rAnn_bot rAnn_top le_rAnn_lAnn T

end DartLean
