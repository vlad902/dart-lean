module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.Distributive.BezoutSerial
public import DartLean.Slop.Divisibility.PIRBlocksHelpers

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100870` — semiperfect ∧ left Bezout ∧ left P-injective ⟹ right Bezout ∧ right serial

**Citation.**  None: this project's own proof (a search of the held P-injective / serial-ring
literature, e.g. Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), found no such statement).  It
rests on Wisbauer 56.3 (`T_100836`: a semiperfect left Bezout ring is left serial) and on the block
condition for semilocal left Bezout rings (`PIRBlocks.blockCond_of_isBezout`).

**Proof.**  Fix a complete orthogonal family `c₁, …, cₙ` of local idempotents (semiperfect).
1. *`cᵢ R` is right uniserial.*  For `a = cᵢ x`, `b = cᵢ y` the left ideals `l(a) ∩ R cᵢ`,
   `l(b) ∩ R cᵢ` are comparable, since `R cᵢ` is uniserial (`BezoutSerial.chain_of_le_span`);
   as `z a = 0 ⟺ z cᵢ a = 0`, the annihilators `l(a)`, `l(b)` are comparable.  P-injectivity is
   `r(l(a)) = aR` (`P_95_iff`), so `aR`, `bR` are comparable.  This gives right serial.
2. *Block condition.*  If `cᵢ r cⱼ ≠ 0` then `cᵢ ≅ cⱼ`: `a u = cᵢ`, `u a = cⱼ` with `u ∈ cⱼ R cᵢ`
   (`PIRSerial.dichotomy`).
3. *Right Bezout (Gaussian elimination by rows).*  By induction on a set `T` of row indices: a
   finitely generated right ideal `I` with `cₗ I = 0` for `l ∉ T` is `Σ_{j ∈ T} xⱼ R` with
   `xⱼ ∈ I cⱼ`.  For a new row `i`, the right ideals `cᵢ x cₗ R` (`x` a generator) lie in the
   uniserial `cᵢ R` (step 1); take a largest one, `cᵢ x₀ cⱼ R`.  If it is `0`, row `i` of `I` is
   zero.  Otherwise step 2 moves the pivot from column `j` to column `i`: `y = x₀ cⱼ u ∈ I cᵢ` with
   `cᵢ I = cᵢ y R`.  Subtracting right multiples of `y` from the generators clears row `i`, and the
   induction hypothesis applies.  Finally `I = cR`
   with `c = Σⱼ xⱼ` (as `c cⱼ = xⱼ`).

Everything is formalized in the opposite ring, where right ideals of `R` are Mathlib's left ideals
(`isBezout_of_completeOrthogonalIdempotents`).

**Strengthening.**  None found.  Dropping semiperfect gives ring-table counterexamples; P-injectivity
is used only in step 1 (to make each `cᵢ R` uniserial). -/

namespace BezoutPInjSerial

section General

variable {S : Type u} [Ring S]

/-- In a total preorder `p ≼ q ⟺ p e ∈ S (q e)`, a nonempty finite set has a largest element. -/
theorem exists_max_of_chain {e : S}
    (hch : ∀ x y : S, (∃ t, y * e = t * (x * e)) ∨ (∃ t, x * e = t * (y * e)))
    (F : Finset S) (hF : F.Nonempty) : ∃ q ∈ F, ∀ p ∈ F, ∃ t, p * e = t * (q * e) := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun p hp => ⟨1, by
      rw [Finset.mem_singleton.mp hp, one_mul]⟩⟩
  | cons a F haF hF ih =>
    obtain ⟨q, hqF, hq⟩ := ih
    rcases hch q a with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨q, Finset.mem_cons_of_mem hqF, fun p hp => ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hp
      · exact ⟨t, ht⟩
      · exact hq p hp
    · refine ⟨a, Finset.mem_cons_self a F, fun p hp => ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hp
      · exact ⟨1, by rw [one_mul]⟩
      · obtain ⟨s, hs⟩ := hq p hp
        exact ⟨s * t, by rw [hs, ht, mul_assoc]⟩

/-- A chain of principal left subideals of `S e` makes all left subideals of `S e` comparable. -/
theorem chain_of_principal_chain {e : S} (he : IsIdempotentElem e)
    (hch : ∀ x y : S, (∃ t, y * e = t * (x * e)) ∨ (∃ t, x * e = t * (y * e)))
    (N N' : Ideal S) (hN : N ≤ Ideal.span {e}) (hN' : N' ≤ Ideal.span {e}) :
    N ≤ N' ∨ N' ≤ N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, haN, haN'⟩, ⟨b, hbN', hbN⟩⟩ :=
    And.intro (IsConcreteLE.not_le_iff_exists.mp hcon.1) (IsConcreteLE.not_le_iff_exists.mp hcon.2)
  have ha : a * e = a := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN haN)
  have hb : b * e = b := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN' hbN')
  rcases hch a b with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [ha, hb] at ht
    exact hbN (ht ▸ N.mul_mem_left t haN)
  · rw [ha, hb] at ht
    exact haN' (ht ▸ N'.mul_mem_left t hbN')

variable {n : ℕ} {c : Fin n → S}

/-- **Gaussian elimination by rows.**  If `S` has a complete orthogonal family `c` such that each
`S cᵢ` has a chain of principal left subideals and `cⱼ S cᵢ ≠ 0` forces an "isomorphism"
`cᵢ u = u`, `a u = cⱼ`, then every finite `s` all of whose elements vanish on the columns outside
`T` generates the same left ideal as some `z` with `zⱼ ∈ cⱼ (S s)` and `zⱼ = 0` off `T`. -/
theorem exists_rows (hc : CompleteOrthogonalIdempotents c)
    (hchain : ∀ i (x y : S), (∃ t, y * c i = t * (x * c i)) ∨ (∃ t, x * c i = t * (y * c i)))
    (hiso : ∀ i j, (∀ r, c j * r * c i = 0) ∨ ∃ a u, c i * u = u ∧ a * u = c j)
    (T : Finset (Fin n)) :
    ∀ s : Finset S, (∀ x ∈ s, ∀ l ∉ T, x * c l = 0) →
      ∃ z : Fin n → S, (∀ j, c j * z j = z j) ∧ (∀ j, j ∉ T → z j = 0) ∧
        (∀ j, z j ∈ Ideal.span (s : Set S)) ∧
        ∀ x ∈ s, x ∈ Ideal.span (Set.range z) := by
  classical
  have hsum : ∀ x : S, x = ∑ l, x * c l := fun x => by rw [← Finset.mul_sum, hc.complete, mul_one]
  have hsumL : ∀ x : S, x = ∑ l, c l * x := fun x => by rw [← Finset.sum_mul, hc.complete, one_mul]
  induction T using Finset.induction_on with
  | empty =>
    intro s hs
    refine ⟨0, fun j => by simp, fun j _ => rfl, fun j => Submodule.zero_mem _, fun x hx => ?_⟩
    rw [hsum x, Finset.sum_eq_zero fun l _ => hs x hx l (Finset.notMem_empty l)]
    exact Submodule.zero_mem _
  | insert i T hiT ih =>
    intro s hs
    -- the candidate pivots `c l * x`
    set F : Finset S := (Finset.univ ×ˢ s).image fun p => c p.1 * p.2 with hFdef
    by_cases hs0 : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hs0
      subst hs0
      exact ⟨0, fun j => by simp, fun j _ => rfl, fun j => Submodule.zero_mem _,
        fun x hx => absurd hx (Finset.notMem_empty x)⟩
    have hFne : F.Nonempty := by
      obtain ⟨x, hx⟩ := hs0
      exact ⟨c i * x, Finset.mem_image.mpr ⟨(i, x), by simp [hx], rfl⟩⟩
    obtain ⟨q, hqF, hq⟩ := exists_max_of_chain (hchain i) F hFne
    obtain ⟨⟨j, x₀⟩, hjx, rfl⟩ := Finset.mem_image.mp hqF
    have hx₀ : x₀ ∈ s := (Finset.mem_product.mp hjx).2
    -- every row-`i` entry of a generator is a left multiple of the pivot entry
    have hdom : ∀ x ∈ s, ∀ l, ∃ t, c l * x * c i = t * (c j * x₀ * c i) := fun x hx l => by
      obtain ⟨t, ht⟩ := hq (c l * x) (Finset.mem_image.mpr ⟨(l, x), by simp [hx], rfl⟩)
      exact ⟨t, by rw [ht]⟩
    have hrow : ∀ x ∈ s, x * c i = ∑ l, c l * x * c i := fun x _ => by
      conv_lhs => rw [hsumL x]
      rw [Finset.sum_mul]
    by_cases hpiv : c j * x₀ * c i = 0
    · -- row `i` vanishes: induction hypothesis
      have hs' : ∀ x ∈ s, ∀ l ∉ T, x * c l = 0 := by
        intro x hx l hl
        by_cases hli : l = i
        · subst hli
          rw [hrow x hx]
          refine Finset.sum_eq_zero fun l' _ => ?_
          obtain ⟨t, ht⟩ := hdom x hx l'
          rw [ht, hpiv, mul_zero]
        · exact hs x hx l (by simp [hli, hl])
      obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ih s hs'
      exact ⟨z, hz1, fun j' hj' => hz2 j' (fun h => hj' (Finset.mem_insert_of_mem h)), hz3, hz4⟩
    -- move the pivot into column `i`
    rcases hiso i j with h0 | ⟨a, u, hui, hau⟩
    · exact absurd (h0 x₀) hpiv
    set y := u * (c j * x₀) with hydef
    have hyi : c i * y = y := by rw [hydef, ← mul_assoc, hui]
    have hay : a * y = c j * x₀ := by
      rw [hydef, ← mul_assoc, hau, ← mul_assoc, (hc.idem j).eq]
    have hys : y ∈ Ideal.span (s : Set S) := by
      rw [hydef, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hx₀)
    have hτ : ∀ x : S, ∃ τ : S, x ∈ s → x * c i = τ * (y * c i) := by
      intro x
      by_cases hx : x ∈ s
      · choose t ht using hdom x hx
        refine ⟨(∑ l, t l) * a, fun _ => ?_⟩
        rw [hrow x hx, mul_assoc, ← mul_assoc a, hay, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by rw [ht l]
      · exact ⟨0, fun h => absurd h hx⟩
    choose τ hτ using hτ
    set s' : Finset S := s.image fun x => x - τ x * y with hs'def
    have hyl : ∀ l ∉ insert i T, y * c l = 0 := fun l hl => by
      rw [hydef, mul_assoc, mul_assoc, hs x₀ hx₀ l hl, mul_zero, mul_zero]
    have hs'T : ∀ x ∈ s', ∀ l ∉ T, x * c l = 0 := by
      intro x' hx' l hl
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      by_cases hli : l = i
      · subst hli
        rw [sub_mul, hτ x hx, mul_assoc (τ x) y, sub_self]
      · have hl' : l ∉ insert i T := by simp [hli, hl]
        rw [sub_mul, hs x hx l hl', mul_assoc, hyl l hl', mul_zero, sub_zero]
    obtain ⟨z', hz1, hz2, hz3, hz4⟩ := ih s' hs'T
    have hs'le : Ideal.span (s' : Set S) ≤ Ideal.span (s : Set S) := by
      rw [Ideal.span_le]
      intro x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
      exact Ideal.sub_mem _ (Ideal.subset_span hx) (Ideal.mul_mem_left _ _ hys)
    set z := Function.update z' i y with hzdef
    have hz'le : Ideal.span (Set.range z') ≤ Ideal.span (Set.range z) := by
      rw [Ideal.span_le]
      rintro _ ⟨j', rfl⟩
      by_cases hj' : j' = i
      · subst hj'
        rw [hz2 j' hiT]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨j', by rw [hzdef, Function.update_of_ne hj']⟩
    have hyz : y ∈ Ideal.span (Set.range z) :=
      Ideal.subset_span ⟨i, by rw [hzdef, Function.update_self]⟩
    refine ⟨z, fun j' => ?_, fun j' hj' => ?_, fun j' => ?_, fun x hx => ?_⟩
    · by_cases hj' : j' = i
      · subst hj'; rw [hzdef, Function.update_self]; exact hyi
      · rw [hzdef, Function.update_of_ne hj']; exact hz1 j'
    · have hj'i : j' ≠ i := fun h => hj' (h ▸ Finset.mem_insert_self _ _)
      rw [hzdef, Function.update_of_ne hj'i]
      exact hz2 j' (fun h => hj' (Finset.mem_insert_of_mem h))
    · by_cases hj' : j' = i
      · subst hj'; rw [hzdef, Function.update_self]; exact hys
      · rw [hzdef, Function.update_of_ne hj']; exact hs'le (hz3 j')
    · have hx' : x - τ x * y ∈ Ideal.span (Set.range z) :=
        hz'le (hz4 _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
      rw [show x = (x - τ x * y) + τ x * y by abel]
      exact Ideal.add_mem _ hx' (Ideal.mul_mem_left _ _ hyz)

/-- **Bezout from row elimination**: under the hypotheses of `exists_rows`, every finitely generated
left ideal of `S` is principal. -/
theorem isBezout_of_completeOrthogonalIdempotents (hc : CompleteOrthogonalIdempotents c)
    (hchain : ∀ i (x y : S), (∃ t, y * c i = t * (x * c i)) ∨ (∃ t, x * c i = t * (y * c i)))
    (hiso : ∀ i j, (∀ r, c j * r * c i = 0) ∨ ∃ a u, c i * u = u ∧ a * u = c j) :
    IsBezout S := by
  classical
  refine ⟨fun I hI => ?_⟩
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨z, hz1, -, hz3, hz4⟩ :=
    exists_rows hc hchain hiso Finset.univ s fun _ _ l hl => absurd (Finset.mem_univ l) hl
  set g := ∑ j, z j with hgdef
  have hzg : ∀ j, c j * g = z j := by
    intro j
    rw [hgdef, Finset.mul_sum, Finset.sum_eq_single j]
    · exact hz1 j
    · intro l _ hlj
      rw [← hz1 l, ← mul_assoc, hc.ortho (Ne.symm hlj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    refine (Ideal.span_le.mpr ?_) (hz4 x hx)
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨c j, hzg j⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Ideal.sum_mem _ fun j _ => hz3 j

end General

variable {R : Type u} [Ring R]

/-- A complete orthogonal family transports to the opposite ring. -/
theorem completeOrthogonalIdempotents_op {n : ℕ} {c : Fin n → R}
    (hc : CompleteOrthogonalIdempotents c) : CompleteOrthogonalIdempotents (fun i => op (c i)) where
  idem i := by
    change op (c i) * op (c i) = op (c i)
    rw [← op_mul, (hc.idem i).eq]
  ortho i j hij := by
    change op (c i) * op (c j) = 0
    rw [← op_mul, hc.ortho (Ne.symm hij), op_zero]
  complete := by simpa using congrArg (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) hc.complete

/-- **Step 1**: in a left P-injective ring with `R cᵢ` uniserial, the principal right ideals inside
`cᵢ R` form a chain. -/
theorem right_chain (hpinj : P_95.left R) {e : R} (he : IsIdempotentElem e)
    (hle : ∀ N N' : Ideal R, N ≤ Ideal.span {e} → N' ≤ Ideal.span {e} → N ≤ N' ∨ N' ≤ N)
    (x y : R) : (∃ t, e * y = e * x * t) ∨ (∃ t, e * x = e * y * t) := by
  have hrl := (P_95_iff R).mp hpinj
  have hee : e * e = e := he.eq
  -- `z (e w) = 0 ⟺ (z e) (e w) = 0`, and `z e ∈ R e`
  have key : ∀ (w w' : R),
      Ideal.span {e} ⊓ LinearMap.ker (LinearMap.toSpanSingleton R R (e * w)) ≤
        Ideal.span {e} ⊓ LinearMap.ker (LinearMap.toSpanSingleton R R (e * w')) →
      ∃ t, e * w' = e * w * t := by
    intro w w' h
    refine hrl (e * w) (e * w') fun z hz => ?_
    have hze : z * e ∈ Ideal.span {e} ⊓ LinearMap.ker (LinearMap.toSpanSingleton R R (e * w)) := by
      refine ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e), ?_⟩
      change (z * e) • (e * w) = 0
      rw [smul_eq_mul, mul_assoc, ← mul_assoc e, hee, hz]
    have : (z * e) • (e * w') = 0 := (h hze).2
    rwa [smul_eq_mul, mul_assoc, ← mul_assoc e, hee] at this
  rcases hle _ _ inf_le_left inf_le_left with h | h
  · exact Or.inl (key x y (h.trans le_rfl))
  · exact Or.inr (key y x h)

open PIRSerial in
/-- **T_100870** (`0:25 ∧ 2:67 ∧ 2:95 ⟹ 3:67 ∧ 3:77`): *semiperfect ∧ left Bezout ∧ left P-injective ⟹
right Bezout ∧ right serial.* -/
theorem main (h25 : P_25 R) (h67 : P_67.left R) (h95 : P_95.left R) :
    P_67.right R ∧ P_77.right R := by
  have : IsBezout R := h67
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  obtain ⟨n, c, hc, hcl⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have hmax : ∀ i, (topKernel R (c i)).IsMaximal := fun i =>
    isMaximal_topKernel_of_isLocalIdempotent (hcl i)
  have hfin := length_ne_top_of_completeOrthogonalIdempotents hc hmax
  have hB : BlockCond R := PIRBlocks.blockCond_of_isBezout
  -- the hypotheses of the row-elimination lemma, in `Rᵐᵒᵖ`
  have hchainR : ∀ i (x y : R), (∃ t, c i * y = c i * x * t) ∨ (∃ t, c i * x = c i * y * t) :=
    fun i => right_chain h95 (hc.idem i)
      (BezoutSerial.chain_of_le_span hfin (hc.idem i) (hmax i))
  have hchain : ∀ i (x y : Rᵐᵒᵖ), (∃ t, y * op (c i) = t * (x * op (c i))) ∨
      (∃ t, x * op (c i) = t * (y * op (c i))) := by
    intro i x y
    rcases hchainR i x.unop y.unop with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨op t, unop_injective (by simpa [mul_assoc] using ht)⟩
    · exact Or.inr ⟨op t, unop_injective (by simpa [mul_assoc] using ht)⟩
  have hiso : ∀ i j, (∀ r : Rᵐᵒᵖ, op (c j) * r * op (c i) = 0) ∨
      ∃ a u : Rᵐᵒᵖ, op (c i) * u = u ∧ a * u = op (c j) := by
    intro i j
    rcases dichotomy hB (hcl i) (hcl j) with h0 | ⟨a, u, -, -, -, hui, -, hua⟩
    · exact Or.inl fun r => unop_injective (by simpa [mul_assoc] using h0 r.unop)
    · exact Or.inr ⟨op a, op u, unop_injective (by simpa using hui),
        unop_injective (by simpa using hua)⟩
  have hcop := completeOrthogonalIdempotents_op hc
  refine ⟨isBezout_of_completeOrthogonalIdempotents hcop hchain hiso, ?_⟩
  exact P_77_left_of_completeOrthogonalIdempotents (R := Rᵐᵒᵖ) hcop fun i =>
    chain_of_principal_chain (hcop.idem i) (hchain i)

end BezoutPInjSerial

variable {R : Type u} [Ring R]

/-- **T_100870** (`0:25 ∧ 2:67 ∧ 2:95 ⟹ 3:67 ∧ 3:77`): *semiperfect ∧ left Bezout ∧ left P-injective ⟹
right Bezout ∧ right serial.* -/
@[dart_ring_theorem]
theorem T_100870 : P_25 R ∧ P_67.left R ∧ P_95.left R → P_67.right R ∧ P_77.right R :=
  fun ⟨h25, h67, h95⟩ => BezoutPInjSerial.main h25 h67 h95

/-- The mirror of `T_100870`: *semiperfect ∧ right Bezout ∧ right P-injective ⟹ left Bezout ∧ left
serial.* -/
theorem T_100870_right : P_25 R ∧ P_67.right R ∧ P_95.right R → P_67.left R ∧ P_77.left R :=
  fun ⟨h25, h67, h95⟩ =>
    let h := BezoutPInjSerial.main (R := Rᵐᵒᵖ) (P_25.symmetric h25) h67 h95
    ⟨(RingProperty.left_iff_right_op R).mpr h.1, (RingProperty.left_iff_right_op R).mpr h.2⟩

end DartLean
