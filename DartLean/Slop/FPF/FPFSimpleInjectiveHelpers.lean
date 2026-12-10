module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.FPF.FPFDeltaStar

@[expose] public section

universe u

namespace DartLean

/-! # FPF ⟹ simple-injective: the trace arguments

Everything is stated in this repo's left-handed convention: `Rk` is a minimal **left** ideal, `l(k) = {x | x k = 0}` and `r(k) = {x | k x = 0}`.

* `extends_of_minInjective` — **elementwise (mirrored).**  Over a left FPF ring, let
  `Rk` be a minimal left ideal such that `R` is left mininjective and `r(k)` is two-sided.  Then
  every map `f : T → R` from a left ideal with image `Rk` is right multiplication by an element.
  The proof is a pure trace argument: `f` is realised as `t ↦ t • ξ` in the pushout
  `U = (R² / {(t, -f t)}) / C` (`FPFDeltaStar.exists_pushout`), an f.g. faithful module
  containing `R` essentially, so `U` is a generator.  This avoids the
  injective hull `E(R)`.
* `P_107_left_of_minInjective` — left FPF ∧ left mininjective ∧ `r(k)` two-sided for every
  minimal `Rk` ⟹ left simple-injective.
* `exists_one_sub_of_disjoint` — **pair lemma (mirrored)** with right quasi-duo: if
  `Rv ∩ Rw = 0` then `v a = 0` and `w (1 - a) = 0` for some `a`.
* `mul_mem_span_of_fpf_right` — the right-FPF step (mirrored): when
  `l(k)` is two-sided and every `b` with `l(k) ⊆ l(b)` lies in `Rk`, then `Rk ⊆ kR`.
* `minInjective_and_twoSided_of_le` — packages the conclusion: mininjectivity at `k` and `r(k)`
  two-sided.
* `mem_span_of_quasiDuo` — **quasi-duo case (mirrored)**: left FPF ∧ quasi-duo (both) give
  `r(l(k)) = Rk`.
* `mem_span_of_uniform`, `twoSided_of_uniform_right` — the uniform inputs.
-/

namespace FPFSimpleInj

open MulOpposite IdealHomExtension MinInjKasch

variable {R : Type u} [Ring R]

/-! ### Generic facts about a minimal left ideal `Rk` -/

/-- Two minimal left ideals that meet are equal. -/
theorem eq_of_isAtom_of_inf_ne_bot {A B : Ideal R} (hA : IsAtom A) (hB : IsAtom B)
    (h : A ⊓ B ≠ ⊥) : A = B := by
  have h1 : A ⊓ B = A := (hA.le_iff.mp inf_le_left).resolve_left h
  have h2 : A ⊓ B = B := (hB.le_iff.mp inf_le_right).resolve_left h
  rw [← h1, h2]

/-- If `Rk` is minimal and `y k ≠ 0`, then `k = c y k` for some `c`. -/
theorem exists_mul_mul_eq {k y : R} (hk : IsAtom (Ideal.span ({k} : Set R))) (hyk : y * k ≠ 0) :
    ∃ c : R, c * (y * k) = k :=
  mem_span_singleton_iff.1 (mem_span_of_isAtom hk (mem_span_singleton_iff.2 ⟨y, rfl⟩) hyk)

/-- If `Rk` is minimal and `l(k) ⊆ l(w)` with `w ≠ 0`, then `Rw` is minimal too. -/
theorem isAtom_of_le {k w : R} (hk : IsAtom (Ideal.span ({k} : Set R)))
    (hw : ∀ x : R, x * k = 0 → x * w = 0) (hw0 : w ≠ 0) :
    IsAtom (Ideal.span ({w} : Set R)) := by
  refine isAtom_span_of_forall hw0 fun y hy => ?_
  have hyk : y * k ≠ 0 := fun h => hy (hw y h)
  obtain ⟨c, hc⟩ := exists_mul_mul_eq hk hyk
  have h1 : (1 - c * y) * k = 0 := by rw [sub_mul, one_mul, mul_assoc, hc, sub_self]
  have h2 := hw _ h1
  rw [sub_mul, one_mul, sub_eq_zero] at h2
  exact ⟨c, by rw [← mul_assoc]; exact h2.symm⟩

/-! ### Mininjective case (mirrored) -/

/-- **Elementwise core (mirrored).**  `R` left FPF and left mininjective, `Rk` a
minimal left ideal with `r(k)` two-sided: every `f : T → R` with image `Rk` extends. -/
theorem extends_of_minInjective (hfpf : P_79.{u}.left R) (hmi : P_179.left R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R)))
    (htwo : ∀ x : R, k * x = 0 → ∀ r : R, k * r * x = 0) {T : Ideal R} (f : T →ₗ[R] R)
    (hV : LinearMap.range f = Ideal.span ({k} : Set R)) : Extends f := by
  classical
  have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
  -- the pushout `U` of `f`, containing `R` essentially via `j`
  obtain ⟨U, _, _, j, ξ, hfin, hjinj, hessU, hξ⟩ := FPFDeltaStar.exists_pushout T f
  have hj : ∀ r : R, j r = 0 → r = 0 := fun r hr => hjinj (by rw [hr, map_zero])
  have hess : ∀ z : U, z ≠ 0 → ∃ s : R, s • z ≠ 0 ∧ s • z ∈ LinearMap.range j := fun z hz =>
    (TauCeti.isEssential_iff_forall_exists_smul.mp hessU.to_tc z hz).imp fun _ h => ⟨h.2, h.1⟩
  -- `U` is f.g. and faithful, hence a generator
  have hfaith : FaithfulSMul R U := FPFDeltaStar.faithfulSMul_of_injective hjinj
  obtain ⟨n, G, hG⟩ := hfpf U hfin hfaith
  obtain ⟨v, hv⟩ := hG 1
  let g : Fin n → U →ₗ[R] R := fun i => G ∘ₗ LinearMap.single R (fun _ => U) i
  have hgsum : ∑ i, g i (v i) = 1 := by
    rw [← hv]
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    rfl
  set c : Fin n → R := fun i => g i (j 1) with hcdef
  have hgj : ∀ i (r : R), g i (j r) = r * c i := by
    intro i r
    have : j r = r • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  -- `k • v i = j (k e i)`
  have hz : ∀ i, ∃ e : R, k • v i = j (k * e) := by
    intro i
    by_cases h0 : k • v i = 0
    · exact ⟨0, by rw [h0, mul_zero, map_zero]⟩
    obtain ⟨s, hs0, ⟨w, hw⟩⟩ := hess _ h0
    have hsk : s * k ≠ 0 := fun h => hs0 (by rw [smul_smul, h, zero_smul])
    obtain ⟨t, ht⟩ := exists_mul_mul_eq hk hsk
    have hkv : k • v i = j (t * w) := by
      rw [← smul_eq_mul, map_smul, hw, smul_smul, smul_smul, mul_assoc t s k, ht]
    have hl : ∀ x : R, x * k = 0 → x * (t * w) = 0 := by
      intro x hx
      refine hj _ ?_
      rw [← smul_eq_mul, map_smul, ← hkv, smul_smul, hx, zero_smul]
    obtain ⟨e, he⟩ := exists_eq_mul_of_P_179 hmi k (t * w) hk hl
    exact ⟨e, by rw [hkv, he]⟩
  choose e he using hz
  -- `k = ∑ k e i c i`
  have hksum : k = ∑ i, k * e i * c i := by
    calc k = k * 1 := (mul_one k).symm
      _ = ∑ i, g i (k • v i) := by
        rw [← hgsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
      _ = ∑ i, k * e i * c i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [he i, hgj]
  obtain ⟨i, hi⟩ : ∃ i, k * c i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk0
    rw [hksum]
    exact Finset.sum_eq_zero fun i _ => htwo _ (hall i) _
  obtain ⟨d, hd⟩ := eq_mul_mul_of_isAtom hmi hk hi
  -- `f t = t * (g i (π ξ) * d)`
  refine ⟨LinearMap.toSpanSingleton R R (g i ξ * d), fun t ht => ?_⟩
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hft : f ⟨t, ht⟩ * c i = t * g i ξ := by
    rw [← hgj, hξ, map_smul, smul_eq_mul]
  obtain ⟨y, hy⟩ : ∃ y : R, y * k = f ⟨t, ht⟩ := by
    have : f ⟨t, ht⟩ ∈ Ideal.span ({k} : Set R) := hV ▸ LinearMap.mem_range_self f _
    exact mem_span_singleton_iff.1 this
  rw [← mul_assoc, ← hft, ← hy, mul_assoc y, mul_assoc y, ← hd]


/-- A left FPF, left mininjective ring in which `r(k)` is two-sided
for every minimal left ideal `Rk` is left simple-injective. -/
theorem P_107_left_of_minInjective (hfpf : P_79.{u}.left R) (hmi : P_179.left R)
    (htwo : ∀ k : R, IsAtom (Ideal.span ({k} : Set R)) → ∀ x : R, k * x = 0 → ∀ r : R,
      k * r * x = 0) : P_107.left R := by
  intro T f hsimple
  have hV : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp hsimple
  obtain ⟨k, hkV, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.1
  have hle : Ideal.span ({k} : Set R) ≤ LinearMap.range f := span_singleton_le_iff.2 hkV
  have heq : Ideal.span ({k} : Set R) = LinearMap.range f :=
    (hV.le_iff.mp hle).resolve_left (span_singleton_ne_bot hk0)
  have hk : IsAtom (Ideal.span ({k} : Set R)) := heq ▸ hV
  exact extends_of_minInjective hfpf hmi hk (htwo k hk) f heq.symm

/-- In a left mininjective, right quasi-duo ring, `r(k)` is two-sided for every minimal left
ideal `Rk`: `kR` is minimal (N-Y 2.21(a)), so `r(k)` is a maximal right ideal. -/
theorem twoSided_of_P_96_right (hmi : P_179.left R) (h96 : P_96.right R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R))) (x : R) (hx : k * x = 0) (r : R) :
    k * r * x = 0 := by
  have hop := isAtom_op hmi hk
  have hmax := isMaximal_leftAnnihilator_of_isAtom (R := Rᵐᵒᵖ) hop
  have hmem : op x ∈ leftAnnihilator ({op k} : Set Rᵐᵒᵖ) := by
    rw [mem_leftAnnihilator_singleton, ← op_mul, hx, op_zero]
  have := h96 _ hmax (op x) hmem (op r)
  rw [mem_leftAnnihilator_singleton, ← op_mul, ← op_mul, op_eq_zero_iff] at this
  rw [mul_assoc]; exact this

/-! ### Right FPF: `Rk ⊆ kR` -/

/-- **The right-FPF step** (mirrored).  Let `Rk` be minimal with
`l(k)` two-sided, and suppose every `b` with `l(k) ⊆ l(b)` lies in `Rk`.  If `R` is right FPF,
then `Rk ⊆ kR`.  Otherwise `kR` contains no nonzero two-sided ideal, so the right module `R / kR`
is faithful; its trace is `l(k) R = l(k) ≠ R`. -/
theorem mul_mem_span_of_fpf_right (hfpf : P_79.{u}.right R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R)))
    (hM : ∀ x : R, x * k = 0 → ∀ r : R, x * r * k = 0)
    (hH : ∀ b : R, (∀ x : R, x * k = 0 → x * b = 0) → b ∈ Ideal.span ({k} : Set R))
    (y : R) : ∃ c : R, y * k = k * c := by
  classical
  have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
  set L : Ideal Rᵐᵒᵖ := Ideal.span {op k} with hL
  have hmemL : ∀ z : Rᵐᵒᵖ, z ∈ L ↔ ∃ c : R, z.unop = k * c := by
    intro z
    rw [hL, mem_span_singleton_iff]
    refine ⟨fun ⟨b, hb⟩ => ⟨b.unop, by rw [← hb]; rfl⟩, fun ⟨c, hc⟩ => ⟨op c, ?_⟩⟩
    rw [← op_unop z, hc]; rfl
  by_cases hfaith : ∀ r : Rᵐᵒᵖ, (∀ s, r * s ∈ L) → (∀ s, r * s ∈ L) → r = 0
  · exfalso
    obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
      FPFRegular.exists_sum_eq_one_of_faithful (R := Rᵐᵒᵖ) hfpf L L hfaith
    have hz : ∀ (z : Rᵐᵒᵖ), (∀ l ∈ L, l * z = 0) → z.unop * k = 0 := by
      intro z hz
      have := hz (op k) (Ideal.mem_span_singleton_self _)
      rw [← op_unop z, ← op_mul, op_eq_zero_iff] at this
      exact this
    apply hk0
    have h1 := congrArg unop hsum
    rw [unop_one] at h1
    calc k = 1 * k := (one_mul k).symm
      _ = 0 := by
        rw [← h1, Finset.unop_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [unop_add, unop_mul, unop_mul, add_mul, hM _ (hz _ (hz₁ i)) _,
          hM _ (hz _ (hz₂ i)) _, add_zero]
  push Not at hfaith
  obtain ⟨r, hr, -, hr0⟩ := hfaith
  -- `w = unop r ≠ 0` has `R w ⊆ kR`
  have hw : ∀ s : R, ∃ c : R, s * r.unop = k * c := fun s => (hmemL _).1 (hr (op s))
  obtain ⟨c₀, hc₀⟩ := hw 1
  rw [one_mul] at hc₀
  have hwH : ∀ x : R, x * k = 0 → x * r.unop = 0 := by
    intro x hx; rw [hc₀, ← mul_assoc, hx, zero_mul]
  have hw0 : r.unop ≠ 0 := fun h => hr0 (by rw [← op_unop r, h, op_zero])
  have hkw : k ∈ Ideal.span ({r.unop} : Set R) := mem_span_of_isAtom hk (hH _ hwH) hw0
  obtain ⟨t, ht⟩ := mem_span_singleton_iff.1 hkw
  obtain ⟨c, hc⟩ := hw (y * t)
  exact ⟨c, by rw [← hc, mul_assoc y, ht]⟩

/-- **Conclusion step.**  If every `b` with `l(k) ⊆ l(b)` lies in `Rk ⊆ kR`, then `R` is
mininjective at `k` and `r(k)` is two-sided. -/
theorem minInjective_and_twoSided_of_le {k : R}
    (hH : ∀ b : R, (∀ x : R, x * k = 0 → x * b = 0) → b ∈ Ideal.span ({k} : Set R))
    (hkR : ∀ y : R, ∃ c : R, y * k = k * c) :
    (∀ b : R, (∀ x : R, x * k = 0 → x * b = 0) → ∃ c : R, b = k * c) ∧
      ∀ x : R, k * x = 0 → ∀ r : R, k * r * x = 0 := by
  refine ⟨fun b hb => ?_, fun x hx r => ?_⟩
  · obtain ⟨y, rfl⟩ := mem_span_singleton_iff.1 (hH b hb)
    exact hkR y
  · have hkr : ∀ z : R, z * k = 0 → z * (k * r) = 0 := by
      intro z hz; rw [← mul_assoc, hz, zero_mul]
    obtain ⟨y, hy⟩ := mem_span_singleton_iff.1 (hH _ hkr)
    rw [← hy, mul_assoc, hx, mul_zero]

/-- **Engine of the FPF simple-injectivity theorems.**  Left FPF ∧ right FPF, and for every minimal left ideal `Rk`:
`l(k)` two-sided and `r(l(k)) ⊆ Rk`.  Then `R` is left simple-injective. -/
theorem P_107_left_of_le (hl : P_79.{u}.left R) (hr : P_79.{u}.right R)
    (hM : ∀ k : R, IsAtom (Ideal.span ({k} : Set R)) →
      ∀ x : R, x * k = 0 → ∀ r : R, x * r * k = 0)
    (hH : ∀ k : R, IsAtom (Ideal.span ({k} : Set R)) →
      ∀ b : R, (∀ x : R, x * k = 0 → x * b = 0) → b ∈ Ideal.span ({k} : Set R)) :
    P_107.left R := by
  have key := fun k (hk : IsAtom (Ideal.span ({k} : Set R))) =>
    minInjective_and_twoSided_of_le (hH k hk) (mul_mem_span_of_fpf_right hr hk (hM k hk) (hH k hk))
  exact P_107_left_of_minInjective hl
    (P_179_left_iff_elementwise.2 fun k hk b hb => (key k hk).1 b hb)
    fun k hk => (key k hk).2

/-! ### The uniform inputs -/

/-- **Left uniform**: if `Rk` is minimal and `l(k) ⊆ l(b)`, then `b ∈ Rk` (the minimal left ideal
`Rb` meets `Rk`). -/
theorem mem_span_of_uniform (h105 : P_105.left R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R))) (b : R) (hb : ∀ x : R, x * k = 0 → x * b = 0) :
    b ∈ Ideal.span ({k} : Set R) := by
  by_cases hb0 : b = 0
  · rw [hb0]; exact Submodule.zero_mem _
  have hbA := isAtom_of_le hk hb hb0
  have := eq_of_isAtom_of_inf_ne_bot hbA hk (h105.2 _ _ hbA.1 hk.1)
  rw [← this]; exact Ideal.mem_span_singleton_self b

/-- **Right uniform ⟹ `l(k)` two-sided** (mirrored, elementwise): for
`0 ≠ v ∈ Rk`, `kR ∩ vR ≠ 0` forces `l(k) ⊆ l(v)`. -/
theorem twoSided_of_uniform_right (h105 : P_105.right R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R))) (x : R) (hx : x * k = 0) (s : R) :
    x * s * k = 0 := by
  set v := s * k with hv
  by_cases hv0 : v = 0
  · rw [mul_assoc, ← hv, hv0, mul_zero]
  have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
  have hne : ∀ a : R, a ≠ 0 → Ideal.span ({op a} : Set Rᵐᵒᵖ) ≠ ⊥ := fun a ha =>
    span_singleton_ne_bot (by simpa using ha)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (h105.2 _ _ (hne k hk0) (hne v hv0))
  obtain ⟨a, ha⟩ := mem_span_singleton_iff.1 hz.1
  obtain ⟨b, hb⟩ := mem_span_singleton_iff.1 hz.2
  have hab : k * a.unop = v * b.unop := by
    apply op_injective
    rw [op_mul, op_mul, op_unop, op_unop, ha, hb]
  have hvb : v * b.unop ≠ 0 := by
    rw [← hab]; intro h; apply hz0
    rw [← ha, ← op_unop a, ← op_mul, h, op_zero]
  rw [mul_assoc, ← hv]
  by_contra hxv
  have hxvk : x * v ∈ Ideal.span ({k} : Set R) := by
    rw [hv, ← mul_assoc]; exact mem_span_singleton_iff.2 ⟨x * s, rfl⟩
  obtain ⟨c, hc⟩ := mem_span_singleton_iff.1 (mem_span_of_isAtom hk hxvk hxv)
  apply hvb
  have : x * (v * b.unop) = 0 := by rw [← hab, ← mul_assoc, hx, zero_mul]
  calc v * b.unop = s * (c * (x * v)) * b.unop := by rw [hc]
    _ = s * c * (x * (v * b.unop)) := by noncomm_ring
    _ = 0 := by rw [this, mul_zero]

/-- `l(k)` is two-sided when `R` is left quasi-duo (`l(k)` is a maximal left ideal). -/
theorem twoSided_of_P_96_left (h96 : P_96.left R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R))) (x : R) (hx : x * k = 0) (r : R) :
    x * r * k = 0 :=
  (mem_leftAnnihilator_singleton).1 (h96 _ (isMaximal_leftAnnihilator_of_isAtom hk) x
    ((mem_leftAnnihilator_singleton).2 hx) r)

/-! ### The quasi-duo inputs -/

/-- **Pair lemma (mirrored) with right quasi-duo.**  In a left FPF, right quasi-duo
ring, if `Rv ∩ Rw = 0` then `r(v) + r(w) = R`: some `a` has `v a = 0` and `w (1 - a) = 0`.
The FPF test on `R / Rv ⊕ R / Rw` gives `1 ∈ R r(v) + R r(w)`; a maximal right ideal over
`r(v) + r(w)` would be two-sided and contain `1`. -/
theorem exists_one_sub_of_disjoint (hl : P_79.{u}.left R) (h96 : P_96.right R) {v w : R}
    (hvw : Ideal.span ({v} : Set R) ⊓ Ideal.span ({w} : Set R) = ⊥) :
    ∃ a : R, v * a = 0 ∧ w * (1 - a) = 0 := by
  classical
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hl (Ideal.span {v}) (Ideal.span {w})
      (fun r h1 h2 => by
        have hr : r ∈ Ideal.span ({v} : Set R) ⊓ Ideal.span ({w} : Set R) :=
          ⟨by simpa using h1 1, by simpa using h2 1⟩
        rwa [hvw, Submodule.mem_bot] at hr)
  set J : Ideal Rᵐᵒᵖ := leftAnnihilator {op v} ⊔ leftAnnihilator {op w} with hJ
  by_cases hJt : J = ⊤
  · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hJt ▸ Submodule.mem_top : (1 : Rᵐᵒᵖ) ∈ J)
    rw [mem_leftAnnihilator_singleton] at hy hz
    refine ⟨y.unop, ?_, ?_⟩
    · have := congrArg unop hy
      rwa [unop_mul, unop_op, unop_zero] at this
    · have h1 : 1 - y.unop = z.unop := by
        rw [← unop_one, ← hyz, unop_add]; abel
      have := congrArg unop hz
      rwa [unop_mul, unop_op, unop_zero, ← h1] at this
  exfalso
  obtain ⟨L, hLmax, hJL⟩ := Ideal.exists_le_maximal J hJt
  have hmem : ∀ (x : R) (z : Rᵐᵒᵖ), (∀ l ∈ Ideal.span ({x} : Set R), l * z.unop = 0) →
      x = v ∨ x = w → z ∈ L := by
    intro x z hz hx
    apply hJL
    have h0 : op (x * z.unop) = 0 := by rw [hz x (Ideal.mem_span_singleton_self x), op_zero]
    rw [op_mul, op_unop] at h0
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left ((mem_leftAnnihilator_singleton).2 h0)
    · exact Submodule.mem_sup_right ((mem_leftAnnihilator_singleton).2 h0)
  have h1 : op (1 : R) ∈ L := by
    have := congrArg op hsum
    rw [op_one] at this
    rw [op_one, ← this, Finset.op_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [op_add, op_mul, op_mul]
    refine L.add_mem (h96 L hLmax _ (hmem v (op (z₁ i)) (hz₁ i) (Or.inl rfl)) _)
      (h96 L hLmax _ (hmem w (op (z₂ i)) (hz₂ i) (Or.inr rfl)) _)
  exact hLmax.ne_top ((Ideal.eq_top_iff_one L).mpr h1)

/-- **Quasi-duo step 3 (mirrored).**  Left FPF ∧ right quasi-duo: for `Rk` minimal and
`l(k) ⊆ l(v)`, the line `Rv` is a right ideal: `v r ∈ Rv`. -/
theorem mul_mem_span_of_quasiDuo (hl : P_79.{u}.left R) (h96 : P_96.right R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R))) {v : R} (hvH : ∀ x : R, x * k = 0 → x * v = 0)
    (r : R) : v * r ∈ Ideal.span ({v} : Set R) := by
  by_cases hv0 : v = 0
  · rw [hv0, zero_mul]; exact Submodule.zero_mem _
  have hvA := isAtom_of_le hk hvH hv0
  set J : Ideal Rᵐᵒᵖ := leftAnnihilator {op v} with hJ
  have hJt : J ≠ ⊤ := by
    intro h
    have : (1 : Rᵐᵒᵖ) ∈ J := h ▸ Submodule.mem_top
    rw [hJ, mem_leftAnnihilator_singleton, one_mul] at this
    exact hv0 (op_injective this)
  obtain ⟨L, hLmax, hJL⟩ := Ideal.exists_le_maximal J hJt
  have hgood : ∀ r : R, op r ∉ L → v * r ∈ Ideal.span ({v} : Set R) := by
    intro r hr
    by_contra hvr
    have hvr0 : v * r ≠ 0 := fun h => hvr (by rw [h]; exact Submodule.zero_mem _)
    have hvrH : ∀ x : R, x * k = 0 → x * (v * r) = 0 := by
      intro x hx; rw [← mul_assoc, hvH x hx, zero_mul]
    have hdisj : Ideal.span ({v} : Set R) ⊓ Ideal.span ({v * r} : Set R) = ⊥ := by
      by_contra h
      have := eq_of_isAtom_of_inf_ne_bot hvA (isAtom_of_le hk hvrH hvr0) h
      exact hvr (this ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨a, ha, hb⟩ := exists_one_sub_of_disjoint hl h96 hdisj
    have h1 : op (r - r * a) ∈ L := by
      apply hJL
      rw [hJ, mem_leftAnnihilator_singleton, ← op_mul, mul_sub, ← mul_assoc]
      rw [mul_sub, mul_one, sub_eq_zero] at hb
      rw [← hb, sub_self, op_zero]
    have h2 : op (r * a) ∈ L := by
      rw [op_mul]
      refine h96 L hLmax _ (hJL ?_) _
      rw [hJ, mem_leftAnnihilator_singleton, ← op_mul, ha, op_zero]
    apply hr
    have := L.add_mem h1 h2
    rwa [← op_add, sub_add_cancel] at this
  by_cases hr : op r ∈ L
  · have h1r : op (1 - r) ∉ L := by
      intro h
      have := L.add_mem h hr
      rw [← op_add, sub_add_cancel, op_one] at this
      exact hLmax.ne_top ((Ideal.eq_top_iff_one L).mpr this)
    have := Submodule.sub_mem _ (Ideal.mem_span_singleton_self v) (hgood _ h1r)
    rwa [mul_sub, mul_one, sub_sub_cancel] at this
  · exact hgood r hr

/-- **Quasi-duo step 4 (mirrored)**: left FPF ∧ right quasi-duo give `r(l(k)) = Rk` for every
minimal left ideal `Rk`. -/
theorem mem_span_of_quasiDuo (hl : P_79.{u}.left R) (h96 : P_96.right R) {k : R}
    (hk : IsAtom (Ideal.span ({k} : Set R))) (w : R) (hwH : ∀ x : R, x * k = 0 → x * w = 0) :
    w ∈ Ideal.span ({k} : Set R) := by
  have hk0 : k ≠ 0 := fun h => hk.1 (by rw [h]; simp)
  by_cases hw0 : w = 0
  · rw [hw0]; exact Submodule.zero_mem _
  by_cases hint : Ideal.span ({k} : Set R) ⊓ Ideal.span ({w} : Set R) = ⊥
  swap
  · have := eq_of_isAtom_of_inf_ne_bot hk (isAtom_of_le hk hwH hw0) hint
    rw [this]; exact Ideal.mem_span_singleton_self w
  exfalso
  have hinf : ∀ z : R, z ∈ Ideal.span ({k} : Set R) → z ∈ Ideal.span ({w} : Set R) → z = 0 := by
    intro z h1 h2
    have : z ∈ Ideal.span ({k} : Set R) ⊓ Ideal.span ({w} : Set R) := ⟨h1, h2⟩
    rwa [hint, Submodule.mem_bot] at this
  -- `r(k) ⊆ r(w)`
  have hrw : ∀ x : R, k * x = 0 → w * x = 0 := by
    intro x hx
    have hkwH : ∀ y : R, y * k = 0 → y * (k + w) = 0 := by
      intro y hy; rw [mul_add, hy, hwH y hy, add_zero]
    obtain ⟨s, hs⟩ := mem_span_singleton_iff.1 (mul_mem_span_of_quasiDuo hl h96 hk hkwH x)
    obtain ⟨s', hs'⟩ := mem_span_singleton_iff.1 (mul_mem_span_of_quasiDuo hl h96 hk hwH x)
    rw [add_mul, hx, zero_add] at hs
    have hsk : s * k = 0 := by
      refine hinf _ (mem_span_singleton_iff.2 ⟨s, rfl⟩) (mem_span_singleton_iff.2 ⟨s' - s, ?_⟩)
      rw [sub_mul, hs', ← hs, mul_add]; abel
    rw [← hs, mul_add, hsk, hwH s hsk, add_zero]
  obtain ⟨a, ha, hb⟩ := exists_one_sub_of_disjoint hl h96 hint
  apply hw0
  have := hrw a ha
  rw [mul_sub, mul_one, this, sub_zero] at hb
  exact hb

end FPFSimpleInj

end DartLean
