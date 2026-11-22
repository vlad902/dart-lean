module

public import DartLean.Slop.FPF.FPFStronglyRegularTop
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.FPF.FPFMaxQuotientFPF
public import DartLean.Slop.FPF.FPFRegularSelfInjective

@[expose] public section

universe u

namespace DartLean

/-! # Semiprime left FPF rings with strongly regular top are left Bezout

Left-handed throughout: "FPF" is `P_79.left`, "Bezout" is `IsBezout` (f.g. left ideals are
principal), `J = Ring.jacobson B`, `Q = Qˡ_max(B)`.

**Theorem** (`FPFTopSRBezout.isBezout`).  If `B` is semiprime and left FPF, and `S = B ⧸ J` is von
Neumann regular and reduced (*strongly regular*), then `B` is left Bezout.  Quasi-duo on either
side makes `B ⧸ J` reduced (`FPFTopSR.mem_jacobson_of_mul_self`), whence `P_67_left_of_P_96`.

## Proof

1. *Reduction to faithful ideals.*  For a f.g. left ideal `I`, Faith–Page 3.3B
   (`FPFQuot.exists_central_of_twoSided`) applied to the two-sided ideal `I B` gives a central
   idempotent `g` with `I ⊆ B g` and `l(I) ∩ B g = 0`.  Then `I' = I + B (1 - g)` is f.g. and
   faithful, and `I' = B ι` gives `I = B (ι g)`.
2. *The q-form.*  For a faithful f.g. left ideal `L`, FPF makes `L` a generator: `1 = ∑ fₖ(cₖ)` with
   `cₖ ∈ L`, `fₖ ∈ Hom_B(L, B)`.
3. *Folding in `S`* (`exists_forall_mem_mul`).  Let `W = {φ(y) mod J | y ∈ L, φ ∈ Hom(L, B)}`.
   For a central idempotent `e` of `S` with lift `ε`, `(ε y + (1 - ε) y', φ ε + φ' (1 - ε))`
   gives `e w + (1 - e) w' ∈ W` (the cross terms die since `e` is central).  In a strongly
   regular ring this folds finitely many elements of `W` into one `w ∈ W` with every one of them
   in `w S` (`w = w a w`, `e = w a` is a central idempotent, `ν = e w + (1 - e) w'`).  Applied
   to the `fₖ(cₖ)`, whose sum is `1`, this gives `y ∈ L`, `φ` with `φ(y)` right invertible
   modulo `J`, hence in `B`; rescale to `θ(y) = 1`.
4. *Dedekind finiteness.*  Extend `θ` to right multiplication by `δ ∈ Q` (complement + density,
   `exists_mul_eq_of_linearMap`).  Then `y δ = 1`; `Q` is Dedekind finite (Faith–Page 3.11B,
   `Q` regular, left self-injective, left FPF), so `δ y = 1` and every `z ∈ L` is `z = θ(z) y`.

No Pierce stalks are needed: the stalkwise argument of the proof in Burgess 1984,
Lemma 1.1 and Thm 1.3, globalises because the idempotents involved are central in `S`.
-/

namespace FPFTopSRBezout

open MaxLeftQuotientRing FPFQuot

/-! ### Strongly regular rings -/

section StronglyRegular

variable {S : Type*} [Ring S]

/-- In a ring without nonzero square-zero elements, idempotents are central. -/
theorem idem_comm (hred : ∀ a : S, a * a = 0 → a = 0) {e : S} (he : e * e = e) (r : S) :
    e * r = r * e := by
  have h1 : e * r = e * r * e := by
    have : (e * r - e * r * e) * (e * r - e * r * e) = 0 := by
      calc (e * r - e * r * e) * (e * r - e * r * e)
          = e * r * e * r - e * r * e * r * e - e * r * (e * e) * r + e * r * (e * e) * r * e := by
            noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring
    exact (sub_eq_zero.mp (hred _ this))
  have h2 : r * e = e * r * e := by
    have : (r * e - e * r * e) * (r * e - e * r * e) = 0 := by
      calc (r * e - e * r * e) * (r * e - e * r * e)
          = r * e * r * e - r * (e * e) * r * e - e * r * e * r * e
              + e * r * (e * e) * r * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring
    exact (sub_eq_zero.mp (hred _ this))
  rw [h1, h2]

/-- **Folding lemma.**  In a strongly regular ring `S`, let `W ⊆ S` be closed under
`(w, w') ↦ e w + (1 - e) w'` for central idempotents `e`.  Then finitely many elements of `W`
all lie in `w S` for a single `w ∈ W`. -/
theorem exists_forall_mem_mul (hreg : ∀ x : S, ∃ y, x = x * y * x)
    (hred : ∀ a : S, a * a = 0 → a = 0) (W : Set S)
    (hW : ∀ w ∈ W, ∀ w' ∈ W, ∀ e : S, e * e = e → (∀ r, e * r = r * e) →
      e * w + (1 - e) * w' ∈ W)
    {w₀ : S} (hw₀ : w₀ ∈ W) {ι : Type*} (x : ι → S) (s : Finset ι) (hx : ∀ k ∈ s, x k ∈ W) :
    ∃ w ∈ W, ∀ k ∈ s, ∃ t, x k = w * t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w₀, hw₀, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨w, hwW, hw⟩ := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    set w' := x k
    obtain ⟨a, ha⟩ := hreg w
    set e := w * a with he_def
    have he : e * e = e := by rw [he_def, ← mul_assoc, ← ha]
    have hc : ∀ r, e * r = r * e := idem_comm hred he
    have hc' : ∀ r, (1 - e) * r = r * (1 - e) := fun r => by
      rw [sub_mul, mul_sub, one_mul, mul_one, hc]
    have hew : e * w = w := by rw [he_def, ← ha]
    clear_value e
    set ν := e * w + (1 - e) * w' with hν
    have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have h0' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
    have h11 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h0', sub_zero]
    have hνe : ν * e = w := by
      rw [← hc, hν, mul_add, ← mul_assoc, ← mul_assoc, he, h0, zero_mul, add_zero, hew]
    have hν1 : ν * (1 - e) = (1 - e) * w' := by
      rw [← hc', hν, mul_add, ← mul_assoc, ← mul_assoc, h0', h11, zero_mul, zero_add]
    refine ⟨ν, hW _ hwW _ (hx k (Finset.mem_insert_self k s)) e he hc, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine ⟨e * a * w' + (1 - e), ?_⟩
      rw [mul_add, ← mul_assoc, ← mul_assoc, hνe, hν1, ← he_def]
      noncomm_ring
    · obtain ⟨t, ht⟩ := hw j hj
      exact ⟨e * t, by rw [← mul_assoc, hνe, ht]⟩

/-- The cross terms of a two-piece gluing along a central idempotent vanish. -/
theorem glue_eq {e : S} (he : e * e = e) (hc : ∀ r, e * r = r * e) (a b c d : S) :
    (e * a + (1 - e) * b) * e + (e * c + (1 - e) * d) * (1 - e) = e * a + (1 - e) * d := by
  have hc' : ∀ r, (1 - e) * r = r * (1 - e) := fun r => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h0' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h1 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h0', sub_zero]
  rw [← hc, ← hc']
  simp only [mul_add, ← mul_assoc, he, h0, h0', h1, zero_mul, add_zero, zero_add]

/-- `glue_eq`, grouped the other way. -/
theorem glue_eq' {e : S} (he : e * e = e) (hc : ∀ r, e * r = r * e) (a b c d : S) :
    e * (a * e + c * (1 - e)) + (1 - e) * (b * e + d * (1 - e)) = e * a + (1 - e) * d := by
  have hc' : ∀ r, (1 - e) * r = r * (1 - e) := fun r => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h0' : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h1 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h0', sub_zero]
  rw [← hc a, ← hc' c, ← hc b, ← hc' d]
  simp only [mul_add, ← mul_assoc, he, h0, h0', h1, zero_mul, add_zero, zero_add]

end StronglyRegular

/-! ### Extending maps on left ideals to `Q` -/

section Ring

variable {B : Type u} [Ring B]

/-! ### The main theorem -/

/-- **Core.**  Over a semiprime left FPF ring with strongly regular top, every finitely
generated *faithful* left ideal is principal. -/
theorem exists_eq_span_of_faithful (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (hreg : ∀ x : B ⧸ Ring.jacobson B, ∃ y, x = x * y * x)
    (hred : ∀ a : B, a * a ∈ Ring.jacobson B → a ∈ Ring.jacobson B)
    (L : Submodule B B) (hfg : L.FG) (hfaith : ∀ r : B, (∀ y ∈ L, r * y = 0) → r = 0) :
    ∃ y : B, L = Submodule.span B {y} := by
  classical
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  set π := Ideal.Quotient.mk (Ring.jacobson B)
  have hredS : ∀ a : B ⧸ Ring.jacobson B, a * a = 0 → a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hred _ ha
  -- FPF: `L` is a generator
  have hfin : Module.Finite B L := Module.Finite.iff_fg.mpr hfg
  have hfs : FaithfulSMul B L := ⟨fun {r₁ r₂} h => by
    rw [← sub_eq_zero]
    refine hfaith _ fun y hy => ?_
    have := congrArg Subtype.val (h ⟨y, hy⟩)
    simp only [SetLike.val_smul, smul_eq_mul] at this
    rw [sub_mul, this, sub_self]⟩
  obtain ⟨n, f, hf⟩ := hfpf L hfin hfs
  obtain ⟨c, hc⟩ := hf 1
  let fk : Fin n → (L →ₗ[B] B) := fun k => f ∘ₗ LinearMap.single B (fun _ => L) k
  have hsum : ∑ k, fk k (c k) = 1 := by
    rw [← hc]
    conv_rhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    rfl
  -- the set `W` and its gluing property
  let W : Set (B ⧸ Ring.jacobson B) := {s | ∃ (y : L) (φ : L →ₗ[B] B), π (φ y) = s}
  have hW : ∀ w ∈ W, ∀ w' ∈ W, ∀ e, e * e = e → (∀ r, e * r = r * e) →
      e * w + (1 - e) * w' ∈ W := by
    rintro _ ⟨y, φ, rfl⟩ _ ⟨y', φ', rfl⟩ e he hc
    obtain ⟨ε, rfl⟩ := Ideal.Quotient.mk_surjective e
    refine ⟨ε • y + (1 - ε) • y', LinearMap.toSpanSingleton B B ε ∘ₗ φ +
      LinearMap.toSpanSingleton B B (1 - ε) ∘ₗ φ', ?_⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      map_add, map_smul, smul_eq_mul, map_mul, map_sub, map_one]
    exact glue_eq' he hc _ _ _ _
  obtain ⟨_, ⟨y, φ, rfl⟩, hw⟩ := exists_forall_mem_mul hreg hredS W hW (w₀ := 0)
    ⟨0, 0, by simp⟩ (fun k => π (fk k (c k))) Finset.univ fun k _ => ⟨c k, fk k, rfl⟩
  choose t ht using fun k => hw k (Finset.mem_univ k)
  have h1 : π (φ y) * ∑ k, t k = 1 := by
    rw [Finset.mul_sum]
    simp only [← ht, ← map_sum, hsum, map_one]
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (∑ k, t k)
  have hJ : φ y * v - 1 ∈ Ring.jacobson B := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hv, h1, map_one, sub_self]
  have hu : IsUnit (φ y * v) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ 1
  obtain ⟨u, hu⟩ := hu
  -- rescale: `θ y = 1`
  let θ := LinearMap.toSpanSingleton B B (v * ↑u⁻¹) ∘ₗ φ
  have hθ : θ y = 1 := by
    simp only [θ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [← mul_assoc, ← hu, Units.mul_inv]
  -- Dedekind finiteness of `Q`
  obtain ⟨δ, hδ⟩ := exists_mul_eq_of_linearMap hns L θ
  have : IsDedekindFiniteMonoid (MaxLeftQuotientRing B) := FPFRegular.isDedekindFiniteMonoid
    (P_79_left_maxLeftQuotientRing hns hfpf) (isVonNeumannRegular hns) (injective hns)
  have hyδ : ofRing (y : B) * δ = 1 := by rw [hδ, hθ, map_one]
  have hδy : δ * ofRing (y : B) = 1 := mul_eq_one_symm hyδ
  refine ⟨y, le_antisymm (fun z hz => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr y.property)⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨θ ⟨z, hz⟩, ofRing_injective ?_⟩
  rw [smul_eq_mul, map_mul, ← hδ, mul_assoc, hδy, mul_one]

/-- **Semiprime + left FPF + strongly regular top ⟹ left Bezout.** -/
theorem isBezout (hsp : P_11 B) (hfpf : P_79.{u}.left B)
    (hreg : ∀ x : B ⧸ Ring.jacobson B, ∃ y, x = x * y * x)
    (hred : ∀ a : B, a * a ∈ Ring.jacobson B → a ∈ Ring.jacobson B) : IsBezout B := by
  refine ⟨fun I hI => ?_⟩
  -- `T = I B`, a two-sided ideal
  let T : Submodule B B := Submodule.span B {x | ∃ i ∈ I, ∃ r, x = i * r}
  have hT : ∀ t ∈ T, ∀ r, t * r ∈ T := by
    intro t ht r
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, s, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, hi, s * r, by rw [mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact T.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact T.smul_mem a hx
  obtain ⟨g, hgg, -, hTg, hl⟩ := exists_central_of_twoSided hsp hfpf T hT
  have hIT : ∀ i ∈ I, i ∈ T := fun i hi => Submodule.subset_span ⟨i, hi, 1, (mul_one i).symm⟩
  -- `L = I + B (1 - g)` is faithful
  let L : Submodule B B := I ⊔ Submodule.span B {1 - g}
  have hLfg : L.FG := Submodule.FG.sup hI (Submodule.fg_span_singleton _)
  have hfaith : ∀ r : B, (∀ y ∈ L, r * y = 0) → r = 0 := by
    intro r hr
    have hr1 : r * (1 - g) = 0 :=
      hr _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hrI : ∀ i ∈ I, r * i = 0 := fun i hi => hr i (Submodule.mem_sup_left hi)
    refine hl r (by rw [mul_sub, mul_one, sub_eq_zero] at hr1; exact hr1.symm) fun t ht => ?_
    suffices h : ∀ a, r * (a * t) = 0 by simpa using h 1
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, s, rfl⟩ := hx
      intro a
      have h := hrI _ (I.smul_mem a hi)
      rw [smul_eq_mul] at h
      rw [← mul_assoc a i s, ← mul_assoc, h, zero_mul]
    | zero => simp
    | add x y _ _ hx hy => intro a; rw [mul_add, mul_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc a b x]; exact hx (a * b)
  obtain ⟨ι, hι⟩ := exists_eq_span_of_faithful hsp hfpf hreg hred L hLfg hfaith
  refine ⟨ι * g, le_antisymm (fun i hi => ?_) ?_⟩
  · have hiL : i ∈ L := Submodule.mem_sup_left hi
    rw [hι, Submodule.mem_span_singleton] at hiL
    obtain ⟨b, hb⟩ := hiL
    rw [Submodule.mem_span_singleton]
    exact ⟨b, by rw [smul_eq_mul, ← mul_assoc, ← smul_eq_mul b ι, hb, hTg i (hIT i hi)]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hιL : ι ∈ L := hι ▸ Submodule.mem_span_singleton_self ι
    obtain ⟨i, hi, z, hz, hiz⟩ := Submodule.mem_sup.mp hιL
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [← hiz, add_mul, hTg i (hIT i hi), smul_eq_mul, mul_assoc, sub_mul, one_mul, hgg,
      sub_self, mul_zero, add_zero]
    exact hi

/-- **Semiprime + top regular + quasi-duo (either side) + left FPF ⟹ left Bezout.**  Quasi-duo
makes the regular ring `B ⧸ J` reduced, i.e. strongly regular. -/
theorem P_67_left (hsp : P_11 B) (h31 : P_31 B) (hqd : P_96.left B ∨ P_96.right B)
    (hfpf : P_79.{u}.left B) : P_67.left B :=
  isBezout hsp hfpf h31 fun _ ha => FPFTopSR.mem_jacobson_of_mul_self hqd ha

end Ring

end FPFTopSRBezout

end DartLean
