module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.Socle.Socle

@[expose] public section

/-! # Left P-injective rings with ACC on right annihilators (T_100686/T_100687)

Stated in the mirrored, *left-ideal* form for a ring `S` (applied to `S = Rᵐᵒᵖ`), with
* `hacc : WellFoundedGT (LeftAnnihilatorPoset S)` (ACC on left annihilators of `S`), and
* `hpinj : ∀ a b, r(a) ⊆ r(b) → b ∈ S a` (right P-injectivity of `S`, `l r(a) = S a`).

* `PInjACC.exists_minL` — for every `x ≠ 0` there is `y` with `x y ≠ 0` and `S (x y)` a minimal
  left ideal (Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 8.6(2), whose proof uses only the
  chain condition on annihilators).
* `PInjACC.socle_eq_top` — if moreover `S` is semiprime, the left socle of `S` is `S`, so `S` is
  semisimple (Brauer's lemma plus a maximal idempotent `f` with `S f` in the socle).
* `PInjACC.socle_op_ne_bot`, `PInjACC.isSemisimpleRing` — the statements for `R` itself.
-/

universe u

namespace DartLean

namespace PInjACC

open MulOpposite

variable {S : Type u} [Ring S]

/-- `S b` is a minimal left ideal, elementwise: `b ≠ 0` and `b ∈ S t b` whenever `t b ≠ 0`. -/
def MinL (b : S) : Prop := b ≠ 0 ∧ ∀ t : S, t * b ≠ 0 → ∃ s : S, b = s * (t * b)

theorem MinL.isAtom {b : S} (hb : MinL b) : IsAtom (Ideal.span ({b} : Set S)) := by
  refine ⟨fun h => hb.1 ?_, fun I hI => ?_⟩
  · have : b ∈ Ideal.span ({b} : Set S) := Ideal.subset_span rfl
    rw [h] at this
    simpa using this
  · by_contra hne
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hI.le hyI)
    obtain ⟨s, hs⟩ := hb.2 t hy0
    have hbI : b ∈ I := by rw [hs]; exact I.smul_mem s hyI
    exact hI.not_ge ((Ideal.span_singleton_le_iff_mem I).mpr hbI)

theorem MinL.mem_socle {b : S} (hb : MinL b) : b ∈ Ring.socle S := by
  rw [socle_eq_sSup_atoms]
  exact (le_sSup (show Ideal.span ({b} : Set S) ∈ {p : Ideal S | IsAtom p} from hb.isAtom))
    (Ideal.subset_span rfl)

/-- Right multiples of a minimal generator are `0` or minimal generators. -/
theorem MinL.mul_right {z : S} (hz : MinL z) {r : S} (hr : z * r ≠ 0) : MinL (z * r) := by
  refine ⟨hr, fun t ht => ?_⟩
  have htz : t * z ≠ 0 := fun h => ht (by rw [← mul_assoc, h, zero_mul])
  obtain ⟨s, hs⟩ := hz.2 t htz
  exact ⟨s, by
    calc z * r = s * (t * z) * r := by rw [← hs]
      _ = s * (t * (z * r)) := by simp only [mul_assoc]⟩

variable (hacc : WellFoundedGT (LeftAnnihilatorPoset S))
  (hpinj : ∀ a b : S, (∀ x : S, a * x = 0 → b * x = 0) → ∃ c : S, b = c * a)
include hacc hpinj

/-- **Step 1** (N–Y Lemma 8.6(2), mirrored): every nonzero `x` has a right multiple `x y ≠ 0`
generating a minimal left ideal.  Choose `y` with `x y ≠ 0` and `l(x y)` maximal. -/
theorem exists_minL {x : S} (hx : x ≠ 0) : ∃ y : S, MinL (x * y) := by
  classical
  let F : Set (LeftAnnihilatorPoset S) :=
    {I | ∃ y : S, x * y ≠ 0 ∧ I.val = leftAnnihilator {x * y}}
  have hF : F.Nonempty := ⟨⟨leftAnnihilator {x * 1}, _, rfl⟩, 1, by simpa using hx, rfl⟩
  obtain ⟨m, ⟨y, hy0, hm⟩, hmax⟩ := (@wellFounded_gt _ _ hacc).has_min F hF
  refine ⟨y, hy0, fun t ht => ?_⟩
  refine hpinj (t * (x * y)) (x * y) fun u hu => ?_
  by_contra hne
  have hne' : x * (y * u) ≠ 0 := by rwa [← mul_assoc]
  apply hmax ⟨leftAnnihilator {x * (y * u)}, _, rfl⟩ ⟨y * u, hne', rfl⟩
  change m.val < leftAnnihilator {x * (y * u)}
  rw [hm]
  refine lt_of_le_of_ne (fun v hv => ?_) fun heq => ht ?_
  · rw [mem_leftAnnihilator_singleton] at hv ⊢
    rw [← mul_assoc x, ← mul_assoc, hv, zero_mul]
  · have : t ∈ leftAnnihilator {x * (y * u)} := by
      rw [mem_leftAnnihilator_singleton, ← mul_assoc x, ← mul_assoc]; exact hu
    rw [← heq, mem_leftAnnihilator_singleton] at this
    exact this

omit hacc hpinj in
/-- **Brauer's lemma** (elementwise): in a semiprime ring a minimal left ideal `S b` is `S e` for an
idempotent `e`. -/
theorem MinL.exists_idempotent (hsp : P_11 S) {b : S} (hb : MinL b) :
    ∃ e : S, IsIdempotentElem e ∧ e ≠ 0 ∧ (∃ c, e = c * b) ∧ ∃ d, b = d * e := by
  have hr : ∃ r, b * r * b ≠ 0 := by
    by_contra h
    push Not at h
    exact hb.1 (hsp b h)
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hb.2 (b * r) hr
  set k := r * b with hk
  have hbk : b * k ≠ 0 := by rw [hk, ← mul_assoc]; exact hr
  have hk0 : k ≠ 0 := fun h => hbk (by rw [h, mul_zero])
  set e := r * s * b with he
  have hek : e * k = k := by
    rw [he, hk]
    calc r * s * b * (r * b) = r * (s * (b * r * b)) := by simp only [mul_assoc]
      _ = r * b := by rw [← hs]
  -- an element `x ∈ S b` with `x k = 0` is zero
  have hkill : ∀ t : S, t * b * k = 0 → t * b = 0 := by
    intro t htk
    by_contra hx
    obtain ⟨s', hs'⟩ := hb.2 t hx
    exact hbk (by rw [hs', mul_assoc, htk, mul_zero])
  have hb' : (e * (r * s) - r * s) * b = e * e - e := by
    rw [sub_mul, he]; simp only [mul_assoc]
  have hidem : e * e = e := by
    have h1 : (e * (r * s) - r * s) * b * k = 0 := by
      rw [hb', sub_mul, mul_assoc, hek, hek, sub_self]
    have h2 := hkill _ h1
    rwa [hb', sub_eq_zero] at h2
  have he0 : e ≠ 0 := fun h => hk0 (by rw [← hek, h, zero_mul])
  refine ⟨e, hidem, he0, ⟨r * s, rfl⟩, ?_⟩
  obtain ⟨d, hd⟩ := hb.2 (r * s) (by rw [← he]; exact he0)
  exact ⟨d, by rw [hd, ← he]⟩

/-- **Semiprime case**: the left socle is everything. -/
theorem socle_eq_top (hsp : P_11 S) : Ring.socle S = ⊤ := by
  classical
  -- maximal idempotent `f` with `f` in the socle, ordered by `S f = l(1 - f)`
  let F : Set (LeftAnnihilatorPoset S) :=
    {I | ∃ f : S, IsIdempotentElem f ∧ f ∈ Ring.socle S ∧ I.val = leftAnnihilator {1 - f}}
  have hF : F.Nonempty :=
    ⟨⟨leftAnnihilator {1 - 0}, _, rfl⟩, 0, IsIdempotentElem.zero, Submodule.zero_mem _, rfl⟩
  obtain ⟨m, ⟨f, hf, hfs, hm⟩, hmax⟩ := (@wellFounded_gt _ _ hacc).has_min F hF
  have hlf : ∀ x : S, x ∈ leftAnnihilator {1 - f} ↔ x * f = x := fun x => by
    rw [mem_leftAnnihilator_singleton, mul_sub, mul_one, sub_eq_zero, eq_comm]
  -- Claim A: every minimal generator lies in `S f`
  have hA : ∀ w : S, MinL w → w * f = w := by
    intro w hw
    by_contra hwf
    have hw' : w * (1 - f) ≠ 0 := by
      rw [mul_sub, mul_one]; exact sub_ne_zero.mpr (Ne.symm hwf)
    obtain ⟨g, hg, hg0, ⟨c, hc⟩, -⟩ := (hw.mul_right hw').exists_idempotent hsp
    have hgf : g * f = 0 := by
      rw [hc, mul_assoc, mul_assoc, sub_mul, one_mul, hf.eq, sub_self, mul_zero, mul_zero]
    have hgs : g ∈ Ring.socle S := by
      rw [hc]; exact Submodule.smul_mem _ c (hw.mul_right hw').mem_socle
    set h := f + g - f * g with hh
    have hhid : IsIdempotentElem h := by
      unfold IsIdempotentElem
      rw [hh]
      have h1 : f * f = f := hf.eq
      have h2 : g * g = g := hg.eq
      simp only [add_mul, sub_mul, mul_add, mul_sub, ← mul_assoc, h1, h2, hgf, zero_mul]
      simp only [mul_assoc, h2]
      rw [← mul_assoc g f g, hgf, zero_mul, mul_zero]
      abel
    have hfh : f * h = f := by
      rw [hh, mul_sub, mul_add, ← mul_assoc, hf.eq, sub_eq_iff_eq_add, add_comm]
    have hgh : g * h = g := by
      rw [hh, mul_sub, mul_add, ← mul_assoc, hg.eq, hgf, zero_mul, sub_zero, zero_add]
    have hhs : h ∈ Ring.socle S :=
      Submodule.sub_mem _ (Submodule.add_mem _ hfs hgs) (Submodule.smul_mem _ f hgs)
    apply hmax ⟨leftAnnihilator {1 - h}, _, rfl⟩ ⟨h, hhid, hhs, rfl⟩
    change m.val < leftAnnihilator {1 - h}
    rw [hm]
    have hlh : ∀ x : S, x ∈ leftAnnihilator {1 - h} ↔ x * h = x := fun x => by
      rw [mem_leftAnnihilator_singleton, mul_sub, mul_one, sub_eq_zero, eq_comm]
    refine lt_of_le_of_ne (fun x hx => ?_) fun heq => hg0 ?_
    · rw [hlf] at hx
      rw [hlh, ← hx, mul_assoc, hfh]
    · have : g ∈ leftAnnihilator {1 - h} := (hlh g).mpr hgh
      rw [← heq, hlf, hgf] at this
      exact this.symm
  -- Claim B: `f = 1`
  have hf1 : f = 1 := by
    by_contra hne
    have ha : (1 : S) - f ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨y, hy⟩ := exists_minL hacc hpinj ha
    set z := (1 - f) * y with hz
    have hfz : f * z = 0 := by
      rw [hz, ← mul_assoc, mul_sub, mul_one, hf.eq, sub_self, zero_mul]
    apply hy.1
    refine hsp z fun r => ?_
    by_cases hzr : z * r = 0
    · rw [hzr, zero_mul]
    · have := hA _ (hy.mul_right hzr)
      rw [← this, mul_assoc, hfz, mul_zero]
  rw [eq_top_iff]
  intro x _
  have : x * f ∈ Ring.socle S := Submodule.smul_mem _ x hfs
  rwa [hf1, mul_one] at this

end PInjACC

namespace PInjACC

variable {R : Type u} [Ring R]

theorem hacc_op (h90 : P_90.left R) : WellFoundedGT (LeftAnnihilatorPoset Rᵐᵒᵖ) :=
  wellFoundedGT_leftAnnihilatorPoset (R := Rᵐᵒᵖ) (T_120.mpr h90)

theorem hpinj_op (h95 : P_95.left R) :
    ∀ a b : Rᵐᵒᵖ, (∀ x : Rᵐᵒᵖ, a * x = 0 → b * x = 0) → ∃ c : Rᵐᵒᵖ, b = c * a := by
  intro a b hab
  obtain ⟨c, hc⟩ := (P_95_iff R).mp h95 a.unop b.unop fun x hx => by
    have := hab (MulOpposite.op x) (by
      change MulOpposite.op (x * a.unop) = 0
      rw [hx, MulOpposite.op_zero])
    simpa using congrArg MulOpposite.unop this
  exact ⟨MulOpposite.op c, MulOpposite.unop_injective (by simpa using hc)⟩

/-- **T_100687 core**: a nontrivial left P-injective ring with DCC on left annihilators (= ACC on right
annihilators) has a minimal right ideal. -/
theorem socle_op_ne_bot [Nontrivial R] (h95 : P_95.left R) (h90 : P_90.left R) :
    Ring.socle Rᵐᵒᵖ ≠ ⊥ := by
  obtain ⟨y, hy⟩ := exists_minL (hacc_op h90) (hpinj_op h95) (one_ne_zero (α := Rᵐᵒᵖ))
  intro h
  have := hy.mem_socle
  rw [h, Submodule.mem_bot] at this
  exact hy.1 this

/-- **T_100686 core**: a semiprime left P-injective ring with DCC on left annihilators (= ACC on right
annihilators) is semisimple. -/
theorem isSemisimpleRing (h95 : P_95.left R) (h90 : P_90.left R) (h11 : P_11 R) :
    IsSemisimpleRing R := by
  have htop := socle_eq_top (hacc_op h90) (hpinj_op h95) (P_11.symmetric h11)
  have : IsSemisimpleRing Rᵐᵒᵖ := TauCeti.socle_eq_top_iff.mp htop
  exact (SymmetricRingProperty.symmetric_iff R P_5).mpr this

end PInjACC

end DartLean
