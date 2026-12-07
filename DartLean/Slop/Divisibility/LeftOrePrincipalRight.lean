module

public import Mathlib.Algebra.Group.Units.Opposite

public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.RingProperties.P_69.Def
public import Mathlib.RingTheory.Artinian.Module
public import DartLean.Slop.Divisibility.PIRJohnson

@[expose] public section

/-! # Left Ore principal right ideal domains (Beauregard 1988)

R. A. Beauregard, *Left Ore principal right ideal domains*, Proc. Amer. Math. Soc. **102** (1988)
459–462, Theorems 7, 8, 14: a left Ore domain `R` in which every right ideal is principal is a
principal left ideal domain as soon as every atom `p` is **left bounded** (`R p` contains a
nonzero two-sided ideal).  Hence such a ring is a PLI domain or left primitive (Thm 8), and a PLI
domain or right primitive (Thm 14).

Our proof (`isPrincipalIdealRing_of_bounded`) is self-contained and avoids the factorization
theory of the paper (lengths, similarity, Beauregard 1974 / Cohn 1987):

* `exists_span_pair_eq`: left Bezout (the domain case of `GoldieBezoutSymmetry`, step 2);
  `exists_inf_eq`: `R a ∩ R b` is principal.
* *Cheap duality* (`key_le`): for `a = d c = d' c'` (`a ≠ 0`), `R c ≤ R c' ↔ d' R ≤ d R`.  Hence
  principal left ideals over `R a` satisfy DCC (`wf_lt`), and ACC when `R ⧸ a R` is Artinian
  (`Fin a`), in which case every left ideal containing `a` is principal (`isPrincipal_of_fin`);
  conversely `R ⧸ R a` Noetherian gives `Fin a` (`fin_of_isNoetherian`).
* *Left bound of an atom* (`exists_bound`): if `p R` is a maximal right ideal and the core
  `T = {t | t R ⊆ R p}` is nonzero, then `T = R s = s R` with `Fin s`: `T` is the minimal finite
  intersection of the principal left ideals `(R p : r)`.
* *Beauregard's Thm 7* (`fin_of_bounded`): choose `b R` maximal among `b` with `¬ Fin b`, an atom
  `p` with `b ∈ p R` and its bound `s`.  With `b R ∩ s R = m R`, `m = b x = s y`, `b s = m z`:
  `z` is a non-unit (else `r ↦ b r` is an injective non-surjective endomorphism of the Artinian
  `R ⧸ s R`), `y` is not finite, and `b = y' z'` with `s y = y' s`, `s z = z' s` contradicts the
  maximality of `b R`.
* For Thm 14 a right bounded atom is left bounded (`left_bounded_of_right_bounded`), by the
  Dedekind-finiteness of the right Noetherian ring `R / T` (proved elementwise).
-/

namespace DartLean
namespace LeftOrePRI

universe u

open MulOpposite

variable {R : Type u} [Ring R] [IsDomain R]

/-- The right ideal `a R`, as a left ideal of `Rᵐᵒᵖ`. -/
abbrev rs (a : R) : Ideal Rᵐᵒᵖ := Ideal.span {op a}

omit [IsDomain R] in
theorem mem_rs {a y : R} : op y ∈ rs a ↔ ∃ r, y = a * r := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.unop, by simpa using (congrArg unop hr).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨op r, by simp⟩

omit [IsDomain R] in
theorem mem_ls {a y : R} : y ∈ Ideal.span {a} ↔ ∃ r, y = r * a := by
  rw [Ideal.mem_span_singleton']
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

/-- `R ⧸ a R` (right module) is Artinian: "`a` is finite". -/
abbrev Fin (a : R) : Prop := IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs a)

theorem isUnit_of_mul_eq_one {a b : R} (h : a * b = 1) : IsUnit b :=
  ⟨⟨b, a, mul_eq_one_comm.mp h, h⟩, rfl⟩

theorem isUnit_of_mul_eq_one' {a b : R} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_eq_one_comm.mp h⟩, rfl⟩

/-! ### Cheap duality -/

/-- For `d c = a = d' c'` with `a ≠ 0`: `R c ≤ R c' ↔ d' R ≤ d R`. -/
theorem key_le {a c c' d d' : R} (ha : a ≠ 0) (h : d * c = a) (h' : d' * c' = a) :
    Ideal.span {c} ≤ Ideal.span {c'} ↔ rs d' ≤ rs d := by
  have hd : d ≠ 0 := by rintro rfl; simp at h; exact ha h.symm
  have hc' : c' ≠ 0 := by rintro rfl; simp at h'; exact ha h'.symm
  rw [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem, mem_ls, mem_rs]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e, mul_right_cancel₀ hc' ?_⟩
    rw [h', mul_assoc, h]
  · rintro ⟨e, rfl⟩
    refine ⟨e, mul_left_cancel₀ hd ?_⟩
    rw [h, ← mul_assoc, h']

/-! ### Left Bezout and intersections -/

section Bezout

variable [IsPrincipalIdealRing Rᵐᵒᵖ]
  (hore : ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c)
include hore

/-- Left Bezout for two generators, one nonzero (the domain case of
`GoldieBezout.exists_span_pair_eq`). -/
theorem exists_span_pair_eq_of_ne {c : R} (hc : c ≠ 0) (x : R) :
    ∃ h : R, Ideal.span ({c, x} : Set R) = Ideal.span {h} := by
  obtain ⟨u, v, hu, huv⟩ := hore x c hc
  obtain ⟨g, p, q, a, b, hvg, hug, hg⟩ := GoldieBezout.exists_right_gcd inferInstance v u
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hug; exact hu hug
  obtain ⟨m, μ, ν, α, β, hμ, hν, hm⟩ :=
    GoldieBezout.exists_right_gcd inferInstance (1 - a * p) (a * q)
  set n := b * p * α + (1 - b * q) * β with hn
  have hvm : v * m = u * n := by
    have h1 : v * (1 - a * p) = u * (b * p) := by
      have : v * a = g - u * b := by rw [hg]; abel
      rw [mul_sub, mul_one, ← mul_assoc, this, sub_mul, ← hvg, ← mul_assoc]; abel
    have h2 : v * (a * q) = u * (1 - b * q) := by
      have : v * a = g - u * b := by rw [hg]; abel
      rw [← mul_assoc, this, sub_mul, ← hug, mul_sub, mul_one, ← mul_assoc]
    have e : v * m = v * (1 - a * p) * α + v * (a * q) * β := by rw [hm]; noncomm_ring
    rw [e, h1, h2, hn]; noncomm_ring
  set h := μ * c + ν * x with hh
  have hpq : p * c = q * x := by
    have : g * (p * c - q * x) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hvg, ← hug, huv, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg0)
  have hmh : m * h = c := by
    rw [hh, mul_add, ← mul_assoc, ← mul_assoc, ← hμ, ← hν, sub_mul, one_mul, mul_assoc,
      mul_assoc, hpq]; abel
  have hnh : n * h = x := by
    have : u * (n * h) = u * x := by
      rw [← mul_assoc, ← hvm, mul_assoc, hmh, huv]
    exact mul_left_cancel₀ hu this
  refine ⟨h, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · exact Ideal.mem_span_singleton'.mpr ⟨m, hmh⟩
    · exact Ideal.mem_span_singleton'.mpr ⟨n, hnh⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_pair.mpr ⟨μ, ν, rfl⟩

/-- Left Bezout: `R a + R b` is principal. -/
theorem exists_span_pair_eq (a b : R) : ∃ h : R, Ideal.span ({a, b} : Set R) = Ideal.span {h} := by
  by_cases ha : a = 0
  · exact ⟨b, by subst ha; rw [Ideal.span_insert_zero]⟩
  · exact exists_span_pair_eq_of_ne hore ha b

theorem exists_sup_eq (a b : R) : ∃ h : R, Ideal.span {a} ⊔ Ideal.span {b} = Ideal.span {h} := by
  obtain ⟨h, hh⟩ := exists_span_pair_eq hore a b
  exact ⟨h, by rw [← hh, Ideal.span_insert]⟩

/-- `R a ∩ R b` is principal. -/
theorem exists_inf_eq (a b : R) : ∃ m : R, Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {m} := by
  by_cases ha : a = 0
  · exact ⟨0, by subst ha; simp⟩
  obtain ⟨d, hd⟩ := exists_span_pair_eq hore a b
  have haL : a ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
  have hbL : b ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
  have hdL : d ∈ Ideal.span ({a, b} : Set R) := hd ▸ Ideal.mem_span_singleton_self d
  obtain ⟨a1, ha1⟩ := mem_ls.mp haL
  obtain ⟨b1, hb1⟩ := mem_ls.mp hbL
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hdL
  have hd0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at ha1; exact ha ha1
  have hone : u * a1 + v * b1 = 1 := by
    have : (u * a1 + v * b1) * d = 1 * d := by
      rw [one_mul, add_mul, mul_assoc, mul_assoc, ← ha1, ← hb1, huv]
    exact mul_right_cancel₀ hd0 this
  obtain ⟨m, hm⟩ := exists_span_pair_eq hore (a1 * v * b) (b1 * u * a)
  refine ⟨m, ?_⟩
  rw [← hm]
  have hg1a : a1 * v * b = a - a1 * u * a := by
    have hvb : v * b1 = 1 - u * a1 := by rw [← hone]; abel
    rw [hb1, ha1, show a1 * v * (b1 * d) = a1 * (v * b1) * d by noncomm_ring, hvb]
    noncomm_ring
  have hg2b : b1 * u * a = b - b1 * v * b := by
    have hua : u * a1 = 1 - v * b1 := by rw [← hone]; abel
    rw [hb1, ha1, show b1 * u * (a1 * d) = b1 * (u * a1) * d by noncomm_ring, hua]
    noncomm_ring
  apply le_antisymm
  · intro x ⟨hxa, hxb⟩
    obtain ⟨α, rfl⟩ := mem_ls.mp hxa
    obtain ⟨β, hβ⟩ := mem_ls.mp hxb
    have hab : α * a1 = β * b1 := by
      apply mul_right_cancel₀ hd0
      rw [mul_assoc, mul_assoc, ← ha1, ← hb1, hβ]
    refine Ideal.mem_span_pair.mpr ⟨α, β, ?_⟩
    have : α * a = α * (a1 * v * b) + α * a1 * u * a := by rw [hg1a]; noncomm_ring
    rw [this, hab]; noncomm_ring
  · rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [hg1a]; exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self a)
          (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a))
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)
    · refine ⟨?_, ?_⟩
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)
      · rw [hg2b]; exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self b)
          (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))

end Bezout

/-! ### Chain conditions via the cheap duality -/

section Chains

/-- Principal left ideals containing `a`. -/
abbrev PL (a : R) := {L : Ideal R // L.IsPrincipal ∧ a ∈ L}

omit [IsDomain R] in
theorem exists_pair {a : R} (L : PL a) : ∃ q : R × R, L.val = Ideal.span {q.1} ∧ q.2 * q.1 = a := by
  obtain ⟨⟨c, hc⟩, haL⟩ := L.property
  rw [hc] at haL
  obtain ⟨d, hd⟩ := mem_ls.mp haL
  exact ⟨(c, d), hc, hd.symm⟩

/-- The cofactor right ideal `d R` of `L = R c ∋ a = d c`. -/
noncomputable def cofR {a : R} (L : PL a) : Ideal Rᵐᵒᵖ := rs (Classical.choose (exists_pair L)).2

theorem le_iff_cofR {a : R} (ha : a ≠ 0) (L L' : PL a) : L ≤ L' ↔ cofR L' ≤ cofR L := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_pair L)
  obtain ⟨h1', h2'⟩ := Classical.choose_spec (exists_pair L')
  change L.val ≤ L'.val ↔ _
  rw [h1, h1']
  exact key_le ha h2 h2'

theorem strictAnti_cofR {a : R} (ha : a ≠ 0) : StrictAnti (cofR (a := a)) := by
  intro L L' h
  rw [lt_iff_le_not_ge] at h ⊢
  rw [le_iff_cofR ha, le_iff_cofR ha] at h
  exact h

omit [IsDomain R] in
theorem le_cofR {a : R} (L : PL a) : rs a ≤ cofR L := by
  obtain ⟨-, h2⟩ := Classical.choose_spec (exists_pair L)
  unfold cofR
  rw [Ideal.span_singleton_le_iff_mem, mem_rs]
  exact ⟨_, h2.symm⟩

/-- **DCC** on principal left ideals containing `a ≠ 0` (right Noetherian). -/
theorem wf_lt [IsNoetherianRing Rᵐᵒᵖ] {a : R} (ha : a ≠ 0) : WellFoundedLT (PL a) :=
  (strictAnti_cofR ha).wellFoundedLT

/-- **ACC** on principal left ideals containing a finite `a ≠ 0`. -/
theorem wf_gt {a : R} (ha : a ≠ 0) (hfin : Fin a) : WellFoundedGT (PL a) := by
  have : WellFoundedLT (Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs a)) := hfin
  let f : PL a → Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs a) := fun L =>
    (Submodule.comapMkQRelIso (rs a)).symm ⟨cofR L, le_cofR L⟩
  have hf : StrictAnti f := by
    intro L L' h
    exact (Submodule.comapMkQRelIso (rs a)).symm.strictMono
      (show (⟨cofR L', le_cofR L'⟩ : Set.Ici (rs a)) < ⟨cofR L, le_cofR L⟩ from
        strictAnti_cofR ha h)
  exact hf.wellFoundedGT

variable [IsPrincipalIdealRing Rᵐᵒᵖ]
  (hore : ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c)

include hore in
/-- If `a ≠ 0` is finite, every left ideal containing `a` is principal. -/
theorem isPrincipal_of_fin {a : R} (ha : a ≠ 0) (hfin : Fin a) {L : Ideal R} (haL : a ∈ L) :
    L.IsPrincipal := by
  have := wf_gt ha hfin
  obtain ⟨M, hM, hmax⟩ := (wellFounded_gt (α := PL a)).has_min {M | M.val ≤ L}
    ⟨⟨Ideal.span {a}, inferInstance, Ideal.mem_span_singleton_self a⟩,
      (Ideal.span_singleton_le_iff_mem _).mpr haL⟩
  obtain ⟨⟨g, hg0⟩, haM⟩ := M.property
  have hg : M.val = Ideal.span {g} := hg0
  have hLM : L ≤ M.val := by
    intro x hx
    obtain ⟨h, hh⟩ := exists_sup_eq hore g x
    let M' : PL a := ⟨Ideal.span {h}, inferInstance,
      hh ▸ Ideal.mem_sup_left (hg ▸ haM)⟩
    have hMM' : M ≤ M' := by
      change M.val ≤ Ideal.span {h}
      rw [← hh, hg]; exact le_sup_left
    have hM'L : M'.val ≤ L := by
      change Ideal.span {h} ≤ L
      rw [← hh, sup_le_iff]
      exact ⟨hg ▸ hM, (Ideal.span_singleton_le_iff_mem _).mpr hx⟩
    have heq : M = M' := by
      by_contra hne
      exact hmax M' hM'L (lt_of_le_of_ne hMM' hne)
    have : x ∈ M'.val := by
      change x ∈ Ideal.span {h}
      rw [← hh]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
    rwa [← heq] at this
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rw [← hg0]; exact hLM
  · rw [← hg0]; exact hM

include hore in
/-- If `a ≠ 0` is finite, `R ⧸ R a` is a Noetherian left module. -/
theorem isNoetherian_of_fin {a : R} (ha : a ≠ 0) (hfin : Fin a) :
    IsNoetherian R (R ⧸ Ideal.span {a}) := by
  refine ⟨fun N => ?_⟩
  have hle : Ideal.span {a} ≤ N.comap (Ideal.span {a}).mkQ := by
    intro x hx
    simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero _).mpr hx]
  obtain ⟨c, hc⟩ := isPrincipal_of_fin hore ha hfin
    ((Ideal.span_singleton_le_iff_mem _).mp hle)
  rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) N, hc]
  exact (Submodule.fg_span_singleton c).map _

omit [IsDomain R] in
theorem exists_rpair {a : R} {K : Ideal Rᵐᵒᵖ} (hK : rs a ≤ K) :
    ∃ q : R × R, K = rs q.1 ∧ q.1 * q.2 = a := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal K).principal
  have : op a ∈ K := hK (Ideal.mem_span_singleton_self _)
  rw [hd] at this
  obtain ⟨c, hc⟩ := mem_rs.mp (show op a ∈ rs d.unop by rw [rs, op_unop]; exact this)
  exact ⟨(d.unop, c), by rw [rs, op_unop]; exact hd, hc.symm⟩

/-- `R ⧸ R a` Noetherian (left) ⟹ `a` finite. -/
theorem fin_of_isNoetherian {a : R} (ha : a ≠ 0) [IsNoetherian R (R ⧸ Ideal.span {a})] :
    Fin a := by
  have : WellFoundedGT (Submodule R (R ⧸ Ideal.span {a})) := isNoetherian_iff.mp inferInstance
  let e := Submodule.comapMkQRelIso (rs a)
  let e' := Submodule.comapMkQRelIso (Ideal.span {a})
  let q : Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs a) → R × R := fun K =>
    Classical.choose (exists_rpair (e K).property)
  have hq : ∀ K, (e K).val = rs (q K).1 ∧ (q K).1 * (q K).2 = a := fun K =>
    Classical.choose_spec (exists_rpair (e K).property)
  have hle : ∀ K, Ideal.span {a} ≤ Ideal.span {(q K).2} := fun K => by
    rw [Ideal.span_singleton_le_iff_mem, mem_ls]
    exact ⟨_, (hq K).2.symm⟩
  let f : Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs a) → Submodule R (R ⧸ Ideal.span {a}) := fun K =>
    e'.symm ⟨Ideal.span {(q K).2}, hle K⟩
  have hiff : ∀ K K', K ≤ K' ↔ f K' ≤ f K := by
    intro K K'
    rw [← e.le_iff_le, e'.symm.le_iff_le]
    change (e K).val ≤ (e K').val ↔ Ideal.span {(q K').2} ≤ Ideal.span {(q K).2}
    rw [(hq K).1, (hq K').1]
    exact (key_le ha (hq K').2 (hq K).2).symm
  have hf : StrictAnti f := by
    intro K K' h
    rw [lt_iff_le_not_ge] at h ⊢
    rw [hiff, hiff] at h
    exact h
  exact hf.wellFoundedLT

end Chains

/-! ### Finite elements -/

section Finite

/-- Left multiplication by `a`, `R ⧸ c R → R ⧸ a c R`, of right modules. -/
noncomputable def mulMap (a c : R) : (Rᵐᵒᵖ ⧸ rs c) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ rs (a * c)) :=
  (rs c).mapQ (rs (a * c)) (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op a)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change op c * op a ∈ rs (a * c)
    rw [← op_mul]; exact Ideal.mem_span_singleton_self _)

omit [IsDomain R] in
theorem mulMap_mk (a c r : R) :
    mulMap a c (Submodule.Quotient.mk (op r)) = Submodule.Quotient.mk (op (a * r)) := by
  simp [mulMap, Submodule.mapQ_apply, LinearMap.toSpanSingleton_apply, op_mul]

omit [IsDomain R] in
theorem mk_eq_zero_iff {a y : R} :
    (Submodule.Quotient.mk (op y) : Rᵐᵒᵖ ⧸ rs a) = 0 ↔ ∃ r, y = a * r := by
  rw [Submodule.Quotient.mk_eq_zero]; exact mem_rs

omit [IsDomain R] in
theorem quot_ind {a : R} {P : (Rᵐᵒᵖ ⧸ rs a) → Prop}
    (h : ∀ r : R, P (Submodule.Quotient.mk (op r))) (x : Rᵐᵒᵖ ⧸ rs a) : P x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  simpa using h y.unop

theorem mulMap_injective {a : R} (ha : a ≠ 0) (c : R) : Function.Injective (mulMap a c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  refine quot_ind fun r hr => ?_
  rw [mulMap_mk, mk_eq_zero_iff] at hr
  obtain ⟨t, ht⟩ := hr
  rw [mul_assoc] at ht
  exact mk_eq_zero_iff.mpr ⟨t, mul_left_cancel₀ ha ht⟩

omit [IsDomain R] in
theorem fin_of_isUnit {a : R} (ha : IsUnit a) : Fin a := by
  have : rs a = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) ha.op
  have hs : Subsingleton (Rᵐᵒᵖ ⧸ rs a) := by
    rw [this]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  exact isArtinian_of_injective (0 : (Rᵐᵒᵖ ⧸ rs a) →ₗ[Rᵐᵒᵖ] PUnit.{u + 1})
    (fun x y _ => Subsingleton.elim x y)

omit [IsDomain R] in
/-- A left factor of a finite element is finite. -/
theorem fin_of_mul_right {b x : R} (h : Fin (b * x)) : Fin b := by
  have hle : rs (b * x) ≤ rs b := by
    rw [Ideal.span_singleton_le_iff_mem, mem_rs]; exact ⟨x, rfl⟩
  exact isArtinian_of_surjective _ (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- A right factor of a finite element is finite. -/
theorem fin_of_mul_left {a y : R} (ha : a ≠ 0) (h : Fin (a * y)) : Fin y :=
  isArtinian_of_injective (mulMap a y) (mulMap_injective ha y)

omit [IsDomain R] in
/-- Products of finite elements are finite. -/
theorem fin_mul {a c : R} (ha : Fin a) (hc : Fin c) : Fin (a * c) := by
  have hle : rs (a * c) ≤ rs a := by
    rw [Ideal.span_singleton_le_iff_mem, mem_rs]; exact ⟨c, rfl⟩
  refine isArtinian_of_range_eq_ker (mulMap a c) (Submodule.factor hle) ?_
  ext z
  induction z using quot_ind with
  | h r =>
  have hfac : ∀ y : R, Submodule.factor hle (Submodule.Quotient.mk (op y)) =
      (Submodule.Quotient.mk (op y) : Rᵐᵒᵖ ⧸ rs a) := fun y => Submodule.factor_mk hle _
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, hw⟩
    induction w using quot_ind with
    | h t =>
    rw [mulMap_mk] at hw
    rw [← hw, hfac, mk_eq_zero_iff]; exact ⟨t, rfl⟩
  · intro hz
    rw [hfac] at hz
    obtain ⟨t, rfl⟩ := mk_eq_zero_iff.mp hz
    exact ⟨Submodule.Quotient.mk (op t), mulMap_mk a c t⟩

end Finite

/-! ### Atoms -/

section Atom

omit [IsDomain R] in
theorem fin_of_isMaximal {p : R} (hp : (rs p).IsMaximal) : Fin p := by
  have : IsSimpleModule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs p) :=
    isSimpleModule_iff_isCoatom.mpr ((Ideal.isMaximal_def).mp hp)
  classical
  have : Finite (Submodule Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ rs p)) := Finite.of_equiv _ IsSimpleOrder.equivBool.symm
  exact Finite.to_wellFoundedLT

omit [IsDomain R] in
theorem not_isUnit_of_isMaximal {p : R} (hp : (rs p).IsMaximal) : ¬ IsUnit p := by
  intro hu
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hu.op)

theorem isUnit_or_isUnit {p e c : R} (hp0 : p ≠ 0) (hp : (rs p).IsMaximal) (hpe : p = e * c) :
    IsUnit e ∨ IsUnit c := by
  have hle : rs p ≤ rs e := by
    rw [Ideal.span_singleton_le_iff_mem, mem_rs]; exact ⟨c, hpe⟩
  by_cases htop : rs e = ⊤
  swap
  · have h := (hp.eq_of_le htop hle).symm
    right
    have : op e ∈ rs p := h ▸ Ideal.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := mem_rs.mp this
    refine isUnit_of_mul_eq_one (a := r) (mul_left_cancel₀ hp0 ?_)
    rw [mul_one, ← mul_assoc, ← hr, ← hpe]
  · left
    have : op 1 ∈ rs e := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := mem_rs.mp this
    exact isUnit_of_mul_eq_one' hr.symm

variable [IsPrincipalIdealRing Rᵐᵒᵖ]
  (hore : ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c)
include hore

/-- An atom `p` (`p R` maximal) generates a maximal left ideal. -/
theorem isMaximal_span {p : R} (hp0 : p ≠ 0) (hp : (rs p).IsMaximal) :
    (Ideal.span {p}).IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun h => not_isUnit_of_isMaximal hp ?_, fun L hL => ?_⟩
  · obtain ⟨r, hr⟩ := mem_ls.mp (show (1 : R) ∈ Ideal.span {p} by rw [h]; trivial)
    exact isUnit_of_mul_eq_one hr.symm
  · have hpL : p ∈ L := hL.le (Ideal.mem_span_singleton_self p)
    obtain ⟨c, hc⟩ := isPrincipal_of_fin hore hp0 (fin_of_isMaximal hp) hpL
    have hc' : L = Ideal.span {c} := hc
    rw [hc'] at hpL
    obtain ⟨e, he⟩ := mem_ls.mp hpL
    rcases isUnit_or_isUnit hp0 hp he with h | h
    · exfalso
      apply hL.ne
      rw [hc', he]
      exact le_antisymm (by
          rw [Ideal.span_singleton_le_iff_mem, mem_ls]; exact ⟨e, rfl⟩)
        (by
          rw [Ideal.span_singleton_le_iff_mem, mem_ls]
          obtain ⟨u, rfl⟩ := h
          exact ⟨↑u⁻¹, by simp [← mul_assoc]⟩)
    · rw [hc']; exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) h

end Atom

/-! ### The left bound of an atom -/

section Bound

omit [IsDomain R] in
theorem isNoetherian_inf {L L' : Ideal R} [IsNoetherian R (R ⧸ L)] [IsNoetherian R (R ⧸ L')] :
    IsNoetherian R (R ⧸ (L ⊓ L')) := by
  let f := L.mkQ.prod L'.mkQ
  have : L ⊓ L' = LinearMap.ker f := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [this]
  exact isNoetherian_of_linearEquiv f.quotKerEquivRange.symm

omit [IsDomain R] in
theorem isNoetherian_colon {L : Ideal R} [IsNoetherian R (R ⧸ L)] (r : R) :
    IsNoetherian R (R ⧸ DartLean.PIRJohnson.lannRel L r) := by
  let f := L.mkQ ∘ₗ LinearMap.toSpanSingleton R R r
  have : DartLean.PIRJohnson.lannRel L r = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, DartLean.PIRJohnson.lannRel]
  rw [this]
  exact isNoetherian_of_linearEquiv f.quotKerEquivRange.symm

variable [IsPrincipalIdealRing Rᵐᵒᵖ]
  (hore : ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c)
include hore

theorem colon_principal (p r : R) : ∃ r' : R, DartLean.PIRJohnson.lannRel (Ideal.span {p}) r = Ideal.span {r'} := by
  by_cases hr : r = 0
  · refine ⟨1, ?_⟩
    rw [Ideal.span_singleton_one, eq_top_iff]
    intro x _
    rw [DartLean.PIRJohnson.mem_lannRel, hr, mul_zero]; exact zero_mem _
  obtain ⟨m, hm⟩ := exists_inf_eq hore r p
  have hmr : m ∈ Ideal.span {r} :=
    (show m ∈ Ideal.span {r} ⊓ Ideal.span {p} by rw [hm]; exact Ideal.mem_span_singleton_self m).1
  obtain ⟨r', rfl⟩ := mem_ls.mp hmr
  refine ⟨r', le_antisymm (fun x hx => ?_) ?_⟩
  · rw [DartLean.PIRJohnson.mem_lannRel] at hx
    have : x * r ∈ Ideal.span {r} ⊓ Ideal.span {p} :=
      ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self r), hx⟩
    rw [hm] at this
    obtain ⟨y, hy⟩ := mem_ls.mp this
    rw [← mul_assoc] at hy
    exact mem_ls.mpr ⟨y, mul_right_cancel₀ hr hy⟩
  · rw [Ideal.span_singleton_le_iff_mem, DartLean.PIRJohnson.mem_lannRel]
    have : r' * r ∈ Ideal.span {r} ⊓ Ideal.span {p} := hm ▸ Ideal.mem_span_singleton_self _
    exact this.2

/-- **The left bound of a left bounded atom** is a finite invariant element: if `p R` is a maximal
right ideal and `t₀ ≠ 0` has `t₀ R ⊆ R p`, then there is `s ≠ 0` with `R s = s R ⊆ p R ∩ R p`
and `R ⧸ s R` Artinian. -/
theorem exists_bound {p : R} (hp0 : p ≠ 0) (hp : (rs p).IsMaximal) {t0 : R} (ht0 : t0 ≠ 0)
    (hcore : ∀ r, t0 * r ∈ Ideal.span {p}) :
    ∃ s : R, s ≠ 0 ∧ (∀ r, ∃ r', r * s = s * r') ∧ (∀ r, ∃ r', s * r = r' * s) ∧
      (∃ r, s = p * r) ∧ Fin s := by
  have hNp : IsNoetherian R (R ⧸ Ideal.span {p}) := isNoetherian_of_fin hore hp0 (fin_of_isMaximal hp)
  set T : Ideal R := ⨅ r, DartLean.PIRJohnson.lannRel (Ideal.span {p}) r with hT
  have mem_T : ∀ x, x ∈ T ↔ ∀ r, x * r ∈ Ideal.span {p} := fun x => by
    simp only [hT, Submodule.mem_iInf, DartLean.PIRJohnson.mem_lannRel]
  have ht0T : t0 ∈ T := (mem_T t0).mpr hcore
  have := wf_lt ht0
  obtain ⟨M, ⟨hTM, hNM⟩, hmin⟩ := (wellFounded_lt (α := PL t0)).has_min
    {M | T ≤ M.val ∧ IsNoetherian R (R ⧸ M.val)}
    ⟨⟨Ideal.span {p}, inferInstance, by simpa using hcore 1⟩,
      fun x hx => by simpa using (mem_T x).mp hx 1, hNp⟩
  obtain ⟨⟨g, hg0⟩, -⟩ := M.property
  have hg : M.val = Ideal.span {g} := hg0
  have hMT : M.val ≤ T := by
    intro x hx
    rw [mem_T]
    intro r
    obtain ⟨r', hr'⟩ := colon_principal hore p r
    obtain ⟨m, hm⟩ := exists_inf_eq hore g r'
    have hNM' : IsNoetherian R (R ⧸ (M.val ⊓ DartLean.PIRJohnson.lannRel (Ideal.span {p}) r)) := by
      have := isNoetherian_colon (L := Ideal.span {p}) r
      exact isNoetherian_inf
    have hTc : T ≤ DartLean.PIRJohnson.lannRel (Ideal.span {p}) r := iInf_le _ r
    let N : PL t0 := ⟨M.val ⊓ DartLean.PIRJohnson.lannRel (Ideal.span {p}) r,
      ⟨m, by rw [hg, hr', hm]⟩, ⟨hTM ht0T, hTc ht0T⟩⟩
    have hNle : N ≤ M := show M.val ⊓ _ ≤ M.val from inf_le_left
    have hNeq : N = M := by
      by_contra hne
      exact hmin N ⟨le_inf hTM hTc, hNM'⟩ (lt_of_le_of_ne hNle hne)
    have : x ∈ N.val := by rw [hNeq]; exact hx
    exact DartLean.PIRJohnson.mem_lannRel.mp this.2
  have hTeq : T = Ideal.span {g} := hg ▸ le_antisymm hTM hMT
  have hgT : ∀ x, x ∈ T ↔ ∃ r, x = r * g := fun x => by rw [hTeq, mem_ls]
  have hgne : g ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := (hgT t0).mp ht0T
    exact ht0 (by simpa using hr)
  have hTr : ∀ x r, x ∈ T → x * r ∈ T := fun x r hx =>
    (mem_T _).mpr fun r' => by rw [mul_assoc]; exact (mem_T x).mp hx _
  have hgg : g ∈ T := (hgT g).mpr ⟨1, (one_mul g).symm⟩
  -- `T` as a right ideal is principal: `T = x R`
  let Tr : Ideal Rᵐᵒᵖ :=
    { carrier := {y | y.unop ∈ T}
      add_mem' := fun ha hb => T.add_mem ha hb
      zero_mem' := T.zero_mem
      smul_mem' := fun c y hy => by
        change (c * y).unop ∈ T
        rw [unop_mul]; exact hTr _ _ hy }
  obtain ⟨x', hx'⟩ := (IsPrincipalIdealRing.principal Tr).principal
  set x := x'.unop with hxdef
  have hTx : ∀ y, y ∈ T ↔ ∃ r, y = x * r := fun y => by
    change op y ∈ Tr ↔ _
    rw [hx', show Submodule.span Rᵐᵒᵖ {x'} = rs x by simp [rs, hxdef]]
    exact mem_rs
  have hxT : x ∈ T := (hTx x).mpr ⟨1, (mul_one x).symm⟩
  obtain ⟨u, hu⟩ := (hTx g).mp hgg
  obtain ⟨v, hv⟩ := (hgT x).mp hxT
  obtain ⟨w, hw⟩ := (hTx (v * x)).mp (T.mul_mem_left v hxT)
  have hx0 : x ≠ 0 := by rintro hx; rw [hx, zero_mul] at hu; exact hgne hu
  have hwu : w * u = 1 := by
    apply mul_left_cancel₀ hx0
    rw [mul_one, ← mul_assoc, ← hw, mul_assoc, ← hu, ← hv]
  have huw : u * w = 1 := mul_eq_one_comm.mp hwu
  have hxg : x = g * w := by rw [hu, mul_assoc, huw, mul_one]
  have hinv1 : ∀ r, ∃ r', r * g = g * r' := fun r => by
    obtain ⟨z, hz⟩ := (hTx (r * g)).mp (T.mul_mem_left r hgg)
    exact ⟨w * z, by rw [hz, hxg, mul_assoc]⟩
  refine ⟨g, hgne, hinv1, fun r => (hgT _).mp (hTr g r hgg), ?_, ?_⟩
  · obtain ⟨y, hy⟩ := mem_ls.mp (by simpa using (mem_T g).mp hgg 1)
    obtain ⟨y'', hy''⟩ := hinv1 y
    have hy0 : y ≠ 0 := by rintro rfl; rw [zero_mul] at hy; exact hgne hy
    refine ⟨y'', mul_left_cancel₀ hy0 ?_⟩
    rw [hy'', hy, ← mul_assoc, ← hy]
  · rw [hg] at hNM
    exact fin_of_isNoetherian hgne

end Bound

/-! ### Beauregard's Theorem 7 -/

section Main

omit [IsDomain R] in
theorem rs_unop_eq {M : Ideal Rᵐᵒᵖ} {p' : Rᵐᵒᵖ} (h : M = Submodule.span Rᵐᵒᵖ {p'}) :
    M = rs p'.unop := by
  rw [h]; simp [rs]

variable [IsPrincipalIdealRing Rᵐᵒᵖ]
  (hore : ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c)
include hore

/-- **Beauregard 1988, Thm 7 (elementwise)**: if every atom is left bounded, every nonzero
element is finite. -/
theorem fin_of_bounded
    (hbound : ∀ p : R, p ≠ 0 → (rs p).IsMaximal → ∃ t, t ≠ 0 ∧ ∀ r, t * r ∈ Ideal.span {p})
    {a : R} (ha : a ≠ 0) : Fin a := by
  by_contra hna
  obtain ⟨K, ⟨b, hb0, rfl, hbfin⟩, hKmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ)
      {K | ∃ b : R, b ≠ 0 ∧ K = rs b ∧ ¬ Fin b} ⟨rs a, a, ha, rfl, hna⟩
  have hne : rs b ≠ ⊤ := by
    intro h
    obtain ⟨r, hr⟩ := mem_rs.mp (show op (1 : R) ∈ rs b by rw [h]; trivial)
    exact hbfin (fin_of_isUnit (isUnit_of_mul_eq_one' hr.symm))
  obtain ⟨M, hM, hbM⟩ := Ideal.exists_le_maximal (rs b) hne
  obtain ⟨p', hp'⟩ := (IsPrincipalIdealRing.principal M).principal
  set p := p'.unop
  have hMp : M = rs p := rs_unop_eq hp'
  rw [hMp] at hM hbM
  obtain ⟨c, hc⟩ := mem_rs.mp (hbM (Ideal.mem_span_singleton_self _))
  have hp0 : p ≠ 0 := by rintro hp; rw [hp, zero_mul] at hc; exact hb0 hc
  obtain ⟨t, ht, hcore⟩ := hbound p hp0 hM
  obtain ⟨s, hs0, hinv1, hinv2, ⟨sp, hsp⟩, hsfin⟩ := exists_bound hore hp0 hM ht hcore
  obtain ⟨m', hm'⟩ := (IsPrincipalIdealRing.principal (rs b ⊓ rs s)).principal
  set m := m'.unop
  have hm : rs b ⊓ rs s = rs m := rs_unop_eq hm'
  have hmmem : op m ∈ rs b ⊓ rs s := hm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨x, hmx⟩ := mem_rs.mp hmmem.1
  obtain ⟨y, hmy⟩ := mem_rs.mp hmmem.2
  obtain ⟨bt, hbt⟩ := hinv1 b
  have hbs : op (b * s) ∈ rs m := by
    rw [← hm]
    exact ⟨mem_rs.mpr ⟨s, rfl⟩, mem_rs.mpr ⟨bt, hbt⟩⟩
  obtain ⟨z, hz⟩ := mem_rs.mp hbs
  have hsxz : s = x * z := mul_left_cancel₀ hb0 (by rw [hz, hmx, mul_assoc])
  have hbtyz : bt = y * z := mul_left_cancel₀ hs0 (by rw [← hbt, hz, hmy, mul_assoc])
  -- `z` is not a unit
  have hzu : ¬ IsUnit z := by
    rintro ⟨U, hU⟩
    have hxs : x = s * ↑U⁻¹ := by rw [hsxz, ← hU, mul_assoc, Units.mul_inv, mul_one]
    let f : (Rᵐᵒᵖ ⧸ rs s) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ rs s) :=
      (rs s).mapQ (rs s) (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op b)) (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        change op s * op b ∈ rs s
        rw [← op_mul, hbt]; exact mem_rs.mpr ⟨bt, rfl⟩)
    have hf : ∀ r : R, f (Submodule.Quotient.mk (op r)) = Submodule.Quotient.mk (op (b * r)) :=
      fun r => by simp [f, Submodule.mapQ_apply, LinearMap.toSpanSingleton_apply, op_mul]
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      refine quot_ind fun r hr => ?_
      rw [hf, mk_eq_zero_iff] at hr
      obtain ⟨q, hq⟩ := hr
      have : op (b * r) ∈ rs m := by
        rw [← hm]; exact ⟨mem_rs.mpr ⟨r, rfl⟩, mem_rs.mpr ⟨q, hq⟩⟩
      obtain ⟨q', hq'⟩ := mem_rs.mp this
      rw [hmx, mul_assoc] at hq'
      have hr' := mul_left_cancel₀ hb0 hq'
      exact mk_eq_zero_iff.mpr ⟨↑U⁻¹ * q', by rw [hr', hxs, mul_assoc]⟩
    obtain ⟨w, hw⟩ := IsArtinian.surjective_of_injective_endomorphism f hinj
      (Submodule.Quotient.mk (op 1))
    induction w using quot_ind with
    | h r =>
    rw [hf, Submodule.Quotient.eq, ← op_sub] at hw
    obtain ⟨q, hq⟩ := mem_rs.mp hw
    have h1 : (1 : R) = p * (c * r - sp * q) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hc, ← hsp, ← hq]; abel
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _)
      (isUnit_of_mul_eq_one' h1.symm).op)
  -- `y` is not finite
  have hyfin : ¬ Fin y := fun hy =>
    hbfin (fin_of_mul_right (x := x) (by rw [← hmx, hmy]; exact fin_mul hsfin hy))
  obtain ⟨y', hy'⟩ := hinv2 y
  obtain ⟨z', hz'⟩ := hinv2 z
  have hbyz : b = y' * z' := by
    apply mul_right_cancel₀ hs0
    rw [hbt, hbtyz, ← mul_assoc, hy', mul_assoc, hz', mul_assoc]
  have hz'u : ¬ IsUnit z' := by
    rintro ⟨U, hU⟩
    obtain ⟨w1, hw1⟩ := hinv1 ↑U⁻¹
    apply hzu
    refine isUnit_of_mul_eq_one (a := w1) (mul_left_cancel₀ hs0 ?_)
    rw [mul_one, ← mul_assoc, ← hw1, mul_assoc, hz', ← hU, ← mul_assoc, Units.inv_mul, one_mul]
  have hy'fin : ¬ Fin y' := fun h =>
    hyfin (fin_of_mul_left hs0 (by rw [hy']; exact fin_mul h hsfin))
  have hy'0 : y' ≠ 0 := by rintro rfl; rw [zero_mul] at hbyz; exact hb0 hbyz
  refine hKmax (rs y') ⟨y', hy'0, rfl, hy'fin⟩ (lt_of_le_not_ge ?_ ?_)
  · rw [Ideal.span_singleton_le_iff_mem, mem_rs]; exact ⟨z', hbyz⟩
  · intro hle
    rw [Ideal.span_singleton_le_iff_mem, mem_rs] at hle
    obtain ⟨u, hu⟩ := hle
    apply hz'u
    refine isUnit_of_mul_eq_one (a := u) (mul_left_cancel₀ hb0 ?_)
    rw [mul_one, ← mul_assoc, ← hu, ← hbyz]

/-- **Beauregard 1988, Thms 7 + Cor. 6**: a left Ore principal right ideal domain in which every
atom is left bounded is a principal left ideal domain. -/
theorem isPrincipalIdealRing_of_bounded
    (hbound : ∀ p : R, p ≠ 0 → (rs p).IsMaximal → ∃ t, t ≠ 0 ∧ ∀ r, t * r ∈ Ideal.span {p}) :
    IsPrincipalIdealRing R := by
  refine ⟨fun L => ?_⟩
  by_cases hL : L = ⊥
  · subst hL; exact ⟨0, by simp⟩
  obtain ⟨a, haL, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  exact isPrincipal_of_fin hore ha (fin_of_bounded hore hbound ha) haL

end Main

/-! ### Right bounded atoms are left bounded -/

section RightBound

variable [IsPrincipalIdealRing Rᵐᵒᵖ]
  (hore : ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c)
include hore

/-- If `p R` is a maximal right ideal and `u` lies in its right core (`R u ⊆ p R`), then
`u R ⊆ R p`.  This is the Dedekind-finiteness of the right Noetherian ring `R / U`, `U` the
right core, done elementwise with the chain of right ideals `{q | xⁿ q ∈ U}`. -/
theorem mul_mem_of_right_core {p : R} (hp0 : p ≠ 0) (hp : (rs p).IsMaximal) {u : R}
    (hu : ∀ x, op (x * u) ∈ rs p) (r : R) : u * r ∈ Ideal.span {p} := by
  let U : Set R := {w | ∀ x, op (x * w) ∈ rs p}
  have hUl : ∀ y w, w ∈ U → y * w ∈ U := fun y w hw x => by rw [← mul_assoc]; exact hw _
  have hUr : ∀ w y, w ∈ U → w * y ∈ U := fun w y hw x => by
    rw [← mul_assoc, op_mul]; exact Ideal.mul_mem_left _ _ (hw x)
  have hUadd : ∀ w w', w ∈ U → w' ∈ U → w + w' ∈ U := fun w w' hw hw' x => by
    rw [mul_add, op_add]; exact Ideal.add_mem _ (hw x) (hw' x)
  have hUneg : ∀ w, w ∈ U → -w ∈ U := fun w hw x => by
    rw [mul_neg, op_neg]; exact (rs p).neg_mem (hw x)
  have hUsub : ∀ w w', w ∈ U → w' ∈ U → w - w' ∈ U := fun w w' hw hw' => by
    rw [sub_eq_add_neg]; exact hUadd _ _ hw (hUneg _ hw')
  have hU0 : (0 : R) ∈ U := fun x => by simp
  by_contra hnot
  have hw0 : u * r ∈ U := hUr _ _ hu
  have hmax := isMaximal_span hore hp0 hp
  have htop : Ideal.span {p} ⊔ Ideal.span {u * r} = ⊤ := by
    by_contra hne
    exact hnot (hmax.eq_of_le hne le_sup_left ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨y1, hy1, y2, hy2, h12⟩ := Submodule.mem_sup.mp (show (1 : R) ∈ _ by rw [htop]; trivial)
  obtain ⟨x, rfl⟩ := mem_ls.mp hy1
  obtain ⟨β, rfl⟩ := mem_ls.mp hy2
  have he0 : 1 - x * p ∈ U := by
    rw [show 1 - x * p = β * (u * r) by rw [← h12]; abel]; exact hUl _ _ hw0
  -- the chain `A n = {q | xⁿ q ∈ U}`
  let A : ℕ →o Ideal Rᵐᵒᵖ :=
    { toFun := fun n =>
        { carrier := {q | x ^ n * q.unop ∈ U}
          add_mem' := fun {a b} ha hb => by
            change x ^ n * (a + b).unop ∈ U
            rw [unop_add, mul_add]; exact hUadd _ _ ha hb
          zero_mem' := by change x ^ n * (0 : Rᵐᵒᵖ).unop ∈ U; simpa using hU0
          smul_mem' := fun c q hq => by
            change x ^ n * (c * q).unop ∈ U
            rw [unop_mul, ← mul_assoc]; exact hUr _ _ hq }
      monotone' := fun n m hnm => by
        induction hnm with
        | refl => exact le_rfl
        | step _ ih =>
          refine ih.trans fun q hq => ?_
          change x ^ _ * q.unop ∈ U
          rw [pow_succ', mul_assoc]; exact hUl _ _ hq }
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition A
  have hpow : ∀ k : ℕ, x ^ k * p ^ k - 1 ∈ U := by
    intro k
    induction k with
    | zero => simpa using hU0
    | succ k ih =>
      have : x ^ (k + 1) * p ^ (k + 1) - 1 =
          -(x ^ k * (1 - x * p) * p ^ k) + (x ^ k * p ^ k - 1) := by
        rw [pow_succ, pow_succ']; noncomm_ring
      rw [this]
      exact hUadd _ _ (hUneg _ (hUr _ _ (hUl _ _ he0))) ih
  set e := 1 - p * x with he
  have hxe : x * e ∈ U := by
    rw [show x * e = (1 - x * p) * x by rw [he]; noncomm_ring]; exact hUr _ _ he0
  have hA : op (p ^ N * e) ∈ A (N + 1) := by
    change x ^ (N + 1) * (p ^ N * e) ∈ U
    rw [show x ^ (N + 1) * (p ^ N * e) = x * e + x * ((x ^ N * p ^ N - 1) * e) by
      rw [pow_succ']; noncomm_ring]
    exact hUadd _ _ hxe (hUl _ _ (hUr _ _ (hpow N)))
  rw [← hN (N + 1) (Nat.le_succ N)] at hA
  have heU : e ∈ U := by
    have hA' : x ^ N * (p ^ N * e) ∈ U := hA
    rw [show e = x ^ N * (p ^ N * e) - (x ^ N * p ^ N - 1) * e by noncomm_ring]
    exact hUsub _ _ hA' (hUr _ _ (hpow N))
  obtain ⟨q, hq⟩ := mem_rs.mp (by simpa using heU 1)
  apply not_isUnit_of_isMaximal hp
  refine isUnit_of_mul_eq_one' (b := x + q) ?_
  rw [mul_add, ← hq, he]; abel

end RightBound

/-! ### DaRT-shaped corollaries -/

section DaRT

/-- The left Ore condition, elementwise, from `P_69.left`. -/
theorem leftOre_of_P_69 (h : P_69.left R) :
    ∀ x c : R, c ≠ 0 → ∃ s t : R, s ≠ 0 ∧ s * x = t * c := by
  obtain ⟨-, ⟨i⟩⟩ := h
  intro x c hc
  let c' : nonZeroDivisors R := ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩
  exact ⟨OreLocalization.oreDenom x c', OreLocalization.oreNum x c',
    nonZeroDivisors.coe_ne_zero _, OreLocalization.ore_eq x c'⟩

/-- **Beauregard 1988, Thm 8**: a left Ore principal right ideal domain that is not left
primitive is a principal left ideal domain. -/
theorem isPrincipalIdealRing_of_not_P_74_left [IsPrincipalIdealRing Rᵐᵒᵖ] (h69 : P_69.left R)
    (h74 : ¬ P_74.{u}.left R) : IsPrincipalIdealRing R := by
  have hore := leftOre_of_P_69 h69
  refine isPrincipalIdealRing_of_bounded hore fun p hp0 hp => ?_
  by_contra hno
  push Not at hno
  exact h74 (PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot (isMaximal_span hore hp0 hp)
    fun r hr => hno r hr)

/-- **Beauregard 1988, Thm 14**: a left Ore principal right ideal domain that is not right
primitive is a principal left ideal domain. -/
theorem isPrincipalIdealRing_of_not_P_74_right [IsPrincipalIdealRing Rᵐᵒᵖ] (h69 : P_69.left R)
    (h74 : ¬ P_74.{u}.right R) : IsPrincipalIdealRing R := by
  have hore := leftOre_of_P_69 h69
  refine isPrincipalIdealRing_of_bounded hore fun p hp0 hp => ?_
  by_contra hno
  push Not at hno
  apply h74
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot (R := Rᵐᵒᵖ) hp fun r hr => ?_
  by_contra hr'
  push Not at hr'
  have hu : ∀ x : R, op (x * r.unop) ∈ rs p := fun x => by
    simpa [op_mul] using hr' (op x)
  have hu0 : r.unop ≠ 0 := by simpa using hr
  obtain ⟨x, hx⟩ := hno r.unop hu0
  exact hx (mul_mem_of_right_core hore hp0 hp hu x)

end DaRT

end LeftOrePRI
end DartLean
