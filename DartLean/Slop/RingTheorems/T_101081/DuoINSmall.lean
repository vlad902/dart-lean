module

public import DartLean.Slop.Duo.DuoINAnn
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

/-! # Right Noetherian, left duo, right uniform, left IN ⟹ right IN

Let `R` be left duo, right Noetherian and right uniform.  Then `N = Z(R_R)` is nilpotent and
`C = R ∖ N` consists of regular elements (`DuoIN.zd`, `DuoIN.regR_of_dichotomy`), `C` is left Ore
(left duo) and right Ore (Small's theorem, `PIROre.P_94_left_of_regMod` on `Rᵐᵒᵖ`).  The data are
bundled in `DuoIN.QL`, a version of `DuoIN.QS` with right Ore in place of right IN.

The classical quotient ring `Q = C⁻¹R` (Mathlib's `OreLocalization`) has left and right fractions,
is local with nilpotent radical, left duo, right Noetherian (contraction of right ideals), hence
right Artinian; it is right uniform, and left IN when `R` is.  The base chain (`T_158`,
`T_100129`, `T_7`, `T_100155`) then makes `Q` QF (`DuoIN.QL.P_19`), and right IN of `Q` together
with the right duality `r(l(Y)) = Y` of `Q` pulls back to right IN of `R` through left IN of `R`
(`DuoIN.QL.P_106_right_of_left`).

* `DuoIN.P_106_right_of_P_64_right` — the rule.
-/

universe u

namespace DartLean

namespace DuoIN

open MulOpposite OreLocalization

variable {R : Type u} [Ring R]

variable (R) in
/-- The data for `P_106_right_of_P_64_right`: left duo, an ideal `N` closed under right
multiplication, `1 ∉ N`, products of `m` elements of `N` vanish, `R ∖ N` regular on both sides and right Ore. -/
structure QL where
  h84 : P_84.left R
  N : Ideal R
  mul_mem_right : ∀ a ∈ N, ∀ r : R, a * r ∈ N
  one_notMem : (1 : R) ∉ N
  m : ℕ
  nil : ∀ l : List R, (∀ a ∈ l, a ∈ N) → l.length = m → l.prod = 0
  regL : ∀ x ∉ N, ∀ y : R, x * y = 0 → y = 0
  regR : ∀ x ∉ N, ∀ y : R, y * x = 0 → y = 0
  rOre : ∀ a c : R, c ∉ N → ∃ x y : R, x ∉ N ∧ a * x = c * y

namespace QL

theorem pow_m_eq_zero (σ : QL R) {a : R} (ha : a ∈ σ.N) : a ^ σ.m = 0 := by
  have := σ.nil (List.replicate σ.m a) (fun b hb => (List.eq_of_mem_replicate hb) ▸ ha) (by simp)
  simpa [List.prod_replicate] using this

theorem one_ne_zero' (σ : QL R) : (1 : R) ≠ 0 := fun h => σ.one_notMem (h ▸ σ.N.zero_mem)

theorem notMem_mul (σ : QL R) {x y : R} (hx : x ∉ σ.N) (hy : y ∉ σ.N) : x * y ∉ σ.N := fun hxy =>
  σ.one_ne_zero' (eq_zero_of_pow_eq_zero_of_reg
    (fun z hz => σ.regL y hy z (σ.regL x hx _ (by rw [← mul_assoc]; exact hz)))
    (σ.pow_m_eq_zero hxy))

/-- The multiplicative set `C = R ∖ N`. -/
def C (σ : QL R) : Submonoid R where
  carrier := {x | x ∉ σ.N}
  one_mem' := σ.one_notMem
  mul_mem' hx hy := σ.notMem_mul hx hy

noncomputable instance oreSet (σ : QL R) : OreSet σ.C where
  ore_right_cancel r₁ r₂ s h := ⟨1, by
    simp only [OneMemClass.coe_one, one_mul]
    rw [← sub_eq_zero, ← sub_mul] at h
    exact sub_eq_zero.mp (σ.regR s s.property _ h)⟩
  oreNum r s := (duoL σ.h84 s r).choose
  oreDenom _ s := s
  ore_eq r s := (duoL σ.h84 s r).choose_spec

/-- The classical quotient ring `Q = C⁻¹ R`. -/
abbrev Q (σ : QL R) := OreLocalization σ.C R

noncomputable abbrev ι (σ : QL R) : R →+* σ.Q := numeratorRingHom

noncomputable abbrev inv (σ : QL R) (s : σ.C) : σ.Q := (1 : R) /ₒ s

theorem ι_injective (σ : QL R) : Function.Injective σ.ι :=
  numeratorHom_inj fun s hs y hy => σ.regL s hs y hy

theorem ι_apply (σ : QL R) (r : R) : σ.ι r = r /ₒ (1 : σ.C) := rfl

theorem inv_mul (σ : QL R) (s : σ.C) : σ.inv s * σ.ι s = 1 := by
  rw [ι_apply, OreLocalization.one_div_mul, one_mul, OreLocalization.div_eq_one]

theorem mul_inv (σ : QL R) (s : σ.C) : σ.ι s * σ.inv s = 1 := by
  have := OreLocalization.mul_inv (R := R) (S := σ.C) s 1
  simpa [ι_apply] using this

theorem exists_repr (σ : QL R) (q : σ.Q) : ∃ (s : σ.C) (a : R), q = σ.inv s * σ.ι a := by
  induction q using OreLocalization.ind with
  | c r s => exact ⟨s, r, by rw [ι_apply, OreLocalization.one_div_mul, one_mul]⟩

theorem isUnit_ι (σ : QL R) (s : σ.C) : IsUnit (σ.ι s) := ⟨⟨_, _, σ.mul_inv s, σ.inv_mul s⟩, rfl⟩

theorem inv_mul_eq_iff (σ : QL R) {s : σ.C} {x y : σ.Q} : σ.inv s * x = y ↔ x = σ.ι s * y := by
  constructor
  · rintro rfl; rw [← mul_assoc, σ.mul_inv, one_mul]
  · rintro rfl; rw [← mul_assoc, σ.inv_mul, one_mul]

theorem inv_eq (σ : QL R) (s : σ.C) (u : σ.C) : σ.inv s = σ.inv (u * s) * σ.ι u := by
  rw [eq_comm, σ.inv_mul_eq_iff]
  rw [Submonoid.coe_mul, map_mul, mul_assoc, σ.mul_inv, mul_one]

theorem exists_common (σ : QL R) (s₁ s₂ : σ.C) : ∃ u v : σ.C, (u : R) * s₁ = v * s₂ := by
  obtain ⟨r, hr⟩ := duoL σ.h84 s₂ s₁
  refine ⟨s₂, ⟨r, fun hrN => (s₂ * s₁).property ?_⟩, ?_⟩
  · rw [Submonoid.coe_mul, hr]; exact σ.mul_mem_right _ hrN _
  · exact hr

theorem exists_common_repr (σ : QL R) (q₁ q₂ : σ.Q) :
    ∃ (s : σ.C) (a₁ a₂ : R), q₁ = σ.inv s * σ.ι a₁ ∧ q₂ = σ.inv s * σ.ι a₂ := by
  obtain ⟨s₁, a₁, rfl⟩ := σ.exists_repr q₁
  obtain ⟨s₂, a₂, rfl⟩ := σ.exists_repr q₂
  obtain ⟨u, v, huv⟩ := σ.exists_common s₁ s₂
  have hs : u * s₁ = v * s₂ := Subtype.ext huv
  refine ⟨u * s₁, u * a₁, v * a₂, ?_, ?_⟩
  · rw [σ.inv_eq s₁ u, mul_assoc, ← map_mul]
  · rw [σ.inv_eq s₂ v, hs, mul_assoc, ← map_mul]

/-- `a s = r a` with `r ∈ C`. -/
theorem exists_mul_eq (σ : QL R) (a : R) (s : σ.C) : ∃ r : σ.C, a * s = r * a := by
  by_cases ha : a = 0
  · exact ⟨1, by simp [ha]⟩
  obtain ⟨r, hr⟩ := duoL σ.h84 a s
  refine ⟨⟨r, fun hrN => ha ?_⟩, hr⟩
  have hpow : ∀ k : ℕ, a * (s : R) ^ k = r ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hr, ← mul_assoc, ← pow_succ]
  have h0 : a * (s : R) ^ σ.m = 0 := by rw [hpow, σ.pow_m_eq_zero hrN, zero_mul]
  exact σ.regR _ (pow_mem s.property σ.m) _ h0

theorem ι_mul_inv (σ : QL R) (a : R) (s : σ.C) :
    ∃ r : σ.C, σ.ι a * σ.inv s = σ.inv r * σ.ι a := by
  obtain ⟨r, hr⟩ := σ.exists_mul_eq a s
  refine ⟨r, ?_⟩
  rw [eq_comm, σ.inv_mul_eq_iff, ← mul_assoc, ← map_mul, ← hr, map_mul, mul_assoc, σ.mul_inv,
    mul_one]

theorem isUnit_inv (σ : QL R) (s : σ.C) : IsUnit (σ.inv s) :=
  ⟨⟨_, _, σ.inv_mul s, σ.mul_inv s⟩, rfl⟩

theorem inv_one (σ : QL R) : σ.inv 1 = 1 := by
  have := σ.inv_mul 1
  rwa [OneMemClass.coe_one, map_one, mul_one] at this

theorem inv_mul_inv (σ : QL R) (r s : σ.C) : σ.inv s * σ.inv r = σ.inv (r * s) := by
  rw [eq_comm, ← mul_one (σ.inv (r * s)), σ.inv_mul_eq_iff, Submonoid.coe_mul, map_mul, mul_assoc,
    ← mul_assoc (σ.ι s), σ.mul_inv, one_mul, σ.mul_inv]

theorem nontrivial (σ : QL R) : Nontrivial σ.Q :=
  ⟨⟨0, 1, fun h => σ.one_ne_zero' (σ.ι_injective (by rw [map_one, map_zero, h]))⟩⟩

theorem isUnit_iff (σ : QL R) (s : σ.C) (a : R) :
    IsUnit (σ.inv s * σ.ι a) ↔ a ∉ σ.N := by
  constructor
  · intro hu ha
    have h1 : IsUnit (σ.ι a) := by
      have : σ.ι a = σ.ι s * (σ.inv s * σ.ι a) := by rw [← mul_assoc, σ.mul_inv, one_mul]
      rw [this]
      exact (σ.isUnit_ι s).mul hu
    have h2 : IsUnit (σ.ι (a ^ σ.m)) := by rw [map_pow]; exact h1.pow _
    rw [σ.pow_m_eq_zero ha, map_zero, isUnit_zero_iff] at h2
    exact σ.one_ne_zero' (σ.ι_injective (by rw [map_one, map_zero, h2]))
  · intro ha
    exact (σ.isUnit_inv s).mul (σ.isUnit_ι ⟨a, ha⟩)

theorem not_isUnit_iff (σ : QL R) (q : σ.Q) :
    ¬ IsUnit q ↔ ∃ (s : σ.C) (n : R), n ∈ σ.N ∧ q = σ.inv s * σ.ι n := by
  constructor
  · intro hq
    obtain ⟨s, a, rfl⟩ := σ.exists_repr q
    exact ⟨s, a, not_not.mp fun ha => hq ((σ.isUnit_iff s a).mpr ha), rfl⟩
  · rintro ⟨s, n, hn, rfl⟩ hu
    exact (σ.isUnit_iff s n).mp hu hn

theorem isLocalRing (σ : QL R) : IsLocalRing σ.Q := by
  have := σ.nontrivial
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  obtain ⟨s, a₁, a₂, rfl, rfl⟩ := σ.exists_common_repr a b
  have h1 : a₁ ∈ σ.N := not_not.mp fun h => ha ((σ.isUnit_iff s a₁).mpr h)
  have h2 : a₂ ∈ σ.N := not_not.mp fun h => hb ((σ.isUnit_iff s a₂).mpr h)
  rw [← mul_add, ← map_add]
  exact fun hu => (σ.isUnit_iff s _).mp hu (σ.N.add_mem h1 h2)

theorem exists_prod (σ : QL R) (f : ℕ → σ.Q) (hf : ∀ i, ¬ IsUnit (f i)) (k : ℕ) :
    ∃ (s : σ.C) (l : List R), l.length = k ∧ (∀ a ∈ l, a ∈ σ.N) ∧
      (List.ofFn fun i : Fin k => f i).prod = σ.inv s * σ.ι l.prod := by
  induction k with
  | zero => exact ⟨1, [], rfl, by simp, by simp [σ.inv_one]⟩
  | succ k ih =>
    obtain ⟨s, l, hl, hlN, hp⟩ := ih
    obtain ⟨t, n, hn, hfk⟩ := (σ.not_isUnit_iff _).mp (hf k)
    obtain ⟨r, hr⟩ := σ.ι_mul_inv l.prod t
    refine ⟨r * s, l ++ [n], by simp [hl], fun a ha => ?_, ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact hlN a ha
      · rw [List.mem_singleton.mp ha]; exact hn
    · rw [prod_ofFn_succ, hp, hfk, mul_assoc, ← mul_assoc (σ.ι _), hr, List.prod_append,
        List.prod_singleton, map_mul, ← σ.inv_mul_inv, mul_assoc, mul_assoc]

theorem isSemiprimaryRing (σ : QL R) : IsSemiprimaryRing σ.Q := by
  have := σ.isLocalRing
  refine ⟨inferInstance, isNilpotent_of_prod_eq_zero (N := σ.m) fun l hl hlen => ?_⟩
  have hf : ∀ i, ¬ IsUnit ((fun i : ℕ => l.getD i 0) i) := fun i => by
    change ¬ IsUnit (l.getD i 0)
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp (hl _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
      exact not_isUnit_zero
  obtain ⟨s, l', hl', hlN, hp⟩ := σ.exists_prod _ hf σ.m
  have hofn : (List.ofFn fun i : Fin σ.m => l.getD i 0) = l := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]
  rw [hofn] at hp
  rw [hp, σ.nil l' hlN hl', map_zero, mul_zero]

/-- `Q` is left duo: `x q = q' x`. -/
theorem exists_mul_eq_mul (σ : QL R) (x q : σ.Q) : ∃ q' : σ.Q, x * q = q' * x := by
  obtain ⟨c, a, rfl⟩ := σ.exists_repr x
  obtain ⟨s, b, rfl⟩ := σ.exists_repr q
  obtain ⟨r, hr⟩ := σ.ι_mul_inv a s
  obtain ⟨b', hb'⟩ := duoL σ.h84 a b
  refine ⟨σ.inv c * σ.inv r * σ.ι b' * σ.ι c, ?_⟩
  calc σ.inv c * σ.ι a * (σ.inv s * σ.ι b) = σ.inv c * (σ.ι a * σ.inv s) * σ.ι b := by
        simp only [mul_assoc]
    _ = σ.inv c * σ.inv r * σ.ι b' * σ.ι a := by
        rw [hr]; simp only [mul_assoc]; rw [← map_mul, hb', map_mul]
    _ = σ.inv c * σ.inv r * σ.ι b' * σ.ι c * (σ.inv c * σ.ι a) := by
        rw [mul_assoc _ (σ.ι c), ← mul_assoc (σ.ι c), σ.mul_inv, one_mul]

/-! ### Right fractions -/

/-- Common right denominators in `C`: `c₁ u = c₂ v`. -/
theorem exists_common_right (σ : QL R) (c₁ c₂ : σ.C) : ∃ u v : σ.C, (c₁ : R) * u = c₂ * v := by
  obtain ⟨x, y, hx, hxy⟩ := σ.rOre c₁ c₂ c₂.property
  refine ⟨⟨x, hx⟩, ⟨y, fun hy => ?_⟩, hxy⟩
  have : (c₁ : R) * x ∈ σ.N := by rw [hxy]; exact σ.N.mul_mem_left _ hy
  exact σ.notMem_mul c₁.property hx this

/-- Right fractions: `q c = t`. -/
theorem exists_right_frac (σ : QL R) (q : σ.Q) : ∃ (c : σ.C) (t : R), q * σ.ι c = σ.ι t := by
  obtain ⟨s, a, rfl⟩ := σ.exists_repr q
  obtain ⟨x, y, hx, hxy⟩ := σ.rOre a s s.property
  refine ⟨⟨x, hx⟩, y, ?_⟩
  rw [mul_assoc, ← map_mul, hxy, map_mul, ← mul_assoc, σ.inv_mul, one_mul]

/-- The contraction of a right ideal of `Q` (a left ideal of `Qᵐᵒᵖ`). -/
def contr (σ : QL R) (Y : Ideal σ.Qᵐᵒᵖ) : Ideal Rᵐᵒᵖ where
  carrier := {z | op (σ.ι z.unop) ∈ Y}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, unop_add, map_add, op_add] at *
    exact Y.add_mem hx hy
  zero_mem' := by simp only [Set.mem_ofPred_eq, unop_zero, map_zero, op_zero]; exact Y.zero_mem
  smul_mem' := fun c z hz => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul, map_mul, op_mul] at *
    exact Y.smul_mem _ hz

theorem le_of_contr_le (σ : QL R) {Y Y' : Ideal σ.Qᵐᵒᵖ} (h : σ.contr Y ≤ σ.contr Y') : Y ≤ Y' := by
  intro y hy
  obtain ⟨c, t, hct⟩ := σ.exists_right_frac y.unop
  have ht : op t ∈ σ.contr Y := by
    change op (σ.ι t) ∈ Y
    rw [← hct, op_mul, op_unop]
    exact Y.smul_mem _ hy
  have ht' : op (σ.ι t) ∈ Y' := h ht
  have : y = op (σ.inv c) * op (σ.ι t) := by
    apply unop_injective
    rw [unop_mul, unop_op, unop_op, ← hct, mul_assoc, σ.mul_inv, mul_one]
  rw [this]
  exact Y'.smul_mem _ ht'

/-- `Q` is right Noetherian. -/
theorem isNoetherianRing_op (σ : QL R) (h64 : P_64.right R) : IsNoetherianRing σ.Qᵐᵒᵖ := by
  have : WellFoundedGT (Ideal Rᵐᵒᵖ) := isNoetherian_iff.mp (isNoetherianRing_iff.mp h64)
  have : WellFoundedGT (Ideal σ.Qᵐᵒᵖ) :=
    StrictMono.wellFoundedGT (f := σ.contr) fun Y Y' hlt =>
      lt_of_le_of_ne (fun z hz => hlt.le hz) fun heq => hlt.ne (le_antisymm hlt.le
        (σ.le_of_contr_le heq.symm.le))
  exact isNoetherianRing_iff.mpr (isNoetherian_iff.mpr this)

/-! ### `Q` is QF -/

/-- `Q` is right uniform. -/
theorem inf_ne_bot (σ : QL R) (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥)
    {Y Y' : Ideal σ.Qᵐᵒᵖ} (hY : Y ≠ ⊥) (hY' : Y' ≠ ⊥) : Y ⊓ Y' ≠ ⊥ := by
  have key : ∀ Y : Ideal σ.Qᵐᵒᵖ, Y ≠ ⊥ → ∃ t : R, t ≠ 0 ∧ op (σ.ι t) ∈ Y := by
    intro Y hY
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
    obtain ⟨c, t, hct⟩ := σ.exists_right_frac y.unop
    refine ⟨t, fun ht => hy0 ?_, ?_⟩
    · rw [ht, map_zero] at hct
      exact unop_injective ((σ.isUnit_ι c).mul_left_eq_zero.mp hct)
    · rw [← hct, op_mul, op_unop]
      exact Y.smul_mem _ hy
  obtain ⟨t, ht0, htY⟩ := key Y hY
  obtain ⟨t', ht0', htY'⟩ := key Y' hY'
  obtain ⟨r, s, hrs, hne⟩ := exists_mul_eq_mul_of_uniform hU ht0 ht0'
  intro hbot
  have hmem : op (σ.ι (t * r)) ∈ Y ⊓ Y' := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [map_mul, op_mul]; exact Y.smul_mem _ htY
    · rw [hrs, map_mul, op_mul]; exact Y'.smul_mem _ htY'
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrArg unop hmem
  rw [unop_op, unop_zero] at h0
  exact hne (σ.ι_injective (by rw [h0, map_zero]))

/-- Left IN passes from `R` to `Q`. -/
theorem P_106_left (σ : QL R) (h106 : P_106.left R) : P_106.left σ.Q := by
  intro A B a
  constructor
  · intro ha
    obtain ⟨c, β, hcβ⟩ := σ.exists_right_frac a
    obtain ⟨b, d, hb, hd, hbd⟩ := (h106 (A.comap σ.ι) (B.comap σ.ι) β).mp fun r hr => by
      obtain ⟨hrA, hrB⟩ := Submodule.mem_inf.mp hr
      apply σ.ι_injective
      rw [map_mul, ← hcβ, ← mul_assoc, ha _ (Submodule.mem_inf.mpr ⟨hrA, hrB⟩), zero_mul,
        map_zero]
    have kill : ∀ (A : Ideal σ.Q) (b : R), (∀ x ∈ A.comap σ.ι, x * b = 0) →
        ∀ x ∈ A, x * (σ.ι b * σ.inv c) = 0 := by
      intro A b hb x hx
      obtain ⟨s, α, rfl⟩ := σ.exists_repr x
      have hα : α ∈ A.comap σ.ι := by
        change σ.ι α ∈ A
        have : σ.ι α = σ.ι s * (σ.inv s * σ.ι α) := by rw [← mul_assoc, σ.mul_inv, one_mul]
        rw [this]
        exact A.mul_mem_left _ hx
      rw [mul_assoc, ← mul_assoc (σ.ι α), ← map_mul, hb α hα, map_zero, zero_mul, mul_zero]
    refine ⟨σ.ι b * σ.inv c, σ.ι d * σ.inv c, kill A b hb, kill B d hd, ?_⟩
    rw [← add_mul, ← map_add, ← hbd, ← hcβ, mul_assoc, σ.mul_inv, mul_one]
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x (Submodule.mem_inf.mp hx).1, hc x (Submodule.mem_inf.mp hx).2, add_zero]

/-- **`Q` is QF**: local, right Artinian, left IN and right uniform (`T_158`, `T_100129`, `T_7`,
`T_100155`). -/
theorem P_19 (σ : QL R) (h106 : P_106.left R) (h64 : P_64.right R)
    (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥) : P_19 σ.Q := by
  have := σ.isLocalRing
  have := σ.isSemiprimaryRing
  have : IsSemiprimaryRing σ.Qᵐᵒᵖ :=
    (SymmetricRingProperty.symmetric_iff' σ.Q P_20).mp σ.isSemiprimaryRing
  have : IsArtinianRing σ.Qᵐᵒᵖ := P19.isArtinianRing_of_isSemiprimaryRing (σ.isNoetherianRing_op h64)
  have h106Q := σ.P_106_left h106
  have h109 : P_109.left σ.Q := T_158 h106Q
  have h83 : P_83.left σ.Q :=
    (RingProperty.left_iff_right_op (P := P_83) σ.Q).mpr (P_83_right_of_isArtinianRing (R := σ.Qᵐᵒᵖ))
  have h92 : P_92.left σ.Q := (T_100129_left.mpr ⟨h109, P_39_of_isLocalRing, h83⟩).2
  have h89 : P_89.left σ.Q := T_7 (‹IsArtinianRing σ.Qᵐᵒᵖ› : P_63.right σ.Q)
  have h110 : P_110.right σ.Q := fun I hI =>
    ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun K _ hK => σ.inf_ne_bot hU hI hK⟩
  exact T_100155 ⟨h92, h110, h89⟩

/-! ### Pulling right IN back to `R` -/

/-- The right ideal `T Q` of `Q` generated by a right ideal `T` of `R`. -/
def ext (σ : QL R) (T : Ideal Rᵐᵒᵖ) : Ideal σ.Qᵐᵒᵖ where
  carrier := {z | ∃ (c : σ.C) (t : R), op t ∈ T ∧ z.unop * σ.ι c = σ.ι t}
  add_mem' := by
    rintro z₁ z₂ ⟨c₁, t₁, ht₁, h₁⟩ ⟨c₂, t₂, ht₂, h₂⟩
    obtain ⟨u, v, huv⟩ := σ.exists_common_right c₁ c₂
    have h1 : op (t₁ * (u : R)) ∈ T := by rw [op_mul]; exact T.smul_mem _ ht₁
    have h2 : op (t₂ * (v : R)) ∈ T := by rw [op_mul]; exact T.smul_mem _ ht₂
    have hcv : σ.ι (c₁ : R) * σ.ι (u : R) = σ.ι (c₂ : R) * σ.ι (v : R) := by
      rw [← map_mul, ← map_mul, huv]
    refine ⟨c₁ * u, t₁ * u + t₂ * v, by rw [op_add]; exact T.add_mem h1 h2, ?_⟩
    rw [unop_add, add_mul, Submonoid.coe_mul, map_mul, ← mul_assoc, hcv, ← mul_assoc, h₁, h₂,
      ← map_mul, ← map_mul, ← map_add]
  zero_mem' := ⟨1, 0, by simp, by simp⟩
  smul_mem' := by
    rintro q z ⟨c, t, ht, hct⟩
    obtain ⟨d, t', hdt⟩ := σ.exists_right_frac (σ.inv c * q.unop)
    refine ⟨d, t * t', ?_, ?_⟩
    · rw [op_mul]; exact T.smul_mem _ ht
    · have hz : z.unop = σ.ι t * σ.inv c := by
        rw [← hct, mul_assoc, σ.mul_inv, mul_one]
      rw [smul_eq_mul, unop_mul, hz, mul_assoc, mul_assoc, ← mul_assoc (σ.inv c), hdt, map_mul]

theorem op_ι_mem_ext (σ : QL R) {T : Ideal Rᵐᵒᵖ} {t : R} (ht : op t ∈ T) :
    op (σ.ι t) ∈ σ.ext T := ⟨1, t, ht, by simp⟩

/-- Core of `P_106_right_of_P_64_right`: with a QF classical quotient ring, left IN of `R` gives
right IN. -/
theorem P_106_right_of_left (σ : QL R) (h106 : P_106.left R) (h64 : P_64.right R)
    (hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥) : P_106.right R := by
  have hQ := σ.P_19 h106 h64 hU
  have := σ.isLocalRing
  have : IsSemiprimaryRing σ.Qᵐᵒᵖ :=
    (SymmetricRingProperty.symmetric_iff' σ.Q P_20).mp σ.isSemiprimaryRing
  have hQop : DartLean.P_19 σ.Qᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' σ.Q DartLean.P_19).mp hQ
  have hINr : P_106.left σ.Qᵐᵒᵖ := P_106_left_of_injective hQop.2
  have hdual : P_91.left σ.Qᵐᵒᵖ := SemiprimaryINDual.P_91_left hINr
  intro T T' a
  constructor
  · intro ha
    set x := a.unop with hx
    -- `x` kills `TQ ∩ T'Q`
    obtain ⟨ξ', η', hξ', hη', hsum⟩ := (hINr (σ.ext T) (σ.ext T') (op (σ.ι x))).mp fun z hz => by
      obtain ⟨⟨c₁, t₁, ht₁, h₁⟩, ⟨c₂, t₂, ht₂, h₂⟩⟩ := Submodule.mem_inf.mp hz
      obtain ⟨u, v, huv⟩ := σ.exists_common_right c₁ c₂
      have htt : t₁ * u = t₂ * v := by
        apply σ.ι_injective
        rw [map_mul, map_mul, ← h₁, ← h₂, mul_assoc, mul_assoc, ← map_mul, ← map_mul, huv]
      have hmem : op (t₁ * u) ∈ T ⊓ T' := by
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
        · rw [op_mul]; exact T.smul_mem _ ht₁
        · rw [htt, op_mul]; exact T'.smul_mem _ ht₂
      have h0 : x * (t₁ * u) = 0 := by simpa [hx] using congrArg unop (ha _ hmem)
      have h3 : σ.ι x * z.unop * σ.ι ((c₁ * u : σ.C) : R) = 0 :=
        calc σ.ι x * z.unop * σ.ι ((c₁ * u : σ.C) : R)
            = σ.ι x * (z.unop * σ.ι (c₁ : R)) * σ.ι (u : R) := by
              rw [Submonoid.coe_mul, map_mul]; simp only [mul_assoc]
          _ = σ.ι (x * (t₁ * u)) := by rw [h₁]; simp only [map_mul, mul_assoc]
          _ = 0 := by rw [h0, map_zero]
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero]
      exact (σ.isUnit_ι (c₁ * u)).mul_left_eq_zero.mp h3
    -- the left ideals `X = l_Q(TQ)` (two-sided) and their contractions
    let Xop : Ideal σ.Qᵐᵒᵖ → Ideal σ.Qᵐᵒᵖ := fun Y =>
      { carrier := {w | ∀ z ∈ Y, w.unop * z.unop = 0}
        add_mem' := fun {w₁ w₂} h₁ h₂ z hz => by rw [unop_add, add_mul, h₁ z hz, h₂ z hz, add_zero]
        zero_mem' := fun z _ => by rw [unop_zero, zero_mul]
        smul_mem' := fun r w hw z hz => by
          obtain ⟨q', hq'⟩ := σ.exists_mul_eq_mul w.unop r.unop
          rw [smul_eq_mul, unop_mul, hq', mul_assoc, hw z hz, mul_zero] }
    let L : Ideal σ.Qᵐᵒᵖ → Ideal R := fun Y =>
      { carrier := {r | ∀ w ∈ Xop Y, σ.ι r * w.unop = 0}
        add_mem' := fun {r₁ r₂} h₁ h₂ w hw => by rw [map_add, add_mul, h₁ w hw, h₂ w hw, add_zero]
        zero_mem' := fun w _ => by rw [map_zero, zero_mul]
        smul_mem' := fun c r hr w hw => by
          rw [smul_eq_mul, map_mul, mul_assoc, hr w hw, mul_zero] }
    have hξX : ξ' ∈ Xop (σ.ext T) := fun z hz => by simpa using congrArg unop (hξ' z hz)
    have hηX : η' ∈ Xop (σ.ext T') := fun z hz => by simpa using congrArg unop (hη' z hz)
    have hxsum : σ.ι x = ξ'.unop + η'.unop := by rw [← unop_add, ← hsum, unop_op]
    obtain ⟨b, c, hb, hc, hbc⟩ := (h106 (L (σ.ext T)) (L (σ.ext T')) x).mp fun r hr => by
      obtain ⟨hr₁, hr₂⟩ := Submodule.mem_inf.mp hr
      apply σ.ι_injective
      rw [map_mul, hxsum, mul_add, hr₁ _ hξX, hr₂ _ hηX, add_zero, map_zero]
    -- `b ∈ X`, by the right duality `r(l(X)) = X` of `Q`
    have land : ∀ (T : Ideal Rᵐᵒᵖ) (b : R), (∀ r ∈ L (σ.ext T), r * b = 0) →
        ∀ t ∈ T, b * t.unop = 0 := by
      intro T b hb t ht
      have hbX : op (σ.ι b) ∈ Xop (σ.ext T) := by
        rw [← SetLike.mem_coe, ← hdual (Xop (σ.ext T))]
        intro y hy
        obtain ⟨s, τ, hsτ⟩ := σ.exists_repr y.unop
        have hτ : τ ∈ L (σ.ext T) := fun w hw => by
          have h1 : σ.ι τ = σ.ι s * y.unop := by
            rw [hsτ, ← mul_assoc, σ.mul_inv, one_mul]
          have h2 : y.unop * w.unop = 0 := by simpa using congrArg unop (hy w hw)
          rw [h1, mul_assoc, h2, mul_zero]
        apply unop_injective
        rw [unop_mul, unop_op, unop_zero, hsτ, mul_assoc, ← map_mul, hb τ hτ, map_zero, mul_zero]
      have := hbX _ (σ.op_ι_mem_ext (show op t.unop ∈ T by simpa using ht))
      rw [unop_op, unop_op, ← map_mul] at this
      exact σ.ι_injective (by rw [this, map_zero])
    refine ⟨op b, op c, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · exact unop_injective (by simpa using land T b hb t ht)
    · exact unop_injective (by simpa using land T' c hc t ht)
    · apply unop_injective
      rw [unop_add, unop_op, unop_op]
      exact hbc
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x (Submodule.mem_inf.mp hx).1, hc x (Submodule.mem_inf.mp hx).2, add_zero]

end QL

/-! ### The rule -/

/-- Right Ore for `R ∖ N` from Small's theorem (`PIROre.P_94_left_of_regMod` on `Rᵐᵒᵖ`). -/
theorem rOre_of_small [Nontrivial R] (h64 : P_64.right R)
    {hU : ∀ T T' : Ideal Rᵐᵒᵖ, T ≠ ⊥ → T' ≠ ⊥ → T ⊓ T' ≠ ⊥} {m : ℕ} (hm : zdOp hU ^ m = ⊥)
    (hregR : ∀ x ∉ zd hU, ∀ y : R, y * x = 0 → y = 0) :
    ∀ a c : R, c ∉ zd hU → ∃ x y : R, x ∉ zd hU ∧ a * x = c * y := by
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have hreg : ∀ x : R, x ∉ zd hU → op x ∈ nonZeroDivisors Rᵐᵒᵖ := by
    intro x hx
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have h := congrArg unop hy
      rw [unop_mul, unop_op, unop_zero] at h
      exact unop_injective (hregR x hx _ h)
    · have h := congrArg unop hy
      rw [unop_mul, unop_op, unop_zero] at h
      exact unop_injective (zd_regL hx _ h)
  have h94 : P_94.left Rᵐᵒᵖ := PIROre.P_94_left_of_regMod (zdOp hU) hm
    (fun x hx => by
      by_contra hxN
      have h := hx 1
      rw [mul_one] at h
      obtain ⟨y, hy, hxy⟩ := h
      apply hy
      have h1 := zd_regL (hU := hU) hxN _ (show x.unop * (x.unop * y) = 0 by
        rw [← mul_assoc]; simpa using hxy)
      exact zd_regL (hU := hU) hxN _ h1)
    (fun c hc => by
      have hcN : c.unop ∉ zd hU := fun h => by
        have := hc.1 1 (by rw [mul_one]; exact h)
        obtain ⟨y, hy, hy0⟩ := this
        exact hy (by simpa using hy0)
      simpa using hreg _ hcN)
  obtain ⟨hO⟩ := h94
  intro a c hc
  let s : nonZeroDivisors Rᵐᵒᵖ := ⟨op c, hreg c hc⟩
  have he := hO.ore_eq (op a) s
  refine ⟨(hO.oreDenom (op a) s : Rᵐᵒᵖ).unop, (hO.oreNum (op a) s).unop, fun hN => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hN
    have hd := (mem_nonZeroDivisors_iff.mp (hO.oreDenom (op a) s).property).2 (op y)
      (unop_injective (by simpa using hxy))
    exact hy (op_injective (by simpa using hd))
  · have h := congrArg unop he
    simp only [unop_mul, unop_op] at h
    exact h

/-- A right Noetherian, left duo, right uniform, left IN ring is right IN. -/
theorem P_106_right_of_P_64_right (h84 : P_84.left R) (h106 : P_106.left R) (h64 : P_64.right R)
    (h105 : P_105.right R) : P_106.right R := by
  obtain ⟨hnt, hU⟩ := h105
  have : Nontrivial R := unop_injective.nontrivial
  have : IsNoetherianRing Rᵐᵒᵖ := h64
  have : WellFoundedGT (Ideal Rᵐᵒᵖ) := isNoetherian_iff.mp (isNoetherianRing_iff.mp h64)
  have h89 : P_89.right R := P_89_left_of_wellFoundedGT (R := Rᵐᵒᵖ) inferInstance
  obtain ⟨m, hm⟩ := zdOp_pow_eq_bot (hU := hU) h89
  have hnil := zd_nil_of_pow hm
  have hregR : ∀ x ∉ zd hU, ∀ y : R, y * x = 0 → y = 0 := fun x hx y hyx =>
    regR_of_dichotomy h84 hU (zd_dichotomy hnil) (zd_regL hx) y hyx
  let σ : QL R :=
    { h84 := h84
      N := zd hU
      mul_mem_right := fun a ha r => zd_mul_mem_right ha r
      one_notMem := fun ⟨y, hy, h1⟩ => hy (by simpa using h1)
      m := m
      nil := hnil
      regL := fun x hx => zd_regL hx
      regR := hregR
      rOre := rOre_of_small h64 hm hregR }
  exact σ.P_106_right_of_left h106 h64 hU

end DuoIN

end DartLean
