module

public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers
public import DartLean.Slop.Duo.DuoINQF
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # The classical quotient ring of a left duo right IN ring

Let `R` be left duo and right IN with a nilpotent ideal `N` such that every element of `R ∖ N` is
regular (`DuoIN.QS`).  Then `C = R ∖ N` is a left Ore set (left duo), and also right Ore
(`DuoIN.QS.exists_right_ore`, from right IN), so `Q = C⁻¹R` (Mathlib's
`OreLocalization`) has both left and right fractions.  `Q` is local with `J(Q) = QN` nilpotent,
left duo (`DuoIN.QS.exists_mul_eq`) and right IN, hence QF by `DuoIN.P_19_of_tnil`; so `Q` is
left IN and left dual.  The contraction argument then transfers right IN of `R` to
**left IN of `R`** (`DuoIN.QS.P_106_left`).
-/

universe u

namespace DartLean

namespace DuoIN

open MulOpposite OreLocalization

variable {R : Type u} [Ring R]

theorem eq_zero_of_pow_eq_zero_of_reg {x : R} (hx : ∀ y, x * y = 0 → y = 0) {k : ℕ}
    (hk : x ^ k = 0) : (1 : R) = 0 := by
  induction k with
  | zero => simpa using hk
  | succ k ih => exact ih (hx _ (by rw [← pow_succ', hk]))

variable (R) in
/-- The hypotheses of the classical quotient ring construction. -/
structure QS where
  h84 : P_84.left R
  h106 : P_106.right R
  N : Ideal R
  mul_mem_right : ∀ a ∈ N, ∀ r : R, a * r ∈ N
  one_notMem : (1 : R) ∉ N
  m : ℕ
  nil : ∀ l : List R, (∀ a ∈ l, a ∈ N) → l.length = m → l.prod = 0
  regL : ∀ x ∉ N, ∀ y : R, x * y = 0 → y = 0
  regR : ∀ x ∉ N, ∀ y : R, y * x = 0 → y = 0

namespace QS

theorem pow_m_eq_zero (σ : QS R) {a : R} (ha : a ∈ σ.N) : a ^ σ.m = 0 := by
  have := σ.nil (List.replicate σ.m a) (fun b hb => (List.eq_of_mem_replicate hb) ▸ ha) (by simp)
  simpa [List.prod_replicate] using this

theorem one_ne_zero' (σ : QS R) : (1 : R) ≠ 0 := fun h => σ.one_notMem (h ▸ σ.N.zero_mem)

theorem notMem_mul (σ : QS R) {x y : R} (hx : x ∉ σ.N) (hy : y ∉ σ.N) : x * y ∉ σ.N := fun hxy =>
  σ.one_ne_zero' (eq_zero_of_pow_eq_zero_of_reg
    (fun z hz => σ.regL y hy z (σ.regL x hx _ (by rw [← mul_assoc]; exact hz)))
    (σ.pow_m_eq_zero hxy))

/-- The multiplicative set `C = R ∖ N`. -/
def C (σ : QS R) : Submonoid R where
  carrier := {x | x ∉ σ.N}
  one_mem' := σ.one_notMem
  mul_mem' hx hy := σ.notMem_mul hx hy

theorem mem_C (σ : QS R) {x : R} : x ∈ σ.C ↔ x ∉ σ.N := Iff.rfl

/-- `C` is a left Ore set: `s r ∈ s R ⊆ R s`. -/
noncomputable instance oreSet (σ : QS R) : OreSet σ.C where
  ore_right_cancel r₁ r₂ s h := ⟨1, by
    simp only [OneMemClass.coe_one, one_mul]
    rw [← sub_eq_zero, ← sub_mul] at h
    exact sub_eq_zero.mp (σ.regR s s.property _ h)⟩
  oreNum r s := (duoL σ.h84 s r).choose
  oreDenom _ s := s
  ore_eq r s := (duoL σ.h84 s r).choose_spec

/-- The classical left quotient ring `Q = C⁻¹ R`. -/
abbrev Q (σ : QS R) := OreLocalization σ.C R

/-- `R → Q`. -/
noncomputable abbrev ι (σ : QS R) : R →+* σ.Q := numeratorRingHom

/-- `s⁻¹ ∈ Q`. -/
noncomputable abbrev inv (σ : QS R) (s : σ.C) : σ.Q := (1 : R) /ₒ s

theorem ι_injective (σ : QS R) : Function.Injective σ.ι :=
  numeratorHom_inj fun s hs y hy => σ.regL s hs y hy

theorem ι_apply (σ : QS R) (r : R) : σ.ι r = r /ₒ (1 : σ.C) := rfl

theorem inv_mul (σ : QS R) (s : σ.C) : σ.inv s * σ.ι s = 1 := by
  rw [ι_apply, OreLocalization.one_div_mul, one_mul, OreLocalization.div_eq_one]

theorem mul_inv (σ : QS R) (s : σ.C) : σ.ι s * σ.inv s = 1 := by
  have := OreLocalization.mul_inv (R := R) (S := σ.C) s 1
  simpa [ι_apply] using this

theorem oreDiv_eq (σ : QS R) (r : R) (s : σ.C) : r /ₒ s = σ.inv s * σ.ι r := by
  rw [ι_apply, OreLocalization.one_div_mul, one_mul]

theorem exists_repr (σ : QS R) (q : σ.Q) : ∃ (s : σ.C) (a : R), q = σ.inv s * σ.ι a := by
  induction q using OreLocalization.ind with
  | c r s => exact ⟨s, r, σ.oreDiv_eq r s⟩

theorem isUnit_ι (σ : QS R) (s : σ.C) : IsUnit (σ.ι s) := ⟨⟨_, _, σ.mul_inv s, σ.inv_mul s⟩, rfl⟩

theorem inv_mul_eq_iff (σ : QS R) {s : σ.C} {x y : σ.Q} : σ.inv s * x = y ↔ x = σ.ι s * y := by
  constructor
  · rintro rfl; rw [← mul_assoc, σ.mul_inv, one_mul]
  · rintro rfl; rw [← mul_assoc, σ.inv_mul, one_mul]

/-- `s₁⁻¹ = (u s₁)⁻¹ u`. -/
theorem inv_eq (σ : QS R) (s : σ.C) (u : σ.C) : σ.inv s = σ.inv (u * s) * σ.ι u := by
  rw [eq_comm, σ.inv_mul_eq_iff]
  rw [Submonoid.coe_mul, map_mul, mul_assoc, σ.mul_inv, mul_one]

/-- Left Ore in `C` itself: `u s₁ = v s₂` with `u, v ∈ C`. -/
theorem exists_common (σ : QS R) (s₁ s₂ : σ.C) : ∃ u v : σ.C, (u : R) * s₁ = v * s₂ := by
  obtain ⟨r, hr⟩ := duoL σ.h84 s₂ s₁
  refine ⟨s₂, ⟨r, fun hrN => (s₂ * s₁).property ?_⟩, ?_⟩
  · rw [Submonoid.coe_mul, hr]; exact σ.mul_mem_right _ hrN _
  · exact hr

/-- Common denominators. -/
theorem exists_common_repr (σ : QS R) (q₁ q₂ : σ.Q) :
    ∃ (s : σ.C) (a₁ a₂ : R), q₁ = σ.inv s * σ.ι a₁ ∧ q₂ = σ.inv s * σ.ι a₂ := by
  obtain ⟨s₁, a₁, rfl⟩ := σ.exists_repr q₁
  obtain ⟨s₂, a₂, rfl⟩ := σ.exists_repr q₂
  obtain ⟨u, v, huv⟩ := σ.exists_common s₁ s₂
  have hs : u * s₁ = v * s₂ := Subtype.ext huv
  refine ⟨u * s₁, u * a₁, v * a₂, ?_, ?_⟩
  · rw [σ.inv_eq s₁ u, mul_assoc, ← map_mul]
  · rw [σ.inv_eq s₂ v, hs, mul_assoc, ← map_mul]

/-- Left duo: `a s = r a` with `r ∈ C`. -/
theorem exists_mul_eq (σ : QS R) (a : R) (s : σ.C) : ∃ r : σ.C, a * s = r * a := by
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

theorem ι_mul_inv (σ : QS R) (a : R) (s : σ.C) : ∃ r : σ.C, σ.ι a * σ.inv s = σ.inv r * σ.ι a := by
  obtain ⟨r, hr⟩ := σ.exists_mul_eq a s
  refine ⟨r, ?_⟩
  rw [eq_comm, σ.inv_mul_eq_iff, ← mul_assoc, ← map_mul, ← hr, map_mul, mul_assoc, σ.mul_inv,
    mul_one]

theorem isUnit_inv (σ : QS R) (s : σ.C) : IsUnit (σ.inv s) :=
  ⟨⟨_, _, σ.inv_mul s, σ.mul_inv s⟩, rfl⟩

theorem inv_one (σ : QS R) : σ.inv 1 = 1 := by
  have := σ.inv_mul 1
  rwa [OneMemClass.coe_one, map_one, mul_one] at this

theorem inv_mul_inv (σ : QS R) (r s : σ.C) : σ.inv s * σ.inv r = σ.inv (r * s) := by
  rw [eq_comm, ← mul_one (σ.inv (r * s)), σ.inv_mul_eq_iff, Submonoid.coe_mul, map_mul, mul_assoc,
    ← mul_assoc (σ.ι s), σ.mul_inv, one_mul, σ.mul_inv]

theorem nontrivial (σ : QS R) : Nontrivial σ.Q :=
  ⟨⟨0, 1, fun h => σ.one_ne_zero' (σ.ι_injective (by rw [map_one, map_zero, h]))⟩⟩

theorem isUnit_iff (σ : QS R) (s : σ.C) (a : R) :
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

theorem not_isUnit_iff (σ : QS R) (q : σ.Q) :
    ¬ IsUnit q ↔ ∃ (s : σ.C) (n : R), n ∈ σ.N ∧ q = σ.inv s * σ.ι n := by
  constructor
  · intro hq
    obtain ⟨s, a, rfl⟩ := σ.exists_repr q
    exact ⟨s, a, not_not.mp fun ha => hq ((σ.isUnit_iff s a).mpr ha), rfl⟩
  · rintro ⟨s, n, hn, rfl⟩ hu
    exact (σ.isUnit_iff s n).mp hu hn

/-- `Q` is local, with nonunits `QN`. -/
theorem isLocalRing (σ : QS R) : IsLocalRing σ.Q := by
  have := σ.nontrivial
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  obtain ⟨s, a₁, a₂, rfl, rfl⟩ := σ.exists_common_repr a b
  have h1 : a₁ ∈ σ.N := not_not.mp fun h => ha ((σ.isUnit_iff s a₁).mpr h)
  have h2 : a₂ ∈ σ.N := not_not.mp fun h => hb ((σ.isUnit_iff s a₂).mpr h)
  rw [← mul_add, ← map_add]
  exact fun hu => (σ.isUnit_iff s _).mp hu (σ.N.add_mem h1 h2)

/-- A product of `k` nonunits of `Q` is `s⁻¹ n₁ ⋯ nₖ` with `nᵢ ∈ N`. -/
theorem exists_prod (σ : QS R) (f : ℕ → σ.Q) (hf : ∀ i, ¬ IsUnit (f i)) (k : ℕ) :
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

theorem m_pos (σ : QS R) : σ.m ≠ 0 := fun h =>
  σ.one_ne_zero' (by simpa using σ.nil [] (by simp) (by simp [h]))

theorem tnil (σ : QS R) : TNil σ.Q := by
  intro f hf
  obtain ⟨s, l, hl, hlN, hp⟩ := σ.exists_prod f hf σ.m
  refine ⟨σ.m - 1, ?_⟩
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr σ.m_pos), hp, σ.nil l hlN hl, map_zero,
    mul_zero]

/-- Products of `m` nonunits of `Q` vanish, so `J(Q)` is nilpotent and `Q` is semiprimary. -/
theorem isSemiprimaryRing (σ : QS R) : IsSemiprimaryRing σ.Q := by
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
theorem exists_mul_eq_mul (σ : QS R) (x q : σ.Q) : ∃ q' : σ.Q, x * q = q' * x := by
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

theorem P_84_left (σ : QS R) : P_84.left σ.Q := fun I => ⟨fun {a} b ha => by
  obtain ⟨q', hq'⟩ := σ.exists_mul_eq_mul a b
  rw [hq']
  exact I.mul_mem_left _ ha⟩

/-- `C` is a right Ore set, from right IN. -/
theorem exists_right_ore (σ : QS R) (a : R) (c : σ.C) :
    ∃ (x : σ.C) (y : R), a * x = c * y := by
  by_cases ha : a = 0
  · exact ⟨1, 0, by simp [ha]⟩
  by_contra hK
  push Not at hK
  have hKN : ∀ r r' : R, a * r = c * r' → r ∈ σ.N := fun r r' h =>
    not_not.mp fun hr => hK ⟨r, hr⟩ r' h
  let P : ℕ → Prop := fun k => ∃ l : List R, l.length = k ∧ (∀ z ∈ l, z ∈ σ.N) ∧ a * l.prod ≠ 0
  have hex : ∃ k, ¬ P k := ⟨σ.m, fun ⟨l, hl, hlN, h⟩ => h (by rw [σ.nil l hlN hl, mul_zero])⟩
  classical
  set k₀ := Nat.find hex
  have hk₀ : k₀ ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h] at this
    exact this ⟨[], rfl, by simp, by simpa using ha⟩
  obtain ⟨l, hl, hlN, hal⟩ : P (k₀ - 1) := not_not.mp (Nat.find_min hex (by omega))
  have hz : ∀ z ∈ σ.N, a * l.prod * z = 0 := fun z hz => by
    by_contra h
    refine Nat.find_spec hex ⟨l ++ [z], by simp [hl]; omega, fun w hw => ?_, ?_⟩
    · rcases List.mem_append.mp hw with hw | hw
      · exact hlN w hw
      · rw [List.mem_singleton.mp hw]; exact hz
    · rwa [List.prod_append, List.prod_singleton, ← mul_assoc]
  obtain ⟨y, hy⟩ := duoL σ.h84 a l.prod
  obtain ⟨b, d, hb, hd, hyd⟩ := rightIN σ.h106 (Ideal.span {op a}) (Ideal.span {op (c : R)}) y
    fun w hw => by
      obtain ⟨r, hr⟩ := mem_span_op.mp (Submodule.mem_inf.mp hw).1
      obtain ⟨r', hr'⟩ := mem_span_op.mp (Submodule.mem_inf.mp hw).2
      rw [hr, ← mul_assoc, ← hy]
      exact hz r (hKN r r' (hr.symm.trans hr'))
  have hba : b * a = 0 := by simpa using hb (op a) (Ideal.mem_span_singleton_self _)
  have hd0 : d = 0 := σ.regR c c.property d (by simpa using hd (op (c : R)) (Ideal.mem_span_singleton_self _))
  apply hal
  rw [hy, hyd, hd0, add_zero, hba]

/-- Right fractions: `q c = t` for some `c ∈ C`, `t ∈ R`. -/
theorem exists_right_frac (σ : QS R) (q : σ.Q) : ∃ (c : σ.C) (t : R), q * σ.ι c = σ.ι t := by
  obtain ⟨s, a, rfl⟩ := σ.exists_repr q
  obtain ⟨x, y, hxy⟩ := σ.exists_right_ore a s
  refine ⟨x, y, ?_⟩
  rw [mul_assoc, ← map_mul, hxy, map_mul, ← mul_assoc, σ.inv_mul, one_mul]

/-- `Q` is right IN. -/
theorem P_106_right (σ : QS R) : P_106.right σ.Q := by
  intro Y Y' a
  constructor
  · intro ha
    obtain ⟨d, b₀, hb₀⟩ := σ.exists_repr a.unop
    let T : Ideal σ.Q ᵐᵒᵖ → Ideal Rᵐᵒᵖ := fun Y =>
      { carrier := {z | op (σ.ι z.unop) ∈ Y}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, unop_add, map_add, op_add] at *
          exact Y.add_mem hx hy
        zero_mem' := by simp only [Set.mem_ofPred_eq, unop_zero, map_zero, op_zero]; exact Y.zero_mem
        smul_mem' := fun c z hz => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul, map_mul, op_mul] at *
          exact Y.smul_mem _ hz }
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := rightIN σ.h106 (T Y) (T Y') b₀ fun z hz => by
      obtain ⟨hzY, hzY'⟩ := Submodule.mem_inf.mp hz
      have := congrArg unop (ha _ (Submodule.mem_inf.mpr ⟨hzY, hzY'⟩))
      rw [unop_mul, unop_op, unop_zero, hb₀, mul_assoc, ← map_mul] at this
      have h0 : σ.ι (b₀ * z.unop) = 0 := by
        rw [(σ.inv_mul_eq_iff).mp this, mul_zero]
      exact σ.ι_injective (by rw [h0, map_zero])
    have kill : ∀ (Y : Ideal σ.Q ᵐᵒᵖ) (b : R), (∀ z ∈ T Y, b * z.unop = 0) →
        ∀ x ∈ Y, x * op (σ.inv d * σ.ι b) = 0 := by
      intro Y b hb x hx
      obtain ⟨c, t, hct⟩ := σ.exists_right_frac x.unop
      have htY : op t ∈ T Y := by
        change op (σ.ι t) ∈ Y
        rw [← hct, op_mul, op_unop]
        exact Y.smul_mem _ hx
      have h1 : σ.ι b * x.unop * σ.ι c = 0 := by
        rw [mul_assoc, hct, ← map_mul, show b * t = 0 by simpa using hb _ htY, map_zero]
      have h2 : σ.ι b * x.unop = 0 := (σ.isUnit_ι c).mul_left_eq_zero.mp h1
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero, mul_assoc, h2, mul_zero]
    refine ⟨op (σ.inv d * σ.ι b₁), op (σ.inv d * σ.ι b₂), kill Y b₁ hb₁, kill Y' b₂ hb₂, ?_⟩
    apply unop_injective
    rw [unop_add, unop_op, unop_op, hb₀, hb, map_add, mul_add]
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x (Submodule.mem_inf.mp hx).1, hc x (Submodule.mem_inf.mp hx).2, add_zero]

/-- **`Q` is QF** (via `P_19_of_tnil`). -/
theorem P_19 (σ : QS R) : P_19 σ.Q := by
  have := σ.isLocalRing
  exact P_19_of_tnil σ.P_84_left σ.P_106_right σ.tnil

/-- `Q A = {s⁻¹ x : x ∈ A}`, the left ideal of `Q` generated by a left ideal `A` of `R`. -/
def ext (σ : QS R) (A : Ideal R) : Ideal σ.Q where
  carrier := {z | ∃ (s : σ.C) (x : R), x ∈ A ∧ z = σ.inv s * σ.ι x}
  add_mem' := by
    rintro _ _ ⟨s, x, hx, rfl⟩ ⟨t, y, hy, rfl⟩
    obtain ⟨u, v, huv⟩ := σ.exists_common s t
    have hs : u * s = v * t := Subtype.ext huv
    refine ⟨u * s, u * x + v * y, A.add_mem (A.mul_mem_left _ hx) (A.mul_mem_left _ hy), ?_⟩
    rw [map_add, mul_add, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← σ.inv_eq s u, hs,
      ← σ.inv_eq t v]
  zero_mem' := ⟨1, 0, A.zero_mem, by simp⟩
  smul_mem' := by
    rintro q _ ⟨s, x, hx, rfl⟩
    obtain ⟨t, b, rfl⟩ := σ.exists_repr q
    obtain ⟨r, hr⟩ := σ.ι_mul_inv b s
    refine ⟨r * t, b * x, A.mul_mem_left _ hx, ?_⟩
    rw [smul_eq_mul, ← σ.inv_mul_inv, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (σ.ι b), hr]
    simp only [mul_assoc]

theorem ι_mem_ext (σ : QS R) {A : Ideal R} {x : R} (hx : x ∈ A) : σ.ι x ∈ σ.ext A :=
  ⟨1, x, hx, by rw [σ.inv_one, one_mul]⟩

/-- The right annihilator of a left ideal of `Q`; a left ideal because `Q` is left duo. -/
def rAnn (σ : QS R) (Z : Ideal σ.Q) : Ideal σ.Q where
  carrier := {y | ∀ z ∈ Z, z * y = 0}
  add_mem' := fun {a b} ha hb z hz => by rw [mul_add, ha z hz, hb z hz, add_zero]
  zero_mem' := fun z _ => mul_zero z
  smul_mem' := fun q y hy z hz => by
    have : Z.IsTwoSided := σ.P_84_left Z
    rw [smul_eq_mul, ← mul_assoc]
    exact hy _ (Z.mul_mem_right q hz)

/-- `R` is left IN.  For left ideals `A, B` and
`(A ∩ B) a = 0`: `a` kills `QA ∩ QB`, so left IN of the QF ring `Q` gives `a ∈ X + Y` with
`X = r_Q(QA)`, `Y = r_Q(QB)`; right IN of `R` for the contractions `T = r_R(X ∩ R)`,
`T' = r_R(Y ∩ R)` splits `a = b + c`, and left duality of `Q` puts `b ∈ X`, `c ∈ Y`. -/
theorem P_106_left (σ : QS R) : P_106.left R := by
  have hQ19 := σ.P_19
  have hIN : P_106.left σ.Q := P_106_left_of_injective hQ19.2
  have := σ.isSemiprimaryRing
  have hdual : P_91.left σ.Q := SemiprimaryINDual.P_91_left hIN
  intro A B a
  constructor
  · intro ha
    have h1 : ∀ z ∈ σ.ext A ⊓ σ.ext B, z * σ.ι a = 0 := by
      intro z hz
      obtain ⟨⟨s, x, hx, rfl⟩, ⟨t, y, hy, hzt⟩⟩ := Submodule.mem_inf.mp hz
      obtain ⟨u, v, huv⟩ := σ.exists_common s t
      have hs : u * s = v * t := Subtype.ext huv
      have hz1 : σ.inv s * σ.ι x = σ.inv (u * s) * σ.ι (u * x) := by
        rw [σ.inv_eq s u, map_mul, mul_assoc]
      have hz2 : σ.inv t * σ.ι y = σ.inv (v * t) * σ.ι (v * y) := by
        rw [σ.inv_eq t v, map_mul, mul_assoc]
      have hxy : u * x = v * y := by
        apply σ.ι_injective
        have e := hzt
        rw [hz1, hz2, ← hs, σ.inv_mul_eq_iff, ← mul_assoc, σ.mul_inv, one_mul] at e
        exact e
      have hmem : u * x ∈ A ⊓ B :=
        Submodule.mem_inf.mpr ⟨A.mul_mem_left _ hx, hxy ▸ B.mul_mem_left _ hy⟩
      rw [hz1, mul_assoc, ← map_mul, ha _ hmem, map_zero, mul_zero]
    obtain ⟨ξ, η, hξ, hη, hsum⟩ := (hIN (σ.ext A) (σ.ext B) (σ.ι a)).mp h1
    let T : Ideal σ.Q → Ideal Rᵐᵒᵖ := fun X =>
      { carrier := {z | ∀ β : R, σ.ι β ∈ X → β * z.unop = 0}
        add_mem' := fun {x y} hx hy β hβ => by
          rw [unop_add, mul_add, hx β hβ, hy β hβ, add_zero]
        zero_mem' := fun β _ => by rw [unop_zero, mul_zero]
        smul_mem' := fun c z hz β hβ => by
          rw [smul_eq_mul, unop_mul, ← mul_assoc, hz β hβ, zero_mul] }
    have kill : ∀ (W : Ideal σ.Q) (z : R), (∀ β : R, σ.ι β ∈ W → β * z = 0) →
        ∀ w ∈ W, w * σ.ι z = 0 := by
      intro W z hW w hw
      obtain ⟨s, β, rfl⟩ := σ.exists_repr w
      have hβ : σ.ι β ∈ W := by
        have : σ.ι β = σ.ι s * (σ.inv s * σ.ι β) := by rw [← mul_assoc, σ.mul_inv, one_mul]
        rw [this]
        exact W.mul_mem_left _ hw
      rw [mul_assoc, ← map_mul, hW β hβ, map_zero, mul_zero]
    obtain ⟨b, c, hb, hc, habc⟩ := rightIN σ.h106 (T (σ.rAnn (σ.ext A))) (T (σ.rAnn (σ.ext B))) a
      fun z hz => by
        obtain ⟨hzX, hzY⟩ := Submodule.mem_inf.mp hz
        have h2 : σ.ι a * σ.ι z.unop = 0 := by
          rw [hsum, add_mul, kill _ _ hzX ξ hξ, kill _ _ hzY η hη, add_zero]
        exact σ.ι_injective (by rw [map_mul, h2, map_zero])
    have land : ∀ (A : Ideal R) (b : R), (∀ x ∈ T (σ.rAnn (σ.ext A)), b * x.unop = 0) →
        ∀ x ∈ A, x * b = 0 := by
      intro A b hb x hx
      have hbX : σ.ι b ∈ σ.rAnn (σ.ext A) := by
        rw [← SetLike.mem_coe, ← hdual (σ.rAnn (σ.ext A))]
        intro y hy
        obtain ⟨c', t, hct⟩ := σ.exists_right_frac y
        have htT : op t ∈ T (σ.rAnn (σ.ext A)) := fun β hβ => by
          apply σ.ι_injective
          rw [unop_op, map_mul, ← hct, ← mul_assoc, hy _ hβ, zero_mul, map_zero]
        have h3 : σ.ι b * y * σ.ι c' = 0 := by
          rw [mul_assoc, hct, ← map_mul, show b * t = 0 by simpa using hb _ htT, map_zero]
        exact (σ.isUnit_ι c').mul_left_eq_zero.mp h3
      exact σ.ι_injective (by rw [map_mul, hbX _ (σ.ι_mem_ext hx), map_zero])
    exact ⟨b, c, land A b hb, land B c hc, habc⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x (Submodule.mem_inf.mp hx).1, hc x (Submodule.mem_inf.mp hx).2, add_zero]

end QS

end DuoIN

end DartLean
