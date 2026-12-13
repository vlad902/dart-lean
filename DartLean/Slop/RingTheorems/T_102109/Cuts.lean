module

public import DartLean.Slop.Completion.LinearCompactExtension
public import DartLean.Slop.Excellence.J2LinearlyCompactDomain
public import TauCeti.RingTheory.Coherent.Basic

@[expose] public section

/-! # Valuation cuts and real truncations

Cuts and real-valued truncations of the valuation centred on an almost maximal
local domain. A quotient by a strict cut is linearly compact with nilpotent
maximal ideal, so a gap below the unit value makes the truncation Artinian; the
real additive normalization of a rank-one value group makes the cuts dense.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102109/Cuts.lean)

section

/-! # Valuation cuts of almost maximal local domains

A positive valuation cutoff gives a proper linear-compact quotient of an almost
maximal domain. Values of nonzero classes are well defined. The corresponding
graded factors are submodules of these quotients, and the maximal ideal kills
them. Linear compactness then gives finite-dimensional layers over the residue
field. Within a coset of an ideal in a truncated ring, linear compactness
attains the best representative value.
-/

namespace DartLean.CompactCatenary.ValuationCuts

open IsLocalRing

universe u

variable {R : Type u} [CommRing R] [IsDomain R]
variable {V : ValuationSubring (FractionRing R)} (f : R →+* V)

local notation "v" => V.valuation

/-- The non-strict cut of the centered valuation. -/
def weak (t : V.ValueGroup) : Ideal R where
  carrier := {a | v (f a) ≤ t}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change v (f (a + b)) ≤ t
    rw [map_add]
    change v ((f a : FractionRing R) + (f b : FractionRing R)) ≤ t
    exact (Valuation.map_add V.valuation _ _).trans (max_le ha hb)
  smul_mem' r {a} ha := by
    change v (f (r * a)) ≤ t
    rw [map_mul]
    change v ((f r : FractionRing R) * (f a : FractionRing R)) ≤ t
    rw [map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one (f r))).trans ha

/-- The strict cut of the centered valuation. -/
def strict {t : V.ValueGroup} (ht : 0 < t) : Ideal R where
  carrier := {a | v (f a) < t}
  zero_mem' := by simpa
  add_mem' {a b} ha hb := by
    change v (f (a + b)) < t
    rw [map_add]
    change v ((f a : FractionRing R) + (f b : FractionRing R)) < t
    exact (Valuation.map_add V.valuation _ _).trans_lt (max_lt ha hb)
  smul_mem' r {a} ha := by
    change v (f (r * a)) < t
    rw [map_mul]
    change v ((f r : FractionRing R) * (f a : FractionRing R)) < t
    rw [map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one (f r))).trans_lt ha

@[simp] theorem mem_weak {t : V.ValueGroup} {a : R} : a ∈ weak f t ↔ v (f a) ≤ t := Iff.rfl

@[simp] theorem mem_strict {t : V.ValueGroup} (ht : 0 < t) {a : R} :
    a ∈ strict f ht ↔ v (f a) < t := Iff.rfl

theorem strict_le_weak {t : V.ValueGroup} (ht : 0 < t) : strict f ht ≤ weak f t :=
  fun _ ha => ((mem_strict f ht).mp ha).le

variable [IsLocalRing R]

theorem strict_ne_bot {t : V.ValueGroup} (ht : 0 < t) [MulArchimedean V.ValueGroup]
    (hf : (maximalIdeal V).comap f = maximalIdeal R) (hm : maximalIdeal R ≠ ⊥) :
    strict f ht ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hva : v (f a) < 1 := (V.valuation_lt_one_iff _).mp (show a ∈ (maximalIdeal V).comap f from hf.symm ▸ ha)
  by_cases hv0 : v (f a) = 0
  · intro h
    exact ha0 (Ideal.mem_bot.mp (h ▸ ((mem_strict f ht).mpr (hv0 ▸ ht))))
  have hvpos := pos_iff_ne_zero.mpr hv0
  have hvi : 1 < (v (f a))⁻¹ := (one_lt_inv₀ hvpos).mpr hva
  obtain ⟨n, hn⟩ := MulArchimedean.arch (t⁻¹ * (v (f a))⁻¹) hvi
  have hlt : t⁻¹ < ((v (f a))⁻¹) ^ n := (lt_mul_of_one_lt_right (inv_pos.mpr ht) hvi).trans_le hn
  have hn' : v (f a) ^ n < t := by
    rw [inv_pow] at hlt
    exact (inv_lt_inv₀ ht (pow_pos hvpos _)).mp hlt
  have hmem : a ^ n ∈ strict f ht := (mem_strict f ht).mpr (by
    rw [map_pow]
    change v ((f a : FractionRing R) ^ n) < t
    rw [map_pow]
    exact hn')
  exact fun h => (pow_ne_zero n ha0) (Ideal.mem_bot.mp (h ▸ hmem))

/-- The strict cut within the weak cut. The quotient is a single valuation layer. -/
def layerKernel {t : V.ValueGroup} (ht : 0 < t) : Submodule R (weak f t) :=
  Submodule.comap ((weak f t : Submodule R R).subtype) (strict f ht : Submodule R R)

/-- The residue field acts on each layer because multiplication by an element of
the maximal ideal strictly lowers the valuation of any nonzero class. -/
theorem layer_torsion {t : V.ValueGroup} (ht : 0 < t)
    (hf : (maximalIdeal V).comap f = maximalIdeal R) :
    Module.IsTorsionBySet R (weak f t ⧸ layerKernel f ht) (maximalIdeal R : Set R) := by
  refine (Module.isTorsionBySet_quotient_iff _ _).mpr fun a r hr => ?_
  have hrv : v (f r) < 1 := (V.valuation_lt_one_iff _).mp (show r ∈ (maximalIdeal V).comap f from hf.symm ▸ hr)
  change v (f (r * (a : R))) < t
  rw [map_mul]
  change v ((f r : FractionRing R) * (f (a : R) : FractionRing R)) < t
  rw [map_mul]
  calc
    v (f r) * v (f (a : R)) ≤ v (f r) * t := mul_le_mul_of_nonneg_left a.property zero_le
    _ < t := mul_lt_of_lt_one_left ht hrv

/-- Every graded layer of a positive cut is finite over the residue field. -/
theorem finite_layer {t : V.ValueGroup} (ht : 0 < t)
    (hf : (maximalIdeal V).comap f = maximalIdeal R) (hcut : strict f ht ≠ ⊥)
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J)) :
    letI := (layer_torsion f ht hf).module
    Module.Finite (R ⧸ maximalIdeal R) (weak f t ⧸ layerKernel f ht) := by
  let I := strict f ht
  let u := I.mkQ.comp (weak f t).subtype
  have hker : LinearMap.ker u = layerKernel f ht := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans u.quotKerEquivRange
  have hlc : IsLinearlyCompact R (R ⧸ I) :=
    isLinearlyCompact_of_surjective_algebraMap Ideal.Quotient.mk_surjective (hq I hcut)
  have hlayer : IsLinearlyCompact R (weak f t ⧸ layerKernel f ht) :=
    (hlc.of_le (LinearMap.range u)).of_surjective e.symm.toLinearMap e.symm.surjective
  let htor := layer_torsion f ht hf
  let : Module (R ⧸ maximalIdeal R) (weak f t ⧸ layerKernel f ht) := htor.module
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : IsSemisimpleModule R (weak f t ⧸ layerKernel f ht) :=
    htor.isSemisimpleModule_iff.mp inferInstance
  have := hlayer.isArtinian_of_isSemisimpleModule
  have hfin : Module.Finite R (weak f t ⧸ layerKernel f ht) :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := weak f t ⧸ layerKernel f ht)).out 1 3).mpr this
  let : IsScalarTower R (R ⧸ maximalIdeal R) (weak f t ⧸ layerKernel f ht) := htor.isScalarTower
  exact Module.Finite.of_restrictScalars_finite R _ _

omit [IsLocalRing R] in
/-- The nonzero classes of a truncation have a well-defined value. -/
theorem valuation_eq_of_mk_eq_of_ne_zero {t : V.ValueGroup} (ht : 0 < t)
    {a b : R} (hab : Ideal.Quotient.mk (strict f ht) a = Ideal.Quotient.mk (strict f ht) b)
    (ha : Ideal.Quotient.mk (strict f ht) a ≠ 0) : v (f a) = v (f b) := by
  have hb : Ideal.Quotient.mk (strict f ht) b ≠ 0 := hab ▸ ha
  have hta : t ≤ v (f a) := le_of_not_gt (fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have htb : t ≤ v (f b) := le_of_not_gt (fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have hcut : (a - b) ∈ strict f ht := Ideal.Quotient.eq.mp hab
  have hval : v ((f a : FractionRing R) - (f b : FractionRing R)) < t := by
    have := (mem_strict f ht).mp hcut
    rw [map_sub] at this
    exact this
  rcases lt_trichotomy (v (f a)) (v (f b)) with h | h | h
  · rw [Valuation.map_sub_eq_of_lt_right _ h] at hval
    exact (hval.not_ge htb).elim
  · exact h
  · rw [Valuation.map_sub_eq_of_lt_left _ h] at hval
    exact (hval.not_ge hta).elim

omit [IsLocalRing R] in
/-- In a linearly compact truncation, a nonzero ideal coset has a representative
of minimal multiplicative valuation. -/
theorem exists_bestLift {t : V.ValueGroup} (ht : 0 < t)
    (h : IsLinearlyCompact (R ⧸ strict f ht) (R ⧸ strict f ht))
    (J : Ideal (R ⧸ strict f ht)) (d : R ⧸ strict f ht) (hd : d ∉ J) :
    ∃ a : R, Ideal.Quotient.mk (strict f ht) a - d ∈ J ∧
      ∀ x : R, Ideal.Quotient.mk (strict f ht) x - d ∈ J → v (f a) ≤ v (f x) := by
  classical
  let q := Ideal.Quotient.mk (strict f ht)
  let E := {a : R // q a - d ∈ J}
  let N : Option E → Ideal (R ⧸ strict f ht) :=
    fun i => i.elim J (fun a => (weak f (v (f a))).map q)
  let c : Option E → R ⧸ strict f ht := fun i => i.elim d (fun _ => 0)
  have he : Nonempty E := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective d
    exact ⟨⟨a, by rw [ha, sub_self]; exact J.zero_mem⟩⟩
  have hfin (s : Finset (Option E)) : ∃ z, ∀ i ∈ s, z - c i ∈ N i := by
    let l := s.filterMap id (by rintro x y u hx hy; simp_all)
    obtain ⟨a, hamin⟩ : ∃ a : E, ∀ x ∈ l, v (f a) ≤ v (f x) := by
      by_cases hl : l.Nonempty
      · obtain ⟨a, -, hle⟩ := Finset.exists_min_image l (fun x => v (f x)) hl
        exact ⟨a, hle⟩
      · exact ⟨Classical.choice he, fun x hx => (hl ⟨x, hx⟩).elim⟩
    refine ⟨q a, ?_⟩
    rintro (_ | x) hi
    · exact a.property
    · change q a - 0 ∈ (weak f (v (f x))).map q
      rw [sub_zero]
      exact Ideal.mem_map_of_mem q (hamin x (by simp [l, hi]))
  obtain ⟨z, hz⟩ := h.system N c hfin
  have hzJ : z - d ∈ J := hz none
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq, zero_sub] at hzJ
    exact hd (neg_mem_iff.mp hzJ)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z
  have ha0 : q a ≠ 0 := ha.symm ▸ hz0
  refine ⟨a, ha.symm ▸ hzJ, fun x hx => ?_⟩
  have hxmap : z ∈ (weak f (v (f x))).map q := by
    have key := hz (some (⟨x, hx⟩ : E))
    change z - 0 ∈ (weak f (v (f x))).map q at key
    rwa [sub_zero] at key
  obtain ⟨b, hb, hbq⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hxmap
  exact (valuation_eq_of_mk_eq_of_ne_zero f ht (ha.trans hbq.symm) ha0).trans_le hb

/-- A uniform strict upper bound on the values of maximal-ideal elements makes
each valuation cut contain an entire power of the maximal ideal. -/
theorem exists_maximalIdeal_pow_le_strict {t c : V.ValueGroup} (ht : 0 < t)
    (hc0 : 0 < c) (hc1 : c < 1) [MulArchimedean V.ValueGroup]
    (hgap : ∀ a ∈ maximalIdeal R, v (f a) ≤ c) :
    ∃ n : ℕ, maximalIdeal R ^ n ≤ strict f ht := by
  have hci : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
  obtain ⟨n, hn⟩ := MulArchimedean.arch (t⁻¹ * c⁻¹) hci
  have hn' : t⁻¹ < (c⁻¹) ^ n := (lt_mul_of_one_lt_right (inv_pos.mpr ht) hci).trans_le hn
  rw [inv_pow] at hn'
  have hc : c ^ n < t := (inv_lt_inv₀ ht (pow_pos hc0 _)).mp hn'
  have leweak : ∀ k : ℕ, maximalIdeal R ^ k ≤ weak f (c ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [mem_weak, pow_zero]
      exact V.valuation_le_one (f x)
    | succ k ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr fun x hx y hy => ?_
      rw [mem_weak, map_mul]
      change v ((f x : FractionRing R) * (f y : FractionRing R)) ≤ _
      rw [map_mul]
      exact mul_le_mul' (ih hx) (hgap y hy)
  exact ⟨n, fun _ hx => (mem_strict f ht).mpr (lt_of_le_of_lt (leweak n hx) hc)⟩

/-- A gap below the unit value makes every proper valuation truncation
Artinian. The maximal ideal of the quotient is nilpotent and the quotient is
linearly compact. -/
theorem isArtinianRing_of_gap {t c : V.ValueGroup} (ht : 0 < t) (ht1 : t ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 1) [MulArchimedean V.ValueGroup]
    (hf : (maximalIdeal V).comap f = maximalIdeal R) (hm : maximalIdeal R ≠ ⊥)
    (hgap : ∀ a ∈ maximalIdeal R, v (f a) ≤ c)
    (hq : ∀ J : Ideal R, J ≠ ⊥ → IsLinearlyCompact (R ⧸ J) (R ⧸ J)) :
    IsArtinianRing (R ⧸ strict f ht) := by
  let I := strict f ht
  let S := R ⧸ I
  have hI : I ≤ maximalIdeal R := by
    intro x hx
    rw [← hf]
    exact (V.valuation_lt_one_iff _).mpr (lt_of_lt_of_le hx ht1)
  obtain ⟨hloc, hmax⟩ := J2LC.isLocalRing_quotient hI
  let : IsLocalRing S := hloc
  have hrad : IsNilpotent (Ring.jacobson S) := by
    rw [ringJacobson_eq_maximalIdeal, hmax hloc]
    obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_strict f ht hc0 hc1 hgap
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hn
  have hsemi : IsSemisimpleRing (S ⧸ Ring.jacobson S) := by
    rw [ringJacobson_eq_maximalIdeal]
    exact inferInstanceAs (IsSemisimpleRing (ResidueField S))
  let : IsSemiprimaryRing S := ⟨hsemi, hrad⟩
  have hN : IsNoetherianRing S :=
    (hq I (strict_ne_bot f ht hf hm)).isNoetherian_of_isLeftTNilpotent hsemi
      (isLeftTNilpotent_of_isNilpotent hrad)
  exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := S) (M := S)).mp hN

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/RealCuts.lean)

section

/-! # Real valuation cuts and truncations

Use additive real values for nonzero elements, with zero belonging to every
cut. In a truncation at height `s`, nonzero classes keep their value and zero
is assigned `s`. This realizes the weak and strict cuts used for the dense
rank-one filtration.
-/

namespace DartLean.CompactCatenary.ValuationCuts

open IsLocalRing

universe u v

/-- Additive real-valued valuation data centered on a local domain. -/
structure RealValuation (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] where
  value : R → ℝ
  mul {x y : R} : x ≠ 0 → y ≠ 0 → value (x * y) = value x + value y
  add {x y : R} : x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (value x) (value y) ≤ value (x + y)
  neg {x : R} : x ≠ 0 → value (-x) = value x
  nonneg {x : R} : x ≠ 0 → 0 ≤ value x
  pos_iff {x : R} : x ≠ 0 → (0 < value x ↔ x ∈ maximalIdeal R)

namespace RealValuation

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (w : RealValuation R)

def restrict {S : Type v} [CommRing S] [IsDomain S] [IsLocalRing S]
    (f : S →+* R) (hf : Function.Injective f)
    (hcenter : (maximalIdeal R).comap f = maximalIdeal S) : RealValuation S where
  value x := w.value (f x)
  mul hx hy := by
    rw [map_mul]
    exact w.mul ((map_ne_zero_iff f hf).mpr hx) ((map_ne_zero_iff f hf).mpr hy)
  add hx hy hxy := by
    have h := (map_ne_zero_iff f hf).mpr hxy
    rw [map_add] at h ⊢
    exact w.add ((map_ne_zero_iff f hf).mpr hx) ((map_ne_zero_iff f hf).mpr hy) h
  neg hx := by rw [map_neg]; exact w.neg ((map_ne_zero_iff f hf).mpr hx)
  nonneg hx := w.nonneg ((map_ne_zero_iff f hf).mpr hx)
  pos_iff hx :=
    (w.pos_iff ((map_ne_zero_iff f hf).mpr hx)).trans
      (show _ ∈ (maximalIdeal R).comap f ↔ _ from hcenter ▸ Iff.rfl)

@[simp] theorem value_one : w.value 1 = 0 := by
  have h := w.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

theorem value_pow {x : R} (hx : x ≠ 0) (n : ℕ) : w.value (x ^ n) = n * w.value x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, w.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem value_sub_of_lt {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : w.value x < w.value y) :
    w.value (x-y) = w.value x := by
  have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun he => (he ▸ h).false)
  apply le_antisymm
  · by_contra! h'
    have h'' := w.add hxy hy (show x-y+y ≠ 0 by simpa)
    rw [sub_add_cancel] at h''
    exact (lt_min h' h).not_ge h''
  · have hh := w.add hx (neg_ne_zero.mpr hy) (show x + -y ≠ 0 by simpa [sub_eq_add_neg] using hxy)
    rw [w.neg hy, ← sub_eq_add_neg, min_eq_left h.le] at hh
    exact hh

/-- Elements of value at least `s`, including zero. -/
def cut (s : ℝ) : Ideal R where
  carrier := {x | x = 0 ∨ s ≤ w.value x}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    change x + y = 0 ∨ s ≤ w.value (x + y)
    change x = 0 ∨ s ≤ w.value x at hx
    change y = 0 ∨ s ≤ w.value y at hy
    rcases hx with rfl | hx
    · simpa only [zero_add] using hy
    rcases hy with rfl | hy
    · simpa only [add_zero] using Or.inr hx
    by_cases hxy : x+y = 0
    · exact Or.inl hxy
    by_cases hx0 : x = 0
    · subst x
      simp only [zero_add]
      exact Or.inr hy
    by_cases hy0 : y = 0
    · subst y
      simp only [add_zero]
      exact Or.inr hx
    exact Or.inr ((le_min hx hy).trans (w.add hx0 hy0 hxy))
  smul_mem' r {x} hx := by
    change r * x = 0 ∨ s ≤ w.value (r * x)
    by_cases hr : r = 0
    · simp [hr]
    rcases hx with rfl | hx
    · exact Or.inl (mul_zero _)
    by_cases hx0 : x = 0
    · simp [hx0]
    exact Or.inr (by rw [w.mul hr hx0]; linarith [w.nonneg hr])

@[simp] theorem mem_cut {s : ℝ} {x : R} : x ∈ w.cut s ↔ x = 0 ∨ s ≤ w.value x := Iff.rfl

theorem cut_antitone : Antitone w.cut :=
  fun _ _ h _ hx => hx.imp_right (h.trans ·)

theorem cut_le_maximalIdeal {s : ℝ} (hs : 0 < s) : w.cut s ≤ maximalIdeal R := by
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0.symm ▸ zero_mem _
  exact (w.pos_iff hx0).mp (hs.trans_le (hx.resolve_left hx0))

theorem cut_ne_bot {s : ℝ} {a : R} (ha : a ≠ 0) (hav : 0 < w.value a) :
    w.cut s ≠ ⊥ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s / w.value a)
  have hmem : a ^ n ∈ w.cut s := Or.inr (by
    rw [w.value_pow ha]
    exact (div_le_iff₀ hav).mp hn)
  exact fun h => (pow_ne_zero n ha) (Ideal.mem_bot.mp (h ▸ hmem))

def Dense : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : R, t ≠ 0 ∧ 0 < w.value t ∧ w.value t < ε

theorem value_eq_of_trunc_eq {s : ℝ} {a b : R}
    (h : Ideal.Quotient.mk (w.cut s) a = Ideal.Quotient.mk (w.cut s) b)
    (ha : Ideal.Quotient.mk (w.cut s) a ≠ 0) : w.value a = w.value b := by
  have hb : Ideal.Quotient.mk (w.cut s) b ≠ 0 := h ▸ ha
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have hb0 : b ≠ 0 := fun h => hb (by simp [h])
  have haS : w.value a < s := lt_of_not_ge (fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mpr (Or.inr h)))
  have hbS : w.value b < s := lt_of_not_ge (fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mpr (Or.inr h)))
  rcases lt_trichotomy (w.value a) (w.value b) with hlt | heq | hlt
  · have hmem : a-b ∈ w.cut s := Ideal.Quotient.eq.mp h
    rcases hmem with he | he
    · exact ((sub_eq_zero.mp he) ▸ hlt).false.elim
    · rw [w.value_sub_of_lt ha0 hb0 hlt] at he
      exact (haS.not_ge he).elim
  · exact heq
  · have hmem : b-a ∈ w.cut s := Ideal.Quotient.eq.mp h.symm
    rcases hmem with he | he
    · exact ((sub_eq_zero.mp he) ▸ hlt).false.elim
    · rw [w.value_sub_of_lt hb0 ha0 hlt] at he
      exact (hbS.not_ge he).elim

noncomputable def truncValue (s : ℝ) (x : R ⧸ w.cut s) : ℝ := by
  classical
  exact if x = 0 then s else w.value (Ideal.Quotient.mk_surjective x).choose

@[simp] theorem truncValue_zero (s : ℝ) : w.truncValue s 0 = s := by simp [truncValue]

theorem truncValue_mk {s : ℝ} {x : R} (hx : Ideal.Quotient.mk (w.cut s) x ≠ 0) :
    w.truncValue s (Ideal.Quotient.mk (w.cut s) x) = w.value x := by
  unfold truncValue
  rw [ite_eq_right hx]
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (w.cut s) x)).choose_spec
  exact w.value_eq_of_trunc_eq h (h.symm ▸ hx)

theorem truncValue_lt {s : ℝ} {x : R ⧸ w.cut s} (hx : x ≠ 0) : w.truncValue s x < s := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [w.truncValue_mk hx]
  exact lt_of_not_ge (fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr (Or.inr h)))

theorem truncValue_nonneg {s : ℝ} (hs : 0 ≤ s) (x : R ⧸ w.cut s) : 0 ≤ w.truncValue s x := by
  by_cases hx : x = 0
  · simpa [hx]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [w.truncValue_mk hx]
  exact w.nonneg (fun h => hx (by simp [h]))

def truncCut (s β : ℝ) : Ideal (R ⧸ w.cut s) := (w.cut β).map (Ideal.Quotient.mk (w.cut s))

theorem truncCut_antitone (s : ℝ) : Antitone (w.truncCut s) :=
  fun _ _ h => Ideal.map_mono (w.cut_antitone h)

@[simp] theorem mem_truncCut {s β : ℝ} {x : R ⧸ w.cut s} :
    x ∈ w.truncCut s β ↔ x = 0 ∨ β ≤ w.truncValue s x := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    rw [w.truncValue_mk hx0]
    exact Or.inr (hr.resolve_left (fun h => hx0 (by simp [h])))
  · rintro (rfl | hx)
    · exact zero_mem _
    by_cases hx0 : x = 0
    · exact hx0.symm ▸ zero_mem _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [w.truncValue_mk hx0] at hx
    exact Ideal.mem_map_of_mem _ (Or.inr hx)

theorem truncValue_mul_of_ne_zero {s : ℝ} {x y : R ⧸ w.cut s} (h : x * y ≠ 0) :
    w.truncValue s (x * y) = w.truncValue s x + w.truncValue s y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha := left_ne_zero_of_mul h
  have hb := right_ne_zero_of_mul h
  rw [← map_mul] at h ⊢
  rw [w.truncValue_mk h, w.truncValue_mk ha, w.truncValue_mk hb]
  exact w.mul (fun h => ha (by simp [h])) (fun h => hb (by simp [h]))

theorem truncValue_add_le_of_mul_eq_zero {s : ℝ} {x y : R ⧸ w.cut s}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = 0) :
    s ≤ w.truncValue s x + w.truncValue s y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : a ≠ 0 := fun h => hx (by simp [h])
  have hb : b ≠ 0 := fun h => hy (by simp [h])
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [w.truncValue_mk hx, w.truncValue_mk hy, ← w.mul ha hb]
  exact h.resolve_left (mul_ne_zero ha hb)

theorem truncValue_pos_iff_mem_maximal {s : ℝ} (hs : 0 < s)
    [IsLocalRing (R ⧸ w.cut s)] {x : R ⧸ w.cut s} (hx : x ≠ 0) :
    0 < w.truncValue s x ↔ x ∈ maximalIdeal (R ⧸ w.cut s) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hr0 : r ≠ 0 := fun h => hx (by simp [h])
  rw [w.truncValue_mk hx, w.pos_iff hr0]
  have hu := w.cut_le_maximalIdeal hs
  obtain ⟨_, hmax⟩ := J2LC.isLocalRing_quotient hu
  rw [hmax ‹_›, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hu]

/-- The nonzero positive values of this ideal approach zero. -/
def HasSmallValues (s : ℝ) (P : Ideal (R ⧸ w.cut s)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t ∈ P, t ≠ 0 ∧ 0 < w.truncValue s t ∧ w.truncValue s t < ε

/-- Projection from a deeper truncation to a shallower one. -/
def truncMap {s t : ℝ} (h : t ≤ s) : (R ⧸ w.cut s) →+* (R ⧸ w.cut t) :=
  Ideal.Quotient.factor (w.cut_antitone h)

@[simp] theorem truncMap_mk {s t : ℝ} (h : t ≤ s) (x : R) :
    w.truncMap h (Ideal.Quotient.mk (w.cut s) x) = Ideal.Quotient.mk (w.cut t) x := rfl

theorem truncMap_surjective {s t : ℝ} (h : t ≤ s) : Function.Surjective (w.truncMap h) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk (w.cut s) a, rfl⟩

theorem truncMap_ne_zero_iff {s t : ℝ} (h : t ≤ s) {x : R ⧸ w.cut s} :
    w.truncMap h x ≠ 0 ↔ x ≠ 0 ∧ w.truncValue s x < t := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha0 : a ≠ 0 := fun he => hx (by simp [he])
  simp only [truncMap_mk, w.truncValue_mk hx, ne_eq, hx, not_false_eq_true, true_and, Ideal.Quotient.eq_zero_iff_mem,
    mem_cut, ha0, false_or, not_le]

theorem truncValue_truncMap {s t : ℝ} (h : t ≤ s) {x : R ⧸ w.cut s}
    (hx : w.truncMap h x ≠ 0) : w.truncValue t (w.truncMap h x) = w.truncValue s x := by
  have hx0 := ((w.truncMap_ne_zero_iff h).mp hx).1
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncMap_mk] at hx ⊢
  rw [w.truncValue_mk hx, w.truncValue_mk hx0]

/-- The strict cut of an additive real valuation. -/
def strictCut (s : ℝ) : Ideal R where
  carrier := {x | x = 0 ∨ s < w.value x}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    change x + y = 0 ∨ s < w.value (x + y)
    change x = 0 ∨ s < w.value x at hx
    change y = 0 ∨ s < w.value y at hy
    by_cases hx0 : x = 0
    · simpa [hx0] using hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    exact Or.inr ((lt_min (hx.resolve_left hx0) (hy.resolve_left hy0)).trans_le (w.add hx0 hy0 hxy))
  smul_mem' r {x} hx := by
    change r * x = 0 ∨ s < w.value (r * x)
    change x = 0 ∨ s < w.value x at hx
    by_cases hr : r = 0
    · exact Or.inl (by simp [hr])
    rcases hx with rfl | hx
    · exact Or.inl (mul_zero _)
    by_cases hx0 : x = 0
    · exact Or.inl (by simp [hx0])
    exact Or.inr (by rw [w.mul hr hx0]; linarith [w.nonneg hr])

@[simp] theorem mem_strictCut {s : ℝ} {x : R} : x ∈ w.strictCut s ↔ x = 0 ∨ s < w.value x :=
  Iff.rfl

theorem strictCut_le_cut (s : ℝ) : w.strictCut s ≤ w.cut s :=
  fun _ hx => hx.imp_right LT.lt.le

theorem cut_le_strictCut {s β : ℝ} (h : β < s) : w.cut s ≤ w.strictCut β :=
  fun _ hx => hx.imp_right (h.trans_le ·)

theorem trunc_mul_ne_zero_of_add_lt {s : ℝ} {x y : R ⧸ w.cut s}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : w.truncValue s x + w.truncValue s y < s) : x * y ≠ 0 :=
  fun h0 => h.not_ge (w.truncValue_add_le_of_mul_eq_zero hx hy h0)

theorem truncValue_pow_of_lt {s : ℝ} {x : R ⧸ w.cut s} (hx : x ≠ 0) (n : ℕ)
    (hval : n * w.truncValue s x < s) :
    x ^ n ≠ 0 ∧ w.truncValue s (x ^ n) = n * w.truncValue s x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha0 : a ≠ 0 := fun h => hx (by simp [h])
  rw [w.truncValue_mk hx, ← map_pow]
  have hpow : Ideal.Quotient.mk (w.cut s) (a ^ n) ≠ 0 := fun h => by
    have hm := (w.mem_cut.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)).resolve_left (pow_ne_zero _ ha0)
    rw [w.value_pow ha0] at hm
    exact hval.not_ge (by simpa only [w.truncValue_mk hx] using hm)
  exact ⟨hpow, (w.truncValue_mk hpow).trans (w.value_pow ha0 _)⟩

end RealValuation

end DartLean.CompactCatenary.ValuationCuts

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/NormalizeValuation.lean)

section

/-! # Real normalization of the rank-one valuation

An additive embedding of the units of the value group into the real numbers
turns the inverse multiplicative value into the additive order. The subgroup
of real values is dense when the original valuation has no positive gap on
the nonunits of the centered domain.
-/

namespace DartLean.CompactCatenary.ValuationCuts

open IsLocalRing
open scoped WithZero

noncomputable section

universe u

variable {K : Type u} [Field K] (V : ValuationSubring K)

def valueUnit (x : K) (hx : x ≠ 0) : V.ValueGroupˣ :=
  Units.mk0 (V.valuation x) ((map_ne_zero V.valuation).mpr hx)

private theorem valuation_valueUnit (x : K) (hx : x ≠ 0) :
    (valueUnit V x hx : V.ValueGroup) = V.valuation x := rfl

variable (e : Additive V.ValueGroupˣ →+o ℝ) (he : Function.Injective e)

include he in
private theorem strictMono_embedding : StrictMono e := e.monotone'.strictMono_of_injective he

/-- Additive real order on the fraction field, with arbitrary value zero at zero. -/
def additiveValue (x : K) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else e (Additive.ofMul (valueUnit V x hx)⁻¹)

theorem additiveValue_of_ne_zero {x : K} (hx : x ≠ 0) :
    additiveValue V e x = e (Additive.ofMul (valueUnit V x hx)⁻¹) :=
  by simp [additiveValue, hx]

include he in
theorem additiveValue_le_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    additiveValue V e x ≤ additiveValue V e y ↔ V.valuation y ≤ V.valuation x := by
  rw [additiveValue_of_ne_zero _ _ hx, additiveValue_of_ne_zero _ _ hy,
    (strictMono_embedding V e he).le_iff_le]
  change (valueUnit V x hx)⁻¹ ≤ (valueUnit V y hy)⁻¹ ↔ _
  rw [inv_le_inv_iff]
  rfl

include he in
theorem additiveValue_lt_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    additiveValue V e x < additiveValue V e y ↔ V.valuation y < V.valuation x := by
  rw [lt_iff_not_ge, additiveValue_le_iff _ _ he hy hx, lt_iff_not_ge]

theorem additiveValue_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    additiveValue V e (x * y) = additiveValue V e x + additiveValue V e y := by
  have hh : valueUnit V (x * y) (mul_ne_zero hx hy) = valueUnit V x hx * valueUnit V y hy := by
    apply Units.ext
    exact map_mul V.valuation x y
  rw [additiveValue_of_ne_zero _ _ (mul_ne_zero hx hy),
    additiveValue_of_ne_zero _ _ hx, additiveValue_of_ne_zero _ _ hy, hh, mul_inv]
  exact map_add e _ _

theorem additiveValue_one : additiveValue V e 1 = 0 := by
  have hu : valueUnit V 1 one_ne_zero = 1 := Units.ext (map_one V.valuation)
  rw [additiveValue_of_ne_zero _ _ one_ne_zero, hu, inv_one]
  exact map_zero e

include he in
/-- The embedding normalizes a centered valuation ring into real valuation data. -/
def realValuationOfEmbedding : RealValuation V where
  value x := additiveValue V e (x : K)
  mul hx hy := additiveValue_mul V e (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h))
  add {x y} hx hy hxy := by
    change min (additiveValue V e (x : K)) (additiveValue V e (y : K)) ≤
      additiveValue V e ((x : K) + (y : K))
    have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    have hy' : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
    have hxy' : (x : K) + (y : K) ≠ 0 := fun h => hxy (Subtype.ext h)
    rcases le_total (V.valuation (x : K)) (V.valuation (y : K)) with h | h
    · rw [min_eq_right ((additiveValue_le_iff V e he hy' hx').mpr h)]
      exact (additiveValue_le_iff V e he hy' hxy').mpr
        ((V.valuation.map_add _ _).trans (max_eq_right h).le)
    · rw [min_eq_left ((additiveValue_le_iff V e he hx' hy').mpr h)]
      exact (additiveValue_le_iff V e he hx' hxy').mpr
        ((V.valuation.map_add _ _).trans (max_eq_left h).le)
  neg {x} hx := by
    have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    change additiveValue V e (-(x : K)) = additiveValue V e (x : K)
    have hh := V.valuation.map_neg (x : K)
    exact le_antisymm ((additiveValue_le_iff V e he (neg_ne_zero.mpr hx') hx').mpr hh.ge)
      ((additiveValue_le_iff V e he hx' (neg_ne_zero.mpr hx')).mpr hh.le)
  nonneg {x} hx := by
    rw [← additiveValue_one V e]
    exact (additiveValue_le_iff V e he one_ne_zero (fun h => hx (Subtype.ext h))).mpr
      (by rw [map_one]; exact V.valuation_le_one x)
  pos_iff {x} hx := by
    rw [← additiveValue_one V e, additiveValue_lt_iff V e he one_ne_zero (fun h => hx (Subtype.ext h)),
      map_one]
    exact (V.valuation_lt_one_iff x).symm

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (f : R →+* V)
variable (hf : Function.Injective f) (hcenter : (maximalIdeal V).comap f = maximalIdeal R)

include he in
private theorem ofMul_coe_pos_iff (u : V.ValueGroupˣ) :
    0 < e (Additive.ofMul u) ↔ (1 : V.ValueGroupˣ) < u := by
  rw [← map_zero e, (strictMono_embedding V e he).lt_iff_lt]
  rfl

/-- Absence of a gap in the original centered valuation gives arbitrarily
small positive real values after normalization. -/
theorem realValuationOfEmbedding_restrict_dense [MulArchimedean V.ValueGroup]
    (hdense : ∀ c : V.ValueGroup, 0 < c → c < 1 →
      ∃ x ∈ maximalIdeal R, c < V.valuation (f x))
    (hm : maximalIdeal R ≠ ⊥) :
    ((realValuationOfEmbedding V e he).restrict f hf hcenter).Dense := by
  let w := (realValuationOfEmbedding V e he).restrict f hf hcenter
  let G := e.toAddMonoidHom.range
  have hw (r : R) (hr : r ≠ 0) : w.value r = e (Additive.ofMul
      (valueUnit V (f r : K) (fun h => hr (hf (by rw [map_zero]; exact Subtype.ext h))))⁻¹) := by
    exact additiveValue_of_ne_zero V e (fun h => hr (hf (by rw [map_zero]; exact Subtype.ext h)))
  have hmem (r : R) (hr : r ≠ 0) : w.value r ∈ G := ⟨_, (hw r hr).symm⟩
  have hstep (u : V.ValueGroupˣ) (hu : 1 < u) :
      ∃ r : R, r ≠ 0 ∧ 0 < w.value r ∧ w.value r < e (Additive.ofMul u) := by
    have hu0 : 0 < ((u⁻¹ : V.ValueGroupˣ) : V.ValueGroup) :=
      pos_iff_ne_zero.mpr (Units.ne_zero _)
    have hu1 : ((u⁻¹ : V.ValueGroupˣ) : V.ValueGroup) < 1 :=
      (Units.val_lt_val).mpr ((inv_lt_one').mpr hu)
    obtain ⟨r, hrm, hr⟩ := hdense _ hu0 hu1
    have hfr : (f r : K) ≠ 0 := (Valuation.pos_iff V.valuation).mp (hu0.trans hr)
    have hr0 : r ≠ 0 := fun h => hfr (by simp [h])
    refine ⟨r, hr0, (w.pos_iff hr0).mpr hrm, ?_⟩
    rw [hw r hr0, (strictMono_embedding V e he).lt_iff_lt]
    change (valueUnit V (f r : K) hfr)⁻¹ < u
    rw [inv_lt']
    exact (Units.val_lt_val).mp hr
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hG : G ≠ ⊥ := by
    intro hG
    have he := hmem a ha0
    rw [hG, AddSubgroup.mem_bot] at he
    exact ((w.pos_iff ha0).mpr ha).ne' he
  have hmin : ¬∃ x : ℝ, IsLeast {x : ℝ | x ∈ G ∧ 0 < x} x := by
    rintro ⟨x, hx, hleast⟩
    obtain ⟨u, rfl⟩ := hx.1
    have hu : 1 < u.toMul := (ofMul_coe_pos_iff V e he u.toMul).mp hx.2
    obtain ⟨r, hr, hrp, hrlt⟩ := hstep u.toMul hu
    exact hrlt.not_ge (hleast ⟨hmem r hr, hrp⟩)
  have hGdense := G.dense_of_no_min hG hmin
  intro ε hε
  obtain ⟨c, hc, hci⟩ := hGdense.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
  obtain ⟨u, rfl⟩ := hc
  have hu : 1 < u.toMul := (ofMul_coe_pos_iff V e he u.toMul).mp hci.1
  obtain ⟨r, hr, hrp, hrlt⟩ := hstep u.toMul hu
  exact ⟨r, hr, hrp, hrlt.trans hci.2⟩

end

end DartLean.CompactCatenary.ValuationCuts

end
