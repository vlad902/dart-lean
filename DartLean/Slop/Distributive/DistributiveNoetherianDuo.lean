module

public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.RingTheorems.T_273
public import DartLean.Slop.Distributive.DistributiveUniform
public import DartLean.Slop.RingTheorems.T_100190
public import DartLean.Slop.Distributive.UniserialNoetherian
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_84.Def

/-! # Left Noetherian left distributive rings are right duo (Tuganbaev 9.16)

Left-handed helper lemmas (Tuganbaev, *Semidistributive
Modules and Rings*, Theorem 9.16).

* `Good M`: the facts about a maximal left ideal `M` of a left distributive ring used to treat
  elements outside `M` as local units (`M` completely prime, and the left Ore condition for
  `R \ M`, from Stephenson's criterion).
* **Domain case** `exists_mul_eq_of_domain`: a left Noetherian left distributive domain `D` with
  the right Ore condition is right duo (`r a ∈ a D`).  In the division ring `Q` of left
  fractions of `D`, the local rings `A_M = {q | s q ∈ D for some s ∉ M}` are left uniserial,
  left Noetherian, right Ore domains, hence duo by `UniserialOreDuo.duo_of_uniserial_noetherian` (Tuganbaev 9.15(2), applied to
  `A_Mᵐᵒᵖ`); so `a⁻¹ r a ∈ A_M` for every `M`, and the left ideal `{s | s a⁻¹ r a ∈ D}` is all of
  `D` (Tuganbaev 9.12). -/

@[expose] public section

universe u

namespace DartLean

section UniserialOreDuoSection

namespace UniserialOreDuo

open MulOpposite UniserialNoeth

variable {R : Type u} [Ring R]

theorem P_76_of_LC (h : LC R) : P_76.toPred R := by
  intro I J
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, haI, haJ⟩, ⟨b, hbJ, hbI⟩⟩ := And.intro (IsConcreteLE.not_le_iff_exists.mp hcon.1)
    (IsConcreteLE.not_le_iff_exists.mp hcon.2)
  rcases h a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact haJ (hc ▸ J.mul_mem_left c hbJ)
  · exact hbI (hc ▸ I.mul_mem_left c haI)

/-- **Tuganbaev 9.15(1)**: a right uniserial domain which is left Ore is left uniserial. -/
theorem P_76_left_of_ore [IsDomain R] (hore : OreLocalization.OreSet (nonZeroDivisors R))
    (hr : RC R) : P_76.left R := by
  refine P_76_of_LC fun a b => ?_
  by_cases ha : a = 0
  · exact Or.inl ⟨0, by simp [ha]⟩
  by_cases hb : b = 0
  · exact Or.inr ⟨0, by simp [hb]⟩
  have ha' : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  set s : R := ((OreLocalization.oreDenom b ⟨a, ha'⟩ : nonZeroDivisors R) : R)
  set r : R := OreLocalization.oreNum b ⟨a, ha'⟩
  have hsr : s * b = r * a := OreLocalization.ore_eq b ⟨a, ha'⟩
  have hs : s ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_eq_zero] at hsr
    exact hsr.elim hs hb
  rcases hr s r with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `s = r t`: `r t b = r a`, so `a = t b`
    refine Or.inl ⟨t, ?_⟩
    rw [ht, mul_assoc] at hsr
    exact (mul_left_cancel₀ hr0 hsr).symm
  · -- `r = s t`: `s b = s t a`, so `b = t a`
    refine Or.inr ⟨t, ?_⟩
    rw [ht, mul_assoc] at hsr
    exact mul_left_cancel₀ hs hsr

/-- With a generator `p`, a domain is left duo. -/
theorem P_84_left_of_gen [IsDomain R] {p : R} (hp : Gen p) : P_84.left R := by
  intro I
  refine ⟨fun {a} b ha => ?_⟩
  rcases hp.ideal I with rfl | ⟨k, hpk, rfl⟩
  · rw [Submodule.mem_bot] at ha ⊢
    rw [ha, zero_mul]
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ c ?_
  by_cases hb : b = 0
  · rw [hb, mul_zero]; exact zero_mem _
  by_cases hpu : IsUnit p
  · obtain ⟨w, hw⟩ := hpu.pow k
    refine Ideal.mem_span_singleton'.mpr ⟨p ^ k * b * ↑w⁻¹, ?_⟩
    rw [← hw, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨j, -, v, -, hv, -, hbv⟩ := hp b hb
  have hx0 : p ^ k * b ≠ 0 := mul_ne_zero hpk hb
  obtain ⟨m, u', v', -, hv', hxu, hxv⟩ := hp _ hx0
  have hx : p ^ k * b = p ^ (k + j) * v := by rw [hbv, pow_add, mul_assoc]
  have hkm : k + j ≤ m := by
    by_contra hlt
    push Not at hlt
    have hpm : p ^ m ≠ 0 := fun h => hx0 (by rw [hxv, h, zero_mul])
    have h1 : p ^ m * v' = p ^ m * (p ^ (k + j - m) * v) := by
      rw [← hxv, hx, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
    have h2 := mul_left_cancel₀ hpm h1
    rw [h2] at hv'
    obtain ⟨w, hw⟩ := hv
    have h3 : IsUnit (p ^ (k + j - m)) := by
      have := hv'.mul (w⁻¹).isUnit
      rwa [← hw, mul_assoc, Units.mul_inv, mul_one] at this
    exact hpu ((isUnit_pow_iff (by omega)).mp h3)
  refine Ideal.mem_span_singleton'.mpr ⟨u' * p ^ (m - k), ?_⟩
  rw [hxu, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem isPrincipalIdealRing_of_gen {p : R} (hp : Gen p) : IsPrincipalIdealRing R := by
  refine ⟨fun I => ?_⟩
  rcases hp.ideal I with h | ⟨k, -, h⟩
  · rw [h]; exact bot_isPrincipal
  · rw [h]; exact ⟨⟨p ^ k, rfl⟩⟩

end UniserialOreDuo

variable {R : Type u} [Ring R]

/-- A domain which is right uniserial, right Noetherian and of finite left uniform dimension is
duo, uniserial, Noetherian and a principal ideal domain on both sides (A. A. Tuganbaev,
*Semidistributive Modules and Rings*, Kluwer (1998), Proposition 9.15). -/
theorem UniserialOreDuo.duo_of_uniserial_noetherian : P_76.right R ∧ P_85.left R ∧ P_64.right R ∧ P_8 R →
    (P_84.left R ∧ P_84.right R) ∧ (P_76.left R ∧ P_76.right R) ∧
      (P_64.left R ∧ P_64.right R) ∧ (P_65.left R ∧ P_65.right R) := by
  rintro ⟨h76r, h85, h64r, h8⟩
  have hdom : IsDomain R := h8
  have hdom' : IsDomain Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_8).mp h8
  have h69 : P_69.left R := (RingProperty.left_iff_right_op R).mpr ((T_273 (R := Rᵐᵒᵖ)).mpr
    ⟨(SymmetricRingProperty.symmetric_iff' R P_8).mp h8, (RingProperty.left_iff_right_op R).mp h85⟩)
  have h76l : P_76.left R := UniserialOreDuo.P_76_left_of_ore h69.2.some
    (UniserialNoeth.rc_of_lc_op (UniserialNoeth.lc_of_P76 h76r))
  obtain ⟨p, hp⟩ := UniserialNoeth.exists_gen_of_or h76l h76r (Or.inr h64r)
  exact ⟨⟨UniserialOreDuo.P_84_left_of_gen hp, UniserialOreDuo.P_84_left_of_gen hp.toOp⟩, ⟨h76l, h76r⟩,
    ⟨hp.isNoetherianRing, hp.toOp.isNoetherianRing⟩,
    ⟨⟨hdom, UniserialOreDuo.isPrincipalIdealRing_of_gen hp⟩,
      ⟨hdom', UniserialOreDuo.isPrincipalIdealRing_of_gen hp.toOp⟩⟩⟩

end UniserialOreDuoSection

namespace DistributiveNoetherianDuo

open MulOpposite OreLocalization nonZeroDivisors

section General

variable {R : Type u} [Ring R]

/-- The facts about a maximal left ideal `M` of a left distributive ring that let elements outside
`M` act as local units. -/
structure Good (M : Ideal R) : Prop where
  one : (1 : R) ∉ M
  mul : ∀ {x y : R}, x ∉ M → y ∉ M → x * y ∉ M
  ore : ∀ p s : R, s ∉ M → ∃ u v : R, u ∉ M ∧ u * p = v * s

/-- A maximal left ideal of a left distributive ring is `Good`: two-sided (left quasi-duo),
completely prime, and `R \ M` satisfies the left Ore condition (Stephenson). -/
theorem good_of_distrib (hd : P_104.left R) {M : Ideal R} (hM : M.IsMaximal) : Good M := by
  have htwo : ∀ z ∈ M, ∀ s : R, z * s ∈ M :=
    DistributiveQuasiDuo.P_96_left_of_P_104_left hd M hM
  have hprime : ∀ {x y : R}, x * y ∈ M → x ∈ M ∨ y ∈ M := fun h =>
    DuoDistributive.mem_or_mem_of_isMaximal hM htwo h
  have h1M : (1 : R) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hnm : ∀ {x y : R}, x ∉ M → y ∉ M → x * y ∉ M := fun hx hy h => (hprime h).elim hx hy
  refine ⟨h1M, hnm, ?_⟩
  intro p s hs
  obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd s p
  by_cases hcM : c ∈ M
  · obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.mp hc2
    have h1c : 1 - c ∉ M := fun h => h1M (by simpa using M.add_mem h hcM)
    refine ⟨d, 1 - c, fun hdM => hnm h1c hs ?_, hd'⟩
    rw [← hd']; exact htwo d hdM p
  · obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hc1
    exact ⟨c, v, hcM, hv.symm⟩

end General

section Domain

variable {D : Type u} [Ring D] [IsDomain D]

/-- A left distributive domain is a left Ore domain. -/
theorem nonempty_oreSet_of_distrib (hd : P_104.left D) : Nonempty (OreSet D⁰) := by
  rw [nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  have hs0 : (s : D) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd (s : D) r
  by_cases hc : c = 0
  · subst hc
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hc2
    rw [sub_zero, one_mul] at hw
    have hw0 : w ≠ 0 := by rintro rfl; rw [zero_mul] at hw; exact hs0 hw.symm
    exact ⟨1, ⟨w, mem_nonZeroDivisors_of_ne_zero hw0⟩, by simp [hw]⟩
  · obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hc1
    exact ⟨v, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, hv.symm⟩

/-- The elementwise right Ore condition. -/
def RightOre (D : Type u) [Ring D] : Prop :=
  ∀ x y : D, x ≠ 0 → y ≠ 0 → ∃ u v : D, x * u = y * v ∧ x * u ≠ 0

variable [OreSet D⁰]

/-- The division ring of left fractions of a left Ore domain. -/
abbrev Qt (D : Type u) [Ring D] [IsDomain D] [OreSet D⁰] := OreLocalization D⁰ D

/-- The canonical embedding. -/
abbrev ι : D →+* Qt D := numeratorRingHom

theorem ι_injective : Function.Injective (ι : D →+* Qt D) :=
  numeratorHom_inj (fun _ hs => (mem_nonZeroDivisorsLeft_iff _).mpr fun _ h =>
    (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero hs))

theorem ι_ne_zero {d : D} (hd : d ≠ 0) : (ι d : Qt D) ≠ 0 := fun h =>
  hd (ι_injective (h.trans (map_zero ι).symm))

/-- Every fraction is `(ι s)⁻¹ ι x`. -/
theorem exists_mul_eq (q : Qt D) : ∃ s x : D, s ≠ 0 ∧ ι s * q = ι x := by
  induction q using OreLocalization.ind with
  | _ x s =>
    refine ⟨s, x, nonZeroDivisors.coe_ne_zero s, ?_⟩
    change (numeratorHom (s : D)) * (x /ₒ s) = numeratorHom x
    rw [numeratorHom_apply, numeratorHom_apply]
    exact OreLocalization.mul_cancel

/-- The local ring `A_M = {q | ι s * q ∈ ι D for some s ∉ M}`. -/
def loc {M : Ideal D} (hM : Good M) : Subring (Qt D) where
  carrier := {q | ∃ s x : D, s ∉ M ∧ ι s * q = ι x}
  zero_mem' := ⟨1, 0, hM.one, by simp⟩
  one_mem' := ⟨1, 1, hM.one, by simp⟩
  neg_mem' := by
    rintro q ⟨s, x, hs, hsq⟩
    exact ⟨s, -x, hs, by rw [mul_neg, hsq, map_neg]⟩
  add_mem' := by
    rintro q q' ⟨s, x, hs, hsq⟩ ⟨t, y, ht, hty⟩
    obtain ⟨u, v, hu, huv⟩ := hM.ore s t ht
    refine ⟨u * s, u * x + v * y, hM.mul hu hs, ?_⟩
    calc ι (u * s) * (q + q') = ι u * (ι s * q) + ι (u * s) * q' := by
          rw [map_mul]; noncomm_ring
      _ = ι u * ι x + ι v * (ι t * q') := by rw [hsq, huv, map_mul, mul_assoc]
      _ = ι (u * x + v * y) := by rw [hty]; simp
  mul_mem' := by
    rintro q q' ⟨s, x, hs, hsq⟩ ⟨t, y, ht, hty⟩
    obtain ⟨u, v, hu, huv⟩ := hM.ore x t ht
    refine ⟨u * s, v * y, hM.mul hu hs, ?_⟩
    calc ι (u * s) * (q * q') = ι u * (ι s * q) * q' := by rw [map_mul]; noncomm_ring
      _ = ι v * (ι t * q') := by rw [hsq, ← map_mul, huv, map_mul, mul_assoc]
      _ = ι (v * y) := by rw [hty, map_mul]

theorem mem_loc {M : Ideal D} (hM : Good M) {q : Qt D} :
    q ∈ loc hM ↔ ∃ s x : D, s ∉ M ∧ ι s * q = ι x := Iff.rfl

theorem ι_mem_loc {M : Ideal D} (hM : Good M) (d : D) : ι d ∈ loc hM :=
  ⟨1, d, hM.one, by simp⟩

theorem inv_mem_loc {M : Ideal D} (hM : Good M) {s : D} (hs : s ∉ M) : (ι s)⁻¹ ∈ loc hM := by
  have hs0 : s ≠ 0 := fun h => hs (h ▸ M.zero_mem)
  exact ⟨s, 1, hs, by rw [mul_inv_cancel₀ (ι_ne_zero hs0), map_one]⟩

/-- Elements of `A_M` are comparable for left divisibility (Stephenson). -/
theorem loc_comparable (hd : P_104.left D) {M : Ideal D} (hM : Good M) {X Y : Qt D}
    (hX : X ∈ loc hM) (hY : Y ∈ loc hM) :
    (∃ c ∈ loc hM, Y = c * X) ∨ (∃ c ∈ loc hM, X = c * Y) := by
  obtain ⟨s, x, hs, hsX⟩ := hX
  obtain ⟨t, y, ht, htY⟩ := hY
  have hs0 : s ≠ 0 := fun h => hs (h ▸ M.zero_mem)
  have ht0 : t ≠ 0 := fun h => ht (h ▸ M.zero_mem)
  have eX : X = (ι s)⁻¹ * ι x := by rw [← hsX, ← mul_assoc, inv_mul_cancel₀ (ι_ne_zero hs0),
    one_mul]
  have eY : Y = (ι t)⁻¹ * ι y := by rw [← htY, ← mul_assoc, inv_mul_cancel₀ (ι_ne_zero ht0),
    one_mul]
  obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd x y
  by_cases hcM : c ∈ M
  · -- `(1 - c) x = p y` with `1 - c ∉ M`
    right
    have h1c : 1 - c ∉ M := fun h => hM.one (by simpa using M.add_mem h hcM)
    have h1c0 : 1 - c ≠ 0 := fun h => h1c (h ▸ M.zero_mem)
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc2
    refine ⟨(ι s)⁻¹ * (ι (1 - c))⁻¹ * ι p * ι t,
      (loc hM).mul_mem ((loc hM).mul_mem ((loc hM).mul_mem (inv_mem_loc hM hs)
        (inv_mem_loc hM h1c)) (ι_mem_loc hM p)) (ι_mem_loc hM t), ?_⟩
    rw [eX, eY]
    have : ι x = (ι (1 - c))⁻¹ * ι (p * y) := by
      rw [hp, map_mul, ← mul_assoc, inv_mul_cancel₀ (ι_ne_zero h1c0), one_mul]
    rw [this, map_mul]
    calc (ι s)⁻¹ * ((ι (1 - c))⁻¹ * (ι p * ι y))
        = (ι s)⁻¹ * (ι (1 - c))⁻¹ * ι p * (ι t * (ι t)⁻¹) * ι y := by
          rw [mul_inv_cancel₀ (ι_ne_zero ht0)]; noncomm_ring
      _ = _ := by noncomm_ring
  · left
    have hc0 : c ≠ 0 := fun h => hcM (h ▸ M.zero_mem)
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc1
    refine ⟨(ι t)⁻¹ * (ι c)⁻¹ * ι p * ι s,
      (loc hM).mul_mem ((loc hM).mul_mem ((loc hM).mul_mem (inv_mem_loc hM ht)
        (inv_mem_loc hM hcM)) (ι_mem_loc hM p)) (ι_mem_loc hM s), ?_⟩
    rw [eX, eY]
    have : ι y = (ι c)⁻¹ * ι (p * x) := by
      rw [hp, map_mul, ← mul_assoc, inv_mul_cancel₀ (ι_ne_zero hc0), one_mul]
    rw [this, map_mul]
    calc (ι t)⁻¹ * ((ι c)⁻¹ * (ι p * ι x))
        = (ι t)⁻¹ * (ι c)⁻¹ * ι p * (ι s * (ι s)⁻¹) * ι x := by
          rw [mul_inv_cancel₀ (ι_ne_zero hs0)]; noncomm_ring
      _ = _ := by noncomm_ring

/-- `A_M` is left uniserial. -/
theorem loc_uniserial (hd : P_104.left D) {M : Ideal D} (hM : Good M) :
    P_76.left (loc hM) := by
  intro I J
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨X, hXI, hXJ⟩ := IsConcreteLE.not_le_iff_exists.mp h1
  obtain ⟨Y, hYJ, hYI⟩ := IsConcreteLE.not_le_iff_exists.mp h2
  rcases loc_comparable hd hM X.property Y.property with ⟨c, hc, hYc⟩ | ⟨c, hc, hXc⟩
  · apply hYI
    have : Y = (⟨c, hc⟩ : loc hM) * X := Subtype.ext hYc
    rw [this]; exact I.mul_mem_left _ hXI
  · apply hXJ
    have : X = (⟨c, hc⟩ : loc hM) * Y := Subtype.ext hXc
    rw [this]; exact J.mul_mem_left _ hYJ

/-- The embedding `D → A_M`. -/
def ιA {M : Ideal D} (hM : Good M) : D →+* loc hM :=
  (ι : D →+* Qt D).codRestrict (loc hM) (ι_mem_loc hM)

@[simp] theorem coe_ιA {M : Ideal D} (hM : Good M) (d : D) : (ιA hM d : Qt D) = ι d := rfl

/-- `A_M` is left Noetherian: a left ideal `I` is generated by its contraction to `D`. -/
theorem loc_noetherian (hN : IsNoetherianRing D) {M : Ideal D} (hM : Good M) :
    IsNoetherianRing (loc hM) := by
  classical
  refine ⟨fun I => ?_⟩
  set J : Ideal D := Ideal.comap (ιA hM) I
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian J : J.FG)
  refine ⟨G.image (ιA hM), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have : g ∈ J := hG ▸ Submodule.subset_span hg
    exact this
  · intro X hX
    obtain ⟨s, x, hs, hsX⟩ := X.property
    have hs0 : s ≠ 0 := fun h => hs (h ▸ M.zero_mem)
    have hspan : ∀ y ∈ Submodule.span D (G : Set D),
        ιA hM y ∈ Submodule.span (loc hM) (G.image (ιA hM) : Set (loc hM)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hy
    have hxJ : x ∈ J := by
      change ιA hM x ∈ I
      have : ιA hM x = ιA hM s * X := Subtype.ext hsX.symm
      rw [this]; exact I.smul_mem _ hX
    rw [← hG] at hxJ
    have hx' := hspan x hxJ
    have : X = (⟨(ι s)⁻¹, inv_mem_loc hM hs⟩ : loc hM) * ιA hM x := by
      apply Subtype.ext
      simp only [Subring.coe_mul, coe_ιA]
      rw [← hsX, ← mul_assoc, inv_mul_cancel₀ (ι_ne_zero hs0), one_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx'

/-- `A_M` inherits the right Ore condition. -/
theorem loc_rightOre (hro : RightOre D) {M : Ideal D} (hM : Good M) : RightOre (loc hM) := by
  intro X Y hX hY
  obtain ⟨s, x, hs, hsX⟩ := X.property
  obtain ⟨t, y, ht, htY⟩ := Y.property
  have hs0 : s ≠ 0 := fun h => hs (h ▸ M.zero_mem)
  have ht0 : t ≠ 0 := fun h => ht (h ▸ M.zero_mem)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsX
    exact hX (Subtype.ext ((mul_eq_zero.mp hsX).resolve_left (ι_ne_zero hs0)))
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at htY
    exact hY (Subtype.ext ((mul_eq_zero.mp htY).resolve_left (ι_ne_zero ht0)))
  set t' : D⁰ := ⟨t, mem_nonZeroDivisors_of_ne_zero ht0⟩
  have hab : (oreDenom s t' : D) * s = oreNum s t' * t := ore_eq s t'
  set a : D := (oreDenom s t' : D)
  set b : D := oreNum s t'
  have ha0 : a ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hb0 : b ≠ 0 := by
    rintro hb; rw [hb, zero_mul] at hab; exact mul_ne_zero ha0 hs0 hab
  obtain ⟨u, v, huv, hu0⟩ := hro (a * x) (b * y) (mul_ne_zero ha0 hx0) (mul_ne_zero hb0 hy0)
  have e1 : ι (a * s) * ((X : Qt D) * ι u) = ι (a * x * u) := by
    rw [map_mul, map_mul, map_mul, ← hsX]; noncomm_ring
  have e2 : ι (a * s) * ((Y : Qt D) * ι v) = ι (b * y * v) := by
    rw [hab, map_mul, map_mul, map_mul, ← htY]; noncomm_ring
  refine ⟨ιA hM u, ιA hM v, ?_, ?_⟩
  · apply Subtype.ext
    simp only [Subring.coe_mul, coe_ιA]
    exact mul_left_cancel₀ (ι_ne_zero (mul_ne_zero ha0 hs0)) (by rw [e1, e2, huv])
  · intro h
    have h' : (X : Qt D) * ι u = 0 := by simpa using congrArg Subtype.val h
    apply hu0
    apply ι_injective
    rw [map_zero, ← e1, h', mul_zero]

/-- **`A_M` is right duo** (by `UniserialOreDuo.duo_of_uniserial_noetherian`, Tuganbaev 9.15(2), applied to `A_Mᵐᵒᵖ`). -/
theorem loc_duo (hN : IsNoetherianRing D) (hd : P_104.left D) (hro : RightOre D) {M : Ideal D}
    (hM : Good M) (X Y : loc hM) : ∃ W : loc hM, Y * X = X * W := by
  have h76 : P_76.left (loc hM) := loc_uniserial hd hM
  have h64 : P_64.left (loc hM) := loc_noetherian hN hM
  have hro' := loc_rightOre hro hM
  have h69 : P_69.right (loc hM) := by
    refine ⟨inferInstance, ?_⟩
    rw [nonempty_oreSet_iff_of_noZeroDivisors]
    intro r s
    by_cases hr : r = 0
    · exact ⟨0, 1, by simp [hr]⟩
    · have hs0 : (s : (loc hM)ᵐᵒᵖ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
      obtain ⟨u, v, huv, hu0⟩ := hro' (unop r) (unop (s : (loc hM)ᵐᵒᵖ)) (by simpa using hr)
        (by simp)
      have hu : u ≠ 0 := by rintro rfl; simp at hu0
      refine ⟨op v, ⟨op u, mem_nonZeroDivisors_of_ne_zero (by simpa using hu)⟩, ?_⟩
      apply MulOpposite.unop_injective
      simpa using huv
  have h85 : P_85.right (loc hM) := (T_273.mp h69).2
  have h8 : P_8 (loc hM)ᵐᵒᵖ := (T_273.mp h69).1 |> (SymmetricRingProperty.symmetric_iff' (loc hM) P_8).mp
  have hT := UniserialOreDuo.duo_of_uniserial_noetherian (R := (loc hM)ᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op (loc hM)).mp h76, h85,
    (RingProperty.left_iff_right_op (loc hM)).mp h64, h8⟩
  have hduo : P_84.left (loc hM)ᵐᵒᵖ := hT.1.1
  have := hduo (Ideal.span {op X})
  have hm : op X * op Y ∈ Ideal.span ({op X} : Set (loc hM)ᵐᵒᵖ) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hm
  refine ⟨unop w, MulOpposite.op_injective ?_⟩
  rw [op_mul, op_mul, op_unop]
  exact hw.symm

end Domain

section Reduced

variable {R : Type u} [Ring R] [IsReduced R]

/-- In a reduced ring, `a b c = 0 ⟹ a c b = 0`. -/
theorem mul_mul_swap {a b c : R} (h : a * b * c = 0) : a * c * b = 0 := by
  have h1 : a * (b * c) = 0 := by rw [← mul_assoc]; exact h
  have h3 : a * c * b * c = 0 := by
    have := mul_mul_eq_zero h1 c; simpa [mul_assoc] using this
  have h2 : a * c * b * a * c = 0 := mul_mul_eq_zero h3 a
  refine IsReduced.eq_zero _ ⟨2, ?_⟩
  calc (a * c * b) ^ 2 = (a * c * b * a * c) * b := by rw [sq]; noncomm_ring
    _ = 0 := by rw [h2, zero_mul]

variable {M : Ideal R}

/-- The elements killed on the left by some element outside `M` (the kernel of `R → A_M`). -/
def H (hG : Good M) : Ideal R where
  carrier := {z | ∃ t, t ∉ M ∧ t * z = 0}
  zero_mem' := ⟨1, hG.one, mul_zero 1⟩
  add_mem' := by
    rintro z z' ⟨t, ht, htz⟩ ⟨t', ht', htz'⟩
    refine ⟨t' * t, hG.mul ht' ht, ?_⟩
    rw [mul_add, mul_assoc, htz, mul_zero, zero_add]
    exact mul_mul_eq_zero htz' t
  smul_mem' := by
    rintro c z ⟨t, ht, htz⟩
    exact ⟨t, ht, by rw [smul_eq_mul, ← mul_assoc]; exact mul_mul_eq_zero htz c⟩

theorem mem_H (hG : Good M) {z : R} : z ∈ H hG ↔ ∃ t, t ∉ M ∧ t * z = 0 := Iff.rfl

instance (hG : Good M) : (H hG).IsTwoSided :=
  ⟨fun b ⟨t, ht, htz⟩ => ⟨t, ht, by rw [← mul_assoc, htz, zero_mul]⟩⟩

theorem H_le (hG : Good M) : H hG ≤ M := by
  rintro z ⟨t, ht, htz⟩
  by_contra hz
  exact hG.mul ht hz (htz ▸ M.zero_mem)

theorem one_not_mem_H (hG : Good M) : (1 : R) ∉ H hG := fun h => hG.one (H_le hG h)

/-- `H` is completely prime (Tuganbaev 7.14(7)): if `t x y = 0` with `t ∉ M`, Stephenson makes
`x` and `y` comparable outside `M`, and reducedness kills the smaller one. -/
theorem H_prime (hd : P_104.left R) (hG : Good M) {x y : R} (h : x * y ∈ H hG) :
    x ∈ H hG ∨ y ∈ H hG := by
  obtain ⟨t, ht, htxy⟩ := h
  obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd x y
  by_cases hcM : c ∈ M
  · left
    have h1c : 1 - c ∉ M := fun h => hG.one (by simpa using M.add_mem h hcM)
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc2
    refine ⟨t * (1 - c), hG.mul ht h1c, ?_⟩
    -- `x t p y = 0`
    have hxyt : x * y * t = 0 := ReducedAnn.mul_eq_zero_symm htxy
    have hxty : x * t * y = 0 := mul_mul_swap hxyt
    have hxtpy : x * t * p * y = 0 := by
      have := mul_mul_eq_zero hxty p; simpa [mul_assoc] using this
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    calc (t * (1 - c) * x) ^ 2 = t * (1 - c) * (x * t * ((1 - c) * x)) := by
          rw [sq]; noncomm_ring
      _ = t * (1 - c) * (x * t * p * y) := by rw [← hp]; noncomm_ring
      _ = 0 := by rw [hxtpy, mul_zero]
  · right
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc1
    refine ⟨t * c, hG.mul ht hcM, ?_⟩
    have hytx : y * t * x = 0 := by
      have := ReducedAnn.mul_eq_zero_symm (show t * x * y = 0 by rw [mul_assoc]; exact htxy)
      simpa [mul_assoc] using this
    have hytpx : y * t * p * x = 0 := by
      have := mul_mul_eq_zero hytx p; simpa [mul_assoc] using this
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    calc (t * c * y) ^ 2 = t * c * (y * t * (c * y)) := by rw [sq]; noncomm_ring
      _ = t * c * (y * t * p * x) := by rw [← hp]; noncomm_ring
      _ = 0 := by rw [hytpx, mul_zero]

/-- `R ⧸ H` is a domain. -/
theorem isDomain_quot (hd : P_104.left R) (hG : Good M) : IsDomain (R ⧸ H hG) := by
  have : Nontrivial (R ⧸ H hG) := ⟨⟨0, 1, fun h => one_not_mem_H hG
    ((Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_one]; exact h.symm))⟩⟩
  have : NoZeroDivisors (R ⧸ H hG) := ⟨fun {a b} hab => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hab
    rcases H_prime hd hG hab with h | h
    · exact Or.inl ((Ideal.Quotient.eq_zero_iff_mem).mpr h)
    · exact Or.inr ((Ideal.Quotient.eq_zero_iff_mem).mpr h)⟩
  exact NoZeroDivisors.to_isDomain _

omit [IsReduced R] in
/-- Left distributivity passes to `R ⧸ I` (through Stephenson's criterion). -/
theorem distrib_quot (hd : P_104.left R) (I : Ideal R) [I.IsTwoSided] : P_104.left (R ⧸ I) := by
  apply DuoDistributive.distrib_of_exists_mul_mem
  intro x y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib hd x y
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc1
  obtain ⟨p', hp'⟩ := Ideal.mem_span_singleton'.mp hc2
  refine ⟨Ideal.Quotient.mk I c, Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk I p, ?_⟩,
    Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk I p', ?_⟩⟩
  · rw [← map_mul, hp, map_mul]
  · rw [← map_mul, hp', map_mul, map_sub, map_one]

/-- The right Ore condition of `R ⧸ I` from right distributivity of `R`. -/
theorem rightOre_quot_of_distrib_right {R : Type u} [Ring R] (hd : P_104.right R) (I : Ideal R)
    [I.IsTwoSided] [IsDomain (R ⧸ I)] : RightOre (R ⧸ I) := by
  intro x y hx hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc1, hc2⟩ := exists_mul_mem_span_of_distrib (R := Rᵐᵒᵖ) hd (op x) (op y)
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hc1
  obtain ⟨p', hp'⟩ := Ideal.mem_span_singleton'.mp hc2
  -- `y * unop c = x * unop p`, `x * (1 - unop c) = y * unop p'`
  have e1 : y * unop c = x * unop p := by have := congrArg unop hp; simpa using this.symm
  have e2 : x * (1 - unop c) = y * unop p' := by have := congrArg unop hp'; simpa using this.symm
  set mk := Ideal.Quotient.mk I
  by_cases hyc : mk y * mk (unop c) = 0
  · have hc0 : mk (unop c) = 0 := (mul_eq_zero.mp hyc).resolve_left hy
    refine ⟨1, mk (unop p'), ?_, ?_⟩
    · rw [mul_one, ← map_mul, ← e2, map_mul, map_sub, map_one, hc0, sub_zero, mul_one]
    · rw [mul_one]; exact hx
  · refine ⟨mk (unop p), mk (unop c), ?_, ?_⟩
    · rw [← map_mul, ← map_mul, e1]
    · rw [← map_mul, ← e1, map_mul]; exact hyc

end Reduced

/-- **A left Noetherian left distributive domain with the right Ore condition is right duo**:
`r a ∈ a D` (Tuganbaev 9.16 (1)⟹(5), domain case, left-handed). -/
theorem exists_mul_eq_of_domain {D : Type u} [Ring D] [IsDomain D] (hN : IsNoetherianRing D)
    (hd : P_104.left D) (hro : RightOre D) (a r : D) : ∃ x : D, r * a = a * x := by
  let _ : OreSet D⁰ := (nonempty_oreSet_of_distrib hd).some
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  set q : Qt D := (ι a)⁻¹ * ι (r * a)
  let K : Ideal D :=
    { carrier := {s | ∃ x : D, ι s * q = ι x}
      add_mem' := by
        rintro s s' ⟨x, hx⟩ ⟨x', hx'⟩
        exact ⟨x + x', by rw [map_add, add_mul, hx, hx', map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c s ⟨x, hx⟩
        exact ⟨c * x, by rw [smul_eq_mul, map_mul, mul_assoc, hx, map_mul]⟩ }
  have hK : K = ⊤ := by
    by_contra hK
    obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal K hK
    have hG := good_of_distrib hd hM
    obtain ⟨W, hW⟩ := loc_duo hN hd hro hG (ιA hG a) (ιA hG r)
    have h : ι r * ι a = ι a * (W : Qt D) := by simpa using congrArg Subtype.val hW
    have hWq : (W : Qt D) = q := by
      change (W : Qt D) = (ι a)⁻¹ * ι (r * a)
      rw [map_mul, h, ← mul_assoc, inv_mul_cancel₀ (ι_ne_zero ha), one_mul]
    obtain ⟨s, x, hs, hsx⟩ := W.property
    exact hs (hKM ⟨x, hWq ▸ hsx⟩)
  obtain ⟨x, hx⟩ : (1 : D) ∈ K := hK ▸ Submodule.mem_top
  refine ⟨x, ι_injective ?_⟩
  rw [map_one, one_mul] at hx
  rw [map_mul ι a x, ← hx, ← mul_assoc, mul_inv_cancel₀ (ι_ne_zero ha), one_mul]

section Glue

/-- Chinese remainder elements for two-sided ideals comaximal with `I`. -/
theorem exists_crt {R : Type u} [Ring R] {I : Ideal R} (𝓙 : Finset (Ideal R))
    (htwo : ∀ J ∈ 𝓙, J.IsTwoSided) (hco : ∀ J ∈ 𝓙, I ⊔ J = ⊤) :
    ∃ e : R, (∀ J ∈ 𝓙, e ∈ J) ∧ 1 - e ∈ I := by
  classical
  induction 𝓙 using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert J 𝓙 hJ ih =>
    obtain ⟨e', he'1, he'2⟩ := ih (fun J' h => htwo J' (Finset.mem_insert_of_mem h))
      (fun J' h => hco J' (Finset.mem_insert_of_mem h))
    have h1 : (1 : R) ∈ I ⊔ J := (hco J (Finset.mem_insert_self J 𝓙)) ▸ Submodule.mem_top
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp h1
    refine ⟨e' * q, fun J' hJ' => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hJ' with rfl | hJ'
      · exact J'.mul_mem_left _ hq
      · have := htwo J' (Finset.mem_insert_of_mem hJ')
        exact Ideal.mul_mem_right q J' (he'1 J' hJ')
    · have hq' : q = 1 - p := by rw [← hpq]; abel
      have : 1 - e' * q = (1 - e') + e' * p := by rw [hq']; noncomm_ring
      rw [this]; exact I.add_mem he'2 (I.mul_mem_left _ hp)

variable {R : Type u} [Ring R] [IsReduced R]

/-- One element outside `M` kills all of `H` (left Noetherian). -/
theorem exists_annihilator_H (hN : IsNoetherianRing R) {M : Ideal R} (hG : Good M) :
    ∃ t, t ∉ M ∧ ∀ z ∈ H hG, t * z = 0 := by
  classical
  obtain ⟨G, hGsp⟩ := (IsNoetherian.noetherian (H hG) : (H hG).FG)
  have key : ∀ F : Finset R, (F : Set R) ⊆ H hG → ∃ t, t ∉ M ∧ ∀ g ∈ F, t * g = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨1, hG.one, by simp⟩
    | insert g F hg ih =>
      intro hF
      obtain ⟨t, ht, htF⟩ := ih (fun z hz => hF (Finset.mem_insert_of_mem hz))
      obtain ⟨t', ht', ht'g⟩ := hF (Finset.mem_insert_self g F)
      refine ⟨t' * t, hG.mul ht' ht, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact mul_mul_eq_zero ht'g t
      · rw [mul_assoc, htF z hz, mul_zero]
  obtain ⟨t, ht, htG⟩ := key G (fun z hz => hGsp ▸ Submodule.subset_span hz)
  refine ⟨t, ht, fun z hz => ?_⟩
  rw [← hGsp] at hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact htG y hy
  | zero => exact mul_zero t
  | add y z _ _ hy hz => rw [mul_add, hy, hz, add_zero]
  | smul c y _ hy => rw [smul_eq_mul, ← mul_assoc]; exact mul_mul_eq_zero hy c

/-- If `H_M ⊆ M'` then `H_M = H_{M'}` (each is the unique minimal prime below its ideal). -/
theorem H_eq_of_le (hd : P_104.left R) {M M' : Ideal R} (hG : Good M) (hG' : Good M')
    (h : H hG ≤ M') : H hG = H hG' := by
  have h1 : H hG' ≤ H hG := by
    rintro z ⟨t, ht, htz⟩
    have htH : t ∉ H hG := fun h' => ht (h h')
    exact (H_prime hd hG (htz ▸ (H hG).zero_mem)).resolve_left htH
  refine le_antisymm ?_ h1
  rintro z ⟨t, ht, htz⟩
  have htH : t ∉ H hG' := fun h' => ht (H_le hG (h1 h'))
  exact (H_prime hd hG' (htz ▸ (H hG').zero_mem)).resolve_left htH

/-- Distinct `H_M` are comaximal. -/
theorem H_sup_eq_top (hd : P_104.left R) {M M' : Ideal R} (hM : M.IsMaximal)
    (hM' : M'.IsMaximal) (hne : H (good_of_distrib hd hM) ≠ H (good_of_distrib hd hM')) :
    H (good_of_distrib hd hM) ⊔ H (good_of_distrib hd hM') = ⊤ := by
  by_contra hne'
  obtain ⟨M'', hM'', hle⟩ := Ideal.exists_le_maximal _ hne'
  have hG'' := good_of_distrib hd hM''
  exact hne ((H_eq_of_le hd _ hG'' (le_sup_left.trans hle)).trans
    (H_eq_of_le hd _ hG'' (le_sup_right.trans hle)).symm)

/-- **A reduced left Noetherian left distributive ring whose domains `R ⧸ H_M` are right Ore is
right duo** (Tuganbaev 9.16 (1)⟹(5), left-handed): each `R ⧸ H_M` is right duo by
`exists_mul_eq_of_domain`; finitely many `H_M` have zero intersection (left Noetherian), distinct
ones are comaximal, and the Chinese remainder theorem glues the local solutions. -/
theorem exists_mul_eq_of_reduced (hN : IsNoetherianRing R) (hd : P_104.left R)
    (hro : ∀ (M : Ideal R) (hM : M.IsMaximal), RightOre (R ⧸ H (good_of_distrib hd hM)))
    (a r : R) : ∃ x : R, r * a = a * x := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nonempty {M : Ideal R // M.IsMaximal} :=
    let ⟨M, hM⟩ := Ideal.exists_maximal R; ⟨⟨M, hM⟩⟩
  have hloc : ∀ (M : Ideal R) (hM : M.IsMaximal),
      ∃ w : R, r * a - a * w ∈ H (good_of_distrib hd hM) := by
    intro M hM
    have := isDomain_quot hd (good_of_distrib hd hM)
    have hN' : IsNoetherianRing (R ⧸ H (good_of_distrib hd hM)) :=
      isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    obtain ⟨x, hx⟩ := exists_mul_eq_of_domain hN' (distrib_quot hd _) (hro M hM)
      (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ r)
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨w, (Ideal.Quotient.eq_zero_iff_mem).mp ?_⟩
    rw [map_sub, map_mul, map_mul, hx, sub_self]
  have hann : ∀ m : {M : Ideal R // M.IsMaximal},
      ∃ t, t ∉ m.val ∧ ∀ z ∈ H (good_of_distrib hd m.property), t * z = 0 :=
    fun m => exists_annihilator_H hN _
  choose t ht htH using hann
  obtain ⟨F, hFsub, hFspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range t)).mp
    (IsNoetherian.noetherian (R := R) (M := R) _)
  have hFm : ∀ g ∈ F, ∃ m : {M : Ideal R // M.IsMaximal}, t m = g := fun g hg => hFsub hg
  choose! mF hmF using hFm
  set 𝓘 : Finset (Ideal R) := F.image (fun g => H (good_of_distrib hd (mF g).property)) with h𝓘
  have hzero : ∀ z : R, (∀ I ∈ 𝓘, z ∈ I) → z = 0 := by
    intro z hz
    have hgz : ∀ g ∈ F, g * z = 0 := fun g hg => by
      have := htH (mF g) z (hz _ (Finset.mem_image_of_mem _ hg)); rwa [hmF g hg] at this
    have hspan : ∀ y ∈ Submodule.span R (F : Set R), y * z = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hgz y hy
      | zero => exact zero_mul z
      | add y y' _ _ h1 h2 => rw [add_mul, h1, h2, add_zero]
      | smul c y _ h1 => rw [smul_eq_mul, mul_assoc, h1, mul_zero]
    have htz : ∀ m, t m * z = 0 := fun m =>
      hspan _ (hFspan ▸ Submodule.subset_span (Set.mem_range_self m))
    by_contra hz0
    let L : Ideal R := Submodule.comap (LinearMap.mulRight R z) ⊥
    have hL : L ≠ ⊤ := fun h => hz0 (by
      have : (1 : R) ∈ L := h ▸ Submodule.mem_top
      simpa [L] using this)
    obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
    exact ht ⟨M, hM⟩ (hLM (by simpa [L] using htz ⟨M, hM⟩))
  have hmem : ∀ I ∈ 𝓘, ∃ m : {M : Ideal R // M.IsMaximal}, I = H (good_of_distrib hd m.property) := by
    intro I hI
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨mF g, rfl⟩
  have hw : ∀ I ∈ 𝓘, ∃ w : R, r * a - a * w ∈ I := by
    intro I hI
    obtain ⟨m, rfl⟩ := hmem I hI
    exact hloc m.val m.property
  choose! w hwI using hw
  have hcrt : ∀ I ∈ 𝓘, ∃ e : R, (∀ J ∈ 𝓘.erase I, e ∈ J) ∧ 1 - e ∈ I := by
    intro I hI
    obtain ⟨m, rfl⟩ := hmem I hI
    refine exists_crt _ (fun J hJ => ?_) (fun J hJ => ?_)
    · obtain ⟨m', rfl⟩ := hmem J (Finset.mem_of_mem_erase hJ); infer_instance
    · have hne := Finset.ne_of_mem_erase hJ
      obtain ⟨m', rfl⟩ := hmem J (Finset.mem_of_mem_erase hJ)
      exact H_sup_eq_top hd m.property m'.property hne.symm
  choose! e he1 he2 using hcrt
  refine ⟨∑ I ∈ 𝓘, w I * e I, ?_⟩
  rw [← sub_eq_zero]
  apply hzero
  intro J hJ
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hJ]
  have : r * a - (a * (w J * e J) + ∑ I ∈ 𝓘.erase J, a * (w I * e I)) =
      (r * a - a * w J) + a * w J * (1 - e J) - ∑ I ∈ 𝓘.erase J, a * w I * e I := by
    simp only [mul_assoc]; noncomm_ring
  rw [this]
  refine J.sub_mem (J.add_mem (hwI J hJ) (J.mul_mem_left _ (he2 J hJ))) (J.sum_mem fun I hI => ?_)
  exact J.mul_mem_left _ (he1 I (Finset.mem_of_mem_erase hI) J
    (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hI).symm, hJ⟩))

end Glue

section Entries

variable {R : Type u} [Ring R]

/-- Left Noetherian ⟹ ACC on left annihilators. -/
theorem P_89_left_of_noetherian (hN : IsNoetherianRing R) : P_89.left R := by
  intro f hf hmono
  choose X hX using hf
  let g : ℕ →o Ideal R :=
    { toFun := fun n =>
        { carrier := f n
          add_mem' := fun {a b} ha hb => by
            rw [hX n] at ha hb ⊢; intro x hx; rw [add_mul, ha x hx, hb x hx, add_zero]
          zero_mem' := by rw [hX n]; intro x _; exact zero_mul x
          smul_mem' := fun c a ha => by
            rw [hX n] at ha ⊢; intro x hx; rw [smul_eq_mul, mul_assoc, ha x hx, mul_zero] }
      monotone' := monotone_nat_of_le_succ fun n => hmono n }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN g
  refine ⟨n, fun z hz => ?_⟩
  have : z ∈ g (n + 1) := hz
  rw [← hn (n + 1) (Nat.le_succ n)] at this
  exact this

/-- Right duo + left Noetherian ⟹ right Noetherian (right ideals are left ideals). -/
theorem noetherian_op_of_rightDuo (hN : IsNoetherianRing R)
    (hduo : ∀ a r : R, ∃ x : R, r * a = a * x) : IsNoetherianRing Rᵐᵒᵖ := by
  let φ : Ideal Rᵐᵒᵖ →o Ideal R :=
    { toFun := fun I =>
        { carrier := {x | op x ∈ I}
          add_mem' := fun {a b} ha hb => by
            change op (a + b) ∈ I; rw [op_add]; exact I.add_mem ha hb
          zero_mem' := by change op (0 : R) ∈ I; rw [op_zero]; exact I.zero_mem
          smul_mem' := fun c x hx => by
            obtain ⟨y, hy⟩ := hduo x c
            change op (c * x) ∈ I
            rw [hy, op_mul]; exact I.smul_mem (op y) hx }
      monotone' := fun I J h x hx => h hx }
  have hinj : Function.Injective φ := fun I J h => by
    ext z
    exact SetLike.ext_iff.mp h (unop z)
  refine monotone_stabilizes_iff_noetherian.mp fun f => ?_
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN (φ.comp f)
  exact ⟨n, fun m hm => hinj (hn m hm)⟩

/-- Semiprime + left Noetherian + left distributive ⟹ reduced (`T_100190`, `T_224`). -/
theorem isReduced_of_noetherian (h11 : P_11 R) (hN : IsNoetherianRing R) (hd : P_104.left R) :
    IsReduced R := by
  have h89 : P_89.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp (P_89_left_of_noetherian hN)
  have h73 : P_73.left R := (RingProperty.left_iff_right_op R).mpr
    (T_100190 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_11).mp h11, h89⟩).2
  exact (T_224.mp ⟨hd, h73⟩).2

/-- A family of elements whose finite combinations vanish termwise spans an independent family. -/
theorem iSupIndep_span_of {T : Type*} [Ring T] (e : ℕ → T)
    (h : ∀ l : ℕ →₀ T, (l.sum fun i c => c * e i) = 0 → ∀ i, l i * e i = 0) :
    iSupIndep (fun i => T ∙ e i) := by
  classical
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro z hz hz'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hle : (⨆ (j) (_ : j ≠ i), T ∙ e j) ≤ Submodule.span T (e '' {j | j ≠ i}) :=
    iSup₂_le fun j hj => Submodule.span_mono (by
      rw [Set.singleton_subset_iff]; exact ⟨j, hj, rfl⟩)
  obtain ⟨l, hl, hlz⟩ := (Finsupp.mem_span_image_iff_linearCombination T).mp (hle hz')
  have hli : l i = 0 := by
    by_contra h'
    exact (hl (Finsupp.mem_support_iff.mpr h')) rfl
  have hsum := h (l - Finsupp.single i c) (by
    have := congrArg (· - c • e i) hlz
    simp only [sub_self, Finsupp.linearCombination_apply] at this
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (zero_mul _)]
    simpa [smul_eq_mul] using this.symm.symm) i
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hli, zero_sub,
    neg_mul, neg_eq_zero] at hsum
  rw [smul_eq_mul, hsum]

/-- The right Ore condition of `R ⧸ H_M` from finite right uniform dimension of `R`: if it fails
for `x̄, ȳ`, Lam's family `x̄ⁱ ȳ` is independent in `R ⧸ H_M`, and multiplying by the element `t`
with `H_M = {z | t z = 0}` carries it to an independent family `t xⁱ y R` of right ideals. -/
theorem rightOre_quot_of_findim [IsReduced R] (hN : IsNoetherianRing R) (hd : P_104.left R)
    (hu : P_85.right R) {M : Ideal R} (hM : M.IsMaximal) :
    RightOre (R ⧸ H (good_of_distrib hd hM)) := by
  classical
  set hG := good_of_distrib hd hM
  have := isDomain_quot hd hG
  obtain ⟨t, ht, htH⟩ := exists_annihilator_H hN hG
  set mk := Ideal.Quotient.mk (H hG)
  have hker : ∀ z : R, t * z = 0 ↔ mk z = 0 := fun z =>
    ⟨fun h => (Ideal.Quotient.eq_zero_iff_mem).mpr ⟨t, ht, h⟩,
     fun h => htH z ((Ideal.Quotient.eq_zero_iff_mem).mp h)⟩
  intro X Y hX hY
  by_contra hcon
  push Not at hcon
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective X
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective Y
  have hlin := linearIndependent_of_ne_common_left_multiple (T := (R ⧸ H hG)ᵐᵒᵖ)
    (a := op (mk x)) (b := op (mk y)) (by simpa using hX) (by simpa using hY) (by
      intro p q hpq
      have h1 : mk x * unop p = mk y * unop q := by
        have := congrArg unop hpq; simpa using this
      have h2 := hcon _ _ h1
      apply MulOpposite.unop_injective
      simp only [unop_mul, unop_op, unop_zero]
      rw [← h1, h2])
  apply hu
  refine ⟨fun n => Rᵐᵒᵖ ∙ op (t * (x ^ n * y)), fun n => ?_, iSupIndep_span_of _ fun l hl i => ?_⟩
  · rw [ne_eq, Submodule.span_singleton_eq_bot, op_eq_zero_iff, hker, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hX) hY
  · have h1 : t * (∑ j ∈ l.support, x ^ j * y * unop (l j)) = 0 := by
      have := congrArg unop hl
      rw [Finsupp.sum, Finset.unop_sum] at this
      simp only [unop_mul, unop_op, unop_zero] at this
      rw [Finset.mul_sum]; simpa [mul_assoc] using this
    have h2 : ∑ j ∈ l.support, op (mk (unop (l j))) • (op (mk y) * op (mk x) ^ j) = 0 := by
      have := (hker _).mp h1
      rw [map_sum] at this
      apply MulOpposite.unop_injective
      rw [Finset.unop_sum]
      simp only [smul_eq_mul, unop_mul, unop_op, unop_pow, unop_zero]
      simpa [mul_assoc, map_mul, map_pow] using this
    by_cases hi : i ∈ l.support
    · have hLi := linearIndependent_iff'.mp hlin l.support _ h2 i hi
      have hLi' : unop (l i) ∈ H hG := (Ideal.Quotient.eq_zero_iff_mem).mp (by simpa using hLi)
      have h3 : t * (x ^ i * y * unop (l i)) = 0 := htH _ ((H hG).mul_mem_left _ hLi')
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using h3
    · rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

/-- `r a ∈ a R` for all `a, r` is right duo. -/
theorem P_84_right_of_exists (hduo : ∀ a r : R, ∃ x : R, r * a = a * x) : P_84.right R := by
  intro I
  refine ⟨fun {z} c hz => ?_⟩
  obtain ⟨y, hy⟩ := hduo (unop z) (unop c)
  have : z * c = op y * z := by
    apply MulOpposite.unop_injective; simp [hy]
  rw [this]; exact I.smul_mem _ hz

/-- **Semiprime, distributive on both sides, left Noetherian ⟹ right duo** (Tuganbaev 9.16). -/
theorem P_84_right_of_noetherian (h11 : P_11 R) (hdl : P_104.left R) (hdr : P_104.right R)
    (hN : P_64.left R) : P_84.right R := by
  have := isReduced_of_noetherian h11 hN hdl
  exact P_84_right_of_exists (exists_mul_eq_of_reduced hN hdl (fun M hM => by
    have := isDomain_quot hdl (good_of_distrib hdl hM)
    exact rightOre_quot_of_distrib_right hdr _))

/-- **T_100264, left-handed core**: semiprime, distributive on both sides and left Noetherian ⟹ right
Noetherian (the ring is right duo, so right ideals are left ideals). -/
theorem P_64_right_of_left (h11 : P_11 R) (hdl : P_104.left R) (hdr : P_104.right R)
    (hN : P_64.left R) : P_64.right R := by
  have := isReduced_of_noetherian h11 hN hdl
  have hduo := exists_mul_eq_of_reduced hN hdl (fun M hM => by
    have := isDomain_quot hdl (good_of_distrib hdl hM)
    exact rightOre_quot_of_distrib_right hdr _)
  exact noetherian_op_of_rightDuo hN hduo

/-- **T_100307, left-handed core**: semiprime, left Noetherian, left distributive, finite right
uniform dimension ⟹ right distributive (via right duo and `P_104_left_of_P_84_left_of_P_104_right`
mirrored). -/
theorem P_104_right_of_findim (h11 : P_11 R) (hN : P_64.left R) (hd : P_104.left R)
    (hu : P_85.right R) : P_104.right R := by
  have := isReduced_of_noetherian h11 hN hd
  have hduo := exists_mul_eq_of_reduced hN hd (fun M hM => rightOre_quot_of_findim hN hd hu hM)
  have hduo' : P_84.left Rᵐᵒᵖ := P_84_right_of_exists hduo
  exact DistributiveQuasiDuo.P_104_left_of_P_84_left_of_P_104_right (R := Rᵐᵒᵖ) hduo'
    ((RingProperty.left_iff_right_op R).mp hd)

/-- Left Noetherian ⟹ finite left uniform dimension. -/
theorem P_85_left_of_noetherian (hN : IsNoetherianRing R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  have := WellFoundedGT.finite_of_iSupIndep hind hne
  exact not_finite ℕ

/-- **T_100307 (⟸), left distributive half**: right Noetherian + left distributive ⟹ finite left
uniform dimension (Tuganbaev 5.14(5), `DistributiveUniform`). -/
theorem P_85_left_of_noetherian_right (hN : P_64.right R) (hd : P_104.left R) : P_85.left R :=
  DistributiveUniform.P_85_left_of_P_90_left hd
    (T_120.mp (P_89_left_of_noetherian (R := Rᵐᵒᵖ) hN))

end Entries

end DistributiveNoetherianDuo

end DartLean
