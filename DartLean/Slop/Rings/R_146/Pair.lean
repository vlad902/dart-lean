module

public import DartLean.Slop.RingProperties.P_166.Def
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-!
# Two independent proper valuation subrings and their intersection

Throughout, `V W` are **proper** valuation subrings of a field `K` with `V + W = K`
(Vámos's *independence*; the hypothesis `R_146.Param.add_eq`).  This file is the valuation theory
behind Facchini's torch ring `RING_000146`
(A. Facchini, *On the structure of torch rings*, Rocky Mountain J. Math. **13** (1983) 423–428,
§1), which quotes it from Gilmer, *Multiplicative ideal theory*, Thm. 22.8 / Ex. 22.6 and
Brandal, *Commutative rings whose finitely generated modules decompose*, Prop. 3.8.  Everything is
proved directly from `V + W = K`:

* `exists_lt_one_one_lt` — some `z` has `w(z) < 1 < v(z)` (`M_W ⊄ V`);
* `exists_sep` — a *separating element* `u` with `v(u) < 1` and `w(1 - u) < 1`;
* `exists_denom` — every `r ∈ V` is `a / s` with `a, s ∈ S = V ∩ W` and `v(s) = 1`
  (so `S` localized at `M_V ∩ S` is `V`);
* `exists_approx` — `S ∩ M_W` is `v`-adically dense in `V`;
* for `S = V ∩ W`: the maximal ideals are exactly `mV = M_V ∩ S` and `mW = M_W ∩ S`
  (`isMaximal_eq`), `S` is **not local**, **Bézout** and **`h`-local**.
-/

namespace DartLean

namespace R_146.Pair

variable {K : Type*} [Field K]

/-- `V + W = K`. -/
def SumTop (V W : ValuationSubring K) : Prop := ∀ x : K, ∃ a ∈ V, ∃ b ∈ W, x = a + b

theorem SumTop.symm {V W : ValuationSubring K} (h : SumTop V W) : SumTop W V := fun x => by
  obtain ⟨a, ha, b, hb, rfl⟩ := h x
  exact ⟨b, hb, a, ha, add_comm a b⟩

section Valuation

variable {V W : ValuationSubring K}

theorem exists_notMem (hV : V ≠ ⊤) : ∃ x : K, x ∉ V := by
  by_contra h'
  push Not at h'
  exact hV (top_unique fun x _ => h' x)

theorem one_lt_of_notMem {x : K} (hx : x ∉ V) : 1 < V.valuation x := by
  rw [← not_le, V.valuation_le_one_iff]; exact hx

/-- A proper valuation subring has a nonzero element of its maximal ideal. -/
theorem exists_lt_one (hV : V ≠ ⊤) : ∃ m : K, m ≠ 0 ∧ V.valuation m < 1 := by
  obtain ⟨x, hx⟩ := exists_notMem hV
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ V.zero_mem)
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (one_lt_of_notMem hx)

/-- **`M_W ⊄ V`**: some `z` has `w(z) < 1` but `v(z) > 1`.  If instead `M_W ⊆ V`, then for
`m ∈ M_W \ 0` and any `x = (x/m)·m = a m + b m` (`a ∈ V`, `b ∈ W`) we get `x ∈ V`. -/
theorem exists_lt_one_one_lt (hV : V ≠ ⊤) (hW : W ≠ ⊤) (h : SumTop V W) :
    ∃ z : K, W.valuation z < 1 ∧ 1 < V.valuation z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm0, hm⟩ := exists_lt_one hW
  obtain ⟨w, hw⟩ := exists_notMem hV
  obtain ⟨a, ha, b, hb, hab⟩ := h (w / m)
  have hw' : w = a * m + b * m := by rw [← add_mul, ← hab, div_mul_cancel₀ _ hm0]
  apply hw
  rw [← V.valuation_le_one_iff, hw']
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact mul_le_one' ((V.valuation_le_one_iff a).2 ha) (hcon m hm)
  · apply hcon
    rw [map_mul]
    calc W.valuation b * W.valuation m ≤ 1 * W.valuation m :=
          mul_le_mul_left ((W.valuation_le_one_iff b).2 hb) _
      _ < 1 := by rwa [one_mul]

/-- **A separating element**: `v(u) < 1` and `w(1 - u) < 1`. -/
theorem exists_sep (hV : V ≠ ⊤) (hW : W ≠ ⊤) (h : SumTop V W) :
    ∃ u : K, V.valuation u < 1 ∧ W.valuation (1 - u) < 1 := by
  obtain ⟨z, hzW, hzV⟩ := exists_lt_one_one_lt hV hW h
  have h1z : V.valuation (1 + z) = V.valuation z :=
    Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])
  have hz0 : (1 + z) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1z
    rw [← h1z] at hzV
    exact not_lt_of_ge zero_le hzV
  have hW1 : W.valuation (1 + z) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  refine ⟨(1 + z)⁻¹, ?_, ?_⟩
  · rw [map_inv₀, h1z]; exact inv_lt_one_of_one_lt₀ hzV
  · have : 1 - (1 + z)⁻¹ = z * (1 + z)⁻¹ := by field_simp; ring
    rw [this, map_mul, map_inv₀, hW1, inv_one, mul_one]
    exact hzW

/-- `v(1 - u) = 1` when `v(u) < 1`. -/
theorem val_one_sub_eq_one {U : ValuationSubring K} {u : K} (hu : U.valuation u < 1) :
    U.valuation (1 - u) = 1 := by
  rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg, map_one]),
    map_one]

/-- `w(u) = 1` when `w(1 - u) < 1`. -/
theorem val_eq_one_of_one_sub {U : ValuationSubring K} {u : K} (hu : U.valuation (1 - u) < 1) :
    U.valuation u = 1 := by
  have := val_one_sub_eq_one hu
  rwa [sub_sub_cancel] at this

/-- **Denominators**: every `r ∈ V` becomes an element of `V ∩ W` after multiplication by some
`s ∈ V ∩ W` that is a unit of `V`.  (Take `s = (1 + r u)⁻¹` when `r ∉ W`.) -/
theorem exists_denom (hV : V ≠ ⊤) (hW : W ≠ ⊤) (h : SumTop V W) {r : K}
    (hr : V.valuation r ≤ 1) :
    ∃ s : K, V.valuation s = 1 ∧ W.valuation s ≤ 1 ∧ W.valuation (s * r) ≤ 1 := by
  by_cases hrW : W.valuation r ≤ 1
  · exact ⟨1, map_one _, (map_one _).le, by rwa [one_mul]⟩
  push Not at hrW
  obtain ⟨u, huV, huW⟩ := exists_sep hV hW h
  have huW1 : W.valuation u = 1 := val_eq_one_of_one_sub huW
  have hru : V.valuation (r * u) < 1 := by
    rw [map_mul]
    calc V.valuation r * V.valuation u ≤ 1 * V.valuation u := mul_le_mul_left hr _
      _ < 1 := by rwa [one_mul]
  have hV1 : V.valuation (1 + r * u) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hW1 : W.valuation (1 + r * u) = W.valuation r := by
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [map_one, map_mul, huW1, mul_one]), map_mul,
      huW1, mul_one]
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [map_zero] at hrW; exact not_lt_of_ge zero_le hrW
  have hne : W.valuation r ≠ 0 := by rwa [Valuation.ne_zero_iff]
  refine ⟨(1 + r * u)⁻¹, by rw [map_inv₀, hV1, inv_one], ?_, ?_⟩
  · rw [map_inv₀, hW1]; exact (inv_lt_one_of_one_lt₀ hrW).le
  · rw [map_mul, map_inv₀, hW1, inv_mul_cancel₀ hne]

/-- **Approximation**: `S ∩ M_W` is dense in `V`: for `a ∈ V` and `δ ∈ V \ 0` there is `c ∈ V`
with `w(c) < 1` and `v(a - c) ≤ v(δ)`. -/
theorem exists_approx (hV : V ≠ ⊤) (hW : W ≠ ⊤) (h : SumTop V W) {a δ : K}
    (ha : V.valuation a ≤ 1) (hδ0 : δ ≠ 0) (hδ : V.valuation δ ≤ 1) :
    ∃ c : K, V.valuation c ≤ 1 ∧ W.valuation c < 1 ∧ V.valuation (a - c) ≤ V.valuation δ := by
  obtain ⟨s, hsV, hsW, hsδ⟩ := exists_denom hV hW h hδ
  obtain ⟨u, huV, huW⟩ := exists_sep hV hW h
  have huV1 : V.valuation (1 - u) = 1 := val_one_sub_eq_one huV
  set δ' := s * δ * (1 - u) with hδ'
  have hδ'V : V.valuation δ' = V.valuation δ := by
    rw [hδ', map_mul, map_mul, hsV, huV1, one_mul, mul_one]
  have hδ'W : W.valuation δ' < 1 := by
    rw [hδ', map_mul]
    calc W.valuation (s * δ) * W.valuation (1 - u) ≤ 1 * W.valuation (1 - u) :=
          mul_le_mul_left hsδ _
      _ < 1 := by rwa [one_mul]
  have hδ'0 : δ' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hδ'V
    exact hδ0 ((Valuation.zero_iff _).1 hδ'V.symm)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := h (a / δ')
  have hαv := (V.valuation_le_one_iff α).2 hα
  have hβw := (W.valuation_le_one_iff β).2 hβ
  have hac : a - δ' * β = δ' * α := by
    rw [div_eq_iff hδ'0] at hαβ
    linear_combination hαβ
  refine ⟨δ' * β, ?_, ?_, ?_⟩
  · have : δ' * β = a - δ' * α := by rw [← hac]; ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ha ?_)
    rw [map_mul, hδ'V]; exact mul_le_one' hδ hαv
  · rw [map_mul]
    calc W.valuation δ' * W.valuation β ≤ W.valuation δ' * 1 := mul_le_mul_right hβw _
      _ < 1 := by rwa [mul_one]
  · rw [hac, map_mul, hδ'V]
    calc V.valuation δ * V.valuation α ≤ V.valuation δ * 1 := mul_le_mul_right hαv _
      _ = V.valuation δ := mul_one _

/-- The `V`-adic "killing" element: for every `y` there is `t ∈ V ∩ W` with `w(t) = 1` and
`v(t y) < 1`. -/
theorem exists_kill (hV : V ≠ ⊤) (hW : W ≠ ⊤) (h : SumTop V W) (y : K) :
    ∃ t : K, V.valuation t ≤ 1 ∧ W.valuation t = 1 ∧ V.valuation (t * y) < 1 := by
  by_cases hy : V.valuation y < 1
  · exact ⟨1, (map_one _).le, map_one _, by rwa [one_mul]⟩
  push Not at hy
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact not_le_of_gt zero_lt_one hy
  have hyv0 : V.valuation y ≠ 0 := by rwa [Valuation.ne_zero_iff]
  obtain ⟨u, huV, huW⟩ := exists_sep hV hW h
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [sub_zero, map_one] at huW; exact lt_irrefl _ huW
  have hδ : V.valuation (y⁻¹ * u) ≤ 1 := by
    rw [map_mul, map_inv₀]
    calc (V.valuation y)⁻¹ * V.valuation u ≤ 1 * 1 :=
          mul_le_mul' (inv_le_one_of_one_le₀ hy) huV.le
      _ = 1 := one_mul 1
  obtain ⟨c, hcV, hcW, hac⟩ := exists_approx hV hW h (a := 1) (map_one _).le
    (mul_ne_zero (inv_ne_zero hy0) hu0) hδ
  refine ⟨1 - c, ?_, val_one_sub_eq_one hcW, ?_⟩
  · exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le hcV)
  · rw [map_mul]
    calc V.valuation (1 - c) * V.valuation y ≤ V.valuation (y⁻¹ * u) * V.valuation y :=
          mul_le_mul_left hac _
      _ = V.valuation u := by rw [map_mul, map_inv₀]; field_simp
      _ < 1 := huV

end Valuation

/-! ### The intersection `S = V ∩ W` -/

section Inter

variable (V W : ValuationSubring K)

/-- `S = V ∩ W`. -/
abbrev Inter : Subring K := V.toSubring ⊓ W.toSubring

theorem mem_inter {x : K} : x ∈ Inter V W ↔ x ∈ V ∧ x ∈ W := Iff.rfl

theorem val_le_one_left (x : Inter V W) : V.valuation (x : K) ≤ 1 :=
  (V.valuation_le_one_iff _).2 x.property.1

theorem val_le_one_right (x : Inter V W) : W.valuation (x : K) ≤ 1 :=
  (W.valuation_le_one_iff _).2 x.property.2

/-- `M_U ∩ S`, for a valuation subring `U ⊇ S`. -/
def mOf (U : ValuationSubring K) (hU : ∀ x : Inter V W, U.valuation (x : K) ≤ 1) :
    Ideal (Inter V W) where
  carrier := {x | U.valuation (x : K) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change U.valuation ((c : K) * x) < 1
    rw [map_mul]
    calc U.valuation (c : K) * U.valuation (x : K) ≤ 1 * U.valuation (x : K) :=
          mul_le_mul_left (hU c) _
      _ < 1 := by rwa [one_mul]

theorem mem_mOf {U : ValuationSubring K} {hU : ∀ x : Inter V W, U.valuation (x : K) ≤ 1}
    {x : Inter V W} : x ∈ mOf V W U hU ↔ U.valuation (x : K) < 1 := Iff.rfl

/-- `M_V ∩ S`. -/
abbrev mV : Ideal (Inter V W) := mOf V W V (val_le_one_left V W)

/-- `M_W ∩ S`. -/
abbrev mW : Ideal (Inter V W) := mOf V W W (val_le_one_right V W)

variable {V W}

theorem coe_ne_zero_of_val_eq_one {U : ValuationSubring K} {x : K} (h : U.valuation x = 1) :
    x ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem isUnit_of_val_eq_one {x : Inter V W} (h1 : V.valuation (x : K) = 1)
    (h2 : W.valuation (x : K) = 1) : IsUnit x := by
  have hx0 : (x : K) ≠ 0 := coe_ne_zero_of_val_eq_one h1
  have hinv : (x : K)⁻¹ ∈ Inter V W :=
    ⟨(V.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]),
      (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h2, inv_one])⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [hx0]

theorem val_eq_one_of_isUnit {U : ValuationSubring K}
    (hU : ∀ x : Inter V W, U.valuation (x : K) ≤ 1) {x : Inter V W} (hx : IsUnit x) :
    U.valuation (x : K) = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h := congrArg (fun z : Inter V W => U.valuation (z : K)) hy
  simp only [Subring.coe_mul, map_mul, Subring.coe_one, map_one] at h
  refine le_antisymm (hU x) ?_
  by_contra hlt
  push Not at hlt
  have : U.valuation (x : K) * U.valuation (y : K) < 1 :=
    calc U.valuation (x : K) * U.valuation (y : K) ≤ U.valuation (x : K) * 1 :=
          mul_le_mul_right (hU y) _
      _ < 1 := by rwa [mul_one]
  exact absurd h this.ne

section Hyp

variable (hV : V ≠ ⊤) (hW : W ≠ ⊤) (h : SumTop V W)
include hV hW h

/-- The separating element, inside `S`. -/
theorem exists_sep_inter :
    ∃ u : Inter V W, V.valuation (u : K) < 1 ∧ W.valuation (1 - (u : K)) < 1 := by
  obtain ⟨u, huV, huW⟩ := exists_sep hV hW h
  exact ⟨⟨u, (V.valuation_le_one_iff u).1 huV.le,
    (W.valuation_le_one_iff u).1 (val_eq_one_of_one_sub huW).le⟩, huV, huW⟩

/-- Every proper ideal of `S` lies in `mV` or in `mW`. -/
theorem le_mV_or_le_mW (J : Ideal (Inter V W)) (hJ : J ≠ ⊤) : J ≤ mV V W ∨ J ≤ mW V W := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxJ, hxV⟩ := IsConcreteLE.not_le_iff_exists.1 hcon.1
  obtain ⟨y, hyJ, hyW⟩ := IsConcreteLE.not_le_iff_exists.1 hcon.2
  obtain ⟨u, huV, huW⟩ := exists_sep_inter hV hW h
  rw [mem_mOf, not_lt] at hxV hyW
  have hx1 : V.valuation (x : K) = 1 := le_antisymm (val_le_one_left V W x) hxV
  have hy1 : W.valuation (y : K) = 1 := le_antisymm (val_le_one_right V W y) hyW
  have hw : x * (1 - u) + y * u ∈ J := J.add_mem (J.mul_mem_right _ hxJ) (J.mul_mem_right _ hyJ)
  have huV1 := val_one_sub_eq_one huV
  have huW1 := val_eq_one_of_one_sub huW
  refine hJ (J.eq_top_of_isUnit_mem hw (isUnit_of_val_eq_one ?_ ?_))
  · push_cast
    have hlt : V.valuation ((y : K) * u) < V.valuation ((x : K) * (1 - u)) := by
      rw [map_mul, map_mul, hx1, huV1, mul_one]
      calc V.valuation (y : K) * V.valuation (u : K) ≤ 1 * V.valuation (u : K) :=
            mul_le_mul_left (val_le_one_left V W y) _
        _ < 1 := by rwa [one_mul]
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hx1, huV1, mul_one]
  · push_cast
    have hlt : W.valuation ((x : K) * (1 - u)) < W.valuation ((y : K) * u) := by
      rw [map_mul, map_mul, hy1, huW1, mul_one]
      calc W.valuation (x : K) * W.valuation (1 - (u : K)) ≤ 1 * W.valuation (1 - (u : K)) :=
            mul_le_mul_left (val_le_one_right V W x) _
        _ < 1 := by rwa [one_mul]
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_mul, hy1, huW1, mul_one]

omit hV hW h in
theorem mOf_ne_top {U : ValuationSubring K} {hU : ∀ x : Inter V W, U.valuation (x : K) ≤ 1} :
    mOf V W U hU ≠ ⊤ := by
  intro htop
  have : (1 : Inter V W) ∈ mOf V W U hU := htop ▸ Submodule.mem_top
  rw [mem_mOf] at this
  simp at this

theorem not_mV_le_mW : ¬ mV V W ≤ mW V W := by
  obtain ⟨u, huV, huW⟩ := exists_sep_inter hV hW h
  intro hle
  have : W.valuation (u : K) < 1 := hle (show u ∈ mV V W from huV)
  rw [val_eq_one_of_one_sub huW] at this
  exact lt_irrefl _ this

theorem not_mW_le_mV : ¬ mW V W ≤ mV V W := by
  obtain ⟨u, huV, huW⟩ := exists_sep_inter hV hW h
  intro hle
  have h1 : (1 - u) ∈ mW V W := by rw [mem_mOf]; push_cast; exact huW
  have := hle h1
  rw [mem_mOf] at this
  push_cast at this
  rw [val_one_sub_eq_one huV] at this
  exact lt_irrefl _ this

theorem mV_isMaximal : (mV V W).IsMaximal := by
  refine ⟨⟨mOf_ne_top, fun J hlt => ?_⟩⟩
  by_contra hJ
  rcases le_mV_or_le_mW hV hW h J hJ with hle | hle
  · exact hlt.not_ge hle
  · exact not_mV_le_mW hV hW h (hlt.le.trans hle)

theorem mW_isMaximal : (mW V W).IsMaximal := by
  refine ⟨⟨mOf_ne_top, fun J hlt => ?_⟩⟩
  by_contra hJ
  rcases le_mV_or_le_mW hV hW h J hJ with hle | hle
  · exact not_mW_le_mV hV hW h (hlt.le.trans hle)
  · exact hlt.not_ge hle

/-- **The maximal ideals of `S = V ∩ W` are exactly `mV` and `mW`.** -/
theorem isMaximal_eq {J : Ideal (Inter V W)} (hJ : J.IsMaximal) : J = mV V W ∨ J = mW V W := by
  rcases le_mV_or_le_mW hV hW h J hJ.ne_top with hle | hle
  · exact Or.inl (hJ.eq_of_le mOf_ne_top hle)
  · exact Or.inr (hJ.eq_of_le mOf_ne_top hle)

/-- **`S` is not local.** -/
theorem not_isLocalRing : ¬ IsLocalRing (Inter V W) := by
  intro hloc
  obtain ⟨u, huV, huW⟩ := exists_sep_inter hV hW h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self u with hu | hu
  · have := val_eq_one_of_isUnit (val_le_one_left V W) hu
    rw [this] at huV; exact lt_irrefl _ huV
  · have := val_eq_one_of_isUnit (val_le_one_right V W) hu
    push_cast at this
    rw [this] at huW; exact lt_irrefl _ huW

omit hV hW h in
/-- `v(x (1 - t) + y t) = v(x)` when `v(t) < 1` and `v(y) ≤ v(x)`. -/
theorem val_mix {U : ValuationSubring K} {x y t : K} (ht : U.valuation t < 1)
    (hxy : U.valuation y ≤ U.valuation x) :
    U.valuation (x * (1 - t) + y * t) = U.valuation x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hxy
    subst hxy; simp
  have hvx : 0 < U.valuation x := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hx0
  have hlt : U.valuation (y * t) < U.valuation (x * (1 - t)) := by
    rw [map_mul, map_mul, val_one_sub_eq_one ht, mul_one]
    calc U.valuation y * U.valuation t ≤ U.valuation x * U.valuation t :=
          mul_le_mul_left hxy _
      _ < U.valuation x * 1 := mul_lt_mul_of_pos_left ht hvx
      _ = U.valuation x := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, val_one_sub_eq_one ht, mul_one]

theorem exists_gcd_aux (a b a₁ a₂ : Inter V W) (h₁ : a₁ = a ∨ a₁ = b) (h₂ : a₂ = a ∨ a₂ = b)
    (hv : V.valuation (a₁ : K) = max (V.valuation (a : K)) (V.valuation (b : K)))
    (hw : W.valuation (a₂ : K) = max (W.valuation (a : K)) (W.valuation (b : K))) :
    ∃ d : Inter V W, d ∈ Ideal.span {a, b} ∧
      V.valuation (d : K) = max (V.valuation (a : K)) (V.valuation (b : K)) ∧
      W.valuation (d : K) = max (W.valuation (a : K)) (W.valuation (b : K)) := by
  obtain ⟨u, huV, huW⟩ := exists_sep_inter hV hW h
  have hmem : ∀ c : Inter V W, c = a ∨ c = b → c ∈ Ideal.span ({a, b} : Set (Inter V W)) := by
    rintro c (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hle₁ : V.valuation (a₂ : K) ≤ V.valuation (a₁ : K) := by
    rw [hv]; rcases h₂ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hle₂ : W.valuation (a₁ : K) ≤ W.valuation (a₂ : K) := by
    rw [hw]; rcases h₁ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨a₁ * (1 - u) + a₂ * u,
    Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hmem _ h₁)) (Ideal.mul_mem_right _ _ (hmem _ h₂)),
    ?_, ?_⟩
  · push_cast
    rw [val_mix huV hle₁, hv]
  · push_cast
    have : (a₁ : K) * (1 - u) + a₂ * u = a₂ * (1 - (1 - u)) + a₁ * (1 - u) := by ring
    rw [this, val_mix huW hle₂, hw]

/-- A "gcd" of `a, b` in `S`, with the right valuations at both places. -/
theorem exists_gcd (a b : Inter V W) :
    ∃ d : Inter V W, d ∈ Ideal.span {a, b} ∧
      V.valuation (d : K) = max (V.valuation (a : K)) (V.valuation (b : K)) ∧
      W.valuation (d : K) = max (W.valuation (a : K)) (W.valuation (b : K)) := by
  rcases le_total (V.valuation (b : K)) (V.valuation (a : K)) with hv | hv <;>
  rcases le_total (W.valuation (b : K)) (W.valuation (a : K)) with hw | hw
  · exact exists_gcd_aux hV hW h a b a a (Or.inl rfl) (Or.inl rfl) (max_eq_left hv).symm
      (max_eq_left hw).symm
  · exact exists_gcd_aux hV hW h a b a b (Or.inl rfl) (Or.inr rfl) (max_eq_left hv).symm
      (max_eq_right hw).symm
  · exact exists_gcd_aux hV hW h a b b a (Or.inr rfl) (Or.inl rfl) (max_eq_right hv).symm
      (max_eq_left hw).symm
  · exact exists_gcd_aux hV hW h a b b b (Or.inr rfl) (Or.inr rfl) (max_eq_right hv).symm
      (max_eq_right hw).symm

/-- **`S = V ∩ W` is Bézout.** -/
theorem isBezout : IsBezout (Inter V W) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨d, hd, hdv, hdw⟩ := exists_gcd hV hW h a b
  refine ⟨d, le_antisymm ?_ (by
    rw [Submodule.span_singleton_le_iff_mem]; exact hd)⟩
  rw [Ideal.span_le]
  have key : ∀ c : Inter V W, V.valuation (c : K) ≤ V.valuation (d : K) →
      W.valuation (c : K) ≤ W.valuation (d : K) → c ∈ Ideal.span {d} := by
    intro c hcv hcw
    rw [Ideal.mem_span_singleton']
    rcases eq_or_ne (d : K) 0 with hd0 | hd0
    · rw [hd0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hcv
      exact ⟨0, Subtype.ext (by simp [hcv])⟩
    have hvd : V.valuation (d : K) ≠ 0 := by rwa [Valuation.ne_zero_iff]
    have hwd : W.valuation (d : K) ≠ 0 := by rwa [Valuation.ne_zero_iff]
    refine ⟨⟨(c : K) / d, (V.valuation_le_one_iff _).1 ?_, (W.valuation_le_one_iff _).1 ?_⟩,
      Subtype.ext ?_⟩
    · rw [map_div₀]; exact div_le_one_of_le₀ hcv zero_le
    · rw [map_div₀]; exact div_le_one_of_le₀ hcw zero_le
    · push_cast; field_simp
  intro c hc
  rcases hc with rfl | rfl
  · exact key _ (hdv ▸ le_max_left _ _) (hdw ▸ le_max_left _ _)
  · exact key _ (hdv ▸ le_max_right _ _) (hdw ▸ le_max_right _ _)

/-- A nonzero prime of `S` is not contained in both maximal ideals: otherwise, for `x ∈ P \ 0`
write `x⁻¹ = α + β` (`α ∈ V`, `β ∈ W`), clear denominators by `s₁, s₂ ∈ S` with `v(s₁) = 1`,
`w(s₂) = 1`; then `s₁ s₂ = x · (s₁ s₂ x⁻¹) ∈ P` with `s₁ s₂ x⁻¹ ∈ S`. -/
theorem not_le_mV_and_le_mW {P : Ideal (Inter V W)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ¬ (P ≤ mV V W ∧ P ≤ mW V W) := by
  rintro ⟨h1, h2⟩
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hx0' : (x : K) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := h (x : K)⁻¹
  obtain ⟨s₁, hs₁V, hs₁W, hs₁α⟩ := exists_denom hV hW h ((V.valuation_le_one_iff α).2 hα)
  obtain ⟨s₂, hs₂W, hs₂V, hs₂β⟩ := exists_denom hW hV h.symm ((W.valuation_le_one_iff β).2 hβ)
  have hαv := (V.valuation_le_one_iff α).2 hα
  have hβw := (W.valuation_le_one_iff β).2 hβ
  have he : s₁ * s₂ * (x : K)⁻¹ = s₂ * (s₁ * α) + s₁ * (s₂ * β) := by rw [hαβ]; ring
  have hs₁S : s₁ ∈ Inter V W := ⟨(V.valuation_le_one_iff _).1 hs₁V.le, (W.valuation_le_one_iff _).1 hs₁W⟩
  have hs₂S : s₂ ∈ Inter V W := ⟨(V.valuation_le_one_iff _).1 hs₂V, (W.valuation_le_one_iff _).1 hs₂W.le⟩
  have heS : s₁ * s₂ * (x : K)⁻¹ ∈ Inter V W := by
    rw [he]
    refine ⟨(V.valuation_le_one_iff _).1 ?_, (W.valuation_le_one_iff _).1 ?_⟩
    · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, hs₁V, one_mul]; exact mul_le_one' hs₂V hαv
      · rw [map_mul, map_mul, hs₁V, one_mul]; exact hs₂β
    · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hs₂W, one_mul]; exact hs₁α
      · rw [map_mul, map_mul, hs₂W, one_mul]; exact mul_le_one' hs₁W hβw
  have hmem : (⟨s₁, hs₁S⟩ : Inter V W) * ⟨s₂, hs₂S⟩ ∈ P := by
    have : (⟨s₁, hs₁S⟩ : Inter V W) * ⟨s₂, hs₂S⟩ = x * ⟨_, heS⟩ := by
      apply Subtype.ext; push_cast; field_simp
    rw [this]; exact P.mul_mem_right _ hxP
  rcases hP.mem_or_mem hmem with h' | h'
  · have := h1 h'; rw [mem_mOf] at this
    change V.valuation s₁ < 1 at this
    rw [hs₁V] at this; exact lt_irrefl _ this
  · have := h2 h'; rw [mem_mOf] at this
    change W.valuation s₂ < 1 at this
    rw [hs₂W] at this; exact lt_irrefl _ this

/-- **`S = V ∩ W` is `h`-local.** -/
theorem isHLocal : IsHLocal (Inter V W) := by
  refine ⟨fun I _ _ => ?_, fun P hP hP0 => ?_⟩
  · refine (Set.toFinite ({mV V W, mW V W} : Set (Ideal (Inter V W)))).subset ?_
    intro m hm
    rcases isMaximal_eq hV hW h hm.1 with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
    refine ⟨m, ⟨hm, hPm⟩, fun m' ⟨hm', hPm'⟩ => ?_⟩
    rcases isMaximal_eq hV hW h hm with rfl | rfl <;>
    rcases isMaximal_eq hV hW h hm' with rfl | rfl
    · rfl
    · exact absurd ⟨hPm, hPm'⟩ (not_le_mV_and_le_mW hV hW h hP hP0)
    · exact absurd ⟨hPm', hPm⟩ (not_le_mV_and_le_mW hV hW h hP hP0)
    · rfl

end Hyp

/-- `n`-th roots: if every element of `K` has an `n`-th root, so does every element of `S`. -/
theorem exists_pow_eq {n : ℕ} (hn : n ≠ 0)
    (hroot : ∀ x : K, ∃ r : K, r ^ n = x) (s : Inter V W) : ∃ t : Inter V W, t ^ n = s := by
  obtain ⟨r, hr⟩ := hroot s
  have hle : ∀ U : ValuationSubring K, U.valuation (s : K) ≤ 1 → U.valuation r ≤ 1 := by
    intro U hU
    rw [← hr, map_pow] at hU
    exact (pow_le_one_iff_of_nonneg zero_le hn).1 hU
  refine ⟨⟨r, (V.valuation_le_one_iff _).1 (hle V (val_le_one_left V W s)),
    (W.valuation_le_one_iff _).1 (hle W (val_le_one_right V W s))⟩, Subtype.ext ?_⟩
  push_cast; exact hr

end Inter

end R_146.Pair

end DartLean
