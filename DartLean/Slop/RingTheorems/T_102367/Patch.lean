module

public import DartLean.Slop.FPF.FPFOreGraph
public import DartLean.Slop.RingTheorems.T_38
public import DartLean.Slop.RingTheorems.T_108

@[expose] public section

/-! # Ore multipliers that are units in a strongly regular image

Let `R` be right FPF with right hull `H`, and let `g : R → S` be a ring map to a strongly regular
ring such that every idempotent of `S` is in the image. For an Ore equation `c b = w s` with `s`
right-monic and `g s` a unit we look for `c` with `H c` and `g c` units.

* `exists_colon_unit`: some `c` in the colon has `g c` a unit. The elements of `R` whose image is
  supported on the support of an element of the colon form an ideal, and `graph_trace` puts `1`
  into it.
* `exists_colon_units`: both units at once, with a prescribed value `p c = 1` at a further ring
  map `p` that kills `ker H`. Patch over the central idempotents of `H`; the central supports of
  `S` replace a second patch over the spectrum of `S`. -/

namespace DartLean.QCCrossedOre

open BilateralFPF CrossedFPFOre

universe u v

section StronglyRegular

variable {S : Type v} [Ring S] (hS : P_12 S)

include hS

theorem idem_comm {ε : S} (hε : IsIdempotentElem ε) (x : S) : ε * x = x * ε :=
  have := hS.2
  IsIdempotentElem.mul_comm_of_isReduced hε x

theorem isUnit_of_left_inverse {x y : S} (h : y * x = 1) : IsUnit x := by
  have : IsStablyFiniteRing S := P_42_of_P_13 (T_38 hS)
  exact isUnit_iff_exists.mpr ⟨y, mul_eq_one_symm h, h⟩

/-- The support of an element. -/
theorem exists_support (a : S) : ∃ y : S, IsIdempotentElem (y * a) ∧ y * a * a = a := by
  obtain ⟨y, hy⟩ := hS.1 a
  have h : IsIdempotentElem (y * a) := by
    change y * a * (y * a) = y * a
    rw [mul_assoc, ← mul_assoc a, ← hy]
  exact ⟨y, h, by rw [idem_comm hS h, ← mul_assoc, ← hy]⟩

theorem cut_mul {ε : S} (hε : IsIdempotentElem ε) (x x' a b : S) :
    (ε * x + (1 - ε) * x') * (ε * a + (1 - ε) * b) = ε * (x * a) + (1 - ε) * (x' * b) := by
  have h1 : ε * x * (ε * a) = ε * (x * a) := by
    rw [idem_comm hS hε x, mul_assoc, ← mul_assoc ε ε, hε.eq, ← mul_assoc, ← idem_comm hS hε,
      mul_assoc]
  have h2 : (1 - ε) * x' * ((1 - ε) * b) = (1 - ε) * (x' * b) := by
    rw [idem_comm hS hε.one_sub x', mul_assoc, ← mul_assoc (1 - ε) (1 - ε), hε.one_sub.eq,
      ← mul_assoc, ← idem_comm hS hε.one_sub, mul_assoc]
  have h3 : ε * x * ((1 - ε) * b) = 0 := by
    rw [idem_comm hS hε x, mul_assoc, ← mul_assoc ε, mul_sub, mul_one, hε.eq, sub_self, zero_mul,
      mul_zero]
  have h4 : (1 - ε) * x' * (ε * a) = 0 := by
    rw [idem_comm hS hε.one_sub x', mul_assoc, ← mul_assoc (1 - ε), sub_mul, one_mul, hε.eq,
      sub_self, zero_mul, mul_zero]
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]

theorem isUnit_cut {ε a b y : S} (hε : IsIdempotentElem ε) (ha : y * a = ε) (hb : IsUnit b) :
    IsUnit (ε * a + (1 - ε) * b) := by
  obtain ⟨u, rfl⟩ := hb
  refine isUnit_of_left_inverse hS (y := ε * y + (1 - ε) * ↑u⁻¹) ?_
  rw [cut_mul hS hε, ha, hε.eq, Units.inv_mul, mul_one, add_sub_cancel]

/-- If `a`, `b` are units, `τ a + (1 - τ) b` becomes a unit after adding a multiple of
`(τ² - τ) a`. -/
theorem exists_isUnit_switch {τ a b : S} (ha : IsUnit a) (hb : IsUnit b) :
    ∃ η : S, IsIdempotentElem η ∧
      IsUnit (τ * a + (1 - τ) * b + η * ((τ * τ - τ) * a)) := by
  set v := τ * a + (1 - τ) * b with hv
  obtain ⟨y, hη, hηv⟩ := exists_support hS v
  obtain ⟨y₂, hω, hωw⟩ := exists_support hS (τ * τ - τ)
  set η := y * v
  set ω := y₂ * (τ * τ - τ) with hωdef
  refine ⟨1 - η, hη.one_sub, ?_⟩
  have hc := idem_comm hS hη.one_sub
  have hδ : (1 - η) * (1 - ω) = 0 := by
    set δ := (1 - η) * (1 - ω) with hδdef
    have hδi : IsIdempotentElem δ :=
      IsIdempotentElem.mul_of_commute (hc _) hη.one_sub hω.one_sub
    have hδc := idem_comm hS hδi
    have hδv : δ * v = 0 := by
      rw [hδdef, hc, mul_assoc, sub_mul 1 η, one_mul, hηv, sub_self, mul_zero]
    have hδw : δ * (τ * τ) = δ * τ := by
      rw [← sub_eq_zero, ← mul_sub, hδdef, mul_assoc, sub_mul 1 ω, one_mul, hωw, sub_self, mul_zero]
    have h1 : δ * τ * v = 0 := by rw [hδc, mul_assoc, hδv, mul_zero]
    have h2 : δ * τ * v = δ * τ * a := by
      calc δ * τ * v = δ * (τ * τ) * a + (δ * τ - δ * (τ * τ)) * b := by rw [hv]; noncomm_ring
        _ = δ * τ * a := by rw [hδw, sub_self, zero_mul, add_zero]
    have h3 : δ * τ = 0 := ha.mul_left_eq_zero.mp (h2.symm.trans h1)
    have h4 : δ * v = δ * b := by
      calc δ * v = δ * τ * a + (δ - δ * τ) * b := by rw [hv]; noncomm_ring
        _ = δ * b := by rw [h3, zero_mul, zero_add, sub_zero]
    exact hb.mul_left_eq_zero.mp (h4.symm.trans hδv)
  obtain ⟨u, rfl⟩ := ha
  refine isUnit_of_left_inverse hS (y := η * y + (1 - η) * (↑u⁻¹ * y₂)) ?_
  have hprod : (↑u⁻¹ * y₂) * ((τ * τ - τ) * ↑u) = ω := by
    rw [mul_assoc, ← mul_assoc y₂, ← hωdef, idem_comm hS hω, ← mul_assoc, Units.inv_mul, one_mul]
  have h := cut_mul hS hη y (↑u⁻¹ * y₂) v ((τ * τ - τ) * ↑u)
  rw [hηv, hprod] at h
  rw [h, show y * v = η from rfl, hη.eq]
  rw [mul_sub, mul_one, sub_eq_zero] at hδ
  rw [← hδ, add_sub_cancel]

end StronglyRegular

variable {R : Type u} [Ring R] {S : Type v} [Ring S]

/-- **The colon contains a unit of the strongly regular image.** -/
theorem exists_colon_unit (h79 : P_79.right R) (hS : P_12 S) (g : R →+* S)
    (hlift : ∀ ε : S, IsIdempotentElem ε → ∃ t, g t = ε) {s : R}
    (hs : ∀ x : R, s * x = 0 → x = 0) (hgs : IsUnit (g s)) (b : R) :
    ∃ c ∈ colon b s, IsUnit (g c) := by
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x | ∃ c ∈ colon b s, ∃ y, IsIdempotentElem (y * g c) ∧ y * g c * g x = g x}
    ⟨0, zero_mem _, 0, by simp [IsIdempotentElem], by simp⟩
    (by
      rintro x x' ⟨c, hc, y, hε, hx⟩ ⟨c', hc', y', hε', hx'⟩
      obtain ⟨t, ht⟩ := hlift _ hε
      set ε := y * g c with hεd
      set ε' := y' * g c' with hεd'
      have hr : (ε * y + (1 - ε) * y') * g (t * c + (1 - t) * c') = ε + (1 - ε) * ε' := by
        simp only [map_add, map_mul, map_sub, map_one, ht]
        rw [cut_mul hS hε, ← hεd, ← hεd', hε.eq]
      have hc1 := idem_comm hS hε.one_sub
      have hi : IsIdempotentElem ((1 - ε) * (1 - ε')) :=
        IsIdempotentElem.mul_of_commute (hc1 _) hε.one_sub hε'.one_sub
      have he : ε + (1 - ε) * ε' = 1 - (1 - ε) * (1 - ε') := by noncomm_ring
      refine ⟨_, (colon b s).add_mem ((colon b s).mul_mem_left t hc)
        ((colon b s).mul_mem_left (1 - t) hc'), ε * y + (1 - ε) * y', ?_, ?_⟩
      · rw [hr, he]; exact hi.one_sub
      · have h1 : (1 - ε) * (1 - ε') * g x = 0 := by
          rw [hc1, mul_assoc, sub_mul 1 ε, one_mul, hx, sub_self, mul_zero]
        have h2 : (1 - ε) * (1 - ε') * g x' = 0 := by
          rw [mul_assoc, sub_mul 1 ε', one_mul, hx', sub_self, mul_zero]
        rw [hr, he, map_add, sub_mul, one_mul, mul_add, h1, h2, add_zero, sub_zero])
    (by rintro x ⟨c, hc, y, hε, hx⟩; exact ⟨c, hc, y, hε, by rw [map_neg, mul_neg, hx]⟩)
    (by
      rintro x x' ⟨c, hc, y, hε, hx⟩
      exact ⟨c, hc, y, hε, by
        rw [map_mul, ← mul_assoc, idem_comm hS hε, mul_assoc, hx]⟩)
    (by
      rintro x x' ⟨c, hc, y, hε, hx⟩
      exact ⟨c, hc, y, hε, by rw [map_mul, ← mul_assoc, hx]⟩)
  have hK (x : R) : x ∈ K ↔ ∃ c ∈ colon b s, ∃ y, IsIdempotentElem (y * g c) ∧
      y * g c * g x = g x := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  obtain ⟨c, hc, y, -, h1⟩ := (hK 1).mp (graph_trace h79 s b hs (fun _ : Unit => 1) K
    fun u w h => by
      have h0 : u * b = w () * s := by simpa using h ()
      obtain ⟨y, hε, hy⟩ := exists_support hS (g u)
      have hu : u ∈ colon b s := mem_colon.mpr ⟨_, h0⟩
      refine ⟨(hK u).mpr ⟨u, hu, y, hε, hy⟩, fun _ => (hK _).mpr ⟨u, hu, y, hε, ?_⟩⟩
      apply hgs.mul_left_inj.mp
      rw [mul_assoc, ← map_mul, ← h0, map_mul, ← mul_assoc, hy])
  rw [map_one, mul_one] at h1
  exact ⟨c, hc, isUnit_of_left_inverse hS h1⟩

/-- **Units in both images.** Here `e` lies in the colon, and `g`, `p` map it to `0` and `1`. -/
theorem exists_colon_units (h79 : P_79.right R) (H : OreHull R) (hcl : ClearsLeft H.hom)
    (hH : ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0) (hS : P_12 S) (g : R →+* S)
    (hlift : ∀ ε : S, IsIdempotentElem ε → ∃ t, g t = ε) {S' : Type*} [Ring S'] (p : R →+* S')
    (hp : ∀ z, H.hom z = 0 → p z = 0) {b s e : R} (hs : s ∈ nonZeroDivisors R)
    (hgs : IsUnit (g s)) (he : e ∈ colon b s) (hge : g e = 0) (hpe : p e = 1) :
    ∃ c ∈ colon b s, IsUnit (H.hom c) ∧ IsUnit (g c) ∧ p c = 1 := by
  have hsR := (mem_nonZeroDivisors_iff.mp hs).1
  let C := colon b s
  obtain ⟨b₀, hb₀C, hb₀⟩ := exists_colon_unit h79 hS g hlift hsR hgs b
  -- a unit in `S` with `p`-value `1`
  let a₀ := (1 - e) * b₀ + e
  have ha₀C : a₀ ∈ C := C.add_mem (C.mul_mem_left _ hb₀C) he
  have ha₀g : IsUnit (g a₀) := by simpa [a₀, hge] using hb₀
  have ha₀p : p a₀ = 1 := by simp [a₀, hpe]
  let P (r : R) := r ∈ C ∧ p r = 1 ∧ ∃ k ∈ C, H.hom k = 0 ∧ IsUnit (g (r + k))
  have hswitch (t r r' : R) (ht : IsIdempotentElem (H.hom t)) (_ : H.hom t ∈ Set.center H.B)
      (hr : P r) (hr' : P r') : P (t * r + (1 - t) * r') := by
    obtain ⟨hrC, hrp, k, hkC, hk, hu⟩ := hr
    obtain ⟨hrC', hrp', k', hkC', hk', hu'⟩ := hr'
    refine ⟨C.add_mem (C.mul_mem_left _ hrC) (C.mul_mem_left _ hrC'), by simp [hrp, hrp'], ?_⟩
    obtain ⟨η, hη, hunit⟩ := exists_isUnit_switch hS (τ := g t) hu hu'
    obtain ⟨θ, hθ⟩ := hlift η hη
    refine ⟨t * k + (1 - t) * k' + θ * ((t * t - t) * (r + k)),
      C.add_mem (C.add_mem (C.mul_mem_left _ hkC) (C.mul_mem_left _ hkC'))
        (C.mul_mem_left _ (C.mul_mem_left _ (C.add_mem hrC hkC))), ?_, ?_⟩
    · simp [hk, hk', ht.eq]
    · convert hunit using 1
      simp only [map_add, map_mul, map_sub, map_one, hθ]
      noncomm_ring
  have hloc (I : TwoSidedIdeal H.B) (hI : IsCoatom I) : ∃ ε r, IsIdempotentElem ε ∧
      ε ∈ Set.center H.B ∧ ε ∉ I ∧ P r ∧
      ∀ J : TwoSidedIdeal H.B, IsCoatom J → ε ∉ J → IsUnit (H.stalk J r) := by
    let o := stalkOrder H hcl I hI
    have hou : IsUnit (o.f s) := ((hH s).mpr hsR).map I.ringCon.mk'
    obtain ⟨a, haC, ha⟩ : ∃ a ∈ C, IsUnit (o.f a) := by
      obtain ⟨a, ha, hu⟩ := exists_unit_add o.f (Or.inl o.clears) C
        (fun x hx => o.colon_annihilator h79 b s hs hou x hx) 0
      exact ⟨a, ha, by simpa using hu⟩
    obtain ⟨r, hrC, hrp, hrg, hru⟩ : ∃ r ∈ C, p r = 1 ∧ IsUnit (g r) ∧ IsUnit (o.f r) := by
      by_cases h1 : TwoSidedIdeal.ker p ≤ o.ker
      · refine ⟨a₀, ha₀C, ha₀p, ha₀g, ?_⟩
        have h0 : a₀ - 1 ∈ o.ker := h1 ((TwoSidedIdeal.mem_ker _).mpr (by simp [ha₀p]))
        rw [TwoSidedIdeal.mem_ker, map_sub, map_one, sub_eq_zero] at h0
        exact h0 ▸ isUnit_one
      by_cases h2 : TwoSidedIdeal.ker g ≤ o.ker
      · obtain ⟨y, hε, hy⟩ := exists_support hS (g a)
        obtain ⟨t', ht'⟩ := hlift _ hε
        let t := (1 - e) * t'
        have htg : g t = y * g a := by simp [t, hge, ht']
        have htp : p t = 0 := by simp [t, hpe]
        have hto : o.f t = 1 := by
          have h0 : (1 - t) * a ∈ o.ker := h2 ((TwoSidedIdeal.mem_ker _).mpr (by
            rw [map_mul, map_sub, map_one, htg, sub_mul, one_mul, hy, sub_self]))
          rw [TwoSidedIdeal.mem_ker, map_mul, map_sub, map_one] at h0
          exact (sub_eq_zero.mp (ha.mul_left_eq_zero.mp h0)).symm
        refine ⟨t * a + (1 - t) * a₀, C.add_mem (C.mul_mem_left _ haC) (C.mul_mem_left _ ha₀C),
          by simp [htp, ha₀p], ?_, by simpa [hto] using ha⟩
        simp only [map_add, map_mul, map_sub, map_one, htg]
        exact isUnit_cut hS hε rfl ha₀g
      · have h12 : ¬ TwoSidedIdeal.ker p ⊓ TwoSidedIdeal.ker g ≤ TwoSidedIdeal.ker o.f := by
          intro hle
          obtain ⟨x, hx, hx'⟩ := not_le_iff_exists_mem_notMem.mp h1
          obtain ⟨y, hy, hy'⟩ := not_le_iff_exists_mem_notMem.mp h2
          rcases o.prime_ker (a := x) (b := y) fun r => (TwoSidedIdeal.mem_ker _).mp (hle
            ⟨(TwoSidedIdeal.ker p).mul_mem_right _ _ ((TwoSidedIdeal.ker p).mul_mem_right _ _ hx),
              (TwoSidedIdeal.ker g).mul_mem_left _ _ hy⟩) with h | h
          · exact hx' ((TwoSidedIdeal.mem_ker _).mpr h)
          · exact hy' ((TwoSidedIdeal.mem_ker _).mpr h)
        obtain ⟨z, hzC, hz, hu⟩ := correct_at o.f (Or.inl o.clears) C ⟨a, haC, ha⟩ _ h12 a₀
        have hzp : p z = 0 := (TwoSidedIdeal.mem_ker _).mp hz.1
        have hzg : g z = 0 := (TwoSidedIdeal.mem_ker _).mp hz.2
        exact ⟨a₀ + z, C.add_mem ha₀C hzC, by simp [ha₀p, hzp], by simpa [hzg] using ha₀g, hu⟩
    obtain ⟨ε, hε, hεc, hεI, hcut⟩ := H.unit_cut hI (a := H.hom r) hru
    exact ⟨ε, r, hε, hεc, hεI,
      ⟨hrC, hrp, 0, C.zero_mem, map_zero _, by simpa using hrg⟩, fun J hJ hJε => hcut J hJ hJε⟩
  obtain ⟨r, ⟨hrC, hrp, k, hkC, hk, hu⟩, hrI⟩ := H.patch P
    ⟨a₀, ha₀C, ha₀p, 0, C.zero_mem, map_zero _, by simpa using ha₀g⟩ hswitch
    (fun _ x => IsUnit x) hloc
  refine ⟨r + k, C.add_mem hrC hkC, ?_, hu, by rw [map_add, hrp, hp k hk, add_zero]⟩
  rw [map_add, hk, add_zero]
  exact H.isUnit_of_stalk_units _ hrI

end DartLean.QCCrossedOre
