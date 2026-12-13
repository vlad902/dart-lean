module

public import DartLean.Slop.RingTheorems.T_101428
public import DartLean.Slop.ChainConditions.GoldieAnnihilatorTransfer
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Ore conditions for one-sided serial CS rings

An essential hull of a uniform submodule of two Peirce summands gives an equation between
their projections. Its idempotent has a local corner, and one of its two compressed
projections is a unit in the corner. This gives the comparison of principal ideals used
in the monomial reduction of Tuganbaev, *Semidistributive Modules and Rings*, 11.53.
With right CS the comparison holds modulo the right singular ideal. For a regular denominator
that is diagonal modulo this ideal, its diagonal entries dominate their columns. The
coefficients that clear the off-diagonal entries lie in the singular ideal, hence in the
Jacobson radical, so they give a single unit multiplier.
-/

namespace DartLean.SerialCSOre

open SerialOre NoethSerial MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem span_le_span_idem {x g : R} (hg : IsIdempotentElem g) (hx : x * g = x) :
    (Ideal.span {x} : Ideal R) ≤ Ideal.span {g} :=
  (Ideal.span_singleton_le_iff_mem _).mpr
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr hx)

private theorem primitive_of_uniform {g : R} (hg : IsIdempotentElem g)
    (hu : IsUniformSubmodule (Ideal.span {g} : Ideal R)) :
    TauCeti.IsPrimitiveIdempotent g := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq hg
    (fun h => hu.ne_bot (Ideal.span_singleton_eq_bot.mpr h)) fun p hp hgp hpg => ?_
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  have hq : IsIdempotentElem (g - p) := by
    change (g - p) * (g - p) = g - p
    rw [sub_mul, mul_sub, mul_sub, hg.eq, hp.eq, hgp, hpg, sub_self, sub_zero]
  have hqg : (g - p) * g = g - p := by rw [sub_mul, hg.eq, hpg]
  by_contra hne
  have hk := hu.2 _ _ (span_le_span_idem hg hpg) (span_le_span_idem hg hqg)
    (fun h => hp0 (Ideal.span_singleton_eq_bot.mp h))
    (fun h => hne (sub_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h)).symm)
  apply hk
  apply le_bot_iff.mp
  intro z hz
  have hpz := (TauCeti.mem_span_singleton_iff_mul_eq_self hp).mp hz.1
  have hqz := (TauCeti.mem_span_singleton_iff_mul_eq_self hq).mp hz.2
  rw [Submodule.mem_bot]
  calc
    z = z * (g - p) := hqz.symm
    _ = z * (p * (g - p)) := by rw [← mul_assoc, hpz]
    _ = 0 := by rw [mul_sub, hpg, hp.eq, sub_self, mul_zero]

private theorem projection_relation (hpot : IsSemipotentRing R) (hcs : IsCSRing R)
    {e f : R} (hef : IsIdempotentElem (e + f)) {N : Ideal R}
    (hu : IsUniformSubmodule N) (hle : N ≤ Ideal.span {e + f}) :
    (∃ h : R, ∀ z ∈ N, z * e = z * f * h) ∨ ∃ h : R, ∀ z ∈ N, z * f = z * e * h := by
  let K : Ideal R := Ideal.span {e + f}
  have hK := IsIdempotentElem.isCompl_span_singleton_one_sub hef
  obtain ⟨E, hEK, hNE, hclosed⟩ := exists_isEssentialIn_maximal_le (K := K) hle
  obtain ⟨D, ⟨D', hDD'⟩, hED⟩ := hcs E
  have hDE := eq_of_isEssentialIn_of_closed hK hEK hclosed hED
  subst D
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hDD'
  have hgK := (TauCeti.mem_span_singleton_iff_mul_eq_self hef).mp
    (hEK (Ideal.mem_span_singleton_self g))
  have hgL := isLocalIdempotent_of_isPrimitiveIdempotent hpot
    (primitive_of_uniform hg (hu.of_isEssentialIn hNE))
  have hgfix {z : R} (hz : z ∈ N) : z * g = z :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hNE.1 hz)
  have hs : g * e * g + g * f * g = g := by
    rw [← add_mul, ← mul_add, hgK, hg.eq]
  have relation {c d b : R} (hgb : g * b = b) (hcb : g * c * g * b = g)
      (z : R) (hz : z ∈ N) : z * d = z * c * (b * d) := by
    calc
      z * d = z * g * d := by rw [hgfix hz]
      _ = z * (g * c * g * b) * d := by rw [hcb]
      _ = (z * g) * c * (g * b) * d := by simp only [mul_assoc]
      _ = _ := by rw [hgfix hz, hgb, mul_assoc]
  rcases hgL.mem_jacobson_or_isUnit (g * e * g)
    (by rw [← mul_assoc, ← mul_assoc, hg.eq]) (by rw [mul_assoc, hg.eq]) with heJ | ⟨b, hgb, -, heb, -⟩
  · rcases hgL.mem_jacobson_or_isUnit (g * f * g)
      (by rw [← mul_assoc, ← mul_assoc, hg.eq]) (by rw [mul_assoc, hg.eq]) with hfJ | ⟨b, hgb, -, hfb, -⟩
    · exact (hgL.not_mem_jacobson (hs ▸ add_mem heJ hfJ)).elim
    · exact Or.inl ⟨b * e, relation hgb hfb⟩
  · exact Or.inr ⟨b * f, relation hgb heb⟩

private theorem uniform_span_of_comparable {z : R} (hz : z ≠ 0)
    (hc : ∀ a b : R, (∃ c, a * z = c * (b * z)) ∨ ∃ c, b * z = c * (a * z)) :
    IsUniformSubmodule (Ideal.span {z} : Ideal R) := by
  refine ⟨fun h => hz (Ideal.span_singleton_eq_bot.mp h), ?_⟩
  intro A B hA hB hA0 hB0
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff A).mp hA0
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff B).mp hB0
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hA hx)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hB hy)
  rcases hc a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [ha, hb] at hc
    exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨hx, hc ▸ B.smul_mem c hy⟩, hx0⟩
  · rw [ha, hb] at hc
    exact (Submodule.ne_bot_iff _).mpr ⟨y, ⟨hc ▸ A.smul_mem c hx, hy⟩, hy0⟩

variable {ι : Type*} [Fintype ι] {e : ι → R}

private theorem rowComparable_of_leftCS (h : Frame e) (hcu : ∀ i, CU (e i))
    (hpot : IsSemipotentRing R) (hcs : IsCSRing R) : RowComparable e := by
  intro i j k hjk x y hix hiy hxj hyk
  have hxk : x * e k = 0 := by rw [← hxj, mul_assoc, h.ortho hjk, mul_zero]
  have hyj : y * e j = 0 := by rw [← hyk, mul_assoc, h.ortho hjk.symm, mul_zero]
  have hpj : (x + y) * e j = x := by rw [add_mul, hxj, hyj, add_zero]
  have hpk : (x + y) * e k = y := by rw [add_mul, hxk, hyk, zero_add]
  by_cases hxy : x + y = 0
  · exact Or.inl ⟨0, by simpa [hxy] using hpj.symm⟩
  have hejk : IsIdempotentElem (e j + e k) := by
    change (e j + e k) * (e j + e k) = e j + e k
    simp only [mul_add, add_mul, h.idem, h.ortho hjk, h.ortho hjk.symm, add_zero, zero_add]
  have hle := span_le_span_idem hejk (x := x + y) (by rw [mul_add, hpj, hpk])
  have hu := uniform_span_of_comparable hxy (fun a b => by
    have hl : e i * (x + y) = x + y := by rw [mul_add, hix, hiy]
    rcases hcu i (a * e i) (b * e i) (by rw [mul_assoc, h.idem])
      (by rw [mul_assoc, h.idem]) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, by rw [← hl, ← mul_assoc a, hc]; simp only [mul_assoc, hl]⟩
    · exact Or.inr ⟨c, by rw [← hl, ← mul_assoc b, hc]; simp only [mul_assoc, hl]⟩)
  rcases projection_relation hpot hcs hejk hu hle with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨q, by simpa only [hpj, hpk] using hq _ (Ideal.mem_span_singleton_self _)⟩
  · exact Or.inr ⟨q, by simpa only [hpj, hpk] using hq _ (Ideal.mem_span_singleton_self _)⟩

/-- A factor of a cancellable corner product is cancellable on the right row. -/
private theorem corner_factor {f v w : R} (hf : IsLocalIdempotent f) (hcu : CU f)
    (hvL : f * v = v) (hvR : v * f = v) (hwL : f * w = w) (hwR : w * f = w)
    (hd : ∀ b, f * b = b → (v * w) * b = 0 → b = 0) :
    ∀ b, f * b = b → v * b = 0 → b = 0 := by
  intro b hb hvb
  have hdR : (v * w) * f = v * w := by rw [mul_assoc, hwR]
  rcases hcu v (v * w) hvR hdR with ⟨r, hr⟩ | ⟨r, hr⟩
  · let c := f * r * f
    have hcL : f * c = c := by simp only [c, ← mul_assoc, hf.isIdempotentElem.eq]
    have hcR : c * f = c := by simp only [c, mul_assoc, hf.isIdempotentElem.eq]
    have heq : v = c * (v * w) := by
      calc
        v = f * v := hvL.symm
        _ = f * (r * (v * w)) := congrArg (f * ·) hr
        _ = c * (v * w) := by simp only [c, mul_assoc, ← mul_assoc f v, hvL]
    rcases hf.mem_jacobson_or_isUnit c hcL hcR with hcJ | ⟨d, -, -, -, hdc⟩
    · rcases hf.mem_jacobson_or_isUnit w hwL hwR with hwJ | ⟨d, hdL, -, hwd, -⟩
      · have hor (x : R) (hx : x ∈ Ring.jacobson R) : IsUnit (1 + x) := by
          simpa only [sub_neg_eq_add] using
            TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (neg_mem hx)
        have hprod : v * (1 + w) = (1 + c) * (v * w) := by
          rw [mul_add, add_mul, one_mul, mul_one, ← heq, add_comm]
        obtain ⟨u, hu⟩ := hor w hwJ
        let z := (↑u⁻¹ : R) * b
        have huf : Commute f (↑u : R) := by
          change f * (↑u : R) = (↑u : R) * f
          rw [hu, mul_add, add_mul, mul_one, one_mul, hwL, hwR]
        have hzf : f * z = z := by
          change f * ((↑u⁻¹ : R) * b) = (↑u⁻¹ : R) * b
          rw [← mul_assoc, huf.units_inv_right.eq, mul_assoc, hb]
        have huz : (↑u : R) * z = b := by
          change (↑u : R) * ((↑u⁻¹ : R) * b) = b
          rw [← mul_assoc, Units.mul_inv, one_mul]
        have hkill : (v * w) * z = 0 := (hor c hcJ).mul_left_cancel (by
          rw [mul_zero, ← mul_assoc, ← hprod, ← hu, mul_assoc, huz, hvb])
        rw [hd z hzf hkill, mul_zero] at huz
        exact huz.symm
      · have hdb : f * (d * b) = d * b := by rw [← mul_assoc, hdL]
        have hkill : (v * w) * (d * b) = 0 := by
          rw [mul_assoc, ← mul_assoc w, hwd, hb, hvb]
        have hz := hd _ hdb hkill
        rw [← hb, ← hwd, mul_assoc, hz, mul_zero]
    · apply hd b hb
      calc
        (v * w) * b = (f * v) * w * b := by rw [hvL]
        _ = (d * c) * (v * w) * b := by rw [hdc, ← mul_assoc f v]
        _ = d * (v * b) := by rw [mul_assoc d c, ← heq, mul_assoc]
        _ = 0 := by rw [hvb, mul_zero]
  · exact hd b hb (by rw [hr, mul_assoc, hvb, mul_zero])

private theorem local_of_cu {f : R} (hf : IsIdempotentElem f) (hf0 : f ≠ 0) (hcu : CU f) :
    IsLocalIdempotent f :=
  isLocalIdempotent_iff.mpr ⟨hf, Corner.isLocalRing_corner_of_chain hf hf0
    (SerialHelpers.chain_of_cu hf hcu)⟩

/-- Only cancellation of the first factor on the middle row needs a separate argument. -/
private def CancelFactor (e : ι → R) : Prop :=
  ∀ {i j : ι} {v w : R}, i ≠ j →
    e i * v = v → v * e j = v → e j * w = w → w * e i = w →
    e i ≠ 0 → SerialOre.GL e i (v * w) → GR e i v → SerialOre.GL e j v

private theorem factor_of_cancellation (h : Frame e) (hcu : ∀ i, CU (e i))
    (hf : CancelFactor e) {i j : ι} {v w : R}
    (hvL : e i * v = v) (hvR : v * e j = v) (hwL : e j * w = w) (hwR : w * e i = w)
    (hv0 : v ≠ 0) (hdL : SerialOre.GL e i (v * w)) (hdR : GR e i (v * w)) :
    SerialOre.GL e j v ∧ GR e i v ∧ SerialOre.GL e i w ∧ GR e j w := by
  have hei : e i ≠ 0 := fun h0 => hv0 (by rw [← hvL, h0, zero_mul])
  have hd0 : v * w ≠ 0 := fun h0 => hei (hdR _ (h.idem i)
    (by rw [← mul_assoc, hvL, h0]))
  have hGRw : GR e j w := by
    intro b hb hbw
    rcases hcu j b v hb hvR with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hre : r * e i = 0 := hdR _ (by rw [mul_assoc, h.idem])
        (by rw [← mul_assoc, mul_assoc r, hvL, ← hr, hbw])
      rw [hr, ← hvL, ← mul_assoc, hre, zero_mul]
    · exact (hd0 (by rw [hr, mul_assoc, hbw, mul_zero])).elim
  have hGLv : SerialOre.GL e j v := by
    by_cases hij : i = j
    · subst j
      exact corner_factor (local_of_cu (h.coi.idem i) hei (hcu i))
        (hcu i) hvL hvR hwL hwR hdL
    · exact hf hij hvL hvR hwL hwR hei hdL
        (fun b hb hz => hdR b hb (by rw [← mul_assoc, hz, zero_mul]))
  exact ⟨hGLv,
    fun b hb hkill => hdR b hb (by rw [← mul_assoc, hkill, zero_mul]),
    fun b hb hkill => hdL b hb (by rw [mul_assoc, hkill, mul_zero]), hGRw⟩

private theorem cancelFactor_of_rowComparable (h : Frame e) (hc : RowComparable e) :
    CancelFactor e := by
  intro i j v w hij hvL hvR hwL hwR hei hdL hvGR b hb hvb
  have hd0 : v * w ≠ 0 := fun hz => hei (hdL _ (h.idem i) (by rw [mul_assoc, hwR, hz]))
  have hkill (k : ι) (hki : i ≠ k) (x : R) (hxL : e j * x = x) (hxR : x * e k = x)
      (hx : v * x = 0) : x = 0 := by
    rcases hc j i k hki w x hwL hxL hwR hxR with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (hd0 (by rw [ha, ← mul_assoc, hx, zero_mul])).elim
    · have ha' : e i * a = 0 := hdL _ (by rw [← mul_assoc, h.idem])
        (by rw [mul_assoc v w, ← mul_assoc w, hwR, ← ha, hx])
      rw [ha, ← hwR, mul_assoc, ha', mul_zero]
  rw [← h.mul_sum_eq b]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hleft : e j * (b * e k) = b * e k := by rw [← mul_assoc, hb]
  have hright : (b * e k) * e k = b * e k := by rw [mul_assoc, h.idem]
  have hz : v * (b * e k) = 0 := by rw [← mul_assoc, hvb, zero_mul]
  by_cases hik : i = k
  · subst k
    apply hvGR _ hright
    exact hkill j hij _ (by rw [← mul_assoc, hleft])
      (by rw [mul_assoc, hvR]) (by rw [← mul_assoc, hz, zero_mul])
  · exact hkill k hik _ hleft hright hz

private theorem leftOre_of_diagonalization (h : Frame e) (hcu : ∀ i, CU (e i))
    (hf : CancelFactor e)
    (hdiag : ∀ s ∈ nonZeroDivisors R, ∃ U V : R, IsUnit U ∧ IsUnit V ∧
      ∃ n : ℕ, 0 < n ∧ ∃ W : R, IsUnit W ∧
        ∀ i j, i ≠ j → e i * (W * (U * s * V) ^ n) * e j = 0) :
    P_94.left R := by
  apply P_94_left_of_forall_exists
  intro a s hs
  obtain ⟨U, V, hU, hV, n, hn, W, hW, hd⟩ := hdiag s hs
  let d := W * (U * s * V) ^ n
  let t (i : ι) := e i * d * e i
  have hdreg : d ∈ nonZeroDivisors R :=
    mul_mem hW.mem_nonZeroDivisors
      (pow_mem (mul_mem (mul_mem hU.mem_nonZeroDivisors hs) hV.mem_nonZeroDivisors) n)
  have htL (i : ι) : e i * t i = t i := by simp only [t, ← mul_assoc, h.idem]
  have htR (i : ι) : t i * e i = t i := by simp only [t, mul_assoc, h.idem]
  have hgood (i : ι) : SerialOre.GL e i (t i) ∧ GR e i (t i) := h.good_of_diag hdreg hd i
  let E (i : ι) := op (e i)
  have hopp {i j : ι} {v w : Rᵐᵒᵖ} (hvL : E i * v = v) (hvR : v * E j = v)
      (hwL : E j * w = w) (hwR : w * E i = w) (hv0 : v ≠ 0)
      (hL : SerialOre.GL E i (v * w)) (hR : GR E i (v * w)) :
      SerialOre.GL E j v ∧ GR E i v ∧ SerialOre.GL E i w ∧ GR E j w := by
    have hd0 : e i ≠ 0 := fun hz => hv0 (by rw [← hvL, show E i = 0 by simp [E, hz], zero_mul])
    have hw0 : w.unop ≠ 0 := by
      intro hz
      have hwz : w = 0 := unop_injective hz
      have hkill : E i * (v * w) = 0 := by simp only [hwz, mul_zero]
      exact hd0 (congrArg unop (hR (E i) (h.mop.idem i) hkill))
    obtain ⟨h1, h2, h3, h4⟩ := factor_of_cancellation h hcu hf
      (congrArg unop hwR) (congrArg unop hwL) (congrArg unop hvR) (congrArg unop hvL) hw0
      (fun b hb hz => congrArg unop (hR (op b) (congrArg op hb) (congrArg op hz)))
      (fun b hb hz => congrArg unop (hL (op b) (congrArg op hb) (congrArg op hz)))
    exact ⟨fun b hb hz => unop_injective (h4 _ (congrArg unop hb) (congrArg unop hz)),
      fun b hb hz => unop_injective (h3 _ (congrArg unop hb) (congrArg unop hz)),
      fun b hb hz => unop_injective (h2 _ (congrArg unop hb) (congrArg unop hz)),
      fun b hb hz => unop_injective (h1 _ (congrArg unop hb) (congrArg unop hz))⟩
  obtain ⟨b, hbL, hbR, hbG, c, hc⟩ :=
    h.mop.exists_diag_mul_eq (fun i => ru_op (hcu i)) (@hopp) (fun i => op (t i))
      (fun i => congrArg op (htR i)) (fun i => congrArg op (htL i))
      (fun i => ⟨fun x hx hz => unop_injective ((hgood i).2 _ (congrArg unop hx) (congrArg unop hz)),
        fun x hx hz => unop_injective ((hgood i).1 _ (congrArg unop hx) (congrArg unop hz))⟩)
      (op (a * V))
  have hbreg : (∑ i, b i) ∈ nonZeroDivisors Rᵐᵒᵖ :=
    h.mop.mem_nonZeroDivisors_sum b hbL hbR hbG
  have hc' : (∑ i, b i).unop * (a * V) = c.unop * d := by
    rw [h.eq_sum_diag d hd]
    simpa only [unop_mul, unop_op, Finset.unop_sum] using congrArg unop hc
  refine ⟨(∑ i, b i).unop, unop_mem_nonZeroDivisors hbreg,
    c.unop * W * (U * s * V) ^ (n - 1) * U, hV.mul_right_cancel ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mul_assoc, hc', show d = W * (U * s * V) ^ (m + 1) from rfl, pow_succ, Nat.add_sub_cancel]
  simp only [mul_assoc]

theorem leftOre_of_leftCS (h77 : P_77.left R) (hcs : P_110.left R) : P_94.left R := by
  obtain ⟨ι, _, e, he, hcu⟩ := exists_family_left h77
  let h : Frame e := ⟨he⟩
  have hc := rowComparable_of_leftCS h hcu (isSemipotentRing_of_p25 (T_75_of_left h77))
    (isCSRing_of_P_110 hcs)
  exact leftOre_of_diagonalization h hcu (cancelFactor_of_rowComparable h hc)
    (fun s _ => by
      obtain ⟨U, V, hU, hV, n, hn, hdiag⟩ := h.exists_pow_diag hc hcu s
      exact ⟨U, V, hU, hV, n, hn, 1, isUnit_one, by simpa only [one_mul] using hdiag⟩)

section RightCS

open GoldieAnnihilatorTransfer

local notation "Z" => rightSingularIdeal R

private theorem mem_rightSingular {x : R} : x ∈ Z ↔
    IsEssential (leftAnnihilator ({op x} : Set Rᵐᵒᵖ)) :=
  TwoSidedIdeal.mem_unop_iff.trans mem_singularIdeal

private def RightUniform (e : ι → R) : Prop :=
  ∀ i, e i ≠ 0 → IsUniformSubmodule (Ideal.span {op (e i)} : Ideal Rᵐᵒᵖ)

private theorem rightUniform_of_rightCS (h : Frame e) (hcu : ∀ i, CU (e i))
    (hcs : IsCSRing Rᵐᵒᵖ) : RightUniform e := by
  intro i hi
  have he := KaschCS.isLocalIdempotent_op (local_of_cu (h.coi.idem i) hi (hcu i))
  refine CSOrthFinite.isUniformSubmodule_span hcs
    (TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq he.isIdempotentElem he.ne_zero ?_)
  intro p hp hep hpe
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  exact Or.inr (ContKasch.eq_of_isIdempotentElem he hp hep hpe hp0)

private theorem right_intersect {f x y : R} (hf : IsIdempotentElem f)
    (hu : IsUniformSubmodule (Ideal.span {op f} : Ideal Rᵐᵒᵖ))
    (hx : f * x = x) (hy : f * y = y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ a b : R, x * a = y * b ∧ x * a ≠ 0 := by
  obtain ⟨z, ⟨hzx, hzy⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp
    (hu.2 _ _ (span_le_span_idem (show IsIdempotentElem (op f) from congrArg op hf.eq)
      (congrArg op hx)) (span_le_span_idem (show IsIdempotentElem (op f) from congrArg op hf.eq)
      (congrArg op hy)) (fun h => hx0 (congrArg unop (Ideal.span_singleton_eq_bot.mp h)))
      (fun h => hy0 (congrArg unop (Ideal.span_singleton_eq_bot.mp h))))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hzx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzy
  refine ⟨a.unop, b.unop, congrArg unop (ha.trans hb.symm), ?_⟩
  exact fun hz => hz0 (ha.symm ▸ unop_injective hz)

private theorem gl_of_not_singular {j : ι} (h : Frame e) (hu : RightUniform e)
    {x : R} (hx : x * e j = x) (hxZ : x ∉ Z) : SerialOre.GL e j x := by
  intro b hb hxb
  by_contra hb0
  have hej : e j ≠ 0 := fun h0 => hb0 (by rw [← hb, h0, zero_mul])
  apply hxZ
  rw [mem_rightSingular]
  intro L hL hmeet
  obtain ⟨z, hLz, hz0⟩ := (Submodule.ne_bot_iff _).mp hL
  have hkill (a : Rᵐᵒᵖ) (haL : a ∈ L) (ha0 : a ≠ 0) (hxa : x * a.unop = 0) : False :=
    (Submodule.ne_bot_iff (leftAnnihilator ({op x} : Set Rᵐᵒᵖ) ⊓ L)).mpr
      ⟨a, ⟨mem_leftAnnihilator_singleton.mpr (congrArg op hxa), haL⟩, ha0⟩ hmeet
  by_cases hz : e j * z.unop = 0
  · exact hkill z hLz hz0 (by rw [← hx, mul_assoc, hz, mul_zero])
  obtain ⟨r, t, hrt, hrt0⟩ := right_intersect (h.coi.idem j) (hu j hej)
    (show e j * (e j * z.unop) = e j * z.unop by rw [← mul_assoc, h.idem])
    hb hz hb0
  have hyr : x * (z.unop * r) = 0 := by
    rw [← mul_assoc, ← hx, mul_assoc x, mul_assoc, hrt, ← mul_assoc, hxb, zero_mul]
  have hzr : z.unop * r ≠ 0 := fun heq => hrt0 (by rw [mul_assoc, heq, mul_zero])
  exact hkill (op r * z) (L.smul_mem (op r) hLz) (fun hz' => hzr (congrArg unop hz')) hyr

private theorem not_singular_of_gl {j : ι} (h : Frame e) (hej : e j ≠ 0)
    {x : R} (hx : SerialOre.GL e j x) : x ∉ Z := by
  intro hxZ
  have he := mem_rightSingular.mp hxZ
  let L : Ideal Rᵐᵒᵖ := Ideal.span {op (e j)}
  have hL : L ≠ ⊥ := fun h0 => hej (congrArg unop (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨z, ⟨hzx, hzL⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (he L hL)
  have heop : IsIdempotentElem (op (e j)) := h.mop.idem j
  have hf := (TauCeti.mem_span_singleton_iff_mul_eq_self heop).mp hzL
  exact hz0 (unop_injective (hx _ (congrArg unop hf)
    (congrArg unop (mem_leftAnnihilator_singleton.mp hzx))))

private theorem cancelFactor_of_rightUniform (h : Frame e) (hu : RightUniform e) :
    CancelFactor e := by
  intro i j v w _ _ _ hwL hwR hei hdL _ b hb hvb
  by_contra hb0
  have hej : e j ≠ 0 := fun h0 => hb0 (by rw [← hb, h0, zero_mul])
  have hw0 : w ≠ 0 := fun h0 => hei (hdL _ (h.idem i) (by rw [h0, mul_zero, zero_mul]))
  obtain ⟨r, t, heq, hne⟩ := right_intersect (h.coi.idem j) (hu j hej) hb hwL hb0 hw0
  have hz : (v * w) * (e i * t) = 0 := by
    -- The right factor of the nonzero intersection may be projected to the source row.
    rw [mul_assoc v w, ← mul_assoc w, hwR, ← heq, ← mul_assoc, hvb, zero_mul]
  have h0 := hdL _ (by rw [← mul_assoc, h.idem]) hz
  exact hne (by rw [heq, ← hwR, mul_assoc, h0, mul_zero])

private theorem uniform_of_map_le {S : Type*} [Ring S] {N M : Ideal S} {f : S →ₗ[S] S}
    (hN : N ≠ ⊥) (hu : IsUniformSubmodule M) (hNM : Submodule.map f N ≤ M)
    (hker : ∀ z ∈ N, f z = 0 → z = 0) : IsUniformSubmodule N := by
  refine ⟨hN, fun A B hA hB hA0 hB0 => ?_⟩
  have hne (K : Submodule S S) (hK : K ≤ N) (hK0 : K ≠ ⊥) : K.map f ≠ ⊥ := by
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hK0
    exact (Submodule.ne_bot_iff _).mpr
      ⟨f z, Submodule.mem_map_of_mem hz, fun hz' => hz0 (hker z (hK hz) hz')⟩
  obtain ⟨w, ⟨hwA, hwB⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp
    (hu.2 _ _ ((Submodule.map_mono hA).trans hNM) ((Submodule.map_mono hB).trans hNM)
      (hne A hA hA0) (hne B hB hB0))
  obtain ⟨a, haM, ha⟩ := Submodule.mem_map.mp hwA
  obtain ⟨b, hbM, hb⟩ := Submodule.mem_map.mp hwB
  have hab : a = b := sub_eq_zero.mp (hker _ (N.sub_mem (hA haM) (hB hbM))
    (by rw [map_sub, ha, hb, sub_self]))
  exact (Submodule.ne_bot_iff _).mpr ⟨a, ⟨haM, hab ▸ hbM⟩, fun h => hw0 (by rw [← ha, h, map_zero])⟩

private theorem comparison_mod_singular (h : Frame e) (hu : RightUniform e)
    (hpot : IsSemipotentRing Rᵐᵒᵖ) (hcs : IsCSRing Rᵐᵒᵖ)
    {i j k : ι} (hjk : j ≠ k) {x y : R}
    (hix : e i * x = x) (hiy : e i * y = y) (hxj : x * e j = x) (hyk : y * e k = y)
    (hxZ : x ∉ Z) (hyZ : y ∉ Z) :
    (∃ q, x - y * q ∈ Z) ∨ ∃ q, y - x * q ∈ Z := by
  have hx0 : x ≠ 0 := fun hx => hxZ (hx ▸ (rightSingularIdeal R).zero_mem)
  have hy0 : y ≠ 0 := fun hy => hyZ (hy ▸ (rightSingularIdeal R).zero_mem)
  have hi0 : e i ≠ 0 := fun hi => hx0 (by rw [← hix, hi, zero_mul])
  have hj0 : e j ≠ 0 := fun hj => hx0 (by rw [← hxj, hj, mul_zero])
  have hy := gl_of_not_singular h hu hyk hyZ
  obtain ⟨r, t, hrt, hrt0⟩ := right_intersect (h.coi.idem i) (hu i hi0) hix hiy hx0 hy0
  let b := e j * r
  let c := e k * t
  let z := b + c
  have hb : e j * b = b := by rw [show b = e j * r by rfl, ← mul_assoc, h.idem]
  have hc : e k * c = c := by rw [show c = e k * t by rfl, ← mul_assoc, h.idem]
  have hbc : x * b = y * c := by
    change x * (e j * r) = y * (e k * t)
    rw [← mul_assoc, ← mul_assoc, hxj, hyk, hrt]
  have hb0 : b ≠ 0 := fun hz => hrt0 (by
    rw [show x * r = x * b by change _ = x * (e j * r); rw [← mul_assoc, hxj], hz, mul_zero])
  have hjc : e j * c = 0 := by
    change e j * (e k * t) = 0
    rw [← mul_assoc, h.ortho hjk, zero_mul]
  have hkb : e k * b = 0 := by
    change e k * (e j * r) = 0
    rw [← mul_assoc, h.ortho hjk.symm, zero_mul]
  have hzj : e j * z = b := by
    change e j * (b + c) = b
    rw [mul_add, hb, hjc, add_zero]
  have hzk : e k * z = c := by
    change e k * (b + c) = c
    rw [mul_add, hkb, hc, zero_add]
  let N : Ideal Rᵐᵒᵖ := Ideal.span {op z}
  have hN0 : N ≠ ⊥ := fun hbot => hb0 (by
    rw [← hzj, show z = 0 from congrArg unop (Ideal.span_singleton_eq_bot.mp hbot), mul_zero])
  have hz_rel (a : Rᵐᵒᵖ) (ha : a ∈ N) : x * (e j * a.unop) = y * (e k * a.unop) := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp ha
    have hq' : z * q.unop = a.unop := congrArg unop hq
    rw [← hq', ← mul_assoc (e j), ← mul_assoc (e k), hzj, hzk]
    simpa only [mul_assoc] using congrArg (· * q.unop) hbc
  let p := LinearMap.mulRight (Rᵐᵒᵖ) (op (e j))
  have hpu : Submodule.map p N ≤ (Ideal.span {op (e j)} : Ideal Rᵐᵒᵖ) := by
    rintro a ha
    obtain ⟨q, _, rfl⟩ := Submodule.mem_map.mp ha
    exact Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩
  have hsum : IsIdempotentElem (op (e j) + op (e k)) := by
    change (op (e j) + op (e k)) * (op (e j) + op (e k)) = op (e j) + op (e k)
    simp only [mul_add, add_mul, h.mop.idem, h.mop.ortho hjk, h.mop.ortho hjk.symm,
      add_zero, zero_add]
  have hle : N ≤ (Ideal.span {op (e j) + op (e k)} : Ideal Rᵐᵒᵖ) :=
    span_le_span_idem hsum (by
      apply unop_injective
      change (e j + e k) * z = z
      rw [add_mul, hzj, hzk])
  have hfix (a : Rᵐᵒᵖ) (ha : a ∈ N) : (e j + e k) * a.unop = a.unop :=
    congrArg unop ((TauCeti.mem_span_singleton_iff_mul_eq_self hsum).mp (hle ha))
  have hNu := uniform_of_map_le hN0 (hu j hj0) hpu (fun a ha hpa => by
    have hpa' : e j * a.unop = 0 := congrArg unop hpa
    have haf := hfix a ha
    rw [add_mul, hpa', zero_add] at haf
    apply unop_injective
    have hya := (hz_rel a ha).symm
    rw [haf, hpa', mul_zero] at hya
    exact hy _ haf hya)
  rcases projection_relation hpot hcs hsum hNu hle with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hbq : b = q.unop * c := by
      have hh := congrArg unop (hq (op z) (Ideal.mem_span_singleton_self _))
      change e j * z = q.unop * (e k * z) at hh
      simpa only [hzj, hzk] using hh
    let p := q.unop * e k
    have hpc : p * c = b := by change q.unop * e k * c = b; rw [mul_assoc, hc, hbq]
    refine Or.inr ⟨p, ?_⟩
    by_contra hp
    have hpc0 : c = 0 := gl_of_not_singular h hu
      (show (y - x * p) * e k = y - x * p from by
        simp only [p, sub_mul, mul_assoc, h.idem, hyk]) hp c hc
        (by rw [sub_mul, mul_assoc, hpc, hbc, sub_self])
    exact hb0 (by rw [hbq, hpc0, mul_zero])
  · have hcq : c = q.unop * b := by
      have hh := congrArg unop (hq (op z) (Ideal.mem_span_singleton_self _))
      change e k * z = q.unop * (e j * z) at hh
      simpa only [hzj, hzk] using hh
    let p := q.unop * e j
    have hpb : p * b = c := by change q.unop * e j * b = c; rw [mul_assoc, hb, hcq]
    refine Or.inl ⟨p, ?_⟩
    by_contra hp
    exact hb0 (gl_of_not_singular h hu
      (show (x - y * p) * e j = x - y * p from by
        simp only [p, sub_mul, mul_assoc, h.idem, hxj]) hp b hb
        (by rw [sub_mul, mul_assoc, hpb, hbc, sub_self]))

private theorem rightSingular_le_jacobson (hpot : IsSemipotentRing R) :
    Z ≤ Ring.jacobson R := by
  intro x hx
  by_contra hxJ
  obtain ⟨f, hf, hfx, hf0⟩ := hpot x hxJ
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hfx
  have hfZ : f ∈ Z := ha ▸ (rightSingularIdeal R).mul_mem_left a hx
  exact hf0 (congrArg unop (SerialOreReversal.eq_zero_of_idem_mem_singularIdeal
    (congrArg op hf.eq) (TwoSidedIdeal.mem_unop_iff.mp hfZ)))

private theorem map_frame {S : Type*} [Ring S] (h : Frame e) (f : R →+* S) :
    Frame (fun i => f (e i)) :=
  ⟨⟨⟨fun i => (h.coi.idem i).map f, fun i j hij => by
      change f (e i) * f (e j) = 0
      rw [← map_mul, h.ortho hij, map_zero]⟩,
    by rw [← map_sum, h.sum_eq, map_one]⟩⟩

private theorem quotient_rowComparable (h : Frame e) (hu : RightUniform e)
    (hpot : IsSemipotentRing Rᵐᵒᵖ) (hcs : IsCSRing Rᵐᵒᵖ) :
    RowComparable (fun i => Ideal.Quotient.mk Z (e i)) := by
  let π := Ideal.Quotient.mk Z
  intro i j k hjk a b haL hbL haR hbR
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective b
  let x := e i * x₀ * e j
  let y := e i * y₀ * e k
  have hx : π x = a := by
    change π (e i * x₀ * e j) = a
    rw [map_mul, map_mul, hx₀, haL, haR]
  have hy : π y = b := by
    change π (e i * y₀ * e k) = b
    rw [map_mul, map_mul, hy₀, hbL, hbR]
  by_cases hxZ : x ∈ Z
  · exact Or.inl ⟨0, by rw [mul_zero, ← hx]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hxZ⟩
  by_cases hyZ : y ∈ Z
  · exact Or.inr ⟨0, by rw [mul_zero, ← hy]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hyZ⟩
  have hL (z : R) (l : ι) : e i * (e i * z * e l) = e i * z * e l :=
    by simp only [← mul_assoc, h.idem]
  have hR (z : R) (l : ι) : (e i * z * e l) * e l = e i * z * e l :=
    by simp only [mul_assoc, h.idem]
  rcases comparison_mod_singular h hu hpot hcs hjk
    (hL x₀ j) (hL y₀ k) (hR x₀ j) (hR y₀ k) hxZ hyZ with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨π q, by rw [← hx, ← hy, ← map_mul, Ideal.Quotient.eq]; exact hq⟩
  · exact Or.inr ⟨π q, by rw [← hx, ← hy, ← map_mul, Ideal.Quotient.eq]; exact hq⟩

private theorem isUnit_of_quotient_isUnit (hZ : Z ≤ Ring.jacobson R) {s : R}
    (hs : IsUnit (Ideal.Quotient.mk Z s)) : IsUnit s := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ Z)
  apply isUnit_of_mul_sub_one_mem_jacobson
    (v := t)
  · apply hZ
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, map_one, ht, ← hu, Units.mul_inv, sub_self]
  · apply hZ
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, map_one, ht, ← hu, Units.inv_mul, sub_self]

/-- A regular element diagonal modulo the right singular ideal becomes diagonal by one
unit multiplier. Comparability in each column supplies the coefficients, which are singular
because the diagonal entry is injective on its row. -/
private theorem lift_diagonal (h : Frame e) (hcu : ∀ i, CU (e i)) (hu : RightUniform e)
    (hZ : Z ≤ Ring.jacobson R) {d : R} (hd : d ∈ nonZeroDivisors R)
    (hdiag : ∀ i j, i ≠ j → e i * d * e j ∈ Z) :
    ∃ W : R, IsUnit W ∧ ∀ i j, i ≠ j → e i * (W * d) * e j = 0 := by
  classical
  let t (j : ι) := e j * d * e j
  let x (j : ι) := d * e j - t j
  have htL (j : ι) : e j * t j = t j := by simp only [t, ← mul_assoc, h.idem]
  have htR (j : ι) : t j * e j = t j := by simp only [t, mul_assoc, h.idem]
  have hxR (j : ι) : x j * e j = x j := by simp only [x, sub_mul, mul_assoc d, h.idem, htR]
  have hxZ (j : ι) : x j ∈ Z := by
    change d * e j - t j ∈ Z
    rw [h.col_eq d j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i hi => hdiag i j (Finset.ne_of_mem_erase hi)
  have hc (j : ι) : ∃ c ∈ Z, c * e j = c ∧ x j = c * t j := by
    by_cases hj : e j = 0
    · exact ⟨0, (rightSingularIdeal R).zero_mem, by simp, by simp [x, t, hj]⟩
    have hdZ : d * e j ∉ Z := not_singular_of_gl h hj fun b hb hdb =>
      (mem_nonZeroDivisors_iff.mp hd).1 _ (by rwa [mul_assoc, hb] at hdb)
    have htZ : t j ∉ Z := fun hz => hdZ (by
      have hh := (rightSingularIdeal R).add_mem (hxZ j) hz
      rwa [show x j + t j = d * e j by simp only [x, sub_add_cancel]] at hh)
    rcases hcu j _ _ (hxR j) (htR j) with ⟨c₀, hc₀⟩ | ⟨c₀, hc₀⟩
    · let c := c₀ * e j
      have hcR : c * e j = c := by simp only [c, mul_assoc, h.idem]
      have hct : x j = c * t j := by rw [show c = c₀ * e j by rfl, mul_assoc, htL, ← hc₀]
      refine ⟨c, ?_, hcR, hct⟩
      by_contra hcZ
      have hcg := gl_of_not_singular h hu hcR hcZ
      have htg := gl_of_not_singular h hu (htR j) htZ
      apply not_singular_of_gl h hj (x := c * t j) ?_ (hct ▸ hxZ j)
      intro b hb hkill
      exact htg b hb (hcg _ (by rw [← mul_assoc, htL]) (by rwa [← mul_assoc]))
    · exact (htZ (hc₀.symm ▸ (rightSingularIdeal R).mul_mem_left c₀ (hxZ j))).elim
  choose c hcZ hcR hct using hc
  let D := ∑ j, t j
  let N := ∑ j, c j
  have hND : N ∈ Z := Submodule.sum_mem _ fun i _ => hcZ i
  have hunit : IsUnit (1 + N) := by
    simpa only [sub_neg_eq_add] using
      TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (neg_mem (hZ hND))
  have hDj (j : ι) : D * e j = t j := by
    change (∑ i, t i) * e j = t j
    rw [Finset.sum_mul, Finset.sum_eq_single j, htR]
    · intro i _ hij
      rw [← htR i, mul_assoc, h.ortho hij, mul_zero]
    · simp
  have hNj (j : ι) : N * e j = c j := by
    change (∑ i, c i) * e j = c j
    rw [Finset.sum_mul, Finset.sum_eq_single j, hcR]
    · intro i _ hij
      rw [← hcR i, mul_assoc, h.ortho hij, mul_zero]
    · simp
  have hD : (1 + N) * D = d := by
    rw [← h.mul_sum_eq ((1 + N) * D), ← h.mul_sum_eq d]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hDj, add_mul, one_mul, ← htL j, ← mul_assoc N, hNj, htL, ← hct]
    change t j + (d * e j - t j) = d * e j
    abel
  obtain ⟨u, hu₀⟩ := hunit
  refine ⟨↑u⁻¹, (u⁻¹).isUnit, fun i j hij => ?_⟩
  rw [← hD, ← hu₀, ← mul_assoc (↑u⁻¹ : R), Units.inv_mul, one_mul, mul_assoc, hDj,
    show t j = e j * d * e j from rfl, ← mul_assoc, ← mul_assoc, h.ortho hij, zero_mul, zero_mul]

theorem leftOre_of_rightCS (h77 : P_77.left R) (hcs : P_110.right R) : P_94.left R := by
  obtain ⟨ι, _, e, he, hcu⟩ := exists_family_left h77
  let h : Frame e := ⟨he⟩
  have h25 := T_75_of_left h77
  have hcs' := isCSRing_of_P_110 (R := Rᵐᵒᵖ) hcs
  have hu := rightUniform_of_rightCS h hcu hcs'
  have hZ := rightSingular_le_jacobson (isSemipotentRing_of_p25 h25)
  let π := Ideal.Quotient.mk Z
  have hrow := quotient_rowComparable h hu (isSemipotentRing_of_p25 (P_25.symmetric h25)) hcs'
  have hcol (i : ι) : CU (π (e i)) :=
    SerialOreReversal.cu_map_of_surjective π Ideal.Quotient.mk_surjective (hcu i) (he.idem i)
  apply leftOre_of_diagonalization h hcu (cancelFactor_of_rightUniform h hu)
  intro s hs
  obtain ⟨U₀, V₀, hU₀, hV₀, n, hn, hdiag⟩ :=
    (map_frame h π).exists_pow_diag hrow hcol (π s)
  obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective U₀
  obtain ⟨V, hV⟩ := Ideal.Quotient.mk_surjective V₀
  have hU' := isUnit_of_quotient_isUnit hZ (hU.symm ▸ hU₀)
  have hV' := isUnit_of_quotient_isUnit hZ (hV.symm ▸ hV₀)
  refine ⟨U, V, hU', hV', n, hn, ?_⟩
  refine lift_diagonal h hcu hu hZ
    (pow_mem (mul_mem (mul_mem hU'.mem_nonZeroDivisors hs) hV'.mem_nonZeroDivisors) n) ?_
  intro i j hij
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (e i * (U * s * V) ^ n * e j) = 0
  rw [map_mul, map_mul, map_pow, map_mul, map_mul, hU, hV]
  exact hdiag i j hij

end RightCS

end DartLean.SerialCSOre
