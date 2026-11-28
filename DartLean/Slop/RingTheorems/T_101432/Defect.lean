module

public import DartLean.Slop.FPF.BiregularTop
public import DartLean.Slop.FPF.RelativeCoherentDefect
public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingTheorems.T_132
public import DartLean.Slop.RingTheorems.T_152
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.RingTheorems.T_101432.FiniteWords

/-! # Regular elements and radical Peirce defects in FPF rings -/

@[expose] public section

namespace DartLean.FPFRadicalOre

open MulOpposite FPFBireg FPFRelativeCoherentDefect

variable {R : Type*} [Ring R]
local notation "J" => Ring.jacobson R
local notation "B" => R ⧸ J
local notation "π" => Ideal.Quotient.mk J

private theorem unit_of_quotient_inv {a b : R}
    (h₁ : π a * π b = 1) (h₂ : π b * π a = 1) : IsUnit a := by
  apply isUnit_of_mul_sub_one_mem_jacobson (v := b)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, h₁, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, h₂, sub_self]

private theorem idem_mem_Igen_of_top {p e : R} (hp : IsIdempotentElem p)
    (h : π p ∈ Igen (π e)) : p ∈ Igen e := by
  obtain ⟨z, hz, hπ⟩ := exists_preimage_Igen e h
  change z ∈ Igen e at hz
  let w := p * z * p + (1 - p)
  have htop : π w = 1 := by
    simp only [w, map_add, map_sub, map_one, map_mul, hπ, (hp.map π).eq]
    abel
  have hw := unit_of_quotient_inv (a := w) (b := 1) (by simp [htop]) (by simp [htop])
  obtain ⟨v, hv⟩ := hw.exists_right_inv
  have hwp : p * w = p * z * p := by
    simp only [w, mul_add, mul_sub, mul_one, hp.eq]
    rw [← mul_assoc, ← mul_assoc, hp.eq, sub_self, add_zero]
  have hz' : p * z * p ∈ Igen e :=
    Igen_mul_mem ((Igen e).smul_mem p hz) p
  have hv' := Igen_mul_mem hz' v
  rwa [← hwp, mul_assoc, hv, mul_one] at hv'

private theorem defect_support_le (h50 : P_50 R) (hFPF : P_79.right R)
    {e f h : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hfh : f * h = h) (hinj : ∀ x : R, e * x = x → h * x = 0 → x = 0) :
    e ∈ Igen f := by
  obtain ⟨c, hc, hci, hcc, hec⟩ := FPFBiregularTop.exists_central_support h50
    (Or.inr hFPF) (he.map π)
  obtain ⟨d, hd, hdi, hdc, hfd⟩ := FPFBiregularTop.exists_central_support h50
    (Or.inr hFPF) (hf.map π)
  let q := c * (1 - d)
  have hcomm : Commute c (1 - d) := (Commute.one_right c).sub_right (hcc d)
  have hq : IsIdempotentElem q := by
    change q * q = q
    dsimp [q]
    calc
      _ = c * ((1 - d) * c) * (1 - d) := by noncomm_ring
      _ = (c * c) * ((1 - d) * (1 - d)) := by rw [← hcomm.eq]; noncomm_ring
      _ = _ := by rw [hci.eq, hdi.one_sub.eq]
  have hq0 : q = 0 := by
    by_contra hqne
    obtain ⟨p, hpi, hp⟩ := (T_132.mp h50).1 q hq
    let S : Ideal Rᵐᵒᵖ := Ideal.span {op p}
    let I : Ideal B := Ideal.span {q}
    obtain ⟨x, hx, hxne⟩ := exists_ne_zero_mem_rightCore hFPF S I
      (Ideal.mem_span_singleton_self q) hqne (fun a ha z hz => by
        have hap : a * p = 0 := ha p (Ideal.mem_span_singleton_self _)
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        have haq : π a * q = 0 := by rw [← hp, ← map_mul, hap, map_zero]
        have hqc : Commute q r := (hcc r).mul_left ((Commute.one_left r).sub_left (hdc r))
        rw [← hqc.eq, ← mul_assoc, haq, zero_mul])
    have hfix (y : R) (hy : y ∈ rightCore S) : p * y = y := by
      have : op y ∈ S := by simpa using (mem_rightCore.mp hy) 1
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp this
      have hr' : p * r.unop = y := congrArg unop hr
      rw [← hr', ← mul_assoc, hpi.eq]
    have hpf0 : π (p * f * p) = 0 := by
      rw [map_mul, map_mul, hp]
      have hdf : d * π f = π f := (hdc _).eq.trans hfd
      have hqf : q * π f = 0 := by
        rw [show q * π f = c * ((1 - d) * π f) by simp only [q, mul_assoc],
          sub_mul, one_mul, hdf, sub_self, mul_zero]
      rw [hqf, zero_mul]
    have hu := unit_of_quotient_inv (a := 1 - p * f * p) (b := 1)
      (by simp [hpf0]) (by simp [hpf0])
    have hkill (y : R) (hy : y ∈ rightCore S) : f * y = 0 := by
      have hy' := hfix _ (TwoSidedIdeal.mul_mem_left _ _ _ hy : f * y ∈ rightCore S)
      have hn : (1 - p * f * p) * (f * y) = 0 := by
        rw [sub_mul, one_mul, mul_assoc (p * f), hy', mul_assoc p, ← mul_assoc f,
          hf.eq, hy', sub_self]
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      simpa [← mul_assoc, hv] using congrArg (v * ·) hn
    have hpI : p ∈ Igen e :=
      idem_mem_Igen_of_top hpi (hp.symm ▸ Igen_mul_mem hc (1 - d))
    have hxI : ∀ z ∈ Igen e, z * x = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, rfl⟩ := hz
        have hb := TwoSidedIdeal.mul_mem_left (rightCore S) b x hx
        have hf' : h * (e * (b * x)) = 0 := by
          calc
            _ = f * (h * (e * (b * x))) := by rw [← mul_assoc f, hfh]
            _ = 0 := hkill _ (TwoSidedIdeal.mul_mem_left _ _ _
              (TwoSidedIdeal.mul_mem_left _ _ _ hb))
        have hn' := hinj _ (by rw [← mul_assoc, he.eq]) hf'
        rwa [mul_assoc]
      | zero => exact zero_mul _
      | add _ _ _ _ ha hb => simp [add_mul, ha, hb]
      | smul a z _ hz => simpa [smul_eq_mul, mul_assoc] using congrArg (a * ·) hz
    exact hxne ((hfix x hx).symm.trans (hxI p hpI))
  have hcd : c * d = c := by
    change c * (1 - d) = 0 at hq0
    rw [mul_sub, mul_one, sub_eq_zero] at hq0
    exact hq0.symm
  apply idem_mem_Igen_of_top he
  have hfix : π e * d = π e := by rw [← hec, mul_assoc, hcd, hec]
  exact hfix ▸ (Igen (π f)).smul_mem (π e) hd

/-- Inverting the two complementary Peirce blocks modulo the radical gives an actual
partial inverse between those blocks. -/
private theorem exists_partial_inv {E F d v : R}
    (hE : IsIdempotentElem E) (hF : IsIdempotentElem F)
    (hFd : F * d = d) (hdE : d * E = d) (hEv : E * v = v) (hvF : v * F = v)
    (h₁ : π v * π d = π E) (h₂ : π d * π v = π F) :
    ∃ w : R, E * w = w ∧ w * F = w ∧ w * d = E ∧ d * w = F := by
  let a := v * d + (1 - E)
  let b := d * v + (1 - F)
  have ha : π a = 1 := by simp [a, h₁]
  have hb : π b = 1 := by simp [b, h₂]
  obtain ⟨i, hi⟩ := (unit_of_quotient_inv (a := a) (b := 1)
    (by simp [ha]) (by simp [ha])).exists_left_inv
  obtain ⟨j, hj⟩ := (unit_of_quotient_inv (a := b) (b := 1)
    (by simp [hb]) (by simp [hb])).exists_right_inv
  let l := E * i * v
  let r := v * j * F
  have hal : a * E = v * d := by
    simp only [a, add_mul, mul_assoc v, hdE, sub_mul, one_mul, hE.eq, sub_self, add_zero]
  have hbr : F * b = d * v := by
    simp only [b, mul_add, ← mul_assoc F d, hFd, mul_sub, mul_one, hF.eq, sub_self, add_zero]
  have hl : l * d = E := by
    calc
      _ = E * (i * (a * E)) := by simp only [l, hal, mul_assoc]
      _ = E := by rw [← mul_assoc i, hi, one_mul, hE.eq]
  have hr : d * r = F := by
    calc
      _ = ((F * b) * j) * F := by simp only [r, hbr, mul_assoc]
      _ = F := by rw [mul_assoc F, hj, mul_one, hF.eq]
  have hlF : l * F = l := by simp only [l, mul_assoc, hvF]
  have hlE : E * l = l := by simp only [l, ← mul_assoc, hE.eq]
  have hrE : E * r = r := by simp only [r, ← mul_assoc, hEv]
  have hEq : l = r := by rw [← hlF, ← hr, ← mul_assoc, hl, hrE]
  exact ⟨l, hlE, hlF, hl, by rw [hEq, hr]⟩

private theorem regular_defect (h50 : P_50 R) (s : R) :
    ∃ e f h : R, IsIdempotentElem e ∧ IsIdempotentElem f ∧ h ∈ J ∧
      f * h = h ∧ h * e = h ∧
      (s ∈ nonZeroDivisors R →
        (∀ x : R, e * x = x → h * x = 0 → x = 0) ∧
        (∀ y : R, y * f = y → y * h = 0 → y = 0)) ∧
      (e = 0 → f = 0 → IsUnit s) := by
  obtain ⟨b₀, hb₀⟩ := h50.2 (π s)
  let a := π s
  let b := b₀ * a * b₀
  have ha : a * b * a = a := by
    change (π s) * (b₀ * (π s) * b₀) * (π s) = π s
    calc
      _ = (π s * b₀ * π s) * b₀ * π s := by noncomm_ring
      _ = _ := by rw [← hb₀, ← hb₀]
  have hba : IsIdempotentElem (b * a) := by
    change (b * a) * (b * a) = b * a
    rw [mul_assoc b, ← mul_assoc a, ha]
  have hab : IsIdempotentElem (a * b) := by
    change (a * b) * (a * b) = a * b
    rw [← mul_assoc, ha]
  obtain ⟨e, he, hpe⟩ := (T_132.mp h50).1 _ hba.one_sub
  obtain ⟨f, hf, hpf⟩ := (T_132.mp h50).1 _ hab.one_sub
  let E := 1 - e
  let F := 1 - f
  have hE : IsIdempotentElem E := he.one_sub
  have hF : IsIdempotentElem F := hf.one_sub
  have hπE : π E = b * a := by simp [E, hpe]
  have hπF : π F = a * b := by simp [F, hpf]
  have hse : π s * π e = 0 := by
    rw [hpe]
    change a * (1 - b * a) = 0
    rw [mul_sub, mul_one, ← mul_assoc, ha, sub_self]
  have hfs : π f * π s = 0 := by
    rw [hpf]
    change (1 - a * b) * a = 0
    rw [sub_mul, one_mul, ha, sub_self]
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective b
  let d := F * s * E
  let v := E * b' * F
  have hπd : π d = a := by
    simp only [d, map_mul, hπF, hπE]
    change (a * b) * a * (b * a) = a
    rw [ha, ← mul_assoc, ha]
  have hbb : b * a * b = b := by
    change b₀ * a * b₀ * a * (b₀ * a * b₀) = b₀ * a * b₀
    have hh : a * b₀ * a = a := hb₀.symm
    calc
      _ = b₀ * (a * b₀ * a) * b₀ * a * b₀ := by noncomm_ring
      _ = b₀ * a * b₀ * a * b₀ := by rw [hh]
      _ = b₀ * (a * b₀ * a) * b₀ := by noncomm_ring
      _ = _ := by rw [hh]
  have hπv : π v = b := by
    simp only [v, map_mul, hπE, hπF, hb', hbb]
    rw [← mul_assoc, hbb]
  obtain ⟨w, hEw, hwF, hwd, hdw⟩ := exists_partial_inv (d := d) (v := v) hE hF
    (by dsimp [d]; rw [← mul_assoc, ← mul_assoc, hF.eq])
    (by dsimp [d]; rw [mul_assoc, hE.eq])
    (by dsimp [v]; rw [← mul_assoc, ← mul_assoc, hE.eq])
    (by dsimp [v]; rw [mul_assoc, hF.eq])
    (by rw [hπv, hπd, hπE]) (by rw [hπd, hπv, hπF])
  let k := f * s * E
  let l := F * s * e
  let h := f * s * e - k * w * l
  have hfh : f * h = h := by
    dsimp [h, k]; rw [mul_sub]
    simp only [← mul_assoc, hf.eq]
  have hhe : h * e = h := by
    dsimp [h, l]; rw [sub_mul]
    simp only [mul_assoc, he.eq]
  have hj : h ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [h, k, map_mul, hfs]
  refine ⟨e, f, h, he, hf, hj, hfh, hhe, ?_, ?_⟩
  · intro hs
    -- Subtract the complementary component of a putative defect kernel vector.
    have ef0 : e * E = 0 := by dsimp [E]; rw [mul_sub, mul_one, he.eq, sub_self]
    have ff0 : F * f = 0 := by dsimp [F]; rw [sub_mul, one_mul, hf.eq, sub_self]
    have hd : s * w = k * w + F := by
      have hd' : F * (s * w) = F := by
        calc
          _ = d * w := by simp only [d, mul_assoc, hEw]
          _ = _ := hdw
      have hk' : f * (s * w) = k * w := by simp only [k, mul_assoc, hEw]
      dsimp [F] at hd'
      rw [sub_mul, one_mul, hk', sub_eq_iff_eq_add] at hd'
      rw [hd', add_comm]
    have hw' : w * s = w * l + E := by
      have hw'' : w * (s * E) = E := by
        calc
          _ = w * d := by simp only [d, mul_assoc, ← mul_assoc w F, hwF]
          _ = _ := hwd
      have hl' : w * (s * e) = w * l := by simp only [l, ← mul_assoc, hwF]
      dsimp [E] at hw''
      simp only [mul_sub, mul_one, hl', sub_eq_iff_eq_add] at hw''
      rw [hw'', add_comm]
    have hident : s * (e - w * l) = h := by
      rw [mul_sub, ← mul_assoc, hd, add_mul]
      have hFl : F * l = l := by dsimp [l]; rw [← mul_assoc, ← mul_assoc, hF.eq]
      rw [hFl]
      dsimp [h, l, F]
      noncomm_ring
    have hident' : (f - k * w) * s = h := by
      rw [sub_mul, mul_assoc, hw', mul_add]
      have hkE : k * E = k := by dsimp [k]; rw [mul_assoc, hE.eq]
      rw [hkE]
      dsimp [h, k, E]
      noncomm_ring
    constructor
    · intro x hex hh
      have hz : (e - w * l) * x = 0 := by
        apply (mem_nonZeroDivisors_iff.mp hs).1
        rwa [← mul_assoc, hident]
      have hew : e * w = 0 := by rw [← hEw, ← mul_assoc, ef0, zero_mul]
      have hproj : e * (e - w * l) = e := by rw [mul_sub, he.eq, ← mul_assoc, hew, zero_mul, sub_zero]
      have hzero := congrArg (e * ·) hz
      rwa [← mul_assoc, hproj, hex, mul_zero] at hzero
    · intro y hyf hh
      have hz : y * (f - k * w) = 0 := by
        apply (mem_nonZeroDivisors_iff.mp hs).2
        rwa [mul_assoc, hident']
      have hwf : w * f = 0 := by rw [← hwF, mul_assoc, ff0, mul_zero]
      have hproj : (f - k * w) * f = f := by rw [sub_mul, hf.eq, mul_assoc, hwf, mul_zero, sub_zero]
      have hzero := congrArg (· * f) hz
      rwa [mul_assoc, hproj, hyf, zero_mul] at hzero
  · intro he₀ hf₀
    have h₁ : π s * π b' = 1 := by
      rw [hb']
      have hh := hpf
      rw [hf₀, map_zero, eq_comm, sub_eq_zero] at hh
      exact hh.symm
    have h₂ : π b' * π s = 1 := by
      rw [hb']
      have hh := hpe
      rw [he₀, map_zero, eq_comm, sub_eq_zero] at hh
      exact hh.symm
    exact unit_of_quotient_inv h₁ h₂


/-- Membership in the two-sided ideal generated by (f) admits a finite family
of left multipliers testing whether a given element annihilates that member. -/
private theorem finite_tests {f e : R} (he : e ∈ Igen f) :
    ∃ U : Finset R, ∀ x : R, (∀ u ∈ U, x * u * f = 0) → x * e = 0 := by
  classical
  induction he using Submodule.span_induction with
  | mem e h =>
    obtain ⟨b, rfl⟩ := h
    refine ⟨{1}, fun x hx => ?_⟩
    have hz : x * f = 0 := by simpa using hx 1 (Finset.mem_singleton_self 1)
    rw [← mul_assoc, hz, zero_mul]
  | zero => exact ⟨∅, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨U, hU⟩ := hx
    obtain ⟨V, hV⟩ := hy
    refine ⟨U ∪ V, fun a ha => ?_⟩
    rw [mul_add, hU _ (fun u hu => ha _ (Finset.mem_union_left _ hu)),
      hV _ (fun v hv => ha _ (Finset.mem_union_right _ hv)), zero_add]
  | smul a e _ he =>
    obtain ⟨U, hU⟩ := he
    refine ⟨U.image (a * ·), fun x hx => ?_⟩
    change x * (a * e) = 0
    rw [← mul_assoc]
    apply hU
    intro u hu
    rw [mul_assoc x a]
    exact hx _ (Finset.mem_image_of_mem _ hu)

/-- A finite set of radical coefficients can propagate a nonzero element of a
nonzero cokernel summand through all word lengths. -/
private theorem defect_words {e f h : R} (he : e ∈ Igen f)
    (hJ : h ∈ J) (hhe : h * e = h)
    (hinj : ∀ y : R, y * f = y → y * h = 0 → y = 0)
    (hf : IsIdempotentElem f) (hf0 : f ≠ 0) :
    ∃ S : Finset R, (∀ a ∈ S, a ∈ J) ∧
      ∀ n : ℕ, ∃ xs : List R, xs.length = n ∧ (∀ a ∈ xs, a ∈ S) ∧ xs.prod ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ := finite_tests he
  let S := U.image fun u => h * u * f
  have step (y : R) (hy : y * f = y) (hy0 : y ≠ 0) :
      ∃ a ∈ S, y * a * f = y * a ∧ y * a ≠ 0 := by
    have hne : y * h ≠ 0 := fun hz => hy0 (hinj _ hy hz)
    have hex : ∃ u ∈ U, y * h * u * f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (by simpa [mul_assoc, hhe] using hU (y * h) hc)
    obtain ⟨u, hu, hn⟩ := hex
    refine ⟨h * u * f, Finset.mem_image_of_mem _ hu, ?_, ?_⟩
    · simp only [mul_assoc, hf.eq]
    · simpa only [mul_assoc] using hn
  refine ⟨S, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hJ)
  have result (n : ℕ) :
      ∃ xs : List R, xs.length = n ∧ (∀ a ∈ xs, a ∈ S) ∧
        (f * xs.prod) * f = f * xs.prod ∧ f * xs.prod ≠ 0 := by
    induction n with
    | zero => exact ⟨[], by simp [hf.eq, hf0]⟩
    | succ n ih =>
      obtain ⟨xs, hn, hmem, hfix, hne⟩ := ih
      obtain ⟨a, ha, hj, hne'⟩ := step _ hfix hne
      refine ⟨xs ++ [a], by simp [hn], ?_, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hmem _ hb
        · exact ha
      · simpa only [List.prod_append, List.prod_singleton, ← mul_assoc] using hj
      · simpa only [List.prod_append, List.prod_singleton, ← mul_assoc] using hne'
  intro n
  obtain ⟨xs, hn, hmem, _, hne⟩ := result n
  exact ⟨xs, hn, hmem, fun h => hne (by rw [h, mul_zero])⟩

private theorem ore_of_word_bound (hFPF : P_79.right R) (h31 : P_31 R) (h22 : P_22 R)
    (bound : ∀ S : Finset R, (∀ a ∈ S, a ∈ J) →
      ∃ n : ℕ, ∀ xs : List R, xs.length = n → (∀ a ∈ xs, a ∈ S) → xs.prod = 0) :
    P_94.left R ∧ P_94.right R := by
  have h50 := T_132.mpr ⟨T_152 h22, h31⟩
  apply P_94_left_right_of_forall_isUnit
  intro s hs
  obtain ⟨e, f, h, he, hf, hj, hfh, hhe, hI, hU⟩ := regular_defect h50 s
  obtain ⟨hL, hR⟩ := hI hs
  have hi : e ∈ Igen f := defect_support_le h50 hFPF he hf hfh hL
  have hf₀ : f = 0 := by
    by_contra hf₀
    obtain ⟨S, hS, hwords⟩ := defect_words hi hj hhe hR hf hf₀
    obtain ⟨n, hn⟩ := bound S hS
    obtain ⟨xs, hl, hm, hz⟩ := hwords n
    exact hz (hn xs hl hm)
  have hh₀ : h = 0 := by simpa [hf₀] using hfh.symm
  exact hU (hL e he.eq (by simp [hh₀])) hf₀

theorem ore_of_left_tnilpotent (hFPF : P_79.right R) (h31 : P_31 R)
    (hT : P_97.left R) : P_94.left R ∧ P_94.right R :=
  ore_of_word_bound hFPF h31 (T_153_of_left hT) (exists_word_bound hT)

private theorem opposite_prod (xs : List R) :
    (xs.reverse.map op).prod = op xs.prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih]
    simp only [List.map_singleton, List.prod_cons, List.prod_nil, mul_one, op_mul]

theorem ore_of_right_tnilpotent (hFPF : P_79.right R) (h31 : P_31 R)
    (hT : P_97.right R) : P_94.left R ∧ P_94.right R := by
  classical
  refine ore_of_word_bound hFPF h31 (T_153 (Or.inr hT)) (fun S hS => ?_)
  obtain ⟨n, hn⟩ := exists_word_bound (R := Rᵐᵒᵖ) hT (S.image op) (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (hS x hx))
  refine ⟨n, fun xs hl hm => op_injective ?_⟩
  rw [← opposite_prod]
  change (xs.reverse.map op).prod = 0
  apply hn _ (by simpa)
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact Finset.mem_image_of_mem _ (hm _ (List.mem_reverse.mp hx))

end DartLean.FPFRadicalOre
