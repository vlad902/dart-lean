module

public import DartLean.Slop.Distributive.NoetherianSerial
public import DartLean.Slop.RingTheorems.T_101345
public import DartLean.Slop.Injectivity.FIAnnihilator
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

namespace DartLean

/-! # Opposite seriality and FI-injectivity imply Ikeda–Nakayama

For each idempotent in the opposite serial decomposition, a cyclic-image split map
gives the annihilator identity on its diagonal summand. Padding the residual maps
by their complementary summands gives cyclic images to which FI-injectivity applies.
The split map is from Camillo–Nicholson–Yousif, *Ikeda-Nakayama rings*, Proposition 1.
No published source for the combined rule is known.
-/

open MulOpposite

universe u

variable {S : Type u} [Ring S]

/-- Pad an interpolation problem on one summand with a multiplier on its complement. -/
private theorem padded_factor (hf : P_108.left S) {M : Type u} [AddCommGroup M] [Module S M]
    {e c : S} (he : IsIdempotentElem e) (hc : e * c = 0)
    (φ ψ : M →ₗ[S] S) (hφ : ∀ m, φ m * e = φ m)
    (hk : ∀ m, φ m = 0 → ψ m = 0) (hψ : ∀ m, ψ m ∈ Ideal.span {c}) :
    ∃ z : S, ∀ m, ψ m = φ m * z := by
  let F := φ.coprod (LinearMap.mulRight S (1 - e))
  let G := ψ.coprod (LinearMap.mulRight S c)
  have hF (v : M × S) : F v = φ v.1 + v.2 * (1 - e) := rfl
  have hG (v : M × S) : G v = ψ v.1 + v.2 * c := rfl
  have hker (v : M × S) (hv : F v = 0) : G v = 0 := by
    have H := congrArg (· * e) hv
    have hne : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    rw [hF, add_mul, hφ, mul_assoc, hne, mul_zero, add_zero, zero_mul] at H
    rw [hF, H, zero_add] at hv
    have hz : v.2 * c = 0 := by
      have hh := congrArg (· * c) hv
      rwa [mul_assoc, sub_mul, one_mul, hc, sub_zero, zero_mul] at hh
    rw [hG, hk _ H, hz, add_zero]
  have hr : LinearMap.range G = Ideal.span {c} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rintro _ ⟨v, rfl⟩
      rw [hG]
      exact Ideal.add_mem _ (hψ _) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    · exact ⟨(0, 1), by simp [hG]⟩
  have hfg : (LinearMap.range G).FG := hr ▸ Submodule.fg_span_singleton c
  obtain ⟨z, hz⟩ := T101345.factor hf F G hker hfg
  exact ⟨z, fun m => by simpa [hF, hG] using hz (m, 0)⟩

private theorem offDiagonal (hf : P_108.left S) {M : Type u} [AddCommGroup M] [Module S M]
    {e : S} (he : IsIdempotentElem e) (φ ψ : M →ₗ[S] S)
    (hψ : ∀ m, ψ m * e = ψ m) (hk : ∀ m, φ m * (1 - e) = 0 → ψ m = 0) :
    ∃ z : S, (1 - e) * z = z ∧ ∀ m, ψ m = φ m * z := by
  let F := (LinearMap.mulRight S (1 - e)).comp φ
  have h00 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  obtain ⟨z, hz⟩ := padded_factor hf he.one_sub h00 F ψ
    (fun m => by change (φ m * (1 - e)) * (1 - e) = φ m * (1 - e); rw [mul_assoc, he.one_sub.eq])
    hk (fun m => Ideal.mem_span_singleton'.mpr ⟨ψ m, hψ m⟩)
  refine ⟨(1 - e) * z, by rw [← mul_assoc, he.one_sub.eq], fun m => ?_⟩
  exact (hz m).trans (mul_assoc _ _ _)

private theorem row_ikeda (hf : P_108.left S) {e : S} (he : IsIdempotentElem e)
    (hch : NoethSerial.CU (op e)) {B C : Ideal S} {a : S}
    (ha : ∀ t ∈ B ⊓ C, t * a = 0) :
    ∃ y : S, (∀ b ∈ B, b * y = b * (a * e)) ∧ (∀ c ∈ C, c * y = 0) := by
  let x := a * e
  have hxe : x * e = x := by rw [show x = a * e from rfl, mul_assoc, he.eq]
  have hx t (ht : t ∈ B ⊓ C) : t * x = 0 := by
    change t * (a * e) = 0
    rw [← mul_assoc, ha _ ht, zero_mul]
  have diag : (∀ b ∈ B, b * e = b → b * x = 0) ∨
      (∀ c ∈ C, c * e = c → c * x = 0) := by
    by_contra! h
    obtain ⟨⟨b, hb, hbe, hb0⟩, c, hc, hce, hc0⟩ := h
    obtain ⟨z, hzb, hzc⟩ := FIAnnihilator.exists_split_of_P_108_right
      (R := Sᵐᵒᵖ) (P_108.well_defined (RingEquiv.opOp S) hf) (op x) (op b) (op c)
      (fun r s hrs => by
        apply unop_injective
        change (r.unop * b) * x = 0
        have hrc : r.unop * b = s.unop * c := congrArg unop hrs
        exact hx _ ⟨B.mul_mem_left _ hb, hrc.symm ▸ C.mul_mem_left _ hc⟩)
    have hzb' : b * (x - z.unop) = 0 := congrArg unop hzb
    have hzc' : c * z.unop = 0 := congrArg unop hzc
    let p := e * z.unop
    let q := e * (x - z.unop)
    have hp : op p * op e = op p := by
      apply unop_injective
      change e * (e * z.unop) = e * z.unop
      rw [← mul_assoc, he.eq]
    have hq : op q * op e = op q := by
      apply unop_injective
      change e * (e * (x - z.unop)) = e * (x - z.unop)
      rw [← mul_assoc, he.eq]
    have hbq : b * q = 0 := by dsimp [q]; rwa [← mul_assoc, hbe]
    have hcp : c * p = 0 := by dsimp [p]; rwa [← mul_assoc, hce]
    have hsum : p + q = e * x := by dsimp [p, q]; noncomm_ring
    rcases hch (op p) (op q) hp hq with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hbp : b * p = 0 := by rw [show p = q * s.unop from congrArg unop hs,
        ← mul_assoc, hbq, zero_mul]
      exact hb0 (by rw [← hbe, mul_assoc, ← hsum, mul_add, hbp, hbq, add_zero])
    · have hcq : c * q = 0 := by rw [show q = p * s.unop from congrArg unop hs,
        ← mul_assoc, hcp, zero_mul]
      exact hc0 (by rw [← hce, mul_assoc, ← hsum, mul_add, hcp, hcq, add_zero])
  obtain ⟨s, hse, hBs, hCs⟩ : ∃ s : S, s * e = s ∧
      (∀ b ∈ B, b * e = b → b * (x - s) = 0) ∧ (∀ c ∈ C, c * e = c → c * s = 0) := by
    rcases diag with hB | hC
    · exact ⟨0, zero_mul _, fun b hb hbe => by simpa using hB b hb hbe, by simp⟩
    · exact ⟨x, hxe, by simp, hC⟩
  have proj (b : S) (hb : b * (1 - e) = 0) : b * e = b := by
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hb
  obtain ⟨u, hu, hBu⟩ := offDiagonal hf he B.subtype
    ((LinearMap.mulRight S (x - s)).comp B.subtype)
    (fun b => by change (b.val * (x - s)) * e = b.val * (x - s); rw [mul_assoc, sub_mul, hxe, hse])
    (fun b hb => hBs b b.property (proj _ hb))
  obtain ⟨v, hv, hCv⟩ := offDiagonal hf he C.subtype
    ((LinearMap.mulRight S (-s)).comp C.subtype)
    (fun c => by change (c.val * (-s)) * e = c.val * (-s); rw [mul_assoc, neg_mul, hse])
    (fun c hc => by change c.val * (-s) = 0; rw [mul_neg, hCs c c.property (proj _ hc), neg_zero])
  let P := B.subtype.coprod C.subtype
  let Q := ((LinearMap.mulRight S x).comp B.subtype).coprod (0 : C →ₗ[S] S)
  have hP (w : B × C) : P w = w.1.val + w.2.val := rfl
  have hQ (w : B × C) : Q w = w.1.val * x := by simp [Q]
  have hker : LinearMap.ker P ≤ LinearMap.ker Q := by
    intro w hw
    rw [LinearMap.mem_ker, hP] at hw
    rw [LinearMap.mem_ker, hQ]
    exact hx _ ⟨w.1.property, eq_neg_of_add_eq_zero_left hw ▸ C.neg_mem w.2.property⟩
  let f : LinearMap.range P →ₗ[S] S :=
    (LinearMap.ker P).liftQ Q hker ∘ₗ P.quotKerEquivRange.symm.toLinearMap
  have f_apply (w : B × C) : f ⟨P w, LinearMap.mem_range_self P w⟩ = w.1.val * x := by
    simpa [f] using hQ w
  let K := LinearMap.range P ⊓ Ideal.span ({e} : Set S)
  let g : K →ₗ[S] S := (f - (LinearMap.mulRight S s).comp (LinearMap.range P).subtype).comp
    (Submodule.inclusion inf_le_left)
  have hcases (k : K) : ∃ w : B × C, P w = k.val := k.property.1
  have ge (k : K) : k.val * e = k.val :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp k.property.2
  have g_range (k : K) : g k ∈ Ideal.span {u - v} := by
    obtain ⟨w, hw⟩ := hcases k
    have hh := f_apply w
    have hk : f ⟨k, k.property.1⟩ = w.1.val * x := by convert hh using 2; exact Subtype.ext hw.symm
    have hwu : w.1.val * (x - s) = w.1.val * u := hBu w.1
    have hwv : w.2.val * (-s) = w.2.val * v := hCv w.2
    have hkill : k.val * v = 0 := by rw [← hv, ← mul_assoc, mul_sub, mul_one, ge, sub_self, zero_mul]
    have hg : g k = w.1.val * (u - v) := by
      change f ⟨k, k.property.1⟩ - k.val * s = _
      rw [hk, ← hw, hP]
      calc
        _ = w.1.val * (x - s) + w.2.val * (-s) := by noncomm_ring
        _ = w.1.val * u + w.2.val * v := by rw [hwu, hwv]
        _ = w.1.val * (u - v) + k.val * v := by rw [← hw, hP]; noncomm_ring
        _ = _ := by rw [hkill, add_zero]
    exact Ideal.mem_span_singleton'.mpr ⟨_, hg.symm⟩
  have huv : e * (u - v) = 0 := by
    rw [mul_sub, ← hu, ← hv, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, he.eq,
      sub_self, zero_mul, zero_mul, sub_self]
  obtain ⟨t, ht⟩ := padded_factor hf he huv K.subtype g ge
    (fun k hk => by have : k = 0 := Subtype.ext hk; rw [this, map_zero]) g_range
  let F := f - (LinearMap.mulRight S ((s + t) * e)).comp (LinearMap.range P).subtype
  have f_range (m : LinearMap.range P) : F m * e = F m := by
    obtain ⟨w, hw⟩ := m.property
    have hm : f m = w.1.val * x := by convert f_apply w using 2; exact Subtype.ext hw.symm
    change (f m - m.val * ((s + t) * e)) * e = f m - m.val * ((s + t) * e)
    rw [hm, sub_mul, mul_assoc w.1.val, hxe, mul_assoc m.val, mul_assoc (s + t), he.eq]
  have kerF (m : LinearMap.range P) (hm : m.val * (1 - e) = 0) : F m = 0 := by
    let k : K := ⟨m, m.property, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (proj _ hm)⟩
    have hie : f m - m.val * s = m.val * t := ht k
    have hh : f m = m.val * (s + t) := by rw [mul_add, ← hie]; abel
    have hsx : f m * e = f m := by
      obtain ⟨w, hw⟩ := m.property
      have hm' : f m = w.1.val * x := by convert f_apply w using 2; exact Subtype.ext hw.symm
      rw [hm', mul_assoc, hxe]
    change f m - m.val * ((s + t) * e) = 0
    rw [← mul_assoc, ← hh, hsx, sub_self]
  obtain ⟨z, _, hz⟩ := offDiagonal hf he (LinearMap.range P).subtype F f_range kerF
  have agrees (w : B × C) : w.1.val * x = (w.1.val + w.2.val) * ((s + t) * e + z) := by
    let m : LinearMap.range P := ⟨P w, LinearMap.mem_range_self P w⟩
    have H : f m - m.val * ((s + t) * e) = m.val * z := hz m
    have hm : f m = w.1.val * x := f_apply w
    rw [hm, show m.val = w.1.val + w.2.val from hP w] at H
    rw [mul_add, ← H]
    abel
  exact ⟨(s + t) * e + z, fun b hb => by simpa [x] using (agrees (⟨b, hb⟩, 0)).symm,
    fun c hc => by simpa using (agrees (0, ⟨c, hc⟩)).symm⟩

private theorem isIN_of_opSerial_of_fiInjective
    (hs : P_77.right S) (hf : P_108.left S) : P_106.left S := by
  classical
  obtain ⟨ι, _, e, he, hch⟩ := NoethSerial.exists_family_left hs
  intro B C a
  refine ⟨fun ha => ?_, ?_⟩
  · have hsum : ∑ i, (e i).unop = 1 := by simpa using congrArg unop he.complete
    have row i := row_ikeda hf (show IsIdempotentElem (e i).unop from congrArg unop (he.idem i).eq)
      (show NoethSerial.CU (op (e i).unop) from hch i) ha
    choose y hyB hyC using row
    let z := ∑ i, y i
    refine ⟨a - z, z, fun b hb => ?_, fun c hc => ?_, by abel⟩
    · rw [mul_sub, sub_eq_zero]
      change b * a = b * (∑ i, y i)
      rw [Finset.mul_sum]
      calc b * a = (b * a) * (∑ i, (e i).unop) := by rw [hsum, mul_one]
        _ = ∑ i, b * y i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (hyB i b hb).symm
    · change c * (∑ i, y i) = 0
      simp [Finset.mul_sum, hyC _ c hc]
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

@[dart_ring_theorem]
theorem T_101683 : P_77.left S ∧ P_108.right S → P_106.right S :=
  fun ⟨hs, hf⟩ => isIN_of_opSerial_of_fiInjective
    (RingProperty.right_op_of_left S hs) hf

theorem T_101683_mirror : P_77.right S ∧ P_108.left S → P_106.left S :=
  fun ⟨hs, hf⟩ => isIN_of_opSerial_of_fiInjective hs hf

end DartLean
