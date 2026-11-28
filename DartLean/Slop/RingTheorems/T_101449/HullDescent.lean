module

public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import DartLean.Slop.Regular.CuntzRegularHelpers

@[expose] public section

/-! # Properly infinite idempotents descend from a quasi-continuous ring's injective hull -/

namespace DartLean.FPFQCHull

open MulOpposite QuasiContIC

universe u
variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]
variable {ι : R →ₗ[R] E}

local notation "Q" => Module.End R E

/-- Endomorphisms that preserve the image of the regular module. -/
def Preserves (ι : R →ₗ[R] E) (f : Q) : Prop :=
  ∀ x, f (ι x) ∈ LinearMap.range ι

private theorem preserves_add {f g : Q} (hf : Preserves ι f) (hg : Preserves ι g) :
    Preserves ι (f + g) := fun x => (LinearMap.range ι).add_mem (hf x) (hg x)

private theorem preserves_sub {f g : Q} (hf : Preserves ι f) (hg : Preserves ι g) :
    Preserves ι (f - g) := fun x => (LinearMap.range ι).sub_mem (hf x) (hg x)

private theorem preserves_mul {f g : Q} (hf : Preserves ι f) (hg : Preserves ι g) :
    Preserves ι (f * g) := by
  intro x
  obtain ⟨y, hy⟩ := hg x
  change f (g (ι x)) ∈ LinearMap.range ι
  rw [← hy]
  exact hf y

/-- An idempotent endomorphism of an injective hull preserves a quasi-continuous submodule. -/
theorem preserves_idempotent (hqc : P_109.left R) (hι : IsInjectiveHull ι)
    {p : Q} (hp : IsIdempotentElem p) : Preserves ι p := by
  intro x
  have hcompl := isCompl_comap_of_isCompl (isQC_of_P_109 hqc) ι hι.injective_map
    hι.essential_range (LinearMap.IsIdempotentElem.isCompl hp)
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top (x := x))
  obtain ⟨y, hy⟩ : ι a ∈ LinearMap.range p := ha
  have ha' : p (ι a) = ι a := by
    rw [← hy]
    change (p * p) y = p y
    rw [hp.eq]
  have hb' : p (ι b) = 0 := hb
  exact ⟨a, by rw [← hab, map_add, map_add, ha', hb', add_zero]⟩

private theorem preserves_offdiag (hqc : P_109.left R) (hι : IsInjectiveHull ι)
    {p f : Q} (hp : IsIdempotentElem p) (hpf : p * f = f) (hfp : f * p = 0) :
    Preserves ι f := by
  have hff : f * f = 0 := by
    calc f * f = f * (p * f) := by rw [hpf]
      _ = 0 := by rw [← mul_assoc, hfp, zero_mul]
  have hplus : IsIdempotentElem (p + f) := by
    change (p + f) * (p + f) = p + f
    rw [add_mul, mul_add, mul_add, hp.eq, hpf, hfp, hff, add_zero, add_zero]
  have h := preserves_sub (preserves_idempotent hqc hι hplus) (preserves_idempotent hqc hι hp)
  rwa [add_sub_cancel_left] at h

private theorem preserves_rows_and_cols (hqc : P_109.left R) (hι : IsInjectiveHull ι)
    {p q u v : Q} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : p * q = 0) (hqp : q * p = 0)
    (huq : u * q = u)
    (hqv : q * v = v) (hvp : v * p = v) (huv : u * v = p)
    (f : Q) : Preserves ι (p * f) ∧ Preserves ι (f * p) := by
  have hup : u * p = 0 := by
    calc u * p = (u * q) * p := by rw [huq]
      _ = 0 := by rw [mul_assoc, hqp, mul_zero]
  have hvq : v * q = 0 := by
    calc v * q = (v * p) * q := by rw [hvp]
      _ = 0 := by rw [mul_assoc, hpq, mul_zero]
  have hu' : Preserves ι (p * f * u) := preserves_offdiag hqc hι hp
    (by rw [← mul_assoc p, ← mul_assoc p, hp.eq])
    (by rw [mul_assoc, hup, mul_zero])
  have hv' : Preserves ι v := preserves_offdiag hqc hι hq hqv hvq
  have hdiag := preserves_mul hu' hv'
  rw [mul_assoc _ u v, huv] at hdiag
  have hrow : Preserves ι (p * f * (1 - p)) := preserves_offdiag hqc hι hp
    (by rw [← mul_assoc p, ← mul_assoc p, hp.eq])
    (by rw [mul_assoc, sub_mul, one_mul, hp.eq, sub_self, mul_zero])
  have hcol : Preserves ι ((1 - p) * f * p) := preserves_offdiag hqc hι hp.one_sub
    (by rw [← mul_assoc (1 - p), ← mul_assoc (1 - p), hp.one_sub.eq])
    (by rw [mul_assoc, mul_sub, mul_one, hp.eq, sub_self, mul_zero])
  have e₁ : p * f * p + p * f * (1 - p) = p * f := by noncomm_ring
  have e₂ : p * f * p + (1 - p) * f * p = f * p := by noncomm_ring
  exact ⟨e₁ ▸ preserves_add hdiag hrow, e₂ ▸ preserves_add hdiag hcol⟩

private theorem all_preserve_of_cuntz (hqc : P_109.left R) (hι : IsInjectiveHull ι)
    {c s₁ s₂ t₁ t₂ : Q}
    (hs₁c : s₁ * c = s₁) (hs₂c : s₂ * c = s₂)
    (hct₁ : c * t₁ = t₁) (hct₂ : c * t₂ = t₂)
    (h11 : t₁ * s₁ = c) (h12 : t₁ * s₂ = 0) (h21 : t₂ * s₁ = 0)
    (h22 : t₂ * s₂ = c) :
    Preserves ι s₁ ∧ Preserves ι s₂ ∧ Preserves ι t₁ ∧ Preserves ι t₂ := by
  let p := s₁ * t₁
  let q := s₂ * t₂
  let u := s₁ * t₂
  let v := s₂ * t₁
  have hp : IsIdempotentElem p := by
    change (s₁ * t₁) * (s₁ * t₁) = s₁ * t₁
    rw [mul_assoc, ← mul_assoc t₁, h11, hct₁]
  have hq : IsIdempotentElem q := by
    change (s₂ * t₂) * (s₂ * t₂) = s₂ * t₂
    rw [mul_assoc, ← mul_assoc t₂, h22, hct₂]
  have hpq : p * q = 0 := by
    change (s₁ * t₁) * (s₂ * t₂) = 0
    rw [mul_assoc, ← mul_assoc t₁, h12, zero_mul, mul_zero]
  have hqp : q * p = 0 := by
    change (s₂ * t₂) * (s₁ * t₁) = 0
    rw [mul_assoc, ← mul_assoc t₂, h21, zero_mul, mul_zero]
  have hpu : p * u = u := by
    change (s₁ * t₁) * (s₁ * t₂) = s₁ * t₂
    rw [mul_assoc, ← mul_assoc t₁, h11, hct₂]
  have huq : u * q = u := by
    change (s₁ * t₂) * (s₂ * t₂) = s₁ * t₂
    rw [mul_assoc, ← mul_assoc t₂, h22, hct₂]
  have hqv : q * v = v := by
    change (s₂ * t₂) * (s₂ * t₁) = s₂ * t₁
    rw [mul_assoc, ← mul_assoc t₂, h22, hct₁]
  have hvp : v * p = v := by
    change (s₂ * t₁) * (s₁ * t₁) = s₂ * t₁
    rw [mul_assoc, ← mul_assoc t₁, h11, hct₁]
  have huv : u * v = p := by
    change (s₁ * t₂) * (s₂ * t₁) = s₁ * t₁
    rw [mul_assoc, ← mul_assoc t₂, h22, hct₁]
  have hvu : v * u = q := by
    change (s₂ * t₁) * (s₁ * t₂) = s₂ * t₂
    rw [mul_assoc, ← mul_assoc t₁, h11, hct₂]
  have hs₁ : p * s₁ = s₁ := by change (s₁ * t₁) * s₁ = s₁; rw [mul_assoc, h11, hs₁c]
  have hs₂ : q * s₂ = s₂ := by change (s₂ * t₂) * s₂ = s₂; rw [mul_assoc, h22, hs₂c]
  have ht₁ : t₁ * p = t₁ := by change t₁ * (s₁ * t₁) = t₁; rw [← mul_assoc, h11, hct₁]
  have ht₂ : t₂ * q = t₂ := by change t₂ * (s₂ * t₂) = t₂; rw [← mul_assoc, h22, hct₂]
  have hp' := preserves_rows_and_cols hqc hι hp hq hpq hqp huq hqv hvp huv
  have hq' := preserves_rows_and_cols hqc hι hq hp hqp hpq hvp hpu huq hvu
  exact ⟨hs₁ ▸ (hp' s₁).1, hs₂ ▸ (hq' s₂).1, ht₁ ▸ (hp' t₁).2, ht₂ ▸ (hq' t₂).2⟩

/-- A hull endomorphism preserving the regular module acts there by right multiplication. -/
theorem exists_right_multiplier {f : Q} (hf : Preserves ι f) :
    ∃ r, ∀ x, f (ι x) = ι (x * r) := by
  obtain ⟨r, hr⟩ := hf 1
  refine ⟨r, fun x => ?_⟩
  calc f (ι x) = f (ι (x • 1)) := by rw [smul_eq_mul, mul_one]
    _ = ι (x * r) := by rw [map_smul, map_smul, ← hr, ← map_smul, smul_eq_mul]

/-- An idempotent that is properly infinite in the hull gives a properly infinite element of
the original ring. The two equivalent summands make each diagonal block a product of two
off-diagonal blocks, and each off-diagonal block is a difference of idempotents. -/
theorem exists_pInf_of_hull (hqc : P_109.left R) (hι : IsInjectiveHull ι)
    {c : Q} (hc : IsIdempotentElem c) (hpi : CuntzRegular.PInf c) :
    ∃ d : R, IsIdempotentElem d ∧ (∀ x, c (ι x) = ι (x * d)) ∧ CuntzRegular.PInf d := by
  obtain ⟨s₁, s₂, t₁, t₂, hcs₁, hs₁c, hcs₂, hs₂c, hct₁, ht₁c, hct₂, ht₂c,
    h11, h12, h21, h22⟩ := hpi
  obtain ⟨hs₁, hs₂, ht₁, ht₂⟩ := all_preserve_of_cuntz hqc hι hs₁c hs₂c
    hct₁ hct₂ h11 h12 h21 h22
  obtain ⟨d, hd⟩ := exists_right_multiplier (preserves_idempotent hqc hι hc)
  obtain ⟨a₁, ha₁⟩ := exists_right_multiplier hs₁
  obtain ⟨a₂, ha₂⟩ := exists_right_multiplier hs₂
  obtain ⟨b₁, hb₁⟩ := exists_right_multiplier ht₁
  obtain ⟨b₂, hb₂⟩ := exists_right_multiplier ht₂
  have translate {f g t : Q} {a b z : R}
      (hf : ∀ x, f (ι x) = ι (x * a)) (hg : ∀ x, g (ι x) = ι (x * b))
      (ht : ∀ x, t (ι x) = ι (x * z)) (h : f * g = t) : b * a = z := by
    have he := congrArg (fun (f : Q) => f (ι 1)) h
    change f (g (ι 1)) = t (ι 1) at he
    rw [hg, one_mul, hf, ht, one_mul] at he
    exact hι.injective_map he
  have hzero (x : R) : (0 : Q) (ι x) = ι (x * 0) := by simp
  exact ⟨d, translate hd hd hd hc.eq, hd, b₁, b₂, a₁, a₂,
    translate hb₁ hd hb₁ ht₁c, translate hd hb₁ hb₁ hct₁,
    translate hb₂ hd hb₂ ht₂c, translate hd hb₂ hb₂ hct₂,
    translate ha₁ hd ha₁ hs₁c, translate hd ha₁ ha₁ hcs₁,
    translate ha₂ hd ha₂ hs₂c, translate hd ha₂ ha₂ hcs₂,
    translate hb₁ ha₁ hd h11, translate hb₂ ha₁ hzero h21,
    translate hb₁ ha₂ hzero h12, translate hb₂ ha₂ hd h22⟩

end DartLean.FPFQCHull
