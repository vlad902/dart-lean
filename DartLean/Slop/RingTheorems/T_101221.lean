module

public import DartLean.Slop.FPF.SemiperfectSemiprimeFPF
public import DartLean.Slop.FPF.ChainDomainFPF
public import DartLean.Slop.FPF.FPFSemiprimeOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101221` — semiperfect ∧ semiprime ∧ left FPF ⟹ right FPF

C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture
Note Series 88, Cambridge University Press (1984), Prop. 3.25 (Faith 1977) together with Cor. 2.1C
and its footnote: a semiperfect semiprime right FPF ring is a finite product of full matrix rings
over local domains that are right and left valuation rings. The rule here (mirrored to our
left-handed convention) is that such a ring is FPF on the *other* side too. Faith–Page do not
state this; the formal proof below is elementwise and uses no valuation theory beyond the chain
conditions.

Let `R` be semiperfect, semiprime and left FPF; `e` a local idempotent with block idempotent `f`
(`SPFPF.IsBlock`, `f ∈ ReR` central), and `V = eRe`.

1. *`V` is a domain and a left chain ring* (`SPFPF.corner_mul_eq_zero`, `SPFPF.corner_chain`),
   and nonzero `a ∈ V` cancels against `eR` on the right and `Re` on the left
   (`eq_zero_of_mul_eq_zero_left/right`, via primeness of the block).
2. *`V` is right Ore.* For `0 ≠ a, b ∈ V`, `s = b + 1 - e` is regular in `R`, and the right Ore
   condition of the semiprime left FPF ring `R` (`FPFSemiprimeOre.exists_right_ore`, Burgess 1984)
   gives `a α' = s β'`; multiplying by `e` and compressing gives `a α = b β ≠ 0` in `V`.
3. *`V` is a right chain ring*: with `a α = b β ≠ 0` as in 2, the left chain property compares
   `α` and `β`, and cancellation gives `b ∈ aV` or `a ∈ bV`.
4. *Every `aV` (`a ≠ 0`) contains `Vt` for some `t ≠ 0`.* If `a` is a unit of `V`, take `t = e`.
   Otherwise let `L = R a² + R(1 - e)`. Since `a² ≠ 0`, the FPF peeling `SPFPF.split_cyclic`
   shows `R/L × R(1-f)` is not faithful: some `0 ≠ x = xf` has `xR ⊆ L`, hence `RxR ⊆ L` and
   `e RxR e ⊆ V a²`. If some `i = e p x q e` were not in `aV`, right chain gives `a ∈ iV ⊆ V a²`,
   so `a = g a²`, and cancellation makes `a` a unit of `V`. So `t = e r x s e ≠ 0` works.
5. Steps 1, 3, 4 make `Vᵐᵒᵖ` a bounded two-sided chain domain, hence left FPF
   (`ChainDomainFPF.P_79_left`): `V` is right FPF. The block `fRf` has `e` as a full idempotent
   with corner `V`, so `(fRf)ᵐᵒᵖ` has a full idempotent with corner `Vᵐᵒᵖ` and is left FPF
   (`Corner.fpf_of_corner`). Finally `R ≅ ∏ fRf` over the finitely many blocks and FPF passes to
   finite products (`MP_5_P_79`, applied to `Rᵐᵒᵖ ≅ ∏ (fRf)ᵐᵒᵖ`).

The mirror
(`T_101221_left`: right FPF ⟹ left FPF) follows by applying the theorem to `Rᵐᵒᵖ`.

**Citation.** Faith–Page 3.25 + 2.1C give the structure (a product of matrix rings over two-sided
valuation domains, with the domain right FPF), but deducing FPF on the other side needs the extra
boundedness transfer of step 4, which is not in the book; no published statement of the rule was
found, so `citation: []`.
-/

namespace SPFPFRight

open SPFPF FaithPage MulOpposite

variable {R : Type u} [Ring R]

section Corner

variable (h11 : P_11 R) (hFPF : P_79.{u}.left R) {e f : R} (he : IsLocalIdempotent e)
  (hb : IsBlock e f)
include h11 hFPF he hb

/-- A nonzero element `a` of `eRe` is left cancellable against `eR`. -/
theorem eq_zero_of_mul_eq_zero_left {a z : R} (hae : a * e = a) (ha : a ≠ 0) (hez : e * z = z)
    (h : a * z = 0) : z = 0 := by
  have hr : ∀ r, z * r * e = 0 := fun r => by
    have h1 : a * (z * r * e) = 0 := by rw [← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
    have h2 : e * (z * r * e) = z * r * e := by rw [← mul_assoc, ← mul_assoc, hez]
    exact (corner_mul_eq_zero h11 hFPF he hb hae h2 h1).resolve_left ha
  have hzf : z * f = z :=
    calc z * f = e * (z * f) := by rw [← mul_assoc, hez]
      _ = e * f * z := by rw [hb.central z, mul_assoc]
      _ = z := by rw [hb.mul_eq, hez]
  exact (eq_zero_or_eq_zero h11 hFPF he hb hzf he.isIdempotentElem.eq hr).resolve_right he.ne_zero

/-- A nonzero element `b` of `eRe` is right cancellable against `Re`. -/
theorem eq_zero_of_mul_eq_zero_right {b z : R} (heb : e * b = b) (hb0 : b ≠ 0) (hze : z * e = z)
    (h : z * b = 0) : z = 0 := by
  have hr : ∀ r, e * r * z = 0 := fun r => by
    have h1 : e * r * z * b = 0 := by rw [mul_assoc, h, mul_zero]
    have h2 : e * r * z * e = e * r * z := by rw [mul_assoc, hze]
    exact (corner_mul_eq_zero h11 hFPF he hb h2 heb h1).resolve_right hb0
  have hfz : f * z = 0 := mul_eq_zero_of_mem_span' hr f hb.mem
  calc z = z * e * f := by rw [hze, ← hze, mul_assoc, hb.mul_eq]
    _ = f * z := by rw [hze, hb.central]
    _ = 0 := hfz

/-- **`eRe` is right Ore** (inside `R`): `a α = b β ≠ 0` with `α, β ∈ eRe`. -/
theorem exists_right_ore {a b : R} (hea : e * a = a) (hae : a * e = a) (ha0 : a ≠ 0)
    (heb : e * b = b) (hbe : b * e = b) (hb0 : b ≠ 0) :
    ∃ α β : R, e * α = α ∧ α * e = α ∧ e * β = β ∧ β * e = β ∧ a * α = b * β ∧ a * α ≠ 0 := by
  have hei := he.isIdempotentElem
  set s : R := b + (1 - e) with hs
  have hes : e * s = b := by rw [hs, mul_add, mul_sub, mul_one, hei.eq, sub_self, add_zero, heb]
  have hse : s * e = b := by rw [hs, add_mul, sub_mul, one_mul, hei.eq, sub_self, add_zero, hbe]
  have hreg : s ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_iff.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have hby : b * y = 0 := by rw [← hes, mul_assoc, hy, mul_zero]
      have hey : e * y = y := by
        have : s * y = b * y + (y - e * y) := by rw [hs, add_mul, sub_mul, one_mul]
        rw [hy, hby, zero_add] at this
        exact (sub_eq_zero.mp this.symm).symm
      exact eq_zero_of_mul_eq_zero_left h11 hFPF he hb hbe hb0 hey hby
    · have hyb : y * b = 0 := by rw [← hse, ← mul_assoc, hy, zero_mul]
      have hye : y * e = y := by
        have : y * s = y * b + (y - y * e) := by rw [hs, mul_add, mul_sub, mul_one]
        rw [hy, hyb, zero_add] at this
        exact (sub_eq_zero.mp this.symm).symm
      exact eq_zero_of_mul_eq_zero_right h11 hFPF he hb heb hb0 hye hyb
  obtain ⟨α', hα', β', hαβ⟩ := FPFSemiprimeOre.exists_right_ore h11 hFPF a s hreg
  have hab : a * α' = b * β' := by
    rw [← hea, mul_assoc, hαβ, ← mul_assoc, hes]
  have haα0 : a * α' ≠ 0 := by
    intro h0
    have h1 : a * (e * α') = 0 := by rw [← mul_assoc, hae, h0]
    have h2 := eq_zero_of_mul_eq_zero_left h11 hFPF he hb hae ha0
      (by rw [← mul_assoc, hei.eq]) h1
    exact he.ne_zero ((mem_nonZeroDivisors_iff.mp hα').2 e h2)
  have haf : a * f = a := by rw [← hae, mul_assoc, hb.mul_eq]
  obtain ⟨w, hw⟩ : ∃ w, a * α' * w * e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hx : a * α' * f = a * α' := by rw [mul_assoc, hb.central, ← mul_assoc, haf]
    exact (eq_zero_or_eq_zero h11 hFPF he hb hx hei.eq hcon).elim haα0 he.ne_zero
  refine ⟨e * α' * w * e, e * β' * w * e, by simp only [← mul_assoc, hei.eq],
    by rw [mul_assoc _ e e, hei.eq], by simp only [← mul_assoc, hei.eq],
    by rw [mul_assoc _ e e, hei.eq], ?_, ?_⟩
  · calc a * (e * α' * w * e) = a * α' * w * e := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hae]
      _ = b * β' * w * e := by rw [hab]
      _ = b * (e * β' * w * e) := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hbe]
  · rwa [← mul_assoc, ← mul_assoc, ← mul_assoc, hae]

/-- **`eRe` is a right chain ring.** -/
theorem right_chain {a b : R} (hea : e * a = a) (hae : a * e = a) (heb : e * b = b)
    (hbe : b * e = b) :
    ∃ c : R, e * c = c ∧ c * e = c ∧ (b = a * c ∨ a = b * c) := by
  have hei := he.isIdempotentElem
  have hc : ∀ d : R, e * (e * d * e) = e * d * e ∧ e * d * e * e = e * d * e := fun d =>
    ⟨by rw [← mul_assoc, ← mul_assoc, hei.eq], by rw [mul_assoc _ e e, hei.eq]⟩
  by_cases ha0 : a = 0
  · exact ⟨0, mul_zero _, zero_mul _, Or.inr (by rw [ha0, mul_zero])⟩
  by_cases hb0 : b = 0
  · exact ⟨0, mul_zero _, zero_mul _, Or.inl (by rw [hb0, mul_zero])⟩
  obtain ⟨α, β, heα, hαe, heβ, hβe, hαβ, hne⟩ :=
    exists_right_ore h11 hFPF he hb hea hae ha0 heb hbe hb0
  have hα0 : α ≠ 0 := by rintro rfl; exact hne (mul_zero _)
  have hβ0 : β ≠ 0 := by rintro rfl; rw [hαβ, mul_zero] at hne; exact hne rfl
  rcases corner_chain h11 hFPF he hb heα hαe hβe with ⟨d, hd⟩ | ⟨d, hd⟩
  · refine ⟨e * d * e, (hc d).1, (hc d).2, Or.inl ?_⟩
    have h1 : (a * (e * d * e) - b) * β = 0 := by
      rw [sub_mul, hαβ.symm, hd]
      simp only [mul_assoc, heβ]
      rw [← mul_assoc a e, hae, sub_self]
    have h2 : (a * (e * d * e) - b) * e = a * (e * d * e) - b := by
      rw [sub_mul, hbe, mul_assoc a, (hc d).2]
    exact (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_right h11 hFPF he hb heβ hβ0 h2 h1)).symm
  · refine ⟨e * d * e, (hc d).1, (hc d).2, Or.inr ?_⟩
    have h1 : (b * (e * d * e) - a) * α = 0 := by
      rw [sub_mul]
      simp only [mul_assoc, heα]
      rw [← mul_assoc b e, hbe, ← hd, ← hαβ, sub_self]
    have h2 : (b * (e * d * e) - a) * e = b * (e * d * e) - a := by
      rw [sub_mul, hae, mul_assoc b, (hc d).2]
    exact (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_right h11 hFPF he hb heα hα0 h2 h1)).symm

/-- **Boundedness**: every `aV` with `0 ≠ a ∈ V = eRe` contains `Vt` for some `0 ≠ t ∈ V`. -/
theorem bounded {a : R} (hea : e * a = a) (hae : a * e = a) (ha0 : a ≠ 0) :
    ∃ t : R, e * t = t ∧ t * e = t ∧ t ≠ 0 ∧
      ∀ v : R, e * v = v → v * e = v → ∃ c : R, e * c = c ∧ c * e = c ∧ v * t = a * c := by
  have hei := he.isIdempotentElem
  by_cases hu : ∃ w : R, e * w = w ∧ w * e = w ∧ a * w = e
  · obtain ⟨w, hew, hwe, haw⟩ := hu
    refine ⟨e, hei.eq, hei.eq, he.ne_zero, fun v hev hve => ⟨w * v, by rw [← mul_assoc, hew],
      by rw [mul_assoc, hve], ?_⟩⟩
    rw [hve, ← mul_assoc, haw, hev]
  set L : Ideal R := Ideal.span {a * a, 1 - e} with hL
  have h1 : 1 - e ∈ L := Ideal.subset_span (by simp)
  have haa : a * a ≠ 0 := by
    intro h0
    rcases corner_mul_eq_zero h11 hFPF he hb hae hea h0 with h | h <;> exact ha0 h
  by_cases hF : ∀ x, (∀ r, x * r ∈ L) → (∀ r, x * r ∈ L) → x * f = x → x = 0
  · exfalso
    have hmem : a * a ∈ L := Ideal.subset_span (by simp)
    have : a * a * e = a * a := by rw [mul_assoc, hae]
    rcases split_cyclic hFPF he hb h1 h1 hF with h | h <;> exact haa (this ▸ h _ hmem)
  push Not at hF
  obtain ⟨x, hxL, -, hxf, hx0⟩ := hF
  have hfx : f * x = x := by rw [← hb.central, hxf]
  -- every `e p x q e` lies in `V a²`
  have hsq : ∀ p q : R, ∃ g : R, e * g = g ∧ g * e = g ∧ e * p * x * q * e = g * (a * a) := by
    intro p q
    obtain ⟨m, n, hmn⟩ := Ideal.mem_span_pair.mp (hxL q)
    refine ⟨e * (p * m) * e, by rw [← mul_assoc, ← mul_assoc, hei.eq],
      by rw [mul_assoc _ e e, hei.eq], ?_⟩
    have h2 : e * p * x * q * e = e * p * (x * q) * e := by noncomm_ring
    rw [h2, ← hmn]
    have h3 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hei.eq, sub_self]
    calc e * p * (m * (a * a) + n * (1 - e)) * e
        = e * p * m * (a * (a * e)) + e * p * n * ((1 - e) * e) := by noncomm_ring
      _ = e * (p * m) * e * (a * a) := by
          rw [hae, h3, mul_zero, add_zero,
            show e * (p * m) * e * (a * a) = e * (p * m) * (e * a) * a by noncomm_ring, hea]
          noncomm_ring
  -- every `e p x q e` lies in `aV`
  have hin : ∀ p q : R, ∃ c : R, e * c = c ∧ c * e = c ∧ e * p * x * q * e = a * c := by
    intro p q
    have hi1 : e * (e * p * x * q * e) = e * p * x * q * e := by
      simp only [← mul_assoc, hei.eq]
    have hi2 : e * p * x * q * e * e = e * p * x * q * e := by rw [mul_assoc _ e e, hei.eq]
    obtain ⟨c, hec, hce, hc⟩ := right_chain h11 hFPF he hb hea hae hi1 hi2
    rcases hc with hc | hc
    · exact ⟨c, hec, hce, hc⟩
    exfalso
    obtain ⟨g, heg, hge, hg⟩ := hsq p (q * e * c)
    have hag : a = g * (a * a) :=
      calc a = e * p * x * q * e * c := hc
        _ = e * p * x * (q * e * c) * e := by
          rw [show e * p * x * (q * e * c) * e = e * p * x * q * e * (c * e) by noncomm_ring, hce]
        _ = g * (a * a) := hg
    -- `e = g a`
    have hga : g * a = e := by
      have h0 : (e - g * a) * a = 0 := by rw [sub_mul, hea, mul_assoc, ← hag, sub_self]
      have h0' : (e - g * a) * e = e - g * a := by rw [sub_mul, hei.eq, mul_assoc, hae]
      exact (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_right h11 hFPF he hb hea ha0 h0' h0)).symm
    have hag' : a * g = e := by
      have h0 : (a * g - e) * a = 0 := by rw [sub_mul, mul_assoc, hga, hae, hea, sub_self]
      have h0' : (a * g - e) * e = a * g - e := by rw [sub_mul, hei.eq, mul_assoc, hge]
      exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_right h11 hFPF he hb hea ha0 h0' h0)
    exact hu ⟨g, heg, hge, hag'⟩
  -- a nonzero element `e r x s e`
  obtain ⟨s, hs⟩ : ∃ s, x * s * e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact (eq_zero_or_eq_zero h11 hFPF he hb hxf hei.eq hcon).elim hx0 he.ne_zero
  obtain ⟨r, hr⟩ : ∃ r, e * r * (x * s * e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := mul_eq_zero_of_mem_span' hcon f hb.mem
    rw [← mul_assoc, ← mul_assoc, hfx] at h0
    exact hs h0
  have ht0 : e * r * x * s * e ≠ 0 := by
    rw [show e * r * x * s * e = e * r * (x * s * e) by noncomm_ring]; exact hr
  refine ⟨e * r * x * s * e, by simp only [← mul_assoc, hei.eq],
    by rw [mul_assoc _ e e, hei.eq], ht0, fun v hev hve => ?_⟩
  obtain ⟨c, hec, hce, hc⟩ := hin (v * r) s
  refine ⟨c, hec, hce, ?_⟩
  rw [← hc]
  calc v * (e * r * x * s * e) = (v * e) * r * x * s * e := by noncomm_ring
    _ = e * (v * r) * x * s * e := by rw [hve, show e * (v * r) = e * v * r by noncomm_ring, hev]

/-- **The corner `eRe` is right FPF.** -/
theorem P_79_right_corner : P_79.right he.isIdempotentElem.Corner := by
  have hei := he.isIdempotentElem
  have hmem : ∀ x : hei.Corner, e * x.val = x.val ∧ x.val * e = x.val := fun x =>
    (Subsemigroup.mem_corner_iff hei).mp x.property
  let mk : ∀ y : R, e * y = y → y * e = y → hei.Corner := fun y h1 h2 =>
    ⟨y, (Subsemigroup.mem_corner_iff hei).mpr ⟨h1, h2⟩⟩
  have : Nontrivial hei.Corner :=
    ⟨⟨0, 1, fun h => he.ne_zero (congrArg Subtype.val h).symm⟩⟩
  have : NoZeroDivisors hei.Corner := ⟨fun {a b} hab => by
    have h0 : a.val * b.val = 0 := congrArg Subtype.val hab
    rcases corner_mul_eq_zero h11 hFPF he hb (hmem a).2 (hmem b).1 h0 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)⟩
  have : IsDomain hei.Corner := NoZeroDivisors.to_isDomain _
  change P_79.left hei.Cornerᵐᵒᵖ
  refine ChainDomainFPF.P_79_left (fun a b => ?_) (fun a b => ?_) (fun a ha => ?_)
  · -- left chain of `Vᵐᵒᵖ` = right chain of `V`
    obtain ⟨c, hec, hce, hc⟩ := right_chain h11 hFPF he hb (hmem (unop a)).1 (hmem (unop a)).2
      (hmem (unop b)).1 (hmem (unop b)).2
    rcases hc with hc | hc
    · exact Or.inr ⟨op (mk c hec hce), unop_injective (Subtype.ext hc.symm)⟩
    · exact Or.inl ⟨op (mk c hec hce), unop_injective (Subtype.ext hc.symm)⟩
  · -- right chain of `Vᵐᵒᵖ` = left chain of `V`
    have hc : ∀ d : R, e * (e * d * e) = e * d * e ∧ e * d * e * e = e * d * e := fun d =>
      ⟨by rw [← mul_assoc, ← mul_assoc, hei.eq], by rw [mul_assoc _ e e, hei.eq]⟩
    rcases corner_chain h11 hFPF he hb (hmem (unop a)).1 (hmem (unop a)).2 (hmem (unop b)).2 with
      ⟨d, hd⟩ | ⟨d, hd⟩
    · refine Or.inl ⟨op (mk _ (hc d).1 (hc d).2), unop_injective (Subtype.ext ?_)⟩
      change e * d * e * (unop b).val = (unop a).val
      rw [mul_assoc (e * d), (hmem (unop b)).1, mul_assoc, ← hd, (hmem (unop a)).1]
    · refine Or.inr ⟨op (mk _ (hc d).1 (hc d).2), unop_injective (Subtype.ext ?_)⟩
      change e * d * e * (unop a).val = (unop b).val
      rw [mul_assoc (e * d), (hmem (unop a)).1, mul_assoc, ← hd, (hmem (unop b)).1]
  · -- boundedness of `Vᵐᵒᵖ`
    have ha' : (unop a).val ≠ 0 := fun h => ha (unop_injective (Subtype.ext h))
    obtain ⟨t, het, hte, ht0, ht⟩ := bounded h11 hFPF he hb (hmem (unop a)).1 (hmem (unop a)).2 ha'
    refine ⟨op (mk t het hte), fun h => ht0 (congrArg Subtype.val (congrArg unop h)), fun r => ?_⟩
    obtain ⟨c, hec, hce, hc⟩ := ht (unop r).val (hmem (unop r)).1 (hmem (unop r)).2
    exact ⟨op (mk c hec hce), unop_injective (Subtype.ext hc)⟩

end Corner

section Assembly

variable (h11 : P_11 R) (hFPF : P_79.{u}.left R)

include h11 hFPF in
attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **A block `fRf` is right FPF**: `(fRf)ᵐᵒᵖ` has the full idempotent `op e` with corner
`(eRe)ᵐᵒᵖ`, which is left FPF. -/
theorem P_79_right_block {e f : R} (he : IsLocalIdempotent e) (hb : IsBlock e f)
    (hf : IsIdempotentElem f) : P_79.right hf.Corner := by
  have hcorner := P_79_right_corner h11 hFPF he hb
  obtain ⟨e', he', hfull, ⟨ι⟩⟩ := IsBlock.exists_full_corner he hb hf
  have h1 : P_79.left (he'.Corner)ᵐᵒᵖ := P_79.well_defined (RingEquiv.op ι.symm) hcorner
  have h2 : P_79.left (RingRelationMeta.idemOp he').Corner :=
    P_79.well_defined (RingRelationMeta.cornerOp he') h1
  exact Corner.fpf_of_corner (RingRelationMeta.idemOp he')
    (RingRelationMeta.span_op_eq_top hfull) h2

include h11 hFPF in
/-- **Semiperfect + semiprime + left FPF ⟹ right FPF.** -/
theorem P_79_right (h25 : P_25 R) : P_79.right R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton Rᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    intro M _ _ _ _
    exact ⟨0, 0, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨S, hE, hcen, hne, hblk⟩ := exists_isBlock_decomposition h11 hFPF h25
  have hblock : ∀ x : S, P_79.left (hE.idem x).Cornerᵐᵒᵖ := fun x => by
    obtain ⟨e, he, hb⟩ := hblk x
    exact P_79_right_block h11 hFPF he hb (hE.idem x)
  have hpi := MP_5_P_79 (ι := S) (fun x => (hE.idem x).Cornerᵐᵒᵖ) hblock
  have hpi' : P_79.left (∀ x : S, (hE.idem x).Corner)ᵐᵒᵖ :=
    P_79.well_defined (RingEquiv.piMulOpposite _).symm hpi
  exact P_79.well_defined (RingEquiv.op (hE.ringEquivOfIsMulCentral hcen).symm) hpi'

end Assembly

end SPFPFRight

variable {R : Type u} [Ring R]

/-- **T_101221** (`0:25 ∧ 0:11 ∧ 2:79 ⟹ 3:79`): *semiperfect ∧ semiprime ∧ left FPF ⟹ right
FPF.* -/
@[dart_ring_theorem]
theorem T_101221 : P_25 R ∧ P_11 R ∧ P_79.{u}.left R → P_79.{u}.right R :=
  fun ⟨h25, h11, h79⟩ => SPFPFRight.P_79_right h11 h79 h25

/-- **T_101221, mirror** (`0:25 ∧ 0:11 ∧ 3:79 ⟹ 2:79`): *semiperfect ∧ semiprime ∧ right FPF ⟹
left FPF.* -/
theorem T_101221_left : P_25 R ∧ P_11 R ∧ P_79.{u}.right R → P_79.{u}.left R :=
  fun ⟨h25, h11, h79⟩ => by
    have h := SPFPFRight.P_79_right (R := Rᵐᵒᵖ) (P_11.symmetric h11) h79 (P_25.symmetric h25)
    exact P_79.well_defined (RingEquiv.opOp R).symm h

end DartLean
