module

public import DartLean.Slop.Rings.R_224.Def
public import DartLean.Slop.Rings.R_66.P_148
public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv
public import DartLean.Slop.Socle.MaxRingCentralRegular

@[expose] public section

/-! # The Herbera–Menal restricted product is not a left max ring -/

namespace DartLean.R_224

open Polynomial Filter

private noncomputable abbrev w : R_125 := R_125.ι R_66.u
private noncomputable abbrev Q : ℚ[X] →+* R_125 := R_125.ι.comp R_66.Umap.toRingHom

private def Good (r : R_125) : Prop :=
  ∃ (q : ℚ[X]) (b c : R_125), q.eval 0 ≠ 0 ∧ Commute b w ∧
    Q q * r = Q q * b + c * w

private theorem good_zero : Good 0 := ⟨1, 0, 0, by simp, Commute.zero_left _, by simp⟩

private theorem good_add {r s : R_125} (hr : Good r) (hs : Good s) : Good (r + s) := by
  obtain ⟨q, b, c, hq, hb, hr⟩ := hr
  obtain ⟨p, e, f, hp, he, hs⟩ := hs
  have hqp : Q q * Q p = Q p * Q q := by rw [← map_mul, ← map_mul, mul_comm]
  refine ⟨q * p, b + e, Q p * c + Q q * f, by simpa using mul_ne_zero hq hp, hb.add_left he, ?_⟩
  have h₁ : Q (q * p) * r = Q p * (Q q * r) := by rw [map_mul, hqp, mul_assoc]
  have h₂ : Q (q * p) * s = Q q * (Q p * s) := by rw [map_mul, mul_assoc]
  rw [mul_add, h₁, h₂, hr, hs, map_mul, mul_add, mul_add, mul_add]
  rw [← mul_assoc (Q p) (Q q), ← hqp]
  noncomm_ring

private theorem good_mul {r z : R_125} (hr : Good r) (hz : Commute z w) :
    Good (r * z) := by
  obtain ⟨q, b, c, hq, hb, hr⟩ := hr
  refine ⟨q, b * z, c * z, hq, hb.mul_left hz, ?_⟩
  rw [← mul_assoc, hr, add_mul, mul_assoc, mul_assoc, hz.symm.eq, ← mul_assoc c]

private theorem good_const (a : R_66) : Good (R_125.ι a) := by
  obtain ⟨p, q, hq, c, h⟩ := R_66.good_all 1 a
  refine ⟨q, Q p, R_125.ι c, hq, ?_, ?_⟩
  · have hh := congrArg R_125.ι (R_66.Umap_comm p X)
    change R_125.ι (R_66.Umap p) * R_125.ι R_66.u =
      R_125.ι R_66.u * R_125.ι (R_66.Umap p)
    simpa only [map_mul, R_66.Umap_X] using hh
  · have hh := congrArg R_125.ι h
    change R_125.ι (R_66.Umap q) * R_125.ι a =
      R_125.ι (R_66.Umap q) * R_125.ι (R_66.Umap p) + R_125.ι c * w
    simpa only [map_add, map_mul, pow_one, R_66.Umap_X] using hh

private theorem good_all (r : R_125) : Good r := by
  let d := R_125.derivative
  have hD : Commute (DiffPoly.X d) w := by
    change Commute (DiffPoly.X d) (DiffPoly.C d (C R_66.u))
    rw [Commute, SemiconjBy, DiffPoly.X_mul_C]
    rw [show d (C R_66.u) = 0 by exact derivative_C, map_zero, add_zero]
  have hX : Commute (DiffPoly.C d X) w := by
    change Commute (DiffPoly.C d X) (DiffPoly.C d (C R_66.u))
    exact (commute_X (C R_66.u)).map (DiffPoly.C d)
  have hc (p : R_66[X]) : Good (DiffPoly.C d p) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact good_add hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact good_mul (good_const a) (hX.pow_left n)
  exact DiffPoly.induction_on' (d := d) r good_zero (fun _ _ => good_add)
    (fun n p => good_mul (hc p) (hD.pow_left n))

private theorem zero_of_action {M : Type*} [AddCommGroup M] [Module R_125 M]
    {t : M} (h₂ : w • w • t = 0) {r : R_125} (hr : r • w • t = t) : t = 0 := by
  obtain ⟨q, b, c, hq, hb, h⟩ := good_all r
  let s := w • t
  have hws : w • s = 0 := h₂
  have hbs : w • b • s = 0 := by rw [← mul_smul, hb.symm.eq, mul_smul, hws, smul_zero]
  have hqw : Q q • (t - b • s) = 0 := by
    rw [smul_sub]
    conv_lhs => rw [← hr]
    change Q q • (r • s) - Q q • (b • s) = 0
    rw [← mul_smul, h, add_smul, mul_smul, mul_smul c, hws, smul_zero, add_zero, sub_self]
  let : Module R_66 M := Module.compHom M R_125.ι
  have ht : t = b • s := sub_eq_zero.mp (R_66.eq_zero_of_Umap hq hqw (N := 2) (by
    change Q (X ^ 2) • (t - b • s) = 0
    rw [map_pow, show Q X = w from congrArg R_125.ι R_66.Umap_X, pow_two, mul_smul,
      smul_sub, hbs, sub_zero, h₂]))
  have hs : s = 0 := by
    change w • t = 0
    rw [ht, hbs]
  rw [ht, hs, smul_zero]

private theorem coeff_identity (r : R_125) :
    ∃ a b : R_125, a * (w * w) + b * (1 - r * w) = 1 := by
  let I : Ideal R_125 := Ideal.span {w * w} ⊔ Ideal.span {1 - r * w}
  let t : R_125 ⧸ I := I.mkQ 1
  have hz (x : R_125) (hx : x ∈ I) : x • t = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero I).mpr hx
  have h₂ : w • w • t = 0 := by
    rw [← mul_smul]
    exact hz _ (Submodule.mem_sup_left (Ideal.subset_span (by simp)))
  have hr : r • w • t = t := by
    have hh := hz _ (Submodule.mem_sup_right (Ideal.subset_span (by simp :
      1 - r * w ∈ ({1 - r * w} : Set R_125))))
    rwa [sub_smul, one_smul, mul_smul, sub_eq_zero, eq_comm] at hh
  have h1 : (1 : R_125) ∈ I := (Submodule.Quotient.mk_eq_zero I).mp (zero_of_action h₂ hr)
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨a, b, hxy⟩

private noncomputable def U : R_224 :=
  RestrictedProduct.mk (fun _ => R_125.toFrac w) (.of_forall fun _ => ⟨w, rfl⟩)

private theorem w_not_left_unit (a : R_125) : a * w ≠ 1 := by
  intro h
  have hh : DiffPoly.coeff R_125.derivative a 0 * C R_66.u = 1 :=
    (DiffPoly.coeff_mul_C_zero_of
      (show R_125.derivative (C R_66.u) = 0 from derivative_C) a).symm.trans
      ((congrArg (fun p : R_125 => DiffPoly.coeff R_125.derivative p 0) h).trans
        DiffPoly.coeff_one_zero)
  have hhh := congrArg (fun p : R_66[X] => p.coeff 0) hh
  rw [coeff_mul_C, show (1 : R_66[X]).coeff 0 = 1 by simp] at hhh
  have hz := congrArg (fun p => R_66.repV p (R_66.fv 0)) hhh
  rw [map_mul, mul_apply_eq_comp, R_66.repV_u_fv_zero, map_zero, map_one,
    one_apply_eq_self] at hz
  simpa [R_66.fv] using hz.symm

private theorem w_ne_zero : w ≠ 0 := by
  intro h
  have hh := congrArg (fun p => R_66.repV p (R_66.fv 1))
    (R_125.ι_injective (h.trans (map_zero R_125.ι).symm))
  rw [R_66.repV_u_fv_succ, map_zero, LinearMap.zero_apply] at hh
  norm_num [R_66.fv] at hh

private theorem identity (r : R_224) :
    ∃ a b : R_224, a * (U * U) + b * (1 - r * U) = 1 := by
  classical
  have hi (i : ℕ) : ∃ a b : R_125.Frac,
      (eval i r ∈ coefficientRing → a ∈ coefficientRing ∧ b ∈ coefficientRing) ∧
      a * (eval i U * eval i U) + b * (1 - eval i r * eval i U) = 1 := by
    by_cases h : eval i r ∈ coefficientRing
    · obtain ⟨p, hp⟩ := h
      obtain ⟨a, b, hab⟩ := coeff_identity p
      refine ⟨R_125.toFrac a, R_125.toFrac b, fun _ => ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, ?_⟩
      change R_125.toFrac a * (R_125.toFrac w * R_125.toFrac w) +
        R_125.toFrac b * (1 - eval i r * R_125.toFrac w) = 1
      rw [← hp]
      simpa only [map_mul, map_one, map_sub, map_add] using congrArg R_125.toFrac hab
    · have hU : eval i U ≠ 0 := fun h =>
        w_ne_zero (R_125.toFrac_injective (h.trans (map_zero R_125.toFrac).symm))
      refine ⟨(eval i U * eval i U)⁻¹, 0, fun h' => (h h').elim, ?_⟩
      rw [zero_mul, add_zero, inv_mul_cancel₀ (mul_ne_zero hU hU)]
  choose a b hab he using hi
  refine ⟨RestrictedProduct.mk a (r.property.mono fun i h => (hab i h).1),
    RestrictedProduct.mk b (r.property.mono fun i h => (hab i h).2), ?_⟩
  apply R_224.ext
  intro i
  simp only [map_add, map_mul, map_sub, map_one]
  exact he i

open MaxRingPrincipal in
private theorem not_max_of_identity {R : Type*} [Ring R] {t : R}
    (hreg : ∀ x : R, x * t = 0 → x = 0)
    (hunit : ∀ x : R, x * t ≠ 1)
    (hidentity : ∀ r : R, ∃ a b : R, a * (t * t) + b * (1 - r * t) = 1) :
    ¬ P_148.left R := by
  classical
  intro hmax
  set N : Submodule R (Colim t) := Submodule.span R {Colim.gen t 0} with hN_def
  have hN : N ≠ ⊤ := by
    intro hN
    have h1 : Colim.gen t 1 ∈ N := hN ▸ Submodule.mem_top
    rw [hN_def, Submodule.mem_span_singleton] at h1
    obtain ⟨x, hx⟩ := h1
    have h2 : Colim.of t 1 (x * t) = Colim.of t 0 x := by
      have hs : sysMap t 0 1 (Nat.zero_le 1) x = x * t := by simp
      rw [← hs]
      exact Module.DirectLimit.of_f
    have h3 : Colim.of t 1 (x * t) = Colim.of t 1 1 := by
      rw [h2, ← Colim.smul_gen, hx, Colim.gen]
    obtain ⟨j, hj1, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h3
    simp only [sysMap_apply] at hj
    have hxt : x * t = 1 := MaxRingCentralRegular.pow_cancel hreg _ hj
    exact hunit x hxt
  have hnt : Nontrivial (Colim t ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
  obtain ⟨P, hP⟩ := hmax (Colim t ⧸ N) hnt
  set v : ℕ → (Colim t ⧸ N) := fun n => N.mkQ (Colim.gen t n) with hv_def
  have hv0 : v 0 ∈ P := by
    have hz : v 0 = 0 := by
      simp only [hv_def, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)
    rw [hz]; exact P.zero_mem
  have hvt : ∀ n, t • v (n + 1) = v n := by
    intro n
    rw [hv_def]
    simp only
    rw [← map_smul, Colim.smul_gen_succ]
  have hspan : ∀ z : Colim t ⧸ N, ∃ (n : ℕ) (x : R), x • v n = z := by
    intro z
    obtain ⟨w, rfl⟩ := N.mkQ_surjective z
    obtain ⟨n, x, hx⟩ := Colim.exists_gen t w
    exact ⟨n, x, by rw [hv_def]; simp only; rw [← map_smul, hx]⟩
  -- maximality of `P`: if `s • w ∉ P` then `(1 - u s) • w ∈ P` for some `u`
  have hgen : ∀ (s : R) (w : Colim t ⧸ N), s • w ∉ P → ∃ u : R, (1 - u * s) • w ∈ P := by
    intro s w hw
    have hsup : Submodule.span R {s • w} ⊔ P = ⊤ :=
      hP.2 _ (lt_of_le_of_ne le_sup_right fun hcon => hw (hcon ▸
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hmem : w ∈ Submodule.span R {s • w} ⊔ P := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨y, hy, p, hp, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨u, ?_⟩
    have : (1 - u * s) • w = p := by
      rw [sub_smul, one_smul, mul_smul]
      nth_rewrite 1 [← hsum]
      abel
    rw [this]; exact hp
  have hall : ∀ n, v n ∈ P := by
    intro n
    induction n with
    | zero => exact hv0
    | succ m hvm =>
      by_contra hn
      have htw : t • v (m + 2) ∉ P := by rw [hvt]; exact hn
      have httw : (t * t) • v (m + 2) ∈ P := by rw [mul_smul, hvt, hvt]; exact hvm
      obtain ⟨u, hu⟩ := hgen t (v (m + 2)) htw
      obtain ⟨a, b, hab⟩ := hidentity u
      apply htw
      have hv : v (m + 2) ∈ P := by
        nth_rewrite 1 [← one_smul R (v (m + 2)), ← hab]
        rw [add_smul, mul_smul, mul_smul]
        exact P.add_mem (P.smul_mem a (by rwa [← mul_smul])) (by rw [mul_smul]; exact P.smul_mem b hu)
      exact P.smul_mem t hv
  refine hP.1 (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨n, x, hx⟩ := hspan z
  exact hx ▸ P.smul_mem x (hall n)

theorem not_left_max : ¬ P_148.left R_224 := by
  apply not_max_of_identity (t := U) _ _ identity
  · intro x hx
    apply R_224.ext
    intro i
    have hh := congrArg (eval i) hx
    rw [map_mul, map_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (fun h =>
      w_ne_zero (R_125.toFrac_injective (h.trans (map_zero R_125.toFrac).symm)))
  · intro x hx
    obtain ⟨i, hi⟩ := x.property.exists
    obtain ⟨a, ha⟩ := hi
    have hh := congrArg (eval i) hx
    rw [map_mul, map_one] at hh
    change x.val i * R_125.toFrac w = 1 at hh
    rw [← ha] at hh
    exact w_not_left_unit a (R_125.toFrac_injective
      ((map_mul R_125.toFrac _ _).trans (hh.trans (map_one R_125.toFrac).symm)))

end DartLean.R_224

namespace DartLean

@[dart_ring_property]
theorem not_P_148_left_R_224 : ¬ P_148.left R_224 := R_224.not_left_max

end DartLean
