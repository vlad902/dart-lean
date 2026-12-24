module

public import DartLean.Slop.RingTheorems.T_102269.Clearing
public import DartLean.Slop.FPF.FPFHereditaryNoetherian
public import DartLean.RingProperties.P_80.Def

@[expose] public section

/-! # The hull endomorphism ring of a left FPF, right Rickart ring is a quotient ring

Let `R` be left FPF and right Rickart, let `E` be the injective hull of the left regular module
and let `S = End E`. Then right multiplication embeds `Rᵐᵒᵖ` in `S`, every element of `S` is a
left fraction of `Rᵐᵒᵖ`, and `S` is right self-injective. Hence `S` is a classical left quotient
ring of `Rᵐᵒᵖ`. No semiprimeness or nonsingularity is assumed.

The proof clears denominators with `FPFACCP.exists_unit_clearing`. If an automorphism `G` of `E`
sends `1` to `x ∈ R`, then `R x` is essential, so the Rickart condition gives `r(x) = 0`. Clearing
twice more shows that an endomorphism of `E` which vanishes at `1` is zero. Thus evaluation at `1`
is a bijection `S → E`, and both conclusions follow.

The same clearing gives the right Ore condition (`exists_right_ore`). If `R` is also left Ore,
then `R` is left CS (`isCSRing`). If every element with zero right annihilator is a unit, then
`R = E` is left self-injective (`injective_of_isUnit`).

Faticoni, *Localization in finite dimensional FPF rings*, Pacific J. Math. 134 (1988), 79–99,
proves the corresponding results for a right FPF ring of finite right uniform dimension: the right
regular elements form a left Ore set (Corollary 3.3(c)), and if they are regular then `End E ≅ E` is
a right self-injective classical left quotient ring (Lemma 3.6(c) and Theorem 4.3). The argument
here is similar, but `exists_unit_clearing` replaces his Theorem 2.6, so no finite dimension is
assumed. The Rickart condition supplies the regularity. Page, *Semiperfect FPF rings*, Proc. Amer.
Math. Soc. 89 (1983), Proposition 4.1, is an earlier semiperfect case.
-/

namespace DartLean.FPFRickartQuotient

open MulOpposite FPFHullTrace FPFACCP

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]
variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

theorem apply_eq_smul (f : R →ₗ[R] E) (r : R) : f r = r • f 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

include hι

/-- The image of `1` under an automorphism of the hull has zero right annihilator. -/
theorem eq_zero_of_mul_eq_zero (hrick : IsRightRickartRing R) {G : Module.End R E}
    (hG : IsUnit G) {x : R} (hx : ι x = G (ι 1)) {z : R} (hz : x * z = 0) : z = 0 := by
  obtain ⟨e, he, hann⟩ := hrick x
  have hxe : x * e = 0 := (hann e).mpr he.eq
  suffices h : e = 0 by rw [← (hann z).mp hz, h, zero_mul]
  have hbij := (Module.End.isUnit_iff G).mp hG
  by_contra h0
  obtain ⟨w, hw⟩ := hbij.2 (ι e)
  have hK : (Submodule.span R {ι e}).comap G ≠ ⊥ := fun h => by
    have hmem : w ∈ (Submodule.span R {ι e}).comap G := by
      rw [Submodule.mem_comap, hw]
      exact Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at hmem
    rw [hmem, map_zero] at hw
    exact h0 (hι.injective_map (hw.symm.trans (map_zero ι).symm))
  obtain ⟨y, ⟨⟨c, rfl⟩, hy⟩, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hι.essential_range _ hK)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hy
  have hGc : G (ι c) = ι (c * x) := by
    rw [apply_eq_smul ι c, map_smul, ← hx, ← map_smul, smul_eq_mul]
  have hse : s * e = c * x := hι.injective_map (by rw [← hGc, ← hs, ← smul_eq_mul, map_smul])
  have h1 : c * x = 0 := by rw [← hse, ← he.eq, ← mul_assoc, hse, mul_assoc, hxe, mul_zero]
  exact hy0 (hbij.1 (by rw [hGc, h1, map_zero, map_zero]))

variable (hrick : IsRightRickartRing R) (h79 : P_79.left R)
include hrick h79

/-- An endomorphism of the hull vanishing at `1` is zero. -/
theorem eq_zero_of_apply_one {f : Module.End R E} (hf : f (ι 1) = 0) : f = 0 := by
  ext v
  obtain ⟨G, hG, ⟨x, hx⟩, hv⟩ := exists_unit_clearing hι h79 ![v]
  obtain ⟨y, hy⟩ := hv 0
  obtain ⟨G', -, hG'⟩ := isUnit_iff_exists.mp hG
  have hGG (e : E) : G' (G e) = e := LinearMap.congr_fun hG' e
  let w := f (G' (ι 1))
  have hxw : x • w = 0 := by
    rw [← map_smul, ← map_smul, ← apply_eq_smul, hx, hGG, hf]
  obtain ⟨H, hH, -, hw⟩ := exists_unit_clearing hι h79 ![w]
  obtain ⟨z, hz⟩ := hw 0
  have hz' : ι z = H w := hz
  have hxz : x * z = 0 := hι.injective_map (by
    rw [← smul_eq_mul, map_smul, hz', ← map_smul, hxw, map_zero, map_zero])
  have hw0 : w = 0 := ((Module.End.isUnit_iff H).mp hH).1 (by
    rw [← hz', eq_zero_of_mul_eq_zero hι hrick hG hx hxz, map_zero, map_zero])
  have hy' : ι y = G v := hy
  rw [LinearMap.zero_apply, ← hGG v, ← hy', apply_eq_smul ι y, map_smul, map_smul]
  change y • w = 0
  rw [hw0, smul_zero]

theorem ext_apply_one {f g : Module.End R E} (h : f (ι 1) = g (ι 1)) : f = g :=
  sub_eq_zero.mp (eq_zero_of_apply_one hι hrick h79 (by rw [LinearMap.sub_apply, h, sub_self]))

/-- Right multiplication, as a ring homomorphism into the endomorphism ring of the hull. -/
noncomputable def multiplierHom : Rᵐᵒᵖ →+* Module.End R E where
  toFun := multiplier hι
  map_one' := ext_apply_one hι hrick h79 (by simp [multiplier_apply])
  map_mul' r s := ext_apply_one hι hrick h79 (by simp [multiplier_apply])
  map_zero' := ext_apply_one hι hrick h79 (by simp [multiplier_apply])
  map_add' r s := ext_apply_one hι hrick h79 (by simp [multiplier_apply])

theorem multiplierHom_apply_one (r : Rᵐᵒᵖ) :
    multiplierHom hι hrick h79 r (ι 1) = ι r.unop := by
  change multiplier hι r (ι 1) = _
  rw [multiplier_apply, one_mul]

theorem multiplierHom_injective : Function.Injective (multiplierHom hι hrick h79) := by
  intro r s h
  apply unop_injective
  apply hι.injective_map
  rw [← multiplierHom_apply_one hι hrick h79, h, multiplierHom_apply_one]

/-- Every endomorphism of the hull is a left fraction of right multiplications. -/
theorem isLeftFractions : LeftFractions.IsLeftFractions (multiplierHom hι hrick h79) := by
  intro q
  obtain ⟨G, hG, ⟨x, hx⟩, hv⟩ := exists_unit_clearing hι h79 ![q (ι 1)]
  obtain ⟨y, hy⟩ := hv 0
  have hGx : multiplierHom hι hrick h79 (op x) = G :=
    ext_apply_one hι hrick h79 (by rw [multiplierHom_apply_one, unop_op, hx])
  refine ⟨op x, op y, hGx ▸ hG, ?_⟩
  rw [hGx]
  exact ext_apply_one hι hrick h79 (by rw [multiplierHom_apply_one, unop_op, hy]; rfl)

/-- The endomorphism ring of the hull is right self-injective. -/
theorem selfInjective : P_80.right (Module.End R E) := by
  have hex (e : E) : ∃ c : Module.End R E, c (ι 1) = e := by
    obtain ⟨c, hc⟩ := hι.injective_module.out ι hι.injective_map (LinearMap.toSpanSingleton R E e)
    exact ⟨c, by rw [hc, LinearMap.toSpanSingleton_apply, one_smul]⟩
  choose c hc using hex
  have hext {f g : Module.End R E} (h : f (ι 1) = g (ι 1)) : f = g :=
    ext_apply_one hι hrick h79 h
  have hadd (d e : E) : c (d + e) = c d + c e := hext (by simp [hc])
  have hmul (f : Module.End R E) (r : R) :
      (f * multiplierHom hι hrick h79 (op r)) (ι 1) = r • f (ι 1) := by
    rw [mul_apply_eq_comp, multiplierHom_apply_one, unop_op, apply_eq_smul ι r, map_smul]
  have hsmul (r : R) (e : E) : c (r • e) = c e * multiplierHom hι hrick h79 (op r) :=
    hext (by rw [hmul, hc, hc])
  refine Module.Baer.injective fun I g => ?_
  let N : Submodule R E :=
    { carrier := {e | op (c e) ∈ I}
      zero_mem' := by
        have : c 0 = 0 := hext (by simp [hc])
        simp [this]
      add_mem' := fun {d e} hd he => by
        change op (c (d + e)) ∈ I
        rw [hadd, op_add]
        exact I.add_mem hd he
      smul_mem' := fun r e he => by
        change op (c (r • e)) ∈ I
        rw [hsmul, op_mul]
        exact I.mul_mem_left _ he }
  let k : N →ₗ[R] E :=
    { toFun := fun e => (g ⟨op (c e), e.property⟩).unop (ι 1)
      map_add' := fun d e => by
        have : (⟨op (c (d + e : N)), (d + e).property⟩ : I) = ⟨op (c d), d.property⟩ + ⟨op (c e), e.property⟩ :=
          Subtype.ext (by simp [hadd])
        rw [this, map_add, unop_add, LinearMap.add_apply]
      map_smul' := fun r e => by
        have : (⟨op (c (r • e : N)), (r • e).property⟩ : I) =
            op (multiplierHom hι hrick h79 (op r)) • ⟨op (c e), e.property⟩ :=
          Subtype.ext (by simp [hsmul])
        rw [this, map_smul, smul_eq_mul, unop_mul, unop_op, hmul, RingHom.id_apply] }
  obtain ⟨h, hh⟩ := hι.injective_module.out N.subtype N.injective_subtype k
  refine ⟨LinearMap.toSpanSingleton _ _ (op h), fun x hx => ?_⟩
  have hcx : c (x.unop (ι 1)) = x.unop := hext (hc _)
  have hxN : x.unop (ι 1) ∈ N := by
    change op (c _) ∈ I
    rwa [hcx, op_unop]
  apply unop_injective
  apply hext
  have h1 := hh ⟨_, hxN⟩
  have h2 : (⟨op (c (x.unop (ι 1))), hxN⟩ : I) = ⟨x, hx⟩ := Subtype.ext (congrArg op hcx)
  change h (x.unop (ι 1)) = (g ⟨op (c (x.unop (ι 1))), hxN⟩).unop (ι 1) at h1
  rw [h2] at h1
  exact h1

/-! ## The Ore condition and the CS condition -/

omit h79 in
/-- The image of `1` under an automorphism of the hull is regular. -/
theorem mem_nonZeroDivisors {G : Module.End R E} (hG : IsUnit G) {x : R} (hx : ι x = G (ι 1)) :
    x ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff.mpr
    ⟨fun z hz => eq_zero_of_mul_eq_zero hι hrick hG hx hz, fun y hy => ?_⟩
  apply hι.injective_map
  apply ((Module.End.isUnit_iff G).mp hG).1
  rw [apply_eq_smul ι y, map_smul, ← hx, ← map_smul, smul_eq_mul, hy, map_zero, map_zero]

/-- The right Ore condition. Extend `r c ↦ r a` to a map `R → E` and clear its value at `1`. -/
theorem exists_right_ore (a : R) {c : R} (hc : c ∈ nonZeroDivisors R) :
    ∃ x ∈ nonZeroDivisors R, ∃ y, a * x = c * y := by
  obtain ⟨h, hh⟩ := hι.injective_module.out (LinearMap.mulRight R c)
    (fun r s hrs => sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hc).2 _ (by
      rw [sub_mul, sub_eq_zero]; exact hrs))) (ι ∘ₗ LinearMap.mulRight R a)
  have hce : c • h 1 = ι a := by
    rw [← apply_eq_smul h c]
    simpa using hh 1
  obtain ⟨G, hG, ⟨x, hx⟩, hv⟩ := exists_unit_clearing hι h79 ![h 1]
  obtain ⟨y, hy⟩ := hv 0
  have hy' : ι y = G (h 1) := hy
  refine ⟨x, mem_nonZeroDivisors hι hrick hG hx, y, hι.injective_map ?_⟩
  calc ι (a * x) = G (a • ι 1) := by rw [← smul_eq_mul, map_smul, hx, map_smul]
    _ = G (c • h 1) := by rw [hce, ← apply_eq_smul]
    _ = ι (c * y) := by rw [map_smul, ← hy', ← map_smul, smul_eq_mul]

omit hrick in
/-- Regular elements act injectively on the hull. -/
theorem eq_zero_of_smul_eq_zero {u : R} (hu : u ∈ nonZeroDivisors R) {w : E} (h : u • w = 0) :
    w = 0 := by
  obtain ⟨G, hG, -, hv⟩ := exists_unit_clearing hι h79 ![w]
  obtain ⟨y, hy⟩ := hv 0
  have hy' : ι y = G w := hy
  have huy : u * y = 0 := hι.injective_map (by
    rw [← smul_eq_mul, map_smul, hy', ← map_smul, h, map_zero, map_zero])
  apply ((Module.End.isUnit_iff G).mp hG).1
  rw [← hy', (mem_nonZeroDivisors_iff.mp hu).1 y huy, map_zero, map_zero]

/-- If the regular elements also satisfy the left Ore condition, then every point of the hull
has a regular multiple in the ring. -/
theorem exists_smul_mem_range
    (hore : ∀ a, ∀ c ∈ nonZeroDivisors R, ∃ u ∈ nonZeroDivisors R, ∃ v, u * a = v * c) (e : E) :
    ∃ u ∈ nonZeroDivisors R, ∃ v, u • e = ι v := by
  obtain ⟨G, hG, ⟨x, hx⟩, hv⟩ := exists_unit_clearing hι h79 ![e]
  obtain ⟨y, hy⟩ := hv 0
  have hy' : ι y = G e := hy
  obtain ⟨u, hu, v, huv⟩ := hore y x (mem_nonZeroDivisors hι hrick hG hx)
  refine ⟨u, hu, v, ((Module.End.isUnit_iff G).mp hG).1 ?_⟩
  rw [map_smul, ← hy', ← map_smul, smul_eq_mul, huv, apply_eq_smul ι v, map_smul, ← hx,
    ← map_smul, smul_eq_mul]

/-- A left FPF, right Rickart, left Ore ring is left CS. Let `P` be a projection of the hull onto
a hull of the left ideal `I`, let `u • P 1 = v` with `u` regular and `v ∈ R`, and let `1 - g`
generate the right annihilator of `v`. Then `P E ∩ R = R g`, so `I` is essential in `R g`. -/
theorem isCSRing
    (hore : ∀ a, ∀ c ∈ nonZeroDivisors R, ∃ u ∈ nonZeroDivisors R, ∃ v, u * a = v * c) :
    IsCSRing R := by
  intro I
  obtain ⟨D, hID, -, ⟨D', hD⟩, -⟩ :=
    exists_isCompl_isEssentialIn_of_injective hι.injective_module (Submodule.map ι I)
  let P : Module.End R E := D.projection D' hD
  have hPD (e : E) : P e ∈ D := Submodule.projection_apply_mem hD e
  have hP {e : E} (he : e ∈ D) : P e = e := Submodule.projection_apply_of_mem_left hD he
  obtain ⟨u, hu, v, huv⟩ := exists_smul_mem_range hι hrick h79 hore (P (ι 1))
  have hvD : ι v ∈ D := huv ▸ D.smul_mem u (hPD _)
  obtain ⟨f, hf, hann⟩ := hrick v
  let g := 1 - f
  have hvg : v * g = v := by
    dsimp [g]
    rw [mul_sub, mul_one, (hann f).mpr hf.eq, sub_zero]
  have hgz {z : R} (hz : v * z = 0) : g * z = 0 := by
    dsimp [g]
    rw [sub_mul, one_mul, (hann z).mp hz, sub_self]
  -- right multiplication by `g` fixes the range of `P`
  let M : Module.End R E := multiplier hι (op g)
  have hM (r : R) : M (ι r) = ι (r * g) := multiplier_apply hι _ r
  have hMP : M * P = P := ext_apply_one hι hrick h79 (sub_eq_zero.mp
    (eq_zero_of_smul_eq_zero hι h79 hu (by
      rw [smul_sub, mul_apply_eq_comp, ← map_smul, huv, hM, hvg, sub_self])))
  have hfix {r : R} (hr : ι r ∈ D) : r * g = r := hι.injective_map (by
    rw [← hM]
    nth_rw 1 [← hP hr]
    rw [← mul_apply_eq_comp, hMP, hP hr])
  -- `P` fixes `g`
  have hgD : ι g ∈ D := by
    obtain ⟨G, hG, -, hw⟩ := exists_unit_clearing hι h79 ![ι 1 - P (ι 1)]
    obtain ⟨h, hh⟩ := hw 0
    have hh' : ι h = G (ι 1 - P (ι 1)) := hh
    have key (r : R) : ι (r * h) = G (ι r - P (ι r)) := by
      rw [← smul_eq_mul, map_smul, hh', ← map_smul, smul_sub, ← map_smul P, ← apply_eq_smul]
    have hvh : v * h = 0 := hι.injective_map (by
      rw [key, hP hvD, sub_self, map_zero, map_zero])
    have h0 := key g
    rw [hgz hvh, map_zero] at h0
    have := ((Module.End.isUnit_iff G).mp hG).1 (h0.symm.trans (map_zero G).symm)
    rw [sub_eq_zero.mp this]
    exact hPD _
  refine ⟨Ideal.span {g}, (P7.isCompl_iff_eq_span _).mpr ⟨g, hf.one_sub, rfl⟩, fun r hr => ?_,
    fun K hK hK0 h => ?_⟩
  · exact Ideal.mem_span_singleton'.mpr
      ⟨r, hfix (hID.le (Submodule.mem_map_of_mem hr))⟩
  · refine hID.2 (Submodule.map ι K) ?_ ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hK hk)
      rw [← smul_eq_mul, map_smul]
      exact D.smul_mem r hgD
    · exact fun h0 => hK0 (Submodule.map_injective_of_injective hι.injective_map
        (h0.trans (Submodule.map_bot ι).symm))
    · rw [← Submodule.map_inf _ hι.injective_map, h, Submodule.map_bot]

/-- If every element with zero right annihilator is a unit, then `R` is its own injective hull. -/
theorem injective_of_isUnit (hunit : ∀ x : R, (∀ z, x * z = 0 → z = 0) → IsUnit x) :
    Module.Injective R R := by
  have hsurj : Function.Surjective ι := fun e => by
    obtain ⟨G, hG, ⟨x, hx⟩, hv⟩ := exists_unit_clearing hι h79 ![e]
    obtain ⟨y, hy⟩ := hv 0
    have hy' : ι y = G e := hy
    obtain ⟨w, -, hwx⟩ := isUnit_iff_exists.mp
      (hunit x fun z hz => eq_zero_of_mul_eq_zero hι hrick hG hx hz)
    refine ⟨y * w, ((Module.End.isUnit_iff G).mp hG).1 ?_⟩
    rw [apply_eq_smul ι (y * w), map_smul, ← hx, ← map_smul, smul_eq_mul, mul_assoc, hwx, mul_one,
      hy']
  exact (Module.Baer.of_equiv (LinearEquiv.ofBijective ι ⟨hι.injective_map, hsurj⟩).symm
    (Module.Baer.of_injective hι.injective_module)).injective

end DartLean.FPFRickartQuotient
