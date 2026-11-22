module

public import DartLean.Slop.RingTheorems.T_100528
public import DartLean.Slop.RingTheorems.T_99
public import DartLean.Slop.FPF.AbelianTopFPFOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_101173` — a semiperfect one-sided FPF ring is Ore on the same side

Together with `T_100528` (semiperfect ∧ right FPF ⟹ left Ore, Faticoni 1988 Prop. 4.9) a semiperfect
one-sided FPF ring is Ore on both sides.

**Literature.**  This is the "same side" half of T. G. Faticoni, *Semi-perfect FPF rings and
applications*, J. Algebra 107 (1987) 297–315, Thm 3.3(a) ("classical (left and right) ring of
quotients").  Faticoni's printed proof uses his Lemma 3.2(d) (right regular elements are regular),
which the note added in proof withdraws and which is false in general; the note re-imposes it as a
hypothesis.  S. S. Page, *Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401, Prop. 4.1, and
Faith–Page, *FPF Ring Theory* (1984) 2.15, also assume right regular elements are left regular.
No published proof without that
hypothesis is known, so this file gives its own argument (`citation: []`).

**Proof** of the left-handed core (left modules throughout, `E` an injective hull of `_R R` with `ι : R ↪ E`;
`l(x) = {y | y x = 0}`).

* *Page's Theorem 2.1* (S. S. Page, *Semiperfect FPF rings*, Proc. AMS 89 (1983) 395–401,
  `PageFPF.exists_eq_span_singleton`): every f.g. `N` with `ι R ⊆ N ⊆ E` is `R d`, `l(d) = 0`.
  Finite left uniform dimension (Faith–Page 2.1A) makes `R a` essential whenever `l(a) = 0`.
* (S0) `l(c)` essential ⟹ `c ∈ J`: else the semipotent ring `R` has `0 ≠ f = f² ∈ R c`; then `l(f)`
  is essential (preimage of `l(c)`) but meets `R f` in `0`.
* (S2) `m ∈ E` with `l(m)` essential lies in `ι R`: write `ι R + R m = R d'`, `ι 1 = a d'`,
  `m = c d'`, `1 = x a + y c`.  Then `l(c) = l(m)`, so `c ∈ J` and `x a = 1 - y c` is a unit;
  hence `d' ∈ ι R` and `m ∈ ι R`.
* (S3) `l(d) = 0` and `l(x)` essential ⟹ `x ∈ d R`: extend `a d ↦ ι(a x)` to `F : R → E` and put
  `m = F 1`, so `d m = ι x` and `l(m) ⊇ l(x) d`, which is essential; by (S2) `m = ι q`, `x = d q`.

Now let `s` be regular and `b ∈ R`.
1. Right multiplication by `s` extends to an automorphism `φ` of `E`.  With `q = φ⁻¹(ι b)` write
   `ι R + R q = R d'` (Page) and `d' = ι α + β q`; then `φ d' = ι d` with `d = α s + β b`, and
   `R s + R b = R d`: `s = u d`, `b = v d`, `l(d) = 0`, `α u + β v = 1`.
2. `u` is regular: `l(u) ⊆ l(s) = 0`; if `u x = 0` then `l(x) ⊇ R u` is essential, so `x = d q`
   (S3) and `s q = u x = 0`, whence `q = 0`.
3. Stable range one (semilocal, Bass, `T_99`) gives `y` with `w = u + y v` a unit (Lemma t,
   `AbelianTopFPF.exists_mul_eq_mul_of_isStableRange1`).  Put
   `t = 1 - v w⁻¹ y`.  Then `t v = v w⁻¹ u`, so `t b = (v w⁻¹) s`, and `t` is regular:
   `z t = 0 ⟹ z v w⁻¹ u = 0 ⟹ z v w⁻¹ = 0 ⟹ z = 0`, and
   `t z = 0 ⟹ y z = (1 - u w⁻¹) y z ⟹ u w⁻¹ y z = 0 ⟹ w⁻¹ y z = 0 ⟹ z = 0`.
-/

namespace T101173

open PageFPF T100528

variable {R : Type u} [Ring R]

/-- (S0) In a semiperfect ring, an element with essential left annihilator lies in the Jacobson
radical. -/
theorem mem_jacobson_of_isEssential (h25 : P_25 R) {c : R}
    (hc : IsEssential (LinearMap.ker (LinearMap.mulRight R c))) : c ∈ Ring.jacobson R := by
  by_contra hJ
  obtain ⟨f, hf, hfmem, hf0⟩ := isSemipotentRing_of_p25 h25 c hJ
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hfmem
  have hess : IsEssential (LinearMap.ker (LinearMap.mulRight R (a * c))) := by
    have := essential_comap (LinearMap.mulRight R a) hc
    convert this using 1
    ext y
    simp [mul_assoc]
  refine hess (Submodule.span R {a * c}) (by simpa using hf0) (eq_bot_iff.mpr ?_)
  rintro y ⟨hy1, hy2⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply, smul_eq_mul, mul_assoc,
    hf.eq] at hy1
  rw [Submodule.mem_bot, smul_eq_mul, hy1]

/-- **Left-handed core**: a semiperfect left FPF ring is left Ore. -/
theorem P_94_left_of_P_25_of_P_79_left (h25 : P_25 R) (h79 : P_79.{u}.left R) :
    P_94.left R := by
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have hι := hhull.injective_map
  have hess := hhull.essential_range
  have hdim : HasFiniteUniformDimension R R :=
    InjectivityRules.P_85_left_of_semiperfect_fpf h25 h79
  have hfgι : (LinearMap.range ι).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := R)).map ι
  have page : ∀ y : E, ∃ d : E, LinearMap.range ι ⊔ Submodule.span R {y} = Submodule.span R {d} ∧
      ∀ x : R, x • d = 0 → x = 0 := by
    intro y
    obtain ⟨d, -, hd, hann⟩ := exists_eq_span_singleton h25 h79 hι hess
      (N := LinearMap.range ι ⊔ Submodule.span R {y}) (hfgι.sup (Submodule.fg_span_singleton y))
      le_sup_left
    exact ⟨d, hd, hann⟩
  have hι1 : ∀ x : R, x • ι 1 = ι x := fun x => by rw [← map_smul, smul_eq_mul, mul_one]
  -- right multiplication by a left-regular element extends to an automorphism of `E`
  have auto : ∀ d : R, (∀ x : R, x * d = 0 → x = 0) →
      ∃ φ : E →ₗ[R] E, Function.Bijective φ ∧ ∀ x, φ (ι x) = ι (x * d) := by
    intro d hd
    obtain ⟨φ, hφ⟩ := hhull.injective_module.out ι hι (ι ∘ₗ LinearMap.mulRight R d)
    refine ⟨φ, bijective_of hhull φ (fun x hx => hd x (hι ?_))
      (isEssential_map hhull (Goldie.isEssential_range_mulRight hdim hd)) ?_, fun x => by
        simp [hφ x]⟩
    · rw [hφ x] at hx; simpa using hx
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨ι x, by simp [hφ x]⟩
  -- (S2)
  have S2 : ∀ m : E, IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R E m)) →
      m ∈ LinearMap.range ι := by
    intro m hm
    obtain ⟨d', hd', hann⟩ := page m
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (hd' ▸ Submodule.mem_sup_left (⟨1, rfl⟩ : ι 1 ∈ LinearMap.range ι))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hd' ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
    have hd'mem : d' ∈ LinearMap.range ι ⊔ Submodule.span R {m} :=
      hd' ▸ Submodule.mem_span_singleton_self d'
    obtain ⟨_, ⟨x, rfl⟩, w, hw, hsum⟩ := Submodule.mem_sup.mp hd'mem
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h1 : x * a + y * c = 1 := by
      have : (x * a + y * c - 1) • d' = 0 := by
        rw [sub_smul, add_smul, ← smul_smul, ← smul_smul, ha, hc, hι1, hsum, one_smul, sub_self]
      exact sub_eq_zero.mp (hann _ this)
    have hcJ : c ∈ Ring.jacobson R := by
      refine mem_jacobson_of_isEssential h25 ?_
      convert hm using 1
      ext t
      simp only [LinearMap.mem_ker, LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply,
        ← hc, smul_smul]
      exact ⟨fun h => by rw [h, zero_smul], fun h => hann _ h⟩
    have hJ' : y * c ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_left y hcJ
    obtain ⟨w, hw⟩ := isUnit_one_sub_of_mem_jacobson hJ'
    have hxa : x * a = (w : R) := by rw [hw]; rw [← h1]; abel
    have hg : ((w⁻¹ : Rˣ) * x) * a = 1 := by rw [mul_assoc, hxa, Units.inv_mul]
    have hd'ι : d' = ι ((w⁻¹ : Rˣ) * x) := by
      rw [← hι1, ← ha, smul_smul, hg, one_smul]
    exact ⟨c * ((w⁻¹ : Rˣ) * x), by rw [← hι1, ← smul_smul, hι1, ← hd'ι, hc]⟩
  -- (S3)
  have S3 : ∀ d x : R, (∀ z : R, z * d = 0 → z = 0) →
      IsEssential (LinearMap.ker (LinearMap.mulRight R x)) → ∃ q, d * q = x := by
    intro d x hd hx
    obtain ⟨F, hF⟩ := hhull.injective_module.out (LinearMap.mulRight R d)
      (Goldie.injective_mulRight hd) (ι ∘ₗ LinearMap.mulRight R x)
    have hdm : d • F 1 = ι x := by
      have := hF 1
      simp only [LinearMap.mulRight_apply, one_mul, LinearMap.coe_comp, Function.comp_apply]
        at this
      rw [← this, ← map_smul, smul_eq_mul, mul_one]
    have hmess : IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R E (F 1))) := by
      have h1 : IsEssentialIn ((LinearMap.ker (LinearMap.mulRight R x)).map
          (LinearMap.mulRight R d)) ⊤ := by
        have := (isEssentialIn_top_iff.mpr hx).map (Goldie.injective_mulRight hd)
        rw [Submodule.map_top] at this
        exact this.trans (isEssentialIn_top_iff.mpr (Goldie.isEssential_range_mulRight hdim hd))
      refine (isEssentialIn_top_iff.mp h1).mono ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply] at ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, LinearMap.mulRight_apply,
        ← smul_smul, hdm, ← map_smul, smul_eq_mul, ha, map_zero]
    obtain ⟨q, hq⟩ := S2 _ hmess
    refine ⟨q, hι ?_⟩
    rw [← hι1, ← smul_smul, hι1, hq, hdm]
  have hsr : IsStableRange1 R := T_99 h25.1
  -- the elementwise left Ore condition
  have hore : ∀ (b s : R), s ∈ nonZeroDivisors R →
      ∃ t ∈ nonZeroDivisors R, ∃ y, t * b = y * s := by
    intro b s hs
    have hsR : ∀ x : R, x * s = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hs).2 x hx
    have hsL : ∀ x : R, s * x = 0 → x = 0 := fun x hx => (mem_nonZeroDivisors_iff.mp hs).1 x hx
    -- Step 1: `R s + R b = R d` with `l(d) = 0`
    obtain ⟨φ, hφbij, hφ⟩ := auto s hsR
    obtain ⟨q, hq⟩ := hφbij.2 (ι b)
    obtain ⟨d', hd', hann⟩ := page q
    have hd'mem : d' ∈ LinearMap.range ι ⊔ Submodule.span R {q} :=
      hd' ▸ Submodule.mem_span_singleton_self d'
    obtain ⟨_, ⟨α, rfl⟩, w, hw, hsum⟩ := Submodule.mem_sup.mp hd'mem
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    set d := α * s + β * b with hd
    have hφd : φ d' = ι d := by
      rw [← hsum, map_add, map_smul, hφ, hq, hd, map_add, ← smul_eq_mul β b, map_smul]
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      (hd' ▸ Submodule.mem_sup_left (⟨1, rfl⟩ : ι 1 ∈ LinearMap.range ι))
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
      (hd' ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
    have hsd : s = u * d := hι (by
      rw [← hι1 (u * d), ← smul_smul, hι1, ← hφd, ← map_smul, hu, hφ, one_mul])
    have hbd : b = v * d := hι (by
      rw [← hι1 (v * d), ← smul_smul, hι1, ← hφd, ← map_smul, hv, hq])
    have hdL : ∀ x : R, x * d = 0 → x = 0 := fun x hx => hann x (hφbij.1 (by
      rw [map_smul, hφd, ← map_smul, smul_eq_mul, hx, map_zero, map_zero]))
    have huv : α * u + β * v = 1 := by
      have : (α * u + β * v - 1) * d = 0 := by
        rw [sub_mul, add_mul, mul_assoc, mul_assoc, ← hsd, ← hbd, one_mul, ← hd, sub_self]
      exact sub_eq_zero.mp (hdL _ this)
    -- Step 2: `u` is regular
    have huL : ∀ x : R, x * u = 0 → x = 0 := fun x hx =>
      hsR x (by rw [hsd, ← mul_assoc, hx, zero_mul])
    have huR : ∀ x : R, u * x = 0 → x = 0 := by
      intro x hx
      have hxe : IsEssential (LinearMap.ker (LinearMap.mulRight R x)) :=
        (Goldie.isEssential_range_mulRight hdim huL).mono (by
          rintro _ ⟨r, rfl⟩
          simp [mul_assoc, hx])
      obtain ⟨q', rfl⟩ := S3 d x hdL hxe
      rw [hsL q' (by rw [hsd, mul_assoc, hx]), mul_zero]
    -- Step 3: stable range one (Lemma t)
    obtain ⟨t, ht, y, hty⟩ :=
      AbelianTopFPF.exists_mul_eq_mul_of_isStableRange1 hsr huv huL huR
    exact ⟨t, ht, y, by rw [hbd, hsd, ← mul_assoc, hty, mul_assoc]⟩
  choose t ht y hty using hore
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s ↦ y r s.val s.property
    oreDenom := fun r s ↦ ⟨t r s.val s.property, ht r s.val s.property⟩
    ore_eq := fun r s ↦ hty r s.val s.property }⟩

end T101173

variable {R : Type u} [Ring R]

/-- **T_101173**: semiperfect ∧ right FPF ⟹ right Ore. -/
@[dart_ring_theorem]
theorem T_101173 : P_25 R ∧ P_79.{u}.right R → P_94.right R := fun ⟨h25, h79⟩ =>
  T101173.P_94_left_of_P_25_of_P_79_left (R := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_25).mp h25) h79

/-- Mirror of **T_101173**: semiperfect ∧ left FPF ⟹ left Ore. -/
theorem T_101173_left : P_25 R ∧ P_79.{u}.left R → P_94.left R := fun ⟨h25, h79⟩ =>
  T101173.P_94_left_of_P_25_of_P_79_left h25 h79

end DartLean
