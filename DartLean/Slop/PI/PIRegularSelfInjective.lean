module

public import DartLean.Slop.PI.AbstractMatrixUnitPI
public import DartLean.Slop.Injectivity.RegularSelfInjectiveTypes
public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.FPF.StronglyRegularFPF

@[expose] public section

/-! # Regular self-injective PI rings are self-injective on both sides

Infrastructure for **T_100433** (Armendariz–Steinberg 1974, Cor. 3.3 / Utumi 1956, Thm 5(1), in the
PI case): a regular left self-injective PI ring is right self-injective.

Route (no type theory, no maximal quotient rings):
* `PIRegularSI.not_P_51_of_copies` — in a left self-injective ring, `n` independent copies of
  `R f` (`f ≠ 0` idempotent) inside `R` give an `n × n` system of matrix units; unbounded `n`
  contradicts PI (`not_P_51_of_matrixUnitSystems`).
* `PIRegularSI.exists_abelianIdem_le` — hence (Goodearl's halving, `exists_copies`) under every
  nonzero idempotent of a regular left self-injective PI ring there is a nonzero abelian one.
* Rowen's theorem (`PIRowen.exists_mem_center`) and regularity of the centre turn `R f R` into a
  nonzero central idempotent `v` with `v ∈ R f R`, so the factor ring `R v` has the full abelian
  idempotent `v f` and is right self-injective (`P_80_right_and_P_79_right_of_full_abelianIdem`,
  Utumi's strongly regular case + Morita).
* A maximal orthogonal family of such `v` has zero annihilator, and right self-injectivity glues
  over it (`injective_of_central_family`, applied to `Rᵐᵒᵖ`; the gluing of the local solutions is
  left self-injectivity of `R`).
-/

namespace DartLean

namespace PIRegularSI

universe u

open MulOpposite

variable {R : Type u} [Ring R]

/-! ### Copies of `R f` give matrix units -/

/-- In a left self-injective ring, `n` independent copies of `R f` inside `R` yield elements
`yᵢ ∈ f R`, `zᵢ` with `yⱼ zᵢ = δᵢⱼ f`. -/
theorem exists_dual_family (hinj : Module.Injective R R) {f : R} (hf : IsIdempotentElem f)
    {ι : Type} [DecidableEq ι] (φ : (ι → ↥(Ideal.span {f} : Ideal R)) →ₗ[R] R)
    (hφ : Function.Injective φ) :
    ∃ y z : ι → R, (∀ j, f * y j = y j) ∧ ∀ i j, y j * z i = if i = j then f else 0 := by
  have hfmem : f ∈ (Ideal.span {f} : Ideal R) := Ideal.mem_span_singleton_self f
  set y : ι → R := fun j => φ (Pi.single j ⟨f, hfmem⟩) with hy
  have hz : ∀ i, ∃ z : R, ∀ v, φ v * z = ((v i : ↥(Ideal.span {f} : Ideal R)) : R) := by
    intro i
    obtain ⟨h, hh⟩ := hinj.out φ hφ
      ((Ideal.span {f} : Ideal R).subtype ∘ₗ LinearMap.proj i)
    refine ⟨h 1, fun v => ?_⟩
    rw [show φ v * h 1 = h (φ v) by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one], hh v]
    rfl
  choose z hz using hz
  refine ⟨y, z, fun j => ?_, fun i j => ?_⟩
  · have hsm : f • (Pi.single j ⟨f, hfmem⟩ : ι → ↥(Ideal.span {f} : Ideal R)) =
        Pi.single j ⟨f, hfmem⟩ := by
      rw [← Pi.single_smul]
      congr 1
      exact Subtype.ext hf.eq
    change f * φ _ = φ _
    rw [← smul_eq_mul, ← map_smul, hsm]
  · rw [hz]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- **Copies of `R f` of every size refute PI** in a left self-injective ring. -/
theorem not_P_51_of_copies (hinj : Module.Injective R R)
    (h : ∀ N : ℕ, ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι),
      N < Fintype.card ι ∧ ∃ φ : (ι → ↥(Ideal.span {f} : Ideal R)) →ₗ[R] R,
        Function.Injective φ) : ¬ P_51 R := by
  classical
  refine AbstractMatrixUnits.not_P_51_of_matrixUnitSystems (RingHom.id R) fun N => ?_
  obtain ⟨f, hf, hf0, ι, _, hN, φ, hφ⟩ := h N
  obtain ⟨y, z, hfy, hyz⟩ := exists_dual_family hinj hf φ hφ
  set M := Fintype.card ι with hM
  have hM0 : 0 < M := by omega
  set e : Fin M ≃ ι := (Fintype.equivFin ι).symm
  set idx : ℕ → ι := fun a => e ⟨a % M, Nat.mod_lt _ hM0⟩ with hidx
  have hinj' : ∀ a b, a < M → b < M → (idx a = idx b ↔ a = b) := by
    intro a b ha hb
    constructor
    · intro hab
      have := congrArg Fin.val (e.injective hab)
      simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
    · rintro rfl; rfl
  set E : ℕ → ℕ → R := fun a b => z (idx a) * y (idx b) with hE
  refine ⟨E, fun i j k l _ hj hk _ => ?_, fun k => ⟨E k (k + 1), rfl⟩, fun h0 => hf0 ?_⟩
  · simp only [hE]
    rw [show z (idx i) * y (idx j) * (z (idx k) * y (idx l)) =
      z (idx i) * (y (idx j) * z (idx k)) * y (idx l) by noncomm_ring, hyz]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, hfy]
    · rw [ite_eq_right (fun h => hjk ((hinj' k j (by omega) (by omega)).mp h).symm), ite_eq_right hjk,
        mul_zero, zero_mul]
  · have : y (idx 0) * E 0 N * z (idx N) = f := by
      simp only [hE]
      rw [show y (idx 0) * (z (idx 0) * y (idx N)) * z (idx N) =
        (y (idx 0) * z (idx 0)) * (y (idx N) * z (idx N)) by noncomm_ring, hyz, hyz,
        ite_eq_left rfl, ite_eq_left rfl, hf.eq]
    rw [← this, h0, mul_zero, zero_mul]

/-- **Abelian idempotents exist** under every nonzero idempotent of a regular left
self-injective PI ring. -/
theorem exists_abelianIdem_le (hpi : P_51 R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) {d : R} (hd : IsIdempotentElem d) (hd0 : d ≠ 0) :
    ∃ f : R, IsIdempotentElem f ∧ f ≠ 0 ∧ f * d = f ∧ IsAbelianIdem f := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ f : R, IsIdempotentElem f → f * d = f → IsAbelianIdem f → f = 0 :=
    fun f hf hfd hab => by_contra fun h => hcon f hf h hfd hab
  refine not_P_51_of_copies hinj (fun N => ?_) hpi
  obtain ⟨f, hf, hf0, -, -, ι, hι, hcard, φ, hφ⟩ := exists_copies hreg (isCSRing_of_injective hinj)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hd hd0 hno N
  exact ⟨f, hf, hf0, ι, hι, hcard ▸ Nat.lt_two_pow_self, (Ideal.span {d} : Ideal R).subtype ∘ₗ φ,
    Subtype.val_injective.comp hφ⟩

/-! ### The factor ring at a central idempotent -/

section CentralCorner

variable {v : R} (hv : IsIdempotentElem v) (hvc : v ∈ Set.center R)
include hv hvc

theorem mul_mem_corner (x : R) : v * x ∈ Subsemigroup.corner v :=
  (Subsemigroup.mem_corner_iff hv).mpr ⟨by rw [← mul_assoc, hv.eq], by
    rw [mul_assoc, Semigroup.mem_center_iff.mp hvc x, ← mul_assoc, hv.eq]⟩

/-- The projection `R → R v`, `x ↦ v x`, onto the factor ring at a central idempotent. -/
def cproj : R →+* hv.Corner where
  toFun x := ⟨v * x, mul_mem_corner hv hvc x⟩
  map_one' := Subtype.ext (mul_one v)
  map_mul' x y := Subtype.ext (show v * (x * y) = v * x * (v * y) by
    calc v * (x * y) = v * v * x * y := by rw [hv.eq, mul_assoc]
      _ = v * (v * x) * y := by rw [mul_assoc v v x]
      _ = v * (x * v) * y := by rw [Semigroup.mem_center_iff.mp hvc x]
      _ = v * x * (v * y) := by noncomm_ring)
  map_zero' := Subtype.ext (mul_zero v)
  map_add' x y := Subtype.ext (mul_add v x y)

theorem cproj_val (x : R) : (cproj hv hvc x).val = v * x := rfl

theorem cproj_corner (q : hv.Corner) : cproj hv hvc q.val = q :=
  Subtype.ext (Corner.mul_val hv q)

/-- **The factor ring `R v` at a central idempotent of a left self-injective ring is left
self-injective** (Baer's criterion, lifting along `cproj`). -/
theorem injective_corner (hinj : Module.Injective R R) :
    Module.Injective hv.Corner hv.Corner := by
  refine Module.Baer.injective fun I g => ?_
  let I' : Ideal R := Ideal.comap (cproj hv hvc) I
  have hcomm := Semigroup.mem_center_iff.mp hvc
  let g' : I' →ₗ[R] R :=
    { toFun := fun x => (g ⟨cproj hv hvc x.val, x.property⟩).val
      map_add' := fun x y => by
        have : (⟨cproj hv hvc (x + y).val, (x + y).property⟩ : I) =
            ⟨cproj hv hvc x.val, x.property⟩ + ⟨cproj hv hvc y.val, y.property⟩ :=
          Subtype.ext (map_add (cproj hv hvc) x.val y.val)
        rw [this, map_add]
        rfl
      map_smul' := fun r x => by
        have : (⟨cproj hv hvc (r • x).val, (r • x).property⟩ : I) =
            cproj hv hvc r • (⟨cproj hv hvc x.val, x.property⟩ : I) :=
          Subtype.ext (map_mul (cproj hv hvc) r x.val)
        rw [this, map_smul]
        change v * r * _ = r * _
        rw [← hcomm r, mul_assoc, Corner.mul_val hv] }
  obtain ⟨G, hG⟩ := Module.Baer.of_injective hinj I' g'
  refine ⟨LinearMap.toSpanSingleton hv.Corner hv.Corner (cproj hv hvc (G 1)), fun q hq => ?_⟩
  have hq' : q.val ∈ I' := by
    change cproj hv hvc q.val ∈ I
    rw [cproj_corner]
    exact hq
  have h1 := hG q.val hq'
  have h2 : G q.val = q.val * G 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  apply Subtype.ext
  change q.val * (v * G 1) = (g ⟨q, hq⟩).val
  rw [← mul_assoc, Corner.val_mul hv, ← h2, h1]
  change (g ⟨cproj hv hvc q.val, _⟩).val = _
  congr 2
  exact Subtype.ext (cproj_corner hv hvc q)

theorem abelian_aux {f a b : R} (hf : IsIdempotentElem f) (hab : IsAbelianIdem f)
    (hva : v * a = a) (hav : a * v = a) (hfa : v * f * a = a) (haf : a * (v * f) = a)
    (ha : a * a = a) : a * (v * f * b * (v * f)) = v * f * b * (v * f) * a := by
  have hcomm := Semigroup.mem_center_iff.mp hvc
  have hf1 : f * a = a :=
    calc f * a = f * (v * f * a) := by rw [hfa]
      _ = f * v * f * a := by noncomm_ring
      _ = v * f * f * a := by rw [hcomm f]
      _ = v * (f * f) * a := by noncomm_ring
      _ = a := by rw [hf.eq, hfa]
  have hf2 : a * f = a :=
    calc a * f = a * (v * f) * f := by rw [haf]
      _ = a * (v * (f * f)) := by noncomm_ring
      _ = a := by rw [hf.eq, haf]
  have key := hab a ha hf1 hf2 b
  have hX : v * f * b * (v * f) = v * (f * b * f) :=
    calc v * f * b * (v * f) = v * f * (b * v) * f := by noncomm_ring
      _ = v * f * (v * b) * f := by rw [hcomm b]
      _ = v * (f * v) * b * f := by noncomm_ring
      _ = v * (v * f) * b * f := by rw [hcomm f]
      _ = v * v * (f * b * f) := by noncomm_ring
      _ = v * (f * b * f) := by rw [hv.eq]
  rw [hX]
  calc a * (v * (f * b * f)) = a * v * (f * b * f) := by noncomm_ring
    _ = a * (f * b * f) := by rw [hav]
    _ = v * a * (f * b * f) := by rw [hva]
    _ = v * (a * (f * b * f)) := by noncomm_ring
    _ = v * (f * b * f * a) := by rw [key]
    _ = v * (f * b * f) * a := by noncomm_ring

/-- The image of an abelian idempotent in the factor ring is abelian. -/
theorem isAbelianIdem_cproj {f : R} (hf : IsIdempotentElem f) (hab : IsAbelianIdem f) :
    IsAbelianIdem (cproj hv hvc f) := by
  intro g hg hfg hgf s
  exact Subtype.ext (abelian_aux hv hvc hf hab (Corner.mul_val hv g) (Corner.val_mul hv g)
    (congrArg Subtype.val hfg) (congrArg Subtype.val hgf) (congrArg Subtype.val hg.eq))

/-- If `v ∈ R f R` then the image of `f` is full in the factor ring `R v`. -/
theorem span_cproj_eq_top {f : R} (hvf : v ∈ TwoSidedIdeal.span {f}) :
    TwoSidedIdeal.span {cproj hv hvc f} = ⊤ := by
  set J := TwoSidedIdeal.span {cproj hv hvc f}
  have hle : TwoSidedIdeal.span {f} ≤ TwoSidedIdeal.comap (cproj hv hvc) J :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((TwoSidedIdeal.mem_comap (cproj hv hvc)).mpr (TwoSidedIdeal.subset_span rfl)))
  have h1 : cproj hv hvc v ∈ J := (TwoSidedIdeal.mem_comap (cproj hv hvc)).mp (hle hvf)
  have hv1 : cproj hv hvc v = 1 := Subtype.ext hv.eq
  rw [hv1] at h1
  exact (TwoSidedIdeal.one_mem_iff J).mp h1

end CentralCorner

/-! ### Gluing left self-injectivity over a dense family of central idempotents -/

/-- **Local-to-global for self-injectivity.**  Let `wᵢ` be orthogonal-gluable central idempotents
of `S` with `r wᵢ = 0 ∀ i ⟹ r = 0`.  If every factor ring `S wᵢ` is left self-injective, so is
`S` (Baer's criterion: solve in each factor, glue the solutions). -/
theorem injective_of_central_family {S : Type u} [Ring S] {ι : Type*} {w : ι → S}
    (hw : ∀ i, IsIdempotentElem (w i)) (hwc : ∀ i, w i ∈ Set.center S)
    (hfaith : ∀ r : S, (∀ i, r * w i = 0) → r = 0)
    (hglue : ∀ c : ι → S, (∀ i, w i * c i = c i) → ∃ m : S, ∀ i, w i * m = c i)
    (hloc : ∀ i, Module.Injective (hw i).Corner (hw i).Corner) : Module.Injective S S := by
  refine Module.Baer.injective fun I g => ?_
  have hp : ∀ i, ∃ p : S, w i * p = p ∧
      ∀ (x : S) (hx : x ∈ I), w i * (g ⟨x, hx⟩ : S) = w i * x * p := by
    intro i
    have hcomm := Semigroup.mem_center_iff.mp (hwc i)
    let π := cproj (hw i) (hwc i)
    let IC : Ideal (hw i).Corner :=
      { carrier := {q | q.val ∈ I}
        add_mem' := fun ha hb => I.add_mem ha hb
        zero_mem' := I.zero_mem
        smul_mem' := fun c q hq => I.mul_mem_left c.val hq }
    let gC : IC →ₗ[(hw i).Corner] (hw i).Corner :=
      { toFun := fun q => π (g ⟨q.val.val, q.property⟩)
        map_add' := fun q q' => by
          rw [← map_add]
          congr 1
          rw [← map_add]
          rfl
        map_smul' := fun c q => by
          change π (g ⟨c.val * q.val.val, _⟩) = c * π (g ⟨q.val.val, q.property⟩)
          have : (⟨c.val * q.val.val, I.mul_mem_left c.val q.property⟩ : I) = c.val • ⟨q.val.val, q.property⟩ := rfl
          rw [this, map_smul, smul_eq_mul, map_mul, cproj_corner] }
    obtain ⟨G, hG⟩ := Module.Baer.of_injective (hloc i) IC gC
    refine ⟨(G 1).val, Corner.mul_val (hw i) _, fun x hx => ?_⟩
    have hwx : (π x).val ∈ I := I.mul_mem_left _ hx
    have h1 := hG (π x) hwx
    have h2 : G (π x) = π x * G 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have h3 := congrArg Subtype.val (h2.symm.trans h1)
    change w i * x * (G 1).val = w i * (g ⟨w i * x, hwx⟩ : S) at h3
    rw [h3]
    have : (⟨w i * x, hwx⟩ : I) = w i • ⟨x, hx⟩ := rfl
    rw [this, map_smul, smul_eq_mul, ← mul_assoc, (hw i).eq]
  choose p hpw hp using hp
  obtain ⟨m, hm⟩ := hglue p hpw
  refine ⟨LinearMap.toSpanSingleton S S m, fun x hx => ?_⟩
  change x * m = g ⟨x, hx⟩
  symm
  refine sub_eq_zero.mp (hfaith _ fun i => ?_)
  have hcomm := Semigroup.mem_center_iff.mp (hwc i)
  rw [sub_mul, hcomm (g ⟨x, hx⟩), hp i x hx, mul_assoc x m, hcomm m, hm i, ← hcomm x,
    mul_assoc, hpw i, sub_self]

/-! ### Assembly -/

/-- A nonzero central idempotent `v` lying in `R f R` for an abelian idempotent `f`. -/
def IsGood (v : R) : Prop :=
  IsIdempotentElem v ∧ v ∈ Set.center R ∧ v ≠ 0 ∧
    ∃ f : R, IsIdempotentElem f ∧ IsAbelianIdem f ∧ v ∈ TwoSidedIdeal.span {f}

/-- **Good central idempotents are dense** (Rowen's theorem + regular centre). -/
theorem exists_isGood_le (hpi : P_51 R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) {h : R} (hh : IsIdempotentElem h) (hhc : h ∈ Set.center R)
    (hh0 : h ≠ 0) : ∃ v : R, IsGood v ∧ v * h = v := by
  obtain ⟨f, hf, hf0, hfh, hab⟩ := exists_abelianIdem_le hpi hreg hinj hh hh0
  have hfT : f ∈ TwoSidedIdeal.span ({f} : Set R) := TwoSidedIdeal.subset_span rfl
  have hT : TwoSidedIdeal.span ({f} : Set R) ≠ ⊥ := fun h0 => hf0 (by
    rw [h0] at hfT; exact hfT)
  obtain ⟨z, hzT, hz0, hzc⟩ := PIRowen.exists_mem_center (isSemiprime_of_isVonNeumannRegular hreg)
    hpi hT
  obtain ⟨w, hw⟩ := isVonNeumannRegular_center hreg ⟨z, hzc⟩
  have hw' : z = z * w.val * z := congrArg Subtype.val hw
  have hvC : z * w.val ∈ Subring.center R := (Subring.center R).mul_mem hzc w.property
  have hcommh := Semigroup.mem_center_iff.mp hhc
  -- `R f R ⊆ R h`
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {x | x * h = x}
    (zero_mul h)
    (fun {x y} (hx : x * h = x) (hy : y * h = y) => show (x + y) * h = x + y by
      rw [add_mul, hx, hy])
    (fun {x} (hx : x * h = x) => show -x * h = -x by rw [neg_mul, hx])
    (fun {s x} (hx : x * h = x) => show s * x * h = s * x by rw [mul_assoc, hx])
    (fun {x s} (hx : x * h = x) => show x * s * h = x * s by
      rw [mul_assoc, hcommh s, ← mul_assoc, hx])
  have hK : ∀ x, x ∈ K ↔ x * h = x := fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have hTK : TwoSidedIdeal.span ({f} : Set R) ≤ K :=
    TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr ((hK f).mpr hfh))
  have hvT : z * w.val ∈ TwoSidedIdeal.span ({f} : Set R) :=
    TwoSidedIdeal.mul_mem_right _ _ _ hzT
  refine ⟨z * w.val, ⟨?_, Semigroup.mem_center_iff.mpr (Subring.mem_center_iff.mp hvC), ?_,
    f, hf, hab, hvT⟩, (hK _).mp (hTK hvT)⟩
  · change z * w.val * (z * w.val) = z * w.val
    rw [← mul_assoc, ← hw']
  · intro h0
    apply hz0
    rw [hw', h0, zero_mul]

/-- **A regular left self-injective PI ring is right self-injective.** -/
theorem P_80_right_of_regular (hpi : P_51 R) (hreg : IsVonNeumannRegular R)
    (hinj : Module.Injective R R) : P_80.right R := by
  classical
  have hns := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hcs := isCSRing_of_injective hinj
  have hsemi := isSemiprime_of_isVonNeumannRegular hreg
  obtain ⟨F, hF1, hF2, hl⟩ := exists_orthogonal_central_family hsemi hns hcs (Q := IsGood)
    (fun v hv => ⟨hv.2.1, hv.2.2.1⟩) fun h hh hhc hh0 => exists_isGood_le hpi hreg hinj hh hhc hh0
  have hFc : ∀ v ∈ F, ∀ g : R, g * v = v * g := fun v hv =>
    Semigroup.mem_center_iff.mp (hF1 v hv).2.1
  -- glue over `Rᵐᵒᵖ`
  have hw : ∀ v : F, IsIdempotentElem (op v.val) := fun v => by
    change op v.val * op v.val = op v.val
    rw [← op_mul, (hF1 v.val v.property).1.eq]
  have hwc : ∀ v : F, op v.val ∈ Set.center Rᵐᵒᵖ := fun v =>
    Semigroup.mem_center_iff.mpr fun g => unop_injective (by
      simp only [unop_mul, unop_op]
      exact (hFc v.val v.property g.unop).symm)
  change Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ
  refine injective_of_central_family (w := fun v : F => op v.val) hw hwc ?_ ?_ ?_
  · intro r hr
    have : r.unop = 0 := hl r.unop fun u hu => by
      have h1 := congrArg unop (hr ⟨u, hu⟩)
      simp only [unop_mul, unop_op, unop_zero] at h1
      rw [hFc u hu, h1]
    simpa using congrArg op this
  · intro c hc
    have hc' : ∀ v : F, v.val * (c v).unop = (c v).unop := fun v => by
      have h1 := congrArg unop (hc v)
      simp only [unop_mul, unop_op] at h1
      rw [← hFc v.val v.property, h1]
    obtain ⟨m, hm⟩ := exists_mul_eq_of_orthogonal' (ι := F) (Module.Baer.of_injective hinj)
      (h := fun v => v.val) (c := fun v => (c v).unop)
      (fun v v' hne => hF2 v.val v.property v'.val v'.property (fun h => hne (Subtype.ext h))) hc'
    refine ⟨op m, fun v => unop_injective ?_⟩
    simp only [unop_mul, unop_op]
    rw [hFc v.val v.property, hm v]
  · intro v
    obtain ⟨hv, hvc, -, f, hf, hab, hvf⟩ := hF1 v.val v.property
    have hC : P_80.right hv.Corner :=
      (P_80_right_and_P_79_right_of_full_abelianIdem (Corner.isVonNeumannRegular hv hreg)
        (injective_corner hv hvc hinj) (hf.map (cproj hv hvc)) (isAbelianIdem_cproj hv hvc hf hab)
        (span_cproj_eq_top hv hvc hvf)).1
    exact P_80.well_defined (opCornerEquiv' hv (hw v)) hC

end PIRegularSI

end DartLean
