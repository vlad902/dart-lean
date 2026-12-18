module

public import DartLean.Slop.FPF.FPFOreHelpers
public import DartLean.Slop.Injectivity.FaithMixed
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.Localization.TwoSidedOrders

@[expose] public section

universe u

namespace DartLean

/-! # Left FPF rings of finite left uniform dimension: the classical right quotient ring is QF,
and the regular elements are left Ore

Source: T. G. Faticoni,
*Localization in finite dimensional FPF rings*, Pacific J. Math. 134 (1988) 79–99, Cor. 4.7
((d) ⟹ (a)) with Thm. 4.3 and the proof of Thm. 4.6 ((a) ⟹ (c)), read in the mirror (this repo
is left-handed: FPF is `P_79.left`).

Throughout `R` is left FPF (`P_79.left`) of finite left uniform dimension (`P_85.left`) with the
ACC on right annihilators (`P_89.right`), `E` is an injective hull of `_R R`, and `R⁰` is the
monoid of regular elements.  `FPFOre.P_94_right_of_P_79_left` already shows that `R⁰` is a
right Ore set and that `l(a) = 0` makes `a` regular.  The new results:

1. `eq_zero_of_smul_eq_zero`, `eq_zero_of_forall_smul` — `E` is `R⁰`-torsion-free, and more
   generally a `w ∈ E` killed by `(R s : a) = {x | x a ∈ R s}` (`s ∈ R⁰`) is zero (Faticoni
   2.11(b): such left ideals are dense; proof by Theorem 2.6 = `FPFDeltaStar.exists_ker_le`).
2. `IsRightQuot ι` — `ι : R → Q` is a classical right ring of quotients.  For such `Q`, with `Q`
   a left `R`-module through `ι`:
   * `exists_linearEquiv` — **`Q ≅ E` as left `R`-modules** (Faticoni 4.3: `E = Q_c^r(R)`).
     The extension `Φ : Q → E` of `R ⊆ E` is injective because `R s` is essential, unique
     because `Q / R` is "dense-torsion" (step 1), and surjective by Theorem 2.6: for `y ∈ E`
     embed `R + R y` in `R` by `θ`, extend to an injective `θ̂ : E → E`; then `θ̂ ∘ Φ = Φ ∘ (· a)`
     with `a = θ(1)`, so `y = Φ(θ(y) a⁻¹)`.
   * `injective_self` — `Q` is **left self-injective** (an `R`-linear map between left
     `Q`-modules is `Q`-linear, since every `q` is `ι a * ι(s)⁻¹`).
   * `isNoetherianRing_op` — `Q` is **right Noetherian**: f.g. right ideals `K` of `Q` are right
     annihilators (left self-injectivity), and `K ↦ l_Q(K) ∩ R` is a strictly antitone map into
     the left annihilators of `R`, which satisfy the DCC by `P_89.right`.
   * hence (Faith's mixed-handed theorem, `kasch_of_injective_of_isNoetherianRing_op`) `Q` is QF,
     in particular **left Kasch**, and `exists_sum_eq_one`: a left ideal `L` of `R` with
     `r_Q(L) = 0` has `Q L = Q`.
3. `mixedFor` — then every projection of `L` is mixed (Faticoni 4.6 (a) ⟹ (c)), so
   `FPFDeltaStar.exists_injective_of_mixedFor` (Faticoni Cor. 2.10) embeds `R` in `L`.
4. **`P_94_left_of_P_79_left`** — with `L = (R s : r)`, the image of `1` is a regular `t` with
   `t r ∈ R s`: **left FPF ∧ finite left uniform dimension ∧ ACC on right annihilators ⟹ left
   Ore.**  Faticoni's printed hypothesis "right Goldie" (here: left Goldie, `P_86.left`) is used
   only through its finite-dimension half; the ACC on left annihilators is never used.
5. `QuotRing R` is the model of `Q` as an Ore localization of `Rᵐᵒᵖ`, with `ιQ : R → QuotRing R`. It is
   a two-sided order (`isOrder_ιQ`), left self-injective, semiprimary and Artinian on both sides.
-/

namespace FPFQuotRing

open MulOpposite FPFDeltaStar TwoSidedOrder

variable {R : Type u} [Ring R]

/-- Over a left FPF ring of finite left uniform dimension with the ACC on right annihilators, an
element with zero left annihilator is regular. -/
theorem mem_nonZeroDivisors (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R)
    {a : R} (ha : ∀ x : R, x * a = 0 → x = 0) : a ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff.mpr
    ⟨fun _ hy => FPFOre.mul_eq_zero_of_acc h89 (FPFOre.exists_mul_eq_mul h79 h85) ha hy, ha⟩

/-! ### Step 1: torsion in the injective hull -/

section Hull

variable {E : Type u} [AddCommGroup E] [Module R E] {ιE : R →ₗ[R] E}

/-- `E(_R R)` has no `s`-torsion for `s` with zero right annihilator (Theorem 2.6 applied to
`R z`). -/
theorem eq_zero_of_smul_eq_zero (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (hE : IsInjectiveHull ιE) {s : R} (hs : ∀ y : R, s * y = 0 → y = 0) {z : E}
    (hz : s • z = 0) : z = 0 := by
  have hEfin : HasFiniteUniformDimension R E :=
    hasFiniteUniformDimension_of_isEssential (M := R) h85 hE.injective_map hE.essential_range
  set X := Submodule.span R {z}
  have : Module.Finite R X := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton z)
  have hn : ¬ HasIndepChain ((udim R E).toNat + 1) (LinearMap.range X.subtype) := fun hc => by
    have := (hasIndepChain_le_udim (hc.mono le_top)).trans (udim_eq_toNat hEfin).le
    norm_cast at this
    omega
  obtain ⟨γ, hγ⟩ := exists_ker_le h79 (hasUniformFaithfulData_of_P_85 h85) hE.injective_module
    hE.injective_map hE.essential_range X.subtype hn
  have hzX : z ∈ X := Submodule.mem_span_singleton_self z
  have h1 : s * γ ⟨z, hzX⟩ = 0 := by
    rw [← smul_eq_mul, ← map_smul]
    have : s • (⟨z, hzX⟩ : X) = 0 := Subtype.ext hz
    rw [this, map_zero]
  exact hγ _ (hs _ h1)

/-- **Faticoni 2.11(b), the case needed here.**  For `s` with zero right annihilator and any `a`,
an element `w ∈ E` killed by the left ideal `(R s : a) = {x | x a ∈ R s}` is zero.  (Extend
`x s + y a ↦ y w` from `R s + R a` to `R`; the image `z` of `1` has `s z = 0` and `a z = w`.) -/
theorem eq_zero_of_forall_smul (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (hE : IsInjectiveHull ιE) {s : R} (hs : ∀ y : R, s * y = 0 → y = 0) (a : R) {w : E}
    (hw : ∀ x y : R, x * a = y * s → x • w = 0) : w = 0 := by
  let φ : R × R →ₗ[R] R := LinearMap.mulRight R s ∘ₗ LinearMap.fst R R R +
    LinearMap.mulRight R a ∘ₗ LinearMap.snd R R R
  have hφ : ∀ p : R × R, φ p = p.1 * s + p.2 * a := fun p => rfl
  let g₀ : R × R →ₗ[R] E := LinearMap.toSpanSingleton R E w ∘ₗ LinearMap.snd R R R
  have hg₀ : ∀ p : R × R, g₀ p = p.2 • w := fun p => rfl
  have hle : LinearMap.ker φ ≤ LinearMap.ker g₀ := by
    intro p hp
    rw [LinearMap.mem_ker, hφ] at hp
    rw [LinearMap.mem_ker, hg₀]
    exact hw p.2 (-p.1) (by rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]; exact hp)
  let f := (LinearMap.ker φ).liftQ φ le_rfl
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨H, hH⟩ := hE.injective_module.out f hf ((LinearMap.ker φ).liftQ g₀ hle)
  have hHr : ∀ r : R, H r = r • H 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  have h1 : H s = 0 := by
    have := hH (Submodule.Quotient.mk (1, 0))
    rw [Submodule.liftQ_apply, Submodule.liftQ_apply, hφ, hg₀] at this
    simpa using this
  have h2 : H a = w := by
    have := hH (Submodule.Quotient.mk (0, 1))
    rw [Submodule.liftQ_apply, Submodule.liftQ_apply, hφ, hg₀] at this
    simpa using this
  have hz : H 1 = 0 := eq_zero_of_smul_eq_zero h79 h85 hE hs (by rw [← hHr]; exact h1)
  rw [← h2, hHr, hz, smul_zero]

end Hull

/-! ### Step 2: classical right rings of quotients -/

/-- `ι : R → Q` exhibits `Q` as a **classical right ring of quotients** of `R`: `ι` is injective,
regular elements become units, and every `q` is a right fraction (`q ι(s) = ι(a)`). -/
structure IsRightQuot {Q : Type u} [Ring Q] (ι : R →+* Q) : Prop where
  inj : Function.Injective ι
  isUnit : ∀ s ∈ nonZeroDivisors R, IsUnit (ι s)
  frac : ∀ q : Q, ∃ a : R, ∃ s ∈ nonZeroDivisors R, q * ι s = ι a

variable {Q : Type u} [Ring Q] {ι : R →+* Q}

/-- Every `q` is `ι a * v` with `v` the inverse of some `ι s`, `s` regular. -/
theorem IsRightQuot.exists_eq (hQ : IsRightQuot ι) (q : Q) :
    ∃ a s : R, s ∈ nonZeroDivisors R ∧ ∃ v : Q, ι s * v = 1 ∧ v * ι s = 1 ∧ q = ι a * v := by
  obtain ⟨a, s, hs, h⟩ := hQ.frac q
  obtain ⟨w, hw⟩ := hQ.isUnit s hs
  refine ⟨a, s, hs, ↑w⁻¹, ?_, ?_, ?_⟩
  · rw [← hw]; exact w.mul_inv
  · rw [← hw]; exact w.inv_mul
  · rw [← h, ← hw, mul_assoc, w.mul_inv, mul_one]

section Quot

variable [Module R Q] {E : Type u} [AddCommGroup E] [Module R E] {ιE : R →ₗ[R] E}

/-- The extension `Φ : Q → E` of `R ⊆ E`. -/
theorem exists_Φ (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q)
    (hE : IsInjectiveHull ιE) : ∃ Φ : Q →ₗ[R] E, ∀ r, Φ (ι r) = ιE r := by
  let j : R →ₗ[R] Q := LinearMap.toSpanSingleton R Q 1
  have hj : ∀ r, j r = ι r := fun r => by
    rw [LinearMap.toSpanSingleton_apply, hsmul, mul_one]
  obtain ⟨Φ, hΦ⟩ := hE.injective_module.out j
    (fun a b hab => hQ.inj (by rwa [hj, hj] at hab)) ιE
  exact ⟨Φ, fun r => by rw [← hj]; exact hΦ r⟩

/-- **Uniqueness**: two `R`-linear maps `Q → E` that agree on `R` are equal (`Q / R` is killed
by the left ideals of `eq_zero_of_forall_smul`). -/
theorem linearMap_ext (h79 : P_79.{u}.left R) (h85 : P_85.left R) (hQ : IsRightQuot ι)
    (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q) (hE : IsInjectiveHull ιE)
    {f₁ f₂ : Q →ₗ[R] E} (h : ∀ r, f₁ (ι r) = f₂ (ι r)) : f₁ = f₂ := by
  ext q
  obtain ⟨a, s, hs, v, hsv, -, rfl⟩ := hQ.exists_eq q
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_smul h79 h85 hE (fun y hy => (mem_nonZeroDivisors_iff.mp hs).1 y hy) a
    fun x y hxy => ?_
  have : x • (ι a * v) = ι y := by
    rw [hsmul, ← mul_assoc, ← map_mul, hxy, map_mul, mul_assoc, hsv, mul_one]
  rw [smul_sub, ← map_smul, ← map_smul, this, h, sub_self]

/-- `Φ` is injective: `R s` is an essential left ideal for regular `s`. -/
theorem Φ_injective (h85 : P_85.left R) (hQ : IsRightQuot ι)
    (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q) (hE : IsInjectiveHull ιE) {Φ : Q →ₗ[R] E}
    (hΦ : ∀ r, Φ (ι r) = ιE r) : Function.Injective Φ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨a, s, hs, v, hsv, -, rfl⟩ := hQ.exists_eq q
  let g : R →ₗ[R] E := Φ ∘ₗ LinearMap.toSpanSingleton R Q v
  have hg : ∀ x, g x = Φ (ι x * v) := fun x => by
    simp only [g, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hsmul]
  have hker : LinearMap.ker g = ⊥ := by
    by_contra hne
    have hess := Goldie.isEssential_range_mulRight h85
      (fun y hy => (mem_nonZeroDivisors_iff.mp hs).2 y hy)
    obtain ⟨z, ⟨⟨y, rfl⟩, hz⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hne)
    apply hz0
    have hy : ιE y = 0 := by
      rw [← hΦ]
      have h0 : g (y * s) = 0 := hz
      rw [hg, map_mul ι, mul_assoc, hsv, mul_one] at h0
      exact h0
    rw [LinearMap.mulRight_apply, hE.injective_map (hy.trans (map_zero ιE).symm), zero_mul]
  have ha : a = 0 := by
    have : a ∈ LinearMap.ker g := by rw [LinearMap.mem_ker, hg]; exact hq
    rw [hker] at this
    exact this
  rw [ha, map_zero, zero_mul]

/-- `Φ` is surjective (Faticoni 2.6 + 2.12(a)): `y = Φ(ι b * ι(a)⁻¹)` where `θ : R + R y ↪ R`,
`a = θ(1)`, `b = θ(y)`. -/
theorem Φ_surjective_of_regular (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (hreg : ∀ a : R, (∀ x : R, x * a = 0 → x = 0) → a ∈ nonZeroDivisors R)
    (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q) (hE : IsInjectiveHull ιE)
    {Φ : Q →ₗ[R] E} (hΦ : ∀ r, Φ (ι r) = ιE r) : Function.Surjective Φ := by
  intro y
  have hι := hE.injective_map
  set M : Submodule R E := LinearMap.range ιE ⊔ Submodule.span R {y}
  have hιM : ∀ x : R, ιE x ∈ M := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hyM : y ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have : Module.Finite R M := by
    refine Module.Finite.iff_fg.mpr ?_
    refine Submodule.FG.sup ?_ (Submodule.fg_span_singleton y)
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R) (M := R)).map ιE
  let j : R →ₗ[R] M := LinearMap.codRestrict M ιE hιM
  have hj : Function.Injective j := fun x y hxy => hι (congrArg Subtype.val hxy)
  have hjess : IsEssential (LinearMap.range j) := by
    have hin : IsEssentialIn (LinearMap.range ιE) M := by
      have := (isEssentialIn_top_iff.mpr hE.essential_range).inf_of_le (le_top : M ≤ ⊤)
      rwa [inf_eq_right.mpr (le_sup_left : LinearMap.range ιE ≤ M)] at this
    have hc := hin.isEssential_comap_subtype
    convert hc using 1
    ext ⟨m, hm⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  obtain ⟨θ, hθ⟩ := FPFDeltaStar.faticoni h79 h85 hj hjess
  have hθr : ∀ x : R, θ (j x) = x * θ (j 1) := fun x => by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have ha : θ (j 1) ∈ nonZeroDivisors R := hreg _ fun x hx =>
    hj (hθ (by rw [hθr, hx, map_zero, map_zero]))
  -- the injective extension `T : E → E` of `M →θ R ⊆ E`
  obtain ⟨T, hT⟩ := hE.injective_module.out M.subtype M.injective_subtype (ιE ∘ₗ θ)
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have hMess : IsEssential M := hE.essential_range.mono le_sup_left
    obtain ⟨m, ⟨hmM, hmk⟩, hm0⟩ := (Submodule.ne_bot_iff _).mp (hMess _ hne)
    apply hm0
    have h1 : ιE (θ ⟨m, hmM⟩) = 0 := by rw [← LinearMap.comp_apply, ← hT ⟨m, hmM⟩]; exact hmk
    have h2 : (⟨m, hmM⟩ : M) = 0 := hθ ((hι (h1.trans (map_zero ιE).symm)).trans (map_zero θ).symm)
    exact congrArg Subtype.val h2
  -- `T ∘ Φ = Φ ∘ (· * ι a)`
  let ra : Q →ₗ[R] Q :=
    { toFun := fun q => q * ι (θ (j 1))
      map_add' := fun _ _ => add_mul _ _ _
      map_smul' := fun r q => by simp only [hsmul, RingHom.id_apply, mul_assoc] }
  have hcomm : T ∘ₗ Φ = Φ ∘ₗ ra := linearMap_ext h79 h85 hQ hsmul hE fun r => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ra]
    rw [← map_mul, hΦ, hΦ, ← hθr]
    exact hT (j r)
  obtain ⟨w, hw⟩ := hQ.isUnit _ ha
  refine ⟨ι (θ ⟨y, hyM⟩) * ↑w⁻¹, hTinj ?_⟩
  have e1 : T (Φ (ι (θ ⟨y, hyM⟩) * ↑w⁻¹)) = Φ (ι (θ ⟨y, hyM⟩)) := by
    have := LinearMap.congr_fun hcomm (ι (θ ⟨y, hyM⟩) * ↑w⁻¹)
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ra] at this
    rw [this, ← hw, mul_assoc, w.inv_mul, mul_one]
  rw [e1, hΦ]
  exact (hT ⟨y, hyM⟩).symm

/-- Surjectivity of the hull map with ACC on opposite annihilators. -/
theorem Φ_surjective (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R)
    (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q) (hE : IsInjectiveHull ιE)
    {Φ : Q →ₗ[R] E} (hΦ : ∀ r, Φ (ι r) = ιE r) : Function.Surjective Φ :=
  Φ_surjective_of_regular h79 h85 (fun _ => mem_nonZeroDivisors h79 h85 h89) hQ hsmul hE hΦ

/-- **`Q ≅ E(_R R)`** (Faticoni 4.3, mirrored). -/
theorem exists_linearEquiv (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R)
    (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q)
    (hE : IsInjectiveHull ιE) : ∃ Φ : Q ≃ₗ[R] E, ∀ r, Φ (ι r) = ιE r := by
  obtain ⟨Φ, hΦ⟩ := exists_Φ hQ hsmul hE
  exact ⟨LinearEquiv.ofBijective Φ ⟨Φ_injective h85 hQ hsmul hE hΦ,
    Φ_surjective h79 h85 h89 hQ hsmul hE hΦ⟩, hΦ⟩

/-- `Q` is an injective left `R`-module. -/
theorem injective_R (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R)
    (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q)
    (hE : IsInjectiveHull ιE) : Module.Injective R Q := by
  obtain ⟨Φ, -⟩ := exists_linearEquiv h79 h85 h89 hQ hsmul hE
  exact injective_of_linearEquiv Φ.symm hE.injective_module

/-- **`Q` is left self-injective**: an `R`-linear extension `G : Q → Q` of a `Q`-linear map on a
left ideal is automatically `Q`-linear. -/
theorem injective_self (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q)
    (hinj : Module.Injective R Q) : Module.Injective Q Q := by
  refine Module.Baer.injective (fun I g => ?_)
  let IR : Submodule R Q :=
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun r x hx => by rw [hsmul]; exact I.smul_mem (ι r) hx }
  let gR : IR →ₗ[R] Q :=
    { toFun := fun x => g ⟨x.val, x.property⟩
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun r x => by
        rw [RingHom.id_apply, hsmul, ← smul_eq_mul, ← map_smul]
        congr 1
        exact Subtype.ext (hsmul r x.val) }
  obtain ⟨G, hG⟩ := hinj.out IR.subtype IR.injective_subtype gR
  have hGι : ∀ (a : R) (x : Q), G (ι a * x) = ι a * G x := fun a x => by
    rw [← hsmul, map_smul, hsmul]
  have hGmul : ∀ q x : Q, G (q * x) = q * G x := by
    intro q x
    obtain ⟨a, s, -, v, hsv, hvs, rfl⟩ := hQ.exists_eq q
    have hv : G (v * x) = v * G x := by
      have h1 : ι s * G (v * x) = G x := by rw [← hGι, ← mul_assoc, hsv, one_mul]
      rw [← h1, ← mul_assoc, hvs, one_mul]
    rw [mul_assoc, hGι, hv, mul_assoc]
  exact ⟨{ toFun := G, map_add' := G.map_add, map_smul' := fun q x => hGmul q x },
    fun x hx => hG ⟨x, hx⟩⟩

/-- `Q` inherits the vanishing of step 1: if `ι r * z = 0` for every `r` with `ι r * x ∈ R`,
then `z = 0`. -/
theorem eq_zero_of_forall_mul (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q) (hE : IsInjectiveHull ιE)
    (x z : Q) (h : ∀ r : R, (∃ y, ι r * x = ι y) → ι r * z = 0) : z = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_Φ hQ hsmul hE
  obtain ⟨a, s, hs, v, hsv, -, rfl⟩ := hQ.exists_eq x
  apply Φ_injective h85 hQ hsmul hE hΦ
  rw [map_zero]
  refine eq_zero_of_forall_smul h79 h85 hE (fun y hy => (mem_nonZeroDivisors_iff.mp hs).1 y hy) a
    fun r y hry => ?_
  rw [← map_smul, hsmul, h r ⟨y, by rw [← mul_assoc, ← map_mul, hry, map_mul, mul_assoc, hsv,
    mul_one]⟩, map_zero]

end Quot

/-! ### Step 2 (cont.): `Q` is right Noetherian, hence QF -/

/-- Over a left self-injective `Q`, a finitely generated right ideal is the right annihilator of
its left annihilator (Nicholson–Yousif 1.1, `exists_sum_of_leftAnn_le`). -/
theorem mem_of_fg (inj : Module.Injective Q Q) {K : Submodule Qᵐᵒᵖ Qᵐᵒᵖ} (hK : K.FG) (k : Qᵐᵒᵖ)
    (hk : ∀ x : Q, (∀ k' ∈ K, x * unop k' = 0) → x * unop k = 0) : k ∈ K := by
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  obtain ⟨c, hc⟩ := exists_sum_of_leftAnn_le inj (a := fun i => unop (g i)) (b := unop k)
    fun x hx => hk x fun k' hk' => by
      rw [← hg] at hk'
      induction hk' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact hx i
      | zero => rw [unop_zero, mul_zero]
      | add y z _ _ hy hz => rw [unop_add, mul_add, hy, hz, add_zero]
      | smul d y _ hy => rw [smul_eq_mul, unop_mul, ← mul_assoc, hy, zero_mul]
  have : k = ∑ i, op (c i) • g i := by
    apply unop_injective
    rw [hc]
    simp
  rw [this, ← hg]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **`Q` is right Noetherian.**  `K ↦ c(K) = {x ∈ R | ι x * K = 0}` is strictly antitone on
f.g. right ideals and lands in the left annihilators of `R`, which satisfy the DCC. -/
theorem isNoetherianRing_op (h89 : P_89.right R) (hQ : IsRightQuot ι)
    (inj : Module.Injective Q Q)
    (hlam : ∀ x z : Q, (∀ r : R, (∃ y, ι r * x = ι y) → ι r * z = 0) → z = 0) :
    IsNoetherianRing Qᵐᵒᵖ := by
  let c : Submodule Qᵐᵒᵖ Qᵐᵒᵖ → Set R := fun K => {x | ∀ k ∈ K, ι x * unop k = 0}
  let B : Submodule Qᵐᵒᵖ Qᵐᵒᵖ → Set R := fun K => {b | op (ι b) ∈ K}
  have hcB : ∀ K x, x ∈ c K ↔ ∀ b ∈ B K, x * b = 0 := by
    intro K x
    constructor
    · intro hx b hb
      apply hQ.inj
      rw [map_mul, map_zero]
      exact hx _ hb
    · intro hx k hk
      obtain ⟨a, s, -, v, -, hvs, hk'⟩ := hQ.exists_eq (unop k)
      have haB : a ∈ B K := by
        change op (ι a) ∈ K
        have : op (ι a) = op (ι s) • k := by
          rw [smul_eq_mul, ← op_unop k, ← op_mul, hk', mul_assoc, hvs, mul_one]
        rw [this]
        exact K.smul_mem _ hk
      rw [hk', ← mul_assoc, ← map_mul, hx a haB, map_zero, zero_mul]
  have hanti : ∀ {K K' : Submodule Qᵐᵒᵖ Qᵐᵒᵖ}, K ≤ K' → c K' ⊆ c K :=
    fun hKK' _ hx k hk => hx k (hKK' hk)
  have hinj : ∀ K K' : Submodule Qᵐᵒᵖ Qᵐᵒᵖ, K.FG → c K' = c K → K' ≤ K := by
    intro K K' hK hc k' hk'
    refine mem_of_fg inj hK k' fun x hx => hlam x _ fun r ⟨y, hy⟩ => ?_
    have hyc : y ∈ c K := fun k hk => by rw [← hy, mul_assoc, hx k hk, mul_zero]
    rw [← hc] at hyc
    rw [← mul_assoc, hy]
    exact hyc k' hk'
  change IsNoetherian Qᵐᵒᵖ Qᵐᵒᵖ
  rw [isNoetherian_iff_fg_wellFounded]
  refine (RelEmbedding.wellFounded_iff_isEmpty
    (r := fun a b : {N : Submodule Qᵐᵒᵖ Qᵐᵒᵖ // N.FG} => b < a)).mpr ⟨fun f => ?_⟩
  have hf : ∀ n, (f n : Submodule Qᵐᵒᵖ Qᵐᵒᵖ) < f (n + 1) := fun n =>
    f.map_rel_iff.mpr (Nat.lt_succ_self n)
  let G : ℕ → Set Rᵐᵒᵖ := fun n =>
    {a | ∀ x ∈ (unop ⁻¹' c (f n) : Set Rᵐᵒᵖ), a * x = 0}
  obtain ⟨n, hn⟩ := h89 G (fun n => ⟨_, rfl⟩) fun n a ha x hx =>
    ha x (hanti (hf n).le hx)
  -- `G (n+1) ⊆ G n` forces `c (f n) ⊆ c (f (n+1))`
  have hsub : c (f n) ⊆ c (f (n + 1)) := by
    intro x hx
    refine (hcB _ x).mpr fun b hb => ?_
    have hbG : op b ∈ G (n + 1) := fun x' hx' => by
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero]
      exact (hcB _ _).mp hx' b hb
    have := hn hbG (op x) (by simpa using hx)
    simpa using congrArg unop this
  have heq : c (f (n + 1)) = c (f n) := le_antisymm (hanti (hf n).le) hsub
  exact absurd (hinj _ _ (f n).property heq) (not_le_of_gt (hf n))

/-- **`Q L = Q`** for a subset `L ⊆ R` with `r_Q(L) = 0`, since `Q` is left Kasch (Faith's
mixed-handed theorem: right Noetherian + left self-injective ⟹ QF). -/
theorem exists_sum_eq_one (hN : IsNoetherianRing Qᵐᵒᵖ) (inj : Module.Injective Q Q) (L : Set R)
    (hL : ∀ z : Q, (∀ ℓ ∈ L, ι ℓ * z = 0) → z = 0) :
    ∃ (n : ℕ) (q : Fin n → Q) (ℓ : Fin n → R), (∀ i, ℓ i ∈ L) ∧ ∑ i, q i * ι (ℓ i) = 1 := by
  let J : Ideal Q := Submodule.span Q (ι '' L)
  have h1 : (1 : Q) ∈ J := by
    by_contra h
    have hJ : J ≠ ⊤ := fun e => h (e ▸ Submodule.mem_top)
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨c, hc0, hc⟩ := kasch_of_injective_of_isNoetherianRing_op hN inj m hm
    exact hc0 (hL c fun ℓ hℓ => hc _ (hJm (Submodule.subset_span ⟨ℓ, hℓ, rfl⟩)))
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
  choose ℓ hℓ hℓe using fun i => (g i).property
  refine ⟨n, f, ℓ, hℓ, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hℓe, smul_eq_mul]

/-! ### Step 3: mixed projections -/

/-- Essential kernel of `r ↦ r • m` is membership in the singular submodule. -/
theorem isEssential_ker_iff {Y : Type*} [AddCommGroup Y] [Module R Y] (m : Y) :
    IsEssential (LinearMap.ker (LinearMap.toSpanSingleton R Y m)) ↔
      m ∈ singularSubmodule R Y := by
  rw [mem_singularSubmodule]
  have : LinearMap.ker (LinearMap.toSpanSingleton R Y m) = elemAnnihilator R m := by
    ext r; simp [mem_elemAnnihilator]
  rw [this]

/-- If `s` has zero left annihilator and `s • m` is singular, so is `m` (finite left uniform
dimension: `R s` is essential). -/
theorem mem_singular_of_smul (h85 : P_85.left R) {Y : Type*} [AddCommGroup Y] [Module R Y]
    {s : R} (hs : ∀ x : R, x * s = 0 → x = 0) {m : Y} (h : s • m ∈ singularSubmodule R Y) :
    m ∈ singularSubmodule R Y := by
  rw [mem_singularSubmodule, elemAnnihilator_smul] at h
  rw [mem_singularSubmodule]
  have hinj := Goldie.injective_mulRight hs
  have h1 := (isEssentialIn_top_iff.mpr h).map hinj
  rw [Submodule.map_top] at h1
  have h2 := h1.trans (isEssentialIn_top_iff.mpr (Goldie.isEssential_range_mulRight h85 hs))
  exact (isEssentialIn_top_iff.mp h2).mono (Submodule.map_comap_le _ _)

/-- **Faticoni 4.6 (a) ⟹ (c), mirrored**: if `1 = ∑ qᵢ ιℓᵢ` in `Q` with `ℓᵢ ∈ L`, then every
`ρ : E → Y` with `ρ(1)` not singular has some `ρ(ℓ)`, `ℓ ∈ L`, not singular.  (Writing
`qᵢ = aᵢ sᵢ⁻¹`, `ρ(1) = ∑ aᵢ ρ(Φ(sᵢ⁻¹ ℓᵢ))` and `sᵢ ρ(Φ(sᵢ⁻¹ ℓᵢ)) = ρ(ℓᵢ)`.) -/
theorem mixedFor [Module R Q] {E : Type u} [AddCommGroup E] [Module R E] {ιE : R →ₗ[R] E}
    (h85 : P_85.left R) (hQ : IsRightQuot ι) (hsmul : ∀ (r : R) (q : Q), r • q = ι r * q)
    {Φ : Q →ₗ[R] E} (hΦ : ∀ r, Φ (ι r) = ιE r) (L : Submodule R R) {n : ℕ} (q : Fin n → Q)
    (ℓ : Fin n → R) (hℓ : ∀ i, ℓ i ∈ L) (hsum : ∑ i, q i * ι (ℓ i) = 1) :
    FPFDeltaStar.MixedFor ιE L := by
  intro Y _ _ ρ h1
  by_contra hall
  push Not at hall
  apply h1
  rw [isEssential_ker_iff]
  choose a s hs v hsv hvs hq using fun i => hQ.exists_eq (q i)
  have hone : ιE 1 = ∑ i, a i • Φ (v i * ι (ℓ i)) := by
    rw [← hΦ, map_one, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, hsmul, hq i, mul_assoc]
  rw [hone, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hsi : s i • ρ (Φ (v i * ι (ℓ i))) = ρ (ιE (ℓ i)) := by
    rw [← map_smul, ← map_smul, hsmul, ← mul_assoc, hsv, one_mul, hΦ]
  refine mem_singular_of_smul h85 (fun x hx => (mem_nonZeroDivisors_iff.mp (hs i)).2 x hx) ?_
  rw [hsi, ← isEssential_ker_iff]
  exact hall _ (hℓ i)

/-! ### The OreLocalization model of `Q` -/

section Ore

variable [OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)]

/-- `R → (Rᵐᵒᵖ[(R⁰)ᵐᵒᵖ⁻¹])ᵐᵒᵖ`, the classical right quotient ring as an Ore localization of
the opposite ring. -/
noncomputable def ιQ : R →+* (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ where
  toFun r := op (OreLocalization.numeratorRingHom (op r))
  map_one' := by rw [op_one, map_one, op_one]
  map_mul' a b := by rw [op_mul, map_mul, op_mul]
  map_zero' := by rw [op_zero, map_zero, op_zero]
  map_add' a b := by rw [op_add, map_add, op_add]

theorem isRightQuot_ιQ : IsRightQuot (ιQ (R := R)) where
  inj a b h := by
    have h' := op_injective h
    exact op_injective (OreLocalization.numeratorHom_inj (S := nonZeroDivisors Rᵐᵒᵖ) inf_le_left h')
  isUnit s hs :=
    (OreLocalization.numerator_isUnit (⟨op s, op_mem_nonZeroDivisors hs⟩ :
      nonZeroDivisors Rᵐᵒᵖ)).op
  frac q := by
    induction q using MulOpposite.rec' with
    | h x =>
      induction x with
      | _ r s =>
        refine ⟨unop r, unop (s : Rᵐᵒᵖ), unop_mem_nonZeroDivisors s.property, ?_⟩
        change op (r /ₒ s) * op (OreLocalization.numeratorHom (op (unop (s : Rᵐᵒᵖ)))) =
          op (OreLocalization.numeratorHom (op (unop r)))
        rw [← op_mul, op_unop, op_unop, OreLocalization.numeratorHom_apply,
          OreLocalization.numeratorHom_apply, OreLocalization.mul_cancel]

end Ore

/-! ### Step 4: the left Ore condition -/

/-- **Left Ore condition** (Faticoni 1988, Cor. 4.7 (d) ⟹ (a),
mirrored, with "left Goldie" weakened to "finite left uniform dimension"): a left FPF ring of
finite left uniform dimension with the ACC on right annihilators is **left** Ore. -/
theorem P_94_left_of_P_79_left (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : P_94.left R := by
  obtain ⟨inst⟩ := FPFOre.P_94_right_of_P_79_left h79 h85 h89
  let _ := inst
  let Q := (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ
  let _ : Module R Q := Module.compHom Q (ιQ (R := R))
  have hsmul : ∀ (r : R) (q : Q), r • q = ιQ r * q := fun _ _ => rfl
  have hQ := isRightQuot_ιQ (R := R)
  obtain ⟨E, _, _, ιE, hE⟩ := exists_isInjectiveHull (R := R) R
  have hinjQ : Module.Injective Q Q :=
    injective_self hQ hsmul (injective_R h79 h85 h89 hQ hsmul hE)
  have hN : IsNoetherianRing Qᵐᵒᵖ :=
    isNoetherianRing_op h89 hQ hinjQ (eq_zero_of_forall_mul h79 h85 hQ hsmul hE)
  obtain ⟨Φ, hΦ⟩ := exists_Φ hQ hsmul hE
  have hore : ∀ (r : R) (s : nonZeroDivisors R),
      ∃ t ∈ nonZeroDivisors R, ∃ y : R, t * r = y * s := by
    intro r s
    let L : Submodule R R :=
      { carrier := {x | ∃ y, x * r = y * s}
        add_mem' := by
          rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
          exact ⟨y + y', by rw [add_mul, add_mul, hy, hy']⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c x ⟨y, hy⟩
          exact ⟨c * y, by rw [smul_eq_mul, mul_assoc, hy, mul_assoc]⟩ }
    have hL : ∀ z : Q, (∀ ℓ ∈ (L : Set R), ιQ ℓ * z = 0) → z = 0 := by
      intro z hz
      apply Φ_injective h85 hQ hsmul hE hΦ
      rw [map_zero]
      refine eq_zero_of_forall_smul h79 h85 hE
        (fun y hy => (mem_nonZeroDivisors_iff.mp s.property).1 y hy) r fun x y hxy => ?_
      rw [← map_smul, hsmul, hz x ⟨y, hxy⟩, map_zero]
    obtain ⟨n, q, ℓ, hℓ, hsum⟩ := exists_sum_eq_one hN hinjQ (L : Set R) hL
    have hmix := mixedFor h85 hQ hsmul hΦ L q ℓ hℓ hsum
    obtain ⟨γ, hγ⟩ := FPFDeltaStar.exists_injective_of_mixedFor h79 h85
      hE.injective_module hE.injective_map hE.essential_range hmix
    obtain ⟨y, hy⟩ := (γ 1).property
    refine ⟨γ 1, mem_nonZeroDivisors h79 h85 h89 fun x hx => hγ ?_, y, hy⟩
    have h1 : γ x = x • γ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [map_zero]
    apply Subtype.ext
    rw [h1, Submodule.coe_smul, smul_eq_mul, hx, Submodule.coe_zero]
  choose t ht y hy using hore
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs => ⟨1, by
      have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
      rw [OneMemClass.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)⟩
    oreNum := fun r s => y r s
    oreDenom := fun r s => ⟨t r s, ht r s⟩
    ore_eq := fun r s => hy r s }⟩

/-! ### `Q` is a two-sided QF order -/

section QuotRing

variable {R : Type u} [Ring R] [OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)]

/-- The classical right quotient ring `R R⁰⁻¹`, modelled as `(Rᵐᵒᵖ[(R⁰)ᵐᵒᵖ⁻¹])ᵐᵒᵖ`; the codomain
of `ιQ`. -/
abbrev QuotRing (R : Type u) [Ring R] [OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)] : Type u :=
  (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ

/-- **`ιQ` is a two-sided order**: right fractions are native; left fractions come from the left
Ore condition `P_94_left_of_P_79_left`. -/
theorem isOrder_ιQ (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R) :
    IsOrder (ιQ (R := R)) := by
  have hQ := isRightQuot_ιQ (R := R)
  obtain ⟨inst⟩ : P_94.left R := P_94_left_of_P_79_left h79 h85 h89
  refine ⟨hQ.inj, fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, s, hs, h⟩ := hQ.frac q
    exact ⟨a, s, hQ.isUnit s hs, h⟩
  · obtain ⟨a, s, hs, v, hsv, -, rfl⟩ := hQ.exists_eq q
    have hore := inst.ore_eq a ⟨s, hs⟩
    refine ⟨inst.oreNum a ⟨s, hs⟩, inst.oreDenom a ⟨s, hs⟩,
      hQ.isUnit _ (inst.oreDenom a ⟨s, hs⟩).property, ?_⟩
    rw [← mul_assoc, ← map_mul, hore, map_mul, mul_assoc, hsv, mul_one]

/-- `QuotRing R` is left self-injective (`injective_self`). -/
theorem injective_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R) (h89 : P_89.right R) :
    Module.Injective (QuotRing R) (QuotRing R) := by
  let _ : Module R (QuotRing R) := Module.compHom _ (ιQ (R := R))
  obtain ⟨E, _, _, ιE, hE⟩ := exists_isInjectiveHull (R := R) R
  exact injective_self isRightQuot_ιQ (fun _ _ => rfl)
    (injective_R h79 h85 h89 isRightQuot_ιQ (fun _ _ => rfl) hE)

/-- `QuotRing R` is right Noetherian (`isNoetherianRing_op`). -/
theorem isNoetherianRing_op_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsNoetherianRing (QuotRing R)ᵐᵒᵖ := by
  let _ : Module R (QuotRing R) := Module.compHom _ (ιQ (R := R))
  obtain ⟨E, _, _, ιE, hE⟩ := exists_isInjectiveHull (R := R) R
  exact isNoetherianRing_op h89 isRightQuot_ιQ (injective_quotRing h79 h85 h89)
    (eq_zero_of_forall_mul h79 h85 isRightQuot_ιQ (fun _ _ => rfl) hE)

/-- `QuotRing R` is semiprimary. -/
theorem isSemiprimaryRing_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsSemiprimaryRing (QuotRing R) :=
  isSemiprimaryRing_of_injective_of_isNoetherianRing_op (isNoetherianRing_op_quotRing h79 h85 h89)
    (injective_quotRing h79 h85 h89)

/-- `QuotRing R` is left Artinian. -/
theorem isArtinianRing_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsArtinianRing (QuotRing R) :=
  isArtinianRing_of_isNoetherianRing_op_of_injective (isNoetherianRing_op_quotRing h79 h85 h89)
    (injective_quotRing h79 h85 h89)

/-- `QuotRing R` is right Artinian (Hopkins–Levitzki for the semiprimary ring `Qᵐᵒᵖ`). -/
theorem isArtinianRing_op_quotRing (h79 : P_79.{u}.left R) (h85 : P_85.left R)
    (h89 : P_89.right R) : IsArtinianRing (QuotRing R)ᵐᵒᵖ := by
  have := isSemiprimaryRing_quotRing h79 h85 h89
  have : IsSemiprimaryRing (QuotRing R)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (R := QuotRing R)).mpr inferInstance
  have hN : IsNoetherianRing (QuotRing R)ᵐᵒᵖ := isNoetherianRing_op_quotRing h79 h85 h89
  exact (IsSemiprimaryRing.isNoetherian_iff_isArtinian (R := (QuotRing R)ᵐᵒᵖ)).mp hN

end QuotRing

end FPFQuotRing

end DartLean
