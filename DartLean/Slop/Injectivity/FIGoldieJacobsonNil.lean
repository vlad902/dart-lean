module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.PIRPrimaryOre.Basic
public import DartLean.Slop.ChainConditions.UniformDimPi
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Injectivity.PInjectiveArtinian
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.Radicals.PrimeRadicalOp

@[expose] public section

/-! # Left FI-injective rings with DCC on left annihilators: `r(B) · J = 0`

The hard step of `FIGoldieQF.isNilpotent_jacobson` (right FI-injective ∧ left Goldie ⟹ QF), stated for a ring `S` in the
mirrored, *left-module* form (it is applied to `S = Rᵐᵒᵖ`).  Hypotheses on `S`:

* `P_108.left S` (left FI-injective) and its consequence, left P-injectivity
  `l(a) ⊆ l(b) → b ∈ a S`;
* finite tests for left annihilators (`hfin`, DCC on left annihilators) and stabilization of the
  right annihilators `r(vᵐ)` (`hpow`) — both from ACC on right annihilators of `S`;
* finite left uniform dimension of `S`;
* a nilpotent two-sided ideal `B` with `S / B` semiprime (the prime radical in applications).

Write `L = r(B)`, `E = l(L)` and `D = S / E`.  Then (usually stated for
`R = Sᵐᵒᵖ`; no published source is known):

1. **Finite tests** (`exists_finset_test`): every `{a | a X ⊆ B}` is cut out by a finite
   `X₀ ⊆ X`, via the layers `l(Bʲ)` of the nilpotent ideal and DCC on left annihilators.
2. **FI vanishing** (`hom_quot_eq_zero`): for an injective hull `L ↪ Q`, every `S`-linear
   `ψ : S / B → Q` kills the classes of `E`; by finite tests and injectivity of `Q` every
   `β : S → Q` killing `{a | a X₀ ⊆ B}` vanishes (`hom_eq_zero_of_finite`).
3. **`D` is semiprime** (`mem_E_of_forall_mul_mem`, `semiprime_quot`).
4. **`D` is left Goldie**: finite left uniform dimension (`D` embeds in `Sⁿ` as a left
   `S`-module) and left nonsingular (finite tests in `D`); Goldie's theorem then makes the
   classical left quotient ring `T` of `D` semisimple.
5. **`L · J(S) = 0`** (`mul_jacobson_eq_zero`): `1 = Σ eᵢ` with `eᵢ T` minimal right ideals,
   a common left denominator `s` gives `xᵢ = s eᵢ ∈ D` with `Σ xᵢ = s`; each `xᵢ L` has all its
   nonzero elements with the same left annihilator (P-injectivity plus `hpow`), so
   `xᵢ L J = 0`, hence `s L J = 0` and `L J = 0`.
-/

universe u

open MulOpposite OreLocalization

namespace DartLean

namespace FIGoldieNil

section Generic

variable {S : Type u} [Ring S]

/-- **A left ideal with a power inside `B` lies in `B`**, when `S / B` is semiprime
(elementwise: `a S a ⊆ B → a ∈ B`).  The `B = ⊥` case is `Goldie.eq_bot_of_isNilpotent`. -/
theorem le_of_pow_le {B I : Ideal S} (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B)
    {n : ℕ} (h : I ^ n ≤ B) : I ≤ B := by
  have key : ∀ n : ℕ, I ^ (n + 1) ≤ B → I ≤ B := by
    intro n
    induction n with
    | zero => intro h1; rwa [zero_add, Submodule.pow_one] at h1
    | succ n ih =>
        intro h1
        refine ih fun a ha => hsemi a fun r => ?_
        have h2 : a * (r * a) ∈ I ^ (n + 1) * I ^ (n + 1) :=
          Submodule.mul_mem_mul ha (Ideal.mul_mem_left _ r ha)
        rw [← I.pow_add (show n + 1 ≠ 0 by omega)] at h2
        rw [mul_assoc]
        exact h1 (Ideal.pow_le_pow_right (I := I) (show n + 1 + 1 ≤ n + 1 + (n + 1) by omega) h2)
  cases n with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, top_le_iff] at h
      exact h ▸ le_top
  | succ n => exact key n h

/-- **Finite tests for unions.**  Given finite tests for left annihilators (`hfin`), a family of
sets `W x` indexed by `x ∈ X` has a finite `X₀ ⊆ X` whose union has the same left annihilator. -/
theorem exists_finset_iUnion
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (X : Set S) (W : S → Set S) :
    ∃ X₀ : Finset S, (X₀ : Set S) ⊆ X ∧
      ∀ t : S, (∀ x ∈ X₀, ∀ w ∈ W x, t * w = 0) → ∀ x ∈ X, ∀ w ∈ W x, t * w = 0 := by
  classical
  obtain ⟨F, hFV, hF⟩ := hfin (⋃ x ∈ X, W x)
  have hex : ∀ f ∈ F, ∃ x ∈ X, f ∈ W x := fun f hf => by
    simpa using hFV hf
  choose! g hgX hgW using hex
  refine ⟨F.image g, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    exact hgX f hf
  · intro t ht x hx w hw
    exact hF t (fun f hf => ht (g f) (Finset.mem_image_of_mem g hf) f (hgW f hf)) w
      (Set.mem_biUnion hx hw)

/-- **Stabilized annihilators kill.**  In a left P-injective ring (`l(a) ⊆ l(b) → b ∈ a S`) in
which every chain `r(vᵐ)` stabilizes, `v y = 0` together with `l(vᵐ) ⊆ l(y)` for all `m` forces
`y = 0`: write `y = vᵐ c` with `r(vᵐ⁺¹) = r(vᵐ)`. -/
theorem eq_zero_of_leftAnnihilator_pow
    (hpinj : ∀ a b : S, (∀ x : S, x * a = 0 → x * b = 0) → ∃ c : S, b = a * c)
    (hpow : ∀ v : S, ∃ m : ℕ, ∀ t : S, v ^ (m + 1) * t = 0 → v ^ m * t = 0)
    {v y : S} (hvy : v * y = 0) (hann : ∀ (m : ℕ) (t : S), t * v ^ m = 0 → t * y = 0) :
    y = 0 := by
  obtain ⟨m, hm⟩ := hpow v
  obtain ⟨c, hc⟩ := hpinj (v ^ m) y (hann m)
  have h0 : v ^ (m + 1) * c = 0 := by rw [pow_succ', mul_assoc, ← hc, hvy]
  rw [hc]
  exact hm c h0

/-- Nilpotence of an ideal transfers to its image in the opposite ring. -/
theorem isNilpotent_of_unop_mem {I : Ideal S} [I.IsTwoSided] {J : Ideal Sᵐᵒᵖ} (hIJ : ∀ y ∈ J, unop y ∈ I)
    (hI : IsNilpotent I) : IsNilpotent J := by
  have key : ∀ m : ℕ, ∀ y ∈ J ^ m, unop y ∈ I ^ m := by
    intro m
    induction m with
    | zero => intro y _; rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
    | succ m ih =>
      intro y hy
      rw [Submodule.pow_succ] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        rw [unop_mul]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [zero_add, Submodule.pow_one]
          exact Ideal.mul_mem_right _ _ (hIJ b hb)
        · rw [Submodule.pow_succ' (M := I) hm.ne']
          exact Submodule.mul_mem_mul (hIJ b hb) (ih a ha)
      · intro a b ha hb
        rw [unop_add]
        exact add_mem ha hb
  obtain ⟨k, hk⟩ := hI
  refine ⟨k, ?_⟩
  rw [Ideal.zero_eq_bot] at hk ⊢
  refine eq_bot_iff.mpr fun y hy => ?_
  have := key k y hy
  rw [hk, Submodule.mem_bot] at this
  rw [Submodule.mem_bot, ← op_unop y, this, op_zero]

end Generic

section Layers

variable {S : Type u} [Ring S] (B : Ideal S)

/-- The layer annihilator `l(Bʲ)`. -/
def layer (j : ℕ) : Ideal S := leftAnnihilator ((B ^ j : Ideal S) : Set S)

theorem mem_layer {j : ℕ} {u : S} : u ∈ layer B j ↔ ∀ b ∈ B ^ j, u * b = 0 := Iff.rfl

theorem mul_mem_layer {j : ℕ} {u : S} (hu : u ∈ layer B j) (c : S) : u * c ∈ layer B j :=
  (mem_layer B).mpr fun b hb => by
    rw [mul_assoc]
    exact (mem_layer B).mp hu _ (Ideal.mul_mem_left _ c hb)

variable {B}

/-- **Membership in `B` through the layers.**  If `Bᵏ = 0` and `S / B` is semiprime, then `t ∈ B`
as soon as `l(Bʲ⁺¹) · t · Bʲ = 0` for every `j < k`: the set `G` of such `t` is a left ideal with
`l(Bʲ) G ⊆ l(Bʲ⁻¹)`, so `Gᵏ = 0` and `G ⊆ B` by semiprimeness. -/
theorem mem_of_layers (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ}
    (hk : B ^ k = ⊥) {t : S}
    (ht : ∀ j < k, ∀ u ∈ layer B (j + 1), ∀ b ∈ B ^ j, u * t * b = 0) : t ∈ B := by
  let G : Ideal S :=
    { carrier := {t | ∀ j < k, ∀ u ∈ layer B (j + 1), ∀ b ∈ B ^ j, u * t * b = 0}
      add_mem' := fun {a c} ha hc j hj u hu b hb => by
        rw [mul_add, add_mul, ha j hj u hu b hb, hc j hj u hu b hb, add_zero]
      zero_mem' := fun j _ u _ b _ => by simp
      smul_mem' := fun c a ha j hj u hu b hb => by
        rw [smul_eq_mul, ← mul_assoc u c a]
        exact ha j hj (u * c) (mul_mem_layer B hu c) b hb }
  have key : ∀ m : ℕ, ∀ g ∈ G ^ m, ∀ j, m ≤ j → j ≤ k → ∀ u ∈ layer B j,
      u * g ∈ layer B (j - m) := by
    intro m
    induction m with
    | zero =>
      intro g _ j _ _ u hu
      simpa using mul_mem_layer B hu g
    | succ m ih =>
      intro g hg j hmj hjk u hu
      rw [Submodule.pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro a ha c hc
        have h1 := ih a ha j (by omega) hjk u hu
        have hj : j - m = (j - (m + 1)) + 1 := by omega
        rw [hj] at h1
        refine (mem_layer B).mpr fun b hb => ?_
        rw [← mul_assoc]
        exact hc (j - (m + 1)) (by omega) (u * a) h1 b hb
      · intro a c ha hc
        rw [mul_add]
        exact add_mem ha hc
  have hGk : G ^ k ≤ B := by
    intro g hg
    have h1 : (1 : S) ∈ layer B k := (mem_layer B).mpr fun b hb => by
      rw [hk] at hb
      rw [(Submodule.mem_bot S).mp hb, mul_zero]
    have h2 := key k g hg k le_rfl le_rfl 1 h1
    rw [Nat.sub_self] at h2
    have h3 := (mem_layer B).mp h2 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial)
    rw [one_mul, mul_one] at h3
    rw [h3]
    exact zero_mem _
  exact le_of_pow_le hsemi hGk ht

variable [B.IsTwoSided]

/-- **Finite tests modulo a nilpotent ideal.**  With finite tests for left annihilators, `Bᵏ = 0`
and `S / B` semiprime, every set `{a | a X ⊆ B}` is cut out by a finite `X₀ ⊆ X`. -/
theorem exists_finset_test
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ} (hk : B ^ k = ⊥) (X : Set S) :
    ∃ X₀ : Finset S, (X₀ : Set S) ⊆ X ∧
      ∀ a : S, (∀ x ∈ X₀, a * x ∈ B) → ∀ x ∈ X, a * x ∈ B := by
  classical
  have hj := fun j : ℕ =>
    exists_finset_iUnion hfin X fun x => (fun b => x * b) '' ((B ^ j : Ideal S) : Set S)
  choose Y hYX hY using hj
  refine ⟨(Finset.range k).biUnion Y, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    exact hYX j hxj
  · intro a ha x hx
    refine mem_of_layers hsemi hk fun j hjk u hu b hb => ?_
    have key := hY j (u * a) (fun x' hx' w hw => ?_) x hx (x * b) ⟨b, hb, rfl⟩
    · rw [← key]
      noncomm_ring
    · obtain ⟨b', hb', rfl⟩ := hw
      have hax : a * x' ∈ B :=
        ha x' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk, hx'⟩)
      have hmem : a * x' * b' ∈ B ^ (j + 1) := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [zero_add, Submodule.pow_one]
          exact Ideal.mul_mem_right _ _ hax
        · rw [Submodule.pow_succ' (M := B) hjpos.ne']
          exact Submodule.mul_mem_mul hax hb'
      calc u * a * (x' * b') = u * (a * x' * b') := by noncomm_ring
        _ = 0 := (mem_layer B).mp hu _ hmem

end Layers

section FIVanishing

variable {S : Type u} [Ring S] (B : Ideal S) [B.IsTwoSided]

/-- `E = l(r(B))`, the left annihilator of `L = r(B)`. -/
def annE : Ideal S := leftAnnihilator ((rightAnnihilatorIdeal B : Ideal S) : Set S)

theorem mem_annE {t : S} : t ∈ annE B ↔ ∀ y ∈ rightAnnihilatorIdeal B, t * y = 0 := Iff.rfl

theorem le_annE : B ≤ annE B := fun _ hb _ hy => hy _ hb

/-- `L = r(B)` is also a right ideal. -/
theorem mul_mem_rightAnnihilatorIdeal {y : S} (hy : y ∈ rightAnnihilatorIdeal B) (c : S) :
    y * c ∈ rightAnnihilatorIdeal B := fun j hj => by rw [← mul_assoc, hy j hj, zero_mul]

instance : (annE B).IsTwoSided :=
  ⟨fun {a} b ha => (mem_annE B).mpr fun y hy => by
    rw [mul_assoc]
    exact (mem_annE B).mp ha _ (Ideal.mul_mem_left _ b hy)⟩

theorem mul_mem_annE {t : S} (ht : t ∈ annE B) (c : S) : t * c ∈ annE B :=
  Ideal.mul_mem_right c _ ht

variable {B}

/-- **FI vanishing.**  Let `ι : L ↪ Q` be an essential embedding of `L = r(B)`.  Every `S`-linear
`ψ : S / B → Q` kills the classes of `E = l(L)`.  Otherwise essentiality gives `w = r h ∈ E` with
`ψ w̄ = ι y ≠ 0`; the map `B + S w → L`, `b + s w ↦ s y`, has cyclic image, so left FI makes it
right multiplication by some `c`; then `B c = 0` puts `c ∈ L`, and `y = w c = 0`. -/
theorem hom_quot_eq_zero (hFI : P_108.left S) {Q : Type u} [AddCommGroup Q] [Module S Q]
    {ι : rightAnnihilatorIdeal B →ₗ[S] Q} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) (ψ : (S ⧸ B) →ₗ[S] Q) {h : S} (hh : h ∈ annE B) :
    ψ (B.mkQ h) = 0 := by
  by_contra hne
  have hspan : Submodule.span S {ψ (B.mkQ h)} ≠ ⊥ := by
    rwa [Ne, Submodule.span_singleton_eq_bot]
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hspan)
  obtain ⟨⟨y, rfl⟩, hzspan⟩ := Submodule.mem_inf.mp hz
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hzspan
  set w := r * h with hwdef
  have hw : ψ (B.mkQ w) = ι y := by
    rw [hwdef, ← smul_eq_mul, map_smul, map_smul, hr]
  have hwE : w ∈ annE B := Ideal.mul_mem_left _ r hh
  let M : Ideal S := B ⊔ Submodule.span S {w}
  let f₀ : M →ₗ[S] Q := ψ ∘ₗ B.mkQ ∘ₗ M.subtype
  have hf₀ : ∀ m : M, ∃ s : S, f₀ m = ι (s • y) := by
    rintro ⟨m, hm⟩
    obtain ⟨b, hb, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨s, ?_⟩
    have hb0 : B.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hb
    simp only [f₀, LinearMap.comp_apply, Submodule.subtype_apply, map_add, map_smul, hb0,
      zero_add, hw]
  have hrange : ∀ m, f₀ m ∈ LinearMap.range ι := fun m =>
    let ⟨s, hs⟩ := hf₀ m
    ⟨s • y, hs.symm⟩
  let e := LinearEquiv.ofInjective ι hι
  let φ : M →ₗ[S] S := (rightAnnihilatorIdeal B).subtype ∘ₗ (e.symm : _ →ₗ[S] _) ∘ₗ
    f₀.codRestrict (LinearMap.range ι) hrange
  have hφ : ∀ (m : M) (y' : rightAnnihilatorIdeal B), f₀ m = ι y' → φ m = y' := by
    intro m y' hm
    have h1 : e.symm (f₀.codRestrict (LinearMap.range ι) hrange m) = y' := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      ext
      simp [e, hm]
    simp [φ, h1]
  have hrangeφ : LinearMap.range φ = Submodule.span S {(y : S)} := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      obtain ⟨s, hs⟩ := hf₀ m
      rw [hφ m _ hs]
      exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨⟨w, Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)⟩, hφ _ _ hw⟩
  have hfg : (LinearMap.range φ).FG := hrangeφ ▸ Submodule.fg_span_singleton _
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul φ).mp (hFI M φ hfg)
  have hcL : c ∈ rightAnnihilatorIdeal B := fun b hb => by
    rw [← hc b (Submodule.mem_sup_left hb)]
    have h0 : f₀ ⟨b, Submodule.mem_sup_left hb⟩ = ι 0 := by
      have hb0 : B.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hb
      simp only [f₀, LinearMap.comp_apply, Submodule.subtype_apply, hb0, map_zero]
    rw [hφ _ 0 h0]
    rfl
  have hy : (y : S) = w * c := by
    rw [← hc w (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)), hφ _ y hw]
  apply hz0
  rw [show y = 0 from Subtype.ext (by rw [hy]; exact (mem_annE B).mp hwE c hcL), map_zero]

/-- **Maps out of `S` killing a finite test vanish.**  If `hᵢ ∈ E` (finitely many) and
`β : S → Q` kills every `a` with `a hᵢ ∈ B` for all `i`, then `β = 0`: `β` factors through
`a ↦ (a hᵢ mod B)ᵢ ∈ (S / B)ⁿ`, extends there by injectivity of `Q`, and each coordinate map
vanishes on the classes of `E` (`hom_quot_eq_zero`). -/
theorem hom_eq_zero_of_finite (hFI : P_108.left S) {Q : Type u} [AddCommGroup Q] [Module S Q]
    {ι : rightAnnihilatorIdeal B →ₗ[S] Q} (hι : Function.Injective ι)
    (hess : IsEssential (LinearMap.range ι)) (hQ : Module.Injective S Q) {ιd : Type u}
    [Finite ιd] (h : ιd → S) (hh : ∀ i, h i ∈ annE B) (β : S →ₗ[S] Q)
    (hβ : ∀ a, (∀ i, a * h i ∈ B) → β a = 0) (a : S) : β a = 0 := by
  classical
  have := Fintype.ofFinite ιd
  let α : S →ₗ[S] (ιd → S ⧸ B) := LinearMap.pi fun i => B.mkQ ∘ₗ LinearMap.mulRight S (h i)
  have hαi : ∀ x i, α x i = B.mkQ (x * h i) := fun _ _ => rfl
  have hker : LinearMap.ker α ≤ LinearMap.ker β := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    refine hβ x fun i => ?_
    have := congrFun hx i
    rw [hαi] at this
    exact (Submodule.Quotient.mk_eq_zero B).mp this
  obtain ⟨γ, hγ⟩ := hQ.out ((LinearMap.ker α).liftQ α le_rfl)
    (by rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot' _ _ rfl)
    ((LinearMap.ker α).liftQ β hker)
  have hβα : β a = γ (α a) := by
    have h1 := hγ (Submodule.Quotient.mk a)
    rw [Submodule.liftQ_apply, Submodule.liftQ_apply] at h1
    exact h1.symm
  rw [hβα, ← Finset.univ_sum_single (α a), map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hom_quot_eq_zero hFI hι hess (γ ∘ₗ LinearMap.single S (fun _ => S ⧸ B) i)
    (Ideal.mul_mem_left _ a (hh i))
  rw [hαi]
  simpa using this

/-- **`l(r(B))` is saturated.**  If `p f ∈ B` whenever `p E ⊆ B`, then `f ∈ E`: for `y ∈ L` the
map `a ↦ ι (a f y)` kills the finite test of `{p | p E ⊆ B}`, hence vanishes. -/
theorem mem_annE_of_forall (hFI : P_108.left S)
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ} (hk : B ^ k = ⊥) {f : S}
    (hf : ∀ p : S, (∀ e ∈ annE B, p * e ∈ B) → p * f ∈ B) : f ∈ annE B := by
  obtain ⟨Q, _, _, ι, hQ⟩ := exists_isInjectiveHull (R := S) (rightAnnihilatorIdeal B)
  obtain ⟨X₀, hX₀E, hX₀⟩ := exists_finset_test hfin hsemi hk (annE B : Set S)
  refine (mem_annE B).mpr fun y hy => ?_
  have hfy : f * y ∈ rightAnnihilatorIdeal B := Ideal.mul_mem_left _ f hy
  let β : S →ₗ[S] Q := ι ∘ₗ LinearMap.toSpanSingleton S _ ⟨f * y, hfy⟩
  have h0 := hom_eq_zero_of_finite hFI hQ.injective_map hQ.essential_range hQ.injective_module
    (fun x : X₀ => (x : S)) (fun x => hX₀E x.property) β (fun a ha => ?_) 1
  · have h1 : (⟨f * y, hfy⟩ : rightAnnihilatorIdeal B) = 0 :=
      hQ.injective_map (by simpa [β] using h0)
    simpa using congrArg Subtype.val h1
  · have hafB : a * f ∈ B := hf a (hX₀ a fun x hx => ha ⟨x, hx⟩)
    have h2 : a * (f * y) = 0 := by rw [← mul_assoc]; exact hy _ hafB
    have h3 : a • (⟨f * y, hfy⟩ : rightAnnihilatorIdeal B) = 0 := Subtype.ext (by simpa using h2)
    simp [β, h3]

/-- **`S / E` is semiprime.** -/
theorem mem_annE_of_mul_mem (hFI : P_108.left S)
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ} (hk : B ^ k = ⊥) {a : S}
    (ha : ∀ r : S, a * r * a ∈ annE B) : a ∈ annE B :=
  mem_annE_of_forall hFI hfin hsemi hk fun p hp => hsemi (p * a) fun r => by
    have h1 := hp (a * (r * p) * a) (ha (r * p))
    rwa [show p * a * r * (p * a) = p * (a * (r * p) * a) by noncomm_ring]

end FIVanishing

section QuotGoldie

variable {S : Type u} [Ring S] {B : Ideal S} [B.IsTwoSided]

/-- `D = S / E` is semiprime. -/
theorem semiprime_quot (hFI : P_108.left S)
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ} (hk : B ^ k = ⊥)
    (a : S ⧸ annE B) (ha : ∀ r : S ⧸ annE B, a * r * a = 0) : a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine mem_annE_of_mul_mem hFI hfin hsemi hk fun r => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
  exact ha _

/-- `D = S / E` has finite left uniform dimension: a finite `F ⊆ L` with `l(F) = E` embeds `D`
in `Sᶠ` as a left `S`-module, `d ↦ (d y)_{y ∈ F}`. -/
theorem hasFiniteUniformDimension_quot
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hudim : HasFiniteUniformDimension S S) :
    HasFiniteUniformDimension (S ⧸ annE B) (S ⧸ annE B) := by
  classical
  obtain ⟨F, hFL, hF⟩ := hfin (rightAnnihilatorIdeal B : Set S)
  let ψ : S →ₗ[S] (F → S) := LinearMap.pi fun y => LinearMap.mulRight S (y : S)
  refine PIRPrimaryOre.hasFiniteUniformDimension_of_embedding (Ideal.Quotient.mk (annE B)) ψ
    (fun a => ?_) Ideal.Quotient.mk_surjective
    (hasFiniteUniformDimension_pi_and_udim (fun _ : F => S) fun _ => hudim).1
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_annE]
  constructor
  · intro h
    exact hF a fun f hf => by simpa [ψ] using congrFun h ⟨f, hf⟩
  · intro h
    funext y
    simpa [ψ] using h y (hFL y.property)

/-- `D = S / E` is left nonsingular: finite tests make `l_D(Z)` an essential finite intersection
of annihilators of singular elements, and `Z ∩ l_D(Z)` is zero by semiprimeness. -/
theorem isLeftNonsingular_quot (hFI : P_108.left S)
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ} (hk : B ^ k = ⊥) :
    IsLeftNonsingular (S ⧸ annE B) := by
  classical
  have hsemiD := semiprime_quot hFI hfin hsemi hk
  rw [isLeftNonsingular_iff_singularSubmodule_eq_bot]
  set Z := singularSubmodule (S ⧸ annE B) (S ⧸ annE B) with hZ
  let π := Ideal.Quotient.mk (annE B)
  obtain ⟨X₀, hX₀Z, hX₀⟩ := exists_finset_iUnion hfin {a : S | π a ∈ Z}
    fun a => (fun y => a * y) '' (rightAnnihilatorIdeal B : Set S)
  have hessT : ∀ T : Finset (S ⧸ annE B), (∀ z ∈ T, z ∈ Z) →
      IsEssential (leftAnnihilator (T : Set (S ⧸ annE B))) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have htop : leftAnnihilator ((∅ : Finset (S ⧸ annE B)) : Set (S ⧸ annE B)) = ⊤ :=
        eq_top_iff.mpr fun x _ => by simp
      rw [htop]
      exact isEssential_top
    | insert z T _ ih =>
      intro hT
      have heq : leftAnnihilator ((insert z T : Finset (S ⧸ annE B)) : Set (S ⧸ annE B)) =
          leftAnnihilator {z} ⊓ leftAnnihilator (T : Set (S ⧸ annE B)) := by
        ext x
        simp [Submodule.mem_inf]
      rw [heq]
      exact essential_inf (mem_singularSubmodule_self.mp (hT z (Finset.mem_insert_self _ _)))
        (ih fun w hw => hT w (Finset.mem_insert_of_mem hw))
  have hess := hessT (X₀.image π) fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hX₀Z hx
  have hdisj : leftAnnihilator ((X₀.image π : Finset (S ⧸ annE B)) : Set (S ⧸ annE B)) ⊓ Z = ⊥ := by
    refine eq_bot_iff.mpr fun w hw => ?_
    obtain ⟨hwN, hwZ⟩ := Submodule.mem_inf.mp hw
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hkill : ∀ z ∈ Z, π t * z = 0 := by
      intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : ∀ x' ∈ X₀, ∀ w' ∈ (fun y => x' * y) '' (rightAnnihilatorIdeal B : Set S),
          t * w' = 0 := by
        rintro x' hx' _ ⟨y, hy, rfl⟩
        have h2 : π t * π x' = 0 :=
          hwN (π x') (by simpa using Finset.mem_image_of_mem π hx')
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h2
        rw [← mul_assoc]
        exact (mem_annE B).mp h2 y hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact (mem_annE B).mpr fun y hy => by
        rw [mul_assoc]
        exact hX₀ t h1 x hz (x * y) ⟨y, hy, rfl⟩
    rw [Submodule.mem_bot]
    exact hsemiD _ fun r => by
      rw [mul_assoc]
      exact hkill _ (Z.smul_mem r hwZ)
  by_contra hne
  exact hess Z hne hdisj

end QuotGoldie

section RankOne

variable {D : Type u} [Ring D] [OreSet (nonZeroDivisors D)]

/-- `x` spans a minimal right ideal (or zero) of the classical left quotient ring: every nonzero
`x u` generates `x` back on the right. -/
def RankOne (x : D) : Prop :=
  ∀ u : OreLocalization (nonZeroDivisors D) D, GoldieQuotient.ι x * u ≠ 0 →
    ∃ u', GoldieQuotient.ι x = GoldieQuotient.ι x * u * u'

/-- **Rank-one decomposition of a regular element.**  If the classical left quotient ring `T`
is semisimple, write `1 = Σ eᵢ` with `eᵢ T` minimal right ideals (`Tᵐᵒᵖ` is semisimple) and take a
common left denominator `s`: the numerators `xᵢ = s eᵢ ∈ D` are rank one and sum to `s`. -/
theorem exists_rankOne_sum [IsSemisimpleRing (OreLocalization (nonZeroDivisors D) D)] :
    ∃ (t : Finset (Submodule (OreLocalization (nonZeroDivisors D) D)ᵐᵒᵖ
        (OreLocalization (nonZeroDivisors D) D)ᵐᵒᵖ))
      (x : Submodule (OreLocalization (nonZeroDivisors D) D)ᵐᵒᵖ
        (OreLocalization (nonZeroDivisors D) D)ᵐᵒᵖ → D),
      (∑ N ∈ t, x N) ∈ nonZeroDivisors D ∧ ∀ N ∈ t, RankOne (x N) := by
  classical
  set T := OreLocalization (nonZeroDivisors D) D
  have h1 : (1 : Tᵐᵒᵖ) ∈ sSup {N : Submodule Tᵐᵒᵖ Tᵐᵒᵖ | IsSimpleModule Tᵐᵒᵖ N} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]
    trivial
  obtain ⟨t, ht, h1⟩ := Submodule.mem_sSup_iff_exists_finset.mp h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp h1
  let e : Submodule Tᵐᵒᵖ Tᵐᵒᵖ → T := fun N => unop (μ N : Tᵐᵒᵖ)
  have he : ∑ N ∈ t, e N = 1 := by
    have := congrArg unop hμ
    rwa [Finset.unop_sum, unop_one] at this
  obtain ⟨s, hs⟩ := GoldieSemiprime.exists_common_denom t e
  choose! r hr using hs
  refine ⟨t, r, ?_, fun N hN => ?_⟩
  · have hsum : (∑ N ∈ t, r N) = s := GoldieQuotient.ι_injective (by
      rw [map_sum, ← Finset.sum_congr rfl hr, ← Finset.mul_sum, he, mul_one])
    rw [hsum]
    exact s.property
  · intro u hu
    rw [← hr N hN] at hu ⊢
    have heu : e N * u ≠ 0 := fun h => hu (by rw [mul_assoc, h, mul_zero])
    have hmem : op (e N * u) ∈ N := by
      rw [op_mul]
      have : op (e N) = (μ N : Tᵐᵒᵖ) := op_unop _
      rw [this]
      exact N.smul_mem (op u) (μ N).property
    have hatom : IsAtom N := isSimpleModule_iff_isAtom.mp (ht hN)
    have hspan : Submodule.span Tᵐᵒᵖ {op (e N * u)} = N := by
      rcases (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)).lt_or_eq with hlt | heq
      · refine absurd (hatom.2 _ hlt) ?_
        rw [Submodule.span_singleton_eq_bot]
        exact fun h => heu (op_injective (by rw [h, op_zero]))
      · exact heq
    have hμmem : (μ N : Tᵐᵒᵖ) ∈ Submodule.span Tᵐᵒᵖ {op (e N * u)} := by
      rw [hspan]
      exact (μ N).property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hμmem
    have heq : e N = e N * u * unop c := by
      change unop (μ N : Tᵐᵒᵖ) = _
      rw [← hc, smul_eq_mul, unop_mul, unop_op]
    refine ⟨unop c, ?_⟩
    calc GoldieQuotient.ι (s : D) * e N = GoldieQuotient.ι (s : D) * (e N * u * unop c) := by
          rw [← heq]
      _ = GoldieQuotient.ι (s : D) * e N * u * unop c := by simp only [mul_assoc]

end RankOne

section Main

variable {S : Type u} [Ring S] {B : Ideal S} [B.IsTwoSided]

/-- **`r(B) · J(S) = 0`** for a left FI-injective ring `S` with DCC on left annihilators (`hfin`),
stabilizing `r(vᵐ)` (`hpow`) and finite left uniform dimension, where `B` is nilpotent with `S / B`
semiprime. -/
theorem mul_jacobson_eq_zero (hFI : P_108.left S)
    (hpinj : ∀ a b : S, (∀ x : S, x * a = 0 → x * b = 0) → ∃ c : S, b = a * c)
    (hfin : ∀ V : Set S, ∃ F : Finset S, (F : Set S) ⊆ V ∧
      ∀ t : S, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0)
    (hpow : ∀ v : S, ∃ m : ℕ, ∀ t : S, v ^ (m + 1) * t = 0 → v ^ m * t = 0)
    (hudim : HasFiniteUniformDimension S S)
    (hsemi : ∀ a : S, (∀ r : S, a * r * a ∈ B) → a ∈ B) {k : ℕ} (hk : B ^ k = ⊥)
    {y : S} (hy : y ∈ rightAnnihilatorIdeal B) {j : S} (hj : j ∈ Ring.jacobson S) :
    y * j = 0 := by
  classical
  let π : S →+* S ⧸ annE B := Ideal.Quotient.mk (annE B)
  have hπ : ∀ a, π a = 0 ↔ a ∈ annE B := fun a => Ideal.Quotient.eq_zero_iff_mem
  have hsemiD := semiprime_quot hFI hfin hsemi hk
  have hns := isLeftNonsingular_quot hFI hfin hsemi hk
  have hdimD := hasFiniteUniformDimension_quot (B := B) hfin hudim
  let _ : OreSet (nonZeroDivisors (S ⧸ annE B)) :=
    T_254Aux.oreSetOfExists (Goldie.exists_ore_of_nonsingular hsemiD hns hdimD)
  have := GoldieQuotient.isSemisimpleRing_of_nonsingular hsemiD hns hdimD
  let ι := GoldieQuotient.ι (B := S ⧸ annE B)
  have hι0 : ∀ z, ι z = 0 → z = 0 := fun z hz =>
    GoldieQuotient.ι_injective (by rw [hz, map_zero])
  -- Elements of `E` kill `L`.
  have hEL : ∀ a, π a = 0 → ∀ l ∈ rightAnnihilatorIdeal B, a * l = 0 := fun a ha l hl =>
    (mem_annE B).mp ((hπ a).mp ha) l hl
  -- **Rank one**: a nonzero `y = x' l ∈ x L` has left annihilator inside `l_D(x)`.
  have rank : ∀ x : S ⧸ annE B, RankOne x → ∀ x' : S, π x' = x →
      ∀ l ∈ rightAnnihilatorIdeal B, x' * l ≠ 0 → ∀ a : S, a * (x' * l) = 0 → π a * x = 0 := by
    intro x hx x' hx' l hl hy0 a ha
    by_contra hne
    obtain ⟨c, hc⟩ : ∃ c : S ⧸ annE B, π a * x * c * (π a * x) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (hsemiD _ h)
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    set d := x * π c' * π a with hd
    have hdx : d * x ≠ 0 := fun h0 => hc (by
      rw [show π a * x * π c' * (π a * x) = π a * (d * x) by rw [hd]; noncomm_ring, h0, mul_zero])
    have hpowd : ∀ m : ℕ, ∃ u, ι x = ι (d ^ (m + 1)) * u := by
      intro m
      induction m with
      | zero =>
        have h1 : ι x * ι (π c' * π a) ≠ 0 := by
          rw [← map_mul, ← mul_assoc, ← hd]
          intro h0
          exact hdx (by rw [hι0 _ h0, zero_mul])
        obtain ⟨u', hu'⟩ := hx _ h1
        refine ⟨u', ?_⟩
        rw [hu', zero_add, pow_one, ← map_mul, ← mul_assoc, ← hd]
      | succ m ih =>
        obtain ⟨u, hu⟩ := ih
        have hdd : x * (π c' * π a * d ^ (m + 1)) = d ^ (m + 1 + 1) := by
          rw [pow_succ' d (m + 1), hd]
          noncomm_ring
        have h1 : ι x * ι (π c' * π a * d ^ (m + 1)) ≠ 0 := by
          rw [← map_mul, hdd]
          intro h0
          apply hdx
          apply hι0
          rw [map_mul, hu, ← mul_assoc, ← map_mul, ← pow_succ', h0, zero_mul]
        obtain ⟨u', hu'⟩ := hx _ h1
        refine ⟨u', ?_⟩
        rw [hu', ← map_mul, hdd]
    -- the lift `v = x' c' a` of `d`
    set v := x' * c' * a with hv
    have hπv : π v = d := by rw [hv, map_mul, map_mul, hx', hd]
    have hvy : v * (x' * l) = 0 := by
      rw [hv, mul_assoc, mul_assoc, ha, mul_zero, mul_zero]
    refine hy0 (eq_zero_of_leftAnnihilator_pow hpinj hpow hvy fun m t ht => ?_)
    rcases m with _ | m
    · rw [pow_zero, mul_one] at ht
      rw [ht, zero_mul]
    · have h1 : π t * d ^ (m + 1) = 0 := by rw [← hπv, ← map_pow, ← map_mul, ht, map_zero]
      obtain ⟨u, hu⟩ := hpowd m
      have h2 : π (t * x') = 0 := by
        rw [map_mul, hx']
        apply hι0
        rw [map_mul, hu, ← mul_assoc, ← map_mul, h1, map_zero, zero_mul]
      rw [← mul_assoc]
      exact hEL _ h2 l hl
  -- **`x L J = 0`** for rank-one `x`.
  have xLJ : ∀ x : S ⧸ annE B, RankOne x → ∀ x' : S, π x' = x →
      ∀ l ∈ rightAnnihilatorIdeal B, x' * l * j = 0 := by
    intro x hx x' hx' l hl
    by_contra h0
    have hlj : l * j ∈ rightAnnihilatorIdeal B := mul_mem_rightAnnihilatorIdeal B hl j
    obtain ⟨c, hc⟩ := hpinj (x' * l * j) (x' * l) fun z hz => by
      have h1 := rank x hx x' hx' (l * j) hlj (by rw [← mul_assoc x' l j]; exact h0) z
        (by rw [← mul_assoc x' l j]; exact hz)
      have h2 : π (z * x') = 0 := by rw [map_mul, hx', h1]
      rw [← mul_assoc]
      exact hEL _ h2 l hl
    have hu : IsUnit (1 + 1 * -(j * c)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
        (neg_mem (Ideal.mul_mem_right c _ hj)) 1
    have h3 : x' * l * (1 + 1 * -(j * c)) = 0 := by
      rw [one_mul, mul_add, mul_one, mul_neg, ← mul_assoc, ← hc, add_neg_cancel]
    apply h0
    rw [hu.mul_left_eq_zero.mp h3, zero_mul]
  -- Assemble along `s = Σ xᵢ`.
  obtain ⟨t, x, hreg, hro⟩ := exists_rankOne_sum (D := S ⧸ annE B)
  choose x' hx' using fun N => Ideal.Quotient.mk_surjective (I := annE B) (x N)
  set s' := ∑ N ∈ t, x' N with hs'
  have hπs : π s' = ∑ N ∈ t, x N := by
    rw [hs', map_sum]
    exact Finset.sum_congr rfl fun N _ => hx' N
  have hyj : y * j ∈ rightAnnihilatorIdeal B := mul_mem_rightAnnihilatorIdeal B hy j
  refine eq_zero_of_leftAnnihilator_pow hpinj hpow (v := s') ?_ fun m z hz => ?_
  · rw [hs', Finset.sum_mul]
    refine Finset.sum_eq_zero fun N hN => ?_
    rw [← mul_assoc]
    exact xLJ (x N) (hro N hN) (x' N) (hx' N) y hy
  · have h1 : π z * (∑ N ∈ t, x N) ^ m = 0 := by rw [← hπs, ← map_pow, ← map_mul, hz, map_zero]
    have h2 : π z = 0 := (pow_mem hreg m).2 _ h1
    exact hEL z h2 _ hyj

end Main

section OppositeRing

variable {R : Type u} [Ring R]

/-- **`J(R) · l(B) = 0`** for `B` the prime radical, assumed nilpotent (Lanski, for left Goldie
`R`), when `R` is right FI-injective with ACC on left annihilators and finite right uniform
dimension: `mul_jacobson_eq_zero` applied to `S = Rᵐᵒᵖ`. -/
theorem jacobson_mul_eq_zero (h89 : P_89.left R) (h108 : P_108.right R) (h85 : P_85.right R)
    (hB : IsNilpotent (primeRadical R).asIdeal) {k : R} (hk : k ∈ Ring.jacobson R) {x : R}
    (hx : ∀ z ∈ (primeRadical R).asIdeal, x * z = 0) : k * x = 0 := by
  classical
  have hFI : P_108.left Rᵐᵒᵖ := h108
  have hpinj := (P_95_iff Rᵐᵒᵖ).mp (T_160 hFI)
  have hfin : ∀ V : Set Rᵐᵒᵖ, ∃ F : Finset Rᵐᵒᵖ, (F : Set Rᵐᵒᵖ) ⊆ V ∧
      ∀ t : Rᵐᵒᵖ, (∀ f ∈ F, t * f = 0) → ∀ v ∈ V, t * v = 0 := by
    intro V
    obtain ⟨F, hFV, hF⟩ := exists_finset_rightAnnihilator_eq h89 (op ⁻¹' V)
    refine ⟨F.image op, fun f hf => ?_, fun t ht v hv => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      exact hFV hg
    · have h1 : unop t ∈ rightAnnihilator (F : Set R) := fun g hg => by
        have h2 := congrArg unop (ht (op g) (Finset.mem_image_of_mem op hg))
        rwa [unop_mul, unop_op, unop_zero] at h2
      rw [hF] at h1
      have h3 : unop v * unop t = 0 := h1 (unop v) (by simpa using hv)
      apply unop_injective
      rw [unop_mul, h3, unop_zero]
  have hpow : ∀ v : Rᵐᵒᵖ, ∃ m : ℕ, ∀ t : Rᵐᵒᵖ, v ^ (m + 1) * t = 0 → v ^ m * t = 0 := by
    intro v
    obtain ⟨n, hn⟩ := h89 (fun n => {a : R | a * unop v ^ n = 0})
      (fun n => ⟨{unop v ^ n}, by ext; simp⟩)
      (fun n a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [pow_succ, ← mul_assoc, ha, zero_mul])
    refine ⟨n, fun t ht => ?_⟩
    have h1 : unop t * unop v ^ (n + 1) = 0 := by
      have := congrArg unop ht
      rwa [unop_mul, unop_pow, unop_zero] at this
    have h2 : unop t * unop v ^ n = 0 := hn h1
    apply unop_injective
    rw [unop_mul, unop_pow, h2, unop_zero]
  have hsemi : ∀ a : Rᵐᵒᵖ, (∀ r : Rᵐᵒᵖ, a * r * a ∈ (primeRadical Rᵐᵒᵖ).asIdeal) →
      a ∈ (primeRadical Rᵐᵒᵖ).asIdeal := by
    intro a ha
    rw [TwoSidedIdeal.mem_asIdeal, mem_primeRadical]
    intro P hP
    exact (hP.2 a a fun r => mem_primeRadical.mp (TwoSidedIdeal.mem_asIdeal.mp (ha r)) P hP).elim
      id id
  have hBop : IsNilpotent (primeRadical Rᵐᵒᵖ).asIdeal :=
    isNilpotent_of_unop_mem (I := (primeRadical R).asIdeal) (fun y hy => by
      rw [TwoSidedIdeal.mem_asIdeal] at hy ⊢
      rwa [← op_mem_primeRadical_op_iff, op_unop]) hB
  obtain ⟨n, hn⟩ := hBop
  rw [Ideal.zero_eq_bot] at hn
  have key := mul_jacobson_eq_zero hFI hpinj hfin hpow h85 hsemi hn (y := op x) (fun b hb => by
      have hb' : unop b ∈ (primeRadical R).asIdeal := by
        rw [TwoSidedIdeal.mem_asIdeal] at hb ⊢
        rwa [← op_mem_primeRadical_op_iff, op_unop]
      apply unop_injective
      rw [unop_mul, unop_op, hx _ hb', unop_zero])
    (j := op k) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hk)
  have := congrArg unop key
  rwa [unop_mul, unop_op, unop_op, unop_zero] at this

end OppositeRing

end FIGoldieNil

end DartLean
