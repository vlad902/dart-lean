module

public import DartLean.Slop.Rings.R_100365.DubrovinChain.Basic
public import DartLean.Slop.Rings.R_100365.DubrovinChain.HahnSpherical
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Data.Finsupp.Lex

@[expose] public section

/-! # The Hahn-series data behind R_100365

* `Γ = N = ⊕_{i ∈ ℤ} ℤ eᵢ` ordered lexicographically with the **smallest** index dominant
  (`Lex (ℤ →₀ ℤ)`).
* `H = {g : gᵢ = 0 for i < 0}` (a convex subgroup; convexity itself is never needed below).
* `F = K((N))` (`HahnSeries Γ K`, a field), `S = {f : every exponent is ≥ some h ∈ H}` and
  `J = {f : every exponent is > H}`: the valuation ring of the coarsening of the `order`
  valuation by `H`, and its maximal ideal.
* `τ` is induced by the shift `eᵢ ↦ eᵢ₊₁` of `N` (conjugation `t⁻¹ · t` in Dubrovin's group
  `G = N ⋊ ⟨t⟩`, where `t eᵢ t⁻¹ = eᵢ₋₁`). It maps `H` into `t⁻¹ H t = {g : gᵢ = 0 for i < 1}`.
* `x = X^{e₋₁} ∈ J`, with `τ x = X^{e₀}` a unit of `S`.
* Spherical completeness comes from `HahnSeries.exists_forall_coeff_eq_of_pairwise`.

The result is `R_100365.data K : R_100365.Data (HahnSeries Γ K)`.
-/

namespace DartLean

namespace R_100365

universe u

open HahnSeries

/-- The value group `N = ⊕_{i ∈ ℤ} ℤ`, lexicographic with the smallest index dominant. -/
abbrev Γ : Type := Lex (ℤ →₀ ℤ)

/-- The convex subgroup `H = {g : gᵢ = 0 for i < 0}`. -/
def H : Set Γ := {g | ∀ i < 0, ofLex g i = 0}

theorem zero_mem_H : (0 : Γ) ∈ H := fun _ _ => rfl

theorem add_mem_H {a b : Γ} (ha : a ∈ H) (hb : b ∈ H) : a + b ∈ H := fun i hi => by
  change ofLex a i + ofLex b i = 0
  rw [ha i hi, hb i hi, add_zero]

theorem neg_mem_H {a : Γ} (ha : a ∈ H) : -a ∈ H := fun i hi => by
  change -(ofLex a i) = 0
  rw [ha i hi, neg_zero]

theorem sub_mem_H {a b : Γ} (ha : a ∈ H) (hb : b ∈ H) : a - b ∈ H := by
  rw [sub_eq_add_neg]; exact add_mem_H ha (neg_mem_H hb)

/-- `g ≥ h` for some `h ∈ H`. -/
def Nonneg (g : Γ) : Prop := ∃ h ∈ H, h ≤ g

/-- `g > H`. -/
def Pos (g : Γ) : Prop := ∀ h ∈ H, h < g

theorem Nonneg.mono {a b : Γ} (ha : Nonneg a) (hab : a ≤ b) : Nonneg b := by
  obtain ⟨h, hh, hle⟩ := ha; exact ⟨h, hh, hle.trans hab⟩

theorem Pos.mono {a b : Γ} (ha : Pos a) (hab : a ≤ b) : Pos b := fun h hh =>
  (ha h hh).trans_le hab

theorem Pos.nonneg {a : Γ} (ha : Pos a) : Nonneg a := ⟨0, zero_mem_H, (ha 0 zero_mem_H).le⟩

theorem Nonneg.add {a b : Γ} (ha : Nonneg a) (hb : Nonneg b) : Nonneg (a + b) := by
  obtain ⟨h₁, hh₁, h₁a⟩ := ha
  obtain ⟨h₂, hh₂, h₂b⟩ := hb
  exact ⟨h₁ + h₂, add_mem_H hh₁ hh₂, add_le_add h₁a h₂b⟩

theorem Nonneg.add_pos {a b : Γ} (ha : Nonneg a) (hb : Pos b) : Pos (a + b) := by
  obtain ⟨h₁, hh₁, h₁a⟩ := ha
  intro h hh
  have := hb (h - h₁) (sub_mem_H hh hh₁)
  calc h = (h - h₁) + h₁ := by abel
    _ < b + h₁ := add_lt_add_left this h₁
    _ ≤ b + a := add_le_add_right h₁a b
    _ = a + b := add_comm b a

theorem not_pos_of_mem_H {h : Γ} (hh : h ∈ H) : ¬ Pos h := fun hp => lt_irrefl h (hp h hh)

/-! ### The shift -/

/-- The shift `eᵢ ↦ eᵢ₊ₖ` of `N`: `(sh k g)ᵢ = g_{i-k}`. -/
def sh (k : ℤ) : Γ →+ Γ where
  toFun g := toLex (Finsupp.domCongr (Equiv.addRight k) (ofLex g))
  map_zero' := by simp
  map_add' a b := by simp only [ofLex_add, map_add, toLex_add]

@[simp] theorem sh_apply (k : ℤ) (g : Γ) (i : ℤ) : ofLex (sh k g) i = ofLex g (i - k) := by
  simp [sh, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

theorem lt_iff (a b : Γ) :
    a < b ↔ ∃ i, (∀ j, j < i → ofLex a j = ofLex b j) ∧ ofLex a i < ofLex b i :=
  Finsupp.Lex.lt_iff

theorem sh_strictMono (k : ℤ) : StrictMono (sh k) := by
  intro a b hab
  rw [lt_iff] at hab ⊢
  obtain ⟨i, hi, hlt⟩ := hab
  refine ⟨i + k, fun j hj => ?_, ?_⟩
  · rw [sh_apply, sh_apply]; exact hi _ (by omega)
  · rw [sh_apply, sh_apply, add_sub_cancel_right]; exact hlt

theorem sh_le_iff (k : ℤ) (a b : Γ) : sh k a ≤ sh k b ↔ a ≤ b := (sh_strictMono k).le_iff_le

theorem sh_injective (k : ℤ) : Function.Injective (sh k) := (sh_strictMono k).injective

theorem sh_sh (k l : ℤ) (g : Γ) : sh k (sh l g) = sh (k + l) g := by
  apply ofLex.injective
  ext i
  simp only [sh_apply]
  congr 1; ring

theorem sh_zero (g : Γ) : sh 0 g = g := by
  apply ofLex.injective
  ext i
  simp

theorem sh_one_mem_H {h : Γ} (hh : h ∈ H) : sh 1 h ∈ H := fun i hi => by
  rw [sh_apply]; exact hh _ (by omega)

/-! ### The field `F = K((N))`, the valuation ring `S` and its ideal `J` -/

variable (K : Type u) [Field K]

/-- The automorphism of `K((N))` induced by the shift `sh 1`. -/
noncomputable def τ : HahnSeries Γ K ≃+* HahnSeries Γ K :=
  RingEquiv.ofRingHom (embDomainRingHom (sh 1) (sh_injective 1) (sh_le_iff 1))
    (embDomainRingHom (sh (-1)) (sh_injective (-1)) (sh_le_iff (-1)))
    (by
      ext x g
      simp only [RingHom.coe_comp, Function.comp_apply, embDomainRingHom_apply, RingHom.id_apply]
      have : g = sh 1 (sh (-1) g) := by rw [sh_sh]; simp [sh_zero]
      conv_lhs => rw [this]
      exact embDomain_coeff.trans embDomain_coeff)
    (by
      ext x g
      simp only [RingHom.coe_comp, Function.comp_apply, embDomainRingHom_apply, RingHom.id_apply]
      have : g = sh (-1) (sh 1 g) := by rw [sh_sh]; simp [sh_zero]
      conv_lhs => rw [this]
      exact embDomain_coeff.trans embDomain_coeff)

theorem τ_apply (f : HahnSeries Γ K) :
    τ K f = embDomain ⟨⟨sh 1, sh_injective 1⟩, sh_le_iff 1 _ _⟩ f := rfl

theorem support_τ_subset (f : HahnSeries Γ K) : (τ K f).support ⊆ sh 1 '' f.support := by
  rw [τ_apply]; exact support_embDomain_subset

theorem τ_single (g : Γ) (r : K) : τ K (single g r) = single (sh 1 g) r := by
  rw [τ_apply]; exact embDomain_single

/-- For an upward-closed predicate, holding on the whole support is holding at the order. -/
theorem forall_support_iff {P : Γ → Prop} (hP : ∀ a b, P a → a ≤ b → P b)
    (f : HahnSeries Γ K) : (∀ g ∈ f.support, P g) ↔ f = 0 ∨ P f.order := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr (h _ (by
        rw [mem_support]; exact coeff_order_eq_zero.not.mpr hf))
  · rintro (rfl | h) g hg
    · simp at hg
    · exact hP _ _ h (order_le_of_coeff_ne_zero hg)

theorem order_mul' {f g : HahnSeries Γ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order + g.order :=
  order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg))

theorem order_inv' {f : HahnSeries Γ K} (hf : f ≠ 0) : f⁻¹.order = -f.order := by
  have := order_mul' K hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at this
  rw [eq_neg_iff_add_eq_zero, add_comm, ← this]

/-- The valuation ring `S = {f : every exponent is ≥ some h ∈ H}`. -/
def S : Subring (HahnSeries Γ K) where
  carrier := {f | ∀ g ∈ f.support, Nonneg g}
  mul_mem' {a b} ha hb g hg := by
    obtain ⟨x, hx, y, hy, rfl⟩ := support_mul_subset hg
    exact (ha x hx).add (hb y hy)
  one_mem' g hg := by
    rw [mem_support, coeff_one] at hg
    split_ifs at hg with h
    · exact ⟨0, zero_mem_H, h.ge⟩
    · exact absurd rfl hg
  add_mem' {a b} ha hb g hg := ((support_add_subset (x := a) b) hg).elim (ha g) (hb g)
  zero_mem' g hg := by simp at hg
  neg_mem' {a} ha g hg := ha g (by simpa using hg)

theorem mem_S {f : HahnSeries Γ K} : f ∈ S K ↔ ∀ g ∈ f.support, Nonneg g := Iff.rfl

/-- The maximal ideal `J = {f : every exponent is > H}`. -/
def J : Submodule (S K) (HahnSeries Γ K) where
  carrier := {f | ∀ g ∈ f.support, Pos g}
  add_mem' {a b} ha hb g hg := ((support_add_subset (x := a) b) hg).elim (ha g) (hb g)
  zero_mem' g hg := by simp at hg
  smul_mem' c f hf g hg := by
    rw [Subring.smul_def] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := support_mul_subset hg
    exact ((mem_S K).mp c.property x hx).add_pos (hf y hy)

theorem mem_J {f : HahnSeries Γ K} : f ∈ J K ↔ ∀ g ∈ f.support, Pos g := Iff.rfl

theorem mem_S_iff {f : HahnSeries Γ K} : f ∈ S K ↔ f = 0 ∨ Nonneg f.order :=
  forall_support_iff K (fun _ _ h hab => h.mono hab) f

theorem mem_J_iff {f : HahnSeries Γ K} : f ∈ J K ↔ f = 0 ∨ Pos f.order :=
  forall_support_iff K (fun _ _ h hab => h.mono hab) f

/-- `d e ∈ J` iff `ord d + g > H` for every exponent `g` of `e`. -/
theorem mul_mem_J_iff {d : HahnSeries Γ K} (hd : d ≠ 0) (e : HahnSeries Γ K) :
    d * e ∈ J K ↔ ∀ g ∈ e.support, Pos (d.order + g) := by
  constructor
  · intro h g hg
    have he : e ≠ 0 := by rintro rfl; simp at hg
    rcases (mem_J_iff K).mp h with h0 | hpos
    · exact absurd h0 (mul_ne_zero hd he)
    · rw [order_mul' K hd he] at hpos
      exact hpos.mono (by simpa using order_le_of_coeff_ne_zero hg)
  · intro h g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := support_mul_subset hg
    exact (h y hy).mono (by simpa using order_le_of_coeff_ne_zero hx)

/-- The ball `{f : d f - y ∈ J}` in coefficient form. -/
theorem mul_sub_mem_J_iff {d : HahnSeries Γ K} (hd : d ≠ 0) (y f : HahnSeries Γ K) :
    d * f - y ∈ J K ↔ ∀ g ∉ {g | Pos (d.order + g)}, f.coeff g = (y / d).coeff g := by
  have : d * f - y = d * (f - y / d) := by rw [mul_sub, mul_div_cancel₀ _ hd]
  rw [this, mul_mem_J_iff K hd]
  constructor
  · intro h g hg
    by_contra hne
    exact hg (h g (by rw [mem_support, coeff_sub]; exact sub_ne_zero.mpr hne))
  · intro h g hg
    by_contra hne
    exact (by rw [mem_support, coeff_sub] at hg; exact hg (sub_eq_zero.mpr (h g hne)))

theorem isUpperSet_pos (a : Γ) : IsUpperSet {g | Pos (a + g)} := fun _ _ hle h =>
  Pos.mono h (by simpa using hle)

theorem isUpperSet_nonneg : IsUpperSet {g : Γ | Nonneg g} := fun _ _ hle h => h.mono hle

theorem mem_S_iff_coeff {f : HahnSeries Γ K} :
    f ∈ S K ↔ ∀ g ∉ {g : Γ | Nonneg g}, f.coeff g = (0 : HahnSeries Γ K).coeff g := by
  rw [mem_S]
  constructor
  · intro h g hg
    by_contra hne
    exact hg (h g (by simpa using hne))
  · intro h g hg
    by_contra hne
    exact (by rw [mem_support] at hg; exact hg (by simpa using h g hne))

open Classical in
/-- The centre of the ball `{f : d f - y ∈ J}`. -/
noncomputable def ctr (d y : HahnSeries Γ K) : HahnSeries Γ K := if d = 0 then 0 else y / d

open Classical in
/-- The exponents left free by the ball `{f : d f - y ∈ J}`. -/
noncomputable def free (d : HahnSeries Γ K) : Set Γ :=
  if d = 0 then Set.univ else {g | Pos (d.order + g)}

theorem isUpperSet_free (d : HahnSeries Γ K) : IsUpperSet (free K d) := by
  unfold free; split_ifs
  · exact fun _ _ _ _ => Set.mem_univ _
  · exact isUpperSet_pos _

/-- When the ball is nonempty, membership is agreement with the centre off `free`. -/
theorem ball_iff {d y : HahnSeries Γ K} (hne : ∃ f₀, d * f₀ - y ∈ J K) (f : HahnSeries Γ K) :
    d * f - y ∈ J K ↔ ∀ g ∉ free K d, f.coeff g = (ctr K d y).coeff g := by
  by_cases hd : d = 0
  · obtain ⟨f₀, hf₀⟩ := hne
    simp only [free, ctr, hd, ite_true, Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, iff_true]
    simpa [hd] using hf₀
  · simp only [free, ctr, hd, ite_false]
    exact mul_sub_mem_J_iff K hd y f

theorem sph {ι : Type u} (d y : ι → HahnSeries Γ K)
    (h : ∀ i j, ∃ f, d i * f - y i ∈ J K ∧ d j * f - y j ∈ J K) :
    ∃ f, ∀ i, d i * f - y i ∈ J K := by
  have hne : ∀ i, ∃ f₀, d i * f₀ - y i ∈ J K := fun i => (h i i).imp fun _ hf => hf.1
  obtain ⟨f, hf⟩ := exists_forall_coeff_eq_of_pairwise (fun i => ctr K (d i) (y i))
    (fun i => free K (d i)) (fun i => isUpperSet_free K (d i)) (fun i j => by
      obtain ⟨f, hfi, hfj⟩ := h i j
      exact ⟨f, (ball_iff K (hne i) f).mp hfi, (ball_iff K (hne j) f).mp hfj⟩)
  exact ⟨f, fun i => (ball_iff K (hne i) f).mpr (hf i)⟩

theorem sphS {ι : Type u} (d y : ι → HahnSeries Γ K)
    (h : ∀ i j, ∃ f ∈ S K, d i * f - y i ∈ J K ∧ d j * f - y j ∈ J K) :
    ∃ f ∈ S K, ∀ i, d i * f - y i ∈ J K := by
  have hne : ∀ i, ∃ f₀, d i * f₀ - y i ∈ J K := fun i =>
    (h i i).imp fun _ hf => hf.2.1
  let c : Option ι → HahnSeries Γ K := fun o => o.elim 0 fun i => ctr K (d i) (y i)
  let U : Option ι → Set Γ := fun o => o.elim {g | Nonneg g} fun i => free K (d i)
  have hball : ∀ (o : Option ι) (f : HahnSeries Γ K), o.elim (f ∈ S K)
      (fun i => d i * f - y i ∈ J K) ↔ ∀ g ∉ U o, f.coeff g = (c o).coeff g := by
    rintro (_ | i) f
    · exact mem_S_iff_coeff K
    · exact ball_iff K (hne i) f
  obtain ⟨f, hf⟩ := exists_forall_coeff_eq_of_pairwise c U (by
      rintro (_ | i)
      · exact isUpperSet_nonneg
      · exact isUpperSet_free K (d i)) (fun o o' => by
      have key : ∀ o : Option ι, ∀ i, ∃ f, o.elim (f ∈ S K) (fun i => d i * f - y i ∈ J K) ∧
          d i * f - y i ∈ J K ∧ f ∈ S K := by
        rintro (_ | j) i
        · obtain ⟨f, hfS, hf, _⟩ := h i i; exact ⟨f, hfS, hf, hfS⟩
        · obtain ⟨f, hfS, hf, hf'⟩ := h j i; exact ⟨f, hf, hf', hfS⟩
      rcases o' with _ | i
      · rcases o with _ | j
        · exact ⟨0, (hball none 0).mp (S K).zero_mem, (hball none 0).mp (S K).zero_mem⟩
        · obtain ⟨f, hf1, hf2, hfS⟩ := key (some j) j
          exact ⟨f, (hball (some j) f).mp hf1, (hball none f).mp hfS⟩
      · obtain ⟨f, hf1, hf2, _⟩ := key o i
        exact ⟨f, (hball o f).mp hf1, (hball (some i) f).mp hf2⟩)
  exact ⟨f, (hball none f).mpr (hf none), fun i => (hball (some i) f).mpr (hf (some i))⟩

/-- The exponent `e₋₁`. -/
noncomputable def eNeg : Γ := toLex (Finsupp.single (-1) 1)

theorem pos_eNeg : Pos eNeg := by
  intro h hh
  rw [lt_iff]
  refine ⟨-1, fun j hj => ?_, ?_⟩
  · rw [hh j (by omega)]
    simp [eNeg, show (-1 : ℤ) ≠ j by omega]
  · rw [hh (-1) (by omega)]
    simp [eNeg]

theorem sh_eNeg_mem_H : sh 1 eNeg ∈ H := fun i hi => by
  rw [sh_apply]
  simp [eNeg, Finsupp.single_apply]
  omega

/-- **The Dubrovin data over `K((N))`.** -/
noncomputable def data : R_100365.Data (HahnSeries Γ K) where
  S := S K
  J := J K
  J_le f hf g hg := (hf g hg).nonneg
  one_notMem h := not_pos_of_mem_H zero_mem_H (h 0 (by simp))
  val f hf := by
    by_cases hn : Nonneg f.order
    · exact Or.inl ((mem_S_iff K).mpr (Or.inr hn))
    · refine Or.inr ((mem_J_iff K).mpr (Or.inr ?_))
      rw [order_inv' K hf]
      intro h hh
      have : f.order < -h := by
        by_contra hle
        exact hn ⟨-h, neg_mem_H hh, not_lt.mp hle⟩
      exact lt_neg_of_lt_neg this
  inv_mem f hS hJ := by
    have hf : f ≠ 0 := by rintro rfl; exact hJ (J K).zero_mem
    have hn : Nonneg f.order := ((mem_S_iff K).mp hS).resolve_left hf
    have hp : ¬ Pos f.order := fun hp => hJ ((mem_J_iff K).mpr (Or.inr hp))
    simp only [Pos, not_forall, not_lt] at hp
    obtain ⟨h, hh, hle⟩ := hp
    refine (mem_S_iff K).mpr (Or.inr ⟨-h, neg_mem_H hh, ?_⟩)
    rw [order_inv' K hf]
    exact neg_le_neg hle
  τ := τ K
  τ_mem f hf g hg := by
    obtain ⟨a, ha, rfl⟩ := support_τ_subset K f hg
    obtain ⟨h, hh, hle⟩ := hf a ha
    exact ⟨sh 1 h, sh_one_mem_H hh, (sh_le_iff 1 h a).mpr hle⟩
  x := single eNeg 1
  x_mem g hg := by
    rw [Set.eq_of_mem_singleton (support_single_subset hg)]
    exact pos_eNeg
  τx_notMem h := by
    rw [τ_single] at h
    exact not_pos_of_mem_H sh_eNeg_mem_H (h _ (by simp))
  sph := sph K
  sphS := sphS K

end R_100365

end DartLean
