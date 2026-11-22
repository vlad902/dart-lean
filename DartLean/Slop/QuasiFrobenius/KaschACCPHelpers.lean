module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.Injectivity.NYTheorem422
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Kasch + ACCP on the other side ⟹ semiperfect + Kasch on the other side

Everything is stated in a ring `R` in the repo's left-handed language; the DaRT rules
(Kasch (R) ∧ CS (R) ∧ ACCP (L) ⟹ semiperfect ∧ Kasch (L), and its simple-socle variant) are the
case `R := Sᵐᵒᵖ`.  So here:

* `R` is **left Kasch**, elementwise (`Data.kasch`): every maximal left ideal is `l(k)` for a
  minimal left ideal `R k`;
* `R` has **ACC on principal right ideals**, elementwise (`Data.acc`);
* `1 = ∑ eᵢ` with `eᵢ` orthogonal primitive idempotents, and each `R eᵢ` contains **at most one
  minimal left ideal** (`Data.unif`; this holds when `R eᵢ` is uniform, e.g. `R` left CS, and when
  the left socle is simple).

**Conclusion** (`Data.isSemiperfectRing`, `Data.isLocalIdempotent`, `Data.P_81_right`): every
`eᵢ` is a local idempotent, every `R eᵢ` contains a minimal left ideal `R kᵢ`, `kᵢ J = 0`, `R` is
semiperfect and right Kasch.

Proof outline (all elementwise; `Kᵢ = R kᵢ`).
1. *Corner inverses* (`corner_inv`, the only use of ACCP): if `α ∈ eᵢReᵢ` and `kᵢα ≠ 0` then
   `kᵢβα = kᵢ` for some `β ∈ eᵢReᵢ`.  Write `kᵢ = c kᵢ α`; the chain `cⁿ kᵢ` satisfies
   `cⁿ kᵢ = cⁿ⁺¹ kᵢ α`, so ACCP gives `cⁿ⁺¹kᵢ = cⁿkᵢ d`, and `β = eᵢ d eᵢ` works.
2. `Tᵢ = {y | kᵢ R y eᵢ = 0}` is a maximal left ideal (`T_isMaximal`, by 1).
3. *Support* (`step4`): `kᵢ r eⱼ ≠ 0` puts a minimal left ideal in `R eⱼ` isomorphic to `Kᵢ`.
4. *Counting* (`Q1`, `Q2`): by left Kasch each `R ⧸ Tᵢ` is isomorphic to some `Kψ(i)`, and by 3
   the induced map on isomorphism classes of the `Kᵢ` is injective, hence bijective.
5. Consequently (`main_iso`): if `eⱼ z ∉ T` for a maximal `T`, then `R eⱼ` contains a minimal
   left ideal and `R ⧸ T ≅ R ⧸ Tⱼ`.  This gives the minimal left ideals, the locality of the
   corners (`one_sub_inv`, `isLocalIdempotent`) and `kᵢ J = 0` (`k_mul_jacobson`); right Kasch
   follows because every maximal right ideal `T` has a local `ε` with `1 - ε ∈ T` and
   `ε T ⊆ J`, and `R ε` receives a nonzero `w` with `w J = 0`.
-/

namespace KaschACCP

variable {R : Type u} [Ring R]

/-! ## Minimal left ideals, elementwise -/

theorem ne_zero_of_isAtom {x : R} (hx : IsAtom (Ideal.span ({x} : Set R))) : x ≠ 0 := by
  rintro rfl
  exact hx.1 (by simp)

/-- A nonzero image `x w` of a generator of a minimal left ideal generates a minimal left ideal. -/
theorem isAtom_mul {x w : R} (hx : IsAtom (Ideal.span ({x} : Set R))) (h : x * w ≠ 0) :
    IsAtom (Ideal.span ({x * w} : Set R)) := by
  refine MinInjKasch.isAtom_span_of_forall h fun y hy => ?_
  have hyx : y * x ≠ 0 := fun h0 => hy (by rw [← mul_assoc, h0, zero_mul])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (MinInjKasch.mem_span_of_isAtom hx (Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩) hyx)
  exact ⟨c, by rw [← mul_assoc, ← mul_assoc, mul_assoc c y, hc]⟩

/-- Right multiplication is injective on a minimal left ideal as soon as it is nonzero on one
nonzero element. -/
theorem mul_eq_zero_of_isAtom {x y c : R} (hx : IsAtom (Ideal.span ({x} : Set R)))
    (hy : y * x ≠ 0) (h : y * x * c = 0) : x * c = 0 := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
    (MinInjKasch.mem_span_of_isAtom hx (Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩) hy)
  rw [← hd, mul_assoc, h, mul_zero]

/-! ## Isomorphism of cyclic modules, elementwise

`Iso T T'` says `x + T ↦ x z + T'` is a well-defined injective map `R ⧸ T → R ⧸ T'` with
`z ∉ T'`; between simple modules this is an isomorphism. -/

/-- Elementwise isomorphism `R ⧸ T ≅ R ⧸ T'`. -/
def Iso (T T' : Ideal R) : Prop := ∃ z : R, z ∉ T' ∧ ∀ x : R, x ∈ T ↔ x * z ∈ T'

theorem Iso.refl {T : Ideal R} (hT : (1 : R) ∉ T) : Iso T T :=
  ⟨1, hT, fun x => by rw [mul_one]⟩

theorem Iso.trans {T T' T'' : Ideal R} (h : Iso T T') (h' : Iso T' T'') : Iso T T'' := by
  obtain ⟨z, hz, hzT⟩ := h
  obtain ⟨z', hz', hzT'⟩ := h'
  refine ⟨z * z', fun hm => hz ((hzT' z).mpr ?_), fun x => ?_⟩
  · exact hm
  · rw [hzT, hzT', mul_assoc]

theorem Iso.symm {T T' : Ideal R} (hT' : T'.IsMaximal) (h : Iso T T') : Iso T' T := by
  obtain ⟨z, hz, hzT⟩ := h
  have hsup : T' ⊔ Ideal.span {z} = ⊤ := by
    refine (hT'.out.2 _ (lt_of_le_of_ne le_sup_left fun heq => hz ?_))
    rw [heq]; exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self z)
  have h1 : (1 : R) ∈ T' ⊔ Ideal.span {z} := by rw [hsup]; trivial
  obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp h1
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  -- `y z ≡ 1 (mod T')`
  have hyz : ∀ x : R, x * (y * z) - x ∈ T' := by
    intro x
    have : x * (y * z) - x = -(x * t) := by
      rw [show y * z = 1 - t by rw [← hts]; abel]; noncomm_ring
    rw [this]; exact T'.neg_mem (T'.mul_mem_left x ht)
  refine ⟨y, fun hy => ?_, fun x => ?_⟩
  · have : y * z ∈ T' := (hzT y).mp hy
    have h1T : (1 : R) ∈ T' := by
      have := T'.sub_mem this (by simpa using hyz 1)
      simpa using this
    exact hT'.ne_top ((Ideal.eq_top_iff_one _).mpr h1T)
  · rw [hzT, mul_assoc]
    constructor
    · intro hx
      have := T'.add_mem hx (hyz x)
      rwa [add_sub_cancel] at this
    · intro hx
      have := T'.sub_mem hx (hyz x)
      rwa [sub_sub_cancel] at this

theorem Iso.mul_not_mem {T T' : Ideal R} (h : Iso T T') :
    ∃ z : R, ∀ x : R, x ∉ T → x * z ∉ T' := by
  obtain ⟨z, -, hzT⟩ := h
  exact ⟨z, fun x hx hxz => hx ((hzT x).mpr hxz)⟩

/-- `R x ≅ R y` as soon as `x w = c y` with `x w ≠ 0` (and `R x` simple). -/
theorem iso_of_mul {x w c y : R} (hx : IsAtom (Ideal.span ({x} : Set R))) (hw : x * w ≠ 0)
    (hc : x * w = c * y) : Iso (leftAnnihilator {x}) (leftAnnihilator {y}) := by
  refine ⟨c, fun hm => hw ?_, fun x' => ?_⟩
  · rw [hc]; simpa using hm
  · simp only [mem_leftAnnihilator_singleton]
    rw [mul_assoc, ← hc]
    refine ⟨fun h => by rw [← mul_assoc, h, zero_mul], fun h => ?_⟩
    by_contra h0
    exact hw (mul_eq_zero_of_isAtom hx h0 (by rw [mul_assoc]; exact h))

theorem iso_leftAnnihilator {T : Ideal R} {k : R} (hk : k ≠ 0) (hT : ∀ x, x * k = 0 ↔ x ∈ T) :
    Iso T (leftAnnihilator {k}) :=
  ⟨1, by simpa using hk, fun x => by simp [hT]⟩

/-! ## The data -/

/-- The hypotheses of the Kasch/ACCP theorem, in the left-handed (mirrored) form. -/
structure Data (R : Type u) [Ring R] where
  /-- number of summands -/
  n : ℕ
  /-- the primitive idempotents -/
  e : Fin n → R
  prim : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)
  ortho : ∀ i j, i ≠ j → e i * e j = 0
  sum : ∑ i, e i = 1
  /-- each `R eᵢ` contains at most one minimal left ideal -/
  unif : ∀ i (x y : R), x * e i = x → y * e i = y → IsAtom (Ideal.span ({x} : Set R)) →
    IsAtom (Ideal.span ({y} : Set R)) → x ∈ Ideal.span ({y} : Set R)
  /-- ACC on principal right ideals -/
  acc : ∀ f : ℕ → R, (∀ m, ∃ c, f m = f (m + 1) * c) → ∃ m c, f (m + 1) = f m * c
  /-- left Kasch -/
  kasch : ∀ T : Ideal R, T.IsMaximal →
    ∃ k : R, IsAtom (Ideal.span ({k} : Set R)) ∧ ∀ x, x * k = 0 ↔ x ∈ T

namespace Data

variable (D : Data R)

theorem idem (i) : IsIdempotentElem (D.e i) := (D.prim i).isIdempotentElem

theorem e_mul_e (i) : D.e i * D.e i = D.e i := (D.idem i).eq

/-- `R eᵢ` contains a minimal left ideal. -/
def HasK (i : Fin D.n) : Prop :=
  ∃ k : R, k * D.e i = k ∧ IsAtom (Ideal.span ({k} : Set R))

open Classical in
/-- A generator of the minimal left ideal of `R eᵢ` (or `0`). -/
noncomputable def k (i : Fin D.n) : R := if h : D.HasK i then h.choose else 0

theorem k_spec {i} (hi : D.HasK i) :
    D.k i * D.e i = D.k i ∧ IsAtom (Ideal.span ({D.k i} : Set R)) := by
  classical
  simp only [k, hi, ↓reduceDIte]
  exact hi.choose_spec

theorem k_mul_e {i} (hi : D.HasK i) : D.k i * D.e i = D.k i := (D.k_spec hi).1

theorem k_atom {i} (hi : D.HasK i) : IsAtom (Ideal.span ({D.k i} : Set R)) := (D.k_spec hi).2

theorem k_ne_zero {i} (hi : D.HasK i) : D.k i ≠ 0 := ne_zero_of_isAtom (D.k_atom hi)

/-- A minimal left ideal inside `R eⱼ` is the one generated by `kⱼ`. -/
theorem hasK_of {j} {x : R} (hx : IsAtom (Ideal.span ({x} : Set R))) (hxe : x * D.e j = x) :
    D.HasK j ∧ x ∈ Ideal.span ({D.k j} : Set R) ∧ D.k j ∈ Ideal.span ({x} : Set R) := by
  have hj : D.HasK j := ⟨x, hxe, hx⟩
  exact ⟨hj, D.unif j _ _ hxe (D.k_mul_e hj) hx (D.k_atom hj),
    D.unif j _ _ (D.k_mul_e hj) hxe (D.k_atom hj) hx⟩

/-- **Support** (step 4 of the proof outline). -/
theorem step4 {i j} (hi : D.HasK i) {r : R} (h : D.k i * r * D.e j ≠ 0) :
    D.HasK j ∧ (∃ c, D.k i * r * D.e j = c * D.k j) ∧
      ∃ c, D.k j = c * (D.k i * r * D.e j) := by
  have hat : IsAtom (Ideal.span ({D.k i * r * D.e j} : Set R)) := by
    rw [mul_assoc] at h ⊢; exact isAtom_mul (D.k_atom hi) h
  obtain ⟨hj, h1, h2⟩ := D.hasK_of hat (by rw [mul_assoc _ (D.e j), D.e_mul_e])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp h2
  exact ⟨hj, ⟨c, hc.symm⟩, ⟨c', hc'.symm⟩⟩

/-- `kᵢ r eᵢ ∈ R kᵢ`. -/
theorem mul_corner {i} (hi : D.HasK i) (r : R) : ∃ c, D.k i * r * D.e i = c * D.k i := by
  by_cases h : D.k i * r * D.e i = 0
  · exact ⟨0, by rw [h, zero_mul]⟩
  · exact (D.step4 hi h).2.1

/-! ## Step 1: corner inverses (the use of ACCP) -/

theorem corner_inv {i} (hi : D.HasK i) {α : R} (hae : α * D.e i = α)
    (hk : D.k i * α ≠ 0) :
    ∃ β, D.e i * β = β ∧ β * D.e i = β ∧ D.k i * (β * α) = D.k i := by
  -- `k = c (k α)`
  obtain ⟨c, hc⟩ : ∃ c, D.k i = c * (D.k i * α) := by
    have h' : D.k i * α * D.e i ≠ 0 := by rw [mul_assoc, hae]; exact hk
    obtain ⟨c, hc⟩ := (D.step4 hi h').2.2
    exact ⟨c, by rw [mul_assoc (D.k i) α (D.e i), hae] at hc; exact hc⟩
  set k := D.k i with hkdef
  set e := D.e i with hedef
  have hke : k * e = k := D.k_mul_e hi
  set f : ℕ → R := fun m => c ^ m * k with hf
  have hstep : ∀ m, f m = f (m + 1) * α := by
    intro m
    simp only [hf, pow_succ, mul_assoc]
    rw [← hc]
  obtain ⟨m, d, hd⟩ := D.acc f fun m => ⟨α, hstep m⟩
  have hf0 : ∀ m, f m ≠ 0 := by
    intro m
    induction m with
    | zero => simpa [hf] using D.k_ne_zero hi
    | succ m ih => exact fun h0 => ih (by rw [hstep m, h0, zero_mul])
  have hfe : ∀ m, f m * e = f m := fun m => by simp only [hf, mul_assoc, hke]
  refine ⟨e * d * e, by rw [← mul_assoc, ← mul_assoc, D.e_mul_e], by
    rw [mul_assoc, D.e_mul_e], ?_⟩
  -- `f (m+1) α β = f (m+1)`
  have hfix : f (m + 1) * (α * (e * d * e)) = f (m + 1) := by
    calc f (m + 1) * (α * (e * d * e)) = f (m + 1) * α * d * e := by
          rw [← mul_assoc α, ← mul_assoc α, hae]; simp only [mul_assoc]
      _ = f m * e * d * e := by rw [← hstep, hfe]
      _ = f (m + 1) := by rw [hfe, ← hd, hfe]
  have hkab : k * (α * (e * d * e)) = k := by
    have h0 : c ^ (m + 1) * k * (α * (e * d * e) - 1) = 0 := by
      rw [mul_sub, mul_one]
      change f (m + 1) * (α * (e * d * e)) - f (m + 1) = 0
      rw [hfix, sub_self]
    have := mul_eq_zero_of_isAtom (D.k_atom hi) (hf0 (m + 1)) h0
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this
  calc k * (e * d * e * α) = c * (k * α) * (e * d * e * α) := by rw [← hc]
    _ = c * (k * (α * (e * d * e))) * α := by simp only [mul_assoc]
    _ = k := by rw [hkab, mul_assoc, ← hc]

/-! ## Step 2: the maximal left ideals `Tᵢ` -/

/-- `Tᵢ = {y | kᵢ R y eᵢ = 0}`: the kernel of `R → R eᵢ ⧸ (top)`. -/
def T (i : Fin D.n) : Ideal R where
  carrier := {y | ∀ r : R, D.k i * r * y * D.e i = 0}
  zero_mem' r := by simp
  add_mem' {a b} ha hb r := by
    change D.k i * r * (a + b) * D.e i = 0
    rw [mul_add, add_mul, ha r, hb r, add_zero]
  smul_mem' c y hy r := by
    change D.k i * r * (c * y) * D.e i = 0
    have := hy (r * c)
    simp only [mul_assoc] at this ⊢
    exact this

theorem mem_T {i} {y : R} : y ∈ D.T i ↔ ∀ r : R, D.k i * r * y * D.e i = 0 := Iff.rfl

theorem e_not_mem_T {i} (hi : D.HasK i) : D.e i ∉ D.T i := fun h => by
  have := h 1
  rw [mul_one, mul_assoc, D.e_mul_e, D.k_mul_e hi] at this
  exact D.k_ne_zero hi this

theorem one_not_mem_T {i} (hi : D.HasK i) : (1 : R) ∉ D.T i := fun h =>
  D.e_not_mem_T hi (by simpa using (D.T i).mul_mem_left (D.e i) h)

theorem mul_one_sub_mem_T (i) (y : R) : y * (1 - D.e i) ∈ D.T i := fun r => by
  rw [mul_assoc (D.k i * r), mul_assoc y, sub_mul, one_mul, D.e_mul_e, sub_self, mul_zero,
    mul_zero]

/-- An element of `eᵢReᵢ` killing `kᵢ` maps `R` into `Tᵢ`. -/
theorem mul_mem_T {i} (hi : D.HasK i) {γ : R} (hγ : D.e i * γ = γ) (hk : D.k i * γ = 0)
    (w : R) : γ * w ∈ D.T i := fun r => by
  obtain ⟨c, hc⟩ := D.mul_corner hi r
  calc D.k i * r * (γ * w) * D.e i = D.k i * r * D.e i * γ * w * D.e i := by
        conv_lhs => rw [← hγ]
        simp only [mul_assoc]
    _ = 0 := by rw [hc, mul_assoc c, hk]; simp

theorem T_isMaximal {i} (hi : D.HasK i) : (D.T i).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨D.one_not_mem_T hi, fun I x hle hx hxI => ?_⟩
  simp only [mem_T, not_forall] at hx
  obtain ⟨r, hr⟩ := hx
  have he2 : D.e i * D.e i = D.e i := D.e_mul_e i
  have hke : D.k i * D.e i = D.k i := D.k_mul_e hi
  set e := D.e i
  set α := e * r * x * e with hα
  have hea : e * α = α := by simp only [hα, ← mul_assoc, he2]
  have hae : α * e = α := by simp only [hα, mul_assoc, he2]
  have hkα : D.k i * α ≠ 0 := by
    have : D.k i * α = D.k i * r * x * e := by
      simp only [hα, ← mul_assoc, hke]
    rw [this]; exact hr
  obtain ⟨β, hβe, hββ, hβ⟩ := D.corner_inv hi hae hkα
  -- `ι = βα - e ∈ Tᵢ`
  have hι : β * α - e ∈ D.T i := by
    have hγ : e * (β * α - e) = β * α - e := by
      rw [mul_sub, ← mul_assoc, hβe, D.e_mul_e]
    have := D.mul_mem_T hi hγ (by rw [mul_sub, hβ, D.k_mul_e hi, sub_self]) 1
    simpa using this
  have hmem : β * e * r * x - β * e * r * x * (1 - e) - (β * α - e) ∈ I :=
    I.sub_mem (I.sub_mem (I.mul_mem_left _ hxI) (hle (D.mul_one_sub_mem_T i _))) (hle hι)
  have hval : β * e * r * x - β * e * r * x * (1 - e) - (β * α - e) = e := by
    simp only [hα]; noncomm_ring
  have heI : e ∈ I := hval ▸ hmem
  have := I.add_mem heI (hle (by simpa using D.mul_one_sub_mem_T i 1))
  rwa [add_sub_cancel] at this

/-! ## Step 3: counting -/

/-- The indices whose `R eᵢ` has a minimal left ideal. -/
abbrev Q := {i : Fin D.n // D.HasK i}

/-- The left annihilator of `kᵢ` (so `R ⧸ L i ≅ R kᵢ`). -/
noncomputable def L (i : Fin D.n) : Ideal R := leftAnnihilator {D.k i}

theorem L_isMaximal {i} (hi : D.HasK i) : (D.L i).IsMaximal :=
  MinInjKasch.isMaximal_leftAnnihilator_of_isAtom (D.k_atom hi)

/-- Every simple module `R ⧸ T` is isomorphic to some `R kₗ`. -/
theorem exists_iso_L {T : Ideal R} (hT : T.IsMaximal) : ∃ l : D.Q, Iso T (D.L l) := by
  obtain ⟨k', hk', hT'⟩ := D.kasch T hT
  have hk0 := ne_zero_of_isAtom hk'
  obtain ⟨l, hl⟩ : ∃ l, k' * D.e l ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hk0
    rw [← mul_one k', ← D.sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun l _ => hno l
  obtain ⟨hlK, hmem, -⟩ := D.hasK_of (isAtom_mul hk' hl) (by rw [mul_assoc, D.e_mul_e])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨⟨l, hlK⟩, (iso_leftAnnihilator hk0 hT').trans (iso_of_mul hk' hl hc.symm)⟩

/-- The isomorphism relation on the `R kᵢ`. -/
def setoid : Setoid D.Q where
  r i j := Iso (D.L i) (D.L j)
  iseqv := ⟨fun i => Iso.refl fun h => (D.L_isMaximal i.property).ne_top ((Ideal.eq_top_iff_one _).mpr h),
    fun {_ j} h => h.symm (D.L_isMaximal j.property),
    fun h h' => h.trans h'⟩

/-- `ψ i`: an index with `R ⧸ Tᵢ ≅ R kψ(i)`. -/
noncomputable def ψ (i : D.Q) : D.Q := (D.exists_iso_L (D.T_isMaximal i.property)).choose

theorem iso_ψ (i : D.Q) : Iso (D.T i) (D.L (D.ψ i)) :=
  (D.exists_iso_L (D.T_isMaximal i.property)).choose_spec

/-- From `kᵢ r eⱼ ≠ 0`: `R kᵢ ≅ R kⱼ`. -/
theorem iso_L_of_ne {i j} (hi : D.HasK i) {r : R} (h : D.k i * r * D.e j ≠ 0) :
    D.HasK j ∧ Iso (D.L i) (D.L j) := by
  obtain ⟨hj, ⟨c, hc⟩, -⟩ := D.step4 hi h
  refine ⟨hj, iso_of_mul (D.k_atom hi) (w := r * D.e j) (c := c) ?_ ?_⟩
  · rwa [← mul_assoc]
  · rw [← mul_assoc]; exact hc

/-- If `R ⧸ T ≅ R ⧸ Tᵢ` and `eⱼ z ∉ T` then `kᵢ r eⱼ ≠ 0` for some `r`. -/
theorem exists_ne_of_iso {T : Ideal R} {i j} (h : Iso T (D.T i)) {z : R} (hz : D.e j * z ∉ T) :
    ∃ r, D.k i * r * D.e j ≠ 0 := by
  obtain ⟨z', hz'⟩ := h.mul_not_mem
  have := hz' _ hz
  simp only [mem_T, not_forall] at this
  obtain ⟨r, hr⟩ := this
  refine ⟨r, fun h0 => hr ?_⟩
  rw [show D.k i * r * (D.e j * z * z') * D.e i = D.k i * r * D.e j * (z * z' * D.e i) by
    simp only [mul_assoc], h0, zero_mul]

/-- `R ⧸ Tᵢ ≅ R ⧸ Tᵢ'` whenever `R kψ(i) ≅ R kψ(i')`. -/
theorem iso_T_of (i i' : D.Q) (h : Iso (D.L (D.ψ i)) (D.L (D.ψ i'))) :
    Iso (D.T i) (D.T i') :=
  ((D.iso_ψ i).trans h).trans ((D.iso_ψ i').symm (D.L_isMaximal (D.ψ i').property))

/-- **The injectivity in the counting**: `ψ i ≈ ψ i' ⟹ i ≈ i'`. -/
theorem rel_of_ψ (i i' : D.Q) (h : Iso (D.L (D.ψ i)) (D.L (D.ψ i'))) :
    Iso (D.L i) (D.L i') := by
  obtain ⟨r, hr⟩ := D.exists_ne_of_iso (D.iso_T_of i i' h) (z := 1)
    (by rw [mul_one]; exact D.e_not_mem_T i.property)
  exact ((D.iso_L_of_ne i'.property hr).2).symm (D.L_isMaximal i.property)

/-- The map on isomorphism classes induced by `ψ`. -/
noncomputable def tψ : Quotient D.setoid → Quotient D.setoid :=
  fun q => Quotient.mk D.setoid (D.ψ q.out)

theorem tψ_injective : Function.Injective D.tψ := by
  intro q q' h
  have h1 : D.setoid (D.ψ q.out) (D.ψ q'.out) := Quotient.exact h
  have h2 : D.setoid q.out q'.out := D.rel_of_ψ _ _ h1
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  exact Quotient.sound h2

theorem tψ_surjective : Function.Surjective D.tψ :=
  Finite.surjective_of_injective D.tψ_injective

/-- **Q2**: every `R kⱼ` is isomorphic to some `R kψ(i)`. -/
theorem Q2 (j : D.Q) : ∃ i : D.Q, Iso (D.L (D.ψ i)) (D.L j) := by
  obtain ⟨q, hq⟩ := D.tψ_surjective (Quotient.mk D.setoid j)
  exact ⟨q.out, Quotient.exact hq⟩

/-- **Q1**: `i ≈ i' ⟹ ψ i ≈ ψ i'`. -/
theorem Q1 {i i' : D.Q} (h : Iso (D.L i) (D.L i')) : Iso (D.L (D.ψ i)) (D.L (D.ψ i')) := by
  obtain ⟨q, hq⟩ := D.tψ_surjective (Quotient.mk D.setoid (D.ψ i))
  obtain ⟨q', hq'⟩ := D.tψ_surjective (Quotient.mk D.setoid (D.ψ i'))
  have hq1 : Iso (D.L (D.ψ q.out)) (D.L (D.ψ i)) := Quotient.exact hq
  have hq1' : Iso (D.L (D.ψ q'.out)) (D.L (D.ψ i')) := Quotient.exact hq'
  have h1 : Iso (D.L q.out) (D.L i) := D.rel_of_ψ _ _ hq1
  have h2 : Iso (D.L q'.out) (D.L i') := D.rel_of_ψ _ _ hq1'
  have h12 : D.setoid q.out q'.out := (h1.trans h).trans (h2.symm (D.L_isMaximal i'.property))
  have hqq : q = q' := by
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']; exact Quotient.sound h12
  subst hqq
  exact (hq1.symm (D.L_isMaximal (D.ψ i).property)).trans hq1'

/-- Like `exists_ne_of_iso`, keeping the tail: `kᵢ r eⱼ w eᵢ ≠ 0`. -/
theorem exists_ne_of_iso' {T : Ideal R} {i j} (h : Iso T (D.T i)) {z : R} (hz : D.e j * z ∉ T) :
    ∃ r w, D.k i * r * D.e j * w * D.e i ≠ 0 := by
  obtain ⟨z', hz'⟩ := h.mul_not_mem
  have := hz' _ hz
  simp only [mem_T, not_forall] at this
  obtain ⟨r, hr⟩ := this
  exact ⟨r, z * z', by simpa only [mul_assoc] using hr⟩

/-! ## Step 4: consequences of the counting -/

/-- **(ii)**: if `eⱼ` does not kill the simple module `R ⧸ T`, then `R eⱼ` has a minimal left
ideal and `R ⧸ T ≅ R ⧸ Tⱼ`. -/
theorem main_iso {T : Ideal R} (hT : T.IsMaximal) {j} {z : R} (h : D.e j * z ∉ T) :
    ∃ _ : D.HasK j, Iso T (D.T j) := by
  obtain ⟨l, hl⟩ := D.exists_iso_L hT
  obtain ⟨i, hi⟩ := D.Q2 l
  have hTi : Iso T (D.T i) :=
    (hl.trans (hi.symm (D.L_isMaximal l.property))).trans ((D.iso_ψ i).symm (D.L_isMaximal (D.ψ i).property))
  obtain ⟨r, hr⟩ := D.exists_ne_of_iso hTi h
  obtain ⟨hj, hij⟩ := D.iso_L_of_ne i.property hr
  exact ⟨hj, hTi.trans (D.iso_T_of i ⟨j, hj⟩ (D.Q1 (i' := ⟨j, hj⟩) hij))⟩

/-- **Every `R eⱼ` contains a minimal left ideal** (step 7 of the proof outline). -/
theorem hasK (j : Fin D.n) : D.HasK j := by
  have he : D.e j ∉ Ring.jacobson R := fun h =>
    (D.prim j).ne_zero (eq_zero_of_isIdempotentElem_of_mem_jacobson (D.idem j) h)
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at he
  push Not at he
  obtain ⟨T, hTmax, hjT⟩ := he
  exact (D.main_iso hTmax (z := 1) (by rwa [mul_one])).1

/-- **(★)**: an element of `eᵢReᵢ` killing `kᵢ` has `eᵢ - γ` left invertible in the corner. -/
theorem one_sub_inv (i : Fin D.n) {γ : R} (hγe : D.e i * γ = γ) (hγe' : γ * D.e i = γ)
    (hk : D.k i * γ = 0) :
    ∃ b, D.e i * b = b ∧ b * D.e i = b ∧ b * (D.e i - γ) = D.e i := by
  have hi := D.hasK i
  have hee := D.e_mul_e i
  by_cases h1 : (1 : R) ∈ Ideal.span {D.e i - γ} ⊔ Ideal.span {1 - D.e i}
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have h2 : a * (D.e i - γ) = D.e i := by
      have := congrArg (· * D.e i) huv
      simp only [add_mul, mul_assoc, sub_mul, one_mul, hee, hγe', sub_self, mul_zero,
        add_zero] at this
      exact this
    refine ⟨D.e i * a * D.e i, by rw [← mul_assoc, ← mul_assoc, hee], by
      rw [mul_assoc, hee], ?_⟩
    rw [mul_assoc, show D.e i * (D.e i - γ) = D.e i - γ by rw [mul_sub, hee, hγe], mul_assoc,
      h2, hee]
  · obtain ⟨T, hT, hle⟩ := Ideal.exists_le_maximal
      (Ideal.span {D.e i - γ} ⊔ Ideal.span {1 - D.e i}) (fun htop => h1 (by rw [htop]; trivial))
    have heT : D.e i ∉ T := fun he => by
      have h1e : 1 - D.e i ∈ T :=
        hle (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
      have := T.add_mem he h1e
      rw [add_sub_cancel] at this
      exact hT.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    obtain ⟨-, z, -, hz⟩ := D.main_iso hT (j := i) (z := 1) (by rwa [mul_one])
    have h1' : (D.e i - γ) * z ∈ D.T i :=
      (hz _).mp (hle (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)))
    have h2' : γ * z ∈ D.T i := D.mul_mem_T hi hγe hk z
    have h3 : D.e i * z ∈ D.T i := by
      have := (D.T i).add_mem h1' h2'
      rwa [sub_mul, sub_add_cancel] at this
    exact (heT ((hz _).mpr h3)).elim

/-- **Every `eᵢ` is a local idempotent** (step 8 of the proof outline). -/
theorem isLocalIdempotent (i : Fin D.n) : IsLocalIdempotent (D.e i) := by
  have hi := D.hasK i
  have hee := D.e_mul_e i
  refine isLocalIdempotent_of_leftInv_dichotomy (D.idem i) (D.prim i).ne_zero fun a hea hae => ?_
  by_cases hka : D.k i * a = 0
  · exact Or.inr (D.one_sub_inv i hea hae hka)
  · obtain ⟨β, hβe, hββ, hβ⟩ := D.corner_inv hi hae hka
    obtain ⟨b, hb1, hb2, hb⟩ := D.one_sub_inv i (γ := D.e i - β * a)
      (by rw [mul_sub, hee, ← mul_assoc, hβe])
      (by rw [sub_mul, hee, mul_assoc, hae])
      (by rw [mul_sub, hβ, D.k_mul_e hi, sub_self])
    rw [sub_sub_cancel] at hb
    exact Or.inl ⟨b * β, by rw [← mul_assoc, hb1], by rw [mul_assoc, hββ], by
      rw [mul_assoc, hb]⟩

/-- `R` is semiperfect. -/
theorem isSemiperfectRing (D : Data R) : IsSemiperfectRing R := by
  refine isSemiperfectRing_of_sum_local (l := List.ofFn D.e) (fun a ha => ?_) ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact Or.inr (D.isLocalIdempotent i)
  · rw [List.sum_ofFn]; exact D.sum

/-- `kᵢ J = 0`. -/
theorem k_mul_jacobson (i : Fin D.n) {x : R} (hx : x ∈ Ring.jacobson R) : D.k i * x = 0 := by
  have hi := D.hasK i
  rw [← mul_one (D.k i * x), ← D.sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  obtain ⟨hl, hil⟩ := D.iso_L_of_ne hi hne
  have hTT : Iso (D.T l) (D.T i) :=
    (D.iso_T_of ⟨i, hi⟩ ⟨l, hl⟩ (D.Q1 (i := ⟨i, hi⟩) (i' := ⟨l, hl⟩) hil)).symm (D.T_isMaximal hl)
  obtain ⟨r, w, hrw⟩ := D.exists_ne_of_iso' hTT (z := 1)
    (by rw [mul_one]; exact D.e_not_mem_T hl)
  have hr : D.k i * r * D.e l ≠ 0 := fun h0 => hrw (by rw [h0]; simp)
  obtain ⟨c, hc⟩ := (D.step4 hi hr).2.1
  have hlw : D.k l * w * D.e i ≠ 0 := fun h0 => hrw (by
    rw [hc, show c * D.k l * w * D.e i = c * (D.k l * w * D.e i) by simp only [mul_assoc], h0,
      mul_zero])
  obtain ⟨c', hc'⟩ := (D.step4 hl hlw).2.2
  have hJT : w * D.e i * x ∈ D.T l :=
    @Ring.jacobson_le_of_isMaximal _ _ _ (D.T_isMaximal hl) _ ((Ring.jacobson R).mul_mem_left _ hx)
  apply hne
  have := hJT 1
  rw [hc', show c' * (D.k l * w * D.e i) * x * D.e l =
    c' * (D.k l * 1 * (w * D.e i * x) * D.e l) by simp only [mul_one, mul_assoc], this, mul_zero]

/-- Every local idempotent `f` admits `0 ≠ w ∈ R f` with `w J = 0`. -/
theorem exists_mul_jacobson_eq_zero (D : Data R) {f : R} (hf : IsLocalIdempotent f) :
    ∃ w : R, w ≠ 0 ∧ w * f = w ∧ ∀ x ∈ Ring.jacobson R, w * x = 0 := by
  have hff : f * f = f := hf.isIdempotentElem.eq
  obtain ⟨i, hi⟩ : ∃ i, f * D.e i * f ∉ Ring.jacobson R := by
    by_contra hno
    push Not at hno
    apply hf.not_mem_jacobson
    have : f = ∑ i, f * D.e i * f := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, D.sum, mul_one, hff]
    rw [this]
    exact Ideal.sum_mem _ fun i _ => hno i
  have hee := D.e_mul_e i
  rcases hf.mem_jacobson_or_isUnit (f * D.e i * f) (by rw [← mul_assoc, ← mul_assoc, hff])
      (by rw [mul_assoc, hff]) with hJ | ⟨b, hfb, hbf, -, hba⟩
  · exact absurd hJ hi
  set u := b * D.e i
  set v := D.e i * f
  have huv : u * v = f := by
    calc u * v = b * f * D.e i * f := by
          simp only [u, v, mul_assoc, ← mul_assoc (D.e i) (D.e i), hee]
          rw [← mul_assoc b f, hbf]
      _ = f := by simp only [mul_assoc] at hba ⊢; exact hba
  set g := v * u
  have hg : IsIdempotentElem g := by
    change v * u * (v * u) = v * u
    rw [mul_assoc, ← mul_assoc u, huv, ← mul_assoc, show v * f = v by
      simp only [v, mul_assoc, hff]]
  have hgi : D.e i * g = g := by simp only [g, v, ← mul_assoc, hee]
  have hig : g * D.e i = g := by simp only [g, u, mul_assoc, hee]
  have hg0 : g ≠ 0 := fun h0 => hf.ne_zero (by
    rw [← hff, ← huv, show u * v * (u * v) = u * g * v by simp only [g, mul_assoc], h0]
    simp)
  have hgeq : g = D.e i :=
    ((TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq.mp (D.prim i)).2.2 g hg hgi hig).resolve_left
      hg0
  have hi' := D.hasK i
  refine ⟨D.k i * v, fun h0 => D.k_ne_zero hi' ?_, ?_, fun x hx => ?_⟩
  · rw [← D.k_mul_e hi', ← hgeq]
    change D.k i * (v * u) = 0
    rw [← mul_assoc, h0, zero_mul]
  · simp only [v, mul_assoc, hff]
  · rw [mul_assoc]
    exact D.k_mul_jacobson i ((Ring.jacobson R).mul_mem_left _ hx)

/-- `R` is right Kasch. -/
theorem P_81_right (D : Data R) : P_81.right R := by
  refine p81_left_of_forall_isMaximal_ann (R := Rᵐᵒᵖ) fun T hT => ?_
  obtain ⟨ε, hε, h1ε, hJε⟩ := ContKasch.exists_local_of_isMaximal
    (isSemiperfectRing_op D.isSemiperfectRing) hT
  have hf : IsLocalIdempotent ε.unop := NY422.isLocalIdempotent_unop hε
  obtain ⟨w, hw0, hwf, hwJ⟩ := D.exists_mul_jacobson_eq_zero hf
  refine ⟨op w, fun h => hw0 (op_injective (h.trans op_zero.symm)), fun x hx => ?_⟩
  have hxε : x * ε ∈ T := by
    have := T.sub_mem hx (T.mul_mem_left x h1ε)
    rwa [mul_sub, mul_one, sub_sub_cancel] at this
  have hJ' : ε.unop * x.unop ∈ Ring.jacobson R :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by
      rw [op_mul, op_unop, op_unop]; exact hJε x hxε)
  apply MulOpposite.unop_injective
  rw [unop_mul, unop_op, unop_zero, ← hwf, mul_assoc, hwJ _ hJ']

end Data

/-! ## Building the data -/

/-- At most one minimal left ideal inside `R f`, for every primitive idempotent `f`. -/
def UniqueAtom (R : Type u) [Ring R] : Prop :=
  ∀ f : R, TauCeti.IsPrimitiveIdempotent f → ∀ x y : R, x * f = x → y * f = y →
    IsAtom (Ideal.span ({x} : Set R)) → IsAtom (Ideal.span ({y} : Set R)) →
      x ∈ Ideal.span ({y} : Set R)

/-- The hypotheses of `isSemiperfectRing_and_P_81_right` produce the data. -/
theorem nonempty_data (h81 : P_81.left R)
    (hacc : ∀ f : ℕ → R, (∀ m, ∃ c, f m = f (m + 1) * c) → ∃ m c, f (m + 1) = f m * c)
    (h39 : P_39 R) (hU : UniqueAtom R) : Nonempty (Data R) := by
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one (R := R) h39
  refine ⟨Data.mk l.length l.get (fun i => hprim _ (List.get_mem l i)) (fun i j hij => ?_) ?_
    (fun i => hU _ (hprim _ (List.get_mem l i))) hacc
    (fun T hT => MinInjKasch.exists_kasch_elem h81 hT)⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (List.pairwise_iff_get.mp hpw i j h).1
    · exact (List.pairwise_iff_get.mp hpw j i h).2
  · rw [← hsum, ← List.sum_ofFn, List.ofFn_get]

/-- **Kasch/ACCP theorem**, left-handed: left Kasch + ACC on principal right ideals + unique
minimal left ideal in each indecomposable `R f` ⟹ semiperfect and right Kasch. -/
theorem isSemiperfectRing_and_P_81_right (h81 : P_81.left R)
    (hacc : ∀ f : ℕ → R, (∀ m, ∃ c, f m = f (m + 1) * c) → ∃ m c, f (m + 1) = f m * c)
    (h39 : P_39 R) (hU : UniqueAtom R) : IsSemiperfectRing R ∧ P_81.right R := by
  obtain ⟨D⟩ := nonempty_data h81 hacc h39 hU
  exact ⟨D.isSemiperfectRing, D.P_81_right⟩

theorem uniqueAtom_of_isCSRing (hcs : IsCSRing R) : UniqueAtom R := by
  intro f hf x y hx hy hxa hya
  have hfi := hf.isIdempotentElem
  have hle : ∀ z : R, z * f = z → Ideal.span ({z} : Set R) ≤ Ideal.span {f} := fun z hz =>
    Ideal.span_singleton_le_iff_mem _ |>.mpr ((TauCeti.mem_span_singleton_iff_mul_eq_self hfi).mpr hz)
  have hne := CSOrthFinite.inf_ne_bot_of_le_span hcs hf (hle x hx) (hle y hy) hxa.1 hya.1
  have h1 : Ideal.span ({x} : Set R) ⊓ Ideal.span {y} = Ideal.span {x} :=
    (hxa.le_iff.mp inf_le_left).resolve_left hne
  rw [← Ideal.span_singleton_le_iff_mem, ← h1]
  exact inf_le_right

/-- With a simple left socle there is at most one minimal left ideal at all. -/
theorem mem_span_of_P_98 (h98 : P_98.left R) {x y : R}
    (hxa : IsAtom (Ideal.span ({x} : Set R))) (hya : IsAtom (Ideal.span ({y} : Set R))) :
    x ∈ Ideal.span ({y} : Set R) := by
  have hsoc : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp h98
  have key : ∀ z : R, IsAtom (Ideal.span ({z} : Set R)) → Ideal.span ({z} : Set R) = Ring.socle R :=
    fun z hz => (hsoc.le_iff.mp (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hz))).resolve_left
      hz.1
  rw [← Ideal.span_singleton_le_iff_mem, key x hxa, key y hya]

theorem uniqueAtom_of_P_98 (h98 : P_98.left R) : UniqueAtom R :=
  fun _ _ _ _ _ _ hxa hya => mem_span_of_P_98 h98 hxa hya

/-- **R2, left-handed core**: left Kasch + simple left socle + ACC on principal right ideals ⟹
local. -/
theorem isLocalRing_of_P_98 (h81 : P_81.left R) (h98 : P_98.left R)
    (hacc : ∀ f : ℕ → R, (∀ m, ∃ c, f m = f (m + 1) * c) → ∃ m c, f (m + 1) = f m * c)
    (h39 : P_39 R) : IsLocalRing R := by
  obtain ⟨D⟩ := nonempty_data h81 hacc h39 (uniqueAtom_of_P_98 h98)
  have hsub : ∀ i j : Fin D.n, i = j := by
    intro i j
    by_contra hij
    have hi := D.hasK i
    have hj := D.hasK j
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
      (mem_span_of_P_98 h98 (D.k_atom hi) (D.k_atom hj))
    apply D.k_ne_zero hi
    rw [← D.k_mul_e hi, ← ha, ← D.k_mul_e hj, mul_assoc, mul_assoc, D.ortho j i (Ne.symm hij),
      mul_zero, mul_zero]
  have hnt : Nontrivial R := by
    have hsoc : Ring.socle R ≠ ⊥ := (isSimpleModule_iff_isAtom.mp h98).1
    obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc
    exact nontrivial_of_ne x 0 hx
  have hne : Nonempty (Fin D.n) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have := D.sum
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨i₀⟩ := hne
  have he1 : D.e i₀ = 1 := by
    rw [← D.sum, Finset.sum_eq_single i₀ (fun j _ hj => absurd (hsub j i₀) hj) (by simp)]
  have hloc := D.isLocalIdempotent i₀
  rw [he1] at hloc
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hloc.mem_jacobson_or_isUnit a (one_mul a) (mul_one a) with hJ | ⟨b, -, -, hab, hba⟩
  · right
    obtain ⟨b, -, -, hb1, hb2⟩ :=
      exists_corner_inv_sub_of_mem_jacobson (e := (1 : R)) IsIdempotentElem.one (one_mul a)
        (mul_one a) hJ
    exact ⟨⟨1 - a, b, hb1, hb2⟩, rfl⟩
  · exact Or.inl ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- `IsSemiperfectRing ⟹ P_25`. -/
theorem P_25_of_isSemiperfectRing (h : IsSemiperfectRing R) : P_25 R := by
  have hart := isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp h.1
  exact ⟨hart, P25.liftRad_iff.mpr fun x hx => by
    obtain ⟨e, he, hex⟩ := h.2 x hx
    exact ⟨e, he.eq, hex⟩⟩

end KaschACCP

end DartLean
