module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.OreModT
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.OreLocalization.OreSet

@[expose] public noncomputable section

/-! # Cohn's embedding theorem, part 3: the rings `Sₙ = (C/tⁿC)_U`

`C = {ṽ ≥ 0} ⊆ R[t, t⁻¹]` (`rees v`), `Cₙ = C/tⁿC`, realised as the quotient by the ring
congruence `ṽ(a − b) ≥ n` (`levelCon`), `Uₙ` the image of `U = {ṽ = 0}`, and
`Sₙ = Uₙ⁻¹Cₙ` (`Lev v n`, Mathlib's left Ore localization; the Ore condition is `ore_level`).
Every element of `Sₙ` is a fraction `frac n c u` (`c ∈ C`, `u ∈ U`), which is `0` iff
`ṽ c ≥ n`, and a unit iff `ṽ c = 0` (for `n ≥ 1`); the image `t` of `t` is central.
The transition maps `Sₘ → Sₖ` (`k ≤ m`) are `lvMap`. (Cohn, *Skew Fields*, pp. 85–86.)

The hypotheses enter as `Fact` instances so that the Ore-set instance can be found.
-/

namespace DartLean.CohnEmbedding

universe u

open AddMonoidAlgebra OreLocalization

variable {R : Type u} [Ring R] (v : AddValuation R (WithTop ℤ))

theorem le_lval_mul_of_nonneg_left {a b : Lau R} {c : WithTop ℤ} (ha : 0 ≤ lval v a)
    (hb : c ≤ lval v b) : c ≤ lval v (a * b) :=
  le_trans (by simpa using add_le_add ha hb) (le_lval_mul a b)

theorem le_lval_mul_of_nonneg_right {a b : Lau R} {c : WithTop ℤ} (ha : c ≤ lval v a)
    (hb : 0 ≤ lval v b) : c ≤ lval v (a * b) :=
  le_trans (by simpa using add_le_add ha hb) (le_lval_mul a b)

/-- The ring `C = {ṽ ≥ 0}` of `ṽ`-integers of `R[t, t⁻¹]`. -/
def rees : Subring (Lau R) where
  carrier := {p | 0 ≤ lval v p}
  mul_mem' {a b} ha hb := le_lval_mul_of_nonneg_left v ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (min_le_lval_add v a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_rees {p : Lau R} : p ∈ rees v ↔ 0 ≤ lval v p := Iff.rfl

/-- The congruence `a ≡ b mod tⁿC`, i.e. `ṽ(a − b) ≥ n`. -/
def levelCon (n : ℕ) : RingCon (rees v) where
  r a b := (n : WithTop ℤ) ≤ lval v ((a : Lau R) - b)
  iseqv :=
    { refl := fun a => by simp
      symm := fun {a b} h => by rwa [lval_sub_comm]
      trans := fun {a b c} h1 h2 => by
        have := min_le_lval_add v ((a : Lau R) - b) ((b : Lau R) - c)
        rw [sub_add_sub_cancel] at this
        exact le_trans (le_min h1 h2) this }
  mul' := fun {w x y z} h1 h2 => by
    have e : ((w * y : rees v) : Lau R) - (x * z : rees v) =
        (w : Lau R) * ((y : Lau R) - z) + ((w : Lau R) - x) * z := by
      push_cast; noncomm_ring
    change (n : WithTop ℤ) ≤ lval v (((w * y : rees v) : Lau R) - (x * z : rees v))
    rw [e]
    exact le_trans (le_min (le_lval_mul_of_nonneg_left v w.property h2)
      (le_lval_mul_of_nonneg_right v h1 z.property)) (min_le_lval_add v _ _)
  add' := fun {w x y z} h1 h2 => by
    have e : ((w + y : rees v) : Lau R) - (x + z : rees v) =
        ((w : Lau R) - x) + ((y : Lau R) - z) := by
      push_cast; abel
    change (n : WithTop ℤ) ≤ lval v (((w + y : rees v) : Lau R) - (x + z : rees v))
    rw [e]
    exact le_trans (le_min h1 h2) (min_le_lval_add v _ _)

/-- `Cₙ = C/tⁿC`. -/
abbrev Cn (n : ℕ) := (levelCon v n).Quotient

/-- The quotient map `C → Cₙ`. -/
noncomputable abbrev mkC (n : ℕ) : rees v →+* Cn v n := (levelCon v n).mk'

theorem mkC_eq_iff {n : ℕ} {a b : rees v} :
    mkC v n a = mkC v n b ↔ (n : WithTop ℤ) ≤ lval v ((a : Lau R) - b) :=
  RingCon.eq _

theorem mkC_eq_zero_iff {n : ℕ} {a : rees v} :
    mkC v n a = 0 ↔ (n : WithTop ℤ) ≤ lval v (a : Lau R) := by
  rw [← map_zero (mkC v n), mkC_eq_iff]; simp

theorem mkC_surjective (n : ℕ) : Function.Surjective (mkC v n) := RingCon.mk'_surjective _

section Units

variable [hsepF : Fact (Separated v)]

/-- `U = {ṽ = 0}` inside `C`. -/
def Us : Submonoid (rees v) where
  carrier := {c | lval v (c : Lau R) = 0}
  mul_mem' {a b} ha hb := by
    change lval v ((a : Lau R) * b) = 0
    rw [lval_mul hsepF.out, ha, hb, add_zero]
  one_mem' := by change lval v (1 : Lau R) = 0; simp

theorem mem_Us {c : rees v} : c ∈ Us v ↔ lval v (c : Lau R) = 0 := Iff.rfl

/-- `Uₙ`, the image of `U` in `Cₙ`. -/
def Un (n : ℕ) : Submonoid (Cn v n) := (Us v).map (mkC v n)

theorem mkC_mem_Un (n : ℕ) (u : Us v) : mkC v n u ∈ Un v n :=
  Submonoid.mem_map_of_mem _ u.property

/-- Elements of `Uₙ` are left non-zero-divisors of `Cₙ`. -/
theorem Un_le_nonZeroDivisorsLeft (n : ℕ) : Un v n ≤ nonZeroDivisorsLeft (Cn v n) := by
  rintro _ ⟨u, hu, rfl⟩ y hy
  obtain ⟨y, rfl⟩ := mkC_surjective v n y
  rw [← map_mul, mkC_eq_zero_iff] at hy
  rw [mkC_eq_zero_iff]
  have : lval v ((u : Lau R) * y) = lval v (y : Lau R) := by
    rw [lval_mul hsepF.out, (mem_Us v).mp hu, zero_add]
  simpa [this] using hy

variable [hOreF : Fact (LeadingLeftOre v)]

theorem ore_exists (n : ℕ) (r : Cn v n) (s : Un v n) :
    ∃ (r' : Cn v n) (s' : Un v n), (s' : Cn v n) * r = r' * s := by
  obtain ⟨x, rfl⟩ := mkC_surjective v n r
  obtain ⟨s, hs⟩ := s
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨p, q, hp, hq, h⟩ := ore_level hsepF.out hOreF.out n x u x.property hu
  refine ⟨mkC v n ⟨q, hq⟩, ⟨mkC v n ⟨p, (mem_rees v).mpr hp.ge⟩,
    Submonoid.mem_map_of_mem _ (show (⟨p, _⟩ : rees v) ∈ Us v from hp)⟩, ?_⟩
  simp only
  rw [← map_mul, ← map_mul, mkC_eq_iff]
  exact h

noncomputable instance oreSetUn (n : ℕ) : OreSet (Un v n) :=
  (OreLocalization.nonempty_oreSet_iff.mpr ⟨fun r₁ r₂ s h => ⟨1, by
      have h' : (r₁ - r₂) * (s : Cn v n) = 0 := by rw [sub_mul, h, sub_self]
      obtain ⟨s, u, hu, rfl⟩ := s
      obtain ⟨y, hy⟩ := mkC_surjective v n (r₁ - r₂)
      rw [← hy, ← map_mul, mkC_eq_zero_iff] at h'
      have : (n : WithTop ℤ) ≤ lval v (y : Lau R) := by
        have e : lval v ((y : Lau R) * u) = lval v (y : Lau R) := by
          rw [lval_mul hsepF.out, (mem_Us v).mp hu, add_zero]
        simpa [e] using h'
      rw [← mkC_eq_zero_iff] at this
      rw [hy] at this
      simp [sub_eq_zero.mp this]⟩, ore_exists v n⟩).some

/-- `Sₙ = Uₙ⁻¹ Cₙ`. -/
abbrev Lev (n : ℕ) := OreLocalization (Un v n) (Cn v n)

/-- The fraction `u⁻¹ c` in `Sₙ`. -/
noncomputable def frac (n : ℕ) (c : rees v) (u : Us v) : Lev v n :=
  mkC v n c /ₒ ⟨mkC v n u, mkC_mem_Un v n u⟩

theorem frac_surjective (n : ℕ) (σ : Lev v n) : ∃ c u, σ = frac v n c u := by
  induction σ using OreLocalization.ind with
  | _ r s =>
    obtain ⟨c, rfl⟩ := mkC_surjective v n r
    obtain ⟨s, u, hu, rfl⟩ := s
    exact ⟨c, ⟨u, hu⟩, rfl⟩

theorem numeratorHom_injective (n : ℕ) :
    Function.Injective (numeratorHom : Cn v n → Lev v n) :=
  numeratorHom_inj (Un_le_nonZeroDivisorsLeft v n)

theorem frac_eq_zero_iff {n : ℕ} {c : rees v} {u : Us v} :
    frac v n c u = 0 ↔ (n : WithTop ℤ) ≤ lval v (c : Lau R) := by
  rw [← mkC_eq_zero_iff]
  constructor
  · intro h
    have h2 : (((⟨mkC v n u, mkC_mem_Un v n u⟩ : Un v n) : Cn v n) /ₒ (1 : Un v n)) *
        frac v n c u = 0 := by rw [h, mul_zero]
    rw [frac, OreLocalization.mul_cancel] at h2
    apply numeratorHom_injective v n
    simp only [numeratorHom_apply]
    rw [h2, zero_oreDiv']
  · intro h
    rw [frac, h, zero_oreDiv']

theorem frac_one_eq (n : ℕ) (c : rees v) :
    frac v n c 1 = numeratorHom (mkC v n c) := by
  rw [frac, numeratorHom_apply]; congr 1

theorem isUnit_frac {n : ℕ} {c : rees v} (hc : lval v (c : Lau R) = 0) (u : Us v) :
    IsUnit (frac v n c u) := by
  have e : frac v n c u =
      ((1 : Cn v n) /ₒ (⟨mkC v n u, mkC_mem_Un v n u⟩ : Un v n)) *
        ((mkC v n c) /ₒ (1 : Un v n)) := by
    rw [OreLocalization.one_div_mul, one_mul]; rfl
  rw [e]
  refine IsUnit.mul ?_ ?_
  · exact ⟨(numeratorUnit ⟨mkC v n u, mkC_mem_Un v n u⟩)⁻¹, rfl⟩
  · exact numerator_isUnit (⟨mkC v n c, mkC_mem_Un v n ⟨c, hc⟩⟩ : Un v n)

/-! ### Central elements -/

theorem numeratorHom_commute {A : Type*} [Ring A] {S : Submonoid A} [OreSet S] {a : A}
    (ha : ∀ b : A, a * b = b * a) (x : OreLocalization S A) :
    (numeratorHom a : OreLocalization S A) * x = x * numeratorHom a := by
  induction x using OreLocalization.ind with
  | _ r s =>
    rw [numeratorHom_apply, mul_div_one, oreDiv_mul_char a r 1 s a s (ha s).symm]
    simp [ha r]

/-- `t ∈ C`. -/
noncomputable def tC : rees v := ⟨tp 1, by
  rw [mem_rees, show (tp 1 : Lau R) = tp 1 * 1 by rw [mul_one], lval_tp_mul, lval_one]; simp⟩

omit hsepF hOreF in
theorem tC_central (n : ℕ) (b : Cn v n) : mkC v n (tC v) * b = b * mkC v n (tC v) := by
  obtain ⟨b, rfl⟩ := mkC_surjective v n b
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (tp_commute 1 (b : Lau R))

/-- The image of `t` in `Sₙ`. -/
noncomputable def tS (n : ℕ) : Lev v n := numeratorHom (mkC v n (tC v))

theorem tS_commute (n : ℕ) (x : Lev v n) : tS v n * x = x * tS v n :=
  numeratorHom_commute (tC_central v n) x

omit hsepF hOreF in
theorem coe_tC_pow (r : ℕ) : ((tC v ^ r : rees v) : Lau R) = tp r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Subring.coe_mul, ih]
    change (tp r : Lau R) * tp 1 = tp ↑(r + 1)
    rw [← tp_add]; push_cast; rfl

theorem tS_pow_mul_frac (n r : ℕ) (c : rees v) (u : Us v) :
    tS v n ^ r * frac v n c u = frac v n (tC v ^ r * c) u := by
  have hc : ∀ b : Cn v n, mkC v n (tC v ^ r) * b = b * mkC v n (tC v ^ r) := by
    intro b; rw [map_pow]; exact ((Commute.pow_left (tC_central v n b) r))
  rw [tS, ← map_pow, ← map_pow, frac, frac, numeratorHom_apply,
    oreDiv_mul_char _ _ 1 _ (mkC v n (tC v ^ r)) _ (hc _).symm, map_mul]
  simp

/-! ### Transition maps -/

/-- A ring hom between Ore localizations induced by a ring hom mapping one Ore set into the
other. -/
noncomputable def oreMap {A A' : Type*} [Ring A] [Ring A'] {S : Submonoid A} {S' : Submonoid A'}
    [OreSet S] [OreSet S'] (φ : A →+* A') (hφ : ∀ s ∈ S, φ s ∈ S') :
    OreLocalization S A →+* OreLocalization S' A' :=
  OreLocalization.universalHom ((numeratorRingHom).comp φ)
    { toFun := fun s => numeratorUnit ⟨φ s, hφ s s.property⟩
      map_one' := by ext; simpa [numeratorUnit] using OreLocalization.one_def.symm
      map_mul' := fun a b => by
        ext
        simp only [numeratorUnit, Units.val_mul, Submonoid.coe_mul, map_mul]
        rw [mul_div_one] }
    fun s => by simp [numeratorUnit]

theorem oreMap_oreDiv {A A' : Type*} [Ring A] [Ring A'] {S : Submonoid A} {S' : Submonoid A'}
    [OreSet S] [OreSet S'] (φ : A →+* A') (hφ : ∀ s ∈ S, φ s ∈ S') (r : A) (s : S) :
    oreMap φ hφ (r /ₒ s) = φ r /ₒ ⟨φ s, hφ s s.property⟩ := by
  rw [oreMap, universalHom_apply]
  change ((1 : A') /ₒ (⟨φ s, hφ s s.property⟩ : S')) * (φ r /ₒ (1 : S')) = _
  rw [OreLocalization.one_div_mul, one_mul]

omit hsepF hOreF in
theorem levelCon_le {k m : ℕ} (h : k ≤ m) : levelCon v m ≤ levelCon v k := by
  intro a b hab
  exact le_trans (by exact_mod_cast h) hab

/-- `Cₘ → Cₖ`. -/
noncomputable def cMap {k m : ℕ} (h : k ≤ m) : Cn v m →+* Cn v k :=
  RingCon.map _ _ (levelCon_le v h)

omit hsepF hOreF in
theorem cMap_mkC {k m : ℕ} (h : k ≤ m) (c : rees v) : cMap v h (mkC v m c) = mkC v k c := rfl

/-- `Sₘ → Sₖ` for `k ≤ m`. -/
noncomputable def lvMap {k m : ℕ} (h : k ≤ m) : Lev v m →+* Lev v k :=
  oreMap (cMap v h) (by
    rintro _ ⟨u, hu, rfl⟩
    exact mkC_mem_Un v k ⟨u, hu⟩)

theorem lvMap_frac {k m : ℕ} (h : k ≤ m) (c : rees v) (u : Us v) :
    lvMap v h (frac v m c u) = frac v k c u := by
  rw [lvMap, frac, oreMap_oreDiv]; rfl

theorem lvMap_comp {j k m : ℕ} (hjk : j ≤ k) (hkm : k ≤ m) (σ : Lev v m) :
    lvMap v hjk (lvMap v hkm σ) = lvMap v (hjk.trans hkm) σ := by
  obtain ⟨c, u, rfl⟩ := frac_surjective v m σ
  simp [lvMap_frac]

theorem lvMap_tS {k m : ℕ} (h : k ≤ m) : lvMap v h (tS v m) = tS v k := by
  rw [tS, numeratorHom_apply, lvMap, oreMap_oreDiv]
  rw [tS, numeratorHom_apply]; congr 1

/-! ### The basic facts about the levels -/

/-- `σ ∈ Sₘ` whose image in `S₁` is nonzero is a unit. -/
theorem isUnit_of_lvMap_one_ne_zero {m : ℕ} (hm : 1 ≤ m) {σ : Lev v m}
    (hσ : lvMap v hm σ ≠ 0) : IsUnit σ := by
  obtain ⟨c, u, rfl⟩ := frac_surjective v m σ
  rw [lvMap_frac, Ne, frac_eq_zero_iff] at hσ
  have h0 : lval v (c : Lau R) = 0 := by
    have := c.property
    rw [mem_rees] at this
    induction h : lval v (c : Lau R) using WithTop.recTopCoe with
    | top => rw [h] at hσ; exact absurd le_top hσ
    | coe z =>
      rw [h] at hσ this
      have h1 : (0 : ℤ) ≤ z := by exact_mod_cast this
      have h2 : z < 1 := by
        have := not_le.mp hσ
        exact_mod_cast this
      have : z = 0 := by omega
      rw [this]; rfl
  exact isUnit_frac v h0 u

/-- If `tʳ σ = 0` in `S_{n+r}`, then `σ` maps to `0` in `Sₙ`. -/
theorem lvMap_eq_zero_of_tS_pow_mul {n r : ℕ} {σ : Lev v (n + r)}
    (hσ : tS v (n + r) ^ r * σ = 0) : lvMap v (Nat.le_add_right n r) σ = 0 := by
  obtain ⟨c, u, rfl⟩ := frac_surjective v (n + r) σ
  rw [tS_pow_mul_frac, frac_eq_zero_iff] at hσ
  rw [lvMap_frac, frac_eq_zero_iff]
  rw [Subring.coe_mul, coe_tC_pow, lval_tp_mul] at hσ
  induction h : lval v (c : Lau R) using WithTop.recTopCoe with
  | top => exact le_top
  | coe z =>
    rw [h] at hσ
    have : ((n + r : ℕ) : ℤ) ≤ z + r := by exact_mod_cast hσ
    exact_mod_cast (show (n : ℤ) ≤ z by omega)

/-- `tʳ ≠ 0` in `S_{r+1}`. -/
theorem tS_pow_ne_zero (r : ℕ) : tS v (r + 1) ^ r ≠ 0 := by
  intro h
  have h1 : tS v (r + 1) ^ r * frac v (r + 1) 1 1 = 0 := by rw [h, zero_mul]
  rw [tS_pow_mul_frac, frac_eq_zero_iff, mul_one, coe_tC_pow] at h1
  rw [show (tp (r : ℤ) : Lau R) = tp r * 1 by rw [mul_one], lval_tp_mul, lval_one,
    zero_add] at h1
  have : ((r + 1 : ℕ) : ℤ) ≤ r := by exact_mod_cast h1
  omega

/-- A fraction `u⁻¹ c` with `ṽ c ≥ r` is `tʳ` times a fraction. -/
theorem exists_frac_eq_tS_pow_mul {n r : ℕ} {c : rees v} (hc : (r : WithTop ℤ) ≤ lval v (c : Lau R))
    (u : Us v) : ∃ c' : rees v, frac v n c u = tS v n ^ r * frac v n c' u := by
  have hc' : tp (-(r : ℤ)) * (c : Lau R) ∈ rees v := by
    rw [mem_rees, lval_tp_mul]
    induction h : lval v (c : Lau R) using WithTop.recTopCoe with
    | top => simp
    | coe z =>
      rw [h] at hc
      have : (r : ℤ) ≤ z := by exact_mod_cast hc
      rw [← WithTop.coe_add]; exact_mod_cast (show (0 : ℤ) ≤ z + -r by omega)
  refine ⟨⟨_, hc'⟩, ?_⟩
  rw [tS_pow_mul_frac]
  congr 1
  apply Subtype.ext
  change (c : Lau R) = ((tC v ^ r : rees v) : Lau R) * (tp (-(r : ℤ)) * (c : Lau R))
  rw [coe_tC_pow, ← mul_assoc, tp_mul_tp_neg, one_mul]

end Units

end DartLean.CohnEmbedding
