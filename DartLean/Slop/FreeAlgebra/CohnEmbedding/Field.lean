module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.Levels

@[expose] public noncomputable section

/-! # Cohn's embedding theorem, part 4: the limit `S = lim Sₙ` and the skew field `D`

`S = lim Sₙ` (`LimS`) is a local domain in which every nonzero element is `tʳ ε` with `ε` a unit
(`exists_eq_tT_pow_mul_unit`; Cohn, *Skew Fields* Lemma 2.6.4). Hence `S` is a (two-sided) Ore
domain and its Ore localization `D = S[S⁰⁻¹]` (`= S[t⁻¹]`) is a skew field (`CohnFieldL`),
into which `R` embeds by `x ↦ (x tᴺ) t⁻ᴺ` (`embedL`, `embedL_injective`).

Everything is left-handed (hypothesis `LeadingLeftOre`); `CohnEmbedding.lean` mirrors it.
-/

namespace DartLean.CohnEmbedding

universe u

open AddMonoidAlgebra OreLocalization

variable {R : Type u} [Ring R] (v : AddValuation R (WithTop ℤ))
variable [hsepF : Fact (Separated v)] [hOreF : Fact (LeadingLeftOre v)]

/-- `S = lim Sₙ`, as the subring of compatible families. -/
def limS : Subring (∀ n, Lev v n) where
  carrier := {f | ∀ k m (h : k ≤ m), lvMap v h (f m) = f k}
  mul_mem' {a b} ha hb k m h := by simp [map_mul, ha k m h, hb k m h]
  one_mem' k m h := by simp
  add_mem' {a b} ha hb k m h := by simp [map_add, ha k m h, hb k m h]
  zero_mem' k m h := by simp
  neg_mem' {a} ha k m h := by simp [map_neg, ha k m h]

/-- The complete local ring `S`. -/
abbrev LimS := ↥(limS v)

variable {v} in
theorem LimS.ext {a b : LimS v} (h : ∀ n, a.val n = b.val n) : a = b :=
  Subtype.ext (funext h)

variable {v} in
theorem LimS.compat (a : LimS v) {k m : ℕ} (h : k ≤ m) : lvMap v h (a.val m) = a.val k :=
  a.property k m h

@[simp] theorem LimS.mul_apply (a b : LimS v) (n : ℕ) : (a * b).val n = a.val n * b.val n := rfl
@[simp] theorem LimS.one_apply (n : ℕ) : (1 : LimS v).val n = 1 := rfl
@[simp] theorem LimS.zero_apply (n : ℕ) : (0 : LimS v).val n = 0 := rfl
@[simp] theorem LimS.pow_apply (a : LimS v) (r n : ℕ) : (a ^ r).val n = a.val n ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, LimS.mul_apply, ih, pow_succ]
@[simp] theorem LimS.sub_apply (a b : LimS v) (n : ℕ) : (a - b).val n = a.val n - b.val n := rfl

/-- `S₀` is the zero ring. -/
theorem lev_zero_eq_zero (σ : Lev v 0) : σ = 0 := by
  obtain ⟨c, u, rfl⟩ := frac_surjective v 0 σ
  rw [frac_eq_zero_iff]; exact_mod_cast c.property

/-- `t ∈ S`. -/
def tT : LimS v := ⟨fun n => tS v n, fun _ _ h => lvMap_tS v h⟩

theorem tT_commute (a : LimS v) : tT v * a = a * tT v :=
  LimS.ext fun n => tS_commute v n _

theorem tS_pow_self_mul (n : ℕ) (x : Lev v n) : tS v n ^ n * x = 0 := by
  obtain ⟨c, u, rfl⟩ := frac_surjective v n x
  rw [tS_pow_mul_frac, frac_eq_zero_iff, Subring.coe_mul, coe_tC_pow, lval_tp_mul]
  have := c.property
  rw [mem_rees] at this
  calc ((n : ℕ) : WithTop ℤ) = 0 + (n : ℤ) := by simp
    _ ≤ lval v (c : Lau R) + (n : ℤ) := by gcongr

/-- An element of `S` whose image in `S₁` is nonzero is a unit. -/
theorem isUnit_of_proj_one_ne_zero {a : LimS v} (ha : a.val 1 ≠ 0) : IsUnit a := by
  have hu : ∀ n, IsUnit (a.val n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (Lev v 0) := ⟨fun x y => by rw [lev_zero_eq_zero v x, lev_zero_eq_zero v y]⟩
      exact isUnit_of_subsingleton _
    · refine isUnit_of_lvMap_one_ne_zero v hn ?_
      rwa [a.compat]
  let b : LimS v := ⟨fun n => ((hu n).unit⁻¹ : (Lev v n)ˣ), fun k m h => by
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    rw [IsUnit.unit_spec, ← a.compat h, ← map_mul, IsUnit.mul_val_inv, map_one]⟩
  exact ⟨⟨a, b, LimS.ext fun n => IsUnit.mul_val_inv (hu n),
    LimS.ext fun n => IsUnit.val_inv_mul (hu n)⟩, rfl⟩

/-- `C → S`. -/
def iota : rees v →+* LimS v where
  toFun c := ⟨fun n => frac v n c 1, fun k m h => lvMap_frac v h c 1⟩
  map_one' := LimS.ext fun n => by
    change frac v n 1 1 = 1
    rw [frac_one_eq, map_one, map_one]
  map_mul' a b := LimS.ext fun n => by simp [frac_one_eq]
  map_zero' := LimS.ext fun n => by simp [frac_one_eq, zero_oreDiv', numeratorHom_apply]
  map_add' a b := LimS.ext fun n => by
    simp only [frac_one_eq, map_add]
    simp [numeratorHom_apply, add_oreDiv]

theorem iota_apply (c : rees v) (n : ℕ) : (iota v c).val n = frac v n c 1 := rfl

theorem iota_tC : iota v (tC v) = tT v := LimS.ext fun n => by
  rw [iota_apply, frac_one_eq]; rfl

theorem iota_injective : Function.Injective (iota v) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hne
  have hne' : (c : Lau R) ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨K, hK⟩ := WithTop.ne_top_iff_exists.mp (lval_ne_top hsepF.out hne')
  have hK0 : (0 : ℤ) ≤ K := by
    have := c.property; rw [mem_rees, ← hK] at this; exact_mod_cast this
  have h1 := congrArg (fun a : LimS v => a.val (K.toNat + 1)) hc
  simp only [iota_apply, LimS.zero_apply, frac_eq_zero_iff, ← hK] at h1
  have : ((K.toNat + 1 : ℕ) : ℤ) ≤ K := by exact_mod_cast h1
  omega

theorem tT_pow_ne_zero (r : ℕ) : tT v ^ r ≠ 0 := by
  intro h
  have := congrArg (fun a : LimS v => a.val (r + 1)) h
  simp only [LimS.pow_apply, LimS.zero_apply] at this
  exact tS_pow_ne_zero v r this

instance : Nontrivial (LimS v) :=
  ⟨⟨1, 0, fun h => by simpa using tT_pow_ne_zero v 0 (by simpa using h)⟩⟩

/-- **Cohn, Lemma 2.6.4.** Every nonzero element of `S` is `tʳ ε` with `ε` a unit. -/
theorem exists_eq_tT_pow_mul_unit {a : LimS v} (ha : a ≠ 0) :
    ∃ (r : ℕ) (ε : LimS v), IsUnit ε ∧ a = tT v ^ r * ε := by
  classical
  have hex : ∃ n, a.val (n + 1) ≠ 0 := by
    by_contra h
    push Not at h
    refine ha (LimS.ext fun n => ?_)
    rcases n with _ | n
    · exact lev_zero_eq_zero v _
    · exact h n
  set r := Nat.find hex with hr
  have har1 : a.val (r + 1) ≠ 0 := Nat.find_spec hex
  have har : a.val r = 0 := by
    rcases hrr : r with _ | r'
    · exact lev_zero_eq_zero v _
    · have := Nat.find_min hex (show r' < r by omega)
      rw [hrr] at *
      exact not_not.mp this
  -- each `a_{n+r}` is divisible by `tʳ`
  have hdiv : ∀ n, ∃ σ : Lev v (n + r), a.val (n + r) = tS v (n + r) ^ r * σ := by
    intro n
    obtain ⟨c, u, hcu⟩ := frac_surjective v (n + r) (a.val (n + r))
    have hc : (r : WithTop ℤ) ≤ lval v (c : Lau R) := by
      have := a.compat (Nat.le_add_left r n)
      rw [hcu, lvMap_frac, har, frac_eq_zero_iff] at this
      exact this
    obtain ⟨c', hc'⟩ := exists_frac_eq_tS_pow_mul v hc (n := n + r) u
    exact ⟨_, hcu.trans hc'⟩
  choose σ hσ using hdiv
  have hkey : ∀ k m (h : k ≤ m),
      lvMap v (Nat.add_le_add_right h r) (σ m) - σ k ∈
        {x : Lev v (k + r) | tS v (k + r) ^ r * x = 0} := by
    intro k m h
    change tS v (k + r) ^ r * _ = 0
    rw [mul_sub, ← hσ k, ← lvMap_tS v (Nat.add_le_add_right h r), ← map_pow, ← map_mul, ← hσ m,
      a.compat, sub_self]
  let ε : LimS v := ⟨fun n => lvMap v (Nat.le_add_right n r) (σ n), fun k m h => by
    rw [lvMap_comp]
    have h1 := lvMap_eq_zero_of_tS_pow_mul v (hkey k m h)
    rw [map_sub, sub_eq_zero, lvMap_comp] at h1
    exact h1⟩
  have hε : a = tT v ^ r * ε := LimS.ext fun n => by
    rw [LimS.mul_apply, LimS.pow_apply]
    change a.val n = tS v n ^ r * lvMap v (Nat.le_add_right n r) (σ n)
    rw [← lvMap_tS v (Nat.le_add_right n r), ← map_pow, ← map_mul, ← hσ, a.compat]
  refine ⟨r, ε, isUnit_of_proj_one_ne_zero v ?_, hε⟩
  intro h1
  -- then `ε_{r+1} ∈ t S_{r+1}`, so `a_{r+1} = tʳ ε_{r+1} = 0`
  apply har1
  obtain ⟨c, u, hcu⟩ := frac_surjective v (r + 1) (ε.val (r + 1))
  have hc : ((1 : ℕ) : WithTop ℤ) ≤ lval v (c : Lau R) := by
    have := ε.compat (show 1 ≤ r + 1 by omega)
    rw [hcu, lvMap_frac, h1, frac_eq_zero_iff] at this
    exact this
  obtain ⟨c', hc'⟩ := exists_frac_eq_tS_pow_mul v hc (n := r + 1) u
  have := congrArg (fun x : LimS v => x.val (r + 1)) hε
  simp only [LimS.mul_apply, LimS.pow_apply] at this
  rw [this]
  change tS v (r + 1) ^ r * ε.val (r + 1) = 0
  rw [hcu, hc', ← mul_assoc, ← pow_add]
  exact tS_pow_self_mul v (r + 1) _

theorem tT_pow_commute (r : ℕ) (a : LimS v) : tT v ^ r * a = a * tT v ^ r :=
  ((Commute.pow_left (tT_commute v a) r))

instance : NoZeroDivisors (LimS v) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra h
    push Not at h
    obtain ⟨r, ε, hε, rfl⟩ := exists_eq_tT_pow_mul_unit v h.1
    obtain ⟨s, δ, hδ, rfl⟩ := exists_eq_tT_pow_mul_unit v h.2
    have e : tT v ^ r * ε * (tT v ^ s * δ) = tT v ^ (r + s) * (ε * δ) := by
      rw [pow_add, mul_assoc, ← mul_assoc ε, ← tT_pow_commute v s ε]; noncomm_ring
    rw [e] at hab
    have := (hε.mul hδ).mul_left_eq_zero.mp hab
    exact tT_pow_ne_zero v _ this

instance : IsDomain (LimS v) := NoZeroDivisors.to_isDomain _

theorem ore_exists_limS (a : LimS v) (s : nonZeroDivisors (LimS v)) :
    ∃ (a' : LimS v) (s' : nonZeroDivisors (LimS v)), (s' : LimS v) * a = a' * s := by
  by_cases ha : a = 0
  · exact ⟨0, 1, by simp [ha]⟩
  have hs : (s : LimS v) ≠ 0 := nonZeroDivisors.ne_zero s.property
  obtain ⟨r, ε, hε, har⟩ := exists_eq_tT_pow_mul_unit v ha
  obtain ⟨k, δ, hδ, hsk⟩ := exists_eq_tT_pow_mul_unit v hs
  refine ⟨tT v ^ r * ↑hδ.unit⁻¹, ⟨tT v ^ k * ↑hε.unit⁻¹, mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
  · intro h0
    have := congrArg (· * (ε : LimS v)) h0
    simp only [mul_assoc, IsUnit.val_inv_mul, mul_one, zero_mul] at this
    exact tT_pow_ne_zero v k this
  · simp only
    rw [har, hsk]
    calc tT v ^ k * ↑hε.unit⁻¹ * (tT v ^ r * ε) = tT v ^ (k + r) := by
          rw [mul_assoc, ← mul_assoc _ (tT v ^ r), ← tT_pow_commute v r, mul_assoc,
            IsUnit.val_inv_mul, mul_one, ← pow_add]
      _ = tT v ^ r * ↑hδ.unit⁻¹ * (tT v ^ k * δ) := by
          rw [mul_assoc, ← mul_assoc _ (tT v ^ k), ← tT_pow_commute v k, mul_assoc,
            IsUnit.val_inv_mul, mul_one, ← pow_add, add_comm]

instance oreSetLimS : OreSet (nonZeroDivisors (LimS v)) :=
  (nonempty_oreSet_iff_of_noZeroDivisors.mpr (ore_exists_limS v)).some

/-- **Cohn's skew field** (left-handed version): `D = S[S⁰⁻¹] = S[t⁻¹]`. -/
abbrev CohnFieldL := OreLocalization (nonZeroDivisors (LimS v)) (LimS v)

example : DivisionRing (CohnFieldL v) := inferInstance

/-- `S → D`. -/
abbrev iotaD : LimS v →+* CohnFieldL v := numeratorRingHom

theorem iotaD_injective : Function.Injective (iotaD v) :=
  numeratorHom_inj fun _ hs _ h => (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero hs)

/-- The image of `t` in `D`. -/
def tau : CohnFieldL v := iotaD v (tT v)

theorem tau_ne_zero : tau v ≠ 0 := by
  intro h
  apply tT_pow_ne_zero v 1
  rw [pow_one]
  exact iotaD_injective v (h.trans (map_zero _).symm)

theorem tau_commute (x : CohnFieldL v) : Commute (tau v) x :=
  numeratorHom_commute (tT_commute v) x

/-! ### The embedding `R → D` -/

open Classical in
/-- `x tᴺ ∈ C` (or `0` if it is not in `C`). -/
def monoC (N : ℕ) (x : R) : rees v :=
  if h : (single (N : ℤ) x : Lau R) ∈ rees v then ⟨_, h⟩ else 0

omit hsepF hOreF in
theorem coe_monoC {N : ℕ} {x : R} (h : 0 ≤ v x + (N : ℤ)) :
    (monoC v N x : Lau R) = single (N : ℤ) x := by
  have hm : (single (N : ℤ) x : Lau R) ∈ rees v := by rw [mem_rees, lval_single]; exact h
  rw [monoC, dite_eq_left hm]

/-- `x ↦ ι(x tᴺ) τ⁻ᴺ`. -/
def embN (N : ℕ) (x : R) : CohnFieldL v := iotaD v (iota v (monoC v N x)) * (tau v)⁻¹ ^ N

theorem embN_succ {N : ℕ} {x : R} (h : 0 ≤ v x + (N : ℤ)) : embN v (N + 1) x = embN v N x := by
  have h' : 0 ≤ v x + ((N + 1 : ℕ) : ℤ) :=
    h.trans (by gcongr; exact_mod_cast Nat.le_succ N)
  have e : monoC v (N + 1) x = monoC v N x * tC v := by
    apply Subtype.ext
    rw [Subring.coe_mul, coe_monoC v h', coe_monoC v h]
    change single ((N + 1 : ℕ) : ℤ) x = single (N : ℤ) x * single 1 1
    rw [single_mul_single, mul_one]; push_cast; rfl
  rw [embN, embN, e, map_mul, map_mul, iota_tC, pow_succ', ← mul_assoc, mul_assoc _ (iotaD v _),
    ← tau, mul_inv_cancel₀ (tau_ne_zero v), mul_one]

theorem embN_eq {N M : ℕ} {x : R} (h : 0 ≤ v x + (N : ℤ)) (hNM : N ≤ M) :
    embN v M x = embN v N x := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ M hNM ih =>
    rw [embN_succ v (h.trans (by gcongr)), ih]

omit hsepF hOreF in
theorem exists_nonneg (x : R) : ∃ N : ℕ, 0 ≤ v x + (N : ℤ) := by
  induction h : v x using WithTop.recTopCoe with
  | top => exact ⟨0, by simp⟩
  | coe z =>
    refine ⟨(-z).toNat, ?_⟩
    rw [← WithTop.coe_add]; exact_mod_cast (show (0 : ℤ) ≤ z + ((-z).toNat : ℤ) by omega)

/-- The embedding `R → D` as a function. -/
def embFun (x : R) : CohnFieldL v :=
  embN v (Classical.choose (exists_nonneg v x)) x

theorem embFun_eq {N : ℕ} {x : R} (h : 0 ≤ v x + (N : ℤ)) : embFun v x = embN v N x := by
  have h0 := Classical.choose_spec (exists_nonneg v x)
  rw [embFun]
  rcases le_total (Classical.choose (exists_nonneg v x)) N with hle | hle
  · exact (embN_eq v h0 hle).symm
  · exact embN_eq v h hle

theorem nonneg_mono {a : WithTop ℤ} {N M : ℕ} (h : 0 ≤ a + (N : ℤ)) (hNM : N ≤ M) :
    0 ≤ a + (M : ℤ) := h.trans (by gcongr)

/-- **The embedding `R →+* D`.** -/
def embedL : R →+* CohnFieldL v where
  toFun := embFun v
  map_one' := by
    rw [embFun_eq v (N := 0) (by simp), embN, pow_zero, mul_one]
    have : monoC v 0 (1 : R) = 1 := Subtype.ext (by rw [coe_monoC v (by simp)]; rfl)
    rw [this, map_one, map_one]
  map_mul' x y := by
    obtain ⟨N, hN⟩ := exists_nonneg v x
    obtain ⟨M, hM⟩ := exists_nonneg v y
    have hxy : 0 ≤ v (x * y) + ((N + M : ℕ) : ℤ) := by
      rw [v.map_mul]
      calc (0 : WithTop ℤ) ≤ (v x + (N : ℤ)) + (v y + (M : ℤ)) := add_nonneg hN hM
        _ = v x + v y + ((N + M : ℕ) : ℤ) := by push_cast; ac_rfl
    rw [embFun_eq v hxy, embFun_eq v hN, embFun_eq v hM, embN, embN, embN]
    have e : monoC v (N + M) (x * y) = monoC v N x * monoC v M y := by
      apply Subtype.ext
      rw [Subring.coe_mul, coe_monoC v hxy, coe_monoC v hN, coe_monoC v hM, single_mul_single]
      push_cast; rfl
    have hc : Commute ((tau v)⁻¹ ^ N) (iotaD v (iota v (monoC v M y))) :=
      ((tau_commute v _).inv_left₀).pow_left N
    rw [e, map_mul, map_mul, pow_add]
    simp only [mul_assoc]
    rw [← mul_assoc ((tau v)⁻¹ ^ N), hc.eq, mul_assoc]
  map_zero' := by
    rw [embFun_eq v (N := 0) (by simp), embN]
    have : monoC v 0 (0 : R) = 0 := Subtype.ext (by rw [coe_monoC v (by simp)]; simp)
    rw [this, map_zero, map_zero, zero_mul]
  map_add' x y := by
    obtain ⟨N, hN⟩ := exists_nonneg v x
    obtain ⟨M, hM⟩ := exists_nonneg v y
    have hN' := nonneg_mono hN (le_max_left N M)
    have hM' := nonneg_mono hM (le_max_right N M)
    have hxy : 0 ≤ v (x + y) + ((max N M : ℕ) : ℤ) :=
      calc (0 : WithTop ℤ) ≤ min (v x + ((max N M : ℕ) : ℤ)) (v y + ((max N M : ℕ) : ℤ)) :=
            le_min hN' hM'
        _ = min (v x) (v y) + ((max N M : ℕ) : ℤ) := min_add_add_right _ _ _
        _ ≤ v (x + y) + ((max N M : ℕ) : ℤ) := by gcongr; exact v.map_add x y
    rw [embFun_eq v hxy, embFun_eq v hN', embFun_eq v hM', embN, embN, embN, ← add_mul,
      ← RingHom.map_add, ← RingHom.map_add]
    congr 3
    apply Subtype.ext
    rw [Subring.coe_add, coe_monoC v hxy, coe_monoC v hN', coe_monoC v hM', single_add]

theorem embedL_eq_zero {x : R} (hx : embedL v x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := exists_nonneg v x
  change embFun v x = 0 at hx
  rw [embFun_eq v hN, embN] at hx
  have hne : (tau v)⁻¹ ^ N ≠ 0 := pow_ne_zero _ (inv_ne_zero (tau_ne_zero v))
  have h1 := (mul_eq_zero.mp hx).resolve_right hne
  have h2 : iota v (monoC v N x) = 0 := iotaD_injective v (h1.trans (map_zero _).symm)
  have h3 : monoC v N x = 0 := iota_injective v (h2.trans (map_zero _).symm)
  have h4 : (single (N : ℤ) x : Lau R) = 0 := by rw [← coe_monoC v hN, h3]; rfl
  exact (single_eq_zero).mp h4

theorem embedL_injective : Function.Injective (embedL v) := fun x y h =>
  sub_eq_zero.mp (embedL_eq_zero v (by rw [RingHom.map_sub, h, sub_self]))

end DartLean.CohnEmbedding
