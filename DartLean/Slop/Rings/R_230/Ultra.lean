module

public import DartLean.Slop.Rings.R_230.Def
public import DartLean.Slop.Products.UltrafilterPiPrime
public import DartLean.Slop.Products.PiIntegerRegularLocus
public import DartLean.Slop.Socle.SubringPiFieldSocle

@[expose] public section

/-! # The coordinates of `R_230` and its ultraproduct quotients

`R_230` contains `∏ ℤ` (`R_230.ofInt`) and `⊕ ℚ` (`R_230.single_mem`), and evaluates onto `ℚ` at
every coordinate (`R_230.ev`).  Along a non-principal ultrafilter `𝒰` almost all coordinates of an
element are integers, so `a ↦ [numerator of aᵢ]` is a surjection `R_230 ↠ ∏_𝒰 ℤ` (`R_230.ψ`). -/

namespace DartLean

namespace R_230

open Filter UPi

theorem num_eq {q : ℚ} (h : q ∈ (Int.castRingHom ℚ).range) : (q.num : ℚ) = q := by
  obtain ⟨z, rfl⟩ := h
  simp

theorem intCast_mem_range (z : ℤ) : (z : ℚ) ∈ (Int.castRingHom ℚ).range := ⟨z, rfl⟩

theorem mem_of_finite {a : ℕ → ℚ} {s : Set ℕ} (hs : s.Finite)
    (h : ∀ i ∉ s, a i ∈ (Int.castRingHom ℚ).range) : a ∈ subring :=
  hs.subset fun i hi => by_contra fun his => hi (h i his)

theorem single_mem (i : ℕ) (c : ℚ) : Pi.single i c ∈ subring :=
  mem_of_finite (Set.finite_singleton i) fun j hj => by
    rw [Pi.single_eq_of_ne hj]
    exact zero_mem _

/-- The sequence with `i`-th entry `c` and all others zero. -/
def single (i : ℕ) (c : ℚ) : R_230 := ⟨Pi.single i c, single_mem i c⟩

/-- Integer sequences, as elements of `R_230`. -/
def ofInt : (ℕ → ℤ) →+* R_230 where
  toFun b := ⟨fun i => b i, mem_of_finite Set.finite_empty fun i _ => intCast_mem_range (b i)⟩
  map_one' := Subtype.ext (funext fun _ => Int.cast_one)
  map_mul' _ _ := Subtype.ext (funext fun _ => Int.cast_mul _ _)
  map_zero' := Subtype.ext (funext fun _ => Int.cast_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => Int.cast_add _ _)

@[simp] theorem ofInt_val (b : ℕ → ℤ) (i : ℕ) : (ofInt b).val i = b i := rfl

theorem ofInt_injective : Function.Injective ofInt := fun a b h => funext fun i => by
  have h1 : (a i : ℚ) = b i := congrFun (congrArg Subtype.val h) i
  exact_mod_cast h1

/-- Evaluation at a coordinate. -/
def ev (i : ℕ) : R_230 →+* ℚ := (Pi.evalRingHom (fun _ => ℚ) i).comp subring.subtype

@[simp] theorem ev_apply (i : ℕ) (a : R_230) : ev i a = a.val i := rfl

theorem ev_surjective (i : ℕ) : Function.Surjective (ev i) := fun c =>
  ⟨single i c, by simp [single]⟩

/-- The numerators of the coordinates. -/
def toInt (a : R_230) : ℕ → ℤ := fun i => (a.val i).num

theorem toInt_ofInt (b : ℕ → ℤ) : toInt (ofInt b) = b := funext fun i => Rat.num_intCast (b i)

section

variable {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
include h𝒰

theorem integral_mem (a : R_230) : {i | a.val i ∈ (Int.castRingHom ℚ).range} ∈ 𝒰 :=
  (a.property.eventually_cofinite_notMem.filter_mono h𝒰).mono fun _ hi => not_not.mp hi

theorem toInt_eventually (a : R_230) : ∀ᶠ i in (𝒰 : Filter ℕ), (toInt a i : ℚ) = a.val i :=
  mem_of_superset (integral_mem h𝒰 a) fun _ hi => num_eq hi

theorem mk_toInt_eq (a : R_230) (b : ℕ → ℤ) (h : ∀ᶠ i in (𝒰 : Filter ℕ), a.val i = b i) :
    Ideal.Quotient.mk (nilGerm (R := fun _ : ℕ => ℤ) 𝒰) (toInt a) = Ideal.Quotient.mk _ b := by
  rw [Ideal.Quotient.eq, mem_nilGerm]
  filter_upwards [toInt_eventually h𝒰 a, h] with i h1 h2
  exact sub_eq_zero.mpr (by exact_mod_cast h1.trans h2)

/-- The surjection of `R_230` onto the ultraproduct `∏_𝒰 ℤ`. -/
def ψ : R_230 →+* (ℕ → ℤ) ⧸ nilGerm (R := fun _ : ℕ => ℤ) 𝒰 where
  toFun a := Ideal.Quotient.mk _ (toInt a)
  map_one' := (mk_toInt_eq h𝒰 1 1 (.of_forall fun _ => Int.cast_one.symm)).trans (RingHom.map_one _)
  map_mul' x y := (mk_toInt_eq h𝒰 (x * y) (toInt x * toInt y) (by
    filter_upwards [toInt_eventually h𝒰 x, toInt_eventually h𝒰 y] with i h1 h2
    rw [Pi.mul_apply, Int.cast_mul, h1, h2]
    rfl)).trans (RingHom.map_mul _ _ _)
  map_zero' :=
    (mk_toInt_eq h𝒰 0 0 (.of_forall fun _ => Int.cast_zero.symm)).trans (RingHom.map_zero _)
  map_add' x y := (mk_toInt_eq h𝒰 (x + y) (toInt x + toInt y) (by
    filter_upwards [toInt_eventually h𝒰 x, toInt_eventually h𝒰 y] with i h1 h2
    rw [Pi.add_apply, Int.cast_add, h1, h2]
    rfl)).trans (RingHom.map_add _ _ _)

theorem ψ_ofInt (b : ℕ → ℤ) : ψ h𝒰 (ofInt b) = Ideal.Quotient.mk _ b :=
  congrArg (Ideal.Quotient.mk _) (toInt_ofInt b)

theorem ψ_surjective : Function.Surjective (ψ h𝒰) := fun y => by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨ofInt b, ψ_ofInt h𝒰 b⟩

theorem eventually_eq_zero_of_ψ {a : R_230} (ha : ψ h𝒰 a = 0) :
    ∀ᶠ i in (𝒰 : Filter ℕ), a.val i = 0 := by
  have h0 : toInt a ∈ nilGerm (R := fun _ : ℕ => ℤ) 𝒰 := Ideal.Quotient.eq_zero_iff_mem.mp ha
  filter_upwards [mem_nilGerm.mp h0, toInt_eventually h𝒰 a] with i h1 h2
  rw [← h2, h1, Int.cast_zero]

end

theorem Uf_le : (PiIntJ1.Uf : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite

/-- An element vanishing on `Z` is killed by the indicator of `Z`. -/
theorem ofInt_ind_mul {a : R_230} {Z : Set ℕ} (h : ∀ i ∈ Z, a.val i = 0) :
    ofInt (ind (fun _ : ℕ => ℤ) Z) * a = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  change ((ind (fun _ : ℕ => ℤ) Z i : ℤ) : ℚ) * a.val i = 0
  by_cases hi : i ∈ Z
  · rw [h i hi, mul_zero]
  · rw [ind_apply_eq_zero hi, Int.cast_zero, zero_mul]

end R_230

end DartLean
