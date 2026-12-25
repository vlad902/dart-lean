module

public import DartLean.Slop.Rings.R_227.Def
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

/-! # Subsets of `RING_000227`

Units, idempotents and zero divisors of the periodic rational sequences are determined
coordinatewise, and the socle is `0`. -/

namespace DartLean

namespace R_227

/-- The coordinatewise inverse (with `0⁻¹ = 0`) of a periodic sequence. -/
def inv (x : R_227) : R_227 :=
  ⟨fun i => (x.val i)⁻¹, by
    obtain ⟨n, hn, h⟩ := x.property
    exact ⟨n, hn, fun i => congrArg Inv.inv (h i)⟩⟩

/-- The indicator of the residue class of `k` mod `m`. -/
def ind (m : ℕ) (hm : 0 < m) (k : ℕ) : R_227 :=
  ⟨fun i => if i % m = k % m then 1 else 0, m, hm, fun i => by simp only [Nat.add_mod_right]⟩

theorem ind_val (m : ℕ) (hm : 0 < m) (k i : ℕ) :
    (ind m hm k).val i = if i % m = k % m then 1 else 0 := rfl

theorem exists_val_ne_zero {x : R_227} (hx : x ≠ 0) : ∃ i, x.val i ≠ 0 :=
  Function.ne_iff.mp fun h : x.val = 0 => hx (Subtype.ext h)

end R_227

/-- The units are the periodic sequences without zero entries. -/
@[dart_ring_fact]
theorem R_227_units_eq : units R_227 = {x | ∀ n, x.val n ≠ 0} := by
  ext x
  constructor
  · intro hx n
    exact ((hx : IsUnit x).map
      ((Pi.evalRingHom (fun _ : ℕ => ℚ) n).comp (PeriodicSeq ℚ).subtype)).ne_zero
  · intro h
    exact IsUnit.of_mul_eq_one (R_227.inv x)
      (Subtype.ext (funext fun n => mul_inv_cancel₀ (h n)))

/-- The idempotents are the periodic `0/1` sequences. -/
@[dart_ring_fact]
theorem R_227_idempotents_eq :
    idempotents R_227 = {x : R_227 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun _ => isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℚ) _

/-- The zero divisors are the periodic sequences with a zero entry: if `x k = 0` and `x` has
period `m`, the indicator of the residue class of `k` mod `m` kills `x`. -/
@[dart_ring_fact]
theorem R_227_zeroDivisors_eq : zeroDivisors R_227 = {x | ∃ n, x.val n = 0} := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ := R_227.exists_val_ne_zero hy
    have h1 : y.val n * x.val n = 0 := congrFun (congrArg Subtype.val hyx) n
    exact ⟨n, (mul_eq_zero.mp h1).resolve_left hn⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm, hper⟩ := x.property
    refine ⟨R_227.ind m hm k, fun h => ?_, Subtype.ext (funext fun i => ?_)⟩
    · have h1 : (R_227.ind m hm k).val k = 0 := congrFun (congrArg Subtype.val h) k
      simp [R_227.ind_val] at h1
    · change (R_227.ind m hm k).val i * x.val i = 0
      rw [R_227.ind_val]
      split_ifs with h
      · rw [← hper.map_mod_nat i, h, hper.map_mod_nat k, hk, mul_zero]
      · rw [zero_mul]

/-- The socle is `0`.  If `y ≠ 0` has period `n` and `y i ≠ 0`, restricting `y` to the
residue class of `i` mod `2n` gives a nonzero element of `(y)` which vanishes at `i + n`, so it
generates a strictly smaller ideal. -/
@[dart_ring_fact]
theorem R_227_socle_eq : Ring.socle R_227 = ⊥ := by
  rw [socle_eq_sSup_atoms, sSup_eq_bot]
  intro p hp
  exfalso
  obtain ⟨y, hyp, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
  obtain ⟨i, hi⟩ := R_227.exists_val_ne_zero hy0
  obtain ⟨n, hn, hper⟩ := y.property
  set e := R_227.ind (2 * n) (by omega) i with he
  have hz0 : e * y ≠ 0 := fun h => by
    have h1 : e.val i * y.val i = 0 := congrFun (congrArg Subtype.val h) i
    rw [he, R_227.ind_val, ite_eq_left rfl, one_mul] at h1
    exact hi h1
  have hspan : Ideal.span {e * y} = p :=
    (hp.le_iff.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (p.mul_mem_left e hyp)))).resolve_left (by rwa [Ideal.span_singleton_eq_bot])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hspan.symm ▸ hyp)
  have h1 : c.val (i + n) * (e.val (i + n) * y.val (i + n)) = y.val (i + n) :=
    congrFun (congrArg Subtype.val hc) (i + n)
  have hne : (i + n) % (2 * n) ≠ i % (2 * n) := fun h => by
    have h2 : 2 * n ∣ n := by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right i n)).mp h.symm
    have := Nat.le_of_dvd hn h2
    omega
  rw [he, R_227.ind_val, ite_eq_right hne, zero_mul, mul_zero, hper i] at h1
  exact hi h1.symm

end DartLean
