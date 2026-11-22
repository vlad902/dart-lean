module

public import DartLean.Slop.Rings.R_168.Def
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # The coordinate unit vectors of `RING_000168`

DART's reasons for `PROP_000039` and `PROP_000085` both name the same witnesses:
*"`(1,0,0,…), (0,1,0,0,…), (0,0,1,0,0,…), …`"*.  Each `Pi.single n 1` is eventually `0`, hence
lies in the eventually constant subring, and they are nonzero, idempotent and pairwise
orthogonal. -/

namespace DartLean

/-- The `n`-th coordinate unit vector of `∏_ℕ ℤ`, as an element of `evConstIntSubring`. -/
def evConstIntE (n : ℕ) : ↥evConstIntSubring :=
  ⟨Pi.single n 1,
    mem_evConstIntSubring.mpr ⟨0, n + 1, fun _ hm => Pi.single_eq_of_ne (by omega) 1⟩⟩

@[simp] theorem evConstIntE_coe (n : ℕ) :
    ((evConstIntE n : ↥evConstIntSubring) : ℕ → ℤ) = Pi.single n 1 := rfl

/-- The `n`-th coordinate unit vector, as an element of `R_168`. -/
def R_168_e (n : ℕ) : R_168 := evConstIntE n

theorem R_168_e_ne_zero (n : ℕ) : R_168_e n ≠ 0 := by
  intro h
  have h' : (evConstIntE n : ↥evConstIntSubring) = 0 := h
  have := congrFun (congrArg (fun x : ↥evConstIntSubring => (x : ℕ → ℤ)) h') n
  simp at this

theorem R_168_e_idem (n : ℕ) : IsIdempotentElem (R_168_e n) := by
  change evConstIntE n * evConstIntE n = evConstIntE n
  refine Subtype.ext (funext fun i => ?_)
  simp only [Subring.coe_mul, Pi.mul_apply, evConstIntE_coe, Pi.single_apply]
  by_cases h : n = i <;> simp [h]

theorem R_168_e_orthogonal {m n : ℕ} (h : m ≠ n) : R_168_e m * R_168_e n = 0 := by
  change evConstIntE m * evConstIntE n = 0
  refine Subtype.ext (funext fun i => ?_)
  simp only [Subring.coe_mul, Pi.mul_apply, evConstIntE_coe, Pi.single_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply]
  by_cases hm : i = m <;> by_cases hn : i = n <;> simp_all

theorem R_168_e_injective : Function.Injective R_168_e := by
  intro m n hmn
  by_contra hne
  have := congrArg (fun x : ↥evConstIntSubring => (x : ℕ → ℤ) m) hmn
  simp only [evConstIntE_coe, R_168_e] at this
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact one_ne_zero this

section

namespace R_168

/-- Coordinate evaluation `R_168 → ℤ`. -/
def ev (n : ℕ) : R_168 →+* ℤ := EvConst.eval ⊤ n

@[simp] theorem ev_apply (n : ℕ) (x : R_168) : ev n x = (Subtype.val x : ℕ → ℤ) n := rfl

theorem ext_ev {x y : R_168} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)

theorem eq_zero_of_ev {x : R_168} (h : ∀ n, ev n x = 0) : x = 0 :=
  ext_ev fun n => by rw [h n, map_zero]

theorem ev_e (m n : ℕ) : ev n (R_168_e m) = if n = m then 1 else 0 := by
  change (Pi.single m (1 : ℤ) : ℕ → ℤ) n = _
  rw [Pi.single_apply]

theorem isUnit_ev {x : R_168} (h : IsUnit x) (n : ℕ) : ev n x = 1 ∨ ev n x = -1 :=
  Int.isUnit_iff.mp (h.map (ev n))

/-- `2` is not a unit of `R_168`: its `0`-th coordinate is `2`. -/
theorem not_isUnit_two : ¬ IsUnit (2 : R_168) := by
  intro h
  have h2 := isUnit_ev h 0
  rw [map_ofNat] at h2
  omega

/-- `2 ∉ J(R_168)`: `1 + 1 * 2 = 3` is not a unit. -/
theorem two_notMem_jacobson : (2 : R_168) ∉ Ring.jacobson R_168 := by
  intro h
  have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h) 1
  have h2 := isUnit_ev h1 0
  simp only [map_add, map_one, map_mul, map_ofNat] at h2
  omega

/-- Multiplication by `2` is injective. -/
theorem eq_zero_of_mul_two_eq_zero {y : R_168} (h : y * 2 = 0) : y = 0 :=
  eq_zero_of_ev fun n => by
    have := congrArg (ev n) h
    simp only [map_mul, map_ofNat, map_zero] at this
    omega

end R_168

end

end DartLean
