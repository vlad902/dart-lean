module

public import DartLean.Slop.Rings.R_221.Def

@[expose] public section

namespace DartLean

/-! # Coordinate API for `RING_000221` (periodic integer sequences)

Coordinate evaluations `R_221.ev n : R_221 →+* ℤ`, extensionality through coordinates, and the
coordinatewise operation `R_221.map₂` (any coordinatewise binary operation preserves a common
period, so stays periodic).
-/

namespace R_221

/-- Evaluation at coordinate `n`. -/
def ev (n : ℕ) : R_221 →+* ℤ := (Pi.evalRingHom (fun _ : ℕ => ℤ) n).comp subring.subtype

@[simp] theorem ev_apply (n : ℕ) (x : R_221) : ev n x = (x.val : ℕ → ℤ) n := rfl

theorem ext_ev {x y : R_221} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)

theorem eq_zero_of_ev {x : R_221} (h : ∀ n, ev n x = 0) : x = 0 :=
  ext_ev fun n => by rw [h n, map_zero]

theorem ev_surjective (n : ℕ) : Function.Surjective (ev n) := fun c =>
  ⟨c, by simp⟩

/-- A coordinatewise binary operation on periodic sequences. -/
def map₂ (f : ℤ → ℤ → ℤ) (x y : R_221) : R_221 :=
  ⟨fun i => f (x.val i) (y.val i), by
    obtain ⟨n, hn, hx, hy⟩ := exists_common_level x.property y.property
    exact ⟨n, hn, fun i => by
      change f (x.val (i + n)) (y.val (i + n)) = f (x.val i) (y.val i)
      rw [hx i, hy i]⟩⟩

@[simp] theorem ev_map₂ (f : ℤ → ℤ → ℤ) (x y : R_221) (n : ℕ) :
    ev n (map₂ f x y) = f (ev n x) (ev n y) := rfl

theorem isUnit_ev {x : R_221} (hx : IsUnit x) (n : ℕ) : IsUnit (ev n x) := hx.map (ev n)

end R_221

instance : IsReduced R_221 :=
  ⟨fun x ⟨k, hk⟩ => R_221.eq_zero_of_ev fun n => IsReduced.eq_zero _
    ⟨k, by rw [← map_pow, hk, map_zero]⟩⟩

instance : Infinite R_221 :=
  Infinite.of_injective (Int.castRingHom R_221) fun a b h => by
    simpa using congrArg (R_221.ev 0) h

end DartLean
