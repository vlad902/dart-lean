module

public import DartLean.Slop.Products.EventuallyPeriodic
public import DartLean.Slop.Rings.R_221.Def
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Dorroh extensions of `⊕ D` by the periodic integer sequences

`R_221` acts on `⊕_{i ∈ ℕ} D` coordinatewise, so there is a Dorroh extension
`Unitization R_221 (ℕ →₀ D)`, i.e. `R_221 × ⊕ D` with
`(r, v) (s, w) = (r s, r w + s v + v w)`.  In characteristic zero `(r, v) ↦ r + v` identifies it
with the sequences in `D` which are eventually periodic with integral values
(`R_221.dorrohEquiv`).  `RING_000228` is `D = ℤ` and `RING_000229` is `D = ℚ`. -/

namespace DartLean.R_221

variable (D : Type*) [CommRing D]

/-- Periodic integer sequences, as sequences in `D`. -/
def toSeq : R_221 →+* (ℕ → D) :=
  (RingHom.pi fun i => (Int.castRingHom D).comp (Pi.evalRingHom (fun _ => ℤ) i)).comp subring.subtype

@[simp] theorem toSeq_apply (r : R_221) (i : ℕ) : toSeq D r i = ((r.val i : ℤ) : D) := rfl

/-- The coordinatewise action of `R_221` on `⊕ D`. -/
noncomputable instance finsuppModule : Module R_221 (ℕ →₀ D) := Module.compHom _ (toSeq D)

@[simp] theorem smul_apply (r : R_221) (v : ℕ →₀ D) (i : ℕ) : (r • v) i = (r.val i : D) * v i :=
  rfl

instance : IsScalarTower R_221 (ℕ →₀ D) (ℕ →₀ D) :=
  ⟨fun r v w => Finsupp.ext fun i => by simp [mul_assoc]⟩

instance : SMulCommClass R_221 (ℕ →₀ D) (ℕ →₀ D) :=
  ⟨fun r v w => Finsupp.ext fun i => by simp [mul_left_comm]⟩

/-- `(r, v) ↦ r + v`. -/
noncomputable def dorrohHom : Unitization R_221 (ℕ →₀ D) →+* (ℕ → D) where
  toFun x := toSeq D x.fst + ⇑x.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by funext i; simp; ring
  map_mul' x y := by funext i; simp; ring

@[simp] theorem dorrohHom_apply (x : Unitization R_221 (ℕ →₀ D)) (i : ℕ) :
    dorrohHom D x i = (x.fst.val i : D) + x.snd i := rfl

theorem toSeq_mem (r : R_221) : toSeq D r ∈ PeriodicSeq D := by
  obtain ⟨n, hn, h⟩ := r.property
  exact ⟨n, hn, fun i => congrArg (Int.cast : ℤ → D) (h i)⟩

theorem exists_eventually_eq_zero (v : ℕ →₀ D) : ∃ N, ∀ i ≥ N, v i = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  exact ⟨N + 1, fun i hi => by
    by_contra h
    exact absurd (hN (Finsupp.mem_support_iff.mpr h)) (by omega)⟩

theorem dorrohHom_mem (x : Unitization R_221 (ℕ →₀ D)) :
    dorrohHom D x ∈ EvPeriodic (Int.castRingHom D).range := by
  obtain ⟨N, hN⟩ := exists_eventually_eq_zero D x.snd
  exact mem_evPeriodic_iff_exists_periodic.mpr ⟨toSeq D x.fst, toSeq_mem D _,
    fun i => ⟨x.fst.val i, rfl⟩, N, fun i hi => by simp [hN i hi]⟩

theorem dorrohHom_injective [CharZero D] : Function.Injective (dorrohHom D) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨N, hN⟩ := exists_eventually_eq_zero D x.snd
  have h0 : toSeq D x.fst = 0 := eq_of_periodic_of_eventually_eq (toSeq_mem D _)
    (zero_mem _) (N := N) fun i hi => by simpa [hN i hi] using congrFun hx i
  have h1 : x.fst = 0 := Subtype.ext <| funext fun i => by simpa using congrFun h0 i
  refine Unitization.ext h1 (Finsupp.ext fun i => ?_)
  simpa [h1] using congrFun hx i

theorem exists_dorrohHom_eq [CharZero D] {a : ℕ → D}
    (ha : a ∈ EvPeriodic (Int.castRingHom D).range) : ∃ x, dorrohHom D x = a := by
  classical
  obtain ⟨p, ⟨n, hn, hp⟩, hS, N, hN⟩ := mem_evPeriodic_iff_exists_periodic.mp ha
  choose z hz using hS
  have hz' : ∀ i, ((z i : ℤ) : D) = p i := hz
  let r : R_221 := ⟨z, n, hn, fun i => Int.cast_injective (α := D) (by rw [hz', hz', hp])⟩
  let v : ℕ →₀ D := Finsupp.onFinset (Finset.range N) (fun i => a i - p i) fun i hi => by
    by_contra h
    exact hi (by rw [hN i (by simpa using h), sub_self])
  refine ⟨Unitization.inl r + Unitization.inr v, funext fun i => ?_⟩
  simp [r, v, hz']

/-- The Dorroh extension of `⊕ D` by `R_221` is the ring of sequences in `D` which are eventually
periodic with integral values. -/
noncomputable def dorrohEquiv [CharZero D] :
    Unitization R_221 (ℕ →₀ D) ≃+* EvPeriodic (Int.castRingHom D).range :=
  RingEquiv.ofBijective ((dorrohHom D).codRestrict _ (dorrohHom_mem D))
    ⟨fun _ _ h => dorrohHom_injective D (congrArg Subtype.val h), fun a =>
      (exists_dorrohHom_eq D a.property).imp fun _ h => Subtype.ext h⟩

@[simp] theorem dorrohEquiv_apply [CharZero D] (x : Unitization R_221 (ℕ →₀ D)) (i : ℕ) :
    (dorrohEquiv D x).val i = (x.fst.val i : D) + x.snd i := rfl

end DartLean.R_221
