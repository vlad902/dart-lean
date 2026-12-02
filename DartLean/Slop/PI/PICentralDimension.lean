module

public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.PI.KaplanskyFull

@[expose] public section

/-! # Central dimension under a subring and a quotient

Razmyslov's polynomial for central dimension `t` vanishes on an algebra of
smaller dimension. It does not vanish identically on a central simple algebra
of dimension `t`. Consequently a central simple factor of a subring of a
centrally finite algebra has at most the latter algebra's central dimension.
-/

namespace DartLean.PIRowen

open P51

universe u

theorem centralDimension_le_of_subquotient
    {K L A B C : Type u} [Field K] [Field L] [Ring A] [Ring B] [Ring C]
    [Algebra K A] [FiniteDimensional K A] [Algebra L C] [FiniteDimensional L C]
    [Algebra.IsCentral L C] [IsSimpleRing C] [Nontrivial C]
    (i : B →+* A) (hi : Function.Injective i)
    (q : B →+* C) (hq : Function.Surjective q) :
    Module.finrank L C ≤ Module.finrank K A := by
  by_contra! h
  let t := Module.finrank L C
  have ha (r : Fin (t + t + 1) → A) : evalPI r (razPoly t) = 0 := by
    rw [evalPI_razPoly]
    exact PIRowen.razVal_eq_zero_of_finrank_lt K h _ _ _
  have hb (r : Fin (t + t + 1) → B) : evalPI r (razPoly t) = 0 := by
    apply hi
    rw [evalPI_map, map_zero]
    exact ha _
  have hc (r : Fin (t + t + 1) → C) : evalPI r (razPoly t) = 0 := by
    choose b hb' using fun j => hq (r j)
    have he : (fun j => q (b j)) = r := funext hb'
    rw [← he, ← evalPI_map, hb, map_zero]
  obtain ⟨v, w, z, hne⟩ := PIRowen.exists_razVal_ne_zero L (A := C) (t := t) rfl
  exact hne (by rw [← PIRowen.evalPI_razArgs]; exact hc _)

/-- A matrix-ring quotient obtained through the image in a division ring
has central dimension at most that of the division ring. -/
theorem matrixDimension_le_of_kernel
    {B D D' : Type u} [Ring B] [DivisionRing D] [DivisionRing D']
    [Module.Finite (Subring.center D) D] [Module.Finite (Subring.center D') D']
    {k : ℕ} [Nonempty (Fin k)]
    (f : B →+* D) (q : B →+* Matrix (Fin k) (Fin k) D')
    (hq : Function.Surjective q) (hker : RingHom.ker f ≤ RingHom.ker q) :
    k * k * Module.finrank (Subring.center D') D' ≤ Module.finrank (Subring.center D) D := by
  let : Field (Subring.center D) := (IsSimpleRing.isField_center D).toField
  let : Field (Subring.center D') := (IsSimpleRing.isField_center D').toField
  let : Algebra.IsCentral (Subring.center D') D' := PICentralSimple.isCentral_center D'
  let : Algebra.IsCentral (Subring.center D') (Matrix (Fin k) (Fin k) D') :=
    Algebra.IsCentral.matrix _ _ _
  let q' : B ⧸ RingHom.ker f →+* Matrix (Fin k) (Fin k) D' := Ideal.Quotient.lift _ q hker
  have hq' : Function.Surjective q' := fun a => by
    obtain ⟨x, hx⟩ := hq a
    exact ⟨Ideal.Quotient.mk _ x, hx⟩
  have hdim := centralDimension_le_of_subquotient (K := Subring.center D)
    (L := Subring.center D') f.kerLift f.kerLift_injective q' hq'
  rw [Module.finrank_matrix, Fintype.card_fin] at hdim
  exact hdim

end DartLean.PIRowen
