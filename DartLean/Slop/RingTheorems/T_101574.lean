module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def

import DartLean.Slop.Socle.ModuleSocle
import Mathlib.RingTheory.FiniteLength
import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

namespace DartLean

/-! # A finitely generated nonzero right socle forces a left socle

For a semilocal ring with nil Jacobson radical, descend among submodules of the
right socle to find a nonzero element killed on the left by the radical.
-/

open LinearMap in
private theorem exists_ne_zero_mul_jacobson_eq_zero {S : Type*} [Ring S]
    (hnil : P_22 S) (hfg : (Ring.socle S).FG) (hne : Ring.socle S ≠ ⊥) :
    ∃ v : S, v ≠ 0 ∧ ∀ x ∈ Ring.jacobson S, v * x = 0 := by
  let L := Ring.socle S
  let J := Ring.jacobson S
  have : Module.Finite S L := Module.Finite.of_fg hfg
  have : IsArtinian S L := inferInstance
  let m (a : S) : L →ₗ[S] L :=
    codRestrict L ((mulRight S a).comp L.subtype)
      (fun v => Ideal.mul_mem_right a L v.property)
  have hm (a : S) (v : L) : ((m a v : L) : S) = (v : S) * a := rfl
  have hcomp (a b : S) : (m b).comp (m a) = m (a * b) :=
    LinearMap.ext fun v => Subtype.ext (mul_assoc (v : S) a b)
  let A : Set (Submodule S L) := {W | W ≠ ⊥ ∧ ∀ a, W.map (m a) ≤ W}
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨W, ⟨hW, hstable⟩, hmin⟩ :=
    IsArtinian.set_has_minimal A ⟨⊤, top_ne_bot, fun _ => le_top⟩
  have hkill : ∀ x ∈ J, W.map (m x) = ⊥ := by
    by_contra! h
    let B : Set (Submodule S L) := {U | U ≠ ⊥ ∧ ∃ x ∈ J, U = W.map (m x)}
    obtain ⟨x, hx, hx0⟩ := h
    obtain ⟨V, ⟨hV, y, hy, rfl⟩, hVmin⟩ :=
      IsArtinian.set_has_minimal B ⟨W.map (m x), hx0, x, hx, rfl⟩
    let V := W.map (m y)
    -- If the image under multiplication by `a*y` stayed nonzero, minimality
    -- would force that nilpotent multiplication to be surjective on `V`.
    have hz (a : S) : V.map (m (a * y)) = ⊥ := by
      by_contra hZ
      have hmap : V.map (m (a * y)) = W.map (m (y * (a * y))) := by
        rw [← Submodule.map_comp, hcomp]
      have hle : V.map (m (a * y)) ≤ V := by
        rw [hmap, ← mul_assoc, ← hcomp, Submodule.map_comp]
        exact Submodule.map_mono (hstable (y * a))
      have heq : V.map (m (a * y)) = V :=
        eq_of_le_of_not_lt hle (fun hh => hVmin _ ⟨hZ, _, J.mul_mem_left _ (J.mul_mem_left _ hy),
          hmap⟩ hh)
      have hpre (v : L) (hv : v ∈ V) (n : ℕ) :
          ∃ w ∈ V, (w : S) * (a * y)^n = (v : S) := by
        induction n generalizing v with
        | zero => exact ⟨v, hv, by simp⟩
        | succ n ih =>
          obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp (heq.symm ▸ hv)
          obtain ⟨w, hw, hwv⟩ := ih u hu
          exact ⟨w, hw, by rw [pow_succ, ← mul_assoc, hwv, hm]⟩
      obtain ⟨n, hn⟩ := hnil (a * y) (J.mul_mem_left _ hy)
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      obtain ⟨w, -, hw⟩ := hpre v hv n
      exact hv0 (Subtype.ext (by simpa [hn] using hw.symm))
    -- The vectors in `W` whose right multiples are all killed by `y`
    -- form a stable submodule containing the nonzero image `V`.
    let U : Submodule S L := W ⊓ ⨅ a : S, LinearMap.ker (m (a * y))
    have hVU : V ≤ U := by
      intro v hv
      refine ⟨hstable y hv, (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_⟩
      have hmem : m (a * y) v ∈ V.map (m (a * y)) := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      exact (Submodule.mem_bot S).mp (hz a ▸ hmem)
    have hU : U ∈ A := by
      refine ⟨fun h => hV (le_bot_iff.mp (h ▸ hVU)), fun a v hv => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      have hw' : ∀ b : S, m (b * y) w = 0 := fun b =>
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hw.2 b)
      refine ⟨hstable a (Submodule.mem_map.mpr ⟨w, hw.1, rfl⟩),
        (Submodule.mem_iInf _).mpr fun b => LinearMap.mem_ker.mpr ?_⟩
      rw [← LinearMap.comp_apply, hcomp, ← mul_assoc, hw']
    have hUW : U = W :=
      eq_of_le_of_not_lt inf_le_left (hmin U hU)
    apply hV
    apply le_bot_iff.mp
    rintro v ⟨w, hw, rfl⟩
    have hwU : w ∈ U := hUW.symm ▸ hw
    have := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hwU.2 (1 : S))
    simpa only [one_mul, Submodule.mem_bot] using this
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨v, fun h => hv0 (Subtype.ext h), fun x hx => ?_⟩
  have hmem : m x v ∈ W.map (m x) := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
  have hzero : m x v = 0 := (Submodule.mem_bot S).mp (hkill x hx ▸ hmem)
  exact congrArg (fun w : L => (w : S)) hzero

/-- A semilocal ring with nil Jacobson radical and finitely generated nonzero
right socle has nonzero left socle. -/
@[dart_ring_theorem]
theorem T_101574 {R : Type*} [Ring R] :
    P_22 R ∧ P_24 R ∧ P_99.right R ∧ P_100.right R → P_100.left R := by
  rintro ⟨hnil, hlocal, hfg, hne⟩
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hlocal
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨v, hv, hkill⟩ := exists_ne_zero_mul_jacobson_eq_zero (P_22.symmetric hnil) hfg hne
  have hvs : v.unop ∈ Ring.socle R := by
    apply rightAnnihilatorIdeal_jacobson_le_socle R
    exact mem_rightAnnihilatorIdeal.mpr fun x hx =>
      congrArg MulOpposite.unop (hkill (MulOpposite.op x)
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx))
  intro h
  exact hv (MulOpposite.unop_injective ((Submodule.mem_bot R).mp (h ▸ hvs)))

end DartLean
