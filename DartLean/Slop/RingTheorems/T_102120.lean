module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingTheorems.T_102120.BasicStructure
public import DartLean.Slop.RingTheorems.T_102120.LayerPairings
public import DartLean.Slop.RingTheorems.T_102120.RankDefects

@[expose] public section

/-! # A semiprimary criterion for semilocal left dual rings

Right semi-Noetherianity first gives right Kasch, hence a common left and right socle.
The radical image argument then reduces nilpotence to ascending chain conditions
on the bimodule layers of the radical. In a full basic corner, multiplication
into the common socle pairs the division-ring blocks of successive reciprocal
layers. The finite right length of the socle gives the finite scalar degrees
used to prove stabilization of these blocks.
Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 6.36 and Lemma 5.49 supply
the background for the semiperfectness and annihilator-type arguments.
-/

namespace DartLean

open MulOpposite SemilocalDualRadical

universe u

variable {R : Type u} [Ring R]

private theorem radical_block_stabilizes {d : ℕ} {D : Fin d → Type u}
    [∀ i, DivisionRing (D i)] (E : R ⧸ Ring.jacobson R ≃+* ∀ i, D i)
    (hd : P_91.left R) (h24 : P_24 R) (hK : P_81.right R) (hs : P_99.right R)
    (n : ℕ) (hann : rAnnOp (layerAnn R n) = _root_.NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n))
    (f : ℕ → Submodule R (IdealLayer (radicalPower R n).asIdeal (radicalPower R (n + 1)).asIdeal))
    (hf : Monotone f) (hr : ∀ t, RightStableLayer (radicalPower R n) (radicalPower R (n + 1)) (f t))
    (i j : Fin d) :
    let M := IdealLayer (radicalPower R n).asIdeal (radicalPower R (n + 1)).asIdeal
    letI : Module Rᵐᵒᵖ M := rightLayerModule (radicalPower R n) (radicalPower R (n + 1))
    letI : SMulCommClass R Rᵐᵒᵖ M :=
      rightLayer_smulCommClass (radicalPower R n) (radicalPower R (n + 1))
    letI : Module (∀ i, D i) M := topModule E (radicalLayer_torsion_left n)
    letI : Module (∀ i, D i)ᵐᵒᵖ M := topRightModule E (radicalLayer_torsion_right n)
    letI : SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M :=
      top_smulCommClass E (radicalLayer_torsion_left n) (radicalLayer_torsion_right n)
    ∃ m, ∀ t ≥ m, basicBlockSubmodule D M i j (topSubmodule E (radicalLayer_torsion_left n) (f t)) =
      basicBlockSubmodule D M i j (topSubmodule E (radicalLayer_torsion_left n) (f m)) := by
  let I := radicalPower R n
  let K := radicalPower R (n + 1)
  let G := regularLayer I K
  let V := reciprocalLayer I K
  let Q := reciprocalLayer (reciprocal K) (reciprocal I)
  let hG := radicalLayerTop (R := R) n
  let hV := reciprocalRadicalLayerTop hd h24 hK n
  let hQ := secondReciprocalRadicalLayerTop hd h24 hK hann
  let := hG.moduleLeft E
  let := hG.moduleRight E
  let := hG.smulComm E
  let := hV.moduleLeft E
  let := hV.moduleRight E
  let := hV.smulComm E
  let := hQ.moduleLeft E
  let := hQ.moduleRight E
  let := hQ.smulComm E
  let := socleLeftModule E h24
  let := socleRightModule E hd h24 hK
  let := socleComm E hd h24 hK
  obtain ⟨socle⟩ := basicSocleMatching E hd h24 hK hs
  have hKI : K ≤ I := radicalPower_succ_le n
  have hp (y : V) (x : G) : layerPair I K y x ∈ Ring.socle R := by
    rw [← layerAnn_one_eq_socle hd h24 hK]
    exact radicalPair_mem_socle hd h24 hK n y x
  let p := layerBlockCutter E hd h24 hK hKI hG hV hp socle
  let q := layerBlockCutter E hd h24 hK (reciprocal_antitone hKI) hV hQ
    (reciprocalRadicalPair_mem_socle hd h24 hK hann) socle
  have hI : I = reciprocal (reciprocal I) := by
    change radicalPower R n = reciprocal (reciprocal (radicalPower R n))
    rw [reciprocal_radicalPower hd h24 hK n, reciprocal_layerAnn hann]
  have hquot := rank_basicBlock_layerTop_quotient E hI
    (radicalPower_le_reciprocal_rec hd h24 hK (n + 1)) hG hQ
  let g (t : ℕ) := basicBlockSubmodule D G i j (topSubmodule E hG.left (f t))
  have hg : Monotone g := by
    intro a b hab
    apply basicBlockSubmodule_mono
    exact hf hab
  have hgr (t : ℕ) (a : (D j)ᵐᵒᵖ) (x : basicBlock D G i j) (hx : x ∈ g t) :
      a • x ∈ g t := by
    let := rightLayerModule I K
    obtain ⟨r, hrmap⟩ := topMap_surjective E (Pi.single j a.unop)
    change (↑(a • x) : G) ∈ topSubmodule E hG.left (f t)
    rw [basicBlock_coe_op_smul, ← hrmap, topRightModule_smul E hG.right]
    exact hr t r x hx
  change ∃ m, ∀ t ≥ m, g t = g m
  refine radicalCycle_stabilizes
    (G := fun a b => ↥(basicBlock D G a b))
    (V := fun a b => ↥(basicBlock D V a b))
    (Q := fun a b => ↥(basicBlock D Q a b))
    socle.perm socle.rightEmbedding socle.finiteRightScalars ?_ ?_ ?_ i j g ?_ ?_
  · exact p
  · exact q
  · exact hquot
  · exact hg
  · exact hgr

private theorem later_radical_layer_acc {d : ℕ} {D : Fin d → Type u}
    [∀ i, DivisionRing (D i)] (E : R ⧸ Ring.jacobson R ≃+* ∀ i, D i)
    (hd : P_91.left R) (h24 : P_24 R) (hK : P_81.right R) (hs : P_99.right R)
    (n : ℕ) (hann : rAnnOp (layerAnn R n) = _root_.NCAdicCompletion.opIdeal' (Ring.jacobson R ^ n)) :
    IntervalACC (radicalPower R (n + 1)) (radicalPower R n) := by
  classical
  apply intervalACC_of_rightStableLayers
  intro f hf hr
  let I := radicalPower R n
  let K := radicalPower R (n + 1)
  let M := IdealLayer I.asIdeal K.asIdeal
  let : Module Rᵐᵒᵖ M := rightLayerModule I K
  let hl := radicalLayer_torsion_left (R := R) n
  let hr' := radicalLayer_torsion_right (R := R) n
  let : SMulCommClass R Rᵐᵒᵖ M := rightLayer_smulCommClass I K
  let : Module (∀ i, D i) M := topModule E hl
  let : Module (∀ i, D i)ᵐᵒᵖ M := topRightModule E hr'
  let : SMulCommClass (∀ i, D i) (∀ i, D i)ᵐᵒᵖ M := top_smulCommClass E hl hr'
  let g (t : ℕ) : Submodule (∀ i, D i) M := topSubmodule E hl (f t)
  have hg (t : ℕ) (a : (∀ i, D i)ᵐᵒᵖ) {x : M} (hx : x ∈ g t) : a • x ∈ g t := by
    obtain ⟨r, hrmap⟩ := topMap_surjective E a.unop
    rw [← op_unop a, ← hrmap, topRightModule_smul E hr']
    exact hr t r x hx
  obtain ⟨m, hm⟩ := stabilizes_of_basicBlockSubmodule_stabilizes D M g hg
    (radical_block_stabilizes E hd h24 hK hs n hann f hf hr)
  refine ⟨m, fun t ht => ?_⟩
  ext x
  change x ∈ g t ↔ x ∈ g m
  rw [hm t ht]

private theorem semiprimary_basic {d : ℕ} {D : Fin d → Type u} [∀ i, DivisionRing (D i)]
    (E : R ⧸ Ring.jacobson R ≃+* ∀ i, D i)
    (hd : P_91.left R) (h24 : P_24 R) (hsn : P_176.right R) (hs : P_99.right R) :
    P_20 R := by
  have hK := right_kasch hd h24 hsn
  have hacc : ∀ n, IntervalACC (radicalPower R n) ⊤ := by
    apply intervalACC_radicalPowers hd h24 hK
    intro n hann
    by_cases hn : n = 0
    · subst n
      intro f hf hlo hhi
      exact intervalACC_top_at_one h24 f hf hlo (fun _ => le_top)
    · exact later_radical_layer_acc E hd h24 hK hs n hann
  have hstab := exists_stable_radicalImage_of_annihilator_acc hd
    (fun k => opposite_chain_stabilizes (hacc k))
  exact ⟨isSemisimpleRing_top h24, isNilpotent_of_radicalImages_stabilize hsn
    (fun n => rAnnOp_layerAnn_of_intervalACC hd h24 hK (hacc n)) hstab⟩

@[dart_ring_theorem]
theorem T_102120 : P_91.left R ∧ P_24 R ∧ P_176.right R ∧ P_99.right R → P_20 R := by
  rintro ⟨hd, h24, hsn, hs⟩
  refine semiprimary_of_basic_case ?_ hd h24 hsn hs
  intro A _ hd' h24' hsn' hs' d D _ E
  exact semiprimary_basic E hd' h24' hsn' hs'

theorem T_102120_mirror : P_91.right R ∧ P_24 R ∧ P_176.left R ∧ P_99.left R → P_20 R := by
  rintro ⟨hd, h24, hsn, hs⟩
  exact (P_20.symmetric_iff R).mpr <| T_102120 (R := Rᵐᵒᵖ)
    ⟨hd, P_24.symmetric h24, RingProperty.right_op_of_left R hsn,
      RingProperty.right_op_of_left R hs⟩

end DartLean
