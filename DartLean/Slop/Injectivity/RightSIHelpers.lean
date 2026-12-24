module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_179.Def
public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.MininjectiveHelpers
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.RingTheorems.T_100691

@[expose] public section

universe u

namespace DartLean
namespace RightSIHelpers

open MulOpposite

/-! # Shared helpers for right simple-injective socle/mininjectivity rules

* `mem_socle_of_mem_socle_op`: right mininjectivity sends minimal right ideals to minimal left
  ideals, so the right socle is contained in the left socle (mirror of
  `MinInjHelpers.op_mem_socle`; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
  Theorem 2.21(a)).
* `socle_mul_jacobson_eq_zero`: in a left mininjective ring the Jacobson radical annihilates the
  left socle on the right (from `op_mem_socle` in the opposite ring).
* `multiplicityFree_of_P_33_of_P_107_left`: an NI left simple-injective ring has
  multiplicity-free left socle; if two independent minimal left ideals are
  isomorphic, projecting onto a maximal complement and using `P_33` puts a nonzero element in
  `J(R)` that should annihilate the first minimal ideal.
-/

variable {R : Type u} [Ring R]

/-- Under right mininjectivity, the right socle is contained in the left socle. -/
theorem mem_socle_of_mem_socle_op (hmi : P_179.right R) {y : Rᵐᵒᵖ}
    (hy : y ∈ Ring.socle Rᵐᵒᵖ) : y.unop ∈ Ring.socle R := by
  have h := MinInjHelpers.op_mem_socle (R := Rᵐᵒᵖ) hmi hy
  have h' := (mem_socle_congr (RingEquiv.opOp R) (z := op y)).mp h
  simpa using h'

/-- In a left mininjective ring, the left socle is annihilated on the right by the Jacobson
radical. -/
theorem socle_mul_jacobson_eq_zero (hmi : P_179.left R) {s j : R}
    (hs : s ∈ Ring.socle R) (hj : j ∈ Ring.jacobson R) : s * j = 0 := by
  have hs' : op s ∈ Ring.socle Rᵐᵒᵖ := MinInjHelpers.op_mem_socle hmi hs
  have hj' : op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  have h := jacobson_mul_socle_eq_zero (R := Rᵐᵒᵖ) hj' hs'
  exact MulOpposite.op_injective (by simpa [op_mul] using h)

/-- In an NI ring, `a * b = 0` implies `a * t * b` is nilpotent. -/
theorem isNilpotent_mul_mul_of_mul_eq_zero (hNI : P_33 R) {a b : R} (hab : a * b = 0) (t : R) :
    IsNilpotent (a * t * b) := by
  have hba : IsNilpotent (b * a) := ⟨2, by
    rw [pow_two]
    calc b * a * (b * a) = b * (a * b) * a := by simp only [mul_assoc]
      _ = 0 := by rw [hab, mul_zero, zero_mul]⟩
  have h1 : IsNilpotent (a * t * (b * a)) :=
    hNI.2.1 (b * a) (a * t) hba
  have h2 : IsNilpotent ((a * t * (b * a)) * (t * b)) :=
    hNI.2.2 (a * t * (b * a)) (t * b) h1
  have h3 : IsNilpotent ((a * t * b) ^ 2) := by
    convert h2 using 1
    simp only [pow_two]
    noncomm_ring
  exact IsNilpotent.of_pow (m := 2) h3

/-- **Multiplicity-free left socle for NI left simple-injective rings** (mirrored):
two independent isomorphic minimal left ideals are impossible. -/
theorem false_of_independent_isomorphic_isAtom (hNI : P_33 R) (hsi : P_107.left R)
    {u v : R} (hu : IsAtom (Ideal.span ({u} : Set R)))
    (hv : IsAtom (Ideal.span ({v} : Set R)))
    (hind : v ∉ Ideal.span ({u} : Set R))
    (hl : ∀ r : R, r * u = 0 → r * v = 0) : False := by
  classical
  let U : Ideal R := Ideal.span {u}
  let V : Ideal R := Ideal.span {v}
  have hUV : Disjoint U V := by
    rw [disjoint_iff]
    by_contra hne
    have hle : U ⊓ V ≤ V := inf_le_right
    rcases hv.le_iff.mp hle with hbot | heq
    · exact hne hbot
    · have hvU : v ∈ U := by
        have hvV : v ∈ V := Ideal.mem_span_singleton_self v
        have : v ∈ U ⊓ V := heq ▸ hvV
        exact this.1
      exact hind hvU
  obtain ⟨K, hVK, hKmax⟩ := exists_maximal_disjoint_of_le (a := V) (b := U) hUV
  have hKU : Disjoint K U := hKmax.1.symm
  have hU : IsSimpleModule R U := isSimpleModule_iff_isAtom.mpr hu
  obtain ⟨a₁, ha₁K, ha₁U⟩ := FIInjective.exists_mul_of_disjoint_of_extends hKU
    (fun T f hf => hsi T f (by rw [hf]; exact hU))
  have hfixu : u * a₁ = u := ha₁U u (Ideal.mem_span_singleton_self u)
  have hkillv : v * a₁ = 0 := ha₁K v (hVK (Ideal.mem_span_singleton_self v))
  let W : Ideal R := Ideal.span {a₁}
  have hWV : Disjoint W V := by
    rw [disjoint_iff_inf_le]
    intro y hy
    rw [Submodule.mem_bot]
    by_contra hy0
    have hyW : y ∈ W := hy.1
    have hyV : y ∈ V := hy.2
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyW
    have hrK : r ∉ K := fun hr => hy0 (ha₁K r hr)
    have hnot : ¬ Disjoint U (K ⊔ Ideal.span ({r} : Set R)) := fun hd => by
      have hle := hKmax.2 hd (le_sup_left : K ≤ K ⊔ Ideal.span {r})
      have hrSup : r ∈ K ⊔ Ideal.span ({r} : Set R) :=
        (le_sup_right : Ideal.span ({r} : Set R) ≤ K ⊔ Ideal.span {r})
          (Ideal.mem_span_singleton_self r)
      exact hrK (hle hrSup)
    rw [disjoint_iff] at hnot
    have hne : U ⊓ (K ⊔ Ideal.span {r}) ≠ ⊥ := hnot
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hsU, hsKU⟩ := Submodule.mem_inf.mp hs
    obtain ⟨k, hkK, z, hz, hskz⟩ := Submodule.mem_sup.mp hsKU
    obtain ⟨b, hbz⟩ := Ideal.mem_span_singleton'.mp hz
    have hsa : s * a₁ = s := ha₁U s hsU
    have hk0 : k * a₁ = 0 := ha₁K k hkK
    have hsb : s = b * (r * a₁) := by
      calc s = s * a₁ := hsa.symm
        _ = (k + z) * a₁ := by rw [hskz]
        _ = k * a₁ + z * a₁ := add_mul k z a₁
        _ = z * a₁ := by rw [hk0, zero_add]
        _ = (b * r) * a₁ := by rw [← hbz]
        _ = b * (r * a₁) := mul_assoc b r a₁
    have hsV : s ∈ V := by
      rw [hsb]
      exact V.mul_mem_left b hyV
    exact hs0 ((Submodule.disjoint_def.mp hUV) s hsU hsV)
  have hV : IsSimpleModule R V := isSimpleModule_iff_isAtom.mpr hv
  obtain ⟨a₂, ha₂W, ha₂V⟩ := FIInjective.exists_mul_of_disjoint_of_extends hWV
    (fun T f hf => hsi T f (by rw [hf]; exact hV))
  have hprod : a₁ * a₂ = 0 := ha₂W a₁ (Ideal.mem_span_singleton_self a₁)
  have hfixv : v * a₂ = v := ha₂V v (Ideal.mem_span_singleton_self v)
  obtain ⟨c, hc⟩ := MinInjKasch.exists_eq_mul_of_P_107 hsi hv hl
  have hnil : IsNilpotent (a₁ * c * a₂) :=
    isNilpotent_mul_mul_of_mul_eq_zero hNI hprod c
  have hmi : P_179.left R := MinInjKasch.P_179_left_of_P_107 hsi
  have hJ : a₁ * c * a₂ ∈ Ring.jacobson R :=
    NITNilTwoPrimal.mem_jacobson_of_isNilpotent hNI hnil
  have huS : u ∈ Ring.socle R :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hu) (Ideal.mem_span_singleton_self u)
  have h0 : u * (a₁ * c * a₂) = 0 := socle_mul_jacobson_eq_zero hmi huS hJ
  have hval : u * (a₁ * c * a₂) = v := by
    calc u * (a₁ * c * a₂) = (u * a₁) * c * a₂ := by noncomm_ring
      _ = u * c * a₂ := by rw [hfixu]
      _ = v * a₂ := by rw [← hc]
      _ = v := hfixv
  have hvzero : v = 0 := by rw [← hval]; exact h0
  have hvne : v ≠ 0 := by
    intro hzero
    exact hv.1 (by rw [hzero]; simp)
  exact hvne hvzero

/-- Ideal-level multiplicity-free statement: two independent simple left ideals cannot be
isomorphic. -/
theorem false_of_independent_isomorphic_isSimpleModule (hNI : P_33 R) (hsi : P_107.left R)
    {S T : Ideal R} (hS : IsSimpleModule R S) (hT : IsSimpleModule R T)
    (hdis : Disjoint S T) (e : S ≃ₗ[R] T) : False := by
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (isSimpleModule_iff_isAtom.mp hS).1
  have hSu : Ideal.span ({u} : Set R) = S :=
    (SimpleInjectiveRules.eq_span_of_isAtom (isSimpleModule_iff_isAtom.mp hS) huS hu0).symm
  let v : R := e ⟨u, huS⟩
  have hvT : v ∈ T := (e ⟨u, huS⟩).property
  have hv0 : v ≠ 0 := by
    intro h0
    have hzero : (⟨u, huS⟩ : S) = 0 := by
      apply e.injective
      apply Subtype.ext
      simpa [v] using h0
    exact hu0 (congrArg Subtype.val hzero)
  have hTv : Ideal.span ({v} : Set R) = T :=
    (SimpleInjectiveRules.eq_span_of_isAtom (isSimpleModule_iff_isAtom.mp hT) hvT hv0).symm
  have hind : v ∉ Ideal.span ({u} : Set R) := by
    intro hmem
    rw [hSu] at hmem
    exact hv0 ((Submodule.disjoint_def.mp hdis) v hmem hvT)
  have hl : ∀ r : R, r * u = 0 → r * v = 0 := by
    intro r hr
    have hru : r • (⟨u, huS⟩ : S) = 0 := Subtype.ext (by simpa using hr)
    have := congrArg Subtype.val (map_smul e r ⟨u, huS⟩)
    rw [hru, map_zero] at this
    simpa [v] using this.symm
  have hu' : IsAtom (Ideal.span ({u} : Set R)) := by
    rw [hSu]; exact isSimpleModule_iff_isAtom.mp hS
  have hv' : IsAtom (Ideal.span ({v} : Set R)) := by
    rw [hTv]; exact isSimpleModule_iff_isAtom.mp hT
  exact false_of_independent_isomorphic_isAtom hNI hsi hu' hv' hind hl

end RightSIHelpers
end DartLean
