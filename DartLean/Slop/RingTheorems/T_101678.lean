module

public import DartLean.Slop.CSContinuous.CSKaschSocle
public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.QuasiFrobenius.KaschACCPHelpers
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.Socle.SocleAtom
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

/-! # Quasi-duo Kasch CS rings are semiperfect

A left Kasch, left CS ring has finite essential left socle by the
Gómez Pardo–Guil Asensio theorem. The simple socles of a finite primitive
decomposition then represent all simple left modules. If each primitive
idempotent survives in a division quotient, those quotients represent distinct
simple left modules and exhaust the list. Each primitive corner is local.

The proof uses the left CS property of left Ikeda–Nakayama rings in place of
the full annihilator identity. No published source for the exact rule is known; compare
Nicholson–Yousif and Camillo–Nicholson–Yousif for ingredients.
-/

namespace DartLean

open TauCeti
open MulOpposite
open scoped BigOperators

universe u

namespace KaschCSQuasiDuo

variable {R : Type u} [Ring R]

/-- Every left simple type in a left Kasch, left CS ring is represented by
the socle of a member of its finite primitive decomposition. -/
theorem exists_primitive_simple_representatives (hK : P_81.left R) (hCS : P_110.left R) :
    ∃ (l : List R) (S : Fin l.length → Ideal R),
      (∀ e ∈ l, TauCeti.IsPrimitiveIdempotent e) ∧
      l.Pairwise (fun a b => a * b = 0 ∧ b * a = 0) ∧ l.sum = 1 ∧
      (∀ i, IsSimpleModule R (S i)) ∧
      (∀ I : Ideal R, IsSimpleModule R I → ∃ i, Nonempty (I ≃ₗ[R] S i)) := by
  classical
  obtain ⟨hfg, hess⟩ := CSKasch.p99_p101_left_of_cs_kasch hCS hK
  have : Module.Finite R (Ring.socle R) := Module.Finite.of_fg hfg
  have hess' : IsEssential (Ring.socle R) := hess
  have hdim : P_85.left R := FPFDeltaStar.hasFiniteUniformDimension_of_isEssential
    (hasFiniteUniformDimension_of_isNoetherian (R := R) (M := Ring.socle R))
    (Ring.socle R).injective_subtype (by simpa only [Submodule.range_subtype] using hess')
  obtain ⟨l, hprim, horth, -, hsum⟩ :=
    exists_splitsIntoPrimitives_one (T_114 (Or.inl hdim))
  let E : Fin l.length → R := fun i => l.get i
  have hE (i : Fin l.length) : TauCeti.IsPrimitiveIdempotent (E i) :=
    hprim _ (l.get_mem i)
  have hu (i : Fin l.length) : IsUniformSubmodule (Ideal.span {E i} : Ideal R) :=
    CSOrthFinite.isUniformSubmodule_span (isCSRing_of_P_110 hCS) (hE i)
  have hex (i : Fin l.length) :
      ∃ S : Ideal R, S ≤ Ideal.span {E i} ∧ IsSimpleModule R S := by
    obtain ⟨S, hS, hle⟩ := SocleAtom.exists_isAtom_le_of_le_socle
      (K := Ring.socle R ⊓ Ideal.span {E i}) inf_le_left (hess' _ (hu i).1)
    exact ⟨S, hle.trans inf_le_right, isSimpleModule_iff_isAtom.mpr hS⟩
  choose S hSle hS using hex
  refine ⟨l, S, hprim, horth, hsum, hS, ?_⟩
  intro I hI
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (isSimpleModule_iff_isAtom.mp hI).1
  have hsumE : ∑ i, E i = 1 := by
    simpa [E, ← List.sum_ofFn, List.ofFn_get] using hsum
  obtain ⟨i, hi⟩ : ∃ i, x * E i ≠ 0 := by
    by_contra! h
    apply hx0
    rw [← mul_one x, ← hsumE, Finset.mul_sum]
    exact Finset.sum_eq_zero (fun i _ => h i)
  let f : R →ₗ[R] R := LinearMap.mulRight R (E i)
  obtain ⟨hmap, ⟨eqv⟩⟩ := CSKasch.map_simple hI f hx (show f x ≠ 0 from hi)
  have hmaple : Submodule.map f I ≤ Ideal.span {E i} := by
    rintro _ ⟨z, _, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hatom := isSimpleModule_iff_isAtom.mp hmap
  have hatom' := isSimpleModule_iff_isAtom.mp (hS i)
  have hmeet := (hu i).2 _ _ hmaple (hSle i) hatom.1 hatom'.1
  have heq₁ : Submodule.map f I ⊓ S i = Submodule.map f I :=
    (hatom.le_iff.mp inf_le_left).resolve_left hmeet
  have heq₂ : Submodule.map f I ⊓ S i = S i :=
    (hatom'.le_iff.mp inf_le_right).resolve_left hmeet
  have heq := heq₁.symm.trans heq₂
  exact ⟨i, ⟨eqv.symm.trans (LinearEquiv.ofEq _ _ heq)⟩⟩

private theorem eq_of_quotient_equiv {I M : Ideal R} [M.IsTwoSided] (hI : I.IsMaximal)
    (hM : M.IsMaximal) (g : (R ⧸ M) ≃ₗ[R] (R ⧸ I)) : I = M := by
  refine (hM.eq_of_le hI.ne_top ?_).symm
  intro a ha
  have hkill (q : R ⧸ M) : a • q = 0 := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk M (a * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (M.mul_mem_right r ha)
  have hg (q : R ⧸ I) : a • q = 0 := by
    obtain ⟨p, rfl⟩ := g.surjective q
    rw [← g.map_smul, hkill, map_zero]
  have hk := hg (I.mkQ 1)
  change a • (Submodule.Quotient.mk 1 : R ⧸ I) = 0 at hk
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one] at hk
  exact hk

/-- If every nonzero idempotent survives in a two-sided maximal left quotient,
a left Kasch, left CS ring is semiperfect. -/
theorem semiperfect_of_exists_maximal (hK : P_81.left R) (hCS : P_110.left R)
    (hsep : ∀ e : R, IsIdempotentElem e → e ≠ 0 →
      ∃ M : Ideal R, M.IsMaximal ∧ M.IsTwoSided ∧ e ∉ M) : P_25 R := by
  classical
  obtain ⟨l, S, hprim, horth, hsum, hS, hclass⟩ :=
    exists_primitive_simple_representatives hK hCS
  let E : Fin l.length → R := fun i => l.get i
  have hE (i : Fin l.length) : TauCeti.IsPrimitiveIdempotent (E i) :=
    hprim _ (l.get_mem i)
  choose M hM hMtwo hEM using fun i => hsep (E i) (hE i).isIdempotentElem (hE i).ne_zero
  let (i : Fin l.length) : (M i).IsTwoSided := hMtwo i
  let (i : Fin l.length) : (M i).IsMaximal := hM i
  let (i : Fin l.length) : DivisionRing (R ⧸ M i) := Ideal.Quotient.divisionRing _
  let q (i : Fin l.length) : R →+* R ⧸ M i := Ideal.Quotient.mk (M i)
  have hq (i : Fin l.length) : q i (E i) = 1 :=
    (IsIdempotentElem.map (hE i).isIdempotentElem (q i)).eq_zero_or_one.resolve_left
      (fun h => hEM i (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hq' {i j : Fin l.length} (hij : i ≠ j) : q j (E i) = 0 := by
    have hz : E i * E j = 0 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (List.pairwise_iff_get.mp horth i j h).1
      · exact (List.pairwise_iff_get.mp horth j i h).2
    simpa only [map_mul, hq j, mul_one, map_zero] using congrArg (q j) hz
  have hreps (I : Ideal R) (hI : I.IsMaximal) : ∃ i, Nonempty ((R ⧸ I) ≃ₗ[R] S i) := by
    obtain ⟨A, hA, ⟨g⟩⟩ := hK (R ⧸ I) (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI))
    obtain ⟨i, ⟨g'⟩⟩ := hclass A hA
    exact ⟨i, ⟨g.trans g'⟩⟩
  choose idx hidx using fun i => hreps (M i) (hM i)
  have hi : Function.Injective idx := by
    intro i j hij
    by_contra hne
    obtain ⟨g⟩ := hidx i
    obtain ⟨g'⟩ := hidx j
    rw [hij] at g
    have h := eq_of_quotient_equiv (hM i) (hM j) (g'.trans g.symm)
    exact hEM i (h ▸ Ideal.Quotient.eq_zero_iff_mem.mp (hq' hne))
  have hall (I : Ideal R) (hI : I.IsMaximal) : ∃ i, I = M i := by
    obtain ⟨j, ⟨g⟩⟩ := hreps I hI
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hi j
    obtain ⟨g'⟩ := hidx i
    rw [hi] at g'
    exact ⟨i, eq_of_quotient_equiv hI (hM i) (g'.trans g.symm)⟩
  have hJ (a : R) : a ∈ Ring.jacobson R ↔ ∀ i, q i a = 0 := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    exact ⟨fun h i => Ideal.Quotient.eq_zero_iff_mem.mpr (h _ (hM i)), fun h I hI => by
      obtain ⟨i, rfl⟩ := hall I hI
      exact Ideal.Quotient.eq_zero_iff_mem.mp (h i)⟩
  have hlocal (i : Fin l.length) : IsLocalIdempotent (E i) := by
    have he := (hE i).isIdempotentElem
    have leftInv (a : R) (hae : a * E i = a) (h0 : q i a ≠ 0) :
        ∃ b : R, E i * b = b ∧ b * E i = b ∧ b * a = E i := by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((q i a)⁻¹)
      let c := E i * b * E i
      have hc : q i c = (q i a)⁻¹ := by
        change q i (E i * b * E i) = _
        rw [map_mul, map_mul, hq, one_mul, mul_one]
        exact hb
      have hec : E i * c = c := by simp only [c, ← mul_assoc, he.eq]
      have hce : c * E i = c := by simp only [c, mul_assoc, he.eq]
      have hrad : E i - c * a ∈ Ring.jacobson R := by
        apply (hJ _).mpr
        intro j
        by_cases hij : i = j
        · subst j
          rw [map_sub, map_mul, hc, hq, inv_mul_cancel₀ h0, sub_self]
        · have hz : q j c = 0 := by
            simpa only [map_mul, hq' hij, zero_mul] using (congrArg (q j) hec).symm
          rw [map_sub, map_mul, hq' hij, hz, zero_mul, sub_self]
      obtain ⟨d, hed, -, -, hd⟩ := exists_corner_inv_sub_of_mem_jacobson he
        (show E i * (E i - c * a) = E i - c * a by rw [mul_sub, he.eq, ← mul_assoc, hec])
        (show (E i - c * a) * E i = E i - c * a by rw [sub_mul, he.eq, mul_assoc, hae])
        hrad
      refine ⟨d * c, by rw [← mul_assoc, hed], by rw [mul_assoc, hce], ?_⟩
      simpa only [sub_sub_cancel, mul_assoc] using hd
    refine isLocalIdempotent_of_leftInv_dichotomy he (hE i).ne_zero fun a _ hae => ?_
    by_cases h0 : q i a = 0
    · exact Or.inr (leftInv (E i - a) (by rw [sub_mul, he.eq, hae]) (by rw [map_sub, hq, h0, sub_zero]; exact one_ne_zero))
    · exact Or.inl (leftInv a hae h0)
  exact KaschACCP.P_25_of_isSemiperfectRing (isSemiperfectRing_of_sum_local
    (fun e he => Or.inr (by
      obtain ⟨i, rfl⟩ := List.get_of_mem he
      exact hlocal i)) hsum)

theorem exists_maximal_of_quasiDuo (hqd : P_96.left R) (e : R) (he : IsIdempotentElem e)
    (h0 : e ≠ 0) : ∃ M : Ideal R, M.IsMaximal ∧ M.IsTwoSided ∧ e ∉ M := by
  have hJ : e ∉ Ring.jacobson R :=
    fun h => h0 (eq_zero_of_isIdempotentElem_of_mem_jacobson he h)
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hJ
  push Not at hJ
  obtain ⟨M, hM, h⟩ := hJ
  exact ⟨M, hM, ⟨fun a ha => hqd M hM _ ha a⟩, h⟩

theorem exists_maximal_of_quasiDuo_right (hqd : P_96.right R) (e : R) (he : IsIdempotentElem e)
    (h0 : e ≠ 0) : ∃ M : Ideal R, M.IsMaximal ∧ M.IsTwoSided ∧ e ∉ M := by
  obtain ⟨M, hM, hMtwo, heM⟩ :=
    exists_maximal_of_quasiDuo (R := Rᵐᵒᵖ) hqd (op e)
      (by change op e * op e = op e; rw [← op_mul, he.eq]) (fun h => h0 (op_injective h))
  have : M.IsTwoSided := hMtwo
  have : M.IsMaximal := hM
  let : DivisionRing (Rᵐᵒᵖ ⧸ M) := Ideal.Quotient.divisionRing M
  let f : R →+* (Rᵐᵒᵖ ⧸ M)ᵐᵒᵖ :=
    (RingHom.op (Ideal.Quotient.mk M)).comp (RingEquiv.opOp R).toRingHom
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
    exact ⟨x.unop, congrArg op hx⟩
  refine ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f hf, inferInstance, ?_⟩
  intro h
  exact heM (Ideal.Quotient.eq_zero_iff_mem.mp (op_injective (RingHom.mem_ker.mp h)))

end KaschCSQuasiDuo

/-- A left Kasch, left CS and quasi-duo (either side) ring is semiperfect. -/
@[dart_ring_theorem]
theorem T_101678 {R : Type u} [Ring R] :
    P_81.left R ∧ P_110.left R ∧ (P_96.left R ∨ P_96.right R) → P_25 R :=
  fun ⟨hK, hCS, hqd⟩ =>
    KaschCSQuasiDuo.semiperfect_of_exists_maximal hK hCS
      (hqd.elim KaschCSQuasiDuo.exists_maximal_of_quasiDuo
        KaschCSQuasiDuo.exists_maximal_of_quasiDuo_right)

/-- The opposite-ring form. -/
theorem T_101678_mirror {R : Type u} [Ring R] :
    P_81.right R ∧ P_110.right R ∧ (P_96.left R ∨ P_96.right R) → P_25 R :=
  fun ⟨hK, hCS, hqd⟩ => (P_25.symmetric_iff' R).mpr (T_101678 (R := Rᵐᵒᵖ) ⟨hK, hCS,
    hqd.elim (fun h => Or.inr (P_96.right_op_of_left R h)) Or.inl⟩)

end DartLean
