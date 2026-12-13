module

public import DartLean.Slop.Completion.CompactCatenary
public import DartLean.Slop.RingTheorems.T_102109.ScalarIndex
public import Mathlib.RingTheory.LocalRing.Quotient

@[expose] public section

/-! # Ideal chains in zero-dimensional compact rings

Ideal chains in zero-dimensional compact rings: stabilization of the powers of
the maximal ideal, finite containment in local lower-continuous modules, finite
containment of scalar kernels, and finite cyclic filtrations of compact modules
killed by a power of the maximal ideal.
-/

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseCutAlgebra.lean)

section

/-! # Ideal chains in zero-dimensional compact rings

Stabilized maximal-ideal powers reduce appropriate compact module quotients to the
Artinian case. A directed family with zero intersection then has a square-zero member,
by finite containment and simultaneous scalar division.
-/

namespace DartLean.DenseCutAlgebra

open IsLocalRing
open scoped Pointwise

variable {B : Type*} [CommRing B] [IsLocalRing B] [Ring.KrullDimLE 0 B]

omit [IsLocalRing B] in
theorem krullDimLE_quotient (I : Ideal B) : Ring.KrullDimLE 0 (B ⧸ I) := by
  refine Ring.krullDimLE_zero_iff.mpr fun Q hQ => ?_
  let q := Ideal.Quotient.mk I
  have hp := Ideal.comap_isPrime q Q
  have hm := Ring.krullDimLE_zero_iff.mp (inferInstance : Ring.KrullDimLE 0 B) _ hp
  have h := Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective hm
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h
  exact h.resolve_left hQ.ne_top

theorem nilpotent_of_mem_maximal {x : B} (hx : x ∈ maximalIdeal B) : IsNilpotent x := by
  rw [← mem_nilradical, nilradical, Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.mpr fun p hp => ?_
  have hP : p.IsPrime := hp.2
  have hm := Ring.krullDimLE_zero_iff.mp (inferInstance : Ring.KrullDimLE 0 B) p hP
  rwa [eq_maximalIdeal hm]

theorem exists_maximal_pow_eq_omega (hab : IsAB5Star B B) :
    ∃ n : ℕ, maximalIdeal B ^ n = J2LC.omegaIdeal B := by
  let : Ring.KrullDimLE 0 (B ⧸ J2LC.omegaIdeal B) := krullDimLE_quotient _
  let : IsNoetherianRing (B ⧸ J2LC.omegaIdeal B) :=
    CompactCatenary.isNoetherianRing_quotient_omegaIdeal hab
  let : IsArtinianRing (B ⧸ J2LC.omegaIdeal B) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient (J2LC.omegaIdeal B)
  exact ⟨n, le_antisymm hn (J2LC.omegaIdeal_le_pow n)⟩

theorem omega_mul_self (hab : IsAB5Star B B) :
    J2LC.omegaIdeal B * J2LC.omegaIdeal B = J2LC.omegaIdeal B := by
  obtain ⟨n, hn⟩ := exists_maximal_pow_eq_omega hab
  apply le_antisymm Ideal.mul_le_left
  calc
    J2LC.omegaIdeal B ≤ maximalIdeal B ^ (n + n) := J2LC.omegaIdeal_le_pow (n + n)
    _ = J2LC.omegaIdeal B * J2LC.omegaIdeal B := by rw [pow_add, hn]

section Module

variable {M : Type*} [AddCommGroup M] [Module B M]

private theorem finite_length_of_omega_kills (hab : IsAB5Star B B) (hM : IsLinearlyCompact B M)
    (hkill : ∀ a ∈ J2LC.omegaIdeal B, ∀ x : M, a • x = 0) : IsNoetherian B M ∧ IsArtinian B M := by
  let I := J2LC.omegaIdeal B
  have hT : Module.IsTorsionBySet B M (I : Set B) := fun x a => hkill a.val a.property x
  let _ := hT.module
  let : IsScalarTower B (B ⧸ I) M := hT.isScalarTower
  let : Ring.KrullDimLE 0 (B ⧸ I) := krullDimLE_quotient _
  let : IsNoetherianRing (B ⧸ I) := CompactCatenary.isNoetherianRing_quotient_omegaIdeal hab
  let : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hlc : IsLinearlyCompact (B ⧸ I) M := hM.of_restrictScalars
  have hTnil := isLeftTNilpotent_of_isNilpotent
    (IsArtinianRing.isNilpotent_jacobson (R := B ⧸ I))
  let : IsNoetherian (B ⧸ I) M := hlc.isNoetherian_of_isLeftTNilpotent inferInstance hTnil
  let : IsArtinian (B ⧸ I) M := inferInstance
  let φ : Submodule B M → Submodule (B ⧸ I) M := fun P =>
    { toAddSubmonoid := P.toAddSubmonoid
      smul_mem' := fun a x hx => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact P.smul_mem r hx }
  have hφ : StrictMono φ := fun _ _ h => h
  exact ⟨isNoetherian_mk hφ.dual.wellFoundedLT, hφ.wellFoundedLT⟩

theorem isArtinian_of_omega_kills (hab : IsAB5Star B B) (hM : IsLinearlyCompact B M)
    (hkill : ∀ a ∈ J2LC.omegaIdeal B, ∀ x : M, a • x = 0) : IsArtinian B M :=
  (finite_length_of_omega_kills hab hM hkill).2

theorem finite_of_omega_kills (hab : IsAB5Star B B) (hM : IsLinearlyCompact B M)
    (hkill : ∀ a ∈ J2LC.omegaIdeal B, ∀ x : M, a • x = 0) : Module.Finite B M := by
  let : IsNoetherian B M := (finite_length_of_omega_kills hab hM hkill).1
  infer_instance

end Module

section Directed

variable {ι : Type*} [Nonempty ι]

private theorem exists_le_of_directed_of_fg {A : Type*} [CommRing A]
    {M : Type*} [AddCommGroup M] [Module A M]
    (F : ι → Submodule A M) (hF : Directed (· ≤ ·) F)
    {P : Submodule A M} (hP : P.FG) (hle : P ≤ ⨆ i, F i) :
    ∃ i, P ≤ F i := by
  obtain ⟨s, rfl⟩ := hP
  have hs : ∀ x ∈ s, ∃ i, x ∈ F i := fun x hx =>
    (Submodule.mem_iSup_of_directed F hF).mp (hle (Submodule.subset_span hx))
  obtain ⟨i, hi⟩ : ∃ i, ∀ x ∈ s, x ∈ F i := by
    classical
    clear hle
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.choice ‹Nonempty ι›, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨i, hi⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      obtain ⟨j, hj⟩ := hs a (Finset.mem_insert_self _ _)
      obtain ⟨k, hik, hjk⟩ := hF i j
      refine ⟨k, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hjk hj
      · exact hik (hi x hx)
  exact ⟨i, Submodule.span_le.mpr hi⟩

private theorem exists_cut_le_omega_mul (hB : IsLinearlyCompact B B)
    (F : ι → Ideal B) (hF : Directed (· ≥ ·) F) (hinf : ⨅ i, F i = ⊥) (N : Ideal B) :
    ∃ i, F i ⊓ N ≤ J2LC.omegaIdeal B * N := by
  let P := J2LC.omegaIdeal B * N
  let q := P.mkQ
  let W : Submodule B (B ⧸ P) := Submodule.map q N
  have hW : IsLinearlyCompact B W :=
    ((hB.of_surjective q P.mkQ_surjective).of_le W)
  let : IsArtinian B W := isArtinian_of_omega_kills hB.isAB5Star hW (by
    intro a ha x
    obtain ⟨y, hy, he⟩ := x.property
    apply Subtype.ext
    change a • (x : B ⧸ P) = 0
    rw [← he, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (Ideal.mul_mem_mul ha hy))
  let C (i : ι) := (Submodule.map q (F i ⊓ N)).comap W.subtype
  have hmono {i j : ι} (hij : F i ≤ F j) : C i ≤ C j :=
    Submodule.comap_mono (Submodule.map_mono (inf_le_inf_right N hij))
  obtain ⟨_, ⟨i, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range C)
    ⟨C (Classical.choice ‹Nonempty ι›), Set.mem_range_self _⟩
  have hCi (j : ι) : C i ≤ C j := by
    obtain ⟨k, hki, hkj⟩ := hF i j
    have he := (lt_or_eq_of_le (hmono hki)).resolve_left (hmin _ (Set.mem_range_self k))
    exact he ▸ hmono hkj
  refine ⟨i, ?_⟩
  intro x hx
  let z : W := ⟨q x, Submodule.mem_map_of_mem hx.2⟩
  have hz : z ∈ C i := Submodule.mem_map_of_mem hx
  have hxF (j : ι) : x ∈ P ⊔ F j := by
    obtain ⟨y, hy, he⟩ := hCi j hz
    refine Submodule.mem_sup.mpr ⟨x - y, ?_, y, hy.1, by abel⟩
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change q (x - y) = 0
    rw [map_sub, he]
    exact sub_self _
  exact AtomicCompactDomain.mem_of_forall_mem_sup hB.isAB5Star F hF hinf P hxF

/-- A downward-directed family with zero intersection in a zero-dimensional
linearly compact local ring contains a square-zero ideal. -/
theorem exists_squareZero_of_iInf_eq_bot (hB : IsLinearlyCompact B B)
    (F : ι → Ideal B) (hF : Directed (· ≥ ·) F) (hinf : ⨅ i, F i = ⊥) :
    ∃ i, F i ^ 2 = ⊥ := by
  classical
  let H := J2LC.omegaIdeal B
  let L : Ideal B := ⨆ i, (F i).annihilator
  have hL : Directed (· ≤ ·) fun i => (F i).annihilator := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := hF i j
    exact ⟨k, Submodule.annihilator_mono hki, Submodule.annihilator_mono hkj⟩
  obtain ⟨l, K, hK, hKL, hFl⟩ :=
    AtomicCompactDomain.exists_fg_inf_le hB.isAB5Star F hF hinf L
  obtain ⟨N, hKN⟩ := exists_le_of_directed_of_fg _ hL hK hKL
  let V := H * F N
  obtain ⟨i, hi⟩ := exists_cut_le_omega_mul hB F hF hinf (F N)
  obtain ⟨j, hji, hjN⟩ := hF i N
  have hjV : F j ≤ V := (le_inf hji hjN).trans hi
  obtain ⟨k, K', hK', hKV, hk⟩ :=
    AtomicCompactDomain.exists_fg_inf_le hB.isAB5Star F hF hinf V
  obtain ⟨r, hrj, hrk⟩ := hF j k
  have hrK : F r ≤ K' := (le_inf (hrj.trans hjV) hrk).trans hk
  have hHV : H • (⊤ : Submodule B V) = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
      Ideal.smul_eq_mul, ← mul_assoc, omega_mul_self hB.isAB5Star]
  obtain ⟨s, hs⟩ := hK'
  have hsV : ∀ x : s, x.val ∈ V := fun x => hKV (hs ▸ Ideal.subset_span x.property)
  let g (x : s) : V := ⟨x.val, hsV x⟩
  let sv : Finset V := s.attach.image g
  obtain ⟨t, htH, ht⟩ := (hB.of_le V).isAB5Star.exists_common_scalar
    (AB5Ring.finite_maximal hB.isAB5Star) H
    (by simpa [ringJacobson_eq_maximalIdeal] using (J2LC.omegaIdeal_le_maximalIdeal (D := B)))
    hHV sv
  have hrdiv : ∀ x ∈ F r, ∃ y ∈ V, x = t * y := by
    intro x hx
    have hmem : x ∈ V * Ideal.span {t} := (Ideal.span_le.mpr (by
      intro z hz
      obtain ⟨w, hw⟩ := ht (g ⟨z, hz⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
      exact Ideal.mem_mul_span_singleton.mpr ⟨w.val, w.property,
        (mul_comm w.val t).trans (congrArg Subtype.val hw)⟩)) (hs ▸ hrK hx)
    obtain ⟨y, hy, he⟩ := Ideal.mem_mul_span_singleton.mp hmem
    exact ⟨y, hy, he.symm.trans (mul_comm _ _)⟩
  have hstep {z : B} (hz : z ∈ F l) (htz : t * z ∈ L) : z ∈ L := by
    apply le_iSup (fun i => (F i).annihilator) r
    apply Submodule.mem_annihilator.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hrdiv x hx
    have hzy := Submodule.mem_annihilator.mp
      (hKN (hFl ⟨htz, (F l).mul_mem_left t hz⟩)) y (Ideal.mul_le_right hy)
    simpa [smul_eq_mul, mul_assoc, mul_left_comm] using hzy
  obtain ⟨e, he⟩ := nilpotent_of_mem_maximal (J2LC.omegaIdeal_le_maximalIdeal htH)
  have hlL : F l ≤ L := by
    intro z hz
    have hpow : ∀ n : ℕ, ∀ x ∈ F l, t ^ n * x ∈ L → x ∈ L := by
      intro n
      induction n with
      | zero => intro x _ h; simpa using h
      | succ n ih =>
        intro x hx hp
        apply hstep hx (ih _ ((F l).mul_mem_left t hx) ?_)
        rwa [← mul_assoc, ← pow_succ]
    exact hpow e z hz (by rw [he, zero_mul]; exact L.zero_mem)
  obtain ⟨m, hml, hmN⟩ := hF l N
  have hma : F m ≤ (F N).annihilator :=
    fun x hx => hKN (hFl ⟨hlL (hml hx), hml hx⟩)
  refine ⟨m, le_bot_iff.mp ?_⟩
  rw [pow_two]
  exact (Ideal.mul_mono hma hmN).trans (le_of_eq (Submodule.annihilator_mul (F N)))

end Directed

section Stabilization

variable {ι : Type*} [Nonempty ι]

omit [IsLocalRing B] [Ring.KrullDimLE 0 B] [Nonempty ι] in
private theorem iInf_map_quotient_iInf (F : ι → Ideal B) :
    let I := ⨅ i, F i
    ⨅ i, (F i).map (Ideal.Quotient.mk I) = ⊥ := by
  let I := ⨅ i, F i
  let q := Ideal.Quotient.mk I
  change ⨅ i, (F i).map q = ⊥
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  rw [Ideal.comap_iInf]
  have h (i : ι) : ((F i).map q).comap q = F i := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr (iInf_le F i)]
  rw [← RingHom.ker_eq_comap_bot, show RingHom.ker q = I from Ideal.mk_ker]
  simp only [h]
  rfl

/-- Every downward-directed family of idempotent ideals has a least member. -/
theorem exists_eq_iInf_of_mul_self (hB : IsLinearlyCompact B B)
    (F : ι → Ideal B) (hF : Directed (· ≥ ·) F) (hid : ∀ i, F i * F i = F i) :
    ∃ i, F i = ⨅ j, F j := by
  let I := ⨅ i, F i
  by_cases hI : I = ⊤
  · exact ⟨Classical.choice ‹Nonempty ι›, le_antisymm (hI ▸ le_top) (iInf_le F _)⟩
  let q := Ideal.Quotient.mk I
  obtain ⟨hl, -⟩ := J2LC.isLocalRing_quotient (le_maximalIdeal hI)
  let : IsLocalRing (B ⧸ I) := hl
  let : Ring.KrullDimLE 0 (B ⧸ I) := krullDimLE_quotient I
  obtain ⟨i, hi⟩ := exists_squareZero_of_iInf_eq_bot (hB.quotient I)
    (fun j => (F j).map q) (fun j k => by
      obtain ⟨l, hj, hk⟩ := hF j k
      exact ⟨l, Ideal.map_mono hj, Ideal.map_mono hk⟩)
    (iInf_map_quotient_iInf F)
  rw [pow_two, ← Ideal.map_mul, hid] at hi
  have hle : F i ≤ I := by
    have := (Ideal.map_eq_bot_iff_le_ker q).mp hi
    rwa [show RingHom.ker q = I from Ideal.mk_ker] at this
  exact ⟨i, le_antisymm hle (iInf_le F _)⟩

/-- Some positive power of any ideal is idempotent. -/
theorem exists_pos_pow_mul_self (hB : IsLinearlyCompact B B) (J : Ideal B) :
    ∃ n : ℕ, 0 < n ∧ J ^ n * J ^ n = J ^ n := by
  let F (i : ℕ) := J ^ (i + 1)
  let I := ⨅ i, F i
  have hmono : Antitone F := fun _ _ h => Ideal.pow_le_pow_right (Nat.succ_le_succ h)
  by_cases hI : I = ⊤
  · have h0 : I ≤ F 0 := iInf_le F 0
    rw [hI] at h0
    have hJ : J = ⊤ := top_unique (by simpa [F] using h0)
    exact ⟨1, Nat.one_pos, by simp [hJ]⟩
  let q := Ideal.Quotient.mk I
  obtain ⟨hl, -⟩ := J2LC.isLocalRing_quotient (le_maximalIdeal hI)
  let : IsLocalRing (B ⧸ I) := hl
  let : Ring.KrullDimLE 0 (B ⧸ I) := krullDimLE_quotient I
  obtain ⟨i, hi⟩ := exists_squareZero_of_iInf_eq_bot (hB.quotient I)
    (fun j => (F j).map q) (Antitone.directed_ge fun _ _ h => Ideal.map_mono (hmono h))
    (iInf_map_quotient_iInf F)
  rw [pow_two, ← Ideal.map_mul] at hi
  have hle : F i * F i ≤ I := by simpa [q] using (Ideal.map_eq_bot_iff_le_ker _).mp hi
  have hint : J ^ (2 * (i + 1)) = I := by
    apply le_antisymm
    · simpa only [F, two_mul, pow_add] using hle
    · exact iInf_le_of_le (2 * (i + 1) - 1) (by
        change J ^ (2 * (i + 1) - 1 + 1) ≤ _
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * (i + 1))])
  refine ⟨2 * (i + 1), by omega, le_antisymm Ideal.mul_le_left ?_⟩
  rw [← pow_add]
  exact hint ▸ iInf_le_of_le (2 * (i + 1) + 2 * (i + 1) - 1) (by
    change J ^ (2 * (i + 1) + 2 * (i + 1) - 1 + 1) ≤ _
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * (i + 1) + 2 * (i + 1))])

end Stabilization

end DartLean.DenseCutAlgebra

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseFiniteContainment.lean)

section

/-! # Finite containment in local lower-continuous modules

A separated directed family eventually cuts any submodule inside a finite span.
The proof constructs an irredundant sequence if no finite span suffices, then
uses AB5* to exclude infinitely many independent residue-field lines.
-/

namespace DartLean.DenseFiniteContainment

open IsLocalRing
open scoped Pointwise

variable {B : Type*} [CommRing B] [IsLocalRing B]
variable {M : Type*} [AddCommGroup M] [Module B M]

private theorem mem_span_of_unit_coeff (a : ℕ → M) (j : ℕ) {u : B}
    (hu : u ∉ maximalIdeal B)
    (h : u • a j ∈ Submodule.span B (a '' {i | i ≠ j}) ⊔ maximalIdeal B • Submodule.span B (Set.range a)) :
    a j ∈ Submodule.span B (a '' {i | i ≠ j}) := by
  set S := Submodule.span B (a '' {i | i ≠ j})
  have hI : Submodule.span B (Set.range a) ≤ S ⊔ Submodule.span B {a j} := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    by_cases hij : i = j
    · subst hij; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hij, rfl⟩))
  have hmono : maximalIdeal B • Submodule.span B (Set.range a) ≤
      maximalIdeal B • (S ⊔ Submodule.span B {a j}) :=
    Submodule.smul_le.mpr fun _ hr _ hx => Submodule.smul_mem_smul hr (hI hx)
  have hle : maximalIdeal B • Submodule.span B (Set.range a) ≤ S ⊔ maximalIdeal B • Submodule.span B {a j} :=
    hmono.trans (Submodule.smul_le.mpr (by
      intro r hr x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (S.smul_mem r hy) (Submodule.smul_mem_smul hr hz)))
  have h' : u • a j ∈ S ⊔ maximalIdeal B • Submodule.span B {a j} :=
    (sup_le le_sup_left hle) h
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp h'
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_smul_span_singleton.mp ht
  have hunit : IsUnit (u - m) := by
    by_contra hnu
    have h1 : u - m ∈ maximalIdeal B := (mem_maximalIdeal _).mpr hnu
    exact hu (by simpa using add_mem h1 hm)
  have : (u - m) • a j = s := by rw [sub_smul, ← hst]; abel
  have hmem : (u - m) • a j ∈ S := this ▸ hs
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  have : a j = v • ((u - m) • a j) := by rw [← mul_smul, hv, one_smul]
  rw [this]; exact S.smul_mem _ hmem


/-- A local AB5* module admits no infinite irredundant sequence. -/
theorem not_antichain (hab : IsAB5Star B M) (a : ℕ → M)
    (ha : ∀ n, a n ∉ Submodule.span B (a '' {i | i ≠ n})) : False := by
  classical
  let I : Submodule B M := Submodule.span B (Set.range a)
  let P : Submodule B M := maximalIdeal B • I
  let q := P.mkQ
  let z : ℕ → M ⧸ P := fun n => q (a n)
  have hunit : ∀ n (c : B) (v : M), v ∈ Submodule.span B (a '' {i | i ≠ n}) →
      c • a n - v ∈ P → c ∈ maximalIdeal B := by
    intro n c v hv hcv
    by_contra hc
    refine ha n (mem_span_of_unit_coeff a n hc ?_)
    have : c • a n = v + (c • a n - v) := by abel
    rw [this]; exact Submodule.add_mem_sup hv hcv
  have hPm : ∀ n (c : B), c ∈ maximalIdeal B → c • z n = 0 := by
    intro n c hc
    change q (c • a n) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hc (Submodule.subset_span ⟨n, rfl⟩)
  have hfin : {p : Ideal B | p.IsMaximal}.Finite :=
    (Set.finite_singleton (maximalIdeal B)).subset fun p hp => Set.mem_singleton_iff.mpr (eq_maximalIdeal hp)
  refine AB5Ring.not_iSupIndep (hab.quotient P) hfin (fun n => B ∙ z n) (fun n h => ?_)
    fun k => ?_
  · have hz : z n = 0 := by
      rw [Submodule.span_singleton_eq_bot] at h; exact h
    have : a n ∈ P := by
      rw [← Submodule.Quotient.mk_eq_zero]; exact hz
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hunit n 1 0 (zero_mem _) (by simpa using this)))
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hle : (⨆ j, ⨆ (_ : j ≠ k), B ∙ z j) ≤ Submodule.map q (Submodule.span B (a '' {i | i ≠ k})) :=
      iSup₂_le fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩))
    obtain ⟨v, hv, hvq⟩ := Submodule.mem_map.mp (hle hw')
    refine hPm k c (hunit k c v hv ?_)
    rw [← Submodule.Quotient.mk_eq_zero,  Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_smul]
    change c • z k - q v = 0
    rw [hvq, sub_self]


/-- Directed finite containment in a local AB5* module. -/
theorem exists_fg_inf_le (hab : IsAB5Star B M) {ι : Type*} [Nonempty ι]
    (F : ι → Submodule B M) (hF : Directed (· ≥ ·) F) (hsep : ⨅ i, F i = ⊥) (J : Submodule B M) :
    ∃ i, ∃ J₀ : Submodule B M, J₀.FG ∧ J₀ ≤ J ∧ J ⊓ F i ≤ J₀ := by
  classical
  by_contra! h
  have pick (i : ι) (s : Finset M) (hs : (s : Set M) ⊆ J) :
      ∃ (y : M) (k : ι), y ∈ J ⊓ F i ∧ F k ≤ F i ∧ y ∉ Submodule.span B (s : Set M) ⊔ F k := by
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp
      (h i (Submodule.span B (s : Set M)) ⟨s, rfl⟩ (Submodule.span_le.mpr hs))
    have hex : ∃ k, y ∉ Submodule.span B (s : Set M) ⊔ F k := by
      by_contra! ha
      apply hy'
      have hh := hab (Submodule.span B (s : Set M)) (Set.range F) (directedOn_range.mpr hF)
      rw [iInf_range, sInf_range, hsep, sup_bot_eq] at hh
      exact hh ((Submodule.mem_iInf _).mpr ha)
    obtain ⟨k, hk⟩ := hex
    obtain ⟨l, hli, hlk⟩ := hF i k
    exact ⟨y, l, hy, hli, fun hey => hk (sup_le_sup_left hlk _ hey)⟩
  choose g k hg hk hnot using pick
  let seq : ℕ → ι × {s : Finset M // (s : Set M) ⊆ J} :=
    Nat.rec (Classical.choice ‹Nonempty ι›, ⟨∅, by simp⟩)
      (fun _ q => (k q.1 q.2.val q.2.property,
        ⟨insert (g q.1 q.2.val q.2.property) q.2.val, by
          rw [Finset.coe_insert]
          exact Set.insert_subset (hg _ _ q.2.property).1 q.2.property⟩))
  let y (n : ℕ) := g (seq n).1 (seq n).2.val (seq n).2.property
  have hseq (n : ℕ) : ((seq n).2.val : Set M) = y '' Set.Iio n := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change ((insert (y n) (seq n).2.val : Finset M) : Set M) = _
      rw [Finset.coe_insert, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, rfl⟩
        · exact Or.inl rfl
  have hm : Antitone fun n => F (seq n).1 :=
    antitone_nat_of_succ_le fun n => hk _ _ (seq n).2.property
  refine not_antichain hab y fun n hn => hnot (seq n).1 _ (seq n).2.property ?_
  refine (Submodule.span_le.mpr ?_) hn
  rintro _ ⟨m, hm', rfl⟩
  rcases lt_or_gt_of_ne hm' with hlt | hgt
  · exact Submodule.mem_sup_left (Submodule.subset_span ((hseq n).symm ▸ ⟨m, hlt, rfl⟩))
  · exact Submodule.mem_sup_right (hm (Nat.succ_le_of_lt hgt) (hg (seq m).1 _ (seq m).2.property).2)

end DartLean.DenseFiniteContainment

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseKernel.lean)

section

/-! # Finite containment of scalar kernels

For a compact module with zero socle, annihilating the action of the maximal
ideal on a nonzero submodule imposes infinitely many additive classes. An
omission-product argument then finds a small kernel for a single scalar.
-/

namespace DartLean.DenseCutAlgebra

open IsLocalRing
open scoped Pointwise

variable {B : Type*} [CommRing B] [IsLocalRing B] [Ring.KrullDimLE 0 B]
variable {M : Type*} [AddCommGroup M] [Module B M]

private abbrev scalar (t : B) : M →ₗ[B] M := LinearMap.lsmul B M t

private def annTest (N : Submodule B M) : AddSubgroup (maximalIdeal B) :=
  (Submodule.comap (maximalIdeal B).subtype N.annihilator).toAddSubgroup

omit [Ring.KrullDimLE 0 B] in
private theorem mem_annTest (N : Submodule B M) (t : maximalIdeal B) :
    t ∈ annTest N ↔ ∀ x ∈ N, (t : B) • x = 0 := Submodule.mem_annihilator

private theorem not_finiteIndex_annTest
    (hs : ∀ x : M, (∀ a ∈ maximalIdeal B, a • x = 0) → x = 0)
    {N : Submodule B M} (hN : N ≠ ⊥) : ¬ (annTest N).FiniteIndex := by
  intro hfin
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  let g : maximalIdeal B →+ M := (LinearMap.toSpanSingleton B M x).toAddMonoidHom.comp
    (maximalIdeal B).subtype.toAddMonoidHom
  have hle : annTest N ≤ g.ker := by
    intro t ht
    exact (mem_annTest N t).mp ht x hx
  let : (annTest N).FiniteIndex := hfin
  let : g.ker.FiniteIndex := AddSubgroup.finiteIndex_of_le hle
  let : Finite g.range :=
    Finite.of_equiv ((maximalIdeal B) ⧸ g.ker) (QuotientAddGroup.quotientKerEquivRange g).toEquiv
  let P : Submodule B M := maximalIdeal B • (B ∙ x)
  have hp : ∀ y : P, y.val ∈ g.range := by
    intro y
    obtain ⟨t, ht, he⟩ := Submodule.mem_smul_span_singleton.mp y.property
    exact ⟨⟨t, ht⟩, he⟩
  let : Finite P := Finite.of_injective (fun y : P => (⟨y.val, hp y⟩ : g.range))
    (fun y z h => Subtype.ext (congrArg (fun x : g.range => x.val) h))
  have hP0 : P ≠ ⊥ := by
    intro h
    apply hx0 (hs x fun t ht => ?_)
    exact (Submodule.mem_bot B).mp (h ▸ Submodule.smul_mem_smul ht (Submodule.mem_span_singleton_self x))
  let : IsArtinian B P := isArtinian_of_finite
  have htop : (⊤ : Submodule B P) ≠ ⊥ := by
    exact (Submodule.ne_bot_iff _).mpr (by
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
      exact ⟨⟨z, hz⟩, trivial, fun he => hz0 (congrArg Subtype.val he)⟩)
  obtain ⟨Q, hQ, hmin⟩ := IsArtinian.set_has_minimal
    {Q : Submodule B P | Q ≠ ⊥} ⟨⊤, htop⟩
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hky : ∀ t ∈ maximalIdeal B, t • y = 0 := by
    intro t ht
    by_contra ht0
    have hcut : (B ∙ (t • y)) ≤ Q :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Q.smul_mem t hy)
    have hne : (B ∙ (t • y)) ≠ ⊥ := fun h =>
      ht0 (Submodule.span_singleton_eq_bot.mp h)
    have hEq : (B ∙ (t • y)) = Q := (lt_or_eq_of_le hcut).resolve_left (hmin _ hne)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hEq.symm ▸ hy)
    have hn : IsNilpotent (r * t) := nilpotent_of_mem_maximal ((maximalIdeal B).mul_mem_left r ht)
    have hu := hn.isUnit_one_sub
    have he : (1 - r * t) • y = 0 := by rw [sub_smul, one_smul, mul_smul, hr, sub_self]
    exact hy0 (hu.smul_left_cancel.mp (by simpa using he : (1 - r * t) • y = (1 - r * t) • (0 : P)))
  exact hy0 (Subtype.ext (hs y.val fun t ht => congrArg Subtype.val (hky t ht)))

private def allowedKernels (F : Finset (AddSubgroup (maximalIdeal B))) : Submodule B M :=
  ⨆ t : {t : maximalIdeal B // ∀ H ∈ F, t ∉ H}, LinearMap.ker (scalar (t.val : B))

private abbrev InfiniteTests (B : Type*) [CommRing B] [IsLocalRing B] :=
  {F : Finset (AddSubgroup (maximalIdeal B)) // ∀ H ∈ F, ¬ H.FiniteIndex}

private instance : Nonempty (InfiniteTests B) := ⟨⟨∅, by simp⟩⟩

omit [Ring.KrullDimLE 0 B] in
private theorem allowedKernels_directed :
    Directed (· ≥ ·) (fun F : InfiniteTests B => allowedKernels (M := M) F.val) := by
  classical
  intro F G
  let L : InfiniteTests B := ⟨F.val ∪ G.val, fun H hH =>
    (Finset.mem_union.mp hH).elim (F.property H) (G.property H)⟩
  refine ⟨L, ?_, ?_⟩
  · refine iSup_le fun t => ?_
    exact le_iSup_of_le
      (⟨t.val, fun H hH => t.property H (Finset.mem_union_left _ hH)⟩ :
        {t : maximalIdeal B // ∀ H ∈ F.val, t ∉ H}) le_rfl
  · refine iSup_le fun t => ?_
    exact le_iSup_of_le
      (⟨t.val, fun H hH => t.property H (Finset.mem_union_right _ hH)⟩ :
        {t : maximalIdeal B // ∀ H ∈ G.val, t ∉ H}) le_rfl

private structure KernelStage (D : Submodule B M) (n : ℕ) where
  y : ℕ → M
  sep : ℕ → B
  q : B
  productive : ¬ D ≤ LinearMap.ker (scalar q)
  kills_old : ∀ i < n, q • y i = 0
  detects : ∀ i < n, sep i • y i ≠ 0
  separates : ∀ i < n, ∀ j < n, i ≠ j → sep i • y j = 0

private theorem next_kernel_stage
    (hs : ∀ x : M, (∀ a ∈ maximalIdeal B, a • x = 0) → x = 0)
    {D : Submodule B M}
    (hD : ∀ F : InfiniteTests B, D ≤ allowedKernels F.val)
    {n : ℕ} (X : KernelStage D n) :
    ∃ Y : KernelStage D (n + 1), ∀ i < n, Y.y i = X.y i := by
  classical
  let U : Submodule B M := D.map (scalar X.q)
  have hU : U ≠ ⊥ := fun h =>
    X.productive (fun z hz => (Submodule.mem_bot B).mp (h ▸ Submodule.mem_map_of_mem hz))
  let H : Option (Fin n) → AddSubgroup (maximalIdeal B) := fun i =>
    i.elim (annTest U) (fun i => annTest (B ∙ (X.sep i • X.y i)))
  have hH (i : Option (Fin n)) : ¬ (H i).FiniteIndex := by
    cases i with
    | none => exact not_finiteIndex_annTest hs hU
    | some i =>
      exact not_finiteIndex_annTest hs (fun hz =>
        X.detects i i.isLt (Submodule.span_singleton_eq_bot.mp hz))
  let F : InfiniteTests B := ⟨Finset.univ.image H, fun K hK => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hK
    exact hH i⟩
  have hchoose : ∃ t : {t : maximalIdeal B // ∀ K ∈ F.val, t ∉ K},
      ∃ y : M, (t.val : B) • y = 0 ∧ X.q • y ≠ 0 := by
    by_contra! h
    apply X.productive
    refine (hD F).trans (iSup_le fun t y hy => ?_)
    exact h t y hy
  obtain ⟨t, y, hty, hqy⟩ := hchoose
  have htF (i : Option (Fin n)) : t.val ∉ H i :=
    t.property (H i) (Finset.mem_image_of_mem H (Finset.mem_univ _))
  have hprod : ¬ D ≤ LinearMap.ker (scalar ((t.val : B) * X.q)) := fun h =>
    htF none ((mem_annTest U t.val).mpr fun w hw => by
      obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hw
      rw [← he]
      change (t.val : B) • (X.q • z) = 0
      rw [← mul_smul]
      exact h hz)
  have hsep (i : Fin n) : ((t.val : B) * X.sep i) • X.y i ≠ 0 := fun h =>
    htF (some i) ((mem_annTest (B ∙ (X.sep i • X.y i)) t.val).mpr fun z hz => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [smul_comm (t.val : B) r, ← mul_smul (t.val : B), h, smul_zero])
  let Y : KernelStage D (n + 1) :=
    { y := Function.update X.y n y
      sep := fun i => if i = n then X.q else (t.val : B) * X.sep i
      q := (t.val : B) * X.q
      productive := hprod
      kills_old := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · rw [Function.update_self, mul_comm, mul_smul, hty, smul_zero]
        · rw [Function.update_of_ne (Nat.ne_of_lt hi'), mul_smul, X.kills_old i hi', smul_zero]
      detects := fun i hi => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · simpa using hqy
        · simpa [Nat.ne_of_lt hi'] using hsep ⟨i, hi'⟩
      separates := fun i hi j hj hij => by
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi'
        · have hj' : j < i := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hij.symm
          simpa [Nat.ne_of_lt hj'] using X.kills_old j hj'
        · simp only [Nat.ne_of_lt hi', ite_false]
          rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
          · rw [Function.update_self, mul_comm, mul_smul, hty, smul_zero]
          · rw [Function.update_of_ne (Nat.ne_of_lt hj'), mul_smul,
              X.separates i hi' j hj' hij, smul_zero] }
  exact ⟨Y, fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _⟩

private theorem iInf_allowedKernels_eq_bot (hab : IsAB5Star B M)
    (hs : ∀ x : M, (∀ a ∈ maximalIdeal B, a • x = 0) → x = 0) :
    (⨅ F : InfiniteTests B, allowedKernels (M := M) F.val) = ⊥ := by
  classical
  let D : Submodule B M := ⨅ F : InfiniteTests B, allowedKernels F.val
  by_contra hD
  have hDF : ∀ F : InfiniteTests B, D ≤ allowedKernels F.val :=
    fun F => iInf_le _ F
  let step {n : ℕ} (X : KernelStage D n) := (next_kernel_stage hs hDF X).choose
  let X₀ : KernelStage D 0 :=
    { y := fun _ => 0
      sep := fun _ => 0
      q := 1
      productive := fun h => hD (le_bot_iff.mp fun z hz => by
        have hb : (1 : B) • z = 0 := h hz
        simpa using hb)
      kills_old := fun i hi => (Nat.not_lt_zero i hi).elim
      detects := fun i hi => (Nat.not_lt_zero i hi).elim
      separates := fun i hi => (Nat.not_lt_zero i hi).elim }
  let X (n : ℕ) : KernelStage D n := Nat.rec X₀ (fun _ x => step x) n
  let y (i : ℕ) := (X (i + 1)).y i
  have hy (i n : ℕ) (hin : i < n) : (X n).y i = y i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases (Nat.lt_succ_iff.mp hin).eq_or_lt with rfl | hi
      · rfl
      · exact ((next_kernel_stage hs hDF (X n)).choose_spec i hi).trans (ih hi)
  apply DenseFiniteContainment.not_antichain hab y
  intro i hi
  obtain ⟨s, hs', hmem⟩ := Submodule.mem_span_finite_of_mem_span hi
  have hindices : ∀ z : s, ∃ j, j ≠ i ∧ y j = z.val := by
    intro z
    obtain ⟨j, hj, hjz⟩ := hs' z.property
    exact ⟨j, hj, hjz⟩
  choose j hj hjz using hindices
  let n := (s.attach.sup j) + i + 1
  have hin : i < n := by omega
  have hjn (z : s) : j z < n := by
    have := Finset.le_sup (f := j) (Finset.mem_attach s z)
    omega
  have hdet := (X n).detects i hin
  rw [hy i n hin] at hdet
  apply hdet
  have hle : Submodule.span B (s : Set M) ≤ LinearMap.ker (scalar ((X n).sep i)) := by
    refine Submodule.span_le.mpr fun z hz => ?_
    let iz : s := ⟨z, hz⟩
    change (X n).sep i • (iz : M) = 0
    rw [← hjz iz, ← hy _ _ (hjn iz)]
    exact (X n).separates i hin _ (hjn iz) (hj iz).symm
  exact hle hmem

/-- Some scalar in the maximal ideal has kernel contained in a finite span. -/
theorem exists_fg_scalar_kernel (hab : IsAB5Star B M)
    (hs : ∀ x : M, (∀ a ∈ maximalIdeal B, a • x = 0) → x = 0) :
    ∃ t ∈ maximalIdeal B, ∃ P : Submodule B M, P.FG ∧ LinearMap.ker (LinearMap.lsmul B M t) ≤ P := by
  classical
  obtain ⟨F, P, hP, -, hle⟩ := DenseFiniteContainment.exists_fg_inf_le hab _
    allowedKernels_directed (iInf_allowedKernels_eq_bot hab hs) ⊤
  obtain ⟨t, ht⟩ : ∃ t : maximalIdeal B, ∀ H ∈ F.val, t ∉ H := by
    by_contra! h
    have hc : ⋃ H ∈ F.val, (0 : maximalIdeal B) +ᵥ (H : Set (maximalIdeal B)) = Set.univ := by
      ext t
      obtain ⟨H, hHF, htH⟩ := h t
      simpa using ⟨H, hHF, htH⟩
    obtain ⟨H, hHF, hfin⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hc
    exact F.property H hHF hfin
  refine ⟨t.val, t.property, P, hP, ?_⟩
  have hP' : allowedKernels (M := M) F.val ≤ P := by simpa only [top_inf_eq] using hle
  exact (le_iSup (fun t : {t : maximalIdeal B // ∀ H ∈ F.val, t ∉ H} =>
      LinearMap.ker (scalar (t.val : B))) ⟨t, ht⟩).trans hP'

end DartLean.DenseCutAlgebra

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseCompactFiltration.lean)

section

/-! # Finite filtrations of compact modules over zero-dimensional local rings

The part killed by the intersection of the maximal ideal powers is finite.
On its quotient, a nilpotent scalar with a kernel contained in a finite span
gives the filtration by its successive kernels.
-/

namespace DartLean.DenseCutAlgebra

open IsLocalRing
open scoped Pointwise

universe u

variable {B M : Type u} [CommRing B] [IsLocalRing B] [Ring.KrullDimLE 0 B]
variable [AddCommGroup M] [Module B M]

omit [IsLocalRing B] [Ring.KrullDimLE 0 B] in
private theorem finiteCyclicLayers_of_nilpotent_scalar {t : B} (ht : IsNilpotent t)
    (hker : FiniteCyclicLayers B (LinearMap.ker (scalar (M := M) t))) :
    FiniteCyclicLayers B M := by
  let K (j : ℕ) := LinearMap.ker (scalar (M := M) (t ^ j))
  have hK (j : ℕ) : K j ≤ K (j + 1) := by
    intro x hx
    change t ^ j • x = 0 at hx
    change t ^ (j + 1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have hfil (j : ℕ) : FiniteCyclicLayers B (K j) := by
    induction j with
    | zero =>
      have he : K 0 = ⊥ := by ext x; simp [K, LinearMap.mem_ker, scalar]
      rw [he]
      exact FiniteCyclicLayers.of_fg Submodule.fg_bot
    | succ j ih =>
      let J := (K j).comap (K (j + 1)).subtype
      let g : K (j + 1) →ₗ[B] (LinearMap.ker (scalar (M := M) t)) :=
        ((scalar (M := M) (t ^ j)).comp (K (j + 1)).subtype).codRestrict _ (by
          intro z
          change t • (t ^ j • (z : M)) = 0
          rw [← mul_smul, ← pow_succ']
          exact z.property)
      have hg : g.ker = J := by
        ext z
        change g z = 0 ↔ t ^ j • (z : M) = 0
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      apply FiniteCyclicLayers.extension J (ih.equiv (Submodule.comapSubtypeEquivOfLe (hK j)).symm)
      rw [← hg]
      exact (hker.submodule g.range).equiv g.quotKerEquivRange.symm
  obtain ⟨n, hn⟩ := ht
  have he : K n = ⊤ := by ext x; simp [K, scalar, hn]
  exact ((he ▸ hfil n) : FiniteCyclicLayers B (⊤ : Submodule B M)).equiv Submodule.topEquiv

/-- A discretely linearly compact module over a zero-dimensional linearly
compact local ring has a finite filtration by subquotients of the regular module. -/
theorem finiteCyclicLayers_of_isLinearlyCompact (hB : IsLinearlyCompact B B)
    (hM : IsLinearlyCompact B M) : FiniteCyclicLayers B M := by
  let H := J2LC.omegaIdeal B
  let Z : Submodule B M := ⨅ t : H, LinearMap.ker (scalar (M := M) t.val)
  have hmem {x : M} : x ∈ Z ↔ ∀ a ∈ H, a • x = 0 := by
    exact ⟨fun h a ha => (Submodule.mem_iInf _).mp h ⟨a, ha⟩,
      fun h => (Submodule.mem_iInf _).mpr fun a => h a.val a.property⟩
  let : Module.Finite B Z := finite_of_omega_kills hB.isAB5Star (hM.of_le Z) fun a ha x =>
    Subtype.ext (hmem.mp x.property a ha)
  apply FiniteCyclicLayers.extension Z FiniteCyclicLayers.of_finite
  let Q := M ⧸ Z
  have hQ : IsLinearlyCompact B Q := hM.of_surjective Z.mkQ Z.mkQ_surjective
  have hHm : H * maximalIdeal B = H := by
    apply le_antisymm Ideal.mul_le_left
    calc
      H = H * H := (omega_mul_self hB.isAB5Star).symm
      _ ≤ H * maximalIdeal B := Ideal.mul_mono_right J2LC.omegaIdeal_le_maximalIdeal
  have hs : ∀ x : Q, (∀ a ∈ maximalIdeal B, a • x = 0) → x = 0 := by
    rintro ⟨x⟩ hx
    apply (Submodule.Quotient.mk_eq_zero Z).mpr
    apply hmem.mpr
    have hle : H * maximalIdeal B ≤ LinearMap.ker (LinearMap.toSpanSingleton B M x) := by
      refine Ideal.mul_le.mpr fun r hr t ht => ?_
      change (r * t) • x = 0
      have htx : t • x ∈ Z := (Submodule.Quotient.mk_eq_zero Z).mp (hx t ht)
      rw [mul_smul]
      exact hmem.mp htx r hr
    rw [hHm] at hle
    exact fun a ha => hle ha
  obtain ⟨t, ht, P, hP, hker⟩ := exists_fg_scalar_kernel hQ.isAB5Star hs
  have hp := FiniteCyclicLayers.of_fg hP
  exact finiteCyclicLayers_of_nilpotent_scalar (nilpotent_of_mem_maximal ht)
    (hp.of_injective (Submodule.inclusion hker) (Submodule.inclusion_injective hker))

end DartLean.DenseCutAlgebra

end

-- (merged from DartLean/Slop/RingTheorems/T_102109/DenseScalarModules.lean)

section

/-! # Bounds for linearly compact modules killed by ideal powers -/

namespace DartLean.CompactCatenary.ValuationCuts

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
variable {weight : R → ℝ} (I : Ideal R) {weightQ : R ⧸ I → ℝ} {C : ℝ}

open scoped Pointwise

/-- An upper bound for a zero-dimensional cut ring propagates to linearly
compact modules annihilated by any power of the cut. -/
theorem exists_scalarIndexBound_of_lc_of_pow_kills [IsLocalRing (R ⧸ I)]
    [Ring.KrullDimLE 0 (R ⧸ I)]
    (hB : IsLinearlyCompact (R ⧸ I) (R ⧸ I))
    (hBound : HasScalarIndexBound weightQ (R ⧸ I) C)
    (hNil : ∀ t, 0 < weightQ t → IsNilpotent t)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hw : ∀ t, 0 < weight t → weight t < d₀ → weightQ (Ideal.Quotient.mk I t) = weight t)
    (hpos : ∀ t, 0 < weight t → ∃ k : ℕ, t ^ k ∈ I)
    (hM : IsLinearlyCompact R M) (n : ℕ)
    (hAnn : (I ^ n) • (⊤ : Submodule R M) = ⊥) :
    ∃ c, HasScalarIndexBound weight M c := by
  induction n generalizing M with
  | zero =>
    simp only [pow_zero, one_smul] at hAnn
    have : Subsingleton M := ⟨fun x y => by
      have hz (z : M) : z = 0 := (Submodule.mem_bot R).mp
        (hAnn ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule R M)))
      rw [hz x, hz y]⟩
    refine ⟨0, fun n A ε hε => ⟨1, zero_lt_one, fun t _ _ => ?_⟩⟩
    have hzero (i : ℕ) : scalarIndex t (A i) (A (i+1)) = 0 :=
      Nat.eq_zero_of_le_zero (scalarIndex_le fun x _ => by
        rw [Subsingleton.elim x (0 : M), smul_zero]
        exact zero_mem _)
    simpa only [hzero, Finset.sum_const_zero, Nat.cast_zero, mul_zero, zero_add] using hε.le
  | succ n ih =>
    let K : Submodule R M := I • (⊤ : Submodule R M)
    have hAnnK : (I ^ n) • (⊤ : Submodule R K) = ⊥ := by
      apply le_antisymm ?_ bot_le
      rw [Submodule.smul_le]
      intro t ht x _
      have hx : t • (x : M) ∈ (I ^ n) • K :=
        Submodule.smul_mem_smul ht x.property
      rw [← Submodule.mul_smul, ← pow_succ, hAnn, Submodule.mem_bot] at hx
      exact (Submodule.mem_bot R).mpr (Subtype.ext hx)
    obtain ⟨c, hc⟩ := ih (hM.of_le K) hAnnK
    have htor : Module.IsTorsionBySet R (M ⧸ K) I :=
      Module.isTorsionBySet_quotient_ideal_smul M I
    let : Module (R ⧸ I) (M ⧸ K) := htor.module
    let : IsScalarTower R (R ⧸ I) (M ⧸ K) := htor.isScalarTower
    have hQ : IsLinearlyCompact (R ⧸ I) (M ⧸ K) :=
      (hM.of_surjective K.mkQ K.mkQ_surjective).of_restrictScalars
    obtain ⟨d, hd⟩ := exists_scalarIndexBound_of_finiteCyclicLayers
      (DenseCutAlgebra.finiteCyclicLayers_of_isLinearlyCompact hB hQ) hBound hNil
    have hd' : HasScalarIndexBound weight (M ⧸ K) d :=
      hd.of_restrictScalars Ideal.Quotient.mk_surjective hd₀ hw
    refine ⟨c+d, hc.extension hd' fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := hpos t ht
    refine ⟨k * n.succ, fun x => ?_⟩
    have hx : (t ^ k) ^ n.succ • x ∈ (I ^ n.succ) • (⊤ : Submodule R M) :=
      Submodule.smul_mem_smul (Ideal.pow_mem_pow hk _) (by simp)
    simpa only [hAnn, ← pow_mul, Submodule.mem_bot] using hx

end DartLean.CompactCatenary.ValuationCuts

end
