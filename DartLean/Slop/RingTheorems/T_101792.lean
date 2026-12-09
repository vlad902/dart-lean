module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.FPF.FPFExchangeBezoutHelpers
public import DartLean.Slop.RingTheorems.T_602
public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.FiniteLength

/-!
# T_101792

If a ring is right uniserial, right coherent, has nonzero right socle, and has nil Jacobson
radical, then it is right Artinian and right principal ideal. Work in the opposite ring: a
nonzero socle element gives a cyclic ideal whose annihilator is the Jacobson radical. Coherence
makes that annihilator finitely generated; the chain condition makes it principal. Nilpotence of
its generator gives a finite filtration with simple layers, yielding finite length and
Artinianity. The chain condition and Noetherianity then make every left ideal principal in the
opposite ring.

The proof is direct and uses no external result.
-/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A nilpotent principal Jacobson radical over a left chain local ring gives the regular
module finite length. -/
private theorem finiteLength_of_local_principal_nil_radical
    {S : Type u} [Ring S] [IsLocalRing S]
    {a : S} (hJ : Ring.jacobson S = Ideal.span {a})
    (ha : IsNilpotent a) : IsFiniteLength S S := by
  classical
  let J : Ideal S := Ring.jacobson S
  have hJtwo : (Ideal.span {a} : Ideal S).IsTwoSided := by
    rw [← hJ]
    infer_instance
  have hpow (k : ℕ) : J ^ k = Ideal.span {a ^ k} := by
    dsimp [J]
    rw [hJ]
    exact @Ideal.span_singleton_pow S _ a hJtwo k
  obtain ⟨n, hn⟩ := ha
  have hJzero : J ^ n = ⊥ := by
    rw [hpow, hn]
    simp
  have hflAux : ∀ d k, k + d = n → IsFiniteLength S ↥(J ^ k) := by
    intro d
    induction d with
    | zero =>
        intro k hk
        have hkn : k = n := by omega
        subst k
        have hsub : Subsingleton ↥(J ^ n) := by
          rw [hJzero]
          infer_instance
        exact @IsFiniteLength.of_subsingleton S _ (↥(J ^ n)) _ _ hsub
    | succ d ih =>
        intro k hk
        have hsucc : k + 1 + d = n := by omega
        have hsubfl : IsFiniteLength S ↥(J ^ (k + 1)) := ih (k + 1) hsucc
        let I : Ideal S := J ^ k
        let I' : Ideal S := J ^ (k + 1)
        have hI : I = Ideal.span {a ^ k} := by
          exact hpow k
        have hI' : I' = Ideal.span {a ^ (k + 1)} := by
          exact hpow (k + 1)
        by_cases hak : a ^ k = 0
        · have hIbot : I = ⊥ := by
            rw [hI, hak]
            simp
          have hsub : Subsingleton ↥I := by
            rw [hIbot]
            infer_instance
          exact @IsFiniteLength.of_subsingleton S _ (↥I) _ _ hsub
        · have hnotnext : (a ^ k : S) ∉ I' := by
            intro hmem
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by simpa [hI'] using hmem)
            have hzero : (1 - r * a) * a ^ k = 0 := by
              calc
                (1 - r * a) * a ^ k = a ^ k - r * (a * a ^ k) := by
                  simp only [sub_mul, one_mul, mul_assoc]
                _ = a ^ k - r * a ^ (k + 1) := by rw [← pow_succ']
                _ = 0 := by
                  have hr' : r * a ^ (k + 1) = a ^ k := by
                    simpa [smul_eq_mul] using hr
                  rw [hr', sub_self]
            have hra : r * a ∈ J := by
              change r * a ∈ Ring.jacobson S
              rw [hJ]
              exact (Ideal.span {a}).smul_mem r (Ideal.mem_span_singleton_self _)
            have hunit : IsUnit (1 - r * a) :=
              TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hra
            exact hak (hunit.mul_right_injective (by simpa using hzero))
          have hle : I' ≤ I := by
            rw [hI', hI]
            apply Submodule.span_le.mpr
            intro x hx
            rcases Set.mem_singleton_iff.mp hx with rfl
            rw [pow_succ']
            exact (Ideal.span {a ^ k}).smul_mem a (Ideal.mem_span_singleton_self _)
          let N : Submodule S ↥I := Submodule.comap I.subtype I'
          have hNbot : N ≠ ⊤ := by
            intro htop
            have hmem : (⟨a ^ k, by rw [hI]; exact Ideal.mem_span_singleton_self _⟩ : I) ∈ N := by
              rw [htop]
              exact Submodule.mem_top
            exact hnotnext (by simpa [N] using hmem)
          have hNcoat : IsCoatom N := by
            refine ⟨hNbot, ?_⟩
            intro K hNK
            obtain ⟨x, hxK, hxN⟩ := exists_mem_notMem_of_lt hNK
            have hxI : (x : S) ∈ I := x.property
            obtain ⟨r, hr⟩ :=
              Submodule.mem_span_singleton.mp (by simpa [hI] using hxI)
            have hrnotJ : r ∉ J := by
              intro hrJ
              apply hxN
              have hxI' : (x : S) ∈ I' := by
                rw [hI']
                rw [← hr]
                change r ∈ Ring.jacobson S at hrJ
                rw [hJ] at hrJ
                obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hrJ
                rw [← ht]
                simp only [smul_eq_mul]
                rw [mul_assoc, ← pow_succ']
                simpa [smul_eq_mul] using
                  (Ideal.span {a ^ (k + 1)}).smul_mem t (Ideal.mem_span_singleton_self _)
              simpa [N] using hxI'
            have hu : IsUnit r := (IsLocalRing.isUnit_or_mem_jacobson r).resolve_right hrnotJ
            obtain ⟨u, rfl⟩ := hu
            have hgenK : (⟨a ^ k, by rw [hI]; exact Ideal.mem_span_singleton_self _⟩ : I) ∈ K := by
              have := K.smul_mem (↑u⁻¹) hxK
              convert this using 1
              apply Subtype.ext
              change a ^ k = (↑u⁻¹ : S) • (x : S)
              rw [← hr]
              simp
            apply top_unique
            intro y _
            obtain ⟨t, ht⟩ :=
              Submodule.mem_span_singleton.mp (by simpa [hI] using y.property)
            have hmem : y = t • ⟨a ^ k, by rw [hI]; exact Ideal.mem_span_singleton_self _⟩ := by
              apply Subtype.ext
              simpa [smul_eq_mul] using ht.symm
            rw [hmem]
            exact K.smul_mem t hgenK
          have eN :=
            N.equivMapOfInjective I.subtype (Submodule.injective_subtype _)
          rw [Submodule.map_comap_subtype, inf_of_le_right hle] at eN
          have hNfl : IsFiniteLength S ↥N := eN.symm.isFiniteLength hsubfl
          have hsimpleLayer : IsSimpleModule S (↥I ⧸ N) :=
            isSimpleModule_iff_isCoatom.mpr hNcoat
          exact @IsFiniteLength.of_simple_quotient S _ (↥I) _ _ N hsimpleLayer hNfl
  have htopfl : IsFiniteLength S ↥(J ^ 0) := hflAux n 0 (by omega)
  have hJ0 : J ^ 0 = ⊤ := by simp
  rw [hJ0] at htopfl
  exact Submodule.topEquiv.isFiniteLength htopfl

/-- **Right uniserial + right coherent + nonzero right socle + nil radical implies right
Artinian and right principal ideal.** -/
@[dart_ring_theorem]
theorem T_101792 :
    P_76.right R ∧ P_87.right R ∧ P_100.right R ∧ P_22 R →
      P_63.right R ∧ P_66.right R := by
  rintro ⟨h76, h87, h100, h22⟩
  let S := Rᵐᵒᵖ
  have hchain : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I := h76
  have hdiv : ∀ a b : S, (∃ d : S, a = d * b) ∨ (∃ d : S, b = d * a) := by
    intro a b
    rcases hchain (Ideal.span {a}) (Ideal.span {b}) with h | h
    · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self a))
      exact Or.inl ⟨d, hd.symm⟩
    · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b))
      exact Or.inr ⟨d, hd.symm⟩
  have hBez : IsBezout S := FPFExchBez.isBezout_of_chain hdiv
  change Ring.socle S ≠ ⊥ at h100
  obtain ⟨s, hs, hs0⟩ := (Ring.socle S).ne_bot_iff.mp h100
  have hnontrivR : Nontrivial R := ⟨⟨s.unop, 0, by simpa using hs0⟩⟩
  have hlocal : IsLocalRing S := by
    change IsLocalRing Rᵐᵒᵖ
    exact (SymmetricRingProperty.symmetric_iff' R P_23).mp
      (@T_602 R _ hnontrivR h76)
  have hcoh : ∀ I : Ideal S, I.FG → Module.FinitePresentation S I := h87
  have hnil : ∀ x ∈ Ring.jacobson S, IsNilpotent x := by
    exact (SymmetricRingProperty.symmetric_iff' R P_22).mp h22
  have hJfg : (Ring.jacobson S).FG := by
    let L : Ideal S := Ideal.span {s}
    let hsL : ↥L := ⟨s, Ideal.subset_span (by simp)⟩
    let f : S →ₗ[S] L := LinearMap.toSpanSingleton S L hsL
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
      refine ⟨r, ?_⟩
      apply Subtype.ext
      simpa [f, hsL] using hr
    have hLfg : L.FG := by
      exact ⟨{s}, by simp [L]⟩
    have hLfp : Module.FinitePresentation S L := hcoh L hLfg
    have hker : (LinearMap.ker f).FG :=
      Module.FinitePresentation.fg_ker f hf
    have hkerJ : LinearMap.ker f = Ring.jacobson S := by
      apply le_antisymm
      · intro x hx
        rcases IsLocalRing.isUnit_or_mem_jacobson x with hu | hxJ
        · have hx0 : x * s = 0 := by
            have := LinearMap.mem_ker.mp hx
            simpa [f, hsL] using congrArg Subtype.val this
          exact False.elim (hs0 (hu.mul_right_injective (by simpa using hx0)))
        · exact hxJ
      · intro x hxJ
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        simp only [f, LinearMap.toSpanSingleton_apply]
        simpa [hsL] using jacobson_mul_socle_eq_zero hxJ hs
    rw [← hkerJ]
    exact hker
  have hJprincipal : ∃ a : S, Ring.jacobson S = Ideal.span {a} := by
    obtain ⟨a, ha⟩ := (hBez.isPrincipal_of_FG (Ring.jacobson S) hJfg).principal
    exact ⟨a, by simpa using ha⟩
  obtain ⟨a, hJspan⟩ := hJprincipal
  have haJ : a ∈ Ring.jacobson S := by
    rw [hJspan]
    exact Ideal.mem_span_singleton_self _
  have hnilA := hnil a haJ
  have hfl := @finiteLength_of_local_principal_nil_radical S _ hlocal a hJspan hnilA
  have hArt : IsArtinianRing S := (isFiniteLength_iff_isNoetherian_isArtinian).mp hfl |>.2
  have hNoeth : IsNoetherianRing S := (isFiniteLength_iff_isNoetherian_isArtinian).mp hfl |>.1
  have hPIR : IsPrincipalIdealRing S :=
    @IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout S _ hNoeth hBez
  change IsArtinianRing S ∧ IsPrincipalIdealRing S
  exact ⟨hArt, hPIR⟩

end DartLean
