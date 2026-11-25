module

public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingProperties.P_71.Meta
public import DartLean.Slop.RingTheorems.T_100522
public import DartLean.Slop.RingTheorems.T_101303.Prime

@[expose] public section

/-! # `T_101303` — semiprime semilocal left FPF rings are left semihereditary

The semilocal quotient bounds the decomposition into directly irreducible central
corners. These corners inherit the hypotheses and are prime by the semiprime FPF
annihilator theorem. In each prime corner, the detected top of a finitely generated
left ideal gives projectivity. Left semiheredity passes to the finite product and
implies left CS in a left FPF ring by `T_100522`.
-/

namespace DartLean

open FPFNoetherianSemiprime T101303

universe u

/-- A semiprime semilocal left FPF ring is left semihereditary. -/
@[dart_ring_theorem]
theorem T_101303 {R : Type u} [Ring R] :
    P_79.left R ∧ P_24 R ∧ P_11 R → P_71.left R := by
  classical
  rintro ⟨hfpf, hsl, hsp⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro I _
    exact SPFPF.projective_of_subsingleton I
  let S := R ⧸ Ring.jacobson R
  let π : R →+* S := Ideal.Quotient.mk _
  have : IsArtinianRing S := hsl
  have : IsSemisimpleRing S :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  obtain ⟨s, hs, horth, hsum⟩ :=
    exists_blocks_le_of_ringHom π
      (fun _ he hzero => eq_zero_of_isIdempotentElem_of_mem_jacobson he
        (Ideal.Quotient.eq_zero_iff_mem.mp hzero))
      (1 : R) IsIdempotentElem.one Set.one_mem_center
  have he : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem i := (hs i i.property).1.1
      ortho i j hij := horth i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hsum }
  have : Nonempty s := by
    have hne : s.Nonempty := by
      apply Finset.ne_empty_iff_nonempty.mp
      intro hempty
      simp [hempty, zero_ne_one] at hsum
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩⟩
  let φ := he.ringEquivOfIsMulCentral (fun i => (hs i i.property).1.2.1)
  apply P_71.well_defined φ.symm
  apply MP_5_P_71
  intro i
  have hb := (hs i i.property).1
  have hc := hb.2.1
  have hcornerFPF := P_79_left_corner (he.idem i) hc hfpf
  have hcornerSL := MP_7_P_24 (he.idem i) hsl
  have hcornerSP := MP_7_P_11 (he.idem i) hsp
  have h38 := P_38_corner (he.idem i) hc hb.2.2.2
  have h9 := FPFGoldie.P_9_of_fpf_of_P_38 hcornerSP hcornerFPF h38
  exact projective_ideal_of_prime h9 hcornerFPF hcornerSL

/-- A semiprime semilocal left FPF ring is left CS. -/
theorem T_101303_cs {R : Type u} [Ring R] :
    P_79.left R ∧ P_24 R ∧ P_11 R → P_110.left R :=
  fun h => T_100522 ⟨T_101303 h, h.1⟩

/-- A semiprime semilocal right FPF ring is right semihereditary. -/
theorem T_101303_right {R : Type u} [Ring R] :
    P_79.right R ∧ P_24 R ∧ P_11 R → P_71.right R :=
  fun ⟨hfpf, hsl, hsp⟩ => T_101303 (R := Rᵐᵒᵖ) ⟨hfpf, P_24.symmetric hsl, P_11.symmetric hsp⟩

/-- A semiprime semilocal right FPF ring is right CS. -/
theorem T_101303_cs_right {R : Type u} [Ring R] :
    P_79.right R ∧ P_24 R ∧ P_11 R → P_110.right R :=
  fun ⟨hfpf, hsl, hsp⟩ => T_101303_cs (R := Rᵐᵒᵖ)
    ⟨hfpf, P_24.symmetric hsl, P_11.symmetric hsp⟩

end DartLean
