module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.CSContinuous.DualKaschQuasiContinuous
public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.Injectivity.ChainRingInjectivity
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF
public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.RingProperties.P_92.Meta
public import DartLean.Slop.RingProperties.P_106.Meta
public import DartLean.Slop.RingTheorems.T_475
public import DartLean.Slop.RingTheorems.T_73
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_100139
public import DartLean.Slop.RingTheorems.T_100981
public import DartLean.Slop.RingTheorems.T_100987.PIRCSDualHelpers
public import DartLean.Slop.RingTheorems.T_100987

@[expose] public section

/-! # Semilocal principal ideal rings with opposite principal injectivity

Right principal injectivity gives left duality in a left principal ideal ring. The Johns ring
argument makes the radical nilpotent, so semilocality gives left Artinianity (Faith–Menal,
Proposition 3.3(iii), applied to the opposite ring). Johnson's primary decomposition
(Jategaonkar, *Left Principal Ideal Rings*, Chapter II, Theorems 4.1–4.2) then applies. In each primary
factor, a single local column gives a chain ring. With at least two columns, the relative
injectivity argument of `T_100987` applies through the left CS property.
Left Artinian left PIRs are right Kasch, so left duality supplies left CS.

The result adds left continuity and left Artinianity to left Ikeda–Nakayama. Conversely,
left continuity includes left CS, which with left Artinianity and the left PIR hypothesis gives
left duality by the graph-complement argument in `T_100987`. The equivalence uses a direct proof.
No published source is known.
-/

universe u

namespace DartLean

open PIRSerial PIRCSDual

namespace T101491

variable {R : Type u} [Ring R]

private theorem primary_case [Nontrivial R] [IsArtinianRing R] [IsPrincipalIdealRing R]
    (hcs : P_110.left R) (W : Ideal R) {s : ℕ} (hs : W ^ s = ⊥)
    (hp : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) :
    P_92.left R ∧ P_106.left R := by
  classical
  obtain ⟨n, c, hc, hcl⟩ := exists_local_family (R := R)
  rcases n with _ | n
  · exact (one_ne_zero (α := R) (by simpa using hc.complete.symm)).elim
  rcases n with _ | n
  · have h1 : c 0 = 1 := by simpa using hc.complete
    have hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := by
      intro I J
      apply lchain_of_local (hcl 0) I J
      all_goals rw [h1, Ideal.span_singleton_one]; exact le_top
    exact ⟨P_92_of_chain_of_nzd hchain (fun a ha =>
      IsArtinianRing.isUnit_iff_isRightRegular.mpr (fun x y h =>
        sub_eq_zero.mp (ha (x - y) (by rw [sub_mul]; exact sub_eq_zero.mpr h)))), T_73 hchain⟩
  have hB : BlockCond R := blockCond_of_isPrincipalIdealRing
  have hinj (i : Fin (n + 2)) : RInj (c i) 1 := by
    let k : Fin (n + 2) := if i = 0 then 1 else 0
    have hik : i ≠ k := by
      dsimp [k]
      split <;> rename_i h
      · rw [h]; exact Fin.zero_ne_one
      · exact h
    obtain ⟨v, w, -, hvk, -, -, hvw, -⟩ :=
      PIRPrimaryQF.exists_iso_of_primary hB W hs hp (hcl i) (hcl k)
    exact rInj_one_of_partner hcs hc hcl (Ne.symm hik) hvk hvw
  have h80 : P_80.left R := by
    apply Module.Baer.injective
    intro I g
    have hproj (i : Fin (n + 2)) : ∃ d : R, ∀ x : I, g x * c i = (x : R) * d := by
      apply hinj i I (by rw [Ideal.span_singleton_one]; exact le_top)
        ((LinearMap.toSpanSingleton R R (c i)).comp g)
      intro x
      change (g x * c i) * c i = g x * c i
      rw [mul_assoc, (hc.idem i).eq]
    choose d hd using hproj
    refine ⟨LinearMap.toSpanSingleton R R (∑ i, d i), fun x hx => ?_⟩
    change x * (∑ i, d i) = g ⟨x, hx⟩
    rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun i _ => hd i ⟨x, hx⟩),
      ← Finset.mul_sum, hc.complete, mul_one]
  exact ⟨T_89 h80, T_100139_left h80⟩

private theorem continuous_and_IN [Nontrivial R] [IsArtinianRing R] [IsPrincipalIdealRing R]
    (hcs : IsCSRing R) : P_92.left R ∧ P_106.left R := by
  obtain ⟨ι, _, I, _, ⟨φ⟩, hfac⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  have : Nonempty ι := by
    by_contra! h
    exact one_ne_zero (φ.injective (Subsingleton.elim _ _))
  have hpir (i : ι) : IsPrincipalIdealRing (R ⧸ I i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hp (i : ι) : P_92.left (R ⧸ I i) ∧ P_106.left (R ⧸ I i) := by
    have : IsArtinianRing (R ⧸ I i) :=
      (Ideal.Quotient.mk_surjective (I := I i)).isArtinianRing
    rcases subsingleton_or_nontrivial (R ⧸ I i) with h | h
    · have h80 : P_80.left (R ⧸ I i) := Module.Baer.injective fun _ _ =>
        ⟨0, fun _ _ => Subsingleton.elim _ _⟩
      exact ⟨T_89 h80, T_100139_left h80⟩
    obtain ⟨W, _, ⟨s, hs⟩, hW⟩ := hfac i
    have hcs_i := PIRPrimaryQF.isCSRing_of_pi (isCSRing_of_ringEquiv' φ hcs) i
    exact primary_case (P_110_of_isCSRing hcs_i) W hs hW
  exact ⟨P_92.well_defined φ.symm (MP_5_P_92 _ fun i => (hp i).1),
    P_106.well_defined φ.symm (MP_5_P_106 _ fun i => (hp i).2)⟩

end T101491

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101491 :
    (P_66.left R ∧ P_24 R ∧ P_95.right R) ↔
      (P_66.left R ∧ P_63.left R ∧ P_92.left R ∧ P_106.left R) := by
  constructor
  · rintro ⟨h66, h24, h95⟩
    have : IsPrincipalIdealRing R := h66
    rcases subsingleton_or_nontrivial R with h | h
    · have h80 : P_80.left R := Module.Baer.injective fun _ _ =>
        ⟨0, fun _ _ => Subsingleton.elim _ _⟩
      exact ⟨h66, inferInstanceAs (IsArtinianRing R), T_89 h80, T_100139_left h80⟩
    have hd : P_91.left R := T_100981 ⟨h66, h95⟩
    obtain ⟨n, hn⟩ := isNilpotent_jacobson_of_johns (isLeftDualRing_iff.mp hd)
    have : IsArtinianRing R := PIRBlocks.isArtinianRing_of_nil h24 (fun x hx =>
      ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩)
    have hcs := DualKasch.P_110_left_of_P_91_left_of_P_81_right hd PIRBlocks.P_81_right
    exact ⟨h66, inferInstanceAs (IsArtinianRing R),
      T101491.continuous_and_IN (isCSRing_of_P_110 hcs)⟩
  · rintro ⟨h66, h63, h92, -⟩
    have : IsArtinianRing R := h63
    exact ⟨h66, inferInstanceAs (IsArtinianRing (R ⧸ Ring.jacobson R)),
      T_475 (T_100987 ⟨h66, fun I _ => h92.1 I, h63⟩)⟩

theorem T_101491_right :
    (P_66.right R ∧ P_24 R ∧ P_95.left R) ↔
      (P_66.right R ∧ P_63.right R ∧ P_92.right R ∧ P_106.right R) := by
  rw [P_24.symmetric_iff' R, RingProperty.left_iff_right_op (P := P_95) R]
  exact T_101491 (R := Rᵐᵒᵖ)

end DartLean
