module

public import DartLean.Slop.Distributive.PrimarySerialPIR
public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100479` — Abelian Artinian rings: serial ⟺ principal ideal ring

With DaRT's left Artinian ∧ left principal ideal ring ⟹ left serial it gives the entry (`T_100479`)
and its one-sided form (`T_100479_left`).

**Citation.** S. Asgari, M. Behboodi, S. Khedrizadeh, *Several characterizations of left Köthe
rings*, Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat. RACSAM (2023), **Proposition 4.6,
(2) ⟺ (11)**, for an Abelian ring that is Artinian on both sides, with serial and principal ideal
ring meant two-sidedly.

**Generalization over the entry.** The equivalence holds one side at a time
(`T_100479_left`): an Abelian *left* Artinian ring is left serial iff it is a left principal
ideal ring. The `⟸` direction needs no Abelian hypothesis at all (Köthe–Asano, one-sided,
`PIRSerial.P_77_left_of_isPrincipalIdealRing`), and the `⟹` direction needs only left Noetherian
in place of left Artinian (`isPrincipalIdealRing_of_P_77_left_of_P_40`). These one-sided forms go
beyond the paper.

**Proof of `⟹`.** Left serial gives complete orthogonal idempotents `xₗ` with every `R xₗ`
uniserial; Abelian makes them central. For a left ideal `I`, each `I ∩ R xₗ` is a Noetherian
chain, hence `= R zₗ`; then `xₗ (∑ zₘ) = zₗ`, and `a = ∑ (xₗ a)` with `xₗ a ∈ I ∩ R xₗ` gives
`I = R (∑ zₘ)`. -/

variable {R : Type u} [Ring R]

/-- An Abelian (idempotents central) left Noetherian left serial ring is a left principal ideal
ring. -/
theorem isPrincipalIdealRing_of_P_77_left_of_P_40 [IsNoetherianRing R] (h77 : P_77.left R)
    (h40 : P_40 R) : IsPrincipalIdealRing R := by
  classical
  obtain ⟨κ, _, x, hx, hcu⟩ := NoethSerial.exists_family_left h77
  have hid : ∀ l, IsIdempotentElem (x l) := hx.idem
  have hcen : ∀ l r, x l * r = r * x l := fun l r => h40 (x l) (hid l) r
  have hmem : ∀ l, ∀ z ∈ Ideal.span ({x l} : Set R), z * x l = z := fun l z hz => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, (hid l).eq]
  have hch : ∀ l, ∀ J K : Ideal R, J ≤ Ideal.span {x l} → K ≤ Ideal.span {x l} →
      J ≤ K ∨ K ≤ J := fun l =>
    SerialSemiprimeNoeth.chain_of_elem (hid l) fun a b =>
      hcu l (a * x l) (b * x l) (by rw [mul_assoc, (hid l).eq]) (by rw [mul_assoc, (hid l).eq])
  refine ⟨fun I => ?_⟩
  have hz : ∀ l, ∃ z ∈ I ⊓ Ideal.span {x l}, I ⊓ Ideal.span {x l} = Ideal.span {z} := fun l =>
    PrimarySerialPIR.exists_eq_span_of_chain _ fun A B hA hB =>
      hch l A B (hA.trans inf_le_right) (hB.trans inf_le_right)
  choose z hzI hzspan using hz
  refine ⟨∑ l, z l, le_antisymm (fun a ha => ?_) ?_⟩
  · -- `xₗ (∑ zₘ) = zₗ`
    have hxz : ∀ l, x l * ∑ m, z m = z l := by
      intro l
      rw [Finset.mul_sum, Finset.sum_eq_single l]
      · rw [hcen, hmem l _ (Submodule.mem_inf.mp (hzI l)).2]
      · intro m _ hml
        rw [hcen, ← hmem m _ (Submodule.mem_inf.mp (hzI m)).2, mul_assoc,
          hx.ortho hml, mul_zero]
      · simp
    have hsum : a = ∑ l, x l * a := by rw [← Finset.sum_mul, hx.complete, one_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hal : x l * a ∈ I ⊓ Ideal.span {x l} := by
      refine Submodule.mem_inf.mpr ⟨I.mul_mem_left _ ha, ?_⟩
      rw [hcen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rw [hzspan l] at hal
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hal
    rw [← hc, ← hxz l, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      (Submodule.sum_mem _ fun l _ => (Submodule.mem_inf.mp (hzI l)).1)

/-- **T_100479, one-sided generalization.** An Abelian left Artinian ring is left serial iff it is a
left principal ideal ring. -/
theorem T_100479_left (h40 : P_40 R) (h63 : P_63.left R) :
    P_77.left R ↔ P_66.left R := by
  have : IsArtinianRing R := h63
  exact ⟨fun h77 => isPrincipalIdealRing_of_P_77_left_of_P_40 h77 h40,
    fun h66 => by
      have : IsPrincipalIdealRing R := h66
      exact PIRSerial.P_77_left_of_isPrincipalIdealRing⟩

/-- **T_100479, `⟹` with Noetherian** (`LOG.yaml`). An Abelian left Noetherian left serial ring is a
left principal ideal ring. -/
@[dart_ring_theorem]
theorem T_100479 :
    P_40 R ∧ P_64.left R ∧ P_77.left R → P_66.left R :=
  fun ⟨h40, h64, h77⟩ => have : IsNoetherianRing R := h64
  isPrincipalIdealRing_of_P_77_left_of_P_40 h77 h40

/-- **T_100479** (Asgari–Behboodi–Khedrizadeh, Prop. 4.6 (2) ⟺ (11)). An Abelian ring that is
Artinian on both sides is serial (both sides) iff it is a principal ideal ring (both sides). -/
theorem T_100479_iff :
    P_40 R ∧ P_63.left R ∧ P_63.right R ∧ (P_77.left R ∧ P_77.right R) ↔ P_40 R ∧ P_63.left R ∧ P_63.right R ∧ (P_66.left R ∧ P_66.right R) :=
  and_congr_right_iff.mpr fun h40 => and_congr_right_iff.mpr fun h63l => and_congr_right_iff.mpr fun h63r => and_congr (T_100479_left h40 h63l)
    (T_100479_left (R := Rᵐᵒᵖ) ((SymmetricRingProperty.symmetric_iff' R P_40).mp h40) h63r)

end DartLean
