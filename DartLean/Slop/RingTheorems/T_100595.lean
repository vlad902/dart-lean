module

public import DartLean.Slop.Regular.ExchangeMaximalBadIdeal
public import DartLean.Slop.PI.PIRowenCenter
public import DartLean.Slop.RingProperties.P_31.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100595` — PI ∧ top regular ⟹ stable range 1

**Citation** (`T_100595/CITE.yaml`): H.-P. Yu, *Stable range one for exchange rings*, J. Pure
Appl. Algebra **98** (1995) 105–109, **Corollary 2** (exchange PI rings have stable range 1),
applied to `R ⧸ J(R)`, which is regular hence exchange and PI; stable range 1 then lifts from
`R ⧸ J(R)` to `R` (Bass; `isStableRange1_of_quotient_jacobson`).

**Proof formalized** (no exchange-ring theory, no primitive ideals).  Write `R̄ = R ⧸ J(R)`: it
is von Neumann regular (`P_31`) and PI (`P_51` passes to images).
1. By Chen's maximal-bad-ideal reduction (`ChenExchange.isStableRange1_of_quotients`) it suffices
   that every nontrivial indecomposable factor `S` of `R̄` has stable range 1; `S` is regular
   and PI.
2. *`S` is simple.*  `S` is semiprime (regular), so by Rowen's theorem
   (`PIRowen.exists_mem_center`) a nonzero ideal `I` contains a nonzero central `c`.  Write
   `c = c y c` and `e = c y = y c`.  Then `e` is idempotent, `e s = (y s c) e` and
   `s e = e (c s y)`, so `e s = e s e = s e`: `e` is central, hence `0` or `1`; `e = 0` would
   give `c = e c = 0`, so `1 = c y ∈ I`.
3. A simple PI ring is simple Artinian (Kaplansky, `Kaplansky.P_4_of_P_74_of_P_51`), hence
   semisimple, hence of stable range 1.
4. So `R̄` has stable range 1, and so does `R`.
-/

namespace PITopRegular

variable {S : Type u} [Ring S]

/-- A nontrivial von Neumann regular PI ring with no nontrivial central idempotents is simple. -/
theorem isSimpleRing_of_vnr_of_P_51 [Nontrivial S] (hreg : ∀ x : S, ∃ y : S, x = x * y * x)
    (h51 : P_51 S)
    (hind : ∀ e : S, IsIdempotentElem e → (∀ s, e * s = s * e) → e = 0 ∨ e = 1) :
    IsSimpleRing S := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.mpr fun hI => ?_
  have h11 : P_11 S := fun a ha => by
    obtain ⟨y, hy⟩ := hreg a
    rw [hy, ha y]
  obtain ⟨c, hcI, hc0, hc⟩ := PIRowen.exists_mem_center h11 h51 hI
  have hcom : ∀ g : S, g * c = c * g := fun g => Subring.mem_center_iff.mp hc g
  obtain ⟨y, hy⟩ := hreg c
  have hec : c * y * c = c := hy.symm
  have hce : c * (c * y) = c := by rw [← hcom (c * y), hec]
  have hee : c * y * (c * y) = c * y := by rw [← mul_assoc, hec]
  obtain ⟨e, he_def⟩ : ∃ e, e = c * y := ⟨_, rfl⟩
  rw [← he_def] at hec hce hee
  have h1 : ∀ s, e * s = y * s * c * e := fun s => by
    rw [mul_assoc (y * s) c e, hce, hcom (y * s), he_def, mul_assoc]
  have h2 : ∀ s, s * e = e * (c * s * y) := fun s => by
    rw [← mul_assoc e, ← mul_assoc e, hec, he_def, ← mul_assoc, hcom s]
  have hcen : ∀ s, e * s = s * e := fun s => by
    have a1 : e * s * e = e * s := by rw [h1 s, mul_assoc, hee]
    have a2 : e * (s * e) = s * e := by rw [h2 s, ← mul_assoc, hee]
    rw [← a1, mul_assoc, a2]
  rcases hind e hee hcen with h0 | h1'
  · exact absurd (by rw [← hec, h0, zero_mul]) hc0
  · exact TwoSidedIdeal.eq_top I (h1' ▸ (he_def ▸ I.mul_mem_right c y hcI))

/-- A von Neumann regular PI ring has stable range 1. -/
theorem isStableRange1_of_vnr_of_P_51 (hreg : ∀ x : S, ∃ y : S, x = x * y * x)
    (h51 : P_51 S) : IsStableRange1 S := by
  refine ChenExchange.isStableRange1_of_quotients fun Q hnt _ hind => ?_
  set π := Ideal.Quotient.mk Q.asIdeal
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hreg' : ∀ x : S ⧸ Q.asIdeal, ∃ y, x = x * y * x := fun x => by
    obtain ⟨r, rfl⟩ := hπ x
    obtain ⟨y, hy⟩ := hreg r
    exact ⟨π y, by rw [← map_mul, ← map_mul, ← hy]⟩
  have h51' : P_51 (S ⧸ Q.asIdeal) := P51.P_51_of_surjective π hπ h51
  have := isSimpleRing_of_vnr_of_P_51 hreg' h51' hind
  have h4 : P_4 (S ⧸ Q.asIdeal) := Kaplansky.P_4_of_P_74_of_P_51 (T_18 this).1 h51'
  have : IsArtinianRing (S ⧸ Q.asIdeal) := h4.2
  have : IsSemisimpleRing (S ⧸ Q.asIdeal) :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr this
  exact isStableRange1_of_isSemisimpleRing _

end PITopRegular

/-- **T_100595.** A PI ring whose quotient by the Jacobson radical is von Neumann regular has stable
range 1. -/
@[dart_ring_theorem]
theorem T_100595 {R : Type u} [Ring R] :
    P_51 R ∧ P_31 R → P_27 R :=
  fun ⟨h51, h31⟩ => isStableRange1_of_quotient_jacobson <|
    PITopRegular.isStableRange1_of_vnr_of_P_51 h31
      (P51.P_51_of_surjective _ Ideal.Quotient.mk_surjective h51)

end DartLean
