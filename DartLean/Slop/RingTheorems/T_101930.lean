module

public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.Injectivity.LocalSimpleInjectiveSocle
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.RingProperties.P_92.Meta
public import DartLean.Slop.RingTheorems.T_100106
public import DartLean.Slop.RingTheorems.T_100267
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingTheorems.T_100608
public import DartLean.Slop.RingTheorems.T_100808
public import DartLean.Slop.RingTheorems.T_156
public import DartLean.Slop.RingTheorems.T_159
public import DartLean.Slop.RingTheorems.T_270
public import DartLean.Slop.RingTheorems.T_458
public import DartLean.Slop.RingTheorems.T_86
public import DartLean.Slop.RingTheorems.T_88
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_101930` — Abelian semiperfect rings with essential socles: right continuity

**Rule.** *Abelian ∧ pseudo-Frobenius on the left ⟹ continuous on the right*.

**Strengthened statement** (`T_101930`, side codes `0:40 ∧ 0:25 ∧ 2:101 ∧ 3:101 ∧
2:107 ⟹ 3:92`): *an Abelian semiperfect ring with essential left and right socles that is left
simple-injective is right continuous.*  A left PF ring has all five hypotheses
(`T_88`: semiperfect; `T_86`: essential left socle and left self-injective, hence left
simple-injective by `T_91`, `T_159`; `T_100808` + `T_100267`: a left cogenerator ring has
essential right socle), so `T_101930_PF` is the special case.

**Proof** (factor reduction).
1. Semiperfect gives a complete orthogonal family of local idempotents `e₁, …, eₙ`
   (`DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25`); Abelian makes them central, so
   `R ≅ ∏ eᵢ R eᵢ` with every factor local.
2. The three socle / injectivity hypotheses pass to the factors of a product: essential socle
   (`P_101_left_of_pi`, below, on both sides via `RingEquiv.piMulOpposite`) and left
   simple-injectivity (`PIRSocleFactor.P_107_left_of_pi`).
3. On a local factor `C`: the essential left socle is nonzero (`T_156`), so with left
   simple-injectivity both socles are simple (`LocalSimpleInjectiveSocle.P_98_left_and_right`).  Essential and simple right socle make `C` right uniform (`T_270`),
   hence right CS (`T_458`).  Local rings are Abelian and semiperfect (`T_96`), so `C` is Kasch on
   both sides (`T_100608`), and `T_100106` (mirror) gives right continuity.
4. Right continuity is closed under finite products (`MP_5_P_92`, applied to `∏ Cᵢᵐᵒᵖ`).

**Abelian is load-bearing.**  P. Ara and J. K. Park, *On continuous semiprimary rings*, Comm.
Algebra 19 (1991), Remark (4) after Cor. 2.7, p. 1955, note that *local* left PF rings are
(right) continuous, while for the Dischinger–Müller local left PF ring `R` that is not right PF,
`M₂(R)` is left PF but not right continuous.

No published source is known beyond the local case above; the proof is this project's own. -/

open MulOpposite

namespace AbelianPFContinuous

/-- **Essential socle passes to a factor of a product.**  A nonzero left ideal `K` of `B i` gives
the nonzero left ideal `singleI i K` of the product; a nonzero element of the product's socle in it
is concentrated at `i`, and its `i`-th coordinate lies in `soc(B i) ⊓ K`. -/
theorem P_101_left_of_pi {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]
    (h : P_101.left (∀ j, B j)) (i : ι) : P_101.left (B i) := by
  intro K hK
  have hne := h (PiSocle.singleI i K) (PiSocle.singleI_ne_bot hK)
  obtain ⟨x, ⟨hxs, hxK⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxi : x i ≠ 0 := by
    intro hxi
    apply hx0
    funext j
    by_cases hj : j = i
    · subst hj; exact hxi
    · exact hxK.2 j hj
  refine (Submodule.ne_bot_iff _).mpr ⟨x i, ⟨?_, hxK.1⟩, hxi⟩
  exact (Ideal.mem_pi _ _).mp (PiSocle.socle_le_pi hxs) i

/-- Essential right socle passes to a factor of a product. -/
theorem P_101_right_of_pi {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]
    (h : P_101.right (∀ j, B j)) (i : ι) : P_101.right (B i) :=
  P_101_left_of_pi (B := fun j => (B j)ᵐᵒᵖ)
    (P_101.well_defined (RingEquiv.piMulOpposite B) h) i

variable {R : Type u} [Ring R]

/-- **The local case.**  A local ring with essential socles on both sides that is left
simple-injective is right continuous. -/
theorem P_92_right_of_local [IsLocalRing R] (h101l : P_101.left R) (h101r : P_101.right R)
    (h107 : P_107.left R) : P_92.right R := by
  have h23 : P_23 R := inferInstanceAs (IsLocalRing R)
  have h100 : P_100.left R := T_156 h101l
  have h98r : P_98.right R := (LocalSimpleInjectiveSocle.P_98_left_and_right h107 h100).2
  have h105 : P_105.right R := T_270 (R := Rᵐᵒᵖ) ⟨h101r, h98r⟩
  have h110 : P_110.right R := (T_458.mpr h105).1
  have h40 : P_40 R := fun e he x => by
    rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl <;> simp
  have h25 : P_25 R := T_96 h23
  have h81l : P_81.left R := T_100608 ⟨h40, h25, h101l⟩
  have h81r : P_81.right R := T_100608_right ⟨h40, h25, h101r⟩
  exact (T_100106_mirror.mp ⟨h110, h81l, h81r⟩).2.1

/-- **The factor reduction.** -/
theorem P_92_right [Nontrivial R] (h40 : P_40 R) (h25 : P_25 R) (h101l : P_101.left R)
    (h101r : P_101.right R) (h107 : P_107.left R) : P_92.right R := by
  obtain ⟨n, e, he, hlocal⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  let C (i : Fin n) := (he.idem i).Corner
  have hcent (i : Fin n) : IsMulCentral (e i) :=
    Semigroup.mem_center_iff.mpr fun r => (h40 (e i) (he.idem i) r).symm
  let E : R ≃+* ∀ i, C i := he.ringEquivOfIsMulCentral hcent
  have : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  have hl : P_101.left (∀ i, C i) := P_101.well_defined E h101l
  have hr : P_101.right (∀ i, C i) := P_101.well_defined (RingEquiv.op E) h101r
  have hsi : P_107.left (∀ i, C i) := P_107.well_defined E h107
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_92 (fun i => (C i)ᵐᵒᵖ)
    ((RingEquiv.op E).trans (RingEquiv.piMulOpposite C)) fun i => ?_
  obtain ⟨_, hloc⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let _ : IsLocalRing (C i) := hloc
  exact P_92_right_of_local (P_101_left_of_pi hl i) (P_101_right_of_pi hr i)
    (PIRSocleFactor.P_107_left_of_pi hsi i)

end AbelianPFContinuous

variable {R : Type u} [Ring R]

/-- **T_101930** (matching `T_101930/LOG.yaml`, side codes `0:40 ∧ 0:25 ∧ 2:101 ∧ 3:101 ∧ 2:107 ⟹
3:92`): *an Abelian semiperfect ring with essential socle on both sides that is left
simple-injective is right continuous.* -/
@[dart_ring_theorem]
theorem T_101930 [Nontrivial R] :
    P_40 R ∧ P_25 R ∧ P_101.left R ∧ P_101.right R ∧ P_107.left R → P_92.right R :=
  fun ⟨h40, h25, h101l, h101r, h107⟩ => AbelianPFContinuous.P_92_right h40 h25 h101l h101r h107

/-- **T_101930, mirror**: the left-handed version. -/
theorem T_101930_left [Nontrivial R] :
    P_40 R ∧ P_25 R ∧ P_101.right R ∧ P_101.left R ∧ P_107.right R → P_92.left R :=
  fun ⟨h40, h25, h101r, h101l, h107⟩ =>
    (RingProperty.left_iff_right_op R).mpr (AbelianPFContinuous.P_92_right (R := Rᵐᵒᵖ)
      (P_40.symmetric h40) (P_25.symmetric h25) h101r
      ((RingProperty.left_iff_right_op R).mp h101l) h107)

/-- **T_101930_PF**: *Abelian ∧ left pseudo-Frobenius ⟹ right continuous.* -/
theorem T_101930_PF [Nontrivial R] : P_40 R ∧ P_78.left R → P_92.right R := by
  rintro ⟨h40, h78⟩
  obtain ⟨h101l, h80, -⟩ := T_86.mp h78
  have h102 : P_102.{u}.left R := (T_100808.mpr h78).2
  have h101r : P_101.right R :=
    T_100267 (R := Rᵐᵒᵖ) (P_102.well_defined (RingEquiv.opOp R) h102)
  exact T_101930 ⟨h40, T_88 h78, h101l, h101r, T_159 (T_91 h80)⟩

end DartLean
