module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.Injectivity.SemiperfectMininjective
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101116` — left principally injective ∧ left Kasch ∧ semilocal ⟹ right finitely cogenerated

**Citation.**  No published source is known for the semilocal case.
The semiperfect case is the mirror of W. K. Nicholson, M. F. Yousif, *Principally injective
rings*, J. Algebra 174 (1995) 77–93, Lemma 2.3 / Theorem 2.4, whose proof uses idempotents of `R`
and so does not cover semilocal rings; this is this project's own proof.  Step 2 below is the
mirror of N–Y, *Quasi-Frobenius Rings* (2003), Proposition 5.50 / Theorem 5.52 (semilocal ∧ left
mininjective ⟹ `Sₗ` finitely generated as a right module); the essentiality of step 3 is not there.

Write `l(·)`, `r(·)` for left / right annihilators.  Left P-injectivity is `r(l(a)) = aR`
(`P_95_iff`).

**Proof.**
1. (*`r(M)` is `0` or a minimal right ideal*, `key`.)  Let `M` be a maximal left ideal and
   `0 ≠ y ∈ r(M)`.  Then `l(y) = M`, so `r(M) = r(l(y)) = yR`.  For `yt ≠ 0`, `l(yt) ⊇ M` is proper,
   so `l(yt) = l(y)` and `y ∈ r(l(yt)) = ytR`: `yR` is a minimal right ideal.
2. (*Decomposition*, `exists_decomp_mod_jacobson`.)  `R ⧸ J` is semisimple: `1 ≡ e₁ + ⋯ + eₙ`
   (mod `J`) with maximal left ideals `Mᵢ ⊇ J` and `Mᵢ eᵢ ⊆ J` (`ēᵢ` the components of `1` in a
   decomposition of `R ⧸ J` into simple left ideals, `Mᵢ` the preimage of the sum of the others).
   Hence every `y ∈ r(J)` is `∑ eᵢ y` with `eᵢ y ∈ r(Mᵢ)`: `r(J) ⊆ r(M₁) + ⋯ + r(Mₙ)`.
3. (*Essentiality; uses left Kasch.*)  Let `0 ≠ a`.  Pick a maximal left ideal `M ⊇ l(a)`; left
   Kasch gives `0 ≠ s ∈ r(M)`, and `l(a) ⊆ M ⊆ l(s)` gives `s ∈ r(l(a)) = aR`.  As `J ⊆ M`,
   `s ∈ r(J)`.  So every nonzero right ideal meets the finite sum `∑ r(Mᵢ)` of minimal right
   ideals, which is therefore essential, and `R` is right finitely cogenerated
   (`P_103_left_of_le_iSup` in `Rᵐᵒᵖ`).

Neither the socle nor conjugacy of idempotents is needed; the argument also shows
`Soc(R_R) = r(J) = ∑ r(Mᵢ)` has finite length. -/

namespace PInjKaschSemilocal

open ContKasch MinInjKasch

variable {R : Type u} [Ring R]

/-- A semisimple ring has `1 = e₁ + ⋯ + eₙ` with maximal left ideals `Nᵢ`, `Nᵢ eᵢ = 0`. -/
theorem exists_decomp (Q : Type u) [Ring Q] [IsSemisimpleRing Q] :
    ∃ (t : Finset (Ideal Q)) (e : Ideal Q → Q) (N : Ideal Q → Ideal Q),
      ∑ S ∈ t, e S = 1 ∧ ∀ S ∈ t, (N S).IsMaximal ∧ ∀ m ∈ N S, m * e S = 0 := by
  classical
  obtain ⟨s, hind, htop, hsimp⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top Q Q
  have h1 : (1 : Q) ∈ sSup s := htop ▸ Submodule.mem_top
  obtain ⟨t, hts, ht1⟩ := Submodule.mem_sSup_iff_exists_finset.1 h1
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (fun i => i) (1 : Q)).1 ht1
  refine ⟨t, fun S => (μ S : Q), fun S => sSup (s \ {S}), hμ, fun S hS => ?_⟩
  have hSs : S ∈ s := hts hS
  have hcompl : IsCompl S (sSup (s \ {S})) := by
    refine ⟨hind.disjoint_sSup hSs Set.sdiff_subset (fun h => h.2 rfl), ?_⟩
    rw [codisjoint_iff, ← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hSs, htop]
  have hcoat : IsCoatom (sSup (s \ {S})) :=
    hcompl.isAtom_iff_isCoatom.1 (isSimpleModule_iff_isAtom.1 (hsimp S hSs))
  refine ⟨Ideal.isMaximal_def.2 hcoat, fun m hm => ?_⟩
  have hle : ∀ T ∈ t.erase S, m * (μ T : Q) ∈ sSup (s \ {S}) := fun T hT => by
    obtain ⟨hTS, hTt⟩ := Finset.mem_erase.1 hT
    exact le_sSup (show T ∈ s \ {S} from ⟨hts hTt, hTS⟩) (Ideal.mul_mem_left _ m (μ T).property)
  have heq : m * (μ S : Q) = m - ∑ T ∈ t.erase S, m * (μ T : Q) := by
    rw [eq_sub_iff_add_eq, Finset.add_sum_erase t (fun T => m * (μ T : Q)) hS, ← Finset.mul_sum, hμ,
      mul_one]
  have hmem : m * (μ S : Q) ∈ S ⊓ sSup (s \ {S}) :=
    ⟨Ideal.mul_mem_left _ m (μ S).property, heq ▸ Submodule.sub_mem _ hm (Submodule.sum_mem _ hle)⟩
  rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem

/-- **Step 2**, lifted to `R`: `1 ≡ ∑ eᵢ` (mod `J`), `Mᵢ` maximal left ideals, `Mᵢ eᵢ ⊆ J`. -/
theorem exists_decomp_mod_jacobson (h : P_24 R) :
    ∃ (t : Finset (Ideal (R ⧸ Ring.jacobson R))) (e : Ideal (R ⧸ Ring.jacobson R) → R)
      (M : Ideal (R ⧸ Ring.jacobson R) → Ideal R),
      1 - ∑ S ∈ t, e S ∈ Ring.jacobson R ∧
        ∀ S ∈ t, (M S).IsMaximal ∧ ∀ m ∈ M S, m * e S ∈ Ring.jacobson R := by
  classical
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  obtain ⟨t, e, N, he1, hN⟩ := exists_decomp (R ⧸ Ring.jacobson R)
  choose e' he' using fun S => Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (e S)
  refine ⟨t, e', fun S => (N S).comap π, ?_, fun S hS => ⟨?_, fun m hm => ?_⟩⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, map_one]
    simp only [he', he1, sub_self]
  · have := (hN S hS).1
    exact Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    rw [he']
    exact (hN S hS).2 _ hm

/-- If `M` is a maximal left ideal and `0 ≠ z` with `M z = 0`, then `l(z) = M`. -/
theorem mem_of_mul_eq_zero {m : Ideal R} (hm : m.IsMaximal) {z : R} (hz : z ≠ 0)
    (hmz : ∀ x ∈ m, x * z = 0) {x : R} (hx : x * z = 0) : x ∈ m := by
  have hle : m ≤ leftAnnihilator {z} := fun x hx => by simpa using hmz x hx
  have hne : leftAnnihilator ({z} : Set R) ≠ ⊤ := fun h => by
    have : (1 : R) ∈ leftAnnihilator ({z} : Set R) := h ▸ Submodule.mem_top
    exact hz (by simpa using this)
  rw [hm.eq_of_le hne hle]
  simpa using hx

/-- **Step 1.**  For a maximal left ideal `M` and `0 ≠ y ∈ r(M)` over a left P-injective ring:
`yR` is a minimal right ideal and `r(M) = yR`. -/
theorem key (hpi : P_95.left R) {m : Ideal R} (hm : m.IsMaximal) {y : R} (hy : y ≠ 0)
    (hmy : ∀ x ∈ m, x * y = 0) :
    (∀ t, y * t ≠ 0 → ∃ u, y * t * u = y) ∧ ∀ b, (∀ x ∈ m, x * b = 0) → ∃ c, b = y * c := by
  have hE := (P_95_iff R).1 hpi
  refine ⟨fun t ht => ?_, fun b hb => hE y b fun x hx => hb x (mem_of_mul_eq_zero hm hy hmy hx)⟩
  obtain ⟨c, hc⟩ := hE (y * t) y fun x hx =>
    hmy x (mem_of_mul_eq_zero hm ht (fun x hx => by rw [← mul_assoc, hmy x hx, zero_mul]) hx)
  exact ⟨c, hc.symm⟩

/-- `r(M)` as a left ideal of `Rᵐᵒᵖ`. -/
abbrev rAnn (m : Ideal R) : Ideal Rᵐᵒᵖ := leftAnnihilator (op '' (m : Set R))

theorem mem_rAnn {m : Ideal R} {z : Rᵐᵒᵖ} : z ∈ rAnn m ↔ ∀ x ∈ m, x * unop z = 0 := by
  simp only [rAnn, mem_leftAnnihilator, Set.mem_image, SetLike.mem_coe, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun x _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa using congrArg unop h
  · exact unop_injective (by simpa using h)

/-- **Step 1** in `Rᵐᵒᵖ`: `r(M)` is a minimal right ideal or zero. -/
theorem rAnn_isAtom_or_eq_bot (hpi : P_95.left R) {m : Ideal R} (hm : m.IsMaximal) :
    IsAtom (rAnn m) ∨ rAnn m = ⊥ := by
  by_cases h : rAnn m = ⊥
  · exact Or.inr h
  left
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hy0 : unop z ≠ 0 := fun h0 => hz0 (by simpa using congrArg op h0)
  obtain ⟨hmin, hr⟩ := key hpi hm hy0 (mem_rAnn.1 hz)
  have hmin' : IsMinElt z := ⟨hz0, fun t ht => by
    have ht' : unop z * unop t ≠ 0 := fun h0 => ht (by simpa using congrArg op h0)
    obtain ⟨u, hu⟩ := hmin _ ht'
    exact ⟨op u, by simpa [mul_assoc] using congrArg op hu⟩⟩
  have heq : rAnn m = Ideal.span {z} := by
    refine le_antisymm (fun w hw => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hz)
    obtain ⟨c, hc⟩ := hr _ (mem_rAnn.1 hw)
    exact Ideal.mem_span_singleton'.2 ⟨op c, by simpa using congrArg op hc.symm⟩
  rw [heq]
  exact hmin'.isAtom

/-- **T_101116, core.** -/
theorem P_103_right (hpi : P_95.left R) (hK : P_81.left R) (h24 : P_24 R) : P_103.right R := by
  classical
  have hE := (P_95_iff R).1 hpi
  obtain ⟨t, e, M, h1, hM⟩ := exists_decomp_mod_jacobson h24
  -- Step 2: `r(J) ⊆ ∑ r(Mᵢ)`
  have hdec : ∀ y : R, (∀ j ∈ Ring.jacobson R, j * y = 0) → op y ∈ ⨆ S ∈ t, rAnn (M S) := by
    intro y hy
    have hy' : y = ∑ S ∈ t, e S * y := by
      have := hy _ h1
      rw [sub_mul, one_mul, sub_eq_zero] at this
      conv_lhs => rw [this]
      rw [Finset.sum_mul]
    rw [hy', Finset.op_sum]
    refine Submodule.sum_mem_biSup fun S hS => mem_rAnn.2 fun x hx => ?_
    rw [unop_op, ← mul_assoc]
    exact hy _ ((hM S hS).2 x hx)
  refine P_103_left_of_le_iSup (R := Rᵐᵒᵖ) (t.image fun S => rAnn (M S)) ?_ ?_
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
    exact rAnn_isAtom_or_eq_bot hpi (hM S hS).1
  -- Step 3: essentiality
  intro K hK0
  rw [Finset.iSup_finset_image]
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hne : leftAnnihilator ({unop z} : Set R) ≠ ⊤ := fun h => by
    have : (1 : R) ∈ leftAnnihilator ({unop z} : Set R) := h ▸ Submodule.mem_top
    exact hz0 (by simpa using congrArg op (by simpa using this : (unop z) = 0))
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨s, hs0, hms⟩ := DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch hK hm
  obtain ⟨c, hc⟩ := hE (unop z) s fun x hx => hms x (hle (by simpa using hx))
  have hsK : op s ∈ K := by
    rw [hc, op_mul, op_unop]
    exact K.smul_mem (op c) hz
  have hsS : op s ∈ ⨆ S ∈ t, rAnn (M S) :=
    hdec s fun j hj => hms j (Ring.jacobson_le_of_isMaximal m hj)
  intro hbot
  have : op s ∈ (⨆ S ∈ t, rAnn (M S)) ⊓ K := ⟨hsS, hsK⟩
  rw [hbot, Submodule.mem_bot] at this
  exact hs0 (by simpa using congrArg unop this)

end PInjKaschSemilocal

variable {R : Type u} [Ring R]

/-- **T_101116** (matching `T_101116/LOG.yaml`, side codes `2:95 ∧ 2:81 ∧ 0:24 ⟹ 3:103`):
*left principally injective ∧ left Kasch ∧ semilocal ⟹ right finitely cogenerated.* -/
@[dart_ring_theorem]
theorem T_101116 : P_95.left R ∧ P_81.left R ∧ P_24 R → P_103.right R :=
  fun ⟨hp, hK, h24⟩ => PInjKaschSemilocal.P_103_right hp hK h24

/-- **T_101117 = T_101116, mirror** (`3:95 ∧ 3:81 ∧ 0:24 ⟹ 2:103`). -/
theorem T_101116_mirror : P_95.right R ∧ P_81.right R ∧ P_24 R → P_103.left R :=
  fun ⟨hp, hK, h24⟩ => (RingProperty.left_iff_right_op R).2 <|
    T_101116 (R := Rᵐᵒᵖ) ⟨hp, hK, (SymmetricRingProperty.symmetric_iff' R P_24).1 h24⟩

end DartLean
