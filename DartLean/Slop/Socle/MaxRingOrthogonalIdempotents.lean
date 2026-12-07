module

public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import Mathlib.RingTheory.Idempotents

@[expose] public section

universe u v w

namespace DartLean

/-! # Independent left ideals versus simple quotients of injective modules

**Lemma** (`MaxRingIND.exists_injective_set_of_baer`).  Let `E` be an injective (Baer) left
`R`-module, `π : E ↠ S` a surjection, and `(I_a)_{a ∈ ι}` an independent family of left ideals with
`I_a • S ≠ 0` for every `a`.  Then `Set ι ↪ S`, i.e. `|S| ≥ 2^|ι|`.

*Proof.* Pick `y_a ∈ I_a`, `m_a ∈ S` with `y_a • m_a ≠ 0`, and lifts `n_a ∈ E` of `m_a`.  For
`B ⊆ ι` the maps `z ↦ z • n_a` (`a ∈ B`) and `0` (`a ∉ B`) assemble to a map `⨆ I_a ≅ ⊕ I_a → E`,
which Baer extends to `R`, i.e. to `r ↦ r • w'_B`.  Put `w_B = π w'_B`; then
`y_a • w_B = y_a • m_a ≠ 0` iff `a ∈ B`, so `B ↦ w_B` is injective.

No projectivity is needed, because
the restriction of `r ↦ r • n_a` to `I_a` already lifts `z ↦ z • m_a`.  Neither idempotents nor
simplicity of `S` enter the lemma itself.

**Corollary** (`MaxRingIND.exists_injective_set_of_P_148_left`).  If `R` is a simple left max ring,
then `Set ι ↪ R` for every independent family of nonzero left ideals.  Take `E` injective containing
`R`, a maximal submodule `N` of `E` (max ring), `S = E ⧸ N`: simple, faithful (`R` is simple), and
cyclic (so `S ↪ R`).

Consequences:
* `not_P_148_left_of_orthogonalIdempotents`: a simple ring with an orthogonal family of `κ` nonzero
  idempotents and `|R| < 2^κ` is not left max (`_right_` mirror);
* `P_85_left_of_countable_of_P_148_left`: a countable simple left max ring has finite left uniform
  dimension (`_right_` mirror).
-/

namespace MaxRingIND

variable {R : Type u} [Ring R]

/-- **Core lemma:** independent left ideals acting nontrivially on a quotient of an injective
module give an injection `Set ι ↪ S`. -/
theorem exists_injective_set_of_baer {E : Type v} {S : Type w} [AddCommGroup E] [Module R E]
    [AddCommGroup S] [Module R S] (hE : Module.Baer R E) (π : E →ₗ[R] S)
    (hπ : Function.Surjective π) {ι : Type*} (f : ι → Submodule R R) (hind : iSupIndep f)
    (hwit : ∀ i, ∃ y ∈ f i, ∃ m : S, y • m ≠ 0) :
    ∃ F : Set ι → S, Function.Injective F := by
  classical
  choose y hy m hym using hwit
  choose n hn using fun i => hπ (m i)
  let φ : ∀ i, f i →ₗ[R] E := fun i => (LinearMap.toSpanSingleton R E (n i)).comp (f i).subtype
  let L := DFinsupp.lsum ℕ fun i => (f i).subtype
  let E₀ := LinearEquiv.ofInjective L hind.dfinsupp_lsum_injective
  have hrange : LinearMap.range L = ⨆ i, f i := (Submodule.iSup_eq_range_dfinsupp_lsum f).symm
  let E' : (Π₀ i, f i) ≃ₗ[R] ↥(⨆ i, f i) := E₀.trans (LinearEquiv.ofEq _ _ hrange)
  let g : Set ι → (↥(⨆ i, f i) →ₗ[R] E) := fun A =>
    (DFinsupp.lsum ℕ fun i => if i ∈ A then φ i else 0).comp E'.symm.toLinearMap
  have hyI : ∀ i, y i ∈ ⨆ k, f k := fun i => Submodule.mem_iSup_of_mem i (hy i)
  have hE' : ∀ i, E'.symm ⟨y i, hyI i⟩ = DFinsupp.single i ⟨y i, hy i⟩ := by
    intro i
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change y i = L (DFinsupp.single i ⟨y i, hy i⟩)
    simp [L]
  have hg : ∀ A i, π (g A ⟨y i, hyI i⟩) = if i ∈ A then y i • m i else 0 := by
    intro A i
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hE', DFinsupp.lsum_single]
    split_ifs <;> simp [φ, hn]
  choose G hG using fun A => hE (⨆ i, f i) (g A)
  refine ⟨fun A => π (G A 1), fun A B hAB => ?_⟩
  simp only at hAB
  have hGeq : ∀ r : R, π (G A r) = π (G B r) := fun r => by
    rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, map_smul, map_smul, hAB]
  ext i
  have h := hGeq (y i)
  rw [hG A _ (hyI i), hG B _ (hyI i), hg, hg] at h
  constructor <;> intro hmem
  · by_contra hBi
    simp only [hmem, hBi, ↓reduceIte] at h
    exact hym i h
  · by_contra hAi
    simp only [hmem, hAi, ↓reduceIte] at h
    exact hym i h.symm

/-- Over a simple ring every nonzero element acts nontrivially on every nontrivial module. -/
theorem exists_smul_ne_zero_of_isSimpleRing [IsSimpleRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Nontrivial M] {y : R} (hy : y ≠ 0) : ∃ m : M, y • m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  rcases IsSimpleRing.injective_ringHom_or_subsingleton_codomain (Module.toAddMonoidEnd R M) with
    hinj | hsub
  · refine hy (hinj ?_)
    ext m
    change y • m = (0 : R) • m
    rw [hcon m, zero_smul]
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact hm (by simpa using DFunLike.congr_fun (Subsingleton.elim (1 : AddMonoid.End M) 0) m)

/-- An element `y` with `a * y * b = 1` acts nontrivially on every nontrivial module. -/
theorem exists_smul_ne_zero_of_mul_mul_eq_one {M : Type*} [AddCommGroup M] [Module R M]
    [Nontrivial M] {y a b : R} (hab : a * y * b = 1) : ∃ m : M, y • m ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  refine hm ?_
  rw [← one_smul R m, ← hab, mul_smul, mul_smul, hcon, smul_zero]

/-- **General form** of `exists_injective_set_of_baer`.  In a left max
ring, an independent family of left
ideals `(f i)` each containing an element that acts nontrivially on *every* nontrivial module
(i.e. lies in no annihilator of a nonzero module) gives an injection `Set ι ↪ R`. -/
theorem exists_injective_set_of_P_148_left_of_act [Nontrivial R] (h : P_148.left R) {ι : Type*}
    (f : ι → Submodule R R) (hind : iSupIndep f)
    (hact : ∀ i, ∃ y ∈ f i, ∀ (M : Type u) [AddCommGroup M] [Module R M], Nontrivial M →
      ∃ m : M, y • m ≠ 0) :
    ∃ F : Set ι → R, Function.Injective F := by
  have h' : ∀ (M : Type u) [AddCommGroup M] [Module R M], Nontrivial M →
      ∃ N : Submodule R M, IsCoatom N := h
  obtain ⟨E, _, _, j, hj, hEinj⟩ := exists_injective_embedding (R := R) R
  have : Nontrivial E := hj.nontrivial
  obtain ⟨N, hN⟩ := h' E inferInstance
  have : IsSimpleModule R (E ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have : Nontrivial (E ⧸ N) := IsSimpleModule.nontrivial R _
  have hwit : ∀ i, ∃ y ∈ f i, ∃ m : E ⧸ N, y • m ≠ 0 := by
    intro i
    obtain ⟨y, hy, hact'⟩ := hact i
    exact ⟨y, hy, hact' (E ⧸ N) inferInstance⟩
  obtain ⟨F, hF⟩ := exists_injective_set_of_baer (Module.Baer.of_injective hEinj) N.mkQ
    N.mkQ_surjective f hind hwit
  -- `E ⧸ N` is cyclic, hence embeds in `R`
  obtain ⟨s, hs⟩ := exists_ne (0 : E ⧸ N)
  have htop : Submodule.span R {s} = ⊤ :=
    (eq_bot_or_eq_top (Submodule.span R {s})).resolve_left (by simpa using hs)
  have hsurj : Function.Surjective fun r : R => r • s := fun z => by
    have : z ∈ Submodule.span R {s} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨r, hr⟩
  exact ⟨Function.surjInv hsurj ∘ F, (Function.injective_surjInv hsurj).comp hF⟩

/-- In a simple left max ring every independent family of nonzero
left ideals `(f i)_{i ∈ ι}` gives an injection `Set ι ↪ R`. -/
theorem exists_injective_set_of_P_148_left [IsSimpleRing R] (h : P_148.left R) {ι : Type*}
    (f : ι → Submodule R R) (hne : ∀ i, f i ≠ ⊥) (hind : iSupIndep f) :
    ∃ F : Set ι → R, Function.Injective F := by
  refine exists_injective_set_of_P_148_left_of_act h f hind fun i => ?_
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hne i)
  exact ⟨y, hy, fun M _ _ _ => exists_smul_ne_zero_of_isSimpleRing hy0⟩

/-- The left ideals `R e_i` of a family of orthogonal idempotents are independent. -/
theorem iSupIndep_span_of_orthogonalIdempotents {ι : Type*} {e : ι → R}
    (he : OrthogonalIdempotents e) :
    iSupIndep fun i => (Submodule.span R {e i} : Submodule R R) := by
  intro i
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx1, hx2⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx1
  have hle : (⨆ j, ⨆ (_ : j ≠ i), (Submodule.span R {e j} : Submodule R R)) ≤
      LinearMap.ker (LinearMap.toSpanSingleton R R (e i)) := by
    refine iSup₂_le fun j hj => (Submodule.span_le).mpr ?_
    rintro _ rfl
    simp [he.ortho hj]
  have h0 : (r • e i) * e i = 0 := by simpa using hle hx2
  have h1 : (r • e i) * e i = r • e i := by
    rw [smul_eq_mul, mul_assoc, (he.idem i).eq]
  rw [Submodule.mem_bot, ← h1, h0]

/-- **A simple ring with `κ` orthogonal nonzero idempotents and `|R| < 2^κ` is not a left max
ring.** -/
theorem not_P_148_left_of_orthogonalIdempotents [IsSimpleRing R] {ι : Type u} {e : ι → R}
    (he : OrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.left R := by
  intro h
  obtain ⟨F, hF⟩ := exists_injective_set_of_P_148_left h _
    (fun i => by simpa using hne i) (iSupIndep_span_of_orthogonalIdempotents he)
  have := Cardinal.mk_le_of_injective hF
  rw [Cardinal.mk_set] at this
  exact absurd hlt (not_lt.mpr this)

/-- Orthogonal idempotents stay orthogonal idempotents in `Rᵐᵒᵖ`. -/
theorem orthogonalIdempotents_op {ι : Type*} {e : ι → R} (he : OrthogonalIdempotents e) :
    OrthogonalIdempotents fun i => MulOpposite.op (e i) where
  idem i := by
    change MulOpposite.op (e i) * MulOpposite.op (e i) = MulOpposite.op (e i)
    rw [← MulOpposite.op_mul, (he.idem i).eq]
  ortho i j hij := by
    simp only
    rw [← MulOpposite.op_mul, he.ortho hij.symm, MulOpposite.op_zero]

/-- Right-handed mirror of `not_P_148_left_of_orthogonalIdempotents`. -/
theorem not_P_148_right_of_orthogonalIdempotents [IsSimpleRing R] {ι : Type u} {e : ι → R}
    (he : OrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.right R :=
  not_P_148_left_of_orthogonalIdempotents (R := Rᵐᵒᵖ) (orthogonalIdempotents_op he)
    (fun i => by simpa using hne i) (by rwa [Cardinal.mk_congr MulOpposite.opEquiv.symm])

/-- **Idempotent form without simplicity.**  If `(e i)` are orthogonal idempotents
each generating the unit two-sided ideal in the strong sense `a * e i * b = 1`, and
`|R| < 2^|ι|`, then `R` is not a left max ring. -/
theorem not_P_148_left_of_orthogonalIdempotents_of_full [Nontrivial R] {ι : Type u} {e : ι → R}
    (he : OrthogonalIdempotents e) (hfull : ∀ i, ∃ a b : R, a * e i * b = 1)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.left R := by
  intro h
  obtain ⟨F, hF⟩ := exists_injective_set_of_P_148_left_of_act h _
    (iSupIndep_span_of_orthogonalIdempotents he) fun i => by
      obtain ⟨a, b, hab⟩ := hfull i
      exact ⟨e i, Submodule.mem_span_singleton_self _, fun M _ _ _ =>
        exists_smul_ne_zero_of_mul_mul_eq_one hab⟩
  have := Cardinal.mk_le_of_injective hF
  rw [Cardinal.mk_set] at this
  exact absurd hlt (not_lt.mpr this)

/-- Right-handed mirror of `not_P_148_left_of_orthogonalIdempotents_of_full`. -/
theorem not_P_148_right_of_orthogonalIdempotents_of_full [Nontrivial R] {ι : Type u} {e : ι → R}
    (he : OrthogonalIdempotents e) (hfull : ∀ i, ∃ a b : R, a * e i * b = 1)
    (hlt : Cardinal.mk R < 2 ^ Cardinal.mk ι) : ¬ P_148.right R :=
  not_P_148_left_of_orthogonalIdempotents_of_full (R := Rᵐᵒᵖ) (orthogonalIdempotents_op he)
    (fun i => by
      obtain ⟨a, b, hab⟩ := hfull i
      exact ⟨MulOpposite.op b, MulOpposite.op a, by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hab, MulOpposite.op_one]⟩)
    (by rwa [Cardinal.mk_congr MulOpposite.opEquiv.symm])

/-- **A countable simple left max ring has finite left uniform dimension.** -/
theorem P_85_left_of_countable_of_P_148_left [Countable R] [IsSimpleRing R] (h : P_148.left R) :
    P_85.left R := by
  rintro ⟨f, hne, hind⟩
  obtain ⟨F, hF⟩ := exists_injective_set_of_P_148_left h f hne hind
  have hcs : Countable (Set ℕ) := hF.countable
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcs
  have h2 : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact absurd h1 (not_le.mpr h2)

/-- Right-handed mirror of `P_85_left_of_countable_of_P_148_left`. -/
theorem P_85_right_of_countable_of_P_148_right [Countable R] [IsSimpleRing R]
    (h : P_148.right R) : P_85.right R := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact P_85_left_of_countable_of_P_148_left (R := Rᵐᵒᵖ) h

end MaxRingIND

/-- **Rule lead** (DaRT side code `2`): *simple ∧ countable ∧ left max ⟹ left finite uniform
dimension*. -/
theorem P_85_left_of_P_3_of_P_149_of_P_148_left {R : Type u} [Ring R] :
    P_3 R ∧ P_149 R ∧ P_148.left R → P_85.left R := by
  rintro ⟨hs, hc, hm⟩
  have : IsSimpleRing R := hs
  have : Countable R := hc
  exact MaxRingIND.P_85_left_of_countable_of_P_148_left hm

/-- **Rule lead** (DaRT side code `3`): *simple ∧ countable ∧ right max ⟹ right finite uniform
dimension*. -/
theorem P_85_right_of_P_3_of_P_149_of_P_148_right {R : Type u} [Ring R] :
    P_3 R ∧ P_149 R ∧ P_148.right R → P_85.right R := by
  rintro ⟨hs, hc, hm⟩
  have : IsSimpleRing R := hs
  have : Countable R := hc
  exact MaxRingIND.P_85_right_of_countable_of_P_148_right hm

end DartLean
