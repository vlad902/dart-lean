module

public import DartLean.Slop.RingTheorems.T_100611
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.Radicals.JacobsonQuotient
public import DartLean.RingProperties.P_24.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100805` — semilocal ∧ left simple-injective ⟹ finitely generated left socle

**Strengthening.**  *Semilocal* (`P_24`) suffices where *semiperfect* (`P_25`) might be expected, and
no idempotent lifting is needed.

**Proof.**  Let `S = Soc(_R R)`, a two-sided ideal, and suppose it is not finitely generated.  Then
`S = ⨁_{i ∈ I} Lᵢ` with `Lᵢ` minimal left ideals and `I` infinite; fix `L₀, L₁, …` among them.
The projection `pₙ : S → Lₙ` is left `R`-linear with simple image, so left simple-injectivity
makes it right multiplication by some `cₙ ∈ R` on `S`.  Right multiplication is a ring map
`ρ : R → End(_R S)ᵐᵒᵖ` with kernel `r(S)`, and `ρ(cₙ) = pₙ` are nonzero orthogonal idempotents.
So `R ⧸ r(S)` carries an infinite family of nonzero orthogonal idempotents.  But `R ⧸ r(S)` is
semilocal (a quotient of a semilocal ring), hence orthogonally finite: contradiction.

The argument is (projections extended to `cᵢ`, orthogonal idempotents modulo `r(S)`)
with a last step that, instead of lifting the `cᵢ` to `R` through the exchange property of
a semiperfect ring, uses that semilocality passes to `R ⧸ r(S)`.  No source states the rule; it
is uncited.  Semilocality cannot be relaxed
to orthogonal finiteness (which does not pass to quotients): the commutative ring
`A ⋉ ⨁ᵢ Eᵢ` is orthogonally finite and simple-injective with infinitely generated socle.
-/

namespace SemilocalSISocle

open MulOpposite IdealHomExtension KaschSISocle

variable {R : Type u} [Ring R]

/-- **Core of T_100805.**  A semilocal left simple-injective ring has a finitely generated left
socle. -/
theorem fg_socle (h24 : P_24.toPred R) (h107 : P_107.left R) : (Ring.socle R).FG := by
  classical
  by_contra hfg
  obtain ⟨s, hind, hsup, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R ↥(Ring.socle R)
  -- the family of simple summands is infinite
  have hinf : s.Infinite := by
    intro hfin
    apply hfg
    have : Module.Finite R ↥(Ring.socle R) := by
      refine Module.finite_def.mpr ?_
      rw [← hsup, sSup_eq_iSup']
      have : Finite s := hfin
      exact Submodule.fg_iSup _ fun p => fg_of_isSimpleModule _ (hsimple p p.property)
    exact Module.Finite.iff_fg.mp this
  set ε : ℕ ↪ s := hinf.natEmbedding with hε
  set W : ℕ → Submodule R ↥(Ring.socle R) := fun n => ((ε n : s) : Submodule R _) with hW
  have hWs : ∀ n, W n ∈ s := fun n => (ε n).property
  have hWinj : ∀ {i j}, W i = W j → i = j := fun h => ε.injective (Subtype.ext h)
  set C : ℕ → Submodule R ↥(Ring.socle R) := fun n => sSup (s \ {W n}) with hC
  have hWC : ∀ n, IsCompl (W n) (C n) := fun n => by
    refine ⟨hind (hWs n), ?_⟩
    rw [codisjoint_iff, ← sSup_insert, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (hWs n), hsup]
  set P : ℕ → Module.End R ↥(Ring.socle R) := fun n => (W n).projection (C n) (hWC n) with hP
  have hWC' : ∀ {i j}, i ≠ j → W i ≤ C j := fun hij =>
    le_sSup ⟨hWs _, fun h => hij (hWinj h)⟩
  have hPne : ∀ n, P n ≠ 0 := by
    intro n h0
    have : IsSimpleModule R (W n) := hsimple _ (hWs n)
    have hnt : Nontrivial (W n) := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ := exists_ne (0 : W n)
    have := LinearMap.congr_fun h0 (y : ↥(Ring.socle R))
    rw [hP, Submodule.projection_apply_of_mem_left _ y.property] at this
    exact hy (Subtype.ext this)
  -- each projection is right multiplication by some `c n`
  have hc : ∀ n, ∃ c : R, P n = rmul c := by
    intro n
    set f : Ring.socle R →ₗ[R] R := (Ring.socle R).subtype ∘ₗ P n with hf
    set W' : Ideal R := (W n).map (Ring.socle R).subtype with hW'
    have hW's : IsSimpleModule R W' :=
      haveI : IsSimpleModule R (W n) := hsimple _ (hWs n)
      IsSimpleModule.congr
        (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) (W n)).symm
    have hle : LinearMap.range f ≤ W' := by
      rintro _ ⟨x, rfl⟩
      exact ⟨P n x, Submodule.projection_apply_mem _ _, rfl⟩
    have hrange : LinearMap.range f = W' := by
      rcases (isSimpleModule_iff_isAtom.mp hW's).le_iff.mp hle with h0 | h1
      · exfalso
        apply hPne n
        ext x
        have : f x = 0 := LinearMap.range_eq_bot.mp h0 ▸ rfl
        simpa [hf] using this
      · exact h1
    obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul f).mp
      (h107 _ f (by rw [hrange]; exact hW's))
    refine ⟨c, LinearMap.ext fun x => Subtype.ext ?_⟩
    simpa [hf] using hc x x.property
  choose c hcP using hc
  have hρ : ∀ n, ρ (c n) = op (P n) := fun n => by
    change op (rmul (c n)) = _
    rw [hcP n]
  have hPP : ∀ i j, P j * P i = if i = j then P i else 0 := by
    intro i j
    split_ifs with h
    · subst h
      exact (Submodule.isIdempotentElem_projection (hWC i)).eq
    · refine LinearMap.ext fun x => ?_
      rw [mul_apply_eq_comp, LinearMap.zero_apply]
      exact (Submodule.projection_apply_eq_zero_iff (hWC j)).mpr
        (hWC' h (Submodule.projection_apply_mem (hWC i) x))
  -- pass to `R ⧸ ker ρ`, which embeds in `End(_R S)ᵐᵒᵖ`
  set K := RingHom.ker (ρ (R := R)) with hK
  set ι := RingHom.kerLift (ρ (R := R)) with hι
  have hιinj : Function.Injective ι := RingHom.kerLift_injective _
  set e : ℕ → R ⧸ K := fun n => Ideal.Quotient.mk K (c n) with he
  have hιe : ∀ n, ι (e n) = op (P n) := fun n => by
    rw [he, hι, RingHom.kerLift_mk, hρ]
  have hιee : ∀ i j, ι (e i * e j) = op (if i = j then P i else 0) := fun i j => by
    rw [map_mul, hιe, hιe, ← op_mul, hPP]
  have horth : OrthogonalIdempotents e := by
    refine ⟨fun i => hιinj ?_, fun i j hij => hιinj ?_⟩
    · rw [hιee, hιe]
      simp
    · rw [hιee, map_zero]
      simp [hij]
  have hne : ∀ n, e n ≠ 0 := fun n h0 => hPne n (op_injective (by rw [← hιe, h0, map_zero,
    op_zero]))
  -- `R ⧸ ker ρ` is semilocal, hence orthogonally finite
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have : RingHomSurjective (Ideal.Quotient.mk K) := ⟨Ideal.Quotient.mk_surjective⟩
  have := JacobsonQuotient.isSemisimpleRing_quotient_jacobson (Ideal.Quotient.mk K)
  exact orthogonallyFinite_of_isArtinianRing_quotient (R := R ⧸ K) inferInstance
    ⟨e, horth, hne⟩

end SemilocalSISocle

variable {R : Type u} [Ring R]

/-- **T_100805** (matching `T_100805/LOG.yaml`, side codes `0:24 ∧ 2:107 ⟹ 2:99`):
*semilocal ∧ left simple-injective ⟹ finitely generated left socle.*  The rule with
semiperfect (`0:25`) in place of semilocal is weaker. -/
@[dart_ring_theorem]
theorem T_100805 : P_24 R ∧ P_107.left R → P_99.left R := fun ⟨h24, h107⟩ =>
  SemilocalSISocle.fg_socle h24 h107

/-- **T_100805, mirror** (side codes `0:24 ∧ 3:107 ⟹ 3:99`):
*semilocal ∧ right simple-injective ⟹ finitely generated right socle.* -/
theorem T_100805_right : P_24 R ∧ P_107.right R → P_99.right R := fun ⟨h24, h107⟩ =>
  SemilocalSISocle.fg_socle (R := Rᵐᵒᵖ) (P_24.symmetric h24) h107

end DartLean
