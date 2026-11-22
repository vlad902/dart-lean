module

public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingTheorems.T_297
public import DartLean.Slop.RingTheorems.T_284
public import DartLean.Slop.RingTheorems.T_286

@[expose] public section

universe u

namespace DartLean

/-! # `T_100440` — a Prüfer Mori domain is a Dedekind domain

**Citation** (`T_100440/CITE.yaml`): S. Gabelli and M. Roitman, *On finitely stable domains, I*,
J. Commut. Algebra **11** (2019), no. 1, 49–67 (arXiv:1403.1394), proof of Theorem 4.8:
*"R′ is Prüfer and Mori, so it is Dedekind."*  (It also follows from M. Fontana and
M. Zafrullah, *A "v-operation free" approach to Prüfer v-multiplication domains*, Int. J. Math.
Math. Sci. 2009, Theorem 8 — Krull ⟺ Mori v-domain — together with R. Gilmer, *Multiplicative
Ideal Theory*, Theorem 43.16 — a Prüfer Krull domain is Dedekind.)

**Statement vs entry: strengthened to an iff.**  `T_100440` reads *Dedekind ⟺ Prüfer ∧ Mori*; the
converse is DaRT's `LOG_000297` (Dedekind ⟹ Prüfer) with `T_284` ∘ `T_286`
(Dedekind ⟹ Krull ⟹ Mori).  The divisoriality step of the core `T_100440_of_prufer_mori` only needs the nonzero ideal to be *projective*, not f.g.

**Proof.**  A nonzero projective ideal `I` of a domain is divisorial
(`PruferMori.isDivisorialIdeal_of_projective`): with `c ∈ I` nonzero and a dual basis
`∑ ψₖ(iₖ) = 1`, the elements `aₖ = ψₖ(c)` satisfy `c ∣ aₖ i` for all `i ∈ I`, so for `x` in the
divisorial closure `x aₖ = c rₖ`, and `c x = x ∑ aₖ iₖ = c ∑ rₖ iₖ` gives `x ∈ I`.  Hence in a
Prüfer domain all nonzero f.g. ideals are divisorial, and the Mori ACC makes every ideal f.g.
(a maximal f.g. nonzero subideal of `J` must be `J`): the domain is Noetherian.  Its localizations
at maximal ideals are Noetherian valuation rings, i.e. PIDs, so it has dimension `≤ 1` and is
integrally closed: Dedekind. -/

namespace PruferMori

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **A nonzero projective ideal of a domain is divisorial** (Gilmer, *Multiplicative Ideal
Theory*, Proposition 34.12, "nonzero finitely generated ideals of a Prüfer domain are invertible,
and are therefore v-ideals"), in the `IsDivisorialIdeal` spelling of `P_122`. -/
theorem isDivisorialIdeal_of_projective (I : Ideal R) [Module.Projective R I] (hI : I ≠ ⊥) :
    IsDivisorialIdeal I := by
  classical
  obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨n, ψ, i, hsum⟩ := Ideal.trace_eq_one_of_projective I ⟨c, hcI⟩ hc0
  intro x hx
  have hdvd : ∀ k, c ∣ x * ψ k ⟨c, hcI⟩ := fun k => hx _ c hc0 fun j hj => by
    refine ⟨ψ k ⟨j, hj⟩, ?_⟩
    have := Ideal.mul_apply_comm I (ψ k) ⟨c, hcI⟩ ⟨j, hj⟩
    simp only at this
    rw [this, mul_comm]
  choose r hr using hdvd
  have key : c * x = c * ∑ k, r k * (i k : R) := by
    calc c * x = x * ∑ k, ψ k (i k) * c := by rw [← Finset.sum_mul, hsum]; ring
      _ = ∑ k, x * ψ k ⟨c, hcI⟩ * (i k : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Ideal.mul_apply_comm I (ψ k) (i k) ⟨c, hcI⟩]
      _ = c * ∑ k, r k * (i k : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hr k, mul_assoc]
  rw [mul_left_cancel₀ hc0 key]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (i k).property

/-- **A Prüfer Mori domain is Noetherian**: every nonzero f.g. ideal is divisorial, so the ACC on
nonzero divisorial ideals yields a maximal f.g. nonzero subideal of any nonzero ideal `J`, which
must be `J` itself. -/
theorem isNoetherianRing_of_prufer_of_mori
    (hpr : ∀ I : Ideal R, I.FG → Module.Projective R I)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) : IsNoetherianRing R := by
  refine ⟨fun J => ?_⟩
  rcases eq_or_ne J ⊥ with rfl | hJ
  · exact Submodule.fg_bot
  have hdiv : ∀ I : Ideal R, I.FG → I ≠ ⊥ → IsDivisorialIdeal I := fun I hfg hne =>
    have := hpr I hfg
    isDivisorialIdeal_of_projective I hne
  set S : Set {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := {I | I.val.FG ∧ I.val ≤ J} with hS
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hspan : (Ideal.span {a} : Ideal R) ≠ ⊥ := by simpa using ha0
  have hSne : S.Nonempty :=
    ⟨⟨Ideal.span {a}, hspan, hdiv _ (Submodule.fg_span_singleton a) hspan⟩,
      Submodule.fg_span_singleton a, (Ideal.span_singleton_le_iff_mem J).mpr haJ⟩
  obtain ⟨M, ⟨hMfg, hMJ⟩, hMmax⟩ := WellFounded.has_min hwf S hSne
  suffices J ≤ M.val from le_antisymm hMJ this ▸ hMfg
  intro y hy
  set N : Ideal R := M.val ⊔ Ideal.span {y}
  have hNfg : N.FG := Submodule.FG.sup hMfg (Submodule.fg_span_singleton y)
  have hNne : N ≠ ⊥ := fun h => M.property.1 (eq_bot_iff.mpr (le_of_le_of_eq le_sup_left h))
  have hNJ : N ≤ J := sup_le hMJ ((Ideal.span_singleton_le_iff_mem J).mpr hy)
  have hle : M.val ≤ N := le_sup_left
  have hnlt := hMmax ⟨N, hNne, hdiv N hNfg hNne⟩ ⟨hNfg, hNJ⟩
  have hEq : N = M.val := by
    by_contra hne
    exact hnlt (lt_of_le_of_ne (show M ≤ ⟨N, hNne, hdiv N hNfg hNne⟩ from hle)
      fun h => hne (congrArg Subtype.val h).symm)
  exact hEq ▸ (le_sup_right : Ideal.span {y} ≤ N) (Ideal.mem_span_singleton_self y)

/-- **A Noetherian Prüfer domain is Dedekind**: its localizations at maximal ideals are
Noetherian valuation rings, hence PIDs, so it is integrally closed of dimension `≤ 1`. -/
theorem isDedekindDomain_of_prufer_of_isNoetherianRing [IsNoetherianRing R]
    (hpr : ∀ I : Ideal R, I.FG → Module.Projective R I) : IsDedekindDomain R := by
  have hloc : ∀ (P : Ideal R) [P.IsPrime], IsPrincipalIdealRing (Localization.AtPrime P) ∧
      IsDomain (Localization.AtPrime P) := fun P _ => by
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
    have : ValuationRing (Localization.AtPrime P) := valuationRing_localization_atPrime hpr P
    have : IsNoetherianRing (Localization.AtPrime P) :=
      IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    exact ⟨((IsBezout.tfae (R := Localization.AtPrime P)).out 1 2).mp this, inferInstance⟩
  have hkd : Ring.KrullDimLE 1 R :=
    Ring.krullDimLE_of_isLocalization_maximal (fun P _ => Localization.AtPrime P) fun P hPm => by
      obtain ⟨_, _⟩ := @hloc P hPm.isPrime
      infer_instance
  have hdim : Ring.DimensionLEOne R := ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩
  have hic : IsIntegrallyClosed R :=
    IsIntegrallyClosed.of_localization_maximal fun p _ hpm => by
      have := hpm.isPrime
      obtain ⟨_, _⟩ := hloc p
      infer_instance
  exact (isDedekindDomain_iff R (FractionRing R)).mpr
    ⟨inferInstance, inferInstance, hdim,
      fun {_} hx => (isIntegrallyClosed_iff (FractionRing R)).mp hic hx⟩

end PruferMori

variable {R : Type u} [Ring R]

/-- **Core of T_100440**: Prüfer domain ∧ Mori domain ⟹ Dedekind domain. -/
theorem T_100440_of_prufer_mori : P_112 R ∧ P_122 R → P_111 R := by
  rintro ⟨h112, h122⟩
  dsimp only [P_112, P_122, P_111, SymmetricRingProperty.coe_apply] at h112 h122 ⊢
  obtain ⟨hcomm, hdom, hpr⟩ := h112
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, _, hwf⟩ := h122
  refine ⟨hcomm, ?_⟩
  have := PruferMori.isNoetherianRing_of_prufer_of_mori hpr hwf
  exact PruferMori.isDedekindDomain_of_prufer_of_isNoetherianRing hpr

/-- **T_100440 (strengthened to an iff)**: a domain is Dedekind iff it is Prüfer and Mori. -/
@[dart_ring_theorem]
theorem T_100440 : P_111 R ↔ P_112 R ∧ P_122 R :=
  ⟨fun h => ⟨T_297 h, T_286 (T_284 h)⟩, T_100440_of_prufer_mori⟩

end DartLean
