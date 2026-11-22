module

public import DartLean.Slop.QuasiFrobenius.CogeneratorSemilocal
public import DartLean.Slop.CSContinuous.CSKaschSocle
public import DartLean.Slop.QuasiFrobenius.PFRing

@[expose] public section

universe u

namespace DartLean

/-! # A cogenerator ring with finitely many simple modules is PF

Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 1.56 `(6) ⟹ (1)` and Corollary 7.33, stated
left-handedly:

* `injective_of_p102_of_finite`: if `_R R` is a cogenerator and there are only finitely many
  isomorphism classes of simple left `R`-modules, then `R` is left self-injective;
* `finite_simpleClass_of_p81_of_p103`: a left Kasch, left finitely cogenerated ring has finitely
  many simple classes (each class is realized in the finitely generated socle);
* `p78_left_of_p102_of_p103` (cogenerator + finitely cogenerated ⟹ PF) and
  `p78_left_iff_p102_and_p110` (PF ⟺ cogenerator + CS, N–Y Cor 7.33).

**Proof.**  N–Y go through projective covers and Theorem B.21 (semiperfectness).  Here the proof of
Faith–Walker in `CogeneratorSemilocal.lean` is reused with semilocality replaced by finiteness of
the simple classes.  Semilocality enters that proof only twice: cores `{x | x R ⊆ n}` of maximal
left ideals are prime, which holds in *every* ring (`exists_mul_mul_not_mem_core`: the core is the
annihilator of the simple module `R ⧸ n`), and there are only finitely many cores, which follows
from finitely many simple classes because isomorphic simple modules have the same annihilator
(`forall_mul_mem_iff_of_equiv`). -/

namespace CogenFinite

open CogenSemilocal

variable {R : Type u} [Ring R]

/-- **The core of a maximal left ideal is prime, in any ring**: if `x, y` lie outside
`{z | z R ⊆ n}`, so does some `x s y`. -/
theorem exists_mul_mul_not_mem_core {n : Ideal R} (hn : n.IsMaximal) {x y : R}
    (hx : ¬ ∀ r, x * r ∈ n) (hy : ¬ ∀ r, y * r ∈ n) : ∃ s, ¬ ∀ r, x * s * y * r ∈ n := by
  by_contra hcon
  push Not at hcon hy
  obtain ⟨r₀, hr₀⟩ := hy
  apply hx
  intro r
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_add_mul hn hr₀ r
  rw [mul_add]
  refine n.add_mem (n.mul_mem_left x hq) ?_
  have := hcon p r₀
  simpa [mul_assoc] using this

/-- The core of `m` is the annihilator of `R ⧸ m`. -/
theorem forall_mul_mem_iff {m : Ideal R} {x : R} :
    (∀ r, x * r ∈ m) ↔ ∀ v : R ⧸ m, x • v = 0 := by
  constructor
  · intro h v
    induction v using Submodule.Quotient.induction_on with | _ r => ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact h r
  · intro h r
    have := h (Submodule.Quotient.mk r)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

/-- Isomorphic simple quotients have the same core. -/
theorem forall_mul_mem_iff_of_equiv {m m' : Ideal R} (e : (R ⧸ m) ≃ₗ[R] (R ⧸ m')) (x : R) :
    (∀ r, x * r ∈ m) ↔ (∀ r, x * r ∈ m') := by
  rw [forall_mul_mem_iff, forall_mul_mem_iff]
  constructor
  · intro h v
    rw [← e.apply_symm_apply v, ← map_smul, h, map_zero]
  · intro h v
    rw [← e.symm_apply_apply v, ← map_smul, h, map_zero]

variable {m : Ideal R} {I : Submodule R R} {f u : R}

/-- `CogenSemilocal.core_eq` without semilocality: **two hulls whose idempotents survive the same
core have the same core.** -/
theorem core_eq {m m' n : Ideal R} (hm : m.IsMaximal) (hm' : m'.IsMaximal)
    (hn : n.IsMaximal) {I' : Submodule R R} {f' u' : R} (hD : HullData m I f u)
    (hD' : HullData m' I' f' u') (hf : ¬ ∀ r, f * r ∈ n) (hf' : ¬ ∀ r, f' * r ∈ n) (x : R) :
    (∀ r, x * r ∈ m) ↔ (∀ r, x * r ∈ m') := by
  obtain ⟨s₁, hs₁⟩ := exists_mul_mul_not_mem_core hn hf hf'
  set a := f * s₁ * f' with ha
  obtain ⟨s₂, hs₂⟩ := exists_mul_mul_not_mem_core hn hs₁ hf
  set c := a * s₂ * f with hc
  have hcJ : c ∉ Ring.jacobson R := by
    intro hcJ
    apply hs₂
    intro r
    exact Ring.jacobson_le_of_isMaximal n (Ideal.mul_mem_right r _ hcJ)
  have hfc : f * c = c := by
    simp only [hc, ha, ← mul_assoc, hD.idem]
  have huc : u * c ≠ 0 := fun h0 => hcJ (hD.mem_jacobson hfc h0)
  have hua : u * a ≠ 0 := by
    intro h0; apply huc; rw [hc, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have huaI : u * a ∈ I' := by
    have : u * a = (u * f * s₁) * f' := by rw [ha]; noncomm_ring
    rw [this]; exact I'.smul_mem _ hD'.f_mem
  obtain ⟨t, w, ht, htw⟩ := hD'.ess _ huaI hua
  have hwu : w * u' ≠ 0 := htw ▸ ht
  have htu : t * u ≠ 0 := by
    intro h0; apply ht; rw [← mul_assoc, h0, zero_mul]
  constructor
  · intro hx r
    refine (hD'.ann (x * r)).1 ?_
    obtain ⟨p, hp⟩ := hD'.exists_eq_mul hm' hwu r
    rw [mul_assoc, hp, ← htw]
    have h0 : x * (p * t) * u = 0 := (hD.ann _).2 (hx _)
    calc x * (p * (t * (u * a))) = x * (p * t) * u * a := by noncomm_ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hx r
    refine (hD.ann (x * r)).1 ?_
    obtain ⟨p, hp⟩ := hD.exists_eq_mul hm htu r
    rw [mul_assoc, hp]
    by_contra hv
    have hv' : x * p * t * u ≠ 0 := by simpa [mul_assoc] using hv
    have hva : x * p * t * u * a = 0 := by
      have h0 : x * (p * w) * u' = 0 := (hD'.ann _).2 (hx _)
      calc x * p * t * u * a = x * p * (t * (u * a)) := by noncomm_ring
        _ = x * (p * w) * u' := by rw [htw]; noncomm_ring
        _ = 0 := h0
    obtain ⟨q, hq⟩ := hD.exists_eq_mul hm hv' 1
    apply hua
    rw [one_mul] at hq
    rw [hq, mul_assoc, hva, mul_zero]

/-- **N–Y Theorem 1.56 `(6) ⟹ (1)` (left-handed, self-injectivity part)**: a left cogenerator
ring with only finitely many isomorphism classes of simple left modules is left self-injective.
Same proof as `CogenSemilocal.injective_of_p102_of_p24`, with the finiteness of cores coming from
the finiteness of `SimpleClass R`. -/
theorem injective_of_p102_of_finite (hcog : P_102.{u}.left R) [Finite (SimpleClass R)] :
    Module.Injective R R := by
  classical
  choose I f u hD using fun (m : Ideal R) (hm : m.IsMaximal) => exists_hullData hcog hm
  have hex : ∀ (m : Ideal R) (hm : m.IsMaximal), ∃ n : Ideal R, n.IsMaximal ∧
      ¬ ∀ r, f m hm * r ∈ n := by
    intro m hm
    by_contra hall
    push Not at hall
    have hfJ : f m hm ∈ Ring.jacobson R := by
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro n hn
      simpa using hall n hn 1
    obtain ⟨v, hv⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.1 hfJ (-1)
    have hf0 : f m hm = 0 := by
      have e : (1 + -1 * f m hm) * f m hm = 0 := by
        rw [add_mul, one_mul, neg_one_mul, neg_mul, (hD m hm).idem, add_neg_cancel]
      rw [← hv] at e
      simpa using congrArg (fun t => (↑v⁻¹ : R) * t) e
    have hu : u m hm = 0 := by rw [← (hD m hm).mul_f _ (hD m hm).u_mem, hf0, mul_zero]
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (((hD m hm).ann 1).1 (by rw [hu, mul_zero])))
  choose n hn hfn using hex
  set C : Set (Set R) := {P | ∃ m : Ideal R, m.IsMaximal ∧ P = {x : R | ∀ r, x * r ∈ m}} with hC
  have : Finite C := by
    refine Finite.of_surjective (fun c : SimpleClass R =>
      (⟨{x : R | ∀ r, x * r ∈ c.rep}, c.rep, c.rep_isMaximal, rfl⟩ : C)) ?_
    rintro ⟨P, m, hm, rfl⟩
    refine ⟨SimpleClass.mk m hm, Subtype.ext ?_⟩
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk.mp (SimpleClass.mk_rep (SimpleClass.mk m hm))
    ext x
    exact forall_mul_mem_iff_of_equiv e x
  choose M hM hMP using fun P : C => P.property
  let Φ : C → C := fun P => ⟨{x : R | ∀ r, x * r ∈ n (M P) (hM P)}, n (M P) (hM P), hn _ _, rfl⟩
  have hΦ : Function.Injective Φ := by
    intro P Q hPQ
    have hset := congrArg Subtype.val hPQ
    have hfQ : ¬ ∀ r, f (M Q) (hM Q) * r ∈ n (M P) (hM P) := by
      intro hcon
      apply hfn (M Q) (hM Q)
      have hmem : f (M Q) (hM Q) ∈ {x : R | ∀ r, x * r ∈ n (M P) (hM P)} := hcon
      simp only [Φ] at hset
      rw [hset] at hmem
      exact hmem
    apply Subtype.ext
    rw [hMP P, hMP Q]
    ext x
    exact core_eq (hM P) (hM Q) (hn _ _) (hD _ _) (hD _ _) (hfn _ _) hfQ x
  have hΦs := Finite.surjective_of_injective hΦ
  have hall : ∀ n₀ : Ideal R, n₀.IsMaximal → ∃ (m : Ideal R) (hm : m.IsMaximal),
      ¬ ∀ r, f m hm * r ∈ n₀ := by
    intro n₀ hn₀
    obtain ⟨P, hP⟩ := hΦs ⟨_, n₀, hn₀, rfl⟩
    have hset := congrArg Subtype.val hP
    refine ⟨M P, hM P, fun hcon => hfn (M P) (hM P) ?_⟩
    have hmem : f (M P) (hM P) ∈ {x : R | ∀ r, x * r ∈ n₀} := hcon
    simp only [Φ] at hset
    rw [← hset] at hmem
    exact hmem
  set S : Set R := {z | ∃ (m : Ideal R) (hm : m.IsMaximal) (r : R), z = f m hm * r} with hS
  have h1 : (1 : R) ∈ Ideal.span S := by
    by_contra h1
    obtain ⟨n₀, hn₀, hle⟩ := Ideal.exists_le_maximal (Ideal.span S)
      (by rwa [Ne, Ideal.eq_top_iff_one])
    obtain ⟨m, hm, hnot⟩ := hall n₀ hn₀
    exact hnot fun r => hle (Ideal.subset_span ⟨m, hm, r, rfl⟩)
  obtain ⟨k, c, g, hsum⟩ := Submodule.mem_span_set'.1 h1
  choose mm hmm rr hrr using fun i => (g i).property
  have hmemI : ∀ i (x : R), x * (c i * f (mm i) (hmm i)) ∈ I (mm i) (hmm i) := fun i x => by
    rw [← mul_assoc]; exact Submodule.smul_mem _ _ (hD _ _).f_mem
  let σ : R →ₗ[R] (∀ i, I (mm i) (hmm i)) := LinearMap.pi fun i =>
    (LinearMap.toSpanSingleton R R (c i * f (mm i) (hmm i))).codRestrict _ (hmemI i)
  let θ : (∀ i, I (mm i) (hmm i)) →ₗ[R] R :=
    ∑ i, LinearMap.toSpanSingleton R R (rr i) ∘ₗ (I (mm i) (hmm i)).subtype ∘ₗ LinearMap.proj i
  have hsplit : ∀ x, θ (σ x) = x := by
    intro x
    have hval : θ (σ x) = ∑ i, x * (c i * f (mm i) (hmm i)) * rr i := by
      simp [θ, σ, LinearMap.toSpanSingleton]
    rw [hval]
    calc ∑ i, x * (c i * f (mm i) (hmm i)) * rr i = x * ∑ i, c i • (g i : R) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrr i, smul_eq_mul]; noncomm_ring
      _ = x := by rw [hsum, mul_one]
  have : ∀ i, Module.Injective R (I (mm i) (hmm i)) := fun i => (hD _ _).injective
  exact injective_of_retract (Module.Injective.pi R _) σ θ hsplit

/-- **A left Kasch, left finitely cogenerated ring has finitely many simple classes**: each class
is realized by a minimal left ideal, these are independent (pairwise non-isomorphic simples), and
they all live in the finitely generated, hence Noetherian, semisimple socle. -/
theorem finite_simpleClass_of_p81_of_p103 (hk : P_81.left R) (hfc : P_103.left R) :
    Finite (SimpleClass R) := by
  classical
  choose I hIs hIc using CSKasch.exists_ideal_of_class hk
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr (fg_socle_of_P_103 hfc)
  have : IsNoetherian R (Ring.socle R) := inferInstance
  have hle : ∀ c, I c ≤ Ring.socle R := fun c =>
    TauCeti.le_socle (hIs c)
  let J : SimpleClass R → Submodule R (Ring.socle R) := fun c => Submodule.comap (Ring.socle R).subtype (I c)
  have hJe : ∀ c, Nonempty (J c ≃ₗ[R] I c) := fun c =>
    ⟨Submodule.comapSubtypeEquivOfLe (hle c)⟩
  have hJs : ∀ c, IsSimpleModule R (J c) := fun c =>
    have := hIs c
    IsSimpleModule.congr (hJe c).some
  have hJc : ∀ c, CSKasch.IsOfClass c (J c) := fun c => (hIc c).of_equiv (hJe c).some
  have hind : iSupIndep J := by
    intro c
    have hat := (isSimpleModule_iff_isAtom.mp (hJs c))
    rcases hat.le_iff.mp (inf_le_left : J c ⊓ ⨆ d, ⨆ (_ : d ≠ c), J d ≤ J c) with h | h
    · exact disjoint_iff.mpr h
    · exfalso
      have hsub : J c ≤ sSup {N | ∃ d, d ≠ c ∧ N = J d} := by
        rw [← h]
        refine inf_le_right.trans (iSup_le fun d => iSup_le fun hd => le_sSup ⟨d, hd, rfl⟩)
      have := hJs c
      have : ∀ N : {N | ∃ d, d ≠ c ∧ N = J d}, IsSimpleModule R (N : Submodule R (Ring.socle R)) := by
        rintro ⟨N, d, -, rfl⟩
        exact hJs d
      obtain ⟨N, ⟨d, hd, rfl⟩, ⟨e⟩⟩ := Submodule.linearEquiv_of_le_sSup (J c) _ hsub
      exact hd ((hJc c).unique ((hJc d).of_equiv e)).symm
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have huniv : {c | J c ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun c => (isSimpleModule_iff_isAtom.mp (hJs c)).1
  rw [huniv] at hfin
  exact Set.finite_univ_iff.mp hfin

/-- **N–Y Theorem 1.56 `(6) ⟹ (1)`, finitely cogenerated form (left-handed)**: a left cogenerator,
left finitely cogenerated ring is left PF. -/
theorem p78_left_of_p102_of_p103 (hcog : P_102.{u}.left R) (hfc : P_103.left R) : P_78.left R := by
  have hk : P_81.left R := p81_left_of_p102 hcog
  have := finite_simpleClass_of_p81_of_p103 hk hfc
  exact ⟨injective_of_p102_of_finite hcog, hfc⟩

/-- **N–Y Corollary 7.33 (left-handed)**: a left cogenerator, left CS ring is left PF. -/
theorem p78_left_of_p102_of_p110 (hcog : P_102.{u}.left R) (hcs : P_110.left R) :
    P_78.left R := by
  have hk : P_81.left R := p81_left_of_p102 hcog
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  have := CSKasch.finite_simpleClass hhull.injective_module hcs hk hhull.injective_map
    hhull.essential_range
  exact (p78_left_iff_injective_and_kasch).2 ⟨injective_of_p102_of_finite hcog, hk⟩

/-- **N–Y Corollary 7.33 (left-handed)**: `R` is left PF iff `_R R` is a CS cogenerator. -/
theorem p78_left_iff_p102_and_p110 : P_78.left R ↔ P_102.{u}.left R ∧ P_110.left R := by
  constructor
  · intro h
    have hinj := h.1
    exact ⟨p102_left_of_injective_of_p81 hinj (kasch_of_p78 h),
      fun I _ => isCSRing_of_injective hinj I⟩
  · rintro ⟨hcog, hcs⟩
    exact p78_left_of_p102_of_p110 hcog hcs

end CogenFinite

end DartLean
