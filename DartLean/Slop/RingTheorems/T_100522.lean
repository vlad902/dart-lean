module

public import DartLean.Slop.CSContinuous.RegularFlatEpiCS
public import DartLean.Slop.FPF.FPFQuotientDenoms
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100522` — a left semihereditary left FPF ring is left CS

**Citation** (`T_100522/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, CUP (1984), Theorem 3.12 (Page 1981: for a
nonsingular FPF ring `R`, `R → Q_max(R)` is a flat epimorphism) and the argument of
Proposition 3.13A–C, run with semihereditary in place of von Neumann regular.

**Proof** (`FlatEpi.isCSRing_of_semihereditary_of_fpf`).
* Left semihereditary ⟹ left nonsingular (`isLeftNonsingular_of_semihereditary`, LMR (7.7)).
* `B → Q = Qˡ_max(B)` is a flat epimorphism (`FPFQuot.isFlatEpi`, Faith–Page 3.11G/3.12).
* For an idempotent `e ∈ Q`, `B (1 - e) ⊆ Q` is a f.g. submodule of `Q`, hence projective
  (`FlatEpi.projective_span`: Goodearl 5.17 + semihereditary), so the kernel `Qe ∩ B` of
  `B ↠ B (1 - e)` is a direct summand (`exists_isCompl_corner_of_semihereditary`, Faith–Page
  3.13A/B; the regular version is `FlatEpi.exists_isCompl_corner`).
* `Q` is left self-injective, so a left ideal `H` has `QH` essential in some `Qe`, and then `H` is
  essential in the summand `Qe ∩ B` (Faith–Page 3.13C, first half).

**Statement vs. source — the rule as first proposed is open.**  The entry was proposed from
S. Page, *Regular FPF rings*, Pacific J. Math. 79 (1978) 169–176, Proposition 3: *if `Z(R) = 0`
and `R` is left FPF, every left ideal is essential in a direct summand*, i.e. left nonsingular ∧
left FPF ⟹ left CS (all three on the left, matching DaRT's side `2`).  That statement was **not**
proved, and is not provable from the literature: Page's proof derives `L^⊥ + B^⊥ = R` from the
FPF test on `R/L ⊕ R/B`, but the test only gives `1 ∈ R·L^⊥ + R·B^⊥` (the trace ideal).  The
stronger claim is false: for `R = M₂(ℤ)` (nonsingular, FPF) and the closed left ideal
`L = Qe ∩ R`, `e = [[1, 1/2], [0, 0]]`, the complement `B = Q(1 - e) ∩ R` has
`L^⊥ = (1 - e)Q ∩ R`, `B^⊥ = eQ ∩ R`, and `1 = x + y` there would force `e ∈ R`.  The statement
itself is equivalent to Faith–Page's Open Problem 10 (*is a nonsingular FPF ring
semihereditary?*): since FPF and nonsingularity are Morita invariant, Prop. 3 would make every
`Mₙ(R)` left CS and left nonsingular, hence Baer (Chatters–Khuri), so `R` would be a Lenzing
B-ring and hence semihereditary (Faith–Page 3.31.1); conversely, this theorem derives CS from
semihereditary.  Faith–Page's own book reproves Page's Prop. 4 (regular FPF ⟹ self-injective)
through 3.12/3.13 instead of Prop. 3.  Hence the semihereditary hypothesis; left nonsingularity
is then automatic.  See `docs/errata.md`. -/

variable {R : Type u} [Ring R]

/-- **LMR (7.7), semihereditary form**: a left semihereditary ring is left nonsingular (only the
principal left ideal `R·a` needs to be projective). -/
theorem isLeftNonsingular_of_semihereditary (h71 : IsLeftSemihereditaryRing R) :
    IsLeftNonsingular R := by
  intro a ha
  let f : R →ₗ[R] R :=
    { toFun := fun r => r * a
      map_add' := fun x z => add_mul x z a
      map_smul' := fun c x => by simp [smul_eq_mul, mul_assoc] }
  have hfa : f 1 = a := one_mul a
  have hfg : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := R) (M := R)).map f
  have : Module.Projective R (LinearMap.range f) := h71 _ hfg
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  have hdisj : leftAnnihilator {a} ⊓ LinearMap.range s = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, p, rfl⟩
    have hp : f.rangeRestrict (s p) = p := congrFun (congrArg DFunLike.coe hs) p
    have hzero : f.rangeRestrict (s p) = 0 := by
      apply Subtype.ext
      simpa [f] using mem_leftAnnihilator_singleton.mp hx1
    rw [hp] at hzero
    simp [hzero]
  have hs0 : LinearMap.range s = ⊥ := by
    by_contra hne
    exact ha _ hne hdisj
  have : (⟨a, ⟨1, hfa⟩⟩ : LinearMap.range f) = 0 := by
    have hp : f.rangeRestrict (s ⟨a, ⟨1, hfa⟩⟩) = ⟨a, ⟨1, hfa⟩⟩ :=
      congrFun (congrArg DFunLike.coe hs) _
    have : s ⟨a, ⟨1, hfa⟩⟩ = 0 := by
      have hmem : s ⟨a, ⟨1, hfa⟩⟩ ∈ LinearMap.range s := ⟨_, rfl⟩
      rwa [hs0, Submodule.mem_bot] at hmem
    rw [this] at hp
    simpa using hp.symm
  simpa using congrArg Subtype.val this

namespace FlatEpi

open MaxLeftQuotientRing

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-- **Faith–Page 3.13A/B, semihereditary form**: over a left nonsingular, left semihereditary
ring `B` with `B → Q` a flat epimorphism, `Qe ∩ B` is a direct summand of `B` for every `e ∈ Q`. -/
theorem exists_isCompl_corner_of_semihereditary (hns : IsLeftNonsingular B)
    (h71 : IsLeftSemihereditaryRing B) (hFE : IsFlatEpi B) (e : Q) :
    ∃ K : Ideal B, IsCompl (corner e) K := by
  classical
  set v : Fin 1 → Unit → Q := fun _ _ => 1 - e
  set U := Submodule.span B (Set.range v)
  have hU : Module.Projective B U := projective_span hns h71 hFE v
  have hv : v 0 ∈ U := Submodule.subset_span ⟨0, rfl⟩
  let π : B →ₗ[B] U := LinearMap.toSpanSingleton B U ⟨v 0, hv⟩
  have hπsurj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hy
    exact ⟨c 0, Subtype.ext (by simpa [π] using hc)⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπsurj
  have hπσ : ∀ y, π (σ y) = y := fun y => congrArg (fun f => f y) hσ
  set p : B →ₗ[B] B := σ ∘ₗ π
  have hp : IsIdempotentElem p := by
    change σ ∘ₗ π ∘ₗ (σ ∘ₗ π) = σ ∘ₗ π
    ext; simp [hπσ]
  have hker : LinearMap.ker p = corner e := by
    ext b
    have hσinj : Function.Injective σ := Function.LeftInverse.injective hπσ
    rw [LinearMap.mem_ker, mem_corner]
    change σ (π b) = 0 ↔ _
    rw [← map_zero σ, hσinj.eq_iff]
    constructor
    · intro h
      have := congrArg (fun y : U => (y : Unit → Q) ()) h
      simp only [π, LinearMap.toSpanSingleton_apply, SetLike.val_smul, Pi.smul_apply, v,
        smul_def, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    · intro h
      apply Subtype.ext; funext _
      simp [π, v, smul_def, mul_sub, h]
  exact ⟨LinearMap.range p, hker ▸ (LinearMap.IsIdempotentElem.isCompl hp).symm⟩

/-- **Faith–Page 3.13C, first half, semihereditary form**: a left nonsingular, left
semihereditary ring `B` with `B → Qˡ_max(B)` a flat epimorphism is left CS. -/
theorem isCSRing_of_semihereditary_of_isFlatEpi (hns : IsLeftNonsingular B)
    (h71 : IsLeftSemihereditaryRing B) (hFE : IsFlatEpi B) : IsCSRing B := by
  classical
  have hcsQ : IsCSRing Q := isCSRing_of_injective (injective hns)
  intro N
  set N' : Ideal Q := Ideal.span (ofRing '' (N : Set B))
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcsQ N'
  obtain ⟨K, hK⟩ := exists_isCompl_corner_of_semihereditary hns h71 hFE e
  refine ⟨corner e, ⟨K, hK⟩, fun n hn => ?_, fun L hL hL0 => ?_⟩
  · exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).1 (hess.1 (Ideal.subset_span ⟨n, hn, rfl⟩))
  · obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    have hye : ofRing y ∈ (Ideal.span {e} : Ideal Q) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he).2 (hL hyL)
    have hy0' : ofRing y ≠ 0 := fun h => hy0 (ofRing_injective (by rw [h, map_zero]))
    have hspan : (Ideal.span {ofRing y} : Ideal Q) ≤ Ideal.span {e} :=
      Ideal.span_le.2 (by simpa using hye)
    have hne : (Ideal.span {ofRing y} : Ideal Q) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hy0'
    obtain ⟨w, ⟨hwN, hwy⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess.2 _ hspan hne)
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.1 hwy
    obtain ⟨k, f, g, hfg⟩ := Submodule.mem_span_set'.1 hwN
    obtain ⟨D, hD, hDq⟩ := exists_dense_mul_mem_fin (Fin.cons p f : Fin (k + 1) → Q)
    obtain ⟨d, hd, hdw⟩ : ∃ d ∈ D, ofRing d * (p * ofRing y) ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 (eq_zero_of_forall_ofRing_mul_eq_zero hD h)
    obtain ⟨b₀, hb₀⟩ := hDq d hd 0
    simp only [Fin.cons_zero] at hb₀
    choose c hc using fun i : Fin k => hDq d hd i.succ
    simp only [Fin.cons_succ] at hc
    choose n hnN hn using fun i : Fin k => (g i).property
    have hval : b₀ * y = ∑ i, c i * n i := ofRing_injective (by
      rw [map_mul, ← hb₀, mul_assoc, ← hfg, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, ← mul_assoc, hc i, ← hn i, map_mul])
    rw [Ne, Submodule.eq_bot_iff]
    push Not
    refine ⟨b₀ * y, ⟨?_, L.smul_mem b₀ hyL⟩, fun h => hdw ?_⟩
    · rw [hval]; exact N.sum_mem fun i _ => N.mul_mem_left _ (hnN i)
    · rw [← mul_assoc, hb₀, ← map_mul, h, map_zero]

/-- A left semihereditary left FPF ring is left CS. -/
theorem isCSRing_of_semihereditary_of_fpf (h71 : IsLeftSemihereditaryRing B)
    (hfpf : P_79.{u}.left B) : IsCSRing B :=
  have hns := isLeftNonsingular_of_semihereditary h71
  isCSRing_of_semihereditary_of_isFlatEpi hns h71 (FPFQuot.isFlatEpi hns hfpf)

end FlatEpi

/-- **T_100522** (side codes `2 ∧ 2 ⟹ 2`): *left semihereditary ∧ left FPF ⟹ left CS*. -/
@[dart_ring_theorem]
theorem T_100522 : P_71.left R ∧ P_79.{u}.left R → P_110.left R := by
  rintro ⟨h71, hfpf⟩ I _
  exact FlatEpi.isCSRing_of_semihereditary_of_fpf h71 hfpf I

end DartLean
