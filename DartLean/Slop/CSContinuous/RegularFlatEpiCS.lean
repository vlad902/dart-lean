module

public import DartLean.Slop.Localization.MaxQuotientFlatEpi
public import DartLean.Slop.Injectivity.UtumiMatrixDescent
public import DartLean.Slop.RingTheorems.T_31
public import DartLean.Slop.RingProperties.P_14.Meta

@[expose] public section

/-! # Regular rings with `B → Qˡ_max(B)` a flat epimorphism are CS (Faith–Page 3.13)

C. Faith and S. Page, *FPF Ring Theory*, LMS LN 88 (1984), **3.13A–C** (Page 1981), mirrored to
the left and with the flat-epimorphism input (Faith–Page 3.12, via Lemma 3.11G) taken as the
hypothesis `FlatEpi.IsFlatEpi B`:

* `FlatEpi.exists_isCompl_corner` — **3.13A/B**: for a regular `B` and an idempotent `e ∈ Q`,
  `B (1 - e) ⊆ Q` is projective (it is a f.g. submodule of `Q`, which embeds in a free module by
  Goodearl 5.17 (b) ⟹ (a); `FlatEpi.projective_span`), so the kernel `Qe ∩ B` of
  `B ↠ B (1 - e)` is a direct summand of `B`.  (Faith–Page go through Sandomierski, *Nonsingular
  rings*, Proc. AMS 19 (1968), Thm 2.8; not needed here.)
* `FlatEpi.isCSRing_of_isFlatEpi` — **3.13C, first half**: such a `B` is left CS: a left ideal
  `H` is essential in `Qe ∩ B` where `QH` is essential in `Qe` (`Q` is left self-injective, hence
  CS).
* `FlatEpi.injective_of_isFlatEpi_matrix` — **3.13C**: if `B` is regular and
  `M₂(B) → Qˡ_max(M₂(B))` is a flat epimorphism, then `B` is left self-injective (Utumi 1965,
  Cor. 8.4, `UtumiMatrix.injective_of_isCSRing_matrix`).
-/

namespace DartLean

universe u

namespace FlatEpi

open MaxLeftQuotientRing

variable {B : Type u} [Ring B]

local notation "Q" => MaxLeftQuotientRing B

/-- The left ideal `Qe ∩ B = {b | b e = b}` of `B`. -/
def corner (e : Q) : Ideal B where
  carrier := {b | ofRing b * e = ofRing b}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change ofRing (a + b) * e = ofRing (a + b)
    rw [map_add, add_mul, ha.out, hb.out]
  smul_mem' := fun c b hb => by
    change ofRing (c * b) * e = ofRing (c * b)
    rw [map_mul, mul_assoc, hb.out]

theorem mem_corner {e : Q} {b : B} : b ∈ corner e ↔ ofRing b * e = ofRing b := Iff.rfl

/-- **Faith–Page 3.13A/B** (mirrored): over a regular ring `B` with `B → Q` a flat epimorphism,
for every idempotent `e ∈ Q` the left ideal `Qe ∩ B` is a direct summand of `B`.  (Stated for
any `e`: `{b | b e = b}` is the kernel of `B ↠ B (1 - e)`.) -/
theorem exists_isCompl_corner (hreg : IsVonNeumannRegular B) (hFE : IsFlatEpi B) (e : Q) :
    ∃ K : Ideal B, IsCompl (corner e) K := by
  classical
  have hns : IsLeftNonsingular B := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have h71 : IsLeftSemihereditaryRing B := (T_31 hreg).1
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

/-- **Faith–Page 3.13C, first half** (mirrored): a regular ring `B` with `B → Qˡ_max(B)` a flat
epimorphism is left CS. -/
theorem isCSRing_of_isFlatEpi (hreg : IsVonNeumannRegular B) (hFE : IsFlatEpi B) :
    IsCSRing B := by
  classical
  have hns : IsLeftNonsingular B := CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg
  have hcsQ : IsCSRing Q := isCSRing_of_injective (injective hns)
  intro N
  set N' : Ideal Q := Ideal.span (ofRing '' (N : Set B))
  obtain ⟨e, he, hess⟩ := exists_idem_isEssentialIn hcsQ N'
  obtain ⟨K, hK⟩ := exists_isCompl_corner hreg hFE e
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

/-- **Faith–Page 3.13C** (mirrored; Page 1981): if `B` is von Neumann regular and
`M₂(B) → Qˡ_max(M₂(B))` is a flat epimorphism, then `B` is left self-injective. -/
theorem injective_of_isFlatEpi_matrix (hreg : IsVonNeumannRegular B)
    (hFE : IsFlatEpi (Matrix (Fin 2) (Fin 2) B)) : Module.Injective B B := by
  have hreg2 : IsVonNeumannRegular (Matrix (Fin 2) (Fin 2) B) := MP_2_P_14 2 (by norm_num) hreg
  exact UtumiMatrix.injective_of_isCSRing_matrix hreg2 (isCSRing_of_isFlatEpi hreg2 hFE)

end FlatEpi

end DartLean
