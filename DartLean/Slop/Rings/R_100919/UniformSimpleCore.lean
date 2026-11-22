module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

/-! # Uniform simplicity of simple, non-Artinian domains

Let `T` be a simple domain that is not left Artinian, and let `M` be a left
`T`-module of finite length (Noetherian and Artinian). Then for every `c ≠ 0` in `T` there is
`x ∈ M` with `T (c x) = M`. Applied to `M = T/Tc`, when that module has finite length, this gives
`1 = u c + w c v` for some `u, w, v ∈ T` (`exists_mul_add_mul_mul_eq_one`).

*Proof.* We show `T (c x) + P = M` for every submodule `P`, by descending induction on `P`.
Let `P ⋖ Q` and `T (c x) + Q = M`. If `Q ⊄ T c (x + n) + P` for every `n ∈ Q`, then
`(T c (x+n) + P) ∩ Q = P` for every `n ∈ Q`. So whenever `a c x ∈ P`, also `a c n ∈ P` for all
`n ∈ Q`, i.e. `a c` lies in the two-sided ideal `{b : b Q ⊆ P}`. That ideal is proper, hence `0`
since `T` is simple, so `a = 0`. Thus `a ↦ a c x` embeds `T` into `M/P`, which makes `T` left
Artinian, a contradiction. So some `n ∈ Q` has `Q ⊆ T c (x+n) + P`, and then
`T c (x+n) + P ⊇ T c (x+n) + Q = T (c x) + Q = M`.

This is an elementary replacement for the Jacobson-density argument; it uses that `T` is a domain
(to cancel `c`). -/

namespace DartLean

namespace R_100919.UniformSimple

universe u v

variable {T : Type u} [Ring T]

/-- The two-sided ideal `{b : b • Q ⊆ P}`. -/
def colon {M : Type v} [AddCommGroup M] [Module T M] (P Q : Submodule T M) : TwoSidedIdeal T :=
  TwoSidedIdeal.mk' {b | ∀ n ∈ Q, b • n ∈ P}
    (fun n _ => by rw [zero_smul]; exact P.zero_mem)
    (fun hx hy n hn => by rw [add_smul]; exact P.add_mem (hx n hn) (hy n hn))
    (fun hx n hn => by rw [neg_smul]; exact P.neg_mem (hx n hn))
    (fun {x y} hy n hn => by rw [mul_smul]; exact P.smul_mem x (hy n hn))
    (fun {x y} hx n hn => by rw [mul_smul]; exact hx _ (Q.smul_mem y hn))

theorem mem_colon {M : Type v} [AddCommGroup M] [Module T M] {P Q : Submodule T M} {b : T} :
    b ∈ colon P Q ↔ ∀ n ∈ Q, b • n ∈ P := by
  rw [colon, TwoSidedIdeal.mem_mk']
  rfl

variable [IsDomain T] [IsSimpleRing T]

/-- The inductive step of `exists_span_smul_eq_top`. -/
theorem step (hA : ¬ IsArtinianRing T) {M : Type v} [AddCommGroup M] [Module T M]
    [IsArtinian T M] {c : T} (hc : c ≠ 0) {P Q : Submodule T M} (hPQ : P ⋖ Q) {x : M}
    (hx : (T ∙ (c • x)) ⊔ Q = ⊤) : ∃ y : M, (T ∙ (c • y)) ⊔ P = ⊤ := by
  by_contra hne
  push Not at hne
  -- For each `n ∈ Q`, `Q ⊄ T c (x+n) + P`.
  have hnot : ∀ n ∈ Q, ¬ Q ≤ (T ∙ (c • (x + n))) ⊔ P := by
    intro n hn hle
    apply hne (x + n)
    rw [eq_top_iff, ← hx]
    refine sup_le ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      have h1 : c • (x + n) ∈ (T ∙ (c • (x + n))) ⊔ P :=
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      have h2 : c • n ∈ (T ∙ (c • (x + n))) ⊔ P := hle (Q.smul_mem c hn)
      have e : c • (x + n) - c • n = c • x := by rw [smul_add, add_sub_cancel_right]
      have := Submodule.sub_mem _ h1 h2
      rwa [e] at this
    · exact hle
  -- Hence `(T c (x+n) + P) ∩ Q = P`.
  have hmeet : ∀ n ∈ Q, ((T ∙ (c • (x + n))) ⊔ P) ⊓ Q = P := by
    intro n hn
    rcases hPQ.eq_or_eq (le_inf le_sup_right hPQ.le) inf_le_right with h | h
    · exact h
    · exact absurd (h ▸ inf_le_left) (hnot n hn)
  -- If `a c x ∈ P` then `a c ∈ colon P Q = ⊥`.
  have hkey : ∀ a : T, a • c • x ∈ P → a = 0 := by
    intro a ha
    have hmem : a * c ∈ colon P Q := by
      rw [mem_colon]
      intro n hn
      rw [← hmeet n hn, mul_smul]
      refine ⟨?_, Q.smul_mem _ (Q.smul_mem _ hn)⟩
      have h1 : a • c • (x + n) ∈ (T ∙ (c • (x + n))) ⊔ P :=
        Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      have h2 : a • c • x ∈ (T ∙ (c • (x + n))) ⊔ P := Submodule.mem_sup_right ha
      have e : a • c • (x + n) - a • c • x = a • c • n := by
        rw [smul_add, smul_add, add_sub_cancel_left]
      have := Submodule.sub_mem _ h1 h2
      rwa [e] at this
    have hne_top : colon P Q ≠ ⊤ := by
      intro htop
      have h1 : (1 : T) ∈ colon P Q := by rw [htop]; trivial
      rw [mem_colon] at h1
      exact hPQ.lt.not_ge fun n hn => by simpa using h1 n hn
    rcases IsSimpleOrder.eq_bot_or_eq_top (colon P Q) with h | h
    · rw [h, TwoSidedIdeal.mem_bot] at hmem
      exact (mul_eq_zero.mp hmem).resolve_right hc
    · exact absurd h hne_top
  -- So `a ↦ a c x` embeds `T` in the Artinian module `M / P`.
  let f : T →ₗ[T] M ⧸ P := LinearMap.toSpanSingleton T _ (P.mkQ (c • x))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hkey a
    have : P.mkQ (a • c • x) = 0 := by simpa [f] using ha
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact hA (isArtinian_of_injective f hf)

/-- Over a simple domain that is not left Artinian, for every `c ≠ 0` and every
module `M` of finite length, some `c x` generates `M`. -/
theorem exists_span_smul_eq_top (hA : ¬ IsArtinianRing T) {M : Type v} [AddCommGroup M]
    [Module T M] [IsNoetherian T M] [IsArtinian T M] {c : T} (hc : c ≠ 0) :
    ∃ x : M, (T ∙ (c • x)) = ⊤ := by
  have key : ∀ P : Submodule T M, ∃ x : M, (T ∙ (c • x)) ⊔ P = ⊤ := by
    intro P
    induction P using WellFoundedGT.induction with
    | _ P ih =>
      by_cases hP : P = ⊤
      · exact ⟨0, by rw [hP, sup_top_eq]⟩
      · obtain ⟨Q, hPQ, -⟩ := exists_covBy_le_of_lt (lt_top_iff_ne_top.mpr hP)
        obtain ⟨x, hx⟩ := ih Q hPQ.lt
        exact step hA hc hPQ hx
  obtain ⟨x, hx⟩ := key ⊥
  exact ⟨x, by rwa [sup_bot_eq] at hx⟩

/-- **Uniform simplicity with two terms.** If `T` is a simple domain that is not left Artinian
and `T/Tc` has finite length, then `1 = u c + w c v` for some `u, w, v ∈ T`. -/
theorem exists_mul_add_mul_mul_eq_one (hA : ¬ IsArtinianRing T) {c : T} (hc : c ≠ 0)
    [IsNoetherian T (T ⧸ (T ∙ c))] [IsArtinian T (T ⧸ (T ∙ c))] :
    ∃ u w v : T, u * c + w * c * v = 1 := by
  obtain ⟨x, hx⟩ := exists_span_smul_eq_top (M := T ⧸ (T ∙ c)) hA hc
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 : Submodule.Quotient.mk (p := T ∙ c) (1 : T) ∈ T ∙ (c • Submodule.Quotient.mk v) := by
    rw [hx]; trivial
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp h1
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    smul_eq_mul, smul_eq_mul] at hw
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (Submodule.neg_mem _ hw)
  refine ⟨u, w, v, ?_⟩
  rw [smul_eq_mul, neg_sub] at hu
  rw [hu, mul_assoc]
  abel

end R_100919.UniformSimple

end DartLean
