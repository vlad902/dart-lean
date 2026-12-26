module

public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import DartLean.Slop.RingProperties.P_87.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

/-! # `R_100076`: a locally Noetherian ring that is not coherent

`R = R_100076 := ℚ[x] ×_ℚ S = {(g, s) ∈ ℚ[x] × ℚ^ℕ : sₙ = g(0) for all large n}` — the affine
line with a countable discrete family of points glued at the origin (`P_87/MetaRefutations.lean`).

* **Every stalk is Noetherian** (`isNoetherianRing_stalk`).  Let `eₙ = (0, δₙ)` and let
  `V = {(0, s) : s eventually 0}`.  If some `eₙ ∉ 𝔭`, then `(1 - eₙ)` dies in `R_𝔭` and
  `R ⧸ (1 - eₙ) ≅ ℚ`; otherwise `V ⊆ 𝔭` (`1 - 1_{[N,∞)} = e₀ + ⋯ + e_{N-1}`), `V` dies in `R_𝔭`, and
  `R ⧸ V ≅ ℚ[x]`.  Either way `R_𝔭` is a localization of a Noetherian ring
  (`isNoetherianRing_localization_of_killed`).
* **`R` is not coherent** (`not_P_87_left_R_100076`): the annihilator of `x̃ = (x, 0)` is `V`, which is not
  finitely generated, so the principal ideal `(x̃) ≅ R ⧸ V` is not finitely presented.

This refutes `MP_11` ("is local") for `P_87` (coherent). -/

universe u

namespace DartLean

namespace R_100076

/-- If every element of `I` is killed by an element outside `𝔭` and `S ⧸ I` is Noetherian, then
`S_𝔭` is Noetherian: it is a localization of `S ⧸ I`. -/
theorem isNoetherianRing_localization_of_killed {S : Type u} [CommRing S] (p : Ideal S)
    [p.IsPrime] (I : Ideal S) [IsNoetherianRing (S ⧸ I)]
    (hI : ∀ x ∈ I, ∃ t ∉ p, t * x = 0) : IsNoetherianRing (Localization.AtPrime p) := by
  have hker : I ≤ RingHom.ker (algebraMap S (Localization.AtPrime p)) := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := hI x hx
    rw [RingHom.mem_ker]
    exact (IsLocalization.map_eq_zero_iff p.primeCompl _ x).mpr ⟨⟨t, ht⟩, htx⟩
  let f : S ⧸ I →+* Localization.AtPrime p := Ideal.Quotient.lift I _ hker
  let _ : Algebra (S ⧸ I) (Localization.AtPrime p) := f.toAlgebra
  have hf : ∀ x : S, algebraMap (S ⧸ I) (Localization.AtPrime p) (Ideal.Quotient.mk I x) =
      algebraMap S _ x := fun x => rfl
  let M : Submonoid (S ⧸ I) := p.primeCompl.map (Ideal.Quotient.mk I)
  have : IsLocalization M (Localization.AtPrime p) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      rw [hf]
      exact IsLocalization.map_units _ (⟨s, hs⟩ : p.primeCompl)
    · intro z
      obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj p.primeCompl z
      refine ⟨⟨Ideal.Quotient.mk I x, ⟨_, s, s.property, rfl⟩⟩, ?_⟩
      simpa [hf] using hxs
    · intro a b hab
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [hf, hf] at hab
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hab
      exact ⟨⟨_, c, c.property, rfl⟩, by simp only [← map_mul, hc]⟩
  exact IsLocalization.isNoetherianRing M _ inferInstance

open Polynomial

/-- The index type `ℕ`, lifted to `Type u`. -/
abbrev ι : Type u := ULift.{u} ℕ

/-- `ℚ[x] ×_ℚ S` inside `ℚ[x] × ℚ^ℕ`. -/
def A : Subring (ℚ[X] × (ι.{u} → ℚ)) where
  carrier := {r | ∃ N : ℕ, ∀ n : ι.{u}, N ≤ n.down → r.2 n = r.1.eval 0}
  mul_mem' := by
    rintro a b ⟨N, ha⟩ ⟨M, hb⟩
    exact ⟨max N M, fun n hn => by
      simp [ha n (le_of_max_le_left hn), hb n (le_of_max_le_right hn)]⟩
  one_mem' := ⟨0, fun n _ => by simp⟩
  add_mem' := by
    rintro a b ⟨N, ha⟩ ⟨M, hb⟩
    exact ⟨max N M, fun n hn => by
      simp [ha n (le_of_max_le_left hn), hb n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨0, fun n _ => by simp⟩
  neg_mem' := by
    rintro a ⟨N, ha⟩
    exact ⟨N, fun n hn => by simp [ha n hn]⟩

end R_100076

/-- `R_100076 = ℚ[x] ×_ℚ S`, the affine line with a countable discrete family of points glued
at the origin. -/
abbrev R_100076 : Type u := R_100076.A.{u}

namespace R_100076

open Polynomial

@[simp] theorem coe_mul_fst (a b : R_100076.{u}) : (a * b : R_100076.{u}).val.1 = a.val.1 * b.val.1 := rfl
@[simp] theorem coe_mul_snd (a b : R_100076.{u}) (n : ι.{u}) :
    (a * b : R_100076.{u}).val.2 n = a.val.2 n * b.val.2 n := rfl
@[simp] theorem coe_sub_fst (a b : R_100076.{u}) : (a - b : R_100076.{u}).val.1 = a.val.1 - b.val.1 := rfl
@[simp] theorem coe_sub_snd (a b : R_100076.{u}) (n : ι.{u}) :
    (a - b : R_100076.{u}).val.2 n = a.val.2 n - b.val.2 n := rfl
@[simp] theorem coe_one_fst : (1 : R_100076.{u}).val.1 = 1 := rfl
@[simp] theorem coe_one_snd (n : ι.{u}) : (1 : R_100076.{u}).val.2 n = 1 := rfl
@[simp] theorem coe_zero_fst : (0 : R_100076.{u}).val.1 = 0 := rfl
@[simp] theorem coe_zero_snd (n : ι.{u}) : (0 : R_100076.{u}).val.2 n = 0 := rfl

theorem ext' {a b : R_100076.{u}} (h1 : a.val.1 = b.val.1) (h2 : ∀ n, a.val.2 n = b.val.2 n) : a = b :=
  Subtype.ext (Prod.ext h1 (funext h2))

/-- `eₙ = (0, δₙ)`. -/
noncomputable def e (n : ℕ) : R_100076.{u} :=
  ⟨(0, fun m => if m.down = n then 1 else 0), ⟨n + 1, fun m hm => by
    have : m.down ≠ n := by omega
    simp [this]⟩⟩

/-- The tail indicator `(1, 1_{[N,∞)})`. -/
noncomputable def tail (N : ℕ) : R_100076.{u} :=
  ⟨(1, fun m => if N ≤ m.down then 1 else 0), ⟨N, fun m hm => by simp [hm]⟩⟩

/-- The diagonal embedding `g ↦ (g, g(0))` of `ℚ[x]`. -/
noncomputable def diag : ℚ[X] →+* R_100076.{u} :=
  RingHom.codRestrict ((RingHom.id ℚ[X]).prod
      ((Pi.constRingHom ι.{u} ℚ).comp (evalRingHom 0))) A
    (fun g => ⟨0, fun n _ => by simp⟩)

@[simp] theorem diag_fst (g : ℚ[X]) : (diag.{u} g).val.1 = g := rfl
@[simp] theorem diag_snd (g : ℚ[X]) (n : ι.{u}) : (diag.{u} g).val.2 n = g.eval 0 := rfl

/-- `x̃ = (x, 0)`. -/
noncomputable def xt : R_100076.{u} := ⟨(X, 0), ⟨0, fun n _ => by simp⟩⟩

/-- The ideal `V = {(0, s) : s eventually 0}`. -/
def V : Ideal R_100076.{u} where
  carrier := {r | r.val.1 = 0 ∧ ∃ N : ℕ, ∀ n : ι.{u}, N ≤ n.down → r.val.2 n = 0}
  add_mem' := by
    rintro a b ⟨ha1, N, ha⟩ ⟨hb1, M, hb⟩
    refine ⟨by simp [ha1, hb1], max N M, fun n hn => ?_⟩
    change a.val.2 n + b.val.2 n = 0
    simp [ha n (le_of_max_le_left hn), hb n (le_of_max_le_right hn)]
  zero_mem' := ⟨rfl, 0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, N, ha⟩
    exact ⟨by simp [smul_eq_mul, ha1], N, fun n hn => by simp [smul_eq_mul, ha n hn]⟩

/-- `V` is not finitely generated: every finite subset of `V` lies in some
`W_N = {(0, s) : s vanishes beyond N}`, which misses `e_N`. -/
theorem not_fg_V : ¬ (V.{u}).FG := by
  classical
  rintro ⟨T, hT⟩
  have key : ∀ T : Finset R_100076.{u}, (↑T : Set R_100076.{u}) ⊆ V → ∃ N : ℕ,
      ∀ r ∈ Ideal.span (↑T : Set R_100076.{u}), ∀ n : ι.{u}, N ≤ n.down → r.val.2 n = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fun r hr n _ => by
        rw [Finset.coe_empty, Ideal.span_empty, Ideal.mem_bot] at hr; rw [hr]; rfl⟩
    | insert a T _ ih =>
      intro hsub
      rw [Finset.coe_insert] at hsub
      obtain ⟨N, hN⟩ := ih ((Set.subset_insert _ _).trans hsub)
      obtain ⟨-, M, hM⟩ := hsub (Set.mem_insert _ _)
      refine ⟨max N M, fun r hr n hn => ?_⟩
      rw [Finset.coe_insert, Ideal.span_insert, Submodule.mem_sup] at hr
      obtain ⟨y, hy, z, hz, rfl⟩ := hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      change c.val.2 n * a.val.2 n + z.val.2 n = 0
      rw [hM n (le_of_max_le_right hn), hN z hz n (le_of_max_le_left hn)]
      simp
  obtain ⟨N, hN⟩ := key T (hT ▸ Ideal.subset_span)
  have heN : e.{u} N ∈ V := ⟨rfl, N + 1, fun m hm => by
    have : m.down ≠ N := by omega
    simp [e, this]⟩
  rw [← hT] at heN
  have := hN _ heN (ULift.up N) le_rfl
  simp [e] at this

end R_100076

open R_100076 Polynomial in
/-- `R` is not coherent: `(x̃)` is finitely generated, but its presentation `R → (x̃)` has
kernel `V`. -/
theorem not_P_87_left_R_100076 : ¬ P_87.left R_100076.{u} := by
  intro h
  have hfp := h (Ideal.span {xt}) ⟨{xt}, by simp⟩
  let I : Ideal R_100076.{u} := Ideal.span {xt}
  let f : R_100076.{u} →ₗ[R_100076.{u}] I :=
    LinearMap.toSpanSingleton R_100076.{u} I ⟨xt, Ideal.subset_span rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨c, rfl⟩
  have hker := Module.FinitePresentation.fg_ker f hsurj
  refine not_fg_V ?_
  suffices hV : V = LinearMap.ker f by rw [hV]; exact hker
  ext r
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, N, hN⟩
    apply Subtype.ext
    change r * xt = 0
    exact ext' (by simp [xt, h1]) (fun n => by simp [xt])
  · intro hr
    have hr' : r * xt = 0 := congrArg Subtype.val hr
    have h1 : r.val.1 = 0 := by
      have := congrArg (fun a : R_100076.{u} => a.val.1) hr'
      simpa [xt] using this
    obtain ⟨N, hN⟩ := r.property
    exact ⟨h1, N, fun n hn => by rw [hN n hn, h1, eval_zero]⟩

namespace R_100076

open Polynomial

theorem e_idem (n : ℕ) : e.{u} n * e n = e n :=
  ext' (by simp [e]) (fun m => by by_cases h : m.down = n <;> simp [e, h])

theorem one_sub_tail_succ (N : ℕ) : 1 - tail.{u} (N + 1) = (1 - tail N) + e N := by
  refine ext' (by simp [tail, e]) (fun m => ?_)
  change 1 - (if N + 1 ≤ m.down then (1 : ℚ) else 0) =
    (1 - if N ≤ m.down then 1 else 0) + if m.down = N then 1 else 0
  by_cases h1 : N + 1 ≤ m.down
  · have h2 : N ≤ m.down := by omega
    have h3 : m.down ≠ N := by omega
    simp [h1, h2, h3]
  · by_cases h2 : m.down = N
    · simp [h2]
    · have h3 : ¬ N ≤ m.down := by omega
      simp [h1, h2, h3]

theorem one_sub_tail_mem (p : Ideal R_100076.{u}) (hp : ∀ n, e n ∈ p) (N : ℕ) :
    1 - tail.{u} N ∈ p := by
  induction N with
  | zero =>
    have : (1 : R_100076.{u}) - tail 0 = 0 := ext' (by simp [tail]) (fun m => by simp [tail])
    rw [this]; exact p.zero_mem
  | succ N ih => rw [one_sub_tail_succ]; exact p.add_mem ih (hp N)

instance : IsNoetherianRing (R_100076.{u} ⧸ V.{u}) := by
  refine isNoetherianRing_of_surjective ℚ[X] _ ((Ideal.Quotient.mk V).comp diag) ?_
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨r.val.1, (Ideal.Quotient.eq.mpr ?_)⟩
  obtain ⟨N, hN⟩ := r.property
  refine ⟨by simp, N, fun n hn => ?_⟩
  simp [hN n hn]

theorem isNoetherianRing_quot_e (n : ℕ) :
    IsNoetherianRing (R_100076.{u} ⧸ Ideal.span {1 - e.{u} n}) := by
  refine isNoetherianRing_of_surjective ℚ _
    ((Ideal.Quotient.mk _).comp (diag.comp (C : ℚ →+* ℚ[X]))) ?_
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨r.val.2 (ULift.up n), (Ideal.Quotient.eq.mpr ?_)⟩
  refine Ideal.mem_span_singleton'.mpr ⟨diag (C (r.val.2 (ULift.up n))) - r, ?_⟩
  refine ext' (by simp [e]) (fun m => ?_)
  by_cases h : m.down = n
  · have : m = ULift.up n := ULift.ext h
    subst this
    simp [e]
  · simp [e, h]

/-- **Every stalk of `R` is Noetherian.** -/
theorem isNoetherianRing_stalk (p : Ideal R_100076.{u}) [hp : p.IsPrime] :
    IsNoetherianRing (Localization.AtPrime p) := by
  by_cases h : ∃ n, e.{u} n ∉ p
  · obtain ⟨n, hn⟩ := h
    have := isNoetherianRing_quot_e.{u} n
    refine isNoetherianRing_localization_of_killed p (Ideal.span {1 - e n}) fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨e n, hn, by rw [mul_left_comm, mul_sub, mul_one, e_idem, sub_self, mul_zero]⟩
  · push Not at h
    refine isNoetherianRing_localization_of_killed p V fun x ⟨hx1, N, hN⟩ => ?_
    refine ⟨tail N, fun ht => hp.ne_top ((Ideal.eq_top_iff_one _).mpr ?_), ?_⟩
    · simpa using p.add_mem (one_sub_tail_mem p h N) ht
    · refine ext' (by simp [tail, hx1]) (fun m => ?_)
      change (if N ≤ m.down then (1 : ℚ) else 0) * x.val.2 m = 0
      by_cases hm : N ≤ m.down
      · simp [hm, hN m hm]
      · simp [hm]

end R_100076

end DartLean
