module

public import DartLean.Slop.RingProperties.P_7.Meta
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingTheorems.T_66
public import DartLean.Slop.Injectivity.ZModSelfInjective
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.Rings.R_100207.Def
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2CentralInvolution

@[expose] public section

/-! # A localization of `∏ 𝔽₂` that is neither Baer nor CS

`B = ∏_{ℕ × ℕ} 𝔽₂` (a copy of DART's `R_57 = ∏_ℕ 𝔽₂`, re-indexed by `ℕ × ℕ` so that it carries
the countable family of disjoint infinite "columns" `{n} × ℕ`) is a product of fields, hence
self-injective (`MP_6_P_80`) and Baer (`MP_6_P_7`).

Localize at `S = {s : s i = 1 for all but finitely many i}` (indicators of cofinite sets).
In `T = B[S⁻¹]` an element `b` maps to `0` iff `b` has finite support, and every `s ∈ S` maps to
`1`, so `T ≅ B / (finitely supported) = P(ℕ × ℕ)/fin`, a Boolean algebra that is not complete.
Concretely, with `cₙ` the column indicators:

* **not Baer**: if `lann {cₙ} = T e`, `e = [f]`, then each column of `f` is almost `0`; picking a
  zero `(n, g n)` in each column, the transversal `t = [1_{(n, g n)}]` kills every `cₙ` (mod
  finite) but `t e = 0 ≠ t`.
* **not CS**: if the ideal `I = (cₙ)ₙ` is essential in `T e`, `e = [f]`, then each column of `f`
  is almost `1`; picking a one `(n, g n)` per column, the transversal `t` lies in `T e`, is
  nonzero, but `I · t = 0`, so `I ⊓ T t = ⊥`.

Since self-injective ⟹ continuous ⟹ quasi-continuous ⟹ CS, this refutes `MP_9` for `P_7`,
`P_80`, `P_92`, `P_109`, `P_110`. -/

universe u

namespace DartLean

namespace LocBoolFin

/-- The base ring `∏_{ℕ × ℕ} 𝔽₂`, lifted to universe `u`. -/
abbrev B : Type u := ULift.{u} (ℕ × ℕ → ZMod 2)

/-- The support of an element of `B`. -/
def supp (b : B.{u}) : Set (ℕ × ℕ) := {i | b.down i ≠ 0}

theorem B_idem (b : B.{u}) : b * b = b := by
  ext i; exact DartLean.GroupAlgebraF2.sq_mul_self _

/-- The indicators of cofinite sets. -/
def S : Submonoid B.{u} where
  carrier := {s | {i | s.down i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine (ha.union hb).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])

/-- The localization `T = B[S⁻¹] ≅ P(ℕ × ℕ)/fin`. -/
abbrev T : Type u := Localization S.{u}

theorem algebraMap_eq_zero_iff (b : B.{u}) :
    algebraMap B T b = 0 ↔ (supp b).Finite := by
  rw [IsLocalization.map_eq_zero_iff S.{u} T]
  constructor
  · rintro ⟨⟨m, hm⟩, hmb⟩
    refine (show Set.Finite {i | m.down i ≠ 1} from hm).subset fun i hi => ?_
    intro h1
    have := congrArg (fun x : B => x.down i) hmb
    simp only [ULift.mul_down, Pi.mul_apply, h1, one_mul, ULift.zero_down, Pi.zero_apply] at this
    exact hi this
  · intro hb
    refine ⟨⟨ULift.up fun i => if b.down i = 0 then 1 else 0, hb.subset fun i hi => ?_⟩, ?_⟩
    · intro h0
      simp [h0] at hi
    · ext i
      simp only [ULift.mul_down, Pi.mul_apply, ULift.zero_down, Pi.zero_apply]
      split_ifs with h <;> simp [h]

theorem algebraMap_eq_iff (a b : B.{u}) :
    algebraMap B T a = algebraMap B T b ↔ (supp (a - b)).Finite := by
  rw [← algebraMap_eq_zero_iff, map_sub, sub_eq_zero]

theorem algebraMap_S (s : S.{u}) : algebraMap B T (s : B) = 1 := by
  rw [← map_one (algebraMap B T), algebraMap_eq_iff]
  refine (show Set.Finite {i | (s : B).down i ≠ 1} from s.property).subset fun i hi h => hi ?_
  simp only [supp, Set.mem_ofPred_eq, ULift.sub_down, Pi.sub_apply, ULift.one_down,
    Pi.one_apply] at hi ⊢
  rw [h, sub_self]

theorem algebraMap_surjective : Function.Surjective (algebraMap B.{u} T) := by
  intro t
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective S.{u} t
  refine ⟨x, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, algebraMap_S, mul_one]

/-- The injection `(n, ·) : ℕ → ℕ × ℕ` reflects finiteness. -/
theorem col_finite {b : B.{u}} (n : ℕ) (h : (supp b).Finite) :
    {m | b.down (n, m) ≠ 0}.Finite :=
  h.preimage (fun _ _ _ _ h => (Prod.ext_iff.mp h).2)

theorem infinite_of_transversal {b : B.{u}} (g : ℕ → ℕ) (h : ∀ n, b.down (n, g n) ≠ 0) :
    ¬ (supp b).Finite := fun hf =>
  Set.infinite_range_of_injective (f := fun n => (n, g n))
    (fun _ _ h => (Prod.ext_iff.mp h).1) (hf.subset (by rintro _ ⟨n, rfl⟩; exact h n))

theorem exists_ne_of_finite {p : ℕ → Prop} (h : {m | ¬ p m}.Finite) : ∃ m, p m := by
  obtain ⟨m, hm⟩ := h.infinite_compl.nonempty
  exact ⟨m, by simpa using hm⟩

/-- The `n`-th column indicator `1_{{n} × ℕ}`. -/
def col (n : ℕ) : B.{u} := ULift.up fun i => if i.1 = n then 1 else 0

/-- The transversal indicator `1_{{(n, g n)}}`. -/
def tr (g : ℕ → ℕ) : B.{u} := ULift.up fun i => if i.2 = g i.1 then 1 else 0

theorem supp_col_mul_tr_finite (n : ℕ) (g : ℕ → ℕ) : (supp (col.{u} n * tr g)).Finite := by
  refine (Set.finite_singleton (n, g n)).subset fun i hi => ?_
  simp only [supp, col, tr, Set.mem_ofPred_eq, ULift.mul_down, Pi.mul_apply] at hi
  split_ifs at hi with h1 h2 <;> simp_all [Prod.ext_iff]

theorem tr_down_self (g : ℕ → ℕ) (n : ℕ) : (tr.{u} g).down (n, g n) = 1 := by simp [tr]

theorem not_supp_tr_finite (g : ℕ → ℕ) : ¬ (supp (tr.{u} g)).Finite :=
  infinite_of_transversal g fun n => by rw [tr_down_self]; decide

instance : Nontrivial T.{u} := by
  refine nontrivial_of_ne (algebraMap B T (tr fun n => n)) 0 ?_
  rw [Ne, algebraMap_eq_zero_iff]
  exact not_supp_tr_finite _

/-- **`T = B[S⁻¹]` is not Baer.** -/
theorem not_P_7_T : ¬ P_7.left T.{u} := by
  intro h
  set X : Set T := Set.range fun n => algebraMap B T (col n)
  obtain ⟨e, he, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h X)
  obtain ⟨f, rfl⟩ := algebraMap_surjective e
  have heX : algebraMap B T f ∈ leftAnnihilator X := by
    rw [hL]; exact Ideal.mem_span_singleton_self _
  -- each column of `f` is almost `0`
  have hcol : ∀ n, {m | f.down (n, m) ≠ 0}.Finite := by
    intro n
    have h0 := heX _ ⟨n, rfl⟩
    rw [← map_mul, algebraMap_eq_zero_iff] at h0
    refine (col_finite n h0).subset fun m hm => ?_
    simpa [col] using hm
  choose g hg using fun n => exists_ne_of_finite (p := fun m => f.down (n, m) = 0) (by
    simpa using hcol n)
  have hy : algebraMap B T (tr g) ∈ leftAnnihilator X := by
    rintro _ ⟨k, rfl⟩
    rw [← map_mul, algebraMap_eq_zero_iff, mul_comm]
    exact supp_col_mul_tr_finite k g
  rw [hL, Ideal.mem_span_singleton'] at hy
  obtain ⟨c, hc⟩ := hy
  have hye : algebraMap B T (tr g) * algebraMap B T f = algebraMap B T (tr g) := by
    rw [← hc, mul_assoc, he.eq]
  rw [← map_mul, algebraMap_eq_iff] at hye
  refine infinite_of_transversal g (fun n => ?_) hye
  simp [hg n, tr_down_self]

/-- **`T = B[S⁻¹]` is not CS.** -/
theorem not_isCSRing_T : ¬ IsCSRing T.{u} := by
  intro h
  set I : Ideal T := Ideal.span (Set.range fun n => algebraMap B T (col n))
  obtain ⟨D, ⟨D', hD⟩, hID, hess⟩ := h I
  obtain ⟨e, he, rfl⟩ := (P7.isCompl_iff_eq_span _).mp ⟨D', hD⟩
  obtain ⟨f, rfl⟩ := algebraMap_surjective e
  -- membership in `T e` is being fixed by `e`
  have hfix : ∀ x ∈ Ideal.span {algebraMap B T f}, x * algebraMap B T f = x := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [mul_assoc, he.eq]
  -- each column of `f` is almost `1`
  have hcol : ∀ n, {m | f.down (n, m) ≠ 1}.Finite := by
    intro n
    have h1 := hfix _ (hID (Ideal.subset_span ⟨n, rfl⟩))
    rw [← map_mul, algebraMap_eq_iff] at h1
    refine (col_finite n h1).subset fun m hm => ?_
    simp only [Set.mem_ofPred_eq, col, ULift.sub_down, ULift.mul_down, Pi.sub_apply,
      Pi.mul_apply, ite_true, one_mul] at hm ⊢
    exact fun h => hm (sub_eq_zero.mp h)
  choose g hg using fun n => exists_ne_of_finite (p := fun m => f.down (n, m) = 1) (by
    simpa using hcol n)
  set y := algebraMap B T (tr g)
  have hyD : y ∈ Ideal.span {algebraMap B T f} := by
    have : tr g * f = tr g := by
      ext i
      simp only [tr, ULift.mul_down, Pi.mul_apply]
      split_ifs with h
      · obtain ⟨a, b⟩ := i
        simp only at h
        subst h
        rw [hg, one_mul]
      · rw [zero_mul]
    rw [Ideal.mem_span_singleton']
    exact ⟨y, by rw [← map_mul, this]⟩
  have hK : Ideal.span {y} ≤ Ideal.span {algebraMap B T f} := by
    rwa [Ideal.span_singleton_le_iff_mem]
  have hne : Ideal.span {y} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, algebraMap_eq_zero_iff]
    exact not_supp_tr_finite g
  apply hess _ hK hne
  -- `I` kills `y`, while `T y` is fixed by `y`
  have hIy : ∀ z ∈ I, z * y = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [← map_mul, algebraMap_eq_zero_iff]
      exact supp_col_mul_tr_finite k g
    | zero => exact zero_mul _
    | add x z _ _ hx hz => rw [add_mul, hx, hz, zero_add]
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx, mul_zero]
  rw [eq_bot_iff]
  rintro z ⟨hzI, hzK⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hzK
  have hyy : y * y = y := by rw [← map_mul, B_idem]
  have := hIy _ hzI
  rw [mul_assoc, hyy] at this
  exact this

/-- `B` is self-injective: a product of fields (`MP_6_P_80`). -/
theorem P_80_B : P_80.left B.{u} :=
  P_80.ulift_iff.mpr (MP_6_P_80 (fun _ : ℕ × ℕ => ZMod 2) fun _ => zmod_injective 2)

/-- `B` is Baer: a product of domains (`MP_6_P_7`, `T_66`). -/
theorem P_7_B : P_7.left B.{u} :=
  P_7.ulift_iff.mpr (MP_6_P_7 (fun _ : ℕ × ℕ => ZMod 2) fun _ => T_66 (inferInstance : IsDomain (ZMod 2)))

end LocBoolFin

end DartLean
