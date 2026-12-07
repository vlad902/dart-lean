module

public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

/-! # Annihilators in a commutative ring whose localizations are domains

Shared engine of `T_100658` (normal ∧ left coherent ⟹ left Rickart) and
`T_100659` (commutative ∧ ACC on principal ideals ∧ normal ⟹ Baer ∧ Goldie).

Let `R` be commutative with `R_𝔪` a domain for every maximal `𝔪` (`LocallyDomain R`).

* `exists_mul_eq_zero_of_mul_eq_zero`: `a b = 0` ⟹ `ann a + ann b = R`, i.e. `b = b c` for some
  `c ∈ ann a`.
* So `I = ann a` satisfies `∀ b ∈ I, ∃ c ∈ I, b = b c`.  An ideal with this property is generated
  by an idempotent `e` (with `b = b e` for all `b ∈ I`) as soon as it is finitely generated
  (`exists_idem_of_fg`, `e = 1 - ∏ (1 - cᵢ)`), or `R` has ACC on principal ideals
  (`exists_idem_of_accp`: first a per-element idempotent from the chain `c₀ R ⊆ c₁ R ⊆ ⋯`,
  then a maximal idempotent-generated principal ideal inside `I`).
* Either way the left annihilator of `a` is a summand: `P_72.left R`.
-/

universe u

namespace DartLean

namespace LocallyDomainRickart

variable {R : Type u} [CommRing R]

/-- Every localization of `R` at a maximal ideal is a domain. -/
def LocallyDomain (R : Type u) [CommRing R] : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m)

theorem locallyDomain_of_P_118 [IsMulCommutative R]
    (h : ∀ (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p)) : LocallyDomain R :=
  fun m _ => h m

/-- The annihilator of `a`, as the kernel of `x ↦ x a`. -/
abbrev ann (a : R) : Ideal R := LinearMap.ker (LinearMap.mulRight R a)

theorem mem_ann {a x : R} : x ∈ ann a ↔ x * a = 0 := by simp [ann]

/-- In a locally-domain ring, `a b = 0` gives `c` with `c a = 0` and `b = b c`. -/
theorem exists_mul_eq_zero_of_mul_eq_zero (hR : LocallyDomain R) {a b : R} (hab : a * b = 0) :
    ∃ c, c * a = 0 ∧ b * c = b := by
  have key : ann a ⊔ ann b = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hR m
    have h0 : algebraMap R (Localization.AtPrime m) a * algebraMap R (Localization.AtPrime m) b
        = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ a).mp h
      apply hs
      refine hle (Ideal.mem_sup_left ?_)
      rw [mem_ann]; simpa [mul_comm] using hsa
    · obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ b).mp h
      apply hs
      refine hle (Ideal.mem_sup_right ?_)
      rw [mem_ann]; simpa [mul_comm] using hsb
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (key ▸ Submodule.mem_top (x := (1 : R)))
  rw [mem_ann] at hc hd
  refine ⟨c, hc, ?_⟩
  calc b * c = b * c + d * b := by rw [hd, add_zero]
    _ = b * (c + d) := by ring
    _ = b := by rw [hcd, mul_one]

/-- An ideal with `∀ b ∈ I, ∃ c ∈ I, b * c = b`. -/
def SelfUnital (I : Ideal R) : Prop := ∀ b ∈ I, ∃ c ∈ I, b * c = b

theorem selfUnital_ann (hR : LocallyDomain R) (a : R) :
    SelfUnital (ann a) := by
  intro b hb
  rw [mem_ann] at hb
  obtain ⟨c, hc, hbc⟩ := exists_mul_eq_zero_of_mul_eq_zero hR (by rw [mul_comm]; exact hb)
  exact ⟨c, mem_ann.mpr hc, hbc⟩

/-- A finite set of elements of a self-unital ideal has a common unit `e ∈ I`. -/
theorem exists_common_unit {I : Ideal R} (hI : SelfUnital I) (s : Finset R) (hs : ↑s ⊆ (I : Set R)) :
    ∃ e ∈ I, ∀ b ∈ s, b * e = b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, I.zero_mem, by simp⟩
  | insert x s hx ih =>
    obtain ⟨e, heI, he⟩ := ih (fun y hy => hs (Finset.mem_insert_of_mem hy))
    obtain ⟨c, hcI, hc⟩ := hI x (hs (Finset.mem_insert_self x s))
    refine ⟨e + c - e * c, I.sub_mem (I.add_mem heI hcI) (I.mul_mem_right _ heI), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · calc b * (e + c - e * c) = b * c * (1 - e) + b * e := by ring
        _ = b := by rw [hc]; ring
    · calc b * (e + c - e * c) = b * e * (1 - c) + b * c := by ring
        _ = b := by rw [he b hb]; ring

/-- A unit `e ∈ I` for all of `I` is idempotent and generates `I`. -/
theorem eq_span_of_unit {I : Ideal R} {e : R} (heI : e ∈ I) (he : ∀ b ∈ I, b * e = b) :
    IsIdempotentElem e ∧ I = Ideal.span {e} := by
  refine ⟨he e heI, le_antisymm (fun b hb => ?_) ?_⟩
  · rw [← he b hb]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self e)
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact heI

/-- A finitely generated self-unital ideal has a unit. -/
theorem exists_unit_of_fg {I : Ideal R} (hI : SelfUnital I) (hfg : I.FG) :
    ∃ e ∈ I, ∀ b ∈ I, b * e = b := by
  obtain ⟨s, rfl⟩ := hfg
  obtain ⟨e, heI, he⟩ := exists_common_unit hI s Ideal.subset_span
  refine ⟨e, heI, fun b hb => ?_⟩
  refine Submodule.span_induction (fun x hx => he x hx) (by simp) (fun x y _ _ hx hy => ?_)
    (fun r x _ hx => ?_) hb
  · rw [add_mul, hx, hy]
  · rw [smul_eq_mul, mul_assoc, hx]

/-- Under ACC on principal ideals, every element of a self-unital ideal has an idempotent unit in
`I`. -/
theorem exists_idem_unit_of_accp (hacc : WellFoundedGT {J : Ideal R // J.IsPrincipal})
    {I : Ideal R} (hI : SelfUnital I) {b : R} (hb : b ∈ I) :
    ∃ e ∈ I, IsIdempotentElem e ∧ b * e = b := by
  -- The chain `c₀ = b`, `cₖ = cₖ cₖ₊₁`, all in `I`.
  let next : I → I := fun c => ⟨(hI c.val c.property).choose, (hI c.val c.property).choose_spec.1⟩
  have hnext : ∀ c : I, c.val * (next c).val = c.val := fun c => (hI c.val c.property).choose_spec.2
  let c : ℕ → I := fun n => next^[n] ⟨b, hb⟩
  have hc : ∀ n, (c n).val * (c (n + 1)).val = (c n).val := by
    intro n
    simp only [c, Function.iterate_succ_apply']
    exact hnext _
  let P : ℕ → {J : Ideal R // J.IsPrincipal} := fun n =>
    ⟨Ideal.span {(c n).val}, ⟨⟨(c n).val, rfl⟩⟩⟩
  have hP : Monotone P := by
    refine monotone_nat_of_le_succ fun n => ?_
    change Ideal.span {(c n).val} ≤ Ideal.span {(c (n + 1)).val}
    rw [Ideal.span_le, Set.singleton_subset_iff, ← hc n]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨m, hm⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp hacc) ⟨P, hP⟩
  have hmem : (c (m + 1)).val ∈ Ideal.span {(c m).val} := by
    have := congrArg Subtype.val (hm (m + 1) (Nat.le_succ m))
    change Ideal.span {(c m).val} = Ideal.span {(c (m + 1)).val} at this
    rw [this]; exact Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hbk : ∀ n, b * (c (n + 1)).val = b := by
    intro n
    induction n with
    | zero => exact hc 0
    | succ n ih =>
      calc b * (c (n + 2)).val = b * (c (n + 1)).val * (c (n + 2)).val := by rw [ih]
        _ = b := by rw [mul_assoc, hc (n + 1), ih]
  refine ⟨(c (m + 1)).val, (c (m + 1)).property, ?_, hbk m⟩
  change (c (m + 1)).val * (c (m + 1)).val = (c (m + 1)).val
  calc (c (m + 1)).val * (c (m + 1)).val = r * ((c m).val * (c (m + 1)).val) := by rw [← hr]; ring
    _ = (c (m + 1)).val := by rw [hc m, hr]

/-- Under ACC on principal ideals, a self-unital ideal has an (idempotent) unit. -/
theorem exists_unit_of_accp (hacc : WellFoundedGT {J : Ideal R // J.IsPrincipal})
    {I : Ideal R} (hI : SelfUnital I) : ∃ e ∈ I, ∀ b ∈ I, b * e = b := by
  let S : Set {J : Ideal R // J.IsPrincipal} :=
    {J | ∃ e ∈ I, IsIdempotentElem e ∧ J.val = Ideal.span {e}}
  have hS : S.Nonempty := ⟨⟨Ideal.span {0}, ⟨⟨0, rfl⟩⟩⟩, 0, I.zero_mem, IsIdempotentElem.zero, rfl⟩
  obtain ⟨J, ⟨e, heI, he, hJ⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt (i := hacc)) S hS
  refine ⟨e, heI, fun b hb => ?_⟩
  obtain ⟨f, hfI, hf, hbf⟩ := exists_idem_unit_of_accp hacc hI hb
  set g := e + f - e * f with hg
  have hgI : g ∈ I := I.sub_mem (I.add_mem heI hfI) (I.mul_mem_right _ heI)
  have hgidem : IsIdempotentElem g := by
    have he' : e * e = e := he
    have hf' : f * f = f := hf
    change g * g = g
    simp only [hg]
    linear_combination (1 - 2 * f + f * f) * he' + ((1 - e) * (1 - e) + e - e * e) * hf'
  have heg : e * g = e := by
    have he' : e * e = e := he
    simp only [hg]; linear_combination (1 - f) * he'
  have hfg : f * g = f := by
    have hf' : f * f = f := hf
    simp only [hg]; linear_combination (1 - e) * hf'
  have hle : Ideal.span {e} ≤ Ideal.span {g} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, ← heg]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
  have hgS : (⟨Ideal.span {g}, ⟨⟨g, rfl⟩⟩⟩ : {J : Ideal R // J.IsPrincipal}) ∈ S :=
    ⟨g, hgI, hgidem, rfl⟩
  have heq : Ideal.span {g} = Ideal.span {e} := by
    by_contra hne
    refine hmax _ hgS ?_
    refine lt_of_le_of_ne ?_ ?_
    · change J.val ≤ Ideal.span {g}; rw [hJ]; exact hle
    · intro h; apply hne; rw [← hJ]; exact (congrArg Subtype.val h).symm
  have hfe : f ∈ Ideal.span {e} := by
    rw [← heq, ← hfg]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hfe
  have he' : e * e = e := he
  calc b * e = b * f * e := by rw [hbf]
    _ = b * (r * (e * e)) := by rw [← hr]; ring
    _ = b := by rw [he', hr, hbf]

/-- A unit `e ∈ ann a` makes the left annihilator of `a` a direct summand. -/
theorem isCompl_ker_of_unit {a e : R} (heI : e ∈ ann a)
    (he : ∀ b ∈ ann a, b * e = b) :
    IsCompl (LinearMap.ker (LinearMap.mulRight R a)) (Ideal.span {1 - e}) := by
  obtain ⟨hidem, hspan⟩ := eq_span_of_unit heI he
  change IsCompl (ann a) _
  rw [hspan]
  exact IsIdempotentElem.isCompl_span_singleton_one_sub hidem

/-- **T_100658 engine.** A locally-domain ring whose principal ideals are finitely presented is left
Rickart. -/
theorem P_72_left_of_finitePresentation (hR : LocallyDomain R)
    (hfp : ∀ a : R, Module.FinitePresentation R (Ideal.span {a})) : P_72.left R := by
  intro a
  -- `ann a` is the kernel of the surjection `R → R a`, hence finitely generated.
  let l : R →ₗ[R] Ideal.span {a} :=
    LinearMap.toSpanSingleton R (Ideal.span {a}) ⟨a, Ideal.mem_span_singleton_self a⟩
  have hl : Function.Surjective l := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, Subtype.ext (by simp [l, smul_eq_mul])⟩
  have hfg : (LinearMap.ker l).FG := Module.FinitePresentation.fg_ker l hl
  have hker : LinearMap.ker l = ann a := by
    ext x
    rw [mem_ann, LinearMap.mem_ker]
    simp [l, ← Subtype.val_inj]
  rw [hker] at hfg
  obtain ⟨e, heI, he⟩ := exists_unit_of_fg (selfUnital_ann hR a) hfg
  exact ⟨_, isCompl_ker_of_unit heI he⟩

/-- **T_100659 engine.** A locally-domain ring with ACC on principal ideals is left Rickart. -/
theorem P_72_left_of_accp (hR : LocallyDomain R)
    (hacc : WellFoundedGT {J : Ideal R // J.IsPrincipal}) : P_72.left R := by
  intro a
  obtain ⟨e, heI, he⟩ := exists_unit_of_accp hacc (selfUnital_ann hR a)
  exact ⟨_, isCompl_ker_of_unit heI he⟩

end LocallyDomainRickart

end DartLean
