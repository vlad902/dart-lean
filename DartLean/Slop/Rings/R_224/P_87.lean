module

public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Dimension.KrullDeviationGenerators
public import DartLean.Slop.Rings.R_125.KrullDeviation
public import DartLean.Slop.Rings.R_224.Trace
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

/-! # Left coherence of the Herbera–Menal restricted product -/

namespace DartLean.R_224

open Filter

/-- A uniform supply of five generator indices for each coordinate of a finite free module. -/
abbrev Slots : ℕ → Type
  | 0 => Empty
  | n + 1 => Fin 5 ⊕ Slots n

instance (n : ℕ) : Fintype (Slots n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype (Fin 5 ⊕ Slots n))

private theorem uniform_pi {B : Type} [Ring B]
    (hB : ∀ I : Ideal B, ∃ a : Fin 5 → B, Ideal.span (Set.range a) = I)
    (n : ℕ) (K : Submodule B (Fin n → B)) :
    ∃ a : Slots n → (Fin n → B), Submodule.span B (Set.range a) = K := by
  classical
  induction n with
  | zero =>
    exact ⟨Empty.elim, Subsingleton.elim _ _⟩
  | succ n ih =>
    let head : (Fin (n + 1) → B) →ₗ[B] B := LinearMap.proj 0
    let tail : (Fin n → B) →ₗ[B] (Fin (n + 1) → B) :=
      { toFun := fun x => Fin.cons (α := fun _ => B) 0 x
        map_add' := fun x y => by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp
        map_smul' := fun c x => by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp }
    obtain ⟨a, ha⟩ := hB (K.map head)
    have hamem (i) : a i ∈ K.map head := ha ▸ Submodule.subset_span ⟨i, rfl⟩
    choose b hb hbhead using fun i => Submodule.mem_map.mp (hamem i)
    obtain ⟨d, hd⟩ := ih (K.comap tail)
    let g : Slots (n + 1) → (Fin (n + 1) → B) := Sum.elim b (tail ∘ d)
    refine ⟨g, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i | i, rfl⟩
      · exact hb i
      · change d i ∈ K.comap tail
        exact hd ▸ Submodule.subset_span ⟨i, rfl⟩
    · intro x hx
      have hh : head x ∈ Ideal.span (Set.range a) := ha.symm ▸ Submodule.mem_map_of_mem hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hh
      let S := Submodule.span B (Set.range g)
      let y : Fin (n + 1) → B := ∑ i, c i • b i
      have hy : y ∈ K := K.sum_mem fun i _ => K.smul_mem _ (hb i)
      have hyS : y ∈ S := S.sum_mem fun i _ =>
        S.smul_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have hxy : head (x - y) = 0 := by
        rw [map_sub]
        rw [show head y = ∑ i, c i • a i by simp [y, hbhead], hc, sub_self]
      let z : Fin n → B := fun i => (x - y) i.succ
      have hz : tail z = x - y := by
        funext j
        refine Fin.cases ?_ (fun _ => rfl) j
        exact hxy.symm
      have hzmem : z ∈ K.comap tail := by
        change tail z ∈ K
        rw [hz]
        exact K.sub_mem hx hy
      have hzS : tail z ∈ S := by
        suffices Submodule.span B (Set.range d) ≤ S.comap tail from this (hd.symm ▸ hzmem)
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
      rw [hz] at hzS
      exact sub_add_cancel x y ▸ S.add_mem hzS hyS

private theorem coeff_bound (I : Ideal coefficientRing) :
    ∃ a : Fin 5 → coefficientRing, Ideal.span (Set.range a) = I := by
  let : IsSimpleRing R_125 := P_3_R_125
  let : IsNoetherianRing R_125 := R_125.leftNoetherian
  let : IsSimpleRing coefficientRing := IsSimpleRing.of_ringEquiv coefficientEquiv inferInstance
  let : IsNoetherianRing coefficientRing := isNoetherianRing_of_ringEquiv R_125 coefficientEquiv
  exact KrullDev.exists_ideal_generators_of_KLE (n := 4)
    (R_125.leftKrullDev_le_four.of_surjective_ringHom
      coefficientEquiv.toRingHom coefficientEquiv.surjective) I

private theorem frac_bound (I : Ideal R_125.Frac) :
    ∃ a : Fin 5 → R_125.Frac, Ideal.span (Set.range a) = I := by
  classical
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal I).principal
  exact ⟨fun _ => x, by simpa using hx.symm⟩

/-- A row map on a finite free left module, with the row entries multiplying on the right. -/
def row {B : Type} [Ring B] {ι : Type} [Fintype ι] (a : ι → B) :
    (ι → B) →ₗ[B] B where
  toFun x := ∑ j, x j * a j
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A ring homomorphism applied entrywise commutes with the row map. -/
theorem map_row {B C : Type} [Ring B] [Ring C] {n : ℕ}
    (f : B →+* C) (a x : Fin n → B) :
    f (row a x) = row (f ∘ a) (f ∘ x) := by
  simp [row, Function.comp_def, map_sum]

/-- Choose uniformly many kernel generators that work over both the coefficient ring
and the fraction ring when the row has entries in the coefficient ring. -/
theorem coordinate_generators {n : ℕ} (a : Fin n → R_125.Frac) :
    ∃ g : Slots n → Fin n → R_125.Frac,
      (∀ k, row a (g k) = 0) ∧
      (∀ x, row a x = 0 → ∃ c : Slots n → R_125.Frac,
        ∑ k, c k • g k = x) ∧
      ((∀ j, a j ∈ coefficientRing) →
        (∀ k j, g k j ∈ coefficientRing) ∧
        ∀ x, row a x = 0 → (∀ j, x j ∈ coefficientRing) →
          ∃ c : Slots n → R_125.Frac, (∀ k, c k ∈ coefficientRing) ∧
            ∑ k, c k • g k = x) := by
  classical
  by_cases ha : ∀ j, a j ∈ coefficientRing
  · let f := coefficientRing.subtype
    let a' : Fin n → coefficientRing := fun j => ⟨a j, ha j⟩
    obtain ⟨g, hg⟩ := uniform_pi coeff_bound n (LinearMap.ker (row a'))
    have hgker (k) : row a' (g k) = 0 :=
      LinearMap.mem_ker.mp (hg ▸ Submodule.subset_span ⟨k, rfl⟩)
    let G (k) : Fin n → R_125.Frac := f ∘ g k
    have hG (k) : row a (G k) = 0 := by
      change row (f ∘ a') (f ∘ g k) = 0
      rw [← map_row, hgker, map_zero]
    have hcoeff (x : Fin n → R_125.Frac) (hx : row a x = 0)
        (hx' : ∀ j, x j ∈ coefficientRing) :
        ∃ c : Slots n → R_125.Frac, (∀ k, c k ∈ coefficientRing) ∧
          ∑ k, c k • G k = x := by
      let x' : Fin n → coefficientRing := fun j => ⟨x j, hx' j⟩
      have hk : x' ∈ LinearMap.ker (row a') := by
        apply LinearMap.mem_ker.mpr
        apply coefficientRing.subtype_injective
        rw [map_row, map_zero]
        exact hx
      rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hk
      obtain ⟨c, hc⟩ := hk
      refine ⟨f ∘ c, fun k => (c k).property, ?_⟩
      funext j
      have h := congrArg (fun y : Fin n → coefficientRing => f (y j)) hc
      simpa [G, f, x', Function.comp_def, Pi.smul_apply, smul_eq_mul, map_sum] using h
    refine ⟨G, hG, ?_, fun _ => ⟨fun k j => (g k j).property, hcoeff⟩⟩
    intro x hx
    obtain ⟨d, hd, hdx⟩ := exists_left_denominator x
    have hmul : row a ((d : R_125.Frac) • x) = 0 := by rw [map_smul, hx, smul_zero]
    obtain ⟨c, _, hc⟩ := hcoeff _ hmul hdx
    refine ⟨fun k => (d : R_125.Frac)⁻¹ * c k, ?_⟩
    have hd' : (d : R_125.Frac) ≠ 0 := fun h => hd (Subtype.ext h)
    simp only [mul_smul, ← Finset.smul_sum, hc]
    rw [← mul_smul, inv_mul_cancel₀ hd', one_smul]
  · obtain ⟨g, hg⟩ := uniform_pi frac_bound n (LinearMap.ker (row a))
    refine ⟨g, fun k => LinearMap.mem_ker.mp (hg ▸ Submodule.subset_span ⟨k, rfl⟩),
      fun x hx => ?_, fun h => (ha h).elim⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).mp (hg.symm ▸ LinearMap.mem_ker.mpr hx)

/-- Coordinatewise generator families span the restricted-product kernel when both
the generators and the coefficients can be chosen in the coefficient ring. -/
theorem span_assembled_kernel {n : ℕ} (a : Fin n → R_224)
    (g : ℕ → Slots n → Fin n → R_125.Frac)
    (hg : ∀ i k, row (eval i ∘ a) (g i k) = 0)
    (hgen : ∀ i x, row (eval i ∘ a) x = 0 →
      ∃ c : Slots n → R_125.Frac, ∑ k, c k • g i k = x)
    (hcoeff : ∀ i, (∀ j, eval i (a j) ∈ coefficientRing) →
      (∀ k j, g i k j ∈ coefficientRing) ∧
      ∀ x, row (eval i ∘ a) x = 0 → (∀ j, x j ∈ coefficientRing) →
        ∃ c : Slots n → R_125.Frac, (∀ k, c k ∈ coefficientRing) ∧
          ∑ k, c k • g i k = x)
    (G : Slots n → Fin n → R_224) (hG_eval : ∀ i k j, eval i (G k j) = g i k j) :
    Submodule.span R_224 (Set.range G) = LinearMap.ker (row a) := by
  classical
  let A (i : ℕ) (j : Fin n) := eval i (a j)
  have ha : ∀ᶠ i in cofinite, ∀ j, A i j ∈ coefficientRing :=
    eventually_all.mpr fun j => (a j).property
  have hG (k) : G k ∈ LinearMap.ker (row a) := by
    apply LinearMap.mem_ker.mpr
    apply R_224.ext
    intro i
    rw [map_row, map_zero]
    convert hg i k using 2
    funext j
    exact hG_eval i k j
  apply le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hG))
  intro x hx
  let X (i : ℕ) (j : Fin n) := eval i (x j)
  have hX (i) : row (A i) (X i) = 0 := by
    change row (eval i ∘ a) (eval i ∘ x) = 0
    rw [← map_row, LinearMap.mem_ker.mp hx, map_zero]
  have hx' : ∀ᶠ i in cofinite, ∀ j, X i j ∈ coefficientRing :=
    eventually_all.mpr fun j => (x j).property
  have hall (i : ℕ) : ∃ c : Slots n → R_125.Frac,
      (∀ k, ((∀ j, A i j ∈ coefficientRing) ∧ (∀ j, X i j ∈ coefficientRing)) →
        c k ∈ coefficientRing) ∧ ∑ k, c k • g i k = X i := by
    by_cases h : (∀ j, A i j ∈ coefficientRing) ∧ (∀ j, X i j ∈ coefficientRing)
    · obtain ⟨c, hc, he⟩ := (hcoeff i h.1).2 (X i) (hX i) h.2
      exact ⟨c, fun k _ => hc k, he⟩
    · obtain ⟨c, hc⟩ := hgen i (X i) (hX i)
      exact ⟨c, fun _ h' => (h h').elim, hc⟩
  choose c hc hsum using hall
  let C (k : Slots n) : R_224 :=
    RestrictedProduct.mk (fun i => c i k) ((ha.and hx').mono fun i hi => hc i k hi)
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨C, ?_⟩
  funext j
  apply R_224.ext
  intro i
  have h := congrFun (hsum i) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  simp only [hG_eval]
  change (∑ k, c i k * g i k j) = X i j
  exact (by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h)

private theorem fg_ker_row {n : ℕ} (a : Fin n → R_224) :
    (LinearMap.ker (row a)).FG := by
  let A (i : ℕ) (j : Fin n) := eval i (a j)
  choose g hg hgen hcoeff using fun i => coordinate_generators (A i)
  have ha : ∀ᶠ i in cofinite, ∀ j, A i j ∈ coefficientRing :=
    eventually_all.mpr fun j => (a j).property
  let G (k : Slots n) (j : Fin n) : R_224 :=
    RestrictedProduct.mk (fun i => g i k j) (ha.mono fun i hi => (hcoeff i hi).1 k j)
  have heq := span_assembled_kernel a g hg hgen hcoeff G (fun _ _ _ => rfl)
  rw [← heq]
  exact Submodule.fg_span (Set.finite_range G)

/-- Coherence follows by assembling uniformly bounded coordinate syzygies. -/
theorem left_coherent : P_87.left R_224 := by
  intro I hI
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrange : LinearMap.range (row a) = I := by
    rw [← ha]
    ext x
    exact LinearMap.mem_range.trans (Submodule.mem_span_range_iff_exists_fun _).symm
  let p := (row a).rangeRestrict
  have hp : Function.Surjective p := fun ⟨_, hx⟩ => by obtain ⟨y, rfl⟩ := hx; exact ⟨y, rfl⟩
  have hfp : Module.FinitePresentation R_224 (LinearMap.range (row a)) :=
    Module.finitePresentation_of_surjective p hp (by
      change (LinearMap.ker (row a).rangeRestrict).FG
      rw [LinearMap.ker_rangeRestrict]
      exact fg_ker_row a)
  exact hrange ▸ hfp

end DartLean.R_224

namespace DartLean

@[dart_ring_property]
theorem P_87_left_R_224 : P_87.left R_224 := R_224.left_coherent

end DartLean
